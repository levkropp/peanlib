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
v n0
* 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
+ 11 1
v n7
= 12 13
imp 14 5
all 15
imp 16 5
v n1
* 18 1
v n8
= 19 20
imp 21 5
all 22
imp 23 5
= 1 10
imp 25 5
= 1 13
imp 26 27
imp 24 28
all 29
imp 30 5
imp 17 31
imp 32 5
+ 20 1
= 34 10
imp 35 5
all 36
imp 37 5
v n6
= 39 9
imp 38 40
v n9
= 42 9
imp 43 40
* 10 18
s 45
= 12 46
imp 47 5
all 48
imp 49 5
* 1 46
+ 51 10
= 3 52
imp 53 5
all 54
imp 55 5
imp 56 5
imp 50 57
imp 58 5
s 3
+ 60 1
v n12
= 61 62
imp 63 5
all 64
imp 65 5
s 18
+ 67 1
* 60 0
s 69
= 68 70
imp 71 5
all 72
imp 73 5
v n4
* 1 70
+ 76 18
= 75 77
imp 78 5
all 79
imp 80 5
imp 81 5
imp 74 82
imp 83 5
v n13
* 18 85
s 86
+ 87 1
s 60
* 89 0
s 90
= 88 91
imp 92 5
all 93
imp 94 5
* 1 91
+ 96 86
= 75 97
imp 98 5
all 99
imp 100 5
imp 101 5
imp 95 102
imp 103 5
imp 84 104
imp 66 105
all 106
all 107
s 0
+ 109 1
v n10
s 111
* 112 18
s 113
= 110 114
imp 115 5
all 116
imp 117 5
* 1 114
+ 119 0
= 3 120
imp 121 5
all 122
imp 123 5
imp 124 5
imp 118 125
imp 126 5
imp 127 5
imp 108 128
imp 129 5
imp 130 5
imp 59 131
imp 132 5
imp 133 5
all 134
imp 135 5
imp 136 5
all 137
imp 138 5
* 1 18
= 140 111
imp 141 5
imp 139 142
imp 143 5
imp 144 5
all 145
imp 146 5
= 12 20
imp 148 5
all 149
imp 150 5
imp 43 5
* 20 1
= 153 18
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
imp 44 164
imp 165 5
imp 166 5
imp 41 167
imp 168 5
imp 169 5
all 170
imp 171 5
imp 33 172
imp 33 5
v n5
= 175 9
imp 174 176
imp 177 5
imp 173 178
imp 179 5
= 61 111
imp 181 5
all 182
imp 183 5
v n11
* 18 185
s 186
+ 187 1
= 188 91
imp 189 5
all 190
imp 191 5
+ 96 186
= 75 193
imp 194 5
all 195
imp 196 5
imp 197 5
imp 192 198
imp 199 5
imp 84 200
imp 184 201
all 202
all 203
s 13
+ 205 1
s 20
* 207 18
s 208
= 206 209
imp 210 5
all 211
imp 212 5
* 1 209
+ 214 13
= 3 215
imp 216 5
all 217
imp 218 5
imp 219 5
imp 213 220
imp 221 5
imp 222 5
imp 204 223
imp 224 5
imp 225 5
imp 59 226
imp 227 5
imp 228 5
all 229
imp 230 5
imp 231 5
all 232
imp 233 5
= 75 9
= 0 9
imp 235 236
+ 10 1
= 238 175
imp 239 5
all 240
imp 241 5
= 68 39
imp 243 5
all 244
imp 245 5
* 175 75
+ 247 1
= 248 42
imp 249 5
imp 246 250
imp 251 5
imp 252 5
all 253
imp 254 5
imp 242 255
imp 256 5
imp 237 257
imp 258 5
imp 38 236
= 20 9
imp 261 236
= 61 42
imp 263 5
all 264
imp 265 5
imp 266 105
all 267
all 268
* 205 18
s 270
= 110 271
imp 272 5
all 273
imp 274 5
* 1 271
+ 276 0
= 3 277
imp 278 5
all 279
imp 280 5
imp 281 5
imp 275 282
imp 283 5
imp 284 5
imp 269 285
imp 286 5
imp 287 5
imp 59 288
imp 289 5
imp 290 5
all 291
imp 292 5
imp 293 5
all 294
imp 295 5
= 140 42
imp 297 5
imp 296 298
imp 299 5
imp 300 5
all 301
imp 302 5
imp 261 5
imp 304 158
imp 151 305
imp 306 5
imp 303 307
imp 308 5
imp 309 5
imp 262 310
imp 311 5
imp 312 5
imp 260 313
imp 314 5
imp 315 5
all 316
imp 317 5
imp 33 318
= 3 9
imp 174 320
imp 321 5
imp 319 322
imp 323 5
= 61 13
imp 325 5
all 326
imp 327 5
imp 328 201
all 329
all 330
s 75
+ 332 1
s 175
* 334 18
s 335
= 333 336
imp 337 5
all 338
imp 339 5
* 1 336
+ 341 75
= 3 342
imp 343 5
all 344
imp 345 5
imp 346 5
imp 340 347
imp 348 5
imp 349 5
imp 331 350
imp 351 5
imp 352 5
imp 59 353
imp 354 5
imp 355 5
all 356
imp 357 5
imp 358 5
all 359
imp 360 5
= 18 9
= 1 9
imp 362 363
= 238 3
imp 365 5
all 366
imp 367 5
= 68 0
imp 369 5
all 370
imp 371 5
* 3 18
+ 373 1
= 374 20
imp 375 5
imp 372 376
imp 377 5
imp 378 5
all 379
imp 380 5
imp 368 381
imp 382 5
imp 364 383
imp 384 5
* 75 1
= 386 18
imp 387 5
all 388
imp 389 5
imp 385 390
imp 361 391
imp 324 392
imp 259 393
imp 234 394
imp 180 395
all 396
all 397
all 398
all 399
all 400
all 401
imp 8 402
all 403
all 404
all 405"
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
* 51 5
s 251
= 250 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 51
= 17 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
= 184 0
imp 266 89
all 267
imp 268 89
* 183 127
s 270
= 7 271
imp 272 89
all 273
imp 274 89
* 1 271
+ 276 5
= 142 277
imp 278 89
all 279
imp 280 89
imp 281 89
imp 275 282
imp 283 89
v n5
* 5 285
s 286
+ 287 1
s 183
* 289 127
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 286
= 142 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 284 304
imp 269 305
all 306
all 307
imp 265 89
imp 308 309
imp 310 89
imp 311 89
imp 265 312
imp 313 89
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
s 142
+ 322 1
= 323 127
imp 324 89
all 325
imp 326 89
+ 51 1
= 328 17
imp 329 89
all 330
imp 331 89
s 161
+ 333 1
= 334 163
imp 335 89
all 336
imp 337 89
imp 123 338
imp 332 339
imp 327 340
all 341
all 342
all 343
all 344
= 7 17
imp 346 89
all 347
imp 348 89
imp 215 349
all 350
all 351
= 328 6
imp 353 89
all 354
imp 355 89
all 356
= 328 5
imp 358 89
all 359
imp 360 89
= 328 69
imp 362 89
all 363
imp 364 89
imp 361 365
imp 332 366
all 367
all 368
* 127 1
= 370 17
imp 371 89
all 372
imp 373 89
= 370 69
imp 375 89
all 376
imp 377 89
imp 374 378
all 379
all 380
all 381
= 25 69
imp 383 89
all 384
imp 385 89
imp 361 386
all 387
all 388
= 8 127
imp 390 89
all 391
imp 392 89
= 59 17
imp 394 89
all 395
imp 396 89
imp 393 397
imp 361 398
all 399
imp 136 89
imp 400 401
imp 402 89
imp 403 89
imp 361 404
imp 405 89
imp 406 89
all 407
imp 408 89
all 409
all 410
s 127
= 7 412
imp 413 89
all 414
imp 415 89
* 412 1
+ 417 5
= 418 17
imp 419 89
all 420
imp 421 89
imp 422 89
imp 416 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
* 271 1
+ 431 5
= 432 142
imp 433 89
all 434
imp 435 89
imp 436 89
imp 275 437
imp 438 89
imp 439 284
all 440
all 441
all 442
all 443
imp 284 89
all 445
imp 446 89
all 447
all 448
all 449
imp 361 212
all 451
* 5 5
* 5 453
s 454
= 58 455
imp 456 89
all 457
imp 458 89
imp 361 459
all 460
* 127 17
* 462 59
* 163 70
= 463 464
all 465
all 466
all 467
all 468
= 328 142
imp 470 89
all 471
imp 472 89
= 8 142
imp 474 89
all 475
imp 476 89
= 59 285
imp 478 89
all 479
imp 480 89
imp 477 481
imp 361 482
all 483
= 25 127
imp 485 89
all 486
imp 487 89
* 183 285
s 489
* 490 5
* 412 285
s 492
* 493 1
s 494
= 491 495
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 349 502
imp 488 503
imp 484 504
imp 473 505
all 506
all 507
all 508
all 509
s 70
* 5 511
+ 512 1
* 17 513
s 514
s 69
* 516 511
= 515 517
all 518
all 519
all 520
= 59 127
imp 522 89
all 523
imp 524 89
imp 219 525
imp 361 526
all 527
= 7 127
imp 529 89
all 530
imp 531 89
* 6 142
s 533
* 534 1
* 412 142
s 536
* 537 17
s 538
= 535 539
imp 540 89
all 541
imp 542 89
imp 532 543
all 544
imp 545 89
all 546
imp 547 89
imp 528 548
imp 332 549
all 550
all 551
s 417
+ 462 5
* 553 554
+ 17 555
* 1 554
+ 557 17
* 558 412
+ 559 5
= 556 560
all 561
all 562
all 563
all 564
= 184 537
imp 566 89
all 567
imp 568 89
* 1 537
+ 570 17
= 285 571
imp 572 89
all 573
imp 574 89
imp 575 89
imp 569 576
imp 577 89
* 537 1
= 579 5
imp 580 89
all 581
imp 582 89
+ 285 5
= 584 571
imp 585 89
all 586
imp 587 89
imp 588 89
imp 569 589
imp 590 89
imp 583 591
imp 578 592
all 593
all 594
all 595
all 596
all 597
= 328 127
imp 599 89
all 600
imp 601 89
= 59 142
imp 603 89
all 604
imp 605 89
imp 393 606
imp 361 607
all 608
= 5 571
imp 610 89
all 611
imp 612 89
imp 613 89
imp 569 614
imp 615 89
= 184 285
imp 617 89
all 618
imp 619 89
v n6
* 183 621
s 622
= 7 623
imp 624 89
all 625
imp 626 89
v n7
* 1 623
+ 629 5
= 628 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 627 635
imp 636 89
= 127 630
imp 638 89
all 639
imp 640 89
imp 641 89
imp 627 642
imp 643 89
imp 637 644
imp 620 645
all 646
all 647
imp 648 89
imp 616 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 393 654
imp 609 655
imp 602 656
all 657
all 658
all 659
all 660
imp 284 477
all 662
all 663
all 664
all 665
s 285
= 323 667
imp 668 89
all 669
imp 670 89
* 322 5
+ 672 127
= 673 285
* 322 1
+ 675 17
= 676 285
imp 677 219
imp 674 678
imp 671 679
all 680
all 681
all 682
all 683
all 684
all 685
= 184 412
imp 687 89
all 688
imp 689 89
+ 417 17
= 691 142
imp 692 89
all 693
imp 694 89
imp 695 89
imp 690 696
imp 697 89
= 418 142
imp 699 89
all 700
imp 701 89
imp 702 89
imp 416 703
imp 704 89
imp 705 119
imp 698 706
all 707
all 708
all 709
all 710
imp 284 439
all 712
all 713
all 714
all 715
= 7 537
imp 717 89
all 718
imp 719 89
+ 570 5
= 285 721
imp 722 89
all 723
imp 724 89
imp 725 89
imp 720 726
imp 727 89
imp 728 119
imp 578 729
all 730
all 731
all 732
all 733
all 734
= 143 5
imp 736 89
all 737
imp 738 89
* 183 142
s 740
= 7 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 5
= 127 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
imp 637 754
imp 620 755
all 756
all 757
imp 758 89
all 759
imp 760 89
imp 739 761
imp 400 762
imp 361 763
all 764
all 765
all 766
all 767
+ 412 1
s 672
= 769 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 127
= 17 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
= 184 621
imp 784 89
all 785
imp 786 89
* 183 628
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n8
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 284
imp 787 804
all 805
all 806
imp 807 89
imp 783 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
all 816
all 817
all 818
all 819
* 183 794
s 821
= 7 822
imp 823 89
all 824
imp 825 89
v n9
* 1 822
+ 828 5
= 827 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 826 834
imp 835 89
imp 836 637
imp 620 837
all 838
all 839
= 184 127
imp 841 89
all 842
imp 843 89
= 285 747
imp 845 89
all 846
imp 847 89
imp 848 89
imp 745 849
imp 850 89
imp 851 637
imp 844 852
imp 840 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
* 5 628
s 862
+ 863 1
= 864 291
imp 865 89
all 866
imp 867 89
+ 296 862
= 142 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 868 874
imp 875 89
imp 284 876
imp 787 877
all 878
all 879
imp 783 89
imp 880 881
imp 882 89
imp 883 89
imp 265 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
s 621
= 184 893
imp 894 89
all 895
imp 896 89
imp 897 877
all 898
all 899
* 127 285
s 901
+ 902 1
s 322
* 904 5
s 905
= 903 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 901
= 17 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
imp 919 89
imp 900 920
imp 921 89
imp 922 89
imp 265 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 892 931
all 932
all 933
all 934
= 143 51
imp 936 89
all 937
imp 938 89
= 5 0
imp 939 940
= 17 0
imp 942 940
= 184 628
imp 944 89
all 945
imp 946 89
* 5 827
s 948
+ 949 1
= 950 291
imp 951 89
all 952
imp 953 89
+ 296 948
= 142 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 284 962
imp 947 963
all 964
all 965
* 667 5
s 967
= 769 968
imp 969 89
all 970
imp 971 89
* 1 968
+ 973 127
= 17 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 972 979
imp 980 89
imp 981 89
imp 966 982
imp 983 89
imp 984 89
imp 265 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
= 64 127
imp 994 89
imp 993 995
imp 996 89
imp 997 89
all 998
imp 999 89
= 250 142
imp 1001 89
all 1002
imp 1003 89
imp 942 89
* 142 1
= 1006 5
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1005 1011
imp 1004 1012
imp 1013 89
imp 1000 1014
imp 1015 89
imp 1016 89
imp 943 1017
imp 1018 89
imp 1019 89
imp 941 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
all 1028
all 1029
= 250 17
imp 1031 89
all 1032
imp 1033 89
= 1 51
imp 1035 89
= 1 17
imp 1036 1037
imp 525 1038
all 1039
imp 1040 89
imp 1034 1041
imp 1042 89
= 128 51
imp 1044 89
all 1045
imp 1046 89
imp 1047 940
= 127 0
imp 1049 940
* 5 794
s 1051
+ 1052 1
= 1053 291
imp 1054 89
all 1055
imp 1056 89
+ 296 1051
= 142 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1057 1063
imp 1064 89
imp 284 1065
imp 947 1066
all 1067
all 1068
imp 1069 982
imp 1070 89
imp 1071 89
imp 265 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
= 64 142
imp 1081 89
imp 1080 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
= 250 127
imp 1088 89
all 1089
imp 1090 89
imp 1049 89
= 370 5
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1092 1097
imp 1091 1098
imp 1099 89
imp 1087 1100
imp 1101 89
imp 1102 89
imp 1050 1103
imp 1104 89
imp 1105 89
imp 1048 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1043 1111
imp 1043 89
imp 1113 206
imp 1114 89
imp 1112 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
all 1120
all 1121
imp 892 89
all 1123
imp 1124 89
all 1125
all 1126
+ 69 1
= 1128 127
imp 1129 89
imp 532 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 361 1138
all 1139
all 1140
= 7 142
imp 1142 89
all 1143
imp 1144 89
+ 462 1
= 1146 142
imp 1147 89
imp 1145 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 602 1153
imp 1154 89
imp 943 1155
imp 1156 89
imp 1132 1157
all 1158
all 1159
all 1160
all 1161
imp 940 206
imp 332 1135
imp 1164 89
imp 1163 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
all 1170
all 1171
* 5 621
s 1173
+ 1174 1
= 1175 291
imp 1176 89
all 1177
imp 1178 89
+ 296 1173
= 142 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1179 1185
imp 1186 89
imp 284 1187
imp 269 1188
all 1189
all 1190
= 769 252
imp 1192 89
all 1193
imp 1194 89
+ 257 127
= 17 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1195 1201
imp 1202 89
imp 1203 89
imp 1191 1204
imp 1205 89
imp 1206 89
imp 265 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 1035
all 1216
all 1217
= 769 906
imp 1219 89
all 1220
imp 1221 89
+ 911 127
= 17 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1222 1228
imp 1229 89
imp 1230 89
imp 900 1231
imp 1232 89
imp 1233 89
imp 265 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
* 1 127
= 5 1243
imp 1244 89
imp 1080 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1242 1250
all 1251
all 1252
all 1253
imp 892 361
all 1255
all 1256
imp 361 1257
all 1258
= 1 127
imp 1036 1260
imp 606 1261
all 1262
imp 1263 89
imp 1091 1264
imp 1265 89
imp 939 942
= 142 0
imp 1268 942
= 184 794
imp 1270 89
all 1271
imp 1272 89
imp 1273 963
all 1274
all 1275
* 893 5
s 1277
= 769 1278
imp 1279 89
all 1280
imp 1281 89
* 1 1278
+ 1283 127
= 17 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1282 1289
imp 1290 89
imp 1291 89
imp 1276 1292
imp 1293 89
imp 1294 89
imp 265 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
= 64 285
imp 1304 89
imp 1303 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1268 89
imp 1311 1011
imp 1004 1312
imp 1313 89
imp 1310 1314
imp 1315 89
imp 1316 89
imp 1269 1317
imp 1318 89
imp 1319 89
imp 1267 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1266 1325
imp 1266 89
imp 1327 940
imp 1328 89
imp 1326 1329
imp 1330 89
imp 1331 1255
all 1332
all 1333
all 1334
all 1335
= 323 968
imp 1337 89
all 1338
imp 1339 89
+ 973 142
= 17 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1340 1346
imp 1347 89
imp 1348 89
imp 1069 1349
imp 1350 89
imp 1351 89
imp 265 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1080 119
imp 1360 1361
all 1362
all 1363
all 1364
all 1365
+ 285 1
= 1367 51
imp 1368 89
all 1369
imp 1370 89
imp 1371 942
imp 1049 942
v n10
* 5 1374
s 1375
+ 1376 1
= 1377 291
imp 1378 89
all 1379
imp 1380 89
+ 296 1375
= 142 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1381 1387
imp 1388 89
imp 284 1389
imp 1273 1390
all 1391
all 1392
imp 1393 1292
imp 1394 89
imp 1395 89
imp 265 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
* 1 17
= 1405 142
imp 1406 89
imp 1404 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
= 250 285
imp 1413 89
all 1414
imp 1415 89
* 285 1
= 1417 17
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 1092 1422
imp 1416 1423
imp 1424 89
imp 1412 1425
imp 1426 89
imp 1427 89
imp 1373 1428
imp 1429 89
imp 1430 89
imp 1372 1431
imp 1432 89
imp 993 994
imp 1433 1434
all 1435
all 1436
all 1437
all 1438
all 1439
imp 892 606
imp 1331 1441
all 1442
all 1443
all 1444
all 1445
= 769 285
imp 1447 89
all 1448
imp 1449 89
* 142 127
+ 1451 17
= 1452 285
imp 1453 89
imp 1450 1454
imp 1455 89
= 7 285
imp 1457 89
all 1458
imp 1459 89
* 142 5
+ 1461 1
= 1462 285
imp 1463 89
imp 1460 1464
imp 1465 89
= 127 5
= 17 1
imp 1468 89
imp 1467 1469
imp 1470 89
imp 1466 1471
imp 1456 1472
all 1473
all 1474
all 1475
all 1476
all 1477
all 1478
imp 942 206
+ 163 1
= 1481 142
imp 1482 89
imp 1145 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 602 1488
imp 1489 89
imp 1480 1490
imp 1491 89
imp 1492 119
imp 1157 1493
all 1494
all 1495
all 1496
all 1497
= 1 142
imp 1036 1499
imp 481 1500
all 1501
imp 1502 89
imp 1004 1503
imp 1504 89
imp 1371 1049
= 285 0
imp 1507 1049
= 184 827
imp 1509 89
all 1510
imp 1511 89
imp 1512 1390
all 1513
all 1514
s 628
* 1516 5
s 1517
= 769 1518
imp 1519 89
all 1520
imp 1521 89
* 1 1518
+ 1523 127
= 17 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 1522 1529
imp 1530 89
imp 1531 89
imp 1515 1532
imp 1533 89
imp 1534 89
imp 265 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
= 64 621
imp 1544 89
imp 1543 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1507 89
= 1417 5
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1551 1556
imp 1416 1557
imp 1558 89
imp 1550 1559
imp 1560 89
imp 1561 89
imp 1508 1562
imp 1563 89
imp 1564 89
imp 1506 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1505 1570
imp 1505 89
imp 1572 942
imp 1573 89
imp 1571 1574
imp 1575 89
= 1128 285
imp 1577 89
imp 532 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 332 1583
imp 1584 89
imp 1163 1585
imp 1586 89
imp 1587 603
imp 1360 1588
imp 1576 1589
all 1590
all 1591
all 1592
all 1593
all 1594
= 70 5
imp 1596 89
all 1597
imp 1598 89
imp 1599 1096
imp 374 1600
all 1601
all 1602
all 1603
imp 787 963
all 1605
all 1606
imp 1607 881
imp 1608 89
imp 1609 89
imp 265 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
+ 794 621
= 184 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 963
all 1624
all 1625
* 285 127
s 1627
+ 1628 1
+ 621 142
s 1630
* 1631 5
s 1632
= 1629 1633
imp 1634 89
all 1635
imp 1636 89
* 1 1633
+ 1638 1627
= 17 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1637 1644
imp 1645 89
imp 1646 89
imp 1626 1647
imp 1648 89
imp 1649 89
imp 265 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1618 1658
all 1659
all 1660
imp 892 1661
all 1662
all 1663
all 1664
= 323 1278
imp 1666 89
all 1667
imp 1668 89
+ 1283 142
= 17 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1669 1675
imp 1676 89
imp 1677 89
imp 1276 1678
imp 1679 89
imp 1680 89
imp 265 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 993 1599
imp 1689 1690
imp 147 1691
all 1692
all 1693
all 1694
all 1695
all 1696
* 462 1
= 1698 163
imp 1699 89
all 1700
imp 1701 89
imp 1702 1599
imp 1005 1703
all 1704
all 1705
all 1706
imp 947 1390
all 1708
all 1709
imp 1710 982
imp 1711 89
imp 1712 89
imp 265 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 994
all 1722
imp 1543 606
all 1724
= 143 17
imp 1726 89
all 1727
imp 1728 89
imp 1725 1729
imp 1729 1725
imp 1731 89
imp 1730 1732
imp 1733 89
imp 1556 1734
imp 1723 1735
imp 1005 1736
imp 1416 1737
all 1738
all 1739
all 1740
all 1741
all 1742
all 1434
imp 1022 1744
all 1745
all 1746
all 1747
all 1748
imp 1022 1013
all 1750
all 1751
all 1752
all 1753
imp 993 606
all 1755
imp 1022 1756
all 1757
all 1758
all 1759
all 1760
= 0 0
imp 1762 940
= 64 0
imp 1764 89
imp 1080 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1762 89
imp 1771 1097
imp 1091 1772
imp 1773 89
imp 1770 1774
imp 1775 89
imp 1776 89
imp 1763 1777
imp 1778 89
imp 1779 89
imp 1048 1780
imp 1781 89
imp 1782 940
all 1783
all 1784
all 1785
imp 1022 941
all 1787
all 1788
all 1789
all 1790
+ 621 1
= 1792 51
imp 1793 89
all 1794
imp 1795 89
imp 1796 1049
imp 1268 1049
v n11
* 5 1799
s 1800
+ 1801 1
= 1802 291
imp 1803 89
all 1804
imp 1805 89
+ 296 1800
= 142 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1806 1812
imp 1813 89
imp 284 1814
imp 1512 1815
all 1816
all 1817
imp 1818 1532
imp 1819 89
imp 1820 89
imp 265 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
= 1243 285
imp 1830 89
imp 1829 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
= 250 621
imp 1837 89
all 1838
imp 1839 89
* 621 1
= 1841 127
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1311 1846
imp 1840 1847
imp 1848 89
imp 1836 1849
imp 1850 89
imp 1851 89
imp 1798 1852
imp 1853 89
imp 1854 89
imp 1797 1855
imp 1856 89
imp 1796 940
imp 1268 940
imp 947 1815
all 1860
all 1861
imp 1862 982
imp 1863 89
imp 1864 89
imp 265 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 1305
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
= 1841 5
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1311 1883
imp 1840 1884
imp 1885 89
imp 1878 1886
imp 1887 89
imp 1888 89
imp 1859 1889
imp 1890 89
imp 1891 89
imp 1858 1892
imp 1893 89
imp 1894 1467
imp 1857 1895
all 1896
all 1897
all 1898
all 1899
all 1900
all 1901
imp 1894 89
all 1903
imp 1904 89
imp 1905 1037
all 1906
imp 1022 1907
all 1908
all 1909
all 1910
all 1911
imp 231 89
all 1913
imp 1914 89
imp 1915 206
all 1916
imp 397 397
imp 102 1918
all 1919
imp 1920 89
imp 92 1921
imp 1922 89
imp 1923 89
imp 102 1924
imp 1925 89
all 1926
imp 942 1260
+ 370 5
= 1929 142
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 532 1934
imp 1935 89
imp 602 1936
imp 1937 89
imp 1928 1938
imp 1939 89
imp 1132 1940
all 1941
all 1942
all 1943
all 1944
imp 940 1037
+ 70 5
= 1947 127
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 349 1952
imp 1953 89
imp 332 1954
imp 1955 89
imp 1946 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
all 1961
all 1962
imp 525 397
imp 606 1964
all 1965
imp 1966 89
imp 397 1967
imp 1968 89
imp 1969 89
imp 525 1970
imp 1971 89
imp 606 397
imp 525 1973
all 1974
imp 1975 89
imp 525 1976
imp 1977 89
imp 1978 89
imp 397 1979
imp 1980 89
imp 1972 1981
all 1982
all 1983
all 1984
= 370 18
imp 1986 89
all 1987
imp 1988 89
imp 1989 1096
imp 374 1990
all 1991
all 1992
all 1993
imp 1989 374
imp 1096 1995
all 1996
all 1997
all 1998
+ 17 163
+ 0 370
= 2000 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 1599
all 2009
all 2010
* 285 5
+ 142 2012
+ 127 1417
= 2013 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
+ 127 2012
+ 17 1417
= 2022 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
= 2013 2023
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2030 2037
imp 2021 2038
all 2039
all 2040
all 2041
all 2042
+ 127 1461
+ 17 1006
= 2044 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
+ 17 1461
+ 127 1006
= 2053 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2052 2061
all 2062
all 2063
all 2064
= 1006 127
imp 2066 89
all 2067
imp 2068 89
imp 2052 2030
imp 2069 2070
all 2071
all 2072
all 2073
all 2074
imp 1599 2008
all 2076
all 2077
imp 481 397
imp 606 2079
all 2080
imp 2081 89
imp 606 2082
imp 2083 89
imp 2084 89
imp 525 2085
imp 2086 89
imp 525 2079
all 2088
imp 2089 89
imp 606 2090
imp 2091 89
imp 2092 89
imp 397 2093
imp 2094 89
imp 2087 2095
imp 2021 2096
all 2097
all 2098
all 2099
all 2100
imp 1940 1132
imp 1157 2102
imp 602 2103
all 2104
all 2105
all 2106
all 2107
imp 1940 1129
imp 1157 2109
all 2110
all 2111
all 2112
all 2113
+ 142 370
= 2000 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 1958 2122
all 2123
all 2124
all 2125
= 5 17
imp 1049 2127
= 184 142
imp 2129 89
all 2130
imp 2131 89
+ 1006 17
= 2133 127
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 473 2140
imp 2141 89
imp 2128 2142
imp 2143 89
imp 481 1973
all 2145
imp 2146 89
imp 525 2147
imp 2148 89
imp 2149 89
imp 606 2150
imp 2151 89
imp 2095 2152
imp 2144 2153
all 2154
all 2155
all 2156
all 2157
imp 1972 89
all 2159
imp 2160 89
imp 488 2161
all 2162
all 2163
all 2164
all 2161
all 2166
imp 1599 1702
all 2168
all 2169
all 2170
= 370 285
imp 2172 89
all 2173
imp 2174 89
= 370 142
imp 2176 89
all 2177
imp 2178 89
= 59 621
imp 2180 89
all 2181
imp 2182 89
imp 481 606
imp 2183 2184
all 2185
imp 2186 89
imp 2179 2187
imp 2188 89
imp 2189 89
imp 2175 2190
imp 2191 89
* 17 285
= 59 2193
imp 2194 89
all 2195
imp 2196 89
* 17 142
= 59 2198
imp 2199 89
all 2200
imp 2201 89
* 17 127
= 59 2203
imp 2204 89
all 2205
imp 2206 89
imp 2202 2207
imp 2197 2208
imp 2192 2209
all 2210
all 2211
all 2212
all 2213
all 2214
imp 119 1599
all 2216
all 2217
imp 397 1035
imp 525 2219
all 2220
= 55 17
imp 2222 89
all 2223
imp 2224 89
= 59 51
imp 2226 89
all 2227
imp 2228 89
imp 397 2229
imp 525 2230
all 2231
imp 2232 89
imp 97 2233
imp 2234 89
imp 2235 89
imp 2225 2236
imp 2237 89
imp 2221 2238
all 2239
all 2240
imp 525 1035
imp 397 2242
all 2243
= 59 462
imp 2245 89
all 2246
imp 2247 89
imp 2248 525
imp 525 2248
imp 2250 89
imp 2249 2251
imp 2252 89
imp 2244 2253
all 2254
all 2255
all 2256
imp 606 1035
imp 397 2258
all 2259
imp 2248 397
imp 397 2248
imp 2262 89
imp 2261 2263
imp 2264 89
imp 2260 2265
all 2266
all 2267
all 2268
imp 374 89
imp 378 89
imp 1097 2271
imp 2270 2272
imp 1266 2273
all 2274
all 2275
all 2276
= 250 628
imp 2278 89
all 2279
imp 2280 89
= 59 794
imp 2282 89
all 2283
imp 2284 89
= 1 628
imp 1036 2286
imp 2285 2287
all 2288
imp 2289 89
imp 2281 2290
imp 2291 89
+ 628 1
= 2293 51
imp 2294 89
all 2295
imp 2296 89
imp 2297 1049
v n12
* 5 2299
s 2300
+ 2301 1
= 2302 291
imp 2303 89
all 2304
imp 2305 89
+ 296 2300
= 142 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 284 2314
imp 1512 2315
all 2316
all 2317
imp 2318 1532
imp 2319 89
imp 2320 89
imp 265 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
= 1405 621
imp 2330 89
imp 2329 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
* 628 1
= 2337 17
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 1551 2342
imp 2281 2343
imp 2344 89
imp 2336 2345
imp 2346 89
imp 2347 89
imp 1508 2348
imp 2349 89
imp 2350 89
imp 2298 2351
imp 2352 89
imp 2297 942
imp 1273 2315
all 2355
all 2356
imp 2357 1292
imp 2358 89
imp 2359 89
imp 265 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 1305
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
= 2337 5
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 1311 2378
imp 2281 2379
imp 2380 89
imp 2373 2381
imp 2382 89
imp 2383 89
imp 1269 2384
imp 2385 89
imp 2386 89
imp 2354 2387
imp 2388 89
+ 127 17
= 2390 0
imp 2297 2391
* 285 142
= 2393 0
imp 2394 2391
+ 827 794
= 184 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 2315
all 2401
all 2402
+ 628 621
s 2404
* 2405 5
s 2406
= 769 2407
imp 2408 89
all 2409
imp 2410 89
* 1 2407
+ 2412 127
= 17 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2411 2418
imp 2419 89
imp 2420 89
imp 2403 2421
imp 2422 89
imp 2423 89
imp 265 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
* 1 69
* 621 285
= 2433 2434
imp 2435 89
imp 2432 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2394 89
= 2337 69
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2442 2447
imp 2281 2448
imp 2449 89
imp 2441 2450
imp 2451 89
imp 2452 89
imp 2395 2453
imp 2454 89
imp 2455 89
imp 2392 2456
imp 2457 89
imp 2389 2458
imp 2353 2459
imp 1311 2460
imp 1551 2461
imp 2292 2462
all 2463
all 2464
all 2465
all 2466
all 2467
all 2468
all 2469
imp 940 89
imp 2394 1049
= 64 2434
imp 2473 89
imp 2329 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2442 2378
imp 2281 2480
imp 2481 89
imp 2479 2482
imp 2483 89
imp 2484 89
imp 2472 2485
imp 2486 89
imp 2487 89
imp 2298 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 1507 942
imp 2368 1545
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 1551 2378
imp 2281 2500
imp 2501 89
imp 2499 2502
imp 2503 89
imp 2504 89
imp 2494 2505
imp 2506 89
imp 2507 89
imp 2354 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2297 940
imp 947 2315
all 2515
all 2516
imp 2517 982
imp 2518 89
imp 2519 89
imp 265 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 1305
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 2381
imp 2534 89
imp 2535 89
imp 1859 2536
imp 2537 89
imp 2538 89
imp 2514 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
= 17 8
imp 2544 2545
imp 2513 2546
imp 2493 2547
all 2548
all 2549
all 2550
imp 207 2551
imp 2471 2552
imp 1266 2553
all 2554
all 2555
all 2556
= 59 628
imp 2558 89
all 2559
imp 2560 89
= 1 621
imp 1036 2562
imp 2561 2563
all 2564
imp 2565 89
imp 1840 2566
imp 2567 89
imp 2568 2493
imp 2568 89
imp 2570 942
imp 2571 89
imp 2569 2572
imp 2573 89
imp 2568 2513
imp 2570 940
imp 2576 89
imp 2575 2577
imp 2578 89
imp 2568 2544
imp 2570 206
imp 2581 89
imp 2580 2582
imp 2583 89
imp 2584 2545
imp 2579 2585
imp 2574 2586
all 2587
all 2588
all 2589
imp 207 2590
imp 2471 2591
all 2592
all 2593
all 2594
imp 1587 206
imp 1360 2596
imp 1576 2597
imp 1268 2598
all 2599
all 2600
all 2601
all 2602
all 2603
= 250 1374
imp 2605 89
all 2606
imp 2607 89
= 59 1799
imp 2609 89
all 2610
imp 2611 89
= 1 1374
imp 1036 2613
imp 2612 2614
all 2615
imp 2616 89
imp 2608 2617
imp 2618 89
+ 1799 1
= 2620 51
imp 2621 89
all 2622
imp 2623 89
= 827 0
imp 2624 2625
* 2299 1799
= 2627 0
imp 2628 2625
v n15
= 184 2630
imp 2631 89
all 2632
imp 2633 89
v n16
* 5 2635
s 2636
+ 2637 1
= 2638 291
imp 2639 89
all 2640
imp 2641 89
+ 296 2636
= 142 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2642 2648
imp 2649 89
imp 284 2650
imp 2634 2651
all 2652
all 2653
v n13
s 2655
* 2656 5
s 2657
= 769 2658
imp 2659 89
all 2660
imp 2661 89
* 1 2658
+ 2663 127
= 17 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2662 2669
imp 2670 89
imp 2671 89
imp 2654 2672
imp 2673 89
imp 2674 89
imp 265 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
* 2655 2299
= 64 2684
imp 2685 89
imp 2683 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
= 250 1799
imp 2692 89
all 2693
imp 2694 89
imp 2628 89
* 1799 1
= 2697 5
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2695 2703
imp 2704 89
imp 2691 2705
imp 2706 89
imp 2707 89
imp 2629 2708
imp 2709 89
imp 2710 89
imp 2626 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2619 2716
imp 2619 89
= 794 0
imp 2718 2719
imp 2720 89
imp 2717 2721
imp 2722 89
= 184 2655
imp 2724 89
all 2725
imp 2726 89
v n14
* 5 2728
s 2729
+ 2730 1
= 2731 291
imp 2732 89
all 2733
imp 2734 89
+ 296 2729
= 142 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2735 2741
imp 2742 89
imp 284 2743
imp 2727 2744
all 2745
all 2746
s 1374
+ 2748 1
s 1799
* 2750 5
s 2751
= 2749 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 1374
= 17 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
imp 2765 89
imp 2747 2766
imp 2767 89
imp 2768 89
imp 265 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
= 628 0
= 621 0
imp 2778 2779
= 328 794
imp 2781 89
all 2782
imp 2783 89
= 7 827
imp 2785 89
all 2786
imp 2787 89
* 794 628
+ 2789 1
= 2790 2627
imp 2791 89
imp 2788 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2784 2797
imp 2798 89
imp 2780 2799
imp 2800 89
imp 2624 2779
= 2299 0
imp 2803 2779
= 184 2299
imp 2805 89
all 2806
imp 2807 89
imp 2808 2651
all 2809
all 2810
* 2748 5
s 2812
= 769 2813
imp 2814 89
all 2815
imp 2816 89
* 1 2813
+ 2818 127
= 17 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2817 2824
imp 2825 89
imp 2826 89
imp 2811 2827
imp 2828 89
imp 2829 89
imp 265 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
= 64 2655
imp 2839 89
imp 2838 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2803 89
imp 2846 2702
imp 2695 2847
imp 2848 89
imp 2845 2849
imp 2850 89
imp 2851 89
imp 2804 2852
imp 2853 89
imp 2854 89
imp 2802 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2619 2860
imp 2718 1507
imp 2862 89
imp 2861 2863
imp 2864 89
= 184 1374
imp 2866 89
all 2867
imp 2868 89
imp 2869 2744
all 2870
all 2871
+ 1516 1
s 794
* 2874 5
s 2875
= 2873 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 628
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
imp 2889 89
imp 2872 2890
imp 2891 89
imp 2892 89
imp 265 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
= 328 285
imp 2902 89
all 2903
imp 2904 89
= 7 621
imp 2906 89
all 2907
imp 2908 89
+ 2393 1
= 2910 2299
imp 2911 89
imp 2909 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2905 2917
imp 2918 89
imp 1798 2919
imp 2920 89
imp 2624 1049
= 1799 0
imp 2923 1049
imp 1512 2651
all 2925
all 2926
imp 2927 1532
imp 2928 89
imp 2929 89
imp 265 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
= 64 2299
imp 2939 89
imp 2938 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2923 89
imp 2946 2702
imp 2695 2947
imp 2948 89
imp 2945 2949
imp 2950 89
imp 2951 89
imp 2924 2952
imp 2953 89
imp 2954 89
imp 2922 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2619 2960
imp 2718 942
imp 2962 89
imp 2961 2963
imp 2964 89
imp 947 2744
all 2966
all 2967
imp 2968 1349
imp 2969 89
imp 2970 89
imp 265 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
= 1128 1799
imp 2980 89
imp 532 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 332 2986
imp 2987 89
imp 1163 2988
imp 2989 89
= 621 370
imp 2990 2991
imp 2979 2992
imp 2965 2993
imp 2921 2994
imp 2901 2995
imp 2865 2996
imp 2801 2997
imp 2777 2998
imp 2723 2999
all 3000
all 3001
all 3002
all 3003
all 3004
all 3005
all 3006
all 3007
all 3008
all 3009
all 3010
all 3011
+ 794 1
= 3013 51
imp 3014 89
all 3015
imp 3016 89
imp 3017 2779
imp 2625 2779
* 5 2655
s 3020
+ 3021 1
= 3022 291
imp 3023 89
all 3024
imp 3025 89
+ 296 3020
= 142 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3026 3032
imp 3033 89
imp 284 3034
imp 2808 3035
all 3036
all 3037
imp 3038 2827
imp 3039 89
imp 3040 89
imp 265 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
= 64 1374
imp 3050 89
imp 3049 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
= 250 794
imp 3057 89
all 3058
imp 3059 89
imp 2625 89
* 794 1
= 3062 5
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3061 3067
imp 3060 3068
imp 3069 89
imp 3056 3070
imp 3071 89
imp 3072 89
imp 3019 3073
imp 3074 89
imp 3075 89
imp 3018 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 2292 3081
imp 2292 89
imp 3083 1507
imp 3084 89
imp 3082 3085
imp 3086 89
imp 2869 1815
all 3088
all 3089
imp 3090 2890
imp 3091 89
imp 3092 89
imp 265 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
= 2910 827
imp 3102 89
imp 2909 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 2905 3108
imp 3109 89
imp 1798 3110
imp 3111 89
imp 3017 1049
imp 2719 1049
imp 1512 3035
all 3115
all 3116
imp 3117 1532
imp 3118 89
imp 3119 89
imp 265 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
= 64 827
imp 3129 89
imp 3128 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 2719 89
imp 3136 3067
imp 3060 3137
imp 3138 89
imp 3135 3139
imp 3140 89
imp 3141 89
imp 3114 3142
imp 3143 89
imp 3144 89
imp 3113 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 2292 3150
imp 3083 942
imp 3152 89
imp 3151 3153
imp 3154 89
imp 1862 1349
imp 3156 89
imp 3157 89
imp 265 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
= 1128 794
imp 3167 89
imp 532 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 332 3173
imp 3174 89
imp 1163 3175
imp 3176 89
imp 3177 1010
imp 3166 3178
imp 3155 3179
imp 3112 3180
imp 3101 3181
imp 3087 3182
all 3183
all 3184
all 3185
all 3186
all 3187
all 3188
all 3189
imp 1599 3190
all 3191
all 3192
= 59 827
imp 3194 89
all 3195
imp 3196 89
= 1 794
imp 1036 3198
imp 3197 3199
all 3200
imp 3201 89
imp 3060 3202
imp 3203 89
+ 827 1
= 3205 51
imp 3206 89
all 3207
imp 3208 89
imp 3209 2778
= 1374 0
imp 3211 2778
= 769 2752
imp 3213 89
all 3214
imp 3215 89
+ 2757 127
= 17 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3216 3222
imp 3223 89
imp 3224 89
imp 2747 3225
imp 3226 89
imp 3227 89
imp 265 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
= 64 1799
imp 3237 89
imp 3236 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
= 250 827
imp 3244 89
all 3245
imp 3246 89
imp 3211 89
* 827 1
= 3249 5
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3248 3254
imp 3247 3255
imp 3256 89
imp 3243 3257
imp 3258 89
imp 3259 89
imp 3212 3260
imp 3261 89
imp 3262 89
imp 3210 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3204 3268
imp 3204 89
imp 3270 2779
imp 3271 89
imp 3269 3272
imp 3273 89
= 184 1799
imp 3275 89
all 3276
imp 3277 89
imp 3278 2315
all 3279
all 3280
+ 2874 1
s 827
* 3283 5
s 3284
= 3282 3285
imp 3286 89
all 3287
imp 3288 89
* 1 3285
+ 3290 794
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3289 3296
imp 3297 89
imp 3298 89
imp 3281 3299
imp 3300 89
imp 3301 89
imp 265 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 1507 1268
= 328 621
imp 3312 89
all 3313
imp 3314 89
= 7 628
imp 3316 89
all 3317
imp 3318 89
+ 2434 1
= 3320 1374
imp 3321 89
imp 3319 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3315 3327
imp 3328 89
imp 3311 3329
imp 3330 89
imp 3209 1268
imp 2625 1268
= 769 2876
imp 3334 89
all 3335
imp 3336 89
+ 2881 127
= 17 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3337 3343
imp 3344 89
imp 3345 89
imp 2872 3346
imp 3347 89
imp 3348 89
imp 265 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 3051
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3061 3254
imp 3247 3363
imp 3364 89
imp 3362 3365
imp 3366 89
imp 3367 89
imp 3333 3368
imp 3369 89
imp 3370 89
imp 3332 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3204 3376
imp 3270 1049
imp 3378 89
imp 3377 3379
imp 3380 89
+ 667 1
= 3382 1278
imp 3383 89
all 3384
imp 3385 89
+ 1283 285
= 17 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3386 3392
imp 3393 89
imp 3394 89
imp 2357 3395
imp 3396 89
imp 3397 89
imp 265 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
= 1481 827
imp 3407 89
imp 1145 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 602 3413
imp 3414 89
imp 1480 3415
imp 3416 89
imp 3417 1555
imp 3406 3418
imp 3381 3419
imp 3331 3420
imp 3310 3421
imp 3274 3422
= 59 1374
imp 3424 89
all 3425
imp 3426 89
= 1 827
imp 1036 3428
imp 3427 3429
all 3430
imp 3431 89
imp 3247 3432
imp 3433 89
+ 1374 1
= 3435 51
imp 3436 89
all 3437
imp 3438 89
imp 3439 2719
imp 2923 2719
= 184 2728
imp 3442 89
all 3443
imp 3444 89
* 5 2630
s 3446
+ 3447 1
= 3448 291
imp 3449 89
all 3450
imp 3451 89
+ 296 3446
= 142 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3452 3458
imp 3459 89
imp 284 3460
imp 3445 3461
all 3462
all 3463
s 2299
* 3465 5
s 3466
= 769 3467
imp 3468 89
all 3469
imp 3470 89
* 1 3467
+ 3472 127
= 17 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3471 3478
imp 3479 89
imp 3480 89
imp 3464 3481
imp 3482 89
imp 3483 89
imp 265 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 2940
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
* 1374 1
= 3498 5
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 2946 3503
imp 2608 3504
imp 3505 89
imp 3497 3506
imp 3507 89
imp 3508 89
imp 3441 3509
imp 3510 89
imp 3511 89
imp 3440 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3434 3517
imp 3434 89
imp 3519 2778
imp 3520 89
imp 3518 3521
imp 3522 89
+ 3283 1
= 3524 2813
imp 3525 89
all 3526
imp 3527 89
+ 2818 827
= 17 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3528 3534
imp 3535 89
imp 3536 89
imp 3038 3537
imp 3538 89
imp 3539 89
imp 265 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 2779 1507
= 328 628
imp 3550 89
all 3551
imp 3552 89
= 7 794
imp 3554 89
all 3555
imp 3556 89
* 628 621
+ 3558 1
= 3559 1799
imp 3560 89
imp 3557 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3553 3566
imp 3567 89
imp 3549 3568
imp 3569 89
imp 3439 1507
imp 3211 1507
imp 3278 3461
all 3573
all 3574
= 769 3285
imp 3576 89
all 3577
imp 3578 89
+ 3290 127
= 17 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3579 3585
imp 3586 89
imp 3587 89
imp 3575 3588
imp 3589 89
imp 3590 89
imp 265 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 3238
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3248 3503
imp 2608 3605
imp 3606 89
imp 3604 3607
imp 3608 89
imp 3609 89
imp 3572 3610
imp 3611 89
imp 3612 89
imp 3571 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3434 3618
imp 3519 1268
imp 3620 89
imp 3619 3621
imp 3622 89
= 323 1518
imp 3624 89
all 3625
imp 3626 89
+ 1523 142
= 17 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3627 3633
imp 3634 89
imp 3635 89
imp 3117 3636
imp 3637 89
imp 3638 89
imp 265 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
= 1128 1374
imp 3648 89
imp 532 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 332 3654
imp 3655 89
imp 1163 3656
imp 3657 89
imp 3658 1882
imp 3647 3659
imp 3623 3660
imp 3570 3661
imp 3548 3662
imp 3523 3663
all 3664
imp 2803 2625
imp 2683 2840
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 2849
imp 3672 89
imp 3673 89
imp 3666 3674
imp 3675 89
imp 3676 89
imp 2626 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 2619 3682
imp 3683 2721
imp 3684 89
= 2790 2299
imp 3686 89
imp 2788 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 2784 3692
imp 3693 89
imp 2780 3694
imp 3695 89
imp 2990 2377
imp 2979 3697
imp 2965 3698
imp 3696 3699
imp 2777 3700
imp 3685 3701
all 3702
all 3703
= 59 2299
imp 3705 89
all 3706
imp 3707 89
= 1 1799
imp 1036 3709
imp 3708 3710
all 3711
imp 3712 89
imp 2695 3713
imp 3714 89
+ 2299 1
= 3716 51
imp 3717 89
all 3718
imp 3719 89
imp 3720 3211
= 2655 0
imp 3722 3211
= 184 2635
imp 3724 89
all 3725
imp 3726 89
v n17
* 5 3728
s 3729
+ 3730 1
= 3731 291
imp 3732 89
all 3733
imp 3734 89
+ 296 3729
= 142 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3735 3741
imp 3742 89
imp 284 3743
imp 3727 3744
all 3745
all 3746
s 2728
* 3748 5
s 3749
= 769 3750
imp 3751 89
all 3752
imp 3753 89
* 1 3750
+ 3755 127
= 17 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3754 3761
imp 3762 89
imp 3763 89
imp 3747 3764
imp 3765 89
imp 3766 89
imp 265 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
= 64 2728
imp 3776 89
imp 3775 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
= 250 2299
imp 3783 89
all 3784
imp 3785 89
imp 3722 89
* 2299 1
= 3788 5
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3787 3793
imp 3786 3794
imp 3795 89
imp 3782 3796
imp 3797 89
imp 3798 89
imp 3723 3799
imp 3800 89
imp 3801 89
imp 3721 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3715 3807
imp 3715 89
imp 3809 2625
imp 3810 89
imp 3808 3811
imp 3812 89
+ 2750 1
= 3814 3467
imp 3815 89
all 3816
imp 3817 89
+ 3472 1799
= 17 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3818 3824
imp 3825 89
imp 3826 89
imp 3464 3827
imp 3828 89
imp 3829 89
imp 265 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
= 328 827
imp 3839 89
all 3840
imp 3841 89
= 7 1374
imp 3843 89
all 3844
imp 3845 89
* 827 142
+ 3847 1
= 3848 2655
imp 3849 89
imp 3846 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3842 3855
imp 3856 89
imp 3114 3857
imp 3858 89
imp 3720 1049
imp 2803 1049
imp 1512 3744
all 3862
all 3863
imp 3864 1532
imp 3865 89
imp 3866 89
imp 265 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 2840
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 2846 3793
imp 3786 3881
imp 3882 89
imp 3880 3883
imp 3884 89
imp 3885 89
imp 3861 3886
imp 3887 89
imp 3888 89
imp 3860 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3715 3894
imp 3809 942
imp 3896 89
imp 3895 3897
imp 3898 89
imp 947 3461
all 3900
all 3901
imp 3902 1349
imp 3903 89
imp 3904 89
imp 265 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
= 1128 2299
imp 3914 89
imp 532 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 332 3920
imp 3921 89
imp 1163 3922
imp 3923 89
imp 3924 1010
imp 3913 3925
imp 3899 3926
imp 3859 3927
imp 3838 3928
imp 3813 3929
all 3930
all 3931
all 3932
= 59 2655
imp 3934 89
all 3935
imp 3936 89
= 1 2299
imp 1036 3938
imp 3937 3939
all 3940
imp 3941 89
imp 3786 3942
imp 3943 89
+ 2655 1
= 3945 51
imp 3946 89
all 3947
imp 3948 89
imp 3949 2923
= 2728 0
imp 3951 2923
= 184 3728
imp 3953 89
all 3954
imp 3955 89
v n18
* 5 3957
s 3958
+ 3959 1
= 3960 291
imp 3961 89
all 3962
imp 3963 89
+ 296 3958
= 142 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
imp 3964 3970
imp 3971 89
imp 284 3972
imp 3956 3973
all 3974
all 3975
s 2630
* 3977 5
s 3978
= 769 3979
imp 3980 89
all 3981
imp 3982 89
* 1 3979
+ 3984 127
= 17 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3983 3990
imp 3991 89
imp 3992 89
imp 3976 3993
imp 3994 89
imp 3995 89
imp 265 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
= 64 2630
imp 4005 89
imp 4004 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
= 250 2655
imp 4012 89
all 4013
imp 4014 89
imp 3951 89
* 2655 1
= 4017 5
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4016 4022
imp 4015 4023
imp 4024 89
imp 4011 4025
imp 4026 89
imp 4027 89
imp 3952 4028
imp 4029 89
imp 4030 89
imp 3950 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 3944 4036
imp 3944 89
imp 4038 3211
imp 4039 89
imp 4037 4040
imp 4041 89
= 2873 2658
imp 4043 89
all 4044
imp 4045 89
+ 2663 628
= 17 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4046 4052
imp 4053 89
imp 4054 89
imp 2654 4055
imp 4056 89
imp 4057 89
imp 265 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
= 2910 2728
imp 4067 89
imp 2909 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 2905 4073
imp 4074 89
imp 1798 4075
imp 4076 89
imp 3949 1049
imp 3722 1049
imp 1512 3973
all 4080
all 4081
imp 4082 1532
imp 4083 89
imp 4084 89
imp 265 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 3777
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 3787 4022
imp 4015 4099
imp 4100 89
imp 4098 4101
imp 4102 89
imp 4103 89
imp 4079 4104
imp 4105 89
imp 4106 89
imp 4078 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 3944 4112
imp 4038 942
imp 4114 89
imp 4113 4115
imp 4116 89
imp 947 2651
all 4118
all 4119
imp 4120 1349
imp 4121 89
imp 4122 89
imp 265 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
= 1128 2655
imp 4132 89
imp 532 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 332 4138
imp 4139 89
imp 1163 4140
imp 4141 89
imp 4142 1010
imp 4131 4143
imp 4117 4144
imp 4077 4145
imp 4066 4146
imp 4042 4147
all 4148
all 4149
all 4150
all 4151
= 59 2728
imp 4153 89
all 4154
imp 4155 89
= 1 2655
imp 1036 4157
imp 4156 4158
all 4159
imp 4160 89
imp 4015 4161
imp 4162 89
+ 2728 1
= 4164 51
imp 4165 89
all 4166
imp 4167 89
imp 4168 2779
= 2630 0
imp 4170 2779
v n19
* 5 4172
s 4173
+ 4174 1
= 4175 291
imp 4176 89
all 4177
imp 4178 89
+ 296 4173
= 142 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4179 4185
imp 4186 89
imp 284 4187
imp 2808 4188
all 4189
all 4190
imp 4191 2827
imp 4192 89
imp 4193 89
imp 265 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
= 64 2635
imp 4203 89
imp 4202 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
= 250 2728
imp 4210 89
all 4211
imp 4212 89
imp 4170 89
* 2728 1
= 4215 5
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4214 4220
imp 4213 4221
imp 4222 89
imp 4209 4223
imp 4224 89
imp 4225 89
imp 4171 4226
imp 4227 89
imp 4228 89
imp 4169 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4163 4234
imp 4163 89
imp 4236 1507
imp 4237 89
imp 4235 4238
imp 4239 89
imp 2869 3744
all 4241
all 4242
imp 4243 2890
imp 4244 89
imp 4245 89
imp 265 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
= 2910 2630
imp 4255 89
imp 2909 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 2905 4261
imp 4262 89
imp 1798 4263
imp 4264 89
imp 4168 1049
imp 3951 1049
imp 1512 4188
all 4268
all 4269
imp 4270 1532
imp 4271 89
imp 4272 89
imp 265 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 4006
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4016 4220
imp 4213 4287
imp 4288 89
imp 4286 4289
imp 4290 89
imp 4291 89
imp 4267 4292
imp 4293 89
imp 4294 89
imp 4266 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4163 4300
imp 4236 942
imp 4302 89
imp 4301 4303
imp 4304 89
imp 947 3744
all 4306
all 4307
imp 4308 1349
imp 4309 89
imp 4310 89
imp 265 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
= 1128 2728
imp 4320 89
imp 532 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 332 4326
imp 4327 89
imp 1163 4328
imp 4329 89
imp 4330 1010
imp 4319 4331
imp 4305 4332
imp 4265 4333
imp 4254 4334
imp 4240 4335
all 4336
all 4337
all 4338
all 4339
all 4340
= 2635 0
imp 4342 2779
= 64 3728
imp 4344 89
imp 3049 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4342 89
imp 4351 3067
imp 3060 4352
imp 4353 89
imp 4350 4354
imp 4355 89
imp 4356 89
imp 4343 4357
imp 4358 89
imp 4359 89
imp 3018 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 2292 4365
imp 4366 3085
imp 4367 89
= 2910 2635
imp 4369 89
imp 2909 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 2905 4375
imp 4376 89
imp 1798 4377
imp 4378 89
imp 4170 1049
imp 3128 4204
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4214 3067
imp 3060 4386
imp 4387 89
imp 4385 4388
imp 4389 89
imp 4390 89
imp 4380 4391
imp 4392 89
imp 4393 89
imp 3113 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 2292 4399
imp 4400 3153
imp 4401 89
= 1128 2630
imp 4403 89
imp 532 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 332 4409
imp 4410 89
imp 1163 4411
imp 4412 89
imp 4413 1010
imp 3166 4414
imp 4402 4415
imp 4379 4416
imp 3101 4417
imp 4368 4418
all 4419
all 4420
all 4421
all 4422
all 4423
all 4424
= 3249 794
imp 4426 89
all 4427
imp 4428 89
= 3728 0
imp 4430 2779
= 64 3957
imp 4432 89
imp 3049 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4430 89
imp 4439 3067
imp 3060 4440
imp 4441 89
imp 4438 4442
imp 4443 89
imp 4444 89
imp 4431 4445
imp 4446 89
imp 4447 89
imp 3018 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 2292 4453
imp 4454 3085
imp 4455 89
= 2910 3728
imp 4457 89
imp 2909 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 2905 4463
imp 4464 89
imp 1798 4465
imp 4466 89
imp 4467 3180
imp 3101 4468
imp 4456 4469
all 4470
all 4471
all 4472
all 4473
all 4474
all 4475
all 4476
imp 3502 4477
hyp
spec 3192 794 4479
spec 4478 628 4480
mp 4429 4481 4479
spec 4425 621 4482
spec 4341 285 4483
spec 4152 142 4484
spec 3933 127 4485
spec 3704 17 4486
spec 3665 5 4487
spec 3423 1 4488
mp 3087 4489 4479
mp 3101 4490 4479
mp 3112 4491 4479
mp 3155 4492 4479
mp 3166 4493 4479
mp 3177 4494 4479
intro 4495
intro 4496
intro 4497
intro 4498
intro 4499
intro 4500
gen 4501
gen 4502
gen 4503
gen 4504
gen 4505
gen 4506
intro 4507
gen 4508
gen 4509
gen 4510
intro 4511
imp 3439 940
imp 3902 982
imp 4514 89
imp 4515 89
imp 265 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 995
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 1005 3503
imp 2608 4530
imp 4531 89
imp 4529 4532
imp 4533 89
imp 4534 89
imp 943 4535
imp 4536 89
imp 4537 89
imp 4513 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 3434 4543
imp 3519 206
imp 4545 89
imp 4544 4546
imp 4547 89
imp 4548 89
all 4549
spec 1121 1 4479
spec 1120 628 4551
imp 787 2744
all 4553
all 4554
imp 4555 881
imp 4556 89
imp 4557 89
imp 265 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 787 3461
all 4569
all 4570
imp 4571 881
imp 4572 89
imp 4573 89
imp 265 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
spec 1126 794 4479
spec 4585 1 4586
= 2337 142
imp 4588 89
all 4589
imp 4590 89
= 1128 142
imp 4592 89
imp 532 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 332 4598
imp 4599 89
imp 1163 4600
imp 4601 89
imp 4602 89
all 4603
imp 1587 89
all 4605
imp 4606 89
spec 1171 17 4479
spec 4607 1 4608
= 3062 285
imp 4610 89
all 4611
imp 4612 89
spec 4611 1 4479
= 1 285
imp 3875 1305
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 1311 3793
imp 3786 4621
imp 4622 89
imp 4620 4623
imp 4624 89
imp 4625 89
imp 1798 4626
imp 4627 89
imp 4628 89
imp 3860 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 3715 4634
imp 4635 3897
imp 4636 89
imp 2719 2778
* 827 794
+ 4639 1
= 4640 2655
imp 4641 89
imp 3846 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 3842 4647
imp 4648 89
imp 4638 4649
imp 4650 89
* 2655 142
= 3320 4652
imp 4653 89
imp 3319 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 3315 4659
imp 4660 89
imp 3311 4661
imp 4662 89
imp 3575 3299
imp 4664 89
imp 4665 89
imp 265 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 3720 2778
= 4652 0
imp 4676 2778
imp 2727 3744
all 4678
all 4679
imp 4680 3225
imp 4681 89
imp 4682 89
imp 265 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
* 2728 285
= 64 4692
imp 4693 89
imp 4691 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4676 89
imp 4700 3793
imp 3786 4701
imp 4702 89
imp 4699 4703
imp 4704 89
imp 4705 89
imp 4677 4706
imp 4707 89
imp 4708 89
imp 4675 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 3715 4714
imp 3809 2779
imp 4716 89
imp 4715 4717
imp 4718 89
imp 3949 2719
= 4692 0
imp 4721 2719
imp 3445 3973
all 4723
all 4724
imp 4725 3481
imp 4726 89
imp 4727 89
imp 265 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
* 2630 621
= 64 4737
imp 4738 89
imp 4736 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4721 89
imp 4745 4022
imp 4015 4746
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
imp 3944 4759
imp 4038 2778
imp 4761 89
imp 4760 4762
imp 4763 89
imp 2811 3537
imp 4765 89
imp 4766 89
imp 265 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
= 3559 4692
imp 4776 89
imp 3557 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 3553 4782
imp 4783 89
imp 3549 4784
imp 4785 89
+ 3465 1
= 4787 2658
imp 4788 89
all 4789
imp 4790 89
+ 2663 2299
= 17 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4791 4797
imp 4798 89
imp 4799 89
imp 2654 4800
imp 4801 89
imp 4802 89
imp 265 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 2625 2719
= 328 1374
imp 4813 89
all 4814
imp 4815 89
= 7 1799
imp 4817 89
all 4818
imp 4819 89
* 1374 827
+ 4821 1
= 4822 2728
imp 4823 89
imp 4820 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4816 4829
imp 4830 89
imp 4812 4831
imp 4832 89
imp 3949 1268
imp 2869 3973
all 4835
all 4836
imp 4837 3346
imp 4838 89
imp 4839 89
imp 265 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 1545
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 1551 4022
imp 4015 4854
imp 4855 89
imp 4853 4856
imp 4857 89
imp 4858 89
imp 3311 4859
imp 4860 89
imp 4861 89
imp 4834 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 3944 4867
imp 4038 1049
imp 4869 89
imp 4868 4870
imp 4871 89
imp 1273 2651
all 4873
all 4874
imp 4875 3395
imp 4876 89
imp 4877 89
imp 265 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
= 1481 285
imp 4887 89
imp 1145 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 602 4893
imp 4894 89
imp 1480 4895
imp 4896 89
= 285 3062
imp 4897 4898
imp 4886 4899
imp 4872 4900
imp 4833 4901
imp 4811 4902
imp 4042 4903
imp 4786 4904
imp 4775 4905
imp 4764 4906
imp 4168 2625
= 4737 0
imp 4909 2625
imp 2634 4188
all 4911
all 4912
imp 4913 2672
imp 4914 89
imp 4915 89
imp 265 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
* 2635 628
= 64 4925
imp 4926 89
imp 4924 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4909 89
imp 4933 4220
imp 4213 4934
imp 4935 89
imp 4932 4936
imp 4937 89
imp 4938 89
imp 4910 4939
imp 4940 89
imp 4941 89
imp 4908 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4163 4947
imp 4236 2719
imp 4949 89
imp 4948 4950
imp 4951 89
imp 4680 2766
imp 4953 89
imp 4954 89
imp 265 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
= 2790 4737
imp 4964 89
imp 2788 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 2784 4970
imp 4971 89
imp 2780 4972
imp 4973 89
imp 4168 2803
imp 4170 2803
= 184 3957
imp 4977 89
all 4978
imp 4979 89
imp 4980 4188
all 4981
all 4982
s 2635
* 4984 5
s 4985
= 769 4986
imp 4987 89
all 4988
imp 4989 89
* 1 4986
+ 4991 127
= 17 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4990 4997
imp 4998 89
imp 4999 89
imp 4983 5000
imp 5001 89
imp 5002 89
imp 265 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 4204
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 4223
imp 5017 89
imp 5018 89
imp 4976 5019
imp 5020 89
imp 5021 89
imp 4975 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 4163 5027
imp 4236 2923
imp 5029 89
imp 5028 5030
imp 5031 89
+ 2656 1
= 5033 3750
imp 5034 89
all 5035
imp 5036 89
+ 3755 2655
= 17 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 5037 5043
imp 5044 89
imp 5045 89
imp 3747 5046
imp 5047 89
imp 5048 89
imp 265 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 3211 2625
= 328 1799
imp 5059 89
all 5060
imp 5061 89
= 7 2299
imp 5063 89
all 5064
imp 5065 89
* 1799 1374
+ 5067 1
= 5068 2630
imp 5069 89
imp 5066 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5062 5075
imp 5076 89
imp 5058 5077
imp 5078 89
imp 4168 1507
imp 3278 4188
all 5081
all 5082
imp 5083 3588
imp 5084 89
imp 5085 89
imp 265 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
= 64 628
imp 5095 89
imp 5094 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 2779 89
imp 5102 4220
imp 4213 5103
imp 5104 89
imp 5101 5105
imp 5106 89
imp 5107 89
imp 3549 5108
imp 5109 89
imp 5110 89
imp 5080 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 4163 5116
imp 4236 1268
imp 5118 89
imp 5117 5119
imp 5120 89
imp 3864 3636
imp 5122 89
imp 5123 89
imp 265 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
= 1128 621
imp 5133 89
imp 532 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 332 5139
imp 5140 89
imp 1163 5141
imp 5142 89
= 621 3249
imp 5143 5144
imp 5132 5145
imp 5121 5146
imp 5079 5147
imp 5057 5148
imp 5032 5149
imp 4974 5150
imp 4963 5151
imp 4952 5152
all 5153
= 59 2630
imp 5155 89
all 5156
imp 5157 89
= 1 2728
imp 1036 5159
imp 5158 5160
all 5161
imp 5162 89
imp 4213 5163
imp 5164 89
+ 2630 1
= 5166 51
imp 5167 89
all 5168
imp 5169 89
imp 5170 3211
= 4925 0
imp 5172 3211
v n20
* 5 5174
s 5175
+ 5176 1
= 5177 291
imp 5178 89
all 5179
imp 5180 89
+ 296 5175
= 142 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5181 5187
imp 5188 89
imp 284 5189
imp 3727 5190
all 5191
all 5192
imp 5193 3764
imp 5194 89
imp 5195 89
imp 265 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
* 3728 794
= 64 5205
imp 5206 89
imp 5204 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
= 250 2630
imp 5213 89
all 5214
imp 5215 89
imp 5172 89
* 2630 1
= 5218 5
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
imp 5217 5223
imp 5216 5224
imp 5225 89
imp 5212 5226
imp 5227 89
imp 5228 89
imp 5173 5229
imp 5230 89
imp 5231 89
imp 5171 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5165 5237
imp 5165 89
imp 5239 2625
imp 5240 89
imp 5238 5241
imp 5242 89
imp 4725 3827
imp 5244 89
imp 5245 89
imp 265 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
= 4640 4925
imp 5255 89
imp 3846 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 3842 5261
imp 5262 89
imp 4638 5263
imp 5264 89
imp 5170 3722
imp 4342 3722
= 184 4172
imp 5268 89
all 5269
imp 5270 89
imp 5271 5190
all 5272
all 5273
s 3728
* 5275 5
s 5276
= 769 5277
imp 5278 89
all 5279
imp 5280 89
* 1 5277
+ 5282 127
= 17 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 5281 5288
imp 5289 89
imp 5290 89
imp 5274 5291
imp 5292 89
imp 5293 89
imp 265 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 4345
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 4351 5223
imp 5216 5308
imp 5309 89
imp 5307 5310
imp 5311 89
imp 5312 89
imp 5267 5313
imp 5314 89
imp 5315 89
imp 5266 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5165 5321
imp 5239 2803
imp 5323 89
imp 5322 5324
imp 5325 89
+ 3748 1
= 5327 3979
imp 5328 89
all 5329
imp 5330 89
+ 3984 2728
= 17 5332
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 5331 5337
imp 5338 89
imp 5339 89
imp 3976 5340
imp 5341 89
imp 5342 89
imp 265 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 2923 3211
= 328 2299
imp 5353 89
all 5354
imp 5355 89
= 7 2655
imp 5357 89
all 5358
imp 5359 89
+ 2627 1
= 5361 2635
imp 5362 89
imp 5360 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5356 5368
imp 5369 89
imp 5352 5370
imp 5371 89
imp 5170 1049
imp 2778 1049
imp 1512 5190
all 5375
all 5376
imp 5377 1532
imp 5378 89
imp 5379 89
imp 265 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
= 64 794
imp 5389 89
imp 5388 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 2778 89
imp 5396 5223
imp 5216 5397
imp 5398 89
imp 5395 5399
imp 5400 89
imp 5401 89
imp 5374 5402
imp 5403 89
imp 5404 89
imp 5373 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5165 5410
imp 5239 942
imp 5412 89
imp 5411 5413
imp 5414 89
imp 947 3973
all 5416
all 5417
imp 5418 1349
imp 5419 89
imp 5420 89
imp 265 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
= 1128 628
imp 5430 89
imp 532 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 332 5436
imp 5437 89
imp 1163 5438
imp 5439 89
= 628 3498
imp 5440 5441
imp 5429 5442
imp 5415 5443
imp 5372 5444
imp 5351 5445
imp 5326 5446
imp 5265 5447
imp 5254 5448
imp 5243 5449
all 5450
all 5451
= 59 2635
imp 5453 89
all 5454
imp 5455 89
= 1 2630
imp 1036 5457
imp 5456 5458
all 5459
imp 5460 89
imp 5216 5461
imp 5462 89
+ 2635 1
= 5464 51
imp 5465 89
all 5466
imp 5467 89
imp 5468 2923
= 5205 0
imp 5470 2923
v n21
* 5 5472
s 5473
+ 5474 1
= 5475 291
imp 5476 89
all 5477
imp 5478 89
+ 296 5473
= 142 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 5479 5485
imp 5486 89
imp 284 5487
imp 3956 5488
all 5489
all 5490
imp 5491 3993
imp 5492 89
imp 5493 89
imp 265 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
* 3957 827
= 64 5503
imp 5504 89
imp 5502 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
= 250 2635
imp 5511 89
all 5512
imp 5513 89
imp 5470 89
* 2635 1
= 5516 5
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5515 5521
imp 5514 5522
imp 5523 89
imp 5510 5524
imp 5525 89
imp 5526 89
imp 5471 5527
imp 5528 89
imp 5529 89
imp 5469 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5463 5535
imp 5463 89
imp 5537 3211
imp 5538 89
imp 5536 5539
imp 5540 89
imp 4913 4800
imp 5542 89
imp 5543 89
imp 265 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
= 4822 5205
imp 5553 89
imp 4820 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 4816 5559
imp 5560 89
imp 4812 5561
imp 5562 89
imp 5468 3951
imp 4430 3951
= 184 5174
imp 5566 89
all 5567
imp 5568 89
imp 5569 5488
all 5570
all 5571
s 3957
* 5573 5
s 5574
= 769 5575
imp 5576 89
all 5577
imp 5578 89
* 1 5575
+ 5580 127
= 17 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5579 5586
imp 5587 89
imp 5588 89
imp 5572 5589
imp 5590 89
imp 5591 89
imp 265 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 4433
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 4439 5521
imp 5514 5606
imp 5607 89
imp 5605 5608
imp 5609 89
imp 5610 89
imp 5565 5611
imp 5612 89
imp 5613 89
imp 5564 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5463 5619
imp 5537 3722
imp 5621 89
imp 5620 5622
imp 5623 89
+ 3977 1
= 5625 4986
imp 5626 89
all 5627
imp 5628 89
+ 4991 2630
= 17 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5629 5635
imp 5636 89
imp 5637 89
imp 4983 5638
imp 5639 89
imp 5640 89
imp 265 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
= 328 2655
imp 5650 89
all 5651
imp 5652 89
= 7 2728
imp 5654 89
all 5655
imp 5656 89
+ 4652 1
= 5658 3728
imp 5659 89
imp 5657 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5653 5665
imp 5666 89
imp 3861 5667
imp 5668 89
imp 5468 1049
imp 1512 5488
all 5671
all 5672
imp 5673 1532
imp 5674 89
imp 5675 89
imp 265 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 3130
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 3136 5521
imp 5514 5690
imp 5691 89
imp 5689 5692
imp 5693 89
imp 5694 89
imp 3114 5695
imp 5696 89
imp 5697 89
imp 5670 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5463 5703
imp 5537 942
imp 5705 89
imp 5704 5706
imp 5707 89
imp 947 4188
all 5709
all 5710
imp 5711 1349
imp 5712 89
imp 5713 89
imp 265 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
= 794 370
imp 3177 5723
imp 5722 5724
imp 5708 5725
imp 5669 5726
imp 5649 5727
imp 5624 5728
imp 5563 5729
imp 5552 5730
imp 5541 5731
all 5732
all 5733
all 5734
= 59 3728
imp 5736 89
all 5737
imp 5738 89
= 1 2635
imp 1036 5740
imp 5739 5741
all 5742
imp 5743 89
imp 5514 5744
imp 5745 89
+ 3728 1
= 5747 51
imp 5748 89
all 5749
imp 5750 89
imp 5751 2803
= 5503 0
imp 5753 2803
v n22
* 5 5755
s 5756
+ 5757 1
= 5758 291
imp 5759 89
all 5760
imp 5761 89
+ 296 5756
= 142 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5762 5768
imp 5769 89
imp 284 5770
imp 4980 5771
all 5772
all 5773
imp 5774 5000
imp 5775 89
imp 5776 89
imp 265 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
* 4172 1374
= 64 5786
imp 5787 89
imp 5785 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
= 250 3728
imp 5794 89
all 5795
imp 5796 89
imp 5753 89
* 3728 1
= 5799 5
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5798 5804
imp 5797 5805
imp 5806 89
imp 5793 5807
imp 5808 89
imp 5809 89
imp 5754 5810
imp 5811 89
imp 5812 89
imp 5752 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5746 5818
imp 5746 89
imp 5820 2923
imp 5821 89
imp 5819 5822
imp 5823 89
imp 5193 5046
imp 5825 89
imp 5826 89
imp 265 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
= 5068 5503
imp 5836 89
imp 5066 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5062 5842
imp 5843 89
imp 5058 5844
imp 5845 89
imp 5751 4170
= 3957 0
imp 5848 4170
= 184 5472
imp 5850 89
all 5851
imp 5852 89
imp 5853 5771
all 5854
all 5855
s 4172
* 5857 5
s 5858
= 769 5859
imp 5860 89
all 5861
imp 5862 89
* 1 5859
+ 5864 127
= 17 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5863 5870
imp 5871 89
imp 5872 89
imp 5856 5873
imp 5874 89
imp 5875 89
imp 265 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
= 64 4172
imp 5885 89
imp 5884 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5848 89
imp 5892 5804
imp 5797 5893
imp 5894 89
imp 5891 5895
imp 5896 89
imp 5897 89
imp 5849 5898
imp 5899 89
imp 5900 89
imp 5847 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5746 5906
imp 5820 3951
imp 5908 89
imp 5907 5909
imp 5910 89
= 2873 5277
imp 5912 89
all 5913
imp 5914 89
+ 5282 628
= 17 5916
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 5915 5921
imp 5922 89
imp 5923 89
imp 5274 5924
imp 5925 89
imp 5926 89
imp 265 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
= 2910 3957
imp 5936 89
imp 2909 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 2905 5942
imp 5943 89
imp 1798 5944
imp 5945 89
imp 5751 1049
imp 2625 1049
imp 1512 5771
all 5949
all 5950
imp 5951 1532
imp 5952 89
imp 5953 89
imp 265 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 3051
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 3061 5804
imp 5797 5968
imp 5969 89
imp 5967 5970
imp 5971 89
imp 5972 89
imp 5948 5973
imp 5974 89
imp 5975 89
imp 5947 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5746 5981
imp 5820 942
imp 5983 89
imp 5982 5984
imp 5985 89
imp 947 5190
all 5987
all 5988
imp 5989 1349
imp 5990 89
imp 5991 89
imp 265 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
= 1128 827
imp 6001 89
imp 532 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 332 6007
imp 6008 89
imp 1163 6009
imp 6010 89
= 827 370
imp 6011 6012
imp 6000 6013
imp 5986 6014
imp 5946 6015
imp 5935 6016
imp 5911 6017
imp 5846 6018
imp 5835 6019
imp 5824 6020
all 6021
all 6022
all 6023
all 6024
= 59 3957
imp 6026 89
all 6027
imp 6028 89
= 1 3728
imp 1036 6030
imp 6029 6031
all 6032
imp 6033 89
imp 5797 6034
imp 6035 89
+ 3957 1
= 6037 51
imp 6038 89
all 6039
imp 6040 89
imp 6041 3722
= 5786 0
imp 6043 3722
v n23
* 5 6045
s 6046
+ 6047 1
= 6048 291
imp 6049 89
all 6050
imp 6051 89
+ 296 6046
= 142 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6052 6058
imp 6059 89
imp 284 6060
imp 5271 6061
all 6062
all 6063
imp 6064 5291
imp 6065 89
imp 6066 89
imp 265 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
* 5174 1799
= 64 6076
imp 6077 89
imp 6075 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
= 250 3957
imp 6084 89
all 6085
imp 6086 89
imp 6043 89
* 3957 1
= 6089 5
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6088 6094
imp 6087 6095
imp 6096 89
imp 6083 6097
imp 6098 89
imp 6099 89
imp 6044 6100
imp 6101 89
imp 6102 89
imp 6042 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6036 6108
imp 6036 89
imp 6110 2803
imp 6111 89
imp 6109 6112
imp 6113 89
imp 5491 5340
imp 6115 89
imp 6116 89
imp 265 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
= 5361 5786
imp 6126 89
imp 5360 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 5356 6132
imp 6133 89
imp 5352 6134
imp 6135 89
imp 6041 2779
= 4172 0
imp 6138 2779
imp 2808 6061
all 6140
all 6141
imp 6142 2827
imp 6143 89
imp 6144 89
imp 265 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
= 64 5174
imp 6154 89
imp 6153 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6138 89
imp 6161 6094
imp 6087 6162
imp 6163 89
imp 6160 6164
imp 6165 89
imp 6166 89
imp 6139 6167
imp 6168 89
imp 6169 89
imp 6137 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6036 6175
imp 6110 1507
imp 6177 89
imp 6176 6178
imp 6179 89
imp 2869 5488
all 6181
all 6182
imp 6183 2890
imp 6184 89
imp 6185 89
imp 265 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
= 2910 4172
imp 6195 89
imp 2909 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 2905 6201
imp 6202 89
imp 1798 6203
imp 6204 89
imp 6041 1049
imp 3211 1049
imp 1512 6061
all 6208
all 6209
imp 6210 1532
imp 6211 89
imp 6212 89
imp 265 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 3238
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 3248 6094
imp 6087 6227
imp 6228 89
imp 6226 6229
imp 6230 89
imp 6231 89
imp 6207 6232
imp 6233 89
imp 6234 89
imp 6206 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6036 6240
imp 6110 942
imp 6242 89
imp 6241 6243
imp 6244 89
imp 947 5488
all 6246
all 6247
imp 6248 1349
imp 6249 89
imp 6250 89
imp 265 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
= 1374 370
imp 3658 6260
imp 6259 6261
imp 6245 6262
imp 6205 6263
imp 6194 6264
imp 6180 6265
imp 6136 6266
imp 6125 6267
imp 6114 6268
all 6269
all 6270
all 6271
all 6272
all 6273
= 59 4172
imp 6275 89
all 6276
imp 6277 89
= 1 3957
imp 1036 6279
imp 6278 6280
all 6281
imp 6282 89
imp 6087 6283
imp 6284 89
+ 4172 1
= 6286 51
imp 6287 89
all 6288
imp 6289 89
imp 6290 3951
= 6076 0
imp 6292 3951
v n24
* 5 6294
s 6295
+ 6296 1
= 6297 291
imp 6298 89
all 6299
imp 6300 89
+ 296 6295
= 142 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6301 6307
imp 6308 89
imp 284 6309
imp 5569 6310
all 6311
all 6312
imp 6313 5589
imp 6314 89
imp 6315 89
imp 265 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
* 5472 2299
= 64 6325
imp 6326 89
imp 6324 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
= 250 4172
imp 6333 89
all 6334
imp 6335 89
imp 6292 89
* 4172 1
= 6338 5
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 6337 6343
imp 6336 6344
imp 6345 89
imp 6332 6346
imp 6347 89
imp 6348 89
imp 6293 6349
imp 6350 89
imp 6351 89
imp 6291 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6285 6357
imp 6285 89
imp 6359 3722
imp 6360 89
imp 6358 6361
imp 6362 89
imp 5774 5638
imp 6364 89
imp 6365 89
imp 265 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
* 2655 628
+ 6375 1
= 6376 6076
imp 6377 89
imp 5657 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 5653 6383
imp 6384 89
imp 2804 6385
imp 6386 89
imp 6290 2779
= 5174 0
imp 6389 2779
imp 2808 6310
all 6391
all 6392
imp 6393 2827
imp 6394 89
imp 6395 89
imp 265 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
= 64 5472
imp 6405 89
imp 6404 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6389 89
imp 6412 6343
imp 6336 6413
imp 6414 89
imp 6411 6415
imp 6416 89
imp 6417 89
imp 6390 6418
imp 6419 89
imp 6420 89
imp 6388 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6285 6426
imp 6359 1507
imp 6428 89
imp 6427 6429
imp 6430 89
imp 2869 5771
all 6432
all 6433
imp 6434 2890
imp 6435 89
imp 6436 89
imp 265 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
= 2910 5174
imp 6446 89
imp 2909 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 2905 6452
imp 6453 89
imp 1798 6454
imp 6455 89
imp 6290 1049
imp 1512 6310
all 6458
all 6459
imp 6460 1532
imp 6461 89
imp 6462 89
imp 265 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 2940
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 2946 6343
imp 6336 6477
imp 6478 89
imp 6476 6479
imp 6480 89
imp 6481 89
imp 2924 6482
imp 6483 89
imp 6484 89
imp 6457 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6285 6490
imp 6359 942
imp 6492 89
imp 6491 6493
imp 6494 89
imp 947 5771
all 6496
all 6497
imp 6498 1349
imp 6499 89
imp 6500 89
imp 265 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 2992
imp 6495 6510
imp 6456 6511
imp 6445 6512
imp 6431 6513
imp 6387 6514
imp 6374 6515
imp 6363 6516
all 6517
all 6518
all 6519
all 6520
all 6521
all 6522
= 59 5174
imp 6524 89
all 6525
imp 6526 89
= 1 4172
imp 1036 6528
imp 6527 6529
all 6530
imp 6531 89
imp 6336 6532
imp 6533 89
+ 5174 1
= 6535 51
imp 6536 89
all 6537
imp 6538 89
imp 6539 4170
= 6325 0
imp 6541 4170
v n25
* 5 6543
s 6544
+ 6545 1
= 6546 291
imp 6547 89
all 6548
imp 6549 89
+ 296 6544
= 142 6551
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 6550 6556
imp 6557 89
imp 284 6558
imp 5853 6559
all 6560
all 6561
imp 6562 5873
imp 6563 89
imp 6564 89
imp 265 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
* 5755 2655
= 64 6574
imp 6575 89
imp 6573 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
= 250 5174
imp 6582 89
all 6583
imp 6584 89
imp 6541 89
* 5174 1
= 6587 5
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6586 6592
imp 6585 6593
imp 6594 89
imp 6581 6595
imp 6596 89
imp 6597 89
imp 6542 6598
imp 6599 89
imp 6600 89
imp 6540 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6534 6606
imp 6534 89
imp 6608 3951
imp 6609 89
imp 6607 6610
imp 6611 89
= 2749 5277
imp 6613 89
all 6614
imp 6615 89
+ 5282 1374
= 17 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6616 6622
imp 6623 89
imp 6624 89
imp 6064 6625
imp 6626 89
imp 6627 89
imp 265 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
= 2790 6325
imp 6637 89
imp 2788 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 2784 6643
imp 6644 89
imp 2780 6645
imp 6646 89
imp 6539 2779
= 5472 0
imp 6649 2779
imp 2808 6559
all 6651
all 6652
imp 6653 2827
imp 6654 89
imp 6655 89
imp 265 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
= 64 5755
imp 6665 89
imp 6664 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6649 89
imp 6672 6592
imp 6585 6673
imp 6674 89
imp 6671 6675
imp 6676 89
imp 6677 89
imp 6650 6678
imp 6679 89
imp 6680 89
imp 6648 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6534 6686
imp 6608 1507
imp 6688 89
imp 6687 6689
imp 6690 89
imp 2869 6061
all 6692
all 6693
imp 6694 2890
imp 6695 89
imp 6696 89
imp 265 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
= 2910 5472
imp 6706 89
imp 2909 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 2905 6712
imp 6713 89
imp 1798 6714
imp 6715 89
imp 6539 1049
imp 1512 6559
all 6718
all 6719
imp 6720 1532
imp 6721 89
imp 6722 89
imp 265 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6731 2840
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 2846 6592
imp 6585 6737
imp 6738 89
imp 6736 6739
imp 6740 89
imp 6741 89
imp 3861 6742
imp 6743 89
imp 6744 89
imp 6717 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6534 6750
imp 6608 942
imp 6752 89
imp 6751 6753
imp 6754 89
imp 947 6061
all 6756
all 6757
imp 6758 1349
imp 6759 89
imp 6760 89
imp 265 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 3924 2991
imp 6769 6770
imp 6755 6771
imp 6716 6772
imp 6705 6773
imp 6691 6774
imp 6647 6775
imp 6636 6776
imp 6612 6777
all 6778
all 6779
all 6780
all 6781
all 6782
all 6783
all 6784
= 59 5472
imp 6786 89
all 6787
imp 6788 89
= 1 5174
imp 1036 6790
imp 6789 6791
all 6792
imp 6793 89
imp 6585 6794
imp 6795 89
+ 5472 1
= 6797 51
imp 6798 89
all 6799
imp 6800 89
imp 6801 2625
= 6574 0
imp 6803 2625
v n26
* 5 6805
s 6806
+ 6807 1
= 6808 291
imp 6809 89
all 6810
imp 6811 89
+ 296 6806
= 142 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6812 6818
imp 6819 89
imp 284 6820
imp 2634 6821
all 6822
all 6823
imp 6824 2672
imp 6825 89
imp 6826 89
imp 265 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
* 6045 2728
= 64 6836
imp 6837 89
imp 6835 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
= 250 5472
imp 6844 89
all 6845
imp 6846 89
imp 6803 89
* 5472 1
= 6849 5
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 6848 6854
imp 6847 6855
imp 6856 89
imp 6843 6857
imp 6858 89
imp 6859 89
imp 6804 6860
imp 6861 89
imp 6862 89
imp 6802 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6796 6868
imp 6796 89
imp 6870 2719
imp 6871 89
imp 6869 6872
imp 6873 89
imp 2727 6310
all 6875
all 6876
imp 6877 2766
imp 6878 89
imp 6879 89
imp 265 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
= 2790 6574
imp 6889 89
imp 2788 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 2784 6895
imp 6896 89
imp 2780 6897
imp 6898 89
imp 6801 2779
= 5755 0
imp 6901 2779
imp 2808 6821
all 6903
all 6904
imp 6905 2827
imp 6906 89
imp 6907 89
imp 265 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
= 64 6045
imp 6917 89
imp 6916 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6901 89
imp 6924 6854
imp 6847 6925
imp 6926 89
imp 6923 6927
imp 6928 89
imp 6929 89
imp 6902 6930
imp 6931 89
imp 6932 89
imp 6900 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6796 6938
imp 6870 1507
imp 6940 89
imp 6939 6941
imp 6942 89
imp 2869 6310
all 6944
all 6945
imp 6946 2890
imp 6947 89
imp 6948 89
imp 265 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
= 2910 5755
imp 6958 89
imp 2909 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 2905 6964
imp 6965 89
imp 1798 6966
imp 6967 89
imp 6801 1049
imp 1512 6821
all 6970
all 6971
imp 6972 1532
imp 6973 89
imp 6974 89
imp 265 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 3777
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 3787 6854
imp 6847 6989
imp 6990 89
imp 6988 6991
imp 6992 89
imp 6993 89
imp 4079 6994
imp 6995 89
imp 6996 89
imp 6969 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 6796 7002
imp 6870 942
imp 7004 89
imp 7003 7005
imp 7006 89
imp 947 6310
all 7008
all 7009
imp 7010 1349
imp 7011 89
imp 7012 89
imp 265 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 4142 2991
imp 7021 7022
imp 7007 7023
imp 6968 7024
imp 6957 7025
imp 6943 7026
imp 6899 7027
imp 6888 7028
imp 6874 7029
all 7030
all 7031
all 7032
all 7033
all 7034
all 7035
all 7036
all 7037
= 6836 0
imp 7039 2625
* 6294 2630
= 64 7041
imp 7042 89
imp 2683 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7039 89
imp 7049 2702
imp 2695 7050
imp 7051 89
imp 7048 7052
imp 7053 89
imp 7054 89
imp 7040 7055
imp 7056 89
imp 7057 89
imp 2626 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 2619 7063
imp 7064 2721
imp 7065 89
= 2790 6836
imp 7067 89
imp 2788 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 2784 7073
imp 7074 89
imp 2780 7075
imp 7076 89
= 6045 0
imp 7078 2779
= 64 6294
imp 7080 89
imp 2838 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7078 89
imp 7087 2702
imp 2695 7088
imp 7089 89
imp 7086 7090
imp 7091 89
imp 7092 89
imp 7079 7093
imp 7094 89
imp 7095 89
imp 2802 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 2619 7101
imp 7102 2863
imp 7103 89
= 2910 6045
imp 7105 89
imp 2909 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 2905 7111
imp 7112 89
imp 1798 7113
imp 7114 89
imp 2938 4006
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 4016 2702
imp 2695 7121
imp 7122 89
imp 7120 7123
imp 7124 89
imp 7125 89
imp 4267 7126
imp 7127 89
imp 7128 89
imp 2922 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 2619 7134
imp 7135 2963
imp 7136 89
imp 4330 2991
imp 2979 7138
imp 7137 7139
imp 7115 7140
imp 2901 7141
imp 7104 7142
imp 7077 7143
imp 2777 7144
imp 7066 7145
all 7146
all 7147
all 7148
all 7149
all 7150
all 7151
all 7152
all 7153
all 7154
* 6294 1799
= 7156 0
imp 7157 2625
* 6543 2299
= 64 7159
imp 7160 89
imp 2683 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7157 89
imp 7167 2702
imp 2695 7168
imp 7169 89
imp 7166 7170
imp 7171 89
imp 7172 89
imp 7158 7173
imp 7174 89
imp 7175 89
imp 2626 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 2619 7181
imp 7182 2721
imp 7183 89
= 2790 7156
imp 7185 89
imp 2788 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 2784 7191
imp 7192 89
imp 2780 7193
imp 7194 89
= 6294 0
imp 7196 2779
= 64 6543
imp 7198 89
imp 2838 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7196 89
imp 7205 2702
imp 2695 7206
imp 7207 89
imp 7204 7208
imp 7209 89
imp 7210 89
imp 7197 7211
imp 7212 89
imp 7213 89
imp 2802 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 2619 7219
imp 7220 2863
imp 7221 89
= 2910 6294
imp 7223 89
imp 2909 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 2905 7229
imp 7230 89
imp 1798 7231
imp 7232 89
imp 7233 2994
imp 2901 7234
imp 7222 7235
imp 7195 7236
imp 2777 7237
imp 7184 7238
all 7239
all 7240
all 7241
all 7242
all 7243
all 7244
all 7245
all 7246
all 7247
all 7248
spec 3011 2299 4479
spec 7249 127 7250
spec 7155 1374 7251
spec 7038 621 7252
spec 6785 285 7253
spec 6523 142 7254
spec 6274 827 7255
spec 6025 794 7256
spec 5735 628 7257
spec 5452 17 7258
spec 5154 5 7259
spec 4907 1 7260
imp 940 2719
= 64 17
imp 7263 89
imp 4736 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 2471 4022
imp 4015 7270
imp 7271 89
imp 7269 7272
imp 7273 89
imp 7274 89
imp 7262 7275
imp 7276 89
imp 7277 89
imp 4720 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 3944 7283
imp 7284 4762
imp 7285 89
* 2299 127
= 1 4652
refl 7287
law 7289
subst 7288 7287 1799 4479 7290
subst 7286 1799 7287 7291 4479
mp 4719 7261 7292
mp 4674 7293 4479
= 3559 5
imp 7295 89
imp 3557 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 3553 7301
imp 7302 89
imp 3549 7303
imp 7304 89
subst 7305 1799 7287 7291 4479
mp 4663 7294 7306
mp 3813 7307 4479
mp 3838 7308 4479
mp 4651 7309 4479
mp 4637 7310 4479
mp 3913 7311 4479
mp 4602 7312 4479
refl 142
law 7314
subst 4615 142 2337 7313 7315
mp 4588 4614 7316
intro 7317
mp 4613 4479 7318
intro 7319
gen 7320
mp 4604 4609 7321
intro 7322
dne 7323
mp 4591 4479 7324
intro 7325
gen 7326
mp 4568 4587 7327
intro 7328
dne 7329
mp 1845 4479 7330
intro 7331
gen 7332
mp 4550 4552 7333
intro 7334
dne 7335
mp 1421 4479 7336
intro 7337
gen 7338
mp 4428 4479 7339
intro 7340
dne 7341
intro 7342
intro 7343
intro 7344
intro 7345
intro 7346
intro 7347
gen 7348
gen 7349
gen 7350
gen 7351
gen 7352
gen 7353
gen 7354
intro 7355
gen 7356
gen 7357
mp 3193 4512 7358
intro 7359
= 794 208
imp 7361 89
all 7362
spec 213 628 4479
= 0 628
= 0 1
imp 7366 89
imp 361 7367
spec 204 0 4479
spec 7368 628 7369
= 2684 0
imp 7371 3211
* 2728 2655
= 64 7373
imp 7374 89
imp 3775 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7371 89
imp 7381 3793
imp 3786 7382
imp 7383 89
imp 7380 7384
imp 7385 89
imp 7386 89
imp 7372 7387
imp 7388 89
imp 7389 89
imp 3721 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 3715 7395
imp 7396 3811
imp 7397 89
imp 3492 361
imp 7398 7399
imp 3949 942
= 7373 0
imp 7402 942
imp 1273 3973
all 7404
all 7405
imp 7406 1292
imp 7407 89
imp 7408 89
imp 265 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
* 2630 2728
= 64 7418
imp 7419 89
imp 7417 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7402 89
imp 7426 4022
imp 4015 7427
imp 7428 89
imp 7425 7429
imp 7430 89
imp 7431 89
imp 7403 7432
imp 7433 89
imp 7434 89
imp 7401 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 3944 7440
imp 4038 940
imp 7442 89
imp 7441 7443
imp 7444 89
imp 787 2651
all 7446
all 7447
imp 7448 881
imp 7449 89
imp 7450 89
imp 265 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 361
imp 7445 7460
all 7461
= 7418 0
imp 7463 942
* 2635 2630
= 64 7465
imp 7466 89
imp 1303 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7463 89
imp 7473 1011
imp 1004 7474
imp 7475 89
imp 7472 7476
imp 7477 89
imp 7478 89
imp 7464 7479
imp 7480 89
imp 7481 89
imp 1267 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 1266 7487
imp 7488 1329
imp 7489 89
imp 7490 1255
all 7491
all 7492
spec 1335 5067 4479
spec 7493 827 7494
spec 7462 794 7495
spec 7400 628 7496
mp 2723 7497 4479
mp 2777 7498 4479
mp 2784 7370 7499
refl 628
law 7501
subst 3198 628 0 4479 7502
mp 7365 7500 7503
intro 7504
mp 5396 7364 7505
= 628 1461
* 628 208
* 1461 208
= 7508 7509
* 794 208
* 285 17
* 7512 208
= 7511 7513
= 794 7512
imp 7514 7515
* 827 208
= 7517 236
= 827 5
imp 7518 7519
all 7520
spec 244 628 4479
spec 7521 1461 7522
spec 7516 1 7523
* 7512 1
= 3062 7525
* 794 827
= 7527 1
* 1461 794
= 4639 1
= 2684 1
* 2393 69
* 2434 462
= 7533 1
* 7512 1461
* 621 127
* 7536 7512
= 7537 1
* 794 1461
* 827 7512
= 7540 1
* 142 794
* 5 7542
* 7512 827
= 1 7544
= 7544 1
* 5 142
* 7547 794
* 2193 1
* 17 1417
= 7549 7550
* 163 1
* 127 59
= 7552 7553
all 7554
spec 86 5 4479
spec 7555 142 7556
spec 7551 794 7557
* 1 827
= 7544 7559
* 1 285
= 1417 7561
spec 66 142 4479
spec 7562 5 7563
refl 7529
law 7565
subst 7560 1461 7547 7564 7566
subst 7546 7548 7543 7558 7567
subst 7545 7529 7543 7568 7566
* 794 7547
* 827 2193
= 7571 1
* 794 142
* 5 7573
* 827 285
* 17 7575
= 7576 70
= 3249 7559
spec 66 794 4479
spec 7578 142 7579
refl 7574
law 7581
subst 7577 7573 7542 7580 7582
* 1051 142
* 17 827
* 7585 1
* 17 3249
= 7586 7587
spec 7555 794 7556
spec 7588 142 7589
* 794 5
* 7591 142
* 827 17
* 7593 285
= 7594 7561
spec 7578 5 7579
refl 7592
law 7597
subst 7595 7591 1051 7596 7598
= 1 7594
* 7593 1
* 827 70
= 7601 7602
* 1374 5
* 7604 1
* 1374 59
= 7605 7606
all 7607
spec 86 794 4479
spec 7608 5 7609
spec 7603 142 7610
subst 7600 7592 7570 7611 7598
subst 7572 7592 7584 7599 7612
subst 7572 7584 7574 7590 7613
subst 7572 7574 7543 7583 7614
= 7540 3249
refl 7539
law 7617
subst 7616 1461 7547 7564 7618
subst 7541 7570 7543 7615 7619
subst 7541 7543 7529 7569 7620
* 1 7512
= 7537 7622
+ 1799 794
= 184 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 3461
all 7629
all 7630
* 794 285
s 7632
+ 7633 1
+ 827 621
s 7635
* 7636 5
s 7637
= 7634 7638
imp 7639 89
all 7640
imp 7641 89
* 1 7638
+ 7643 7632
= 17 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7642 7649
imp 7650 89
imp 7651 89
imp 7631 7652
imp 7653 89
imp 7654 89
imp 265 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
= 3814 7638
imp 7664 89
all 7665
imp 7666 89
+ 7643 1799
= 17 7668
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 7667 7673
imp 7674 89
imp 7675 89
imp 7631 7676
imp 7677 89
imp 7678 89
imp 265 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
+ 2299 827
= 184 7688
imp 7689 89
all 7690
imp 7691 89
imp 7692 2651
all 7693
all 7694
+ 1374 628
s 7696
* 7697 5
s 7698
= 4787 7699
imp 7700 89
all 7701
imp 7702 89
* 1 7699
+ 7704 2299
= 17 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7703 7710
imp 7711 89
imp 7712 89
imp 7695 7713
imp 7714 89
imp 7715 89
imp 265 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
= 769 7699
imp 7725 89
all 7726
imp 7727 89
+ 7704 127
= 17 7729
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 7728 7734
imp 7735 89
imp 7736 89
imp 7695 7737
imp 7738 89
imp 7739 89
imp 265 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
= 827 1
imp 7748 7749
imp 7724 7750
+ 2655 1374
= 184 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 3744
all 7757
all 7758
s 7624
* 7760 5
s 7761
= 323 7762
imp 7763 89
all 7764
imp 7765 89
* 1 7762
+ 7767 142
= 17 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7766 7773
imp 7774 89
imp 7775 89
imp 7759 7776
imp 7777 89
imp 7778 89
imp 265 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
= 769 7762
imp 7788 89
all 7789
imp 7790 89
+ 7767 127
= 17 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7791 7797
imp 7798 89
imp 7799 89
imp 7759 7800
imp 7801 89
imp 7802 89
imp 265 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 119
imp 7787 7812
all 7813
imp 5418 982
imp 7815 89
imp 7816 89
imp 265 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 119
imp 5429 7826
all 7827
all 7828
+ 621 127
spec 1365 1374 4479
spec 7829 7830 7831
spec 7814 794 7832
spec 7751 7512 7833
imp 620 2651
all 7835
all 7836
* 412 5
s 7838
= 4787 7839
imp 7840 89
all 7841
imp 7842 89
* 1 7839
+ 7844 2299
= 17 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7843 7850
imp 7851 89
imp 7852 89
imp 7837 7853
imp 7854 89
imp 7855 89
imp 265 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 3720 1268
imp 2803 1268
imp 4243 3346
imp 7867 89
imp 7868 89
imp 265 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 2840
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 3883
imp 7883 89
imp 7884 89
imp 7866 7885
imp 7886 89
imp 7887 89
imp 7865 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 3715 7893
imp 3809 1049
imp 7895 89
imp 7894 7896
imp 7897 89
imp 3722 2778
imp 4691 3777
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 3796
imp 7905 89
imp 7906 89
imp 7899 7907
imp 7908 89
imp 7909 89
imp 4675 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 3715 7915
imp 7916 4717
imp 7917 89
imp 7402 2923
imp 4004 7420
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 7429
imp 7925 89
imp 7926 89
imp 7919 7927
imp 7928 89
imp 7929 89
imp 3950 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 3944 7935
imp 7936 4040
imp 7937 89
imp 3951 2719
imp 4736 4006
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 7944 4025
imp 7945 89
imp 7946 89
imp 7939 7947
imp 7948 89
imp 7949 89
imp 4720 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 3944 7955
imp 7956 4762
imp 7957 89
imp 3949 940
imp 3722 940
imp 7825 3777
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7965 4101
imp 7966 89
imp 7967 89
imp 7960 7968
imp 7969 89
imp 7970 89
imp 7959 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 3944 7976
imp 4038 206
imp 7978 89
imp 7977 7979
imp 7980 89
= 1374 2293
imp 7981 7982
imp 7958 7983
imp 7938 7984
imp 7463 2803
imp 5011 7467
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 7473 4220
imp 4213 7992
imp 7993 89
imp 7991 7994
imp 7995 89
imp 7996 89
imp 7986 7997
imp 7998 89
imp 7999 89
imp 4975 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 4163 8005
imp 8006 5030
imp 8007 89
imp 4168 942
imp 4170 942
imp 1273 4188
all 8011
all 8012
imp 8013 1292
imp 8014 89
imp 8015 89
imp 265 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8024 4204
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 4223
imp 8030 89
imp 8031 89
imp 8010 8032
imp 8033 89
imp 8034 89
imp 8009 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 4163 8040
imp 4236 940
imp 8042 89
imp 8041 8043
imp 8044 89
imp 4168 940
imp 3951 940
imp 5711 982
imp 8048 89
imp 8049 89
imp 265 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 4006
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 4289
imp 8064 89
imp 8065 89
imp 8047 8066
imp 8067 89
imp 8068 89
imp 8046 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 4163 8074
imp 4236 206
imp 8076 89
imp 8075 8077
imp 8078 89
= 1799 8
imp 8079 8080
imp 8045 8081
imp 8008 8082
all 8083
= 7465 0
imp 8085 1049
* 3728 2635
= 64 8087
imp 8088 89
imp 5388 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8085 89
imp 8095 5223
imp 5216 8096
imp 8097 89
imp 8094 8098
imp 8099 89
imp 8100 89
imp 8086 8101
imp 8102 89
imp 8103 89
imp 5373 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 5165 8109
imp 8110 5413
imp 8111 89
imp 5170 942
imp 4342 942
imp 1273 5190
all 8115
all 8116
imp 8117 1292
imp 8118 89
imp 8119 89
imp 265 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 4345
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8133 5310
imp 8134 89
imp 8135 89
imp 8114 8136
imp 8137 89
imp 8138 89
imp 8113 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 5165 8144
imp 5239 940
imp 8146 89
imp 8145 8147
imp 8148 89
imp 5170 940
imp 4170 940
imp 5989 982
imp 8152 89
imp 8153 89
imp 265 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 4204
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 4214 5223
imp 5216 8168
imp 8169 89
imp 8167 8170
imp 8171 89
imp 8172 89
imp 8151 8173
imp 8174 89
imp 8175 89
imp 8150 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 5165 8181
imp 5239 206
imp 8183 89
imp 8182 8184
imp 8185 89
imp 8186 2545
imp 8149 8187
imp 8112 8188
all 8189
all 8190
* 3728 142
= 8192 0
imp 8193 1049
* 3957 285
= 64 8195
imp 8196 89
imp 5684 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8193 89
imp 8203 5521
imp 5514 8204
imp 8205 89
imp 8202 8206
imp 8207 89
imp 8208 89
imp 8194 8209
imp 8210 89
imp 8211 89
imp 5670 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 5463 8217
imp 8218 5706
imp 8219 89
imp 5468 942
imp 4430 942
imp 1273 5488
all 8223
all 8224
imp 8225 1292
imp 8226 89
imp 8227 89
imp 265 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 8236 4433
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 5608
imp 8242 89
imp 8243 89
imp 8222 8244
imp 8245 89
imp 8246 89
imp 8221 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 5463 8252
imp 5537 940
imp 8254 89
imp 8253 8255
imp 8256 89
imp 5468 940
imp 6248 982
imp 8259 89
imp 8260 89
imp 265 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 1305
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 1311 5521
imp 5514 8275
imp 8276 89
imp 8274 8277
imp 8278 89
imp 8279 89
imp 1859 8280
imp 8281 89
imp 8282 89
imp 8258 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 5463 8288
imp 5537 206
imp 8290 89
imp 8289 8291
imp 8292 89
imp 8293 2545
imp 8257 8294
imp 8220 8295
all 8296
all 8297
all 8298
imp 207 8299
imp 3787 8300
imp 5962 2474
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 2442 5804
imp 5797 8307
imp 8308 89
imp 8306 8309
imp 8310 89
imp 8311 89
imp 2472 8312
imp 8313 89
imp 8314 89
imp 5947 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 5746 8320
imp 8321 5984
imp 8322 89
imp 5751 942
imp 1273 5771
all 8325
all 8326
imp 8327 1292
imp 8328 89
imp 8329 89
imp 265 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 1545
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 1551 5804
imp 5797 8344
imp 8345 89
imp 8343 8346
imp 8347 89
imp 8348 89
imp 2494 8349
imp 8350 89
imp 8351 89
imp 8324 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 5746 8357
imp 5820 940
imp 8359 89
imp 8358 8360
imp 8361 89
imp 5751 940
imp 6498 982
imp 8364 89
imp 8365 89
imp 265 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8374 1305
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 1311 5804
imp 5797 8380
imp 8381 89
imp 8379 8382
imp 8383 89
imp 8384 89
imp 1859 8385
imp 8386 89
imp 8387 89
imp 8363 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 5746 8393
imp 5820 206
imp 8395 89
imp 8394 8396
imp 8397 89
imp 8398 2545
imp 8362 8399
imp 8323 8400
all 8401
all 8402
all 8403
imp 207 8404
imp 2471 8405
all 8406
spec 2594 1374 4479
spec 8407 2299 8408
spec 8301 1799 8409
mp 2846 8410 4479
mp 2946 8411 4479
spec 8191 827 8412
spec 8084 621 8413
spec 7985 127 8414
mp 7398 8415 4479
mp 7918 8416 4479
mp 7898 8417 4479
subst 7864 827 7830 8418 4479
mp 7687 7834 8419
imp 1273 3461
all 8421
all 8422
imp 8423 3395
imp 8424 89
imp 8425 89
imp 265 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
* 827 127
s 8435
+ 8436 1
= 8437 7699
imp 8438 89
all 8439
imp 8440 89
+ 7704 8435
= 17 8442
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
imp 8441 8447
imp 8448 89
imp 8449 89
imp 7695 8450
imp 8451 89
imp 8452 89
imp 265 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 2938 8461
imp 787 3744
all 8463
all 8464
imp 8465 881
imp 8466 89
imp 8467 89
imp 265 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
+ 2655 621
= 184 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 3744
all 8482
all 8483
* 1374 127
s 8485
+ 8486 1
+ 1799 142
s 8488
* 8489 5
s 8490
= 8487 8491
imp 8492 89
all 8493
imp 8494 89
* 1 8491
+ 8496 8485
= 17 8497
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 8495 8502
imp 8503 89
imp 8504 89
imp 8484 8505
imp 8506 89
imp 8507 89
imp 265 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8476 8516
all 8517
imp 787 3973
all 8519
all 8520
imp 8521 881
imp 8522 89
imp 8523 89
imp 265 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
+ 2728 621
= 184 8533
imp 8534 89
all 8535
imp 8536 89
imp 8537 3973
all 8538
all 8539
+ 2299 142
s 8541
* 8542 5
s 8543
= 1629 8544
imp 8545 89
all 8546
imp 8547 89
* 1 8544
+ 8549 1627
= 17 8550
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 8548 8555
imp 8556 89
imp 8557 89
imp 8540 8558
imp 8559 89
imp 8560 89
imp 265 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8532 8569
all 8570
all 8571
imp 2838 8572
imp 787 4188
all 8574
all 8575
imp 8576 881
imp 8577 89
imp 8578 89
imp 265 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 1623 4188
all 8588
all 8589
imp 8590 1647
imp 8591 89
imp 8592 89
imp 265 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 8587 8601
all 8602
all 8603
imp 8476 8604
all 8605
spec 1664 1374 4479
spec 8606 621 8607
spec 8573 285 8608
mp 4674 8609 4479
spec 8518 127 8610
spec 8462 17 8611
mp 8434 8612 4479
mp 7663 8420 8613
refl 794
law 8615
subst 3428 794 7512 8614 8616
refl 7535
law 8618
subst 7623 7512 794 8617 8619
subst 7538 7539 7529 7621 8620
* 142 285
* 17 8622
* 5 8623
= 1 7537
* 2193 7547
* 127 621
* 8627 2193
= 8628 1
* 5 8622
* 17 8630
* 285 621
* 17 8632
* 127 8633
= 8634 1
* 5 17
* 8636 8622
* 2203 1
* 17 370
= 8638 8639
spec 7555 17 7556
spec 8640 8622 8641
* 69 8622
* 462 8632
* 1 8632
= 8644 8645
= 370 1243
spec 66 17 4479
spec 8647 5 8648
refl 8643
law 8650
subst 8646 69 8636 8649 8651
= 1 8644
* 127 70
= 1698 8654
* 1461 1
* 142 59
= 8656 8657
all 8658
spec 86 17 4479
spec 8659 5 8660
spec 8655 8622 8661
subst 8653 8643 8631 8662 8651
subst 8635 8643 8637 8652 8663
subst 8635 8637 8624 8642 8664
* 285 7547
* 17 8666
* 621 2193
* 127 8668
= 8669 370
= 8668 1
* 5 2393
* 17 2434
= 8673 70
* 1 621
= 1841 8675
spec 66 285 4479
spec 8676 142 8677
refl 8672
law 8679
subst 8674 2393 8622 8678 8680
* 286 142
* 17 621
* 8683 1
* 17 1841
= 8684 8685
spec 7555 285 7556
spec 8686 142 8687
* 2012 142
* 621 17
* 8690 285
= 8691 7561
spec 8676 5 8677
refl 8689
law 8694
subst 8692 2012 286 8693 8695
= 1 8691
* 8690 1
* 621 70
= 8698 8699
* 628 5
* 8701 1
* 628 59
= 8702 8703
all 8704
spec 86 285 4479
spec 8705 5 8706
spec 8700 142 8707
subst 8697 8689 8666 8708 8695
subst 8671 8689 8682 8696 8709
subst 8671 8682 8672 8688 8710
subst 8671 8672 8630 8681 8711
refl 8667
law 8713
subst 8670 8666 8630 8712 8714
* 8627 1
* 127 1841
= 8716 8717
spec 8659 285 8660
spec 8718 7547 8719
subst 8629 8667 8631 8715 8720
subst 8629 8631 8624 8665 8721
* 2193 1461
* 8627 7512
= 8724 8716
refl 8723
law 8726
subst 8725 1461 7547 7564 8727
spec 8676 17 8677
subst 7623 7512 2193 8729 8619
subst 7538 8723 8626 8728 8730
subst 7538 8626 8624 8722 8731
subst 8625 7535 8624 8732 8619
* 8622 8636
* 8632 2203
= 8735 1
* 5 2193
* 142 8737
* 17 8627
* 285 8739
= 8740 1
* 142 2193
* 5 8742
* 285 8627
* 17 8744
= 8745 70
= 8744 1
* 2198 285
* 901 1
* 127 1417
= 8749 8750
spec 8659 142 8660
spec 8751 285 8752
* 161 285
* 1627 621
= 8755 8675
spec 7562 17 7563
refl 8754
law 8758
subst 8756 161 2198 8757 8759
= 1 8755
* 1627 1
* 285 370
= 8762 8763
* 621 5
* 8765 1
* 621 59
= 8766 8767
all 8768
spec 86 142 4479
spec 8769 17 8770
spec 8764 285 8771
subst 8761 8754 8742 8772 8759
subst 8747 8754 8748 8760 8773
subst 8747 8748 8623 8753 8774
refl 8743
law 8776
subst 8746 8742 8623 8775 8777
* 7547 2193
spec 7551 2193 7557
* 1461 2193
* 7512 8627
* 1 8627
= 8782 8783
refl 8781
law 8785
subst 8784 1461 7547 7564 8786
= 1 8782
* 285 70
= 7525 8789
spec 8769 5 8770
spec 8790 2193 8791
subst 8788 8781 8738 8792 8786
subst 8741 8781 8779 8787 8793
subst 8741 8779 8743 8780 8794
subst 8741 8743 8624 8778 8795
* 285 8636
* 142 8797
* 621 2203
* 285 8799
= 8800 1417
= 8799 1
* 5 7512
* 17 7536
= 8804 70
refl 8803
law 8806
subst 8805 7512 2193 8729 8807
* 286 17
spec 8686 17 8687
* 2012 17
* 8690 127
= 8812 1243
refl 8811
law 8814
subst 8813 2012 286 8693 8815
= 1 8812
spec 8700 17 8707
subst 8817 8811 8797 8818 8815
subst 8802 8811 8809 8816 8819
subst 8802 8809 8803 8810 8820
subst 8802 8803 8737 8808 8821
refl 8798
law 8823
subst 8801 8797 8737 8822 8824
* 8632 1
* 285 1841
= 8826 8827
spec 8769 285 8770
spec 8828 8636 8829
subst 8736 8798 8738 8825 8830
subst 8736 8738 8624 8796 8831
* 8622 69
* 8632 462
= 8834 8826
refl 8833
law 8836
subst 8835 69 8636 8649 8837
* 1 462
= 7533 8839
refl 7532
law 8841
subst 8840 2393 8622 8678 8842
subst 7534 8833 8734 8838 8843
subst 7534 8734 8624 8832 8844
subst 7534 8624 7535 8733 8845
subst 7534 7535 7529 8621 8846
= 2684 8839
= 1 2434
= 3320 2655
imp 8850 89
imp 3319 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 3315 8856
imp 8857 89
imp 3311 8858
imp 8859 89
imp 2779 206
+ 8701 1
= 8862 2728
imp 8863 89
imp 3557 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 3553 8869
imp 8870 89
imp 8861 8871
imp 8872 89
= 1841 2655
imp 8873 8874
imp 4775 8875
imp 7958 8876
imp 4170 2625
imp 4924 4204
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
imp 8883 4223
imp 8884 89
imp 8885 89
imp 8878 8886
imp 8887 89
imp 8888 89
imp 4908 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 4163 8894
imp 8895 4950
imp 8896 89
= 323 2752
imp 8898 89
all 8899
imp 8900 89
+ 2757 142
= 17 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 8901 8907
imp 8908 89
imp 8909 89
imp 4680 8910
imp 8911 89
imp 8912 89
imp 265 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 4413 4153
imp 8921 8922
imp 8897 8923
all 8924
imp 4342 1049
imp 5388 4345
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 5310
imp 8932 89
imp 8933 89
imp 8926 8934
imp 8935 89
imp 8936 89
imp 5373 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 5165 8942
imp 8943 5413
imp 8944 89
= 1128 2635
imp 8946 89
imp 532 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 332 8952
imp 8953 89
imp 1163 8954
imp 8955 89
imp 8956 5155
imp 5429 8957
imp 8945 8958
all 8959
all 8960
imp 4430 1049
imp 1543 4433
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 4439 1556
imp 1416 8968
imp 8969 89
imp 8967 8970
imp 8971 89
imp 8972 89
imp 8962 8973
imp 8974 89
imp 8975 89
imp 1506 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 1505 8981
imp 8982 1574
imp 8983 89
= 1128 3728
imp 8985 89
imp 532 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 332 8991
imp 8992 89
imp 1163 8993
imp 8994 89
imp 8995 5453
imp 1360 8996
imp 8984 8997
all 8998
all 8999
all 9000
spec 1594 2299 4479
spec 9001 1374 9002
spec 8961 621 9003
spec 8925 285 9004
spec 8877 142 9005
mp 7918 9006 4479
mp 4674 9007 4479
mp 8860 9008 4479
refl 2393
law 9010
subst 8849 2393 2299 9009 9011
= 2684 4017
= 1 462
= 1146 2299
imp 9015 89
imp 1145 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 602 9021
imp 9022 89
imp 943 9023
imp 9024 89
imp 3949 1507
imp 3722 1507
imp 3278 3973
all 9028
all 9029
imp 9030 3588
imp 9031 89
imp 9032 89
imp 265 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9041 3777
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 4101
imp 9047 89
imp 9048 89
imp 9027 9049
imp 9050 89
imp 9051 89
imp 9026 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 3944 9057
imp 4038 1268
imp 9059 89
imp 9058 9060
imp 9061 89
+ 893 1
= 9063 1518
imp 9064 89
all 9065
imp 9066 89
+ 1523 621
= 17 9068
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 9067 9073
imp 9074 89
imp 9075 89
imp 2927 9076
imp 9077 89
imp 9078 89
imp 265 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 1049 206
= 1462 2655
imp 9089 89
imp 1460 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 473 9095
imp 9096 89
imp 9088 9097
imp 9098 89
= 370 2299
imp 9099 9100
imp 9087 9101
imp 9062 9102
imp 3951 2779
imp 4202 4006
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 4289
imp 9110 89
imp 9111 89
imp 9104 9112
imp 9113 89
imp 9114 89
imp 4169 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 4163 9120
imp 9121 4238
imp 9122 89
= 323 2876
imp 9124 89
all 9125
imp 9126 89
+ 2881 142
= 17 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 9127 9133
imp 9134 89
imp 9135 89
imp 4243 9136
imp 9137 89
imp 9138 89
imp 265 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 4330 3934
imp 9147 9148
imp 9123 9149
all 9150
imp 5388 4204
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9156 8170
imp 9157 89
imp 9158 89
imp 4380 9159
imp 9160 89
imp 9161 89
imp 5373 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 5165 9167
imp 9168 5413
imp 9169 89
imp 5429 8922
imp 9170 9171
all 9172
all 9173
imp 1543 4345
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 4351 1556
imp 1416 9180
imp 9181 89
imp 9179 9182
imp 9183 89
imp 9184 89
imp 8926 9185
imp 9186 89
imp 9187 89
imp 1506 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 1505 9193
imp 9194 1574
imp 9195 89
imp 1360 8957
imp 9196 9197
all 9198
all 9199
all 9200
spec 1594 1799 4479
spec 9201 1374 9202
spec 9174 127 9203
spec 9151 17 9204
spec 9103 5 9205
mp 7898 9206 4479
mp 8434 9207 4479
mp 9025 9208 4479
refl 69
law 9210
subst 9014 69 1799 9209 9211
refl 2627
law 9213
subst 9013 1799 69 9212 9214
subst 8848 2299 2393 9012 9215
subst 7531 7532 7529 8847 9216
= 4640 2684
imp 9218 89
imp 3846 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 3842 9224
imp 9225 89
imp 4638 9226
imp 9227 89
imp 2625 206
+ 7604 1
= 9230 7373
imp 9231 89
imp 4820 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 4816 9237
imp 9238 89
imp 9229 9239
imp 9240 89
= 3249 2684
imp 9241 9242
imp 4811 9243
imp 7938 9244
= 323 3750
imp 9246 89
all 9247
imp 9248 89
+ 3755 142
= 17 9250
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 9249 9255
imp 9256 89
imp 9257 89
imp 3747 9258
imp 9259 89
imp 9260 89
imp 265 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
= 1128 7418
imp 9270 89
imp 532 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 332 9276
imp 9277 89
imp 1163 9278
imp 9279 89
= 59 7373
imp 9280 9281
imp 9269 9282
imp 8008 9283
all 9284
= 1128 7465
imp 9286 89
imp 532 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 332 9292
imp 9293 89
imp 1163 9294
imp 9295 89
= 59 7418
imp 9296 9297
imp 5429 9298
imp 8112 9299
all 9300
all 9301
= 8087 0
imp 9303 1049
* 3957 3728
= 64 9305
imp 9306 89
imp 1543 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9303 89
imp 9313 1556
imp 1416 9314
imp 9315 89
imp 9312 9316
imp 9317 89
imp 9318 89
imp 9304 9319
imp 9320 89
imp 9321 89
imp 1506 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 1505 9327
imp 9328 1574
imp 9329 89
= 1128 8087
imp 9331 89
imp 532 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 332 9337
imp 9338 89
imp 1163 9339
imp 9340 89
= 59 7465
imp 9341 9342
imp 1360 9343
imp 9330 9344
all 9345
all 9346
all 9347
spec 1594 2627 4479
spec 9348 1374 9349
spec 9302 827 9350
spec 9285 794 9351
spec 9245 628 9352
mp 7398 9353 4479
mp 3838 9354 4479
mp 9228 9355 4479
subst 7530 2627 7529 9217 9356
= 1 4639
* 628 794
spec 7578 628 7579
refl 2789
law 9361
subst 9358 2789 9359 9360 9362
subst 7528 2789 7529 9357 9363
subst 7526 794 208 4479 9364
mp 7510 7524 9365
mp 7507 4479 9366
intro 9367
gen 9368
mp 7363 7506 9369
intro 9370
dne 9371
mp 2991 4479 9372
intro 9373
= 628 1
= 1 1461
= 1006 0
= 1 5
= 1481 2299
imp 9379 89
imp 1145 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 602 9385
imp 9386 89
imp 1480 9387
imp 9388 89
imp 9389 206
imp 8434 9390
imp 7898 9391
imp 2923 9392
imp 2927 3636
imp 9394 89
imp 9395 89
imp 265 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 4142 206
imp 9404 9405
imp 9062 9406
imp 2803 9407
all 9408
imp 4330 206
imp 4319 9410
imp 4305 9411
imp 3722 9412
all 9413
all 9414
imp 1543 4204
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 4214 1556
imp 1416 9421
imp 9422 89
imp 9420 9423
imp 9424 89
imp 9425 89
imp 4380 9426
imp 9427 89
imp 9428 89
imp 1506 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 1505 9434
imp 9435 1574
imp 9436 89
imp 4413 206
imp 1360 9438
imp 9437 9439
imp 3951 9440
all 9441
all 9442
all 9443
spec 2603 1374 4479
spec 9444 827 9445
spec 9415 17 9446
spec 9409 5 9447
spec 9393 1 9448
mp 3211 9449 4479
mp 2965 9450 4479
mp 2979 9451 4479
mp 2990 9452 4479
refl 1
law 9454
subst 9378 1 0 9453 9455
mul0 127
law 9457
subst 9377 0 1 9456 9458
refl 370
law 9460
subst 9376 370 0 9459 9461
= 5067 0
imp 2719 206
* 827 5
+ 9465 1
= 9466 2684
imp 9467 89
imp 3846 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 3842 9473
imp 9474 89
imp 9464 9475
imp 9476 89
imp 9477 206
imp 3838 9478
imp 7398 9479
imp 2628 9480
= 323 2658
imp 9482 89
all 9483
imp 9484 89
+ 2663 142
= 17 9486
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
imp 9485 9491
imp 9492 89
imp 9493 89
imp 2654 9494
imp 9495 89
imp 9496 89
imp 265 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
= 1128 7373
imp 9506 89
imp 532 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 332 9512
imp 9513 89
imp 1163 9514
imp 9515 89
imp 9516 206
imp 9505 9517
imp 7938 9518
imp 7371 9519
all 9520
imp 7463 1049
imp 4281 7467
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9527 7994
imp 9528 89
imp 9529 89
imp 9522 9530
imp 9531 89
imp 9532 89
imp 4266 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 4163 9538
imp 9539 4303
imp 9540 89
imp 9280 206
imp 4319 9542
imp 9541 9543
imp 7402 9544
all 9545
all 9546
imp 1543 8089
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 8095 1556
imp 1416 9553
imp 9554 89
imp 9552 9555
imp 9556 89
imp 9557 89
imp 8086 9558
imp 9559 89
imp 9560 89
imp 1506 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 1505 9566
imp 9567 1574
imp 9568 89
imp 9296 206
imp 1360 9570
imp 9569 9571
imp 7463 9572
all 9573
all 9574
all 9575
spec 2603 5067 4479
spec 9576 827 9577
spec 9547 794 9578
spec 9521 628 9579
spec 9481 621 9580
= 3788 0
refl 1374
law 9583
subst 3709 1374 0 4479 9584
mul0 1799
law 9586
subst 9582 0 1374 9585 9587
mp 9463 9581 9588
mp 2723 9589 4479
mp 2777 9590 4479
mp 2801 9591 4479
subst 9375 0 370 9462 9592
mp 2991 4479 9593
intro 9594
mp 3248 9374 9595
intro 9596
dne 9597
mp 2991 4479 9598
intro 9599
imp 1507 206
+ 8765 1
= 9602 2655
imp 9603 89
imp 3319 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 3315 9609
imp 9610 89
imp 9601 9611
imp 9612 89
imp 9613 206
imp 4674 9614
imp 7918 9615
imp 2803 9616
= 323 2813
imp 9618 89
all 9619
imp 9620 89
+ 2818 142
= 17 9622
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 9621 9627
imp 9628 89
imp 9629 89
imp 2811 9630
imp 9631 89
imp 9632 89
imp 265 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 9410
imp 7958 9642
imp 3722 9643
all 9644
imp 4281 4204
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 4223
imp 9651 89
imp 9652 89
imp 4380 9653
imp 9654 89
imp 9655 89
imp 4266 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 4163 9661
imp 9662 4303
imp 9663 89
imp 4319 9438
imp 9664 9665
imp 3951 9666
all 9667
all 9668
imp 8956 206
imp 1360 9670
imp 9196 9671
imp 4170 9672
all 9673
all 9674
all 9675
spec 2603 1799 4479
spec 9676 827 9677
spec 9669 285 9678
spec 9645 142 9679
spec 9617 127 9680
mp 2923 9681 4479
mp 2865 9682 4479
mp 2901 9683 4479
mp 2921 9684 4479
refl 127
law 9686
subst 1499 127 0 9685 9687
spec 49 1 4479
subst 1764 0 127 9688 9689
subst 9376 370 0 9690 9461
* 1 1799
= 9692 0
refl 1799
law 9694
subst 3938 1799 0 4479 9695
spec 49 1374 4479
subst 9693 0 1799 9696 9697
mp 9463 9581 9698
mp 2723 9699 4479
mp 2777 9700 4479
mp 2801 9701 4479
subst 9375 0 370 9691 9702
mp 2991 4479 9703
intro 9704
mp 2946 9600 9705
intro 9706
dne 9707
intro 9708
intro 9709
intro 9710
intro 9711
intro 9712
intro 9713
intro 9714
intro 9715
intro 9716
gen 9717
gen 9718
gen 9719
gen 9720
gen 9721
gen 9722
gen 9723
gen 9724
gen 9725
gen 9726
gen 9727
gen 9728
mp 3012 7360 9729
intro 9730
= 17 208
imp 9732 89
all 9733
spec 213 5 4479
= 0 5
spec 7368 5 7369
imp 1036 4615
imp 2183 9738
all 9739
imp 9740 89
imp 1416 9741
imp 9742 89
imp 1796 1268
imp 2779 1268
imp 3090 3346
imp 9746 89
imp 9747 89
imp 265 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 5096
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 5102 1883
imp 1840 9762
imp 9763 89
imp 9761 9764
imp 9765 89
imp 9766 89
imp 9745 9767
imp 9768 89
imp 9769 89
imp 9744 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9743 9775
imp 9743 89
imp 9777 1049
imp 9778 89
imp 9776 9779
imp 9780 89
imp 1303 361
imp 9781 9782
imp 2778 942
imp 2368 5390
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 5396 2378
imp 2281 9790
imp 9791 89
imp 9789 9792
imp 9793 89
imp 9794 89
imp 9784 9795
imp 9796 89
imp 9797 89
imp 2354 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 2568 9803
imp 9804 2577
imp 9805 89
imp 787 1390
all 9807
all 9808
imp 9809 881
imp 9810 89
imp 9811 89
imp 265 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 361
imp 9806 9821
all 9822
imp 2719 942
imp 1303 3130
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 3136 1011
imp 1004 9830
imp 9831 89
imp 9829 9832
imp 9833 89
imp 9834 89
imp 9824 9835
imp 9836 89
imp 9837 89
imp 1267 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 1266 9843
imp 9844 1329
imp 9845 89
imp 9846 1255
all 9847
all 9848
spec 1335 142 4479
spec 9849 127 9850
spec 9823 17 9851
spec 9783 5 9852
mp 1576 9853 4479
mp 1360 9854 4479
mp 332 9737 9855
refl 5
law 9857
subst 1037 5 0 4479 9858
mp 9736 9856 9859
intro 9860
mp 2471 9735 9861
* 0 208
= 236 9863
= 235 9863
imp 9865 942
* 127 208
= 9867 236
imp 9868 1467
all 9869
spec 244 5 4479
spec 9870 0 9871
spec 9866 1 9872
= 70 48
= 2203 1
* 0 17
= 462 1
= 621 1
* 0 127
= 1 9879
spec 49 17 4479
refl 9876
law 9882
subst 9880 9876 0 9881 9883
subst 9878 0 9876 9884 4479
= 1146 621
imp 9886 89
imp 1145 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 602 9892
imp 9893 89
imp 943 9894
imp 9895 89
imp 1276 3395
imp 9897 89
imp 9898 89
imp 265 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 2297 1507
imp 2778 1507
imp 3281 3588
imp 9910 89
imp 9911 89
imp 265 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 9920 5390
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
imp 9925 9792
imp 9926 89
imp 9927 89
imp 9909 9928
imp 9929 89
imp 9930 89
imp 9908 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 2568 9936
imp 2570 1268
imp 9938 89
imp 9937 9939
imp 9940 89
imp 1515 9076
imp 9942 89
imp 9943 89
imp 265 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
= 1462 628
imp 9953 89
imp 1460 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 473 9959
imp 9960 89
imp 9088 9961
imp 9962 89
= 370 621
imp 9963 9964
imp 9952 9965
imp 9941 9966
imp 2719 2779
imp 3049 3130
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 9973 3139
imp 9974 89
imp 9975 89
imp 9968 9976
imp 9977 89
imp 9978 89
imp 3018 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 2292 9984
imp 9985 3085
imp 9986 89
imp 3090 9136
imp 9988 89
imp 9989 89
imp 265 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 3177 2558
imp 9998 9999
imp 9987 10000
all 10001
imp 3209 1049
imp 1512 2744
all 10004
all 10005
imp 10006 1532
imp 10007 89
imp 10008 89
imp 265 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 3051
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
imp 10022 3365
imp 10023 89
imp 10024 89
imp 5948 10025
imp 10026 89
imp 10027 89
imp 10003 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 3204 10033
imp 3270 942
imp 10035 89
imp 10034 10036
imp 10037 89
imp 2517 1349
imp 10039 89
imp 10040 89
imp 265 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 6011 2282
imp 10049 10050
imp 10038 10051
all 10052
all 10053
imp 1543 3238
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 3248 1556
imp 1416 10060
imp 10061 89
imp 10059 10062
imp 10063 89
imp 10064 89
imp 6207 10065
imp 10066 89
imp 10067 89
imp 1506 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 1505 10073
imp 10074 1574
imp 10075 89
imp 3658 3194
imp 1360 10077
imp 10076 10078
all 10079
all 10080
all 10081
spec 1594 285 4479
spec 10082 142 10083
spec 10054 127 10084
spec 10002 17 10085
spec 9967 5 10086
mp 9781 10087 4479
mp 9907 10088 4479
mp 9896 10089 4479
subst 9877 285 9876 9885 10090
subst 9014 69 8636 8649 9211
subst 9875 69 9876 10091 10092
subst 9874 17 208 4479 10093
mp 9864 9873 10094
mp 940 4479 10095
intro 10096
gen 10097
mp 9734 9862 10098
intro 10099
dne 10100
intro 10101
intro 10102
intro 10103
intro 10104
gen 10105
gen 10106
gen 10107
gen 10108
gen 10109
mp 2604 9731 10110
intro 10111
= 127 1
= 1 18
= 13 0
mp 2576 4479 4479
intro 10116
intro 10117
mp 2578 4479 10118
intro 10119
dne 10120
mp 2570 10121 4479
subst 1037 5 0 10122 9858
= 2 0
mp 2581 4479 4479
intro 10125
intro 10126
mp 2583 4479 10127
intro 10128
dne 10129
mp 2570 10130 4479
subst 9378 1 0 10131 9455
add0 0
law 10133
subst 10124 0 1 10132 10134
subst 10115 0 5 10123 10135
refl 8
law 10137
subst 10114 8 0 10136 10138
mp 2571 4479 4479
intro 10140
intro 10141
mp 2573 4479 10142
intro 10143
dne 10144
mp 2570 10145 4479
subst 10113 0 8 10139 10146
mp 2545 4479 10147
intro 10148
imp 3017 1268
= 2434 0
imp 10151 1268
imp 2869 3035
all 10153
all 10154
imp 10155 3346
imp 10156 89
imp 10157 89
imp 265 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
= 64 3558
imp 10167 89
imp 10166 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10151 89
imp 10174 3067
imp 3060 10175
imp 10176 89
imp 10173 10177
imp 10178 89
imp 10179 89
imp 10152 10180
imp 10181 89
imp 10182 89
imp 10150 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 2779 1049
imp 3128 5096
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 5102 3067
imp 3060 10195
imp 10196 89
imp 10194 10197
imp 10198 89
imp 10199 89
imp 10189 10200
imp 10201 89
imp 10202 89
imp 3113 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 3017 940
imp 1507 940
imp 947 3035
all 10211
all 10212
imp 10213 982
imp 10214 89
imp 10215 89
imp 265 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10224 1545
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 1551 3067
imp 3060 10230
imp 10231 89
imp 10229 10232
imp 10233 89
imp 10234 89
imp 10210 10235
imp 10236 89
imp 10237 89
imp 10209 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
= 127 25
imp 10243 10244
imp 10208 10245
imp 10188 10246
imp 3209 1507
= 3558 0
imp 10249 1507
imp 3278 2744
all 10251
all 10252
imp 10253 3588
imp 10254 89
imp 10255 89
imp 265 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
= 64 2789
imp 10265 89
imp 10264 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 10249 89
imp 10272 3254
imp 3247 10273
imp 10274 89
imp 10271 10275
imp 10276 89
imp 10277 89
imp 10250 10278
imp 10279 89
imp 10280 89
imp 10248 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 3209 942
imp 1273 2744
all 10288
all 10289
imp 10290 1292
imp 10291 89
imp 10292 89
imp 265 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 5390
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 5396 3254
imp 3247 10307
imp 10308 89
imp 10306 10309
imp 10310 89
imp 10311 89
imp 9784 10312
imp 10313 89
imp 10314 89
imp 10287 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 3209 940
imp 2779 940
imp 2968 982
imp 10323 89
imp 10324 89
imp 265 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 10333 5096
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 5102 3254
imp 3247 10339
imp 10340 89
imp 10338 10341
imp 10342 89
imp 10343 89
imp 10322 10344
imp 10345 89
imp 10346 89
imp 10321 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
= 142 8
imp 10352 10353
imp 10320 10354
imp 10286 10355
all 10356
imp 3439 1049
= 2789 0
imp 10359 1049
imp 1512 3461
all 10361
all 10362
imp 10363 1532
imp 10364 89
imp 10365 89
imp 265 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
= 64 4639
imp 10375 89
imp 10374 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10359 89
imp 10382 3503
imp 2608 10383
imp 10384 89
imp 10381 10385
imp 10386 89
imp 10387 89
imp 10360 10388
imp 10389 89
imp 10390 89
imp 10358 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 3439 942
imp 8423 1292
imp 10398 89
imp 10399 89
imp 265 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 3130
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 3136 3503
imp 2608 10414
imp 10415 89
imp 10413 10416
imp 10417 89
imp 10418 89
imp 9824 10419
imp 10420 89
imp 10421 89
imp 10397 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 2778 940
imp 4524 5390
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 5396 3503
imp 2608 10434
imp 10435 89
imp 10433 10436
imp 10437 89
imp 10438 89
imp 10428 10439
imp 10440 89
imp 10441 89
imp 4513 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 2545
imp 10427 10448
imp 10396 10449
all 10450
all 10451
= 3847 0
imp 10453 1049
* 1374 285
= 64 10455
imp 10456 89
imp 2938 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
imp 10453 89
imp 10463 2702
imp 2695 10464
imp 10465 89
imp 10462 10466
imp 10467 89
imp 10468 89
imp 10454 10469
imp 10470 89
imp 10471 89
imp 2922 10472
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
imp 2624 942
imp 2625 942
imp 4875 1292
imp 10480 89
imp 10481 89
imp 265 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10490 3051
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 3061 2702
imp 2695 10496
imp 10497 89
imp 10495 10498
imp 10499 89
imp 10500 89
imp 10479 10501
imp 10502 89
imp 10503 89
imp 10478 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
imp 2624 940
imp 4120 982
imp 10511 89
imp 10512 89
imp 265 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 10521 1305
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 1311 2702
imp 2695 10527
imp 10528 89
imp 10526 10529
imp 10530 89
imp 10531 89
imp 1859 10532
imp 10533 89
imp 10534 89
imp 10510 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 2545
imp 10509 10541
imp 10477 10542
all 10543
all 10544
all 10545
imp 207 10546
imp 1551 10547
imp 2292 10548
imp 3875 2474
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 2442 3793
imp 3786 10555
imp 10556 89
imp 10554 10557
imp 10558 89
imp 10559 89
imp 2472 10560
imp 10561 89
imp 10562 89
imp 3860 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 3720 942
imp 1273 3744
all 10570
all 10571
imp 10572 1292
imp 10573 89
imp 10574 89
imp 265 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 1545
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 1551 3793
imp 3786 10589
imp 10590 89
imp 10588 10591
imp 10592 89
imp 10593 89
imp 2494 10594
imp 10595 89
imp 10596 89
imp 10569 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
imp 3720 940
imp 4308 982
imp 10604 89
imp 10605 89
imp 265 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10614 1305
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 10619 4623
imp 10620 89
imp 10621 89
imp 1859 10622
imp 10623 89
imp 10624 89
imp 10603 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 2545
imp 10602 10631
imp 10568 10632
all 10633
all 10634
all 10635
imp 207 10636
imp 2471 10637
imp 3204 10638
all 10639
spec 2556 285 4479
spec 10640 142 10641
spec 10549 127 10642
mp 2568 10643 4479
mp 1311 10644 4479
mp 1092 10645 4479
spec 10452 17 10646
spec 10357 5 10647
spec 10247 1 10648
mp 2569 4479 4479
intro 10650
intro 10651
mp 2573 4479 10652
intro 10653
dne 10654
mp 2568 10655 4479
mp 2493 10649 10656
mp 2575 4479 4479
intro 10658
intro 10659
mp 2578 4479 10660
intro 10661
dne 10662
mp 2568 10663 4479
mp 2513 10657 10664
mp 2580 4479 4479
intro 10666
intro 10667
mp 2583 4479 10668
intro 10669
dne 10670
mp 2568 10671 4479
mp 2544 10665 10672
mp 2545 4479 10673
intro 10674
mp 2570 10149 10675
intro 10676
dne 10677
intro 10678
intro 10679
intro 10680
gen 10681
gen 10682
gen 10683
intro 10684
intro 10685
gen 10686
gen 10687
gen 10688
mp 2595 10112 10689
intro 10690
= 127 18
imp 3017 942
imp 1273 3035
all 10694
all 10695
imp 10696 1292
imp 10697 89
imp 10698 89
imp 265 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 1545
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 10232
imp 10713 89
imp 10714 89
imp 2494 10715
imp 10716 89
imp 10717 89
imp 10693 10718
imp 10719 89
imp 10720 89
all 10721
= 142 2390
imp 10359 940
imp 4524 10376
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 10385
imp 10730 89
imp 10731 89
imp 10724 10732
imp 10733 89
imp 10734 89
imp 4513 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
+ 142 127
= 1 10741
imp 10740 10742
imp 3017 2391
imp 10151 2391
imp 2400 3035
all 10746
all 10747
imp 10748 2421
imp 10749 89
imp 10750 89
imp 265 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
= 2433 3558
imp 10760 89
imp 10759 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
= 3062 69
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
imp 10174 10771
imp 3060 10772
imp 10773 89
imp 10766 10774
imp 10775 89
imp 10776 89
imp 10745 10777
imp 10778 89
imp 10779 89
imp 10744 10780
imp 10781 89
= 10741 0
imp 3209 10783
imp 10249 10783
+ 1374 827
= 184 10786
imp 10787 89
all 10788
imp 10789 89
imp 10790 2744
all 10791
all 10792
+ 794 628
s 10794
* 10795 5
s 10796
= 769 10797
imp 10798 89
all 10799
imp 10800 89
* 1 10797
+ 10802 127
= 17 10803
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
imp 10801 10808
imp 10809 89
imp 10810 89
imp 10793 10811
imp 10812 89
imp 10813 89
imp 265 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
imp 10822 10266
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 10827 10275
imp 10828 89
imp 10829 89
imp 10785 10830
imp 10831 89
imp 10832 89
imp 10784 10833
imp 10834 89
= 4639 0
imp 10836 940
= 64 4821
imp 10838 89
imp 10521 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10836 89
imp 10845 2702
imp 2695 10846
imp 10847 89
imp 10844 10848
imp 10849 89
imp 10850 89
imp 10837 10851
imp 10852 89
imp 10853 89
imp 10510 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
+ 285 142
= 1 10860
imp 10859 10861
all 10862
imp 10835 10863
= 4821 0
imp 10865 940
= 64 5067
imp 10867 89
imp 10614 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10865 89
imp 10874 3793
imp 3786 10875
imp 10876 89
imp 10873 10877
imp 10878 89
imp 10879 89
imp 10866 10880
imp 10881 89
imp 10882 89
imp 10603 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 1037
all 10889
imp 10737 10890
all 10891
imp 10521 995
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 1005 2702
imp 2695 10898
imp 10899 89
imp 10897 10900
imp 10901 89
imp 10902 89
imp 943 10903
imp 10904 89
imp 10905 89
imp 10510 10906
imp 10907 89
imp 7825 1305
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 1311 4022
imp 4015 10914
imp 10915 89
imp 10913 10916
imp 10917 89
imp 10918 89
imp 1859 10919
imp 10920 89
imp 10921 89
imp 7959 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 1037
all 10928
imp 10908 10929
all 10930
all 10931
spec 1911 628 4479
spec 10932 2434 10933
spec 10892 2390 10934
spec 10864 59 10935
= 1405 628
imp 10937 89
imp 3128 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
= 3062 17
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 5102 10948
imp 3060 10949
imp 10950 89
imp 10943 10951
imp 10952 89
imp 10953 89
imp 10189 10954
imp 10955 89
imp 10956 89
imp 3113 10957
imp 10958 89
imp 2778 1268
= 1243 794
imp 10961 89
imp 3357 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
= 3249 127
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
imp 5396 10972
imp 3247 10973
imp 10974 89
imp 10967 10975
imp 10976 89
imp 10977 89
imp 10960 10978
imp 10979 89
imp 10980 89
imp 3332 10981
imp 10982 89
imp 10017 5096
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10988 10341
imp 10989 89
imp 10990 89
imp 10189 10991
imp 10992 89
imp 10993 89
imp 10003 10994
imp 10995 89
* 1 163
= 10997 2789
imp 10998 89
imp 10822 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
= 3249 163
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
imp 10272 11009
imp 3247 11010
imp 11011 89
imp 11004 11012
imp 11013 89
imp 11014 89
imp 10785 11015
imp 11016 89
imp 11017 89
imp 10784 11018
imp 11019 89
imp 10996 11020
imp 10983 11021
imp 5102 11022
imp 5396 11023
imp 3434 11024
imp 2719 1507
= 1405 827
imp 11027 89
imp 3599 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
= 3498 17
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 3136 11038
imp 2608 11039
imp 11040 89
imp 11033 11041
imp 11042 89
imp 11043 89
imp 11026 11044
imp 11045 89
imp 11046 89
imp 3571 11047
imp 11048 89
imp 3439 1268
imp 2869 3461
all 11051
all 11052
imp 11053 3346
imp 11054 89
imp 11055 89
imp 265 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 11064 5390
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 11069 10436
imp 11070 89
imp 11071 89
imp 10960 11072
imp 11073 89
imp 11074 89
imp 11050 11075
imp 11076 89
= 10860 0
imp 3439 11078
imp 10359 11078
+ 1799 1374
= 184 11081
imp 11082 89
all 11083
imp 11084 89
imp 11085 3461
all 11086
all 11087
s 2396
* 11089 5
s 11090
= 769 11091
imp 11092 89
all 11093
imp 11094 89
* 1 11091
+ 11096 127
= 17 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11095 11102
imp 11103 89
imp 11104 89
imp 11088 11105
imp 11106 89
imp 11107 89
imp 265 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
= 2433 4639
imp 11117 89
imp 11116 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
= 3498 69
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 10382 11128
imp 2608 11129
imp 11130 89
imp 11123 11131
imp 11132 89
imp 11133 89
imp 11080 11134
imp 11135 89
imp 11136 89
imp 11079 11137
imp 11138 89
imp 11077 11139
imp 11049 11140
imp 5396 11141
imp 3136 11142
imp 2619 11143
all 11144
= 1405 1374
imp 11146 89
imp 2838 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
= 2697 17
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
imp 3061 11157
imp 2695 11158
imp 11159 89
imp 11152 11160
imp 11161 89
imp 11162 89
imp 3019 11163
imp 11164 89
imp 11165 89
imp 2802 11166
imp 11167 89
imp 10490 3130
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 3136 2702
imp 2695 11174
imp 11175 89
imp 11173 11176
imp 11177 89
imp 11178 89
imp 9824 11179
imp 11180 89
imp 11181 89
imp 10478 11182
imp 11183 89
+ 621 17
= 11185 0
imp 2624 11186
imp 10836 11186
+ 2299 794
= 184 11189
imp 11190 89
all 11191
imp 11192 89
imp 11193 2651
all 11194
all 11195
+ 1374 621
s 11197
* 11198 5
s 11199
= 769 11200
imp 11201 89
all 11202
imp 11203 89
* 1 11200
+ 11205 127
= 17 11206
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 11204 11211
imp 11212 89
imp 11213 89
imp 11196 11214
imp 11215 89
imp 11216 89
imp 265 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
= 2433 4821
imp 11226 89
imp 11225 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
= 2697 69
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 10845 11237
imp 2695 11238
imp 11239 89
imp 11232 11240
imp 11241 89
imp 11242 89
imp 11188 11243
imp 11244 89
imp 11245 89
imp 11187 11246
imp 11247 89
imp 11184 11248
imp 11168 11249
imp 3136 11250
imp 3061 11251
imp 3715 11252
all 11253
all 11254
= 1405 1799
imp 11256 89
imp 3875 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
= 3788 17
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
imp 3248 11267
imp 3786 11268
imp 11269 89
imp 11262 11270
imp 11271 89
imp 11272 89
imp 6207 11273
imp 11274 89
imp 11275 89
imp 3860 11276
imp 11277 89
imp 10583 3051
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 3061 3793
imp 3786 11284
imp 11285 89
imp 11283 11286
imp 11287 89
imp 11288 89
imp 10479 11289
imp 11290 89
imp 11291 89
imp 10569 11292
imp 11293 89
imp 3720 2391
imp 10865 2391
imp 2400 3744
all 11297
all 11298
imp 11299 2421
imp 11300 89
imp 11301 89
imp 265 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
= 2433 5067
imp 11311 89
imp 11310 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
= 3788 69
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 10874 11322
imp 3786 11323
imp 11324 89
imp 11317 11325
imp 11326 89
imp 11327 89
imp 11296 11328
imp 11329 89
imp 11330 89
imp 11295 11331
imp 11332 89
imp 11294 11333
imp 11278 11334
imp 3061 11335
imp 3248 11336
imp 3944 11337
all 11338
all 11339
all 11340
= 1405 2299
imp 11342 89
imp 4093 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
= 4017 17
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 2946 11353
imp 4015 11354
imp 11355 89
imp 11348 11356
imp 11357 89
imp 11358 89
imp 2924 11359
imp 11360 89
imp 11361 89
imp 4078 11362
imp 11363 89
imp 7417 1305
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 11369 10916
imp 11370 89
imp 11371 89
imp 1269 11372
imp 11373 89
imp 11374 89
imp 7401 11375
imp 11376 89
imp 3949 2391
* 1799 142
= 11379 0
imp 11380 2391
imp 2400 3973
all 11382
all 11383
imp 11384 2421
imp 11385 89
imp 11386 89
imp 265 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
* 2299 285
= 2433 11396
imp 11397 89
imp 11395 11398
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
imp 11380 89
= 4017 69
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 11404 11409
imp 4015 11410
imp 11411 89
imp 11403 11412
imp 11413 89
imp 11414 89
imp 11381 11415
imp 11416 89
imp 11417 89
imp 11378 11418
imp 11419 89
imp 11377 11420
imp 11364 11421
imp 1311 11422
imp 2946 11423
imp 4163 11424
all 11425
all 11426
all 11427
all 11428
imp 4281 2331
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
= 4215 17
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 1551 11439
imp 4213 11440
imp 11441 89
imp 11434 11442
imp 11443 89
imp 11444 89
imp 1508 11445
imp 11446 89
imp 11447 89
imp 4266 11448
imp 11449 89
imp 8024 1305
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 1311 4220
imp 4213 11456
imp 11457 89
imp 11455 11458
imp 11459 89
imp 11460 89
imp 1269 11461
imp 11462 89
imp 11463 89
imp 8009 11464
imp 11465 89
imp 4168 2391
imp 2400 4188
all 11468
all 11469
imp 11470 2421
imp 11471 89
imp 11472 89
imp 265 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 11481 2436
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
= 4215 69
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
imp 2442 11491
imp 4213 11492
imp 11493 89
imp 11486 11494
imp 11495 89
imp 11496 89
imp 2395 11497
imp 11498 89
imp 11499 89
imp 11467 11500
imp 11501 89
imp 11466 11502
imp 11450 11503
imp 1311 11504
imp 1551 11505
imp 5165 11506
all 11507
all 11508
all 11509
all 11510
all 11511
spec 2469 628 4479
spec 11512 621 11513
spec 11429 285 11514
spec 11341 127 11515
spec 11255 17 11516
spec 11145 5 11517
spec 11025 1 11518
mp 3204 11519 4479
mp 5102 11520 4479
mp 1551 11521 4479
mp 10959 11522 4479
mp 10720 11523 4479
mp 10782 10936 11524
spec 10743 142 11525
mp 10286 11526 4479
mp 10723 4479 11527
intro 11528
gen 11529
mp 10722 4479 11530
intro 11531
dne 11532
mp 10692 4479 11533
intro 11534
gen 11535
mp 2512 4479 11536
intro 11537
dne 11538
intro 11539
intro 11540
intro 11541
gen 11542
gen 11543
gen 11544
intro 11545
intro 11546
intro 11547
gen 11548
gen 11549
gen 11550
mp 2557 10691 11551
intro 11552
imp 3017 10783
imp 10151 10783
imp 10790 3035
all 11556
all 11557
imp 11558 10811
imp 11559 89
imp 11560 89
imp 265 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
= 8839 3558
imp 11570 89
imp 11569 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
= 3062 462
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
imp 10174 11581
imp 3060 11582
imp 11583 89
imp 11576 11584
imp 11585 89
imp 11586 89
imp 11555 11587
imp 11588 89
imp 11589 89
imp 11554 11590
imp 11591 89
imp 3128 2331
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 1551 10948
imp 3060 11598
imp 11599 89
imp 11597 11600
imp 11601 89
imp 11602 89
imp 1508 11603
imp 11604 89
imp 11605 89
imp 3113 11606
imp 11607 89
imp 3209 11078
imp 10249 11078
imp 11085 2744
all 11611
all 11612
imp 11613 11105
imp 11614 89
imp 11615 89
imp 265 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
* 1 1451
= 11625 2789
imp 11626 89
imp 11624 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
= 3249 1451
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 10272 11637
imp 3247 11638
imp 11639 89
imp 11632 11640
imp 11641 89
imp 11642 89
imp 11610 11643
imp 11644 89
imp 11645 89
imp 11609 11646
imp 11647 89
= 250 51
imp 11649 89
all 11650
imp 11651 89
spec 196 51 4479
= 3435 5
imp 11654 89
all 11655
imp 11656 89
= 250 5
imp 11658 89
all 11659
imp 11660 89
imp 11657 11661
imp 2608 11662
imp 123 11661
imp 1034 11664
all 11665
spec 140 249 4479
spec 11666 794 11667
spec 11663 51 11668
mp 3247 4479 4479
intro 11670
intro 11671
mp 3433 4479 11672
intro 11673
dne 11674
mp 3247 11669 11675
mp 3209 11676 4479
mp 11652 11653 11677
intro 11678
dne 11679
intro 11680
mp 11609 4479 11681
= 0 3558
= 328 2789
imp 11684 89
all 11685
imp 11686 89
spec 7368 3558 7369
= 328 9465
imp 11689 89
all 11690
imp 11691 89
imp 361 11692
imp 3842 11693
spec 368 628 4479
spec 11694 621 11695
imp 7365 89
= 2 794
imp 11698 89
all 11699
imp 11700 89
imp 7367 361
imp 112 11702
spec 225 0 4479
spec 11703 628 11704
spec 112 628 4479
mp 11701 11705 11706
refl 0
law 11708
subst 206 0 628 4479 11709
mp 2778 4479 11710
intro 11711
mp 11697 11707 11712
mp 2784 11696 11713
= 0 621
imp 11715 89
= 2 628
imp 11717 89
all 11718
imp 11719 89
spec 11703 621 11704
spec 112 621 4479
mp 11720 11721 11722
subst 206 0 621 4479 11709
mp 2779 4479 11724
intro 11725
mp 11716 11723 11726
mp 3553 11714 11727
mp 11687 11688 11728
= 1 2789
refl 3558
law 11731
subst 11730 3558 0 4479 11732
mp 11683 11729 11733
intro 11734
mp 10249 11735 4479
intro 11736
dne 11737
intro 11738
mp 11610 4479 11739
s 1451
+ 11741 1
= 11742 10797
imp 11743 89
all 11744
imp 11745 89
+ 10802 1451
= 17 11747
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
imp 11746 11752
imp 11753 89
imp 11754 89
imp 11558 11755
imp 11756 89
imp 11757 89
imp 265 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
* 59 462
= 11767 3558
imp 11768 89
imp 11766 11769
imp 11770 89
spec 11630 59 4479
= 1629 11091
imp 11773 89
all 11774
imp 11775 89
+ 11096 1627
= 17 11777
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 11776 11782
imp 11783 89
imp 11784 89
imp 11613 11785
imp 11786 89
imp 11787 89
imp 265 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 3357 11796
+ 2299 621
= 184 11798
imp 11799 89
all 11800
imp 11801 89
imp 11802 3461
all 11803
all 11804
s 7536
+ 11806 1
+ 1374 142
s 11808
* 11809 5
s 11810
= 11807 11811
imp 11812 89
all 11813
imp 11814 89
* 1 11811
+ 11816 7536
= 17 11817
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
imp 11815 11822
imp 11823 89
imp 11824 89
imp 11805 11825
imp 11826 89
imp 11827 89
imp 265 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 4582 11836
all 11837
imp 10155 9136
imp 11839 89
imp 11840 89
imp 265 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 8481 2651
all 11850
all 11851
= 1629 8491
imp 11853 89
all 11854
imp 11855 89
+ 8496 1627
= 17 11857
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
imp 11856 11862
imp 11863 89
imp 11864 89
imp 11852 11865
imp 11866 89
imp 11867 89
imp 265 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 7459 11876
all 11877
all 11878
imp 10264 11879
imp 1623 3744
all 11881
all 11882
imp 11883 1647
imp 11884 89
imp 11885 89
imp 265 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 8476 11894
all 11895
all 11896
imp 4582 11897
all 11898
spec 1664 794 4479
spec 11899 285 11900
spec 11880 5 11901
mp 11849 11902 4479
spec 11838 142 11903
spec 11797 1 11904
mp 3128 11905 4479
mp 11766 4479 11906
* 69 1451
= 11908 1
* 5 127
* 11910 1405
* 2198 11910
= 11912 1
* 628 1405
* 794 11910
= 11915 3062
refl 11914
law 11917
subst 11916 1405 621 4479 11918
* 1 11910
= 11912 11920
refl 11911
law 11922
subst 11921 11910 628 4479 11923
subst 11913 11914 3558 11919 11924
* 5 2203
* 1 11926
= 1 11912
* 1 2203
* 5 11929
* 127 142
* 5 11931
* 17 11932
= 11933 1
* 64 2203
* 8636 1
* 5 70
= 11936 11937
spec 86 1 4479
spec 85 5 11939
spec 11938 2203 11940
* 59 2203
* 69 11931
* 1 11931
= 11943 11944
= 70 1405
spec 66 5 4479
spec 11946 1 11947
refl 11942
law 11949
subst 11945 59 64 11948 11950
= 1 11943
spec 7555 1 7556
spec 84 2203 11953
subst 11952 11942 11930 11954 11950
subst 11934 11942 11935 11951 11955
subst 11934 11935 11927 11941 11956
* 127 1405
* 5 11958
* 142 11910
* 17 11960
= 11961 70
= 11960 1
* 5 1451
= 11964 59
* 1 142
= 1006 11966
spec 66 127 4479
spec 11967 17 11968
refl 8839
law 11970
subst 11965 462 2203 11969 11971
* 1243 17
* 7547 1
* 5 1006
= 11974 11975
spec 85 127 11939
spec 11976 17 11977
* 370 17
* 1461 127
= 11980 1243
spec 11967 1 11968
refl 11979
law 11983
subst 11981 370 1243 11982 11984
= 1 11980
* 2012 1
* 285 59
= 11987 11988
all 11989
spec 86 127 4479
spec 11990 1 11991
spec 8658 17 11992
subst 11986 11979 11958 11993 11984
subst 11963 11979 11973 11985 11994
subst 11963 11973 8839 11978 11995
subst 11963 8839 11929 11972 11996
refl 11959
law 11998
subst 11962 11958 11929 11997 11999
* 2198 1
* 17 1006
= 12001 12002
spec 7555 127 7556
spec 12003 1405 12004
subst 11913 11959 11930 12000 12005
subst 11913 11930 11927 11957 12006
subst 11928 11911 11927 12007 11923
* 64 462
* 8636 1451
= 12010 11936
refl 12009
law 12012
subst 12011 462 2203 11969 12013
= 11908 11625
refl 11767
law 12016
subst 12015 59 64 11948 12017
subst 11909 12009 11935 12014 12018
subst 11909 11935 11927 11941 12019
subst 11909 11927 11911 12008 12020
subst 11909 11911 3558 11925 12021
mp 11768 11907 12022
intro 12023
mp 11771 11772 12024
intro 12025
mp 11632 4479 12026
= 3249 142
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
= 3498 285
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
= 3498 2012
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
imp 3503 12042
imp 12037 12043
imp 2619 12044
imp 2702 11237
imp 11157 12046
imp 3715 12047
all 12048
spec 2276 794 4479
spec 12049 127 12050
spec 12045 17 12051
mp 3434 12052 4479
= 11966 794
imp 12054 89
imp 10264 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 5396 12032
imp 3247 12061
imp 12062 89
imp 12060 12063
imp 12064 89
imp 12065 89
imp 9909 12066
imp 12067 89
imp 12068 89
imp 10248 12069
imp 12070 89
imp 3439 2779
imp 2808 3461
all 12073
all 12074
imp 12075 2827
imp 12076 89
imp 12077 89
imp 265 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 12086 3130
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
imp 12091 10416
imp 12092 89
imp 12093 89
imp 9968 12094
imp 12095 89
imp 12096 89
imp 12072 12097
imp 12098 89
imp 12099 10415
imp 2625 940
imp 10521 3051
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 12106 10498
imp 12107 89
imp 12108 89
imp 12101 12109
imp 12110 89
imp 12111 89
imp 10510 12112
imp 12113 89
imp 12114 10497
all 12115
imp 10614 995
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 1005 3793
imp 3786 12122
imp 12123 89
imp 12121 12124
imp 12125 89
imp 12126 89
imp 943 12127
imp 12128 89
imp 12129 89
imp 10603 12130
imp 12131 89
imp 12132 12123
all 12133
all 12134
spec 1753 794 4479
spec 12135 628 12136
spec 12116 285 12137
spec 12100 127 12138
mp 12071 12139 4479
mp 3247 12140 11675
mp 5396 12141 4479
mp 12032 12053 12142
= 1243 628
imp 12144 89
imp 3357 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 5102 10972
imp 3247 12151
imp 12152 89
imp 12150 12153
imp 12154 89
imp 12155 89
imp 9745 12156
imp 12157 89
imp 12158 89
imp 3332 12159
imp 12160 89
imp 3599 5390
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12166 10436
imp 12167 89
imp 12168 89
imp 9909 12169
imp 12170 89
imp 12171 89
imp 3571 12172
imp 12173 89
imp 12174 10435
imp 2719 940
imp 10521 3130
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 12181 11176
imp 12182 89
imp 12183 89
imp 12176 12184
imp 12185 89
imp 12186 89
imp 10510 12187
imp 12188 89
imp 12189 11175
all 12190
spec 12135 621 12136
spec 12191 142 12192
spec 12175 17 12193
mp 12161 12194 4479
mp 3247 12195 11675
mp 5102 12196 4479
mp 10972 12143 12197
intro 12198
intro 12199
mp 11639 12027 12200
intro 12201
mp 11642 11740 12202
intro 12203
mp 11645 11682 12204
intro 12205
intro 12206
mp 2330 4479 4479
intro 12208
intro 12209
mp 11593 4479 12210
intro 12211
dne 12212
mp 2330 12207 12213
intro 12214
mp 3128 4479 4479
intro 12216
intro 12217
mp 11593 4479 12218
intro 12219
dne 12220
mp 3128 12215 12221
intro 12222
mp 11594 12223 4479
mp 11648 4479 12224
intro 12225
gen 12226
mp 11596 4479 12227
intro 12228
dne 12229
intro 12230
mp 11599 4479 4479
intro 12232
intro 12233
mp 11601 4479 12234
intro 12235
dne 12236
mp 11599 12231 12237
intro 12238
mp 11597 4479 4479
intro 12240
intro 12241
mp 11601 4479 12242
intro 12243
dne 12244
mp 11597 12239 12245
intro 12246
mp 11602 4479 4479
intro 12248
intro 12249
mp 11604 4479 12250
intro 12251
dne 12252
mp 11602 12247 12253
intro 12254
mp 1508 4479 4479
intro 12256
intro 12257
mp 11604 4479 12258
intro 12259
dne 12260
mp 1508 12255 12261
intro 12262
mp 11605 4479 4479
intro 12264
intro 12265
mp 11607 4479 12266
intro 12267
dne 12268
mp 11605 12263 12269
intro 12270
mp 3113 4479 4479
intro 12272
intro 12273
mp 11607 4479 12274
intro 12275
dne 12276
mp 3113 12271 12277
intro 12278
mp 11608 12279 4479
intro 12280
mp 2332 4479 12210
intro 12282
dne 12283
mp 2330 12281 12284
intro 12285
mp 2329 4479 4479
intro 12287
intro 12288
mp 2332 4479 12289
intro 12290
dne 12291
mp 2329 12286 12292
intro 12293
mp 2333 12294 4479
mp 11592 4479 12295
intro 12296
gen 12297
mp 2335 4479 12298
intro 12299
dne 12300
intro 12301
mp 2344 4479 4479
intro 12303
intro 12304
mp 2346 4479 12305
intro 12306
dne 12307
mp 2344 12302 12308
intro 12309
mp 2336 4479 4479
intro 12311
intro 12312
mp 2346 4479 12313
intro 12314
dne 12315
mp 2336 12310 12316
intro 12317
mp 2347 4479 4479
intro 12319
intro 12320
mp 2349 4479 12321
intro 12322
dne 12323
mp 2347 12318 12324
intro 12325
mp 2349 4479 12258
intro 12327
dne 12328
mp 1508 12326 12329
intro 12330
mp 2350 4479 4479
intro 12332
intro 12333
mp 2352 4479 12334
intro 12335
dne 12336
mp 2350 12331 12337
intro 12338
mp 2298 4479 4479
intro 12340
intro 12341
mp 2352 4479 12342
intro 12343
dne 12344
mp 2298 12339 12345
intro 12346
mp 2353 12347 4479
intro 12348
intro 12349
intro 12350
intro 12351
intro 12352
gen 12353
gen 12354
gen 12355
gen 12356
gen 12357
gen 12358
gen 12359
mp 2470 11553 12360
intro 12361
imp 378 1096
imp 1096 378
imp 12364 89
imp 12363 12365
imp 606 2242
all 12367
imp 481 1035
imp 397 12369
all 12370
= 59 161
imp 12372 89
all 12373
imp 12374 89
imp 12375 397
imp 397 12375
imp 12377 89
imp 12376 12378
imp 12379 89
imp 12371 12380
all 12381
spec 2268 5 4479
spec 12382 1 12383
spec 2266 17 12384
mp 1502 4479 4479
intro 12386
intro 12387
mp 1504 4479 12388
intro 12389
dne 12390
spec 1501 1 12391
mp 606 12392 4479
mp 1036 12393 4479
subst 606 1 127 12394 4479
mp 2069 4479 12395
intro 12396
dne 12397
intro 12398
intro 12399
gen 12400
mp 12368 12385 12401
mp 12363 4479 4479
intro 12403
intro 12404
mp 12366 12402 12405
intro 12406
dne 12407
mp 378 12408 4479
mp 1096 4479 12409
intro 12410
intro 12411
intro 12412
intro 12413
gen 12414
gen 12415
gen 12416
mp 2277 12362 12417
intro 12418
imp 2207 397
imp 397 2207
imp 12421 89
imp 12420 12422
= 59 11931
imp 12424 89
all 12425
imp 12426 89
imp 12427 525
imp 525 12427
imp 12429 89
imp 12428 12430
imp 12431 89
imp 12371 12432
imp 12375 606
imp 606 12375
imp 12435 89
imp 12434 12436
imp 12437 89
imp 2244 12438
all 12439
spec 2256 5 4479
spec 12440 17 12441
spec 12433 1 12442
mp 2260 12443 4479
mp 12420 4479 4479
intro 12445
intro 12446
mp 12423 12444 12447
intro 12448
dne 12449
subst 1599 69 8636 8649 4479
mp 2207 12450 12451
intro 12452
mp 2261 4479 12453
= 70 127
imp 12455 89
all 12456
imp 12457 89
= 70 163
imp 12459 89
all 12460
imp 12461 89
imp 12458 12462
spec 381 1 4479
spec 380 5 12464
spec 12463 17 12465
mp 397 12466 4479
subst 1599 8636 69 10092 12467
intro 12468
mp 2262 12454 12469
intro 12470
intro 12471
gen 12472
gen 12473
gen 12474
mp 2269 12419 12475
intro 12476
* 17 51
spec 53 17 4479
= 59 163
imp 12480 89
all 12481
imp 12482 89
imp 525 2229
imp 397 12484
all 12485
imp 12486 89
imp 2225 12487
imp 12488 89
imp 12489 89
imp 97 12490
imp 12491 89
= 55 127
imp 12493 89
all 12494
imp 12495 89
imp 606 2229
imp 525 12497
all 12498
imp 12499 89
imp 12496 12500
imp 12501 89
imp 12502 89
imp 2225 12503
imp 12504 89
= 59 1451
imp 12506 89
all 12507
imp 12508 89
* 142 51
= 59 12510
imp 12511 89
all 12512
imp 12513 89
imp 12509 12514
imp 12375 12515
imp 12505 12516
= 55 142
imp 12518 89
all 12519
imp 12520 89
imp 481 2229
imp 606 12522
all 12523
imp 12524 89
imp 12521 12525
imp 12526 89
imp 12527 89
imp 12496 12528
imp 12529 89
= 59 12478
imp 12531 89
all 12532
imp 12533 89
imp 2202 12534
imp 2207 12535
imp 12530 12536
all 12537
imp 2183 606
imp 481 12539
all 12540
imp 12541 89
imp 2175 12542
imp 12543 89
imp 12544 89
imp 2179 12545
imp 12546 89
imp 2197 2207
imp 2202 12548
imp 12547 12549
all 12550
all 12551
spec 2214 1 4479
spec 2213 5 12553
spec 12552 51 12554
spec 12538 17 12555
spec 12517 1 12556
spec 2240 1 4479
spec 2239 5 12558
mp 2244 12559 4479
mp 12492 12557 12560
= 1405 70
spec 12481 17 4479
= 1 163
spec 8647 1 8648
refl 70
law 12566
subst 12564 70 1405 12565 12567
mp 12562 12563 12568
intro 12569
mp 12483 12561 12570
mp 2248 12571 4479
subst 1599 12478 17 12479 12572
intro 12573
mp 2249 4479 12574
= 70 142
imp 12576 89
all 12577
imp 12578 89
= 70 1461
imp 12580 89
all 12581
imp 12582 89
imp 12579 12583
spec 380 17 12464
spec 12584 5 12585
mp 525 12586 4479
intro 12587
mp 2250 12575 12588
intro 12589
intro 12590
gen 12591
gen 12592
gen 12593
mp 2257 12477 12594
intro 12595
spec 97 5 4479
mp 2225 4479 12597
spec 97 1 4479
mp 97 4479 12599
spec 2217 1 4479
spec 2216 51 12601
spec 12367 1 4479
mp 525 12603 4479
mp 397 12604 4479
mp 1035 12602 12605
intro 12606
intro 12607
gen 12608
mp 2232 12600 12609
intro 12610
mp 2235 12598 12611
intro 12612
intro 12613
gen 12614
gen 12615
mp 2241 12596 12616
intro 12617
spec 92 5 4479
subst 1096 5 1 4479 12619
intro 12620
gen 12621
gen 12622
mp 2218 12618 12623
intro 12624
= 59 8627
imp 12626 89
all 12627
imp 12628 89
= 59 901
imp 12630 89
all 12631
imp 12632 89
* 142 628
= 59 12634
imp 12635 89
all 12636
imp 12637 89
* 142 621
= 59 12639
imp 12640 89
all 12641
imp 12642 89
imp 12643 397
imp 12638 12644
all 12645
imp 12646 89
imp 12633 12647
imp 12648 89
imp 12649 89
imp 12629 12650
imp 12651 89
imp 12652 89
all 12653
* 285 794
= 59 12655
imp 12656 89
all 12657
imp 12658 89
imp 12659 1964
all 12660
imp 12661 89
imp 397 12662
imp 12663 89
imp 12664 89
imp 12638 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
spec 2166 7547 4479
spec 12670 11910 12671
= 70 11931
imp 12673 89
all 12674
imp 12675 89
= 370 901
imp 12677 89
all 12678
imp 12679 89
= 370 8627
imp 12681 89
all 12682
imp 12683 89
mp 12649 4479 4479
intro 12685
intro 12686
mp 12651 4479 12687
intro 12688
dne 12689
mp 12646 4479 4479
intro 12691
intro 12692
mp 12648 12690 12693
intro 12694
dne 12695
spec 12645 17 12696
= 2193 2193
spec 12682 285 4479
refl 2193
law 12700
mp 12698 12699 12701
intro 12702
mp 12684 12697 12703
= 2198 2198
spec 12678 142 4479
refl 2198
law 12707
mp 12705 12706 12708
intro 12709
mp 12680 12704 12710
= 370 8622
imp 12712 89
all 12713
imp 12714 89
= 70 8622
imp 12716 89
all 12717
imp 12718 89
imp 1096 1010
imp 2069 12720
imp 1599 1555
imp 1421 12722
all 12723
spec 1603 17 4479
spec 12724 5 12725
spec 12721 11931 12726
= 370 12639
imp 12728 89
all 12729
imp 12730 89
= 370 12634
imp 12732 89
all 12733
imp 12734 89
* 285 628
= 59 12736
imp 12737 89
all 12738
imp 12739 89
imp 12740 525
imp 12659 12741
= 70 12639
imp 12743 89
all 12744
imp 12745 89
all 12742
imp 12747 89
imp 12746 12748
= 70 12634
imp 12750 89
all 12751
imp 12752 89
imp 12749 89
imp 12754 89
imp 12753 12755
mp 12754 4479 4479
intro 12757
intro 12758
mp 12756 4479 12759
intro 12760
dne 12761
mp 12747 4479 4479
intro 12763
intro 12764
mp 12749 12762 12765
intro 12766
dne 12767
spec 12742 17 12768
mp 12735 12769 4479
mp 12731 12770 4479
mp 374 12727 12771
= 59 8632
imp 12773 89
all 12774
imp 12775 89
= 7525 2012
imp 12777 89
all 12778
imp 12779 89
imp 1599 12780
= 8698 8765
imp 12782 89
all 12783
imp 12784 89
imp 1599 12785
all 12786
spec 2170 127 4479
spec 12787 1 12788
spec 12781 142 12789
imp 2561 2183
imp 2285 12791
= 1417 621
imp 12793 89
all 12794
imp 12795 89
all 12792
imp 12797 89
imp 12796 12798
= 1417 628
imp 12800 89
all 12801
imp 12802 89
imp 12799 89
imp 12804 89
imp 12803 12805
mp 12804 4479 4479
intro 12807
intro 12808
mp 12806 4479 12809
intro 12810
dne 12811
mp 12797 4479 4479
intro 12813
intro 12814
mp 12799 12812 12815
intro 12816
dne 12817
spec 12792 1 12818
= 8656 12634
imp 12820 89
all 12821
imp 12822 89
imp 12780 1599
imp 1311 12824
imp 12785 1599
imp 1551 12826
all 12827
spec 1706 127 4479
spec 12828 1 12829
spec 12825 621 12830
mp 1092 12831 4479
subst 9376 370 5 4479 9461
mp 12753 4479 4479
intro 12834
intro 12835
mp 12756 4479 12836
intro 12837
dne 12838
subst 12659 5 370 12833 12839
mp 12823 12832 12840
mp 2561 12819 12841
= 8656 12639
imp 12843 89
all 12844
imp 12845 89
spec 12825 285 12830
mp 1092 12847 4479
mp 12746 4479 4479
intro 12849
intro 12850
mp 12749 12762 12851
intro 12852
dne 12853
subst 12740 5 370 12833 12854
mp 12846 12848 12855
mp 2183 12842 12856
mp 481 12790 12857
subst 12776 370 5 4479 12858
mp 12719 12772 12859
mp 12715 4479 12860
intro 12861
gen 12862
mp 1095 12711 12863
intro 12864
dne 12865
mp 12676 4479 12866
intro 12867
gen 12868
mp 12654 12672 12869
intro 12870
dne 12871
mp 2207 4479 12872
intro 12873
= 1 2203
= 1243 0
subst 12876 0 5 9859 9881
refl 8636
law 12878
subst 12875 8636 0 12877 12879
spec 102 1 4479
subst 1599 0 8636 12880 12881
mp 2207 4479 12882
intro 12883
mp 2471 12874 12884
intro 12885
dne 12886
intro 12887
intro 12888
intro 12889
gen 12890
gen 12891
gen 12892
gen 12893
gen 12894
mp 2215 12625 12895
intro 12896
* 1451 1
= 12898 161
imp 12899 89
all 12900
imp 12901 89
spec 12900 1 4479
* 1451 5
= 12904 1
* 142 163
= 12906 1006
refl 8654
law 12908
subst 12907 70 5 4479 12909
= 1 12906
= 12906 1
subst 12907 70 1405 12565 12909
subst 12912 11958 11929 11997 12913
subst 12911 8654 11929 12914 12909
* 11931 5
= 12916 1
* 17 1243
* 127 7547
= 12919 1
* 1405 127
* 11910 1
* 5 370
= 12922 12923
spec 85 17 11939
spec 12924 127 12925
* 70 127
* 163 142
= 12928 11966
refl 12927
law 12930
subst 12929 70 1405 12565 12931
= 1 12928
spec 8659 1 8660
spec 7554 127 12934
subst 12933 12927 12918 12935 12931
subst 12920 12927 12921 12932 12936
subst 12920 12921 11929 12926 12937
* 127 1461
= 12939 370
refl 8639
law 12941
subst 12940 370 1243 11982 12942
* 11931 1
* 127 1006
= 12944 12945
spec 8659 127 8660
spec 12946 1 12947
subst 12917 8639 12918 12943 12948
subst 12917 12918 11929 12938 12949
= 12904 64
refl 1698
law 12952
subst 12951 462 2203 11969 12953
subst 12905 8638 11929 12950 12954
subst 12905 11929 8654 12915 12955
subst 12905 8654 163 12910 12956
mp 1699 12903 12957
intro 12958
mp 12902 4479 12959
intro 12960
gen 12961
mp 1598 4479 12962
intro 12963
dne 12964
intro 12965
gen 12966
gen 12967
gen 12968
mp 2171 12897 12969
intro 12970
= 25 17
imp 12972 89
all 12973
imp 12974 89
= 128 127
imp 12976 89
all 12977
imp 12978 89
imp 481 1964
all 12980
imp 12981 89
imp 397 12982
imp 12983 89
imp 12984 89
imp 606 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 12979 12990
= 25 142
imp 12992 89
all 12993
imp 12994 89
imp 12995 2161
all 12996
spec 2164 5 4479
spec 12997 5 12998
spec 12991 1 12999
spec 107 5 4479
mp 12975 13000 13001
gen 13002
gen 13003
mp 2167 12971 13004
intro 13005
= 25 412
imp 13007 89
all 13008
imp 13009 89
imp 13010 2161
all 13011
all 13012
imp 2164 13013
all 13014
= 25 0
imp 13016 89
all 13017
imp 13018 89
imp 13019 2161
all 13020
all 13021
ind 2164
imp 525 1918
all 13024
imp 13025 89
imp 92 13026
imp 13027 89
imp 13028 89
imp 397 13029
imp 13030 89
spec 2159 1 4479
= 70 17
imp 13033 89
all 13034
imp 13035 89
imp 525 525
imp 397 13037
all 13038
imp 13039 89
imp 13036 13040
imp 13041 89
imp 13042 89
imp 1599 13043
imp 13044 89
spec 1916 5 4479
mp 13019 13046 4479
subst 1037 5 0 13047 9858
spec 1926 1 4479
subst 13045 0 5 13048 13049
mp 13031 13032 13050
intro 13051
intro 13052
gen 13053
gen 13054
mp 13022 13023 13055
imp 942 9378
= 1929 17
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 532 13062
imp 13063 89
imp 602 13064
imp 13065 89
imp 13057 13066
imp 13067 89
imp 13068 89
all 13069
spec 1962 1 4479
spec 1961 5 13071
imp 2152 89
all 13073
imp 13074 89
imp 2095 89
all 13076
= 25 285
imp 13078 89
all 13079
imp 13080 89
imp 13081 2161
= 25 621
imp 13083 89
all 13084
imp 13085 89
imp 13086 2161
all 13087
spec 13088 1 4479
spec 13082 17 13089
= 7 322
imp 13091 89
all 13092
imp 13093 89
spec 247 1 4479
spec 246 127 13095
= 128 322
imp 13097 89
all 13098
imp 13099 89
imp 739 201
imp 2132 13101
= 769 17
imp 13103 89
all 13104
imp 13105 89
= 769 5
imp 13107 89
all 13108
imp 13109 89
imp 123 13110
imp 13106 13111
all 13112
spec 140 208 4479
spec 13113 17 13114
spec 13102 412 13115
mp 13065 4479 4479
intro 13117
intro 13118
mp 13067 4479 13119
intro 13120
dne 13121
= 0 17
imp 13123 89
= 2 127
imp 13125 89
all 13126
imp 13127 89
spec 11703 17 11704
spec 112 17 4479
mp 13128 13129 13130
subst 206 0 17 4479 11709
mp 942 4479 13132
intro 13133
mp 13124 13131 13134
mp 602 13122 13135
mp 532 4479 4479
intro 13137
intro 13138
mp 13063 13136 13139
intro 13140
dne 13141
mp 532 13116 13142
mp 13100 13143 4479
mp 13094 13096 13144
mp 477 13090 13145
imp 2183 2079
all 13147
imp 13148 89
imp 606 13149
imp 13150 89
imp 13151 89
imp 481 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
spec 13155 1 4479
= 17 127
imp 1268 13159
+ 1417 127
= 13161 142
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
imp 1450 13166
imp 13167 89
imp 2905 13168
imp 13169 89
imp 13160 13170
imp 13171 89
imp 2183 397
imp 606 13173
all 13174
imp 13175 89
imp 481 13176
imp 13177 89
imp 13178 89
imp 525 13179
imp 13180 89
imp 13181 13154
imp 13172 13182
= 5 142
imp 1507 13184
+ 1841 17
= 13186 285
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 787 13191
imp 13192 89
imp 3315 13193
imp 13194 89
imp 13185 13195
imp 13196 89
imp 2561 397
imp 525 13198
all 13199
imp 13200 89
imp 2183 13201
imp 13202 89
imp 13203 89
imp 397 13204
imp 13205 89
imp 2561 13173
all 13207
imp 13208 89
imp 481 13209
imp 13210 89
imp 13211 89
imp 2183 13212
imp 13213 89
imp 13206 13214
imp 13197 13215
all 13216
imp 2779 2127
+ 2337 17
= 13219 127
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 947 13224
imp 13225 89
imp 3553 13226
imp 13227 89
imp 13218 13228
imp 13229 89
imp 2285 397
imp 525 13231
all 13232
imp 13233 89
imp 2561 13234
imp 13235 89
imp 13236 89
imp 397 13237
imp 13238 89
imp 2285 1973
all 13240
imp 13241 89
imp 525 13242
imp 13243 89
imp 13244 89
imp 2561 13245
imp 13246 89
imp 13239 13247
imp 13230 13248
all 13249
all 13250
spec 2157 127 4479
spec 13251 17 13252
spec 13217 5 13253
spec 13183 1 13254
mp 2144 13255 4479
mp 2095 13256 4479
mp 2152 13158 13257
intro 13258
mp 13157 4479 13259
intro 13260
gen 13261
mp 13077 13146 13262
intro 13263
dne 13264
mp 13075 4479 13265
intro 13266
gen 13267
mp 13070 13072 13268
intro 13269
dne 13270
mp 2161 4479 13271
intro 13272
subst 13045 0 5 9859 13049
mp 13031 13032 13274
intro 13275
mp 2161 4479 13276
intro 13277
mp 2471 13273 13278
intro 13279
dne 13280
intro 13281
gen 13282
gen 13283
intro 13284
gen 13285
mp 13015 13056 13286
mp 2165 13006 13287
intro 13288
imp 481 13173
all 13290
imp 13291 89
imp 481 13292
imp 13293 89
imp 13294 89
imp 606 13295
imp 13296 89
imp 13297 13154
imp 2183 1964
all 13299
imp 13300 89
imp 397 13301
imp 13302 89
imp 13303 89
imp 481 13304
imp 13305 89
imp 525 13173
all 13307
imp 13308 89
imp 481 13309
imp 13310 89
imp 13311 89
imp 397 13312
imp 13313 89
imp 13306 13314
all 13315
spec 1984 17 4479
spec 13316 127 13317
spec 13298 1 13318
+ 142 1417
= 2022 13320
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
+ 142 8765
+ 285 1841
= 13328 13329
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13181 13297
imp 13336 13337
+ 285 8701
+ 127 2337
= 13339 13340
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 481 13198
all 13348
imp 13349 89
imp 2183 13350
imp 13351 89
imp 13352 89
imp 606 13353
imp 13354 89
imp 13355 13206
imp 13347 13356
all 13357
+ 142 7591
+ 127 3062
= 13359 13360
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
all 13365
imp 13366 89
imp 606 13231
all 13368
imp 13369 89
imp 2561 13370
imp 13371 89
imp 13372 89
imp 525 13373
imp 13374 89
imp 13375 13239
imp 13367 13376
all 13377
all 13378
spec 2100 127 4479
spec 13379 5 13380
spec 13358 17 13381
spec 13338 1 13382
imp 1268 1260
+ 1417 5
= 13385 142
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 1460 13390
imp 13391 89
imp 2905 13392
imp 13393 89
imp 13384 13394
imp 13395 89
+ 17 8765
= 13397 13329
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 13396 13404
imp 940 1499
= 1947 285
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
imp 349 13411
imp 13412 89
imp 332 13413
imp 13414 89
imp 13406 13415
imp 13416 89
+ 621 370
= 2000 13418
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 13417 13425
all 13426
spec 2125 17 4479
spec 13427 127 13428
spec 13405 5 13429
mp 2144 13430 4479
mp 13327 13383 13431
mp 2095 13432 4479
mp 2087 13319 13433
intro 13434
intro 13435
gen 13436
gen 13437
gen 13438
gen 13439
mp 2158 13289 13440
intro 13441
imp 1492 89
all 13443
spec 4607 5 4608
+ 285 1006
= 2044 13446
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
spec 13451 1 4479
+ 5 70
* 17 0
+ 127 13456
= 13455 13457
spec 2117 0 4479
= 2000 1
+ 163 17
= 13461 1
* 127 0
+ 142 13463
= 1 13464
= 13464 1
+ 127 0
add0 127
law 13468
= 13464 143
mul0 17
law 13471
refl 13457
law 13473
subst 13470 13456 0 13472 13474
subst 13466 13467 127 13469 13475
subst 13465 13457 127 13476 13474
= 5 127
imp 942 13478
+ 370 17
= 13480 142
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
imp 844 13485
imp 13486 89
imp 602 13487
imp 13488 89
imp 13479 13489
imp 13490 89
= 162 285
imp 13492 89
imp 1460 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
imp 473 13498
imp 13499 89
imp 1050 13500
imp 13501 89
imp 1049 1499
+ 1006 5
= 13504 285
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
imp 1145 13509
imp 13510 89
imp 473 13511
imp 13512 89
imp 13503 13513
imp 13514 89
imp 13515 1482
imp 13502 13516
+ 7512 1
= 13518 621
imp 13519 89
imp 2909 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 2905 13525
imp 13526 89
imp 1859 13527
imp 13528 89
imp 1268 4615
= 13385 621
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 1460 13535
imp 13536 89
imp 2905 13537
imp 13538 89
imp 13530 13539
imp 13540 89
imp 13541 1463
imp 13529 13542
all 13543
= 1146 628
imp 13545 89
imp 1145 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
imp 602 13551
imp 13552 89
imp 943 13553
imp 13554 89
imp 942 2562
= 1929 628
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 532 13561
imp 13562 89
imp 602 13563
imp 13564 89
imp 13556 13565
imp 13566 89
imp 13567 5133
imp 13555 13568
all 13569
all 13570
spec 2113 127 4479
spec 13571 17 13572
spec 13544 1 13573
spec 13517 5 13574
mp 1492 13575 4479
mp 13491 13576 4479
subst 13462 127 13457 13477 13577
+ 1405 5
= 1 13461
= 13461 42
refl 1947
law 13582
subst 13581 70 1405 12565 13583
subst 13580 1947 13579 13584 13583
+ 5 1405
= 25 42
spec 15 5 4479
spec 13587 1405 13588
= 2000 25
refl 13455
law 13591
subst 13590 70 1405 12565 13592
subst 13460 13586 13579 13589 13593
subst 13460 13579 1947 13585 13594
subst 13460 1947 13457 13578 13595
mp 13458 13459 13596
intro 13597
mp 2119 13454 13598
intro 13599
mp 13453 4479 13600
intro 13601
gen 13602
mp 13444 13445 13603
intro 13604
dne 13605
intro 13606
gen 13607
gen 13608
gen 13609
mp 2126 13442 13610
intro 13611
+ 1451 1
= 13613 285
imp 13614 89
imp 1460 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 473 13620
imp 13621 89
imp 1373 13622
imp 13623 89
imp 13515 1150
imp 13624 13625
imp 473 13626
imp 13541 1466
imp 13529 13628
imp 2905 13629
all 13630
imp 13567 5136
imp 13555 13632
imp 602 13633
all 13634
all 13635
spec 2107 127 4479
spec 13636 17 13637
spec 13631 5 13638
spec 13627 1 13639
mp 602 13640 13135
mp 1157 13641 4479
mp 1940 13642 4479
mp 1129 4479 4479
intro 13644
intro 13645
mp 1131 13643 13646
intro 13647
dne 13648
mp 1129 4479 13649
intro 13650
= 554 1
mp 1928 4479 4479
intro 13653
intro 13654
mp 1939 4479 13655
intro 13656
dne 13657
mp 942 13658 4479
spec 3 1 4479
= 554 13
* 0 5
spec 49 5 4479
= 462 1405
subst 13664 17 0 4479 9211
subst 9877 13662 0 13663 13665
refl 1128
law 13667
subst 13661 69 0 13666 13668
subst 13652 2 1 13660 13669
subst 13652 1 127 13659 13670
mp 1129 4479 13671
intro 13672
mp 1005 13651 13673
intro 13674
dne 13675
intro 13676
intro 13677
gen 13678
gen 13679
gen 13680
gen 13681
mp 2114 13612 13682
intro 13683
mp 1154 4479 4479
intro 13685
intro 13686
mp 1156 4479 13687
intro 13688
dne 13689
mp 602 13690 4479
= 554 142
imp 13692 89
imp 2132 13693
imp 13694 89
= 2133 285
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
imp 2132 13700
imp 13701 89
imp 1450 13697
imp 13703 89
= 2910 621
imp 13705 89
imp 2909 13706
imp 13707 89
imp 2127 89
imp 10113 13709
+ 1451 5
= 13711 285
imp 13712 89
imp 620 13713
imp 13714 89
= 769 621
imp 13716 89
all 13717
imp 13718 89
+ 2393 17
= 13720 621
imp 13721 89
imp 13719 13722
imp 13723 89
+ 2012 1
= 13725 621
imp 13726 89
imp 2909 13727
imp 13728 89
= 142 5
imp 13730 1469
imp 13731 89
imp 13729 13732
imp 13724 13733
= 323 628
imp 13735 89
all 13736
imp 13737 89
+ 2434 127
= 13739 628
imp 13740 89
imp 13738 13741
imp 13742 89
= 9602 628
imp 13744 89
imp 3319 13745
imp 13746 89
= 285 5
imp 10113 89
imp 13748 13749
imp 13750 89
imp 13747 13751
imp 13743 13752
all 13753
= 769 794
imp 13755 89
all 13756
imp 13757 89
+ 3558 17
= 13759 794
imp 13760 89
imp 13758 13761
imp 13762 89
= 8862 794
imp 13764 89
imp 3557 13765
imp 13766 89
= 621 5
imp 13768 1469
imp 13769 89
imp 13767 13770
imp 13763 13771
all 13772
all 13773
= 769 827
imp 13775 89
all 13776
imp 13777 89
* 794 127
+ 13779 17
= 13780 827
imp 13781 89
imp 13778 13782
imp 13783 89
+ 7591 1
= 13785 827
imp 13786 89
imp 2788 13787
imp 13788 89
imp 13789 1471
imp 13784 13790
all 13791
all 13792
all 13793
= 1452 1374
imp 13795 89
imp 1450 13796
imp 13797 89
= 1462 1374
imp 13799 89
imp 1460 13800
imp 13801 89
imp 13802 1471
imp 13798 13803
all 13804
all 13805
all 13806
all 13807
spec 1478 285 4479
spec 13808 142 13809
spec 13794 127 13810
spec 13774 5 13811
spec 13754 1 13812
spec 13734 17 13813
mp 13715 13814 4479
mp 13704 13815 4479
mp 2127 4479 4479
intro 13817
intro 13818
mp 13710 13816 13819
intro 13820
dne 13821
subst 13708 5 17 13822 4479
intro 13823
mp 1450 4479 4479
mp 13696 13825 4479
intro 13826
mp 13704 13824 13827
mp 1456 4479 13828
intro 13829
gen 13830
mp 13698 4479 13831
intro 13832
dne 13833
intro 13834
mp 13699 4479 4479
intro 13836
intro 13837
mp 13701 4479 13838
intro 13839
dne 13840
mp 13699 13835 13841
intro 13842
mp 2132 4479 4479
intro 13844
intro 13845
mp 13701 4479 13846
intro 13847
dne 13848
mp 2132 13843 13849
intro 13850
imp 1049 13184
imp 473 13702
imp 13853 89
imp 13852 13854
mp 13853 4479 4479
intro 13856
intro 13857
mp 13855 4479 13858
intro 13859
dne 13860
mp 473 13861 4479
mp 13702 13851 13862
intro 13863
mp 1147 4479 4479
intro 13865
intro 13866
mp 1149 4479 13867
intro 13868
dne 13869
mp 1147 13864 13870
intro 13871
mp 1145 4479 4479
intro 13873
intro 13874
mp 1149 4479 13875
intro 13876
dne 13877
mp 1145 13872 13878
intro 13879
mp 1150 13880 4479
mp 13695 4479 13881
intro 13882
gen 13883
mp 1152 13691 13884
intro 13885
dne 13886
intro 13887
intro 13888
intro 13889
gen 13890
gen 13891
gen 13892
gen 13893
mp 2108 13684 13894
intro 13895
+ 127 69
+ 0 70
= 13897 13898
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
spec 2010 1 4479
spec 2009 5 13906
+ 142 69
= 13908 13898
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
all 13913
imp 13914 89
+ 142 70
= 13897 13916
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
+ 142 163
+ 285 370
= 13924 13925
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
+ 285 163
+ 17 370
= 13933 13934
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
all 13939
imp 13940 89
= 13924 13934
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13941 13948
imp 13932 13949
+ 285 1461
= 13951 2054
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
= 13951 2045
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 2052 13965
imp 13958 13966
all 13967
spec 2042 1 4479
spec 2041 5 13969
spec 13968 17 13970
spec 13950 0 13971
+ 127 70
= 13908 13973
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
= 2000 13925
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 13941 13987
spec 2064 1 4479
spec 2063 17 13989
spec 13988 5 13990
= 70 285
imp 13992 89
all 13993
imp 13994 89
+ 285 8765
+ 17 1841
= 13996 13997
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
imp 14004 13941
imp 13995 14005
imp 9964 89
all 14007
imp 14008 89
+ 127 8701
+ 17 2337
= 14010 14011
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 14018 2052
imp 14009 14019
all 14020
spec 2074 1 4479
spec 2073 127 14022
spec 14021 17 14023
spec 14006 5 14024
mp 2084 4479 4479
intro 14026
intro 14027
mp 2086 4479 14028
intro 14029
dne 14030
mp 606 4479 4479
intro 14032
intro 14033
mp 2083 14031 14034
intro 14035
dne 14036
mp 606 14025 14037
mp 2021 14038 4479
mp 13980 13991 14039
mp 13923 13972 14040
spec 2077 1 4479
spec 2076 17 14042
mp 525 4479 4479
intro 14044
intro 14045
mp 2086 4479 14046
intro 14047
dne 14048
mp 525 14043 14049
mp 13915 14041 14050
mp 13905 13907 14051
mp 397 4479 14052
mp 606 4479 14037
imp 2183 525
imp 481 14055
all 14056
imp 14057 89
imp 13995 14058
imp 14059 89
imp 14060 89
imp 12579 14061
mp 14060 4479 4479
intro 14063
intro 14064
mp 14062 4479 14065
intro 14066
dne 14067
mp 14057 4479 4479
intro 14069
intro 14070
mp 14059 14068 14071
intro 14072
dne 14073
spec 14056 1 14074
+ 285 69
= 14076 13898
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
spec 2009 127 13906
= 14076 13916
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
+ 621 163
= 14092 13925
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
= 14092 13934
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
all 14104
imp 14105 89
imp 13941 14106
imp 14099 14107
+ 628 1461
= 14109 2054
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
= 14109 2045
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 2052 14123
imp 14116 14124
all 14125
spec 2041 127 13969
spec 14126 17 14127
spec 14108 0 14128
+ 285 70
= 13908 14130
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
spec 13988 127 13990
= 70 621
imp 14139 89
all 14140
imp 14141 89
= 13339 14011
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
imp 14149 13941
imp 14142 14150
= 370 628
imp 14152 89
all 14153
imp 14154 89
+ 127 7591
+ 17 3062
= 14156 14157
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 14164 2052
imp 14155 14165
all 14166
spec 2073 142 14022
spec 14167 17 14168
spec 14151 127 14169
mp 481 14170 4479
+ 142 1841
= 13996 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
+ 621 8701
= 14180 14011
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
+ 17 8701
+ 621 2337
= 14188 14189
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14187 14196
+ 17 7591
= 14198 13360
imp 14199 89
all 14200
imp 14201 89
imp 14202 89
all 14203
imp 14204 89
imp 14164 14205
all 14206
spec 2064 142 4479
spec 14207 127 14208
spec 14197 17 14209
mp 14179 14210 4479
mp 13336 14171 14211
mp 14137 14138 14212
mp 14091 14129 14213
mp 525 14043 4479
mp 13915 14214 14215
mp 14083 14084 14216
mp 606 14075 14217
mp 481 14218 4479
intro 14219
intro 14220
gen 14221
mp 2089 14054 14222
intro 14223
mp 2092 14053 14224
intro 14225
intro 14226
intro 14227
gen 14228
gen 14229
gen 14230
gen 14231
mp 2101 13896 14232
intro 14233
+ 0 1006
= 2044 14235
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
+ 17 13463
= 14243 2001
imp 14244 89
all 14245
imp 14246 89
spec 14240 0 4479
+ 5 13456
= 14249 13898
spec 14245 1 4479
= 14243 1
= 163 1
+ 0 163
= 1 14254
= 14254 1
+ 0 1405
spec 3 1405 4479
= 14254 2
refl 13898
law 14260
subst 14259 70 1405 12565 14261
subst 14256 14257 1405 14258 14262
subst 14255 13898 1405 14263 14261
subst 14253 1405 13898 14264 12565
subst 12564 70 5 4479 12567
subst 1468 70 13898 14265 14266
+ 5 0
add0 5
law 14269
= 14243 25
refl 14249
law 14272
subst 14271 13456 0 13472 14273
subst 14252 14268 5 14270 14274
subst 14252 5 13898 14267 14275
mp 14250 14251 14276
intro 14277
mp 14247 14248 14278
intro 14279
mp 14242 4479 14280
intro 14281
gen 14282
mp 1598 4479 14283
intro 14284
dne 14285
intro 14286
gen 14287
gen 14288
mp 2078 14234 14289
intro 14290
+ 127 1841
= 13328 14292
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
+ 142 2337
= 13339 14300
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
+ 621 7591
+ 285 3062
= 14308 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
* 628 462
+ 285 14317
= 14318 14300
imp 14319 89
all 14320
imp 14321 89
spec 14314 69 4479
* 621 69
+ 142 14324
+ 127 8699
= 14325 14326
spec 14320 70 4479
= 14318 1
* 8690 5
+ 142 14330
* 628 127
* 14332 17
+ 285 14333
= 14334 1
+ 285 8690
= 14336 1
= 13328 1
+ 127 8698
* 14332 5
+ 142 14340
= 14341 1
* 1 8683
+ 14343 127
* 628 163
+ 142 14345
= 1 14346
= 14346 1
+ 127 14343
+ 1 142
= 143 14350
spec 15 127 4479
spec 14351 14343 14352
= 14346 143
= 14345 1
* 621 1405
* 628 11910
= 14357 1
* 1 8690
* 5 14332
= 14360 59
* 1 628
= 2337 14362
spec 66 621 4479
spec 14363 17 14364
refl 14359
law 14366
subst 14361 8690 8683 14365 14367
* 8675 17
* 862 1
* 5 2337
= 14370 14371
spec 85 621 11939
spec 14372 17 14373
* 1841 17
* 8701 127
= 14376 1243
spec 14363 1 14364
refl 14375
law 14379
subst 14377 1841 8675 14378 14380
= 1 14376
* 7591 1
* 794 59
= 14383 14384
all 14385
spec 86 621 4479
spec 14386 1 14387
spec 8704 17 14388
subst 14382 14375 14356 14389 14380
subst 14358 14375 14369 14381 14390
subst 14358 14369 14359 14374 14391
subst 14358 14359 14343 14368 14392
= 14345 2337
refl 8699
law 14395
subst 14394 70 1405 12565 14396
subst 14355 14356 14343 14393 14397
refl 14326
law 14399
subst 14354 8699 14343 14398 14400
subst 14348 14349 14344 14353 14401
subst 14347 14326 14344 14402 14400
= 14341 143
= 14340 1
* 127 628
* 14406 5
= 14407 1
* 17 8675
* 127 862
= 14410 1
* 1405 621
spec 12924 621 12925
* 70 621
* 163 628
= 14415 14362
refl 14414
law 14417
subst 14416 70 1405 12565 14418
= 1 14415
spec 7554 621 12934
subst 14420 14414 14409 14421 14418
subst 14411 14414 14412 14419 14422
subst 14411 14412 14343 14413 14423
* 127 8701
= 14425 370
refl 8685
law 14427
subst 14426 1841 8675 14378 14428
* 14406 1
* 127 2337
= 14430 14431
spec 8659 621 8660
spec 14432 1 14433
subst 14408 8685 14409 14429 14434
subst 14408 14409 14343 14424 14435
= 14340 64
refl 8698
law 14438
subst 14437 8690 8683 14365 14439
subst 14405 8684 14343 14436 14440
refl 14339
law 14442
subst 14404 8698 14343 14441 14443
subst 14342 14349 14344 14353 14444
subst 14342 14344 14326 14403 14445
+ 142 64
= 13328 14447
= 1 14332
refl 8690
law 14450
subst 14449 8690 285 4479 14451
refl 2014
law 14453
subst 14448 285 8690 14452 14454
subst 14338 14339 14326 14446 14455
subst 14337 2014 14326 14456 4479
+ 285 1405
= 14334 14458
refl 14331
law 14460
subst 14459 8690 285 4479 14461
subst 14335 2013 14326 14457 14462
* 5 8683
+ 14464 142
= 1 14334
+ 142 14464
+ 1 285
= 1367 14468
spec 15 142 4479
spec 14469 14464 14470
= 14334 1367
= 14333 1
* 8683 5
* 14406 17
= 14475 1
* 17 1173
* 17 628
* 127 14478
= 14479 1
* 8636 621
spec 8640 621 8641
* 69 621
* 462 628
= 14484 14362
refl 14483
law 14486
subst 14485 69 8636 8649 14487
= 1 14484
spec 8655 621 8661
subst 14489 14483 14477 14490 14487
subst 14480 14483 14481 14488 14491
subst 14480 14481 14464 14482 14492
* 17 8765
* 628 17
* 127 14495
= 14496 370
spec 14363 5 14364
refl 14494
law 14499
subst 14497 8765 1173 14498 14500
spec 14432 5 14433
subst 14476 14494 14477 14501 14502
subst 14476 14477 14464 14493 14503
= 14333 1405
refl 14330
law 14506
subst 14505 8690 8683 14365 14507
subst 14473 14474 14464 14504 14508
subst 14472 14330 14464 14509 14461
subst 14335 14467 14465 14471 14510
subst 14466 14331 14465 14511 14461
= 14318 1367
= 14317 1
* 621 8636
* 628 2203
= 14516 1
* 5 8690
* 17 14332
= 14519 70
refl 14518
law 14521
subst 14520 8690 8683 14365 14522
* 1173 17
* 14478 1
* 17 2337
= 14525 14526
spec 7555 621 7556
spec 14527 17 14528
* 8765 17
* 14495 127
= 14531 1243
refl 14530
law 14533
subst 14532 8765 1173 14498 14534
= 1 14531
* 14495 1
* 628 70
= 14537 14538
spec 14386 5 14387
spec 14539 17 14540
subst 14536 14530 14515 14541 14534
subst 14517 14530 14524 14535 14542
subst 14517 14524 14518 14529 14543
subst 14517 14518 14464 14523 14544
= 14317 2337
refl 14324
law 14547
subst 14546 69 8636 8649 14548
subst 14514 14515 14464 14545 14549
refl 14325
law 14551
subst 14513 14324 14464 14550 14552
subst 14329 14467 14465 14471 14553
subst 14329 14465 14331 14512 14554
subst 14329 14331 14326 14463 14555
mp 14327 14328 14556
intro 14557
mp 14322 14323 14558
intro 14559
mp 14316 4479 14560
intro 14561
gen 14562
mp 2017 4479 14563
intro 14564
dne 14565
mp 14307 4479 14566
intro 14567
gen 14568
mp 2020 4479 14569
intro 14570
dne 14571
mp 14299 4479 14572
intro 14573
gen 14574
mp 2068 4479 14575
intro 14576
dne 14577
intro 14578
intro 14579
gen 14580
gen 14581
gen 14582
gen 14583
mp 2075 14291 14584
intro 14585
spec 13334 1 4479
= 2045 2044
spec 13322 5 4479
+ 142 7512
= 1 14590
refl 2044
law 14592
subst 14591 2044 2045 4479 14593
mp 14588 14589 14594
intro 14595
mp 13324 14587 14596
intro 14597
mp 13336 4479 14598
intro 14599
gen 14600
mp 2048 4479 14601
intro 14602
dne 14603
mp 13327 4479 14604
intro 14605
gen 14606
mp 2051 4479 14607
intro 14608
dne 14609
intro 14610
gen 14611
gen 14612
gen 14613
mp 2065 14586 14614
intro 14615
= 13996 14292
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
= 14180 14300
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
+ 628 7591
= 14631 14309
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
+ 794 9465
+ 621 3249
= 14639 14640
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
* 794 148
+ 628 14648
= 14649 14309
imp 14650 89
all 14651
imp 14652 89
spec 14645 150 4479
* 628 150
+ 621 14655
* 628 25
+ 142 14657
= 14656 14658
spec 14651 25 4479
= 14649 1
+ 621 14332
+ 14662 8701
+ 628 7573
* 794 17
+ 14664 14665
= 14666 1
+ 285 14495
+ 14668 8701
+ 621 13779
+ 14670 14665
= 14671 1
+ 13339 14495
+ 621 14665
+ 14674 13779
= 14675 1
+ 14300 14495
+ 285 7591
+ 14678 13779
= 14679 1
+ 14478 142
+ 14362 14681
* 794 150
+ 285 14683
= 1 14684
= 14684 1
+ 14362 14478
+ 142 14687
* 127 794
+ 1051 14689
+ 285 14690
= 14691 1
+ 142 14478
+ 14362 14693
+ 285 14689
+ 1051 14695
+ 1051 1
= 14696 14697
spec 14469 14478 14470
refl 14694
law 14700
subst 14698 14693 14681 14699 14701
+ 285 14697
+ 1051 1367
= 14703 14704
+ 621 8
+ 5 1792
= 14706 14707
all 14708
spec 34 142 4479
spec 14709 14362 14710
spec 14705 14478 14711
subst 14692 14694 14682 14702 14712
= 14684 1367
= 14683 1
* 628 42
+ 5 127
* 794 14717
= 14718 1
+ 2337 14495
+ 7591 13779
= 14721 1
+ 14362 14495
+ 1051 13779
= 14724 14697
* 1 794
= 3062 14726
spec 66 628 4479
spec 14727 17 14728
refl 14723
law 14730
subst 14725 14495 14478 14729 14731
+ 1 13779
= 14721 14733
spec 14727 1 14728
refl 14720
law 14736
subst 14734 2337 14362 14735 14737
subst 14722 14723 14687 14732 14738
* 794 8
+ 7591 3062
= 14740 14741
* 827 8
+ 9465 3249
= 14743 14744
all 14745
spec 74 628 4479
spec 14746 1 14747
spec 14742 17 14748
subst 14719 14720 14687 14739 14749
= 14683 3062
+ 1 127
= 128 14752
spec 15 17 4479
spec 14753 1 14754
refl 14657
law 14756
subst 14751 25 42 14755 14757
subst 14715 14716 14687 14750 14758
refl 14658
law 14760
subst 14714 14657 14687 14759 14761
subst 14686 14688 14682 14713 14762
subst 14685 14658 14682 14763 14761
+ 14362 142
+ 14765 14478
+ 1051 285
+ 14767 14689
= 14768 1
+ 14767 1
= 14770 14704
+ 7585 5
+ 14772 1
+ 7585 8
= 14773 14774
all 14775
spec 23 14362 4479
spec 14776 142 14777
spec 14771 14478 14778
subst 14769 14694 14682 14702 14779
+ 14765 14495
+ 14767 13779
= 14782 14770
refl 14781
law 14784
subst 14783 14495 14478 14729 14785
= 14679 14733
= 14678 1
+ 142 14362
spec 14469 14362 14470
= 14678 1367
refl 14300
law 14792
subst 14791 2337 14362 14735 14793
subst 14788 14789 14765 14790 14794
refl 14677
law 14796
subst 14787 14300 14765 14795 14797
subst 14680 14781 14766 14786 14798
subst 14680 14766 14682 14780 14799
subst 14680 14682 14658 14764 14800
= 14675 14733
refl 14673
law 14803
subst 14802 13339 14300 4479 14804
subst 14676 14677 14658 14801 14805
+ 14478 285
+ 862 14807
= 1 14675
+ 862 285
+ 14810 14478
* 17 794
+ 14812 621
+ 14813 14689
= 14814 1
+ 285 14478
+ 862 14816
+ 621 14689
+ 14812 14818
+ 14812 1
= 14819 14820
+ 1 621
= 1792 14822
spec 15 285 4479
spec 14823 14478 14824
refl 14817
law 14826
subst 14821 14816 14807 14825 14827
+ 14813 1
+ 14812 1792
= 14829 14830
* 127 827
+ 14832 5
+ 14833 1
+ 14832 8
= 14834 14835
all 14836
spec 23 862 4479
spec 14837 285 14838
spec 14831 14478 14839
subst 14815 14817 14808 14828 14840
+ 14810 14495
+ 14813 13779
= 14843 14829
refl 14842
law 14845
subst 14844 14495 14478 14729 14846
= 14674 1
+ 285 862
spec 14823 862 14824
= 14674 1792
spec 14727 5 14728
refl 13339
law 14853
subst 14851 8701 862 14852 14854
subst 14848 14849 14810 14850 14855
subst 14802 13339 14810 14856 14804
subst 14676 14842 14811 14847 14857
subst 14676 14811 14808 14841 14858
subst 14809 14673 14808 14859 14804
+ 14807 862
+ 14689 621
+ 14862 14812
= 14863 1
+ 14478 14810
+ 14689 14820
+ 14689 1
+ 14812 14867
= 14866 14868
* 142 827
+ 14870 8
+ 14870 1
+ 5 14872
= 14871 14873
all 14874
spec 34 14478 4479
spec 14875 862 14876
spec 14869 285 14877
+ 14478 14849
+ 621 14812
+ 14689 14880
= 14881 14867
refl 14879
law 14883
subst 14882 14849 14810 14850 14884
+ 14862 1
+ 14689 1792
= 14886 14887
+ 14870 5
+ 14889 1
= 14890 14871
all 14891
spec 23 14478 4479
spec 14892 285 14893
spec 14888 862 14894
subst 14864 14879 14865 14885 14895
subst 14864 14865 14808 14878 14896
+ 14807 8701
+ 14862 14665
= 14899 14886
refl 14898
law 14901
subst 14900 8701 862 14852 14902
+ 1 14665
= 14671 14904
= 14670 1
= 14670 1792
refl 14668
law 14908
subst 14907 14495 14478 14729 14909
subst 14906 14816 14807 14825 14910
refl 14669
law 14912
subst 14905 14668 14807 14911 14913
subst 14672 14898 14861 14903 14914
subst 14672 14861 14808 14897 14915
subst 14672 14808 14673 14860 14916
subst 14672 14673 14658 14806 14917
= 14666 14904
refl 14663
law 14920
subst 14919 14662 14668 4479 14921
subst 14667 14669 14658 14918 14922
+ 14406 621
+ 862 14924
= 1 14666
+ 14924 862
+ 7542 628
+ 14928 14812
= 14929 1
+ 862 621
+ 14406 14931
+ 7542 14820
+ 7542 1
+ 14812 14934
= 14933 14935
* 285 827
+ 14937 8
+ 14937 1
+ 5 14939
= 14938 14940
all 14941
spec 34 14406 4479
spec 14942 862 14943
spec 14936 621 14944
+ 621 862
+ 14406 14946
+ 628 14812
+ 7542 14948
= 14949 14934
+ 1 628
= 2293 14951
spec 15 621 4479
spec 14952 862 14953
refl 14947
law 14955
subst 14950 14946 14931 14954 14956
+ 14928 1
+ 7542 2293
= 14958 14959
+ 14937 5
+ 14961 1
= 14962 14938
all 14963
spec 23 14406 4479
spec 14964 621 14965
spec 14960 862 14966
subst 14930 14947 14932 14957 14967
subst 14930 14932 14925 14945 14968
+ 14924 8701
+ 14928 14665
= 14971 14958
refl 14970
law 14973
subst 14972 8701 862 14852 14974
= 14664 1
+ 621 14406
spec 14952 14406 14953
= 14664 2293
spec 14727 127 14728
refl 14662
law 14981
subst 14979 14332 14406 14980 14982
subst 14976 14977 14924 14978 14983
subst 14919 14662 14924 14984 14921
subst 14667 14970 14927 14975 14985
subst 14667 14927 14925 14969 14986
subst 14926 14663 14925 14987 14921
+ 862 14406
+ 621 14989
+ 14812 7542
+ 628 14991
= 14992 1
+ 862 14977
+ 628 7542
+ 14812 14995
= 14996 14820
refl 14994
law 14998
subst 14997 14977 14924 14978 14999
+ 628 14820
+ 14812 2293
= 15001 15002
+ 794 8
+ 5 3013
= 15004 15005
all 15006
spec 34 621 4479
spec 15007 862 15008
spec 15003 14406 15009
subst 14993 14994 14925 15000 15010
= 14649 2293
= 14648 1
* 628 14717
+ 17 142
* 794 15015
= 15016 1
+ 8701 14332
+ 14665 7573
= 15019 1
+ 862 14332
+ 14812 7573
= 15022 14820
refl 15021
law 15024
subst 15023 14332 14406 14980 15025
+ 1 7573
= 15019 15027
refl 15018
law 15029
subst 15028 8701 862 14852 15030
subst 15020 15021 14989 15026 15031
* 794 25
+ 14665 3062
= 15033 15034
spec 14746 5 14747
spec 15035 127 15036
subst 15017 15018 14989 15032 15037
= 14648 3062
spec 14351 5 14352
refl 14655
law 15041
subst 15039 150 14717 15040 15042
subst 15013 15014 14989 15038 15043
refl 14656
law 15045
subst 15012 14655 14989 15044 15046
subst 14661 14990 14925 15011 15047
subst 14661 14925 14663 14988 15048
subst 14661 14663 14658 14923 15049
mp 14659 14660 15050
intro 15051
mp 14653 14654 15052
intro 15053
mp 14647 4479 15054
intro 15055
gen 15056
mp 14303 4479 15057
intro 15058
dne 15059
mp 14638 4479 15060
intro 15061
gen 15062
mp 14306 4479 15063
intro 15064
dne 15065
mp 14630 4479 15066
intro 15067
gen 15068
mp 2017 4479 15069
intro 15070
dne 15071
mp 14623 4479 15072
intro 15073
gen 15074
mp 2020 4479 15075
intro 15076
dne 15077
intro 15078
intro 15079
gen 15080
gen 15081
gen 15082
gen 15083
mp 2043 14616 15084
intro 15085
+ 127 161
= 1006 15087
imp 15088 89
all 15089
imp 15090 89
= 1006 161
imp 15092 89
all 15093
imp 15094 89
+ 142 5
= 1417 15096
imp 15097 89
all 15098
imp 15099 89
= 1417 142
imp 15101 89
all 15102
imp 15103 89
imp 15100 15104
imp 1555 15105
= 1841 18
imp 15107 89
all 15108
imp 15109 89
= 1841 17
imp 15111 89
all 15112
imp 15113 89
imp 15110 15114
imp 1882 15115
all 15116
spec 1998 127 4479
spec 15117 17 15118
spec 15106 163 15119
= 163 163
spec 15093 5 4479
refl 163
law 15123
mp 15121 15122 15124
intro 15125
mp 15095 15120 15126
= 370 2000
spec 15089 1 4479
= 1461 1
= 1 15087
refl 2000
law 15132
subst 15131 2000 2001 4479 15133
+ 0 1461
= 1 15135
= 15135 1
+ 0 1243
spec 3 1243 4479
= 15135 2
refl 2001
law 15141
subst 15140 370 1243 11982 15142
subst 15137 15138 1243 15139 15143
subst 15136 2001 1243 15144 15142
subst 15130 1243 2001 15145 11982
subst 15130 2001 2000 15134 15146
mp 15128 15129 15147
intro 15148
mp 15091 15127 15149
mp 2069 4479 15150
intro 15151
gen 15152
mp 2004 4479 15153
intro 15154
dne 15155
mp 374 4479 15156
intro 15157
gen 15158
mp 2007 4479 15159
intro 15160
dne 15161
intro 15162
gen 15163
gen 15164
mp 2011 15086 15165
intro 15166
+ 5 17
= 370 15168
imp 15169 89
all 15170
imp 15171 89
= 1006 17
imp 15173 89
all 15174
imp 15175 89
= 1006 18
imp 15177 89
all 15178
imp 15179 89
imp 15180 1010
imp 15176 15181
= 1417 18
imp 15183 89
all 15184
imp 15185 89
imp 15186 1555
imp 1421 15187
all 15188
spec 1993 17 4479
spec 15189 1 15190
spec 15182 5 15191
mp 1096 15192 4479
spec 13587 1 13588
subst 1010 8 13 15194 4479
mp 15172 15193 15195
intro 15196
intro 15197
gen 15198
gen 15199
gen 15200
mp 1999 15167 15201
intro 15202
= 1006 2390
imp 15204 89
all 15205
= 1417 127
imp 15207 89
all 15208
imp 15209 89
+ 10741 1
= 15211 142
imp 15212 89
all 15213
imp 15214 89
refl 17
law 15216
subst 1260 17 0 4479 15217
spec 102 142 4479
subst 1882 0 17 15218 15219
intro 15220
= 128 0
imp 15222 89
all 15223
imp 15224 89
spec 1916 17 4479
+ 127 142
+ 15227 1
+ 0 142
= 15228 15229
imp 15230 89
all 15231
imp 15232 89
+ 15096 1
+ 0 5
= 15234 15235
imp 15236 89
all 15237
imp 15238 89
= 143 0
imp 15240 89
all 15241
imp 15242 89
imp 15239 15243
+ 584 1
= 15245 18
imp 15246 89
all 15247
imp 15248 89
= 1367 17
imp 15250 89
all 15251
imp 15252 89
imp 15249 15253
all 15254
spec 181 17 4479
spec 15255 0 15256
spec 15244 127 15257
= 15211 15229
imp 15259 89
all 15260
imp 15261 89
= 15228 10741
imp 15263 89
all 15264
imp 15265 89
+ 142 285
+ 15267 1
= 15268 10860
imp 15269 89
all 15270
imp 15271 89
+ 10860 1
= 15273 5
imp 15274 89
all 15275
imp 15276 89
= 15268 5
imp 15278 89
all 15279
imp 15280 89
imp 15277 15281
imp 15272 15282
+ 0 127
+ 285 621
+ 15285 1
= 15286 17
imp 15287 89
all 15288
imp 15289 89
= 15286 5
imp 15291 89
all 15292
imp 15293 89
imp 123 15294
imp 15290 15295
all 15296
+ 17 127
spec 140 15298 4479
spec 15297 2390 15299
spec 15283 15284 15300
= 15298 2390
= 15227 1
imp 15303 15281
spec 125 15298 4479
spec 15304 2390 15305
spec 14351 17 14352
refl 2390
law 15308
subst 10742 2390 15298 15307 15309
mp 15302 15306 15310
mp 15266 15301 15311
= 143 15229
imp 15313 89
all 15314
imp 15315 89
= 15273 285
imp 15317 89
all 15318
imp 15319 89
= 1367 5
imp 15321 89
all 15322
imp 15323 89
imp 15324 15277
imp 15320 15325
+ 621 285
+ 15327 1
= 15328 17
imp 15329 89
all 15330
imp 15331 89
= 15328 5
imp 15333 89
all 15334
imp 15335 89
imp 123 15336
imp 15332 15337
all 15338
spec 140 2390 4479
spec 15339 127 15340
spec 15326 15284 15341
mp 15215 15342 4479
= 127 15284
= 142 1
imp 15345 15324
spec 125 127 4479
spec 15346 15284 15347
= 1 15229
spec 3 127 4479
refl 15284
law 15351
subst 15349 15284 127 15350 15352
mp 15344 15348 15353
mp 15316 15343 15354
mp 15262 15312 15355
mp 15233 15258 15356
mp 15225 15226 15357
mp 942 15221 15358
intro 15359
= 13725 142
imp 15361 89
all 15362
imp 15363 89
= 15211 2012
imp 15365 89
all 15366
imp 15367 89
= 15273 8690
imp 15369 89
all 15370
imp 15371 89
+ 8690 1
= 15373 5
imp 15374 89
all 15375
imp 15376 89
imp 15377 15277
imp 15372 15378
spec 15339 1006 15340
spec 15379 127 15380
= 2390 1006
= 10741 1
imp 15383 15277
spec 125 2390 4479
spec 15384 1006 15385
= 1 2012
refl 1006
law 15388
subst 15387 1006 2390 4479 15389
mp 15382 15386 15390
mp 15368 15381 15391
= 13518 142
imp 15393 89
all 15394
imp 15395 89
= 13725 7512
imp 15397 89
all 15398
imp 15399 89
= 15373 7536
imp 15401 89
all 15402
imp 15403 89
+ 7536 1
= 15405 5
imp 15406 89
all 15407
imp 15408 89
imp 15409 15377
imp 15404 15410
+ 14332 1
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
spec 140 1006 4479
spec 15423 1461 15424
spec 15411 127 15425
= 1367 285
imp 15427 89
all 15428
imp 15429 89
= 1792 621
imp 15431 89
all 15432
imp 15433 89
= 15373 8765
imp 15435 89
all 15436
imp 15437 89
imp 123 15438
imp 15434 15439
= 2293 628
imp 15441 89
all 15442
imp 15443 89
+ 14495 1
= 15445 8701
imp 15446 89
all 15447
imp 15448 89
imp 123 15449
imp 15444 15450
all 15451
= 3013 127
imp 15453 89
all 15454
imp 15455 89
+ 14665 1
= 15457 163
imp 15458 89
all 15459
imp 15460 89
imp 123 15461
imp 15456 15462
all 15463
all 15464
spec 172 142 4479
spec 15465 142 15466
spec 15452 1 15467
spec 15440 5 15468
spec 107 142 4479
mp 15430 15469 15470
imp 401 393
spec 221 5 4479
spec 15472 1 15473
mp 215 15474 4479
mp 219 15471 15475
mp 15400 15426 15476
= 1461 127
= 7512 1
imp 15479 15409
spec 125 1461 4479
spec 15480 127 15481
mp 15478 15482 4479
mp 15396 15477 15483
mp 15364 15392 15484
mp 15215 15360 15485
mp 15210 4479 15486
intro 15487
= 1841 142
imp 15489 89
all 15490
imp 15491 89
spec 15490 1 4479
= 13320 10741
+ 1 8765
= 15495 14350
= 8765 142
imp 15496 15497
+ 1 14495
= 15499 13
= 14495 5
imp 15500 15501
all 15502
spec 46 1417 4479
spec 15503 127 15504
spec 15498 142 15505
= 13996 1
+ 7512 1417
+ 7536 8765
= 15509 1
* 285 25
* 621 150
= 15512 1
= 15512 1841
refl 15511
law 15515
subst 15514 25 5 4479 15516
subst 15513 2012 10741 4479 15517
= 1 15512
* 621 128
+ 7536 1841
= 15520 15521
* 628 8
+ 8701 2337
= 15523 15524
all 15525
spec 74 285 4479
spec 15526 17 15527
spec 15522 1 15528
subst 15519 15511 15508 15529 15516
subst 15510 15511 10741 15518 15530
= 13996 15495
= 1 7536
refl 7512
law 15534
subst 15533 7512 142 4479 15535
refl 13320
law 15537
subst 15532 142 7512 15536 15538
subst 15507 15508 10741 15531 15539
mp 15494 15506 15540
mp 15207 15493 15541
intro 15542
mp 15492 4479 15543
intro 15544
gen 15545
mp 122 4479 15546
intro 15547
dne 15548
mp 15210 4479 15549
intro 15550
mp 215 15488 15551
intro 15552
dne 15553
mp 15210 4479 15554
intro 15555
gen 15556
mp 15206 4479 15557
intro 15558
dne 15559
mp 15176 4479 15560
intro 15561
gen 15562
mp 373 4479 15563
intro 15564
dne 15565
intro 15566
intro 15567
gen 15568
gen 15569
gen 15570
mp 1994 15203 15571
intro 15572
mp 1969 4479 4479
intro 15574
intro 15575
mp 1971 4479 15576
intro 15577
dne 15578
mp 397 4479 4479
intro 15580
intro 15581
mp 1968 15579 15582
intro 15583
dne 15584
mp 397 4479 15585
mp 1971 4479 14046
intro 15587
dne 15588
mp 525 4479 15589
imp 606 525
imp 481 15591
all 15592
imp 15593 89
imp 12458 15594
imp 15595 89
imp 15596 89
imp 12579 15597
mp 15596 4479 4479
intro 15599
intro 15600
mp 15598 4479 15601
intro 15602
dne 15603
mp 15593 4479 4479
intro 15605
intro 15606
mp 15595 15604 15607
intro 15608
dne 15609
spec 15592 1 15610
mp 606 15611 4479
mp 525 15612 4479
intro 15613
intro 15614
gen 15615
mp 1975 15590 15616
intro 15617
mp 1978 15586 15618
intro 15619
intro 15620
gen 15621
gen 15622
gen 15623
mp 1985 15573 15624
intro 15625
imp 4598 89
all 15627
imp 15628 89
imp 361 15629
spec 1140 5 4479
spec 15630 1 15631
spec 11703 1 11704
spec 112 1 4479
mp 112 15633 15634
subst 206 0 1 4479 11709
mp 206 4479 15636
intro 15637
mp 7367 15635 15638
mp 361 15632 15639
imp 1940 89
all 15641
imp 15642 89
imp 13515 89
all 15644
imp 15645 89
spec 15644 1 4479
imp 1150 13515
imp 1466 13541
all 15649
imp 5136 13567
all 15651
all 15652
spec 1944 127 4479
spec 15653 17 15654
spec 15650 5 15655
spec 15648 1 15656
mp 1132 15657 4479
mp 1940 15647 15658
intro 15659
mp 15646 4479 15660
intro 15661
gen 15662
mp 1134 4479 15663
intro 15664
dne 15665
mp 15643 4479 15666
intro 15667
gen 15668
mp 1137 15640 15669
intro 15670
dne 15671
mp 1961 4479 15672
intro 15673
= 5 5
imp 206 15675
+ 59 17
= 15677 17
imp 15678 89
all 15679
imp 15680 89
imp 15681 89
imp 201 15682
imp 15683 89
imp 361 15684
imp 15685 89
imp 15676 15686
imp 15687 89
spec 1959 5 4479
intro 9858
mp 15676 4479 15690
spec 7368 1 7369
mp 361 15692 4479
subst 9378 1 0 4479 9455
mp 7366 15693 15694
intro 15695
dne 15696
intro 15697
mp 15685 15691 15698
intro 15699
mp 15688 15689 15700
intro 15701
mp 1961 4479 15702
intro 15703
mp 207 15674 15704
intro 15705
dne 15706
gen 15707
gen 15708
mp 1963 15626 15709
intro 15710
spec 7368 17 7369
= 328 183
imp 15713 89
all 15714
imp 15715 89
imp 201 361
imp 15716 15717
imp 123 361
imp 332 15719
all 15720
spec 140 51 4479
spec 15721 208 15722
spec 15718 17 15723
imp 112 356
spec 190 0 4479
spec 15725 1 15726
mp 112 15727 15634
mp 356 15724 15728
mp 1131 4479 13139
intro 15730
dne 15731
mp 532 15729 15732
mp 602 15712 15733
mp 13123 15734 15218
intro 15735
dne 15736
intro 15737
mp 1928 4479 15738
mp 532 4479 15732
spec 1931 5 4479
mp 1131 4479 13646
intro 15742
dne 15743
mp 1129 15741 15744
intro 15745
mp 1933 15740 15746
intro 15747
intro 15748
mp 1937 15739 15749
intro 15750
intro 15751
gen 15752
gen 15753
gen 15754
gen 15755
mp 1945 15711 15756
intro 15757
mp 102 4479 12881
spec 92 1 4479
mp 92 4479 15760
intro 4479
intro 15762
gen 15763
mp 1920 15761 15764
intro 15765
mp 1923 15759 15766
intro 15767
gen 15768
mp 1927 15758 15769
intro 15770
spec 229 1 4479
spec 228 0 15772
mp 1915 15773 4479
mp 112 15774 15634
intro 15775
gen 15776
mp 1917 15771 15777
intro 15778
imp 2368 2331
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 15784 2345
imp 15785 89
imp 15786 89
imp 2494 15787
imp 15788 89
imp 15789 89
imp 2354 15790
imp 15791 89
imp 2297 1268
imp 2869 2315
all 15794
all 15795
imp 15796 3346
imp 15797 89
imp 15798 89
imp 265 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
imp 15807 1545
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 15812 2502
imp 15813 89
imp 15814 89
imp 3311 15815
imp 15816 89
imp 15817 89
imp 15793 15818
imp 15819 89
= 17 142
imp 15820 15821
imp 15792 15822
imp 3128 12145
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
= 3062 127
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
imp 5102 15833
imp 3060 15834
imp 15835 89
imp 15828 15836
imp 15837 89
imp 15838 89
imp 10189 15839
imp 15840 89
imp 15841 89
imp 3113 15842
imp 15843 89
imp 10224 5096
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
imp 15849 10197
imp 15850 89
imp 15851 89
imp 10322 15852
imp 15853 89
imp 15854 89
imp 10209 15855
imp 15856 89
imp 15857 1467
imp 15844 15858
all 15859
imp 10333 5390
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 15865 10309
imp 15866 89
imp 15867 89
imp 10428 15868
imp 15869 89
imp 15870 89
imp 10321 15871
imp 15872 89
imp 15873 13730
imp 10983 15874
all 15875
all 15876
= 1243 827
imp 15878 89
imp 10374 15879
imp 15880 89
imp 15881 89
all 15882
imp 15883 89
= 3498 127
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
imp 3136 15889
imp 2608 15890
imp 15891 89
imp 15884 15892
imp 15893 89
imp 15894 89
imp 3114 15895
imp 15896 89
imp 15897 89
imp 10358 15898
imp 15899 89
imp 4524 3130
imp 15901 89
imp 15902 89
all 15903
imp 15904 89
imp 15905 10416
imp 15906 89
imp 15907 89
imp 12176 15908
imp 15909 89
imp 15910 89
imp 4513 15911
imp 15912 89
imp 15913 1467
imp 15900 15914
all 15915
all 15916
all 15917
imp 2938 1831
imp 15919 89
imp 15920 89
all 15921
imp 15922 89
= 2697 127
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
imp 1311 15928
imp 2695 15929
imp 15930 89
imp 15923 15931
imp 15932 89
imp 15933 89
imp 1798 15934
imp 15935 89
imp 15936 89
imp 2922 15937
imp 15938 89
imp 10537 1467
imp 15939 15940
all 15941
all 15942
all 15943
all 15944
spec 1901 285 4479
spec 15945 142 15946
spec 15918 5 15947
spec 15877 1 15948
spec 15860 127 15949
spec 15823 17 15950
mp 1894 15951 4479
mp 1857 15952 4479
mp 13478 4479 15953
intro 15954
gen 15955
mp 1904 4479 15956
intro 15957
dne 15958
intro 15959
gen 15960
intro 15961
gen 15962
gen 15963
gen 15964
gen 15965
mp 1912 15779 15966
intro 15967
imp 1796 89
= 8 285
imp 15970 89
all 15971
imp 15972 89
imp 15973 15345
imp 15324 15974
spec 229 127 4479
spec 15975 5 15976
imp 1829 2183
all 15978
imp 15979 1729
imp 1729 15979
imp 15981 89
imp 15980 15982
imp 1873 1304
all 15984
imp 2368 1544
all 15986
imp 15807 2561
all 15988
= 1367 127
imp 15990 89
all 15991
imp 15992 89
imp 15989 15993
imp 15993 15989
imp 15995 89
imp 15994 15996
imp 15997 89
imp 2378 15998
imp 15987 15999
imp 1551 16000
imp 2281 16001
imp 10224 5095
all 16003
imp 3278 3035
all 16005
all 16006
imp 16007 3588
imp 16008 89
imp 16009 89
imp 265 16010
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
imp 16015 89
all 16016
imp 16017 89
imp 16018 2285
all 16019
= 1792 17
imp 16021 89
all 16022
imp 16023 89
imp 16020 16024
imp 16024 16020
imp 16026 89
imp 16025 16027
imp 16028 89
imp 3067 16029
imp 16004 16030
imp 5102 16031
imp 3060 16032
all 16033
imp 10333 994
all 16035
imp 2808 2744
all 16037
all 16038
imp 16039 2827
imp 16040 89
imp 16041 89
imp 265 16042
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
imp 16050 606
all 16051
= 2293 17
imp 16053 89
all 16054
imp 16055 89
imp 16052 16056
imp 16056 16052
imp 16058 89
imp 16057 16059
imp 16060 89
imp 3254 16061
imp 16036 16062
imp 1005 16063
imp 3247 16064
all 16065
all 16066
imp 4524 994
all 16068
imp 10374 606
all 16070
imp 16071 1729
imp 1729 16071
imp 16073 89
imp 16072 16074
imp 16075 89
imp 3503 16076
imp 16069 16077
imp 1005 16078
imp 2608 16079
all 16080
all 16081
all 16082
spec 1742 285 4479
spec 16083 127 16084
spec 16067 142 16085
spec 16034 5 16086
spec 16002 1 16087
= 2293 5
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
imp 16093 3319
spec 351 285 4479
spec 16094 51 16095
mp 15969 16096 4479
mp 1840 16088 16097
mp 1311 16098 4479
imp 2510 15987
imp 15857 16004
all 16101
imp 10333 995
imp 16103 89
imp 16104 89
all 16105
imp 16106 89
imp 1005 3254
imp 3247 16108
imp 16109 89
imp 16107 16110
imp 16111 89
imp 16112 89
imp 943 16113
imp 16114 89
imp 16115 89
imp 10321 16116
imp 16117 89
imp 16118 16036
all 16119
all 16120
spec 1748 285 4479
spec 16121 142 16122
spec 16102 5 16123
spec 16100 1 16124
mp 1894 16125 4479
mp 15985 16099 16126
imp 2510 2501
imp 15857 10196
all 16129
imp 16118 16109
all 16131
all 16132
spec 1753 285 4479
spec 16133 142 16134
spec 16130 5 16135
spec 16128 1 16136
mp 1894 16137 4479
mp 1840 16138 16097
mp 1311 16139 4479
mp 1883 16127 16140
mp 15980 4479 4479
intro 16142
intro 16143
mp 15983 16141 16144
intro 16145
dne 16146
imp 15820 15989
imp 10224 2285
all 16149
imp 15857 16150
all 16151
imp 10333 606
all 16153
imp 16118 16154
all 16155
all 16156
spec 1760 285 4479
spec 16157 142 16158
spec 16152 127 16159
spec 16148 17 16160
mp 1857 16161 4479
mp 15979 16147 16162
mp 1729 15977 16163
imp 1873 2183
all 16165
imp 16166 12995
imp 12995 16166
imp 16168 89
imp 16167 16169
imp 1829 1830
all 16171
imp 15807 1544
all 16173
imp 2368 2561
all 16175
= 128 285
imp 16177 89
all 16178
imp 16179 89
imp 16176 16180
imp 16180 16176
imp 16182 89
imp 16181 16183
imp 16184 89
imp 2378 16185
imp 16174 16186
imp 1551 16187
imp 2281 16188
imp 3128 2285
all 16190
imp 16191 1729
imp 1729 16191
imp 16193 89
imp 16192 16194
imp 16195 89
imp 3067 16196
imp 16004 16197
imp 5102 16198
imp 3060 16199
all 16200
imp 3357 606
all 16202
imp 16203 15253
imp 15253 16203
imp 16205 89
imp 16204 16206
imp 16207 89
imp 3254 16208
imp 16036 16209
imp 1005 16210
imp 3247 16211
all 16212
all 16213
spec 16083 5 16084
spec 16214 142 16215
spec 16201 127 16216
spec 16189 17 16217
mp 1840 16218 16097
mp 1311 16219 4479
imp 15820 16174
spec 16102 127 16123
spec 16221 17 16222
mp 1857 16223 4479
mp 16172 16220 16224
imp 15820 2501
spec 16130 127 16135
spec 16226 17 16227
mp 1857 16228 4479
mp 1840 16229 16097
mp 1311 16230 4479
mp 1846 16225 16231
mp 16167 4479 4479
intro 16233
intro 16234
mp 16170 16232 16235
intro 16236
dne 16237
imp 2510 16176
spec 16152 5 16159
spec 16239 1 16240
mp 1894 16241 4479
mp 16166 16238 16242
mp 12995 16164 16243
mp 1467 4479 16244
intro 16245
imp 1873 1765
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 1771 1883
imp 1840 16252
imp 16253 89
imp 16251 16254
imp 16255 89
imp 16256 89
imp 1763 16257
imp 16258 89
imp 16259 89
imp 1858 16260
imp 16261 89
imp 1762 942
imp 2368 1765
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
imp 1771 2378
imp 2281 16269
imp 16270 89
imp 16268 16271
imp 16272 89
imp 16273 89
imp 16263 16274
imp 16275 89
imp 16276 89
imp 2354 16277
imp 16278 89
imp 16279 942
imp 10224 1765
imp 16281 89
imp 16282 89
all 16283
imp 16284 89
imp 1771 3067
imp 3060 16286
imp 16287 89
imp 16285 16288
imp 16289 89
imp 16290 89
imp 1763 16291
imp 16292 89
imp 16293 89
imp 10209 16294
imp 16295 89
imp 16296 940
all 16297
spec 1785 285 4479
spec 16298 5 16299
spec 16280 1 16300
imp 206 942
= 1405 5
imp 16303 89
imp 2368 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 207 2342
imp 2281 16310
imp 16311 89
imp 16309 16312
imp 16313 89
imp 16314 89
imp 16302 16315
imp 16316 89
imp 16317 89
imp 2354 16318
imp 16319 89
subst 16320 142 0 4479 4479
mp 16262 16301 16321
subst 1037 5 0 16322 9858
imp 1762 1049
imp 12876 89
imp 1829 16325
imp 16326 89
imp 16327 89
all 16328
imp 16329 89
imp 1771 1846
imp 1840 16331
imp 16332 89
imp 16330 16333
imp 16334 89
imp 16335 89
imp 16324 16336
imp 16337 89
imp 16338 89
imp 1797 16339
imp 16340 89
imp 1762 1268
imp 15807 1765
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 16271
imp 16348 89
imp 16349 89
imp 16342 16350
imp 16351 89
imp 16352 89
imp 15793 16353
imp 16354 89
imp 16355 1268
spec 16298 127 16299
spec 16356 17 16357
imp 206 1268
= 11966 5
imp 16360 89
imp 15807 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
imp 4591 89
imp 207 16367
imp 2281 16368
imp 16369 89
imp 16366 16370
imp 16371 89
imp 16372 89
imp 16359 16373
imp 16374 89
imp 16375 89
imp 15793 16376
imp 16377 89
subst 16378 142 0 4479 4479
mp 16341 16358 16379
subst 15345 0 5 16323 16380
mp 1467 4479 16381
intro 16382
mp 1311 16246 16383
intro 16384
dne 16385
mp 1467 4479 16386
intro 16387
imp 2510 2354
imp 15857 10209
all 16390
imp 16118 10321
all 16392
all 16393
spec 1790 285 4479
spec 16394 142 16395
spec 16391 5 16396
spec 16389 1 16397
mp 1894 16398 4479
mp 1796 16399 4479
subst 1037 5 0 16400 9858
imp 15820 15793
spec 16391 127 16396
spec 16402 17 16403
mp 1857 16404 4479
mp 1796 16405 4479
subst 15345 0 5 16401 16406
mp 1467 4479 16407
intro 16408
mp 15969 16388 16409
intro 16410
dne 16411
intro 16412
intro 16413
gen 16414
gen 16415
gen 16416
gen 16417
gen 16418
gen 16419
mp 1902 15968 16420
intro 16421
mp 939 4479 4479
intro 16423
mp 1013 4479 4479
intro 16425
intro 16426
mp 1015 4479 16427
intro 16428
dne 16429
mp 1013 16424 16430
intro 16431
mp 1000 4479 4479
intro 16433
intro 16434
mp 1015 4479 16435
intro 16436
dne 16437
mp 1000 16432 16438
intro 16439
mp 1016 4479 4479
intro 16441
intro 16442
mp 1018 4479 16443
intro 16444
dne 16445
mp 1016 16440 16446
intro 16447
mp 943 4479 4479
intro 16449
intro 16450
mp 1018 4479 16451
intro 16452
dne 16453
mp 943 16448 16454
intro 16455
mp 1019 4479 4479
intro 16457
intro 16458
mp 1021 4479 16459
intro 16460
dne 16461
mp 1019 16456 16462
intro 16463
mp 941 4479 4479
intro 16465
intro 16466
mp 1021 4479 16467
intro 16468
dne 16469
mp 941 16464 16470
intro 16471
mp 1022 16472 4479
intro 16473
intro 16474
gen 16475
gen 16476
gen 16477
gen 16478
mp 1791 16422 16479
intro 16480
mp 1762 4479 11709
intro 16482
mp 1773 4479 4479
intro 16484
intro 16485
mp 1775 4479 16486
intro 16487
dne 16488
mp 1773 16483 16489
intro 16490
mp 1770 4479 4479
intro 16492
intro 16493
mp 1775 4479 16494
intro 16495
dne 16496
mp 1770 16491 16497
intro 16498
mp 1776 4479 4479
intro 16500
intro 16501
mp 1778 4479 16502
intro 16503
dne 16504
mp 1776 16499 16505
intro 16506
mp 1763 4479 4479
intro 16508
intro 16509
mp 1778 4479 16510
intro 16511
dne 16512
mp 1763 16507 16513
intro 16514
mp 1779 4479 4479
intro 16516
intro 16517
mp 1781 4479 16518
intro 16519
dne 16520
mp 1779 16515 16521
intro 16522
mp 1048 4479 4479
intro 16524
intro 16525
mp 1781 4479 16526
intro 16527
dne 16528
mp 1048 16523 16529
intro 16530
mp 1782 16531 4479
intro 16532
gen 16533
gen 16534
gen 16535
mp 1786 16481 16536
intro 16537
spec 604 5 4479
imp 1404 1406
imp 1857 16540
imp 15807 2331
imp 16542 89
imp 16543 89
all 16544
imp 16545 89
imp 16546 2345
imp 16547 89
imp 16548 89
imp 3311 16549
imp 16550 89
imp 16551 89
imp 15793 16552
imp 16553 89
imp 1829 1304
imp 16554 16555
all 16556
imp 2779 942
imp 10707 10938
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
imp 16563 10951
imp 16564 89
imp 16565 89
imp 16558 16566
imp 16567 89
imp 16568 89
imp 10693 16569
imp 16570 89
imp 2528 1544
imp 16571 16572
all 16573
all 16574
imp 10301 1407
imp 16576 89
imp 16577 89
all 16578
imp 16579 89
= 3249 17
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
imp 1092 16585
imp 3247 16586
imp 16587 89
imp 16580 16588
imp 16589 89
imp 16590 89
imp 1373 16591
imp 16592 89
imp 16593 89
imp 10287 16594
imp 16595 89
imp 10224 994
imp 16596 16597
all 16598
all 16599
all 16600
spec 1439 142 4479
spec 16601 127 16602
spec 16575 17 16603
spec 16557 5 16604
spec 16541 1 16605
mp 1433 16606 4479
mp 993 16607 4479
mp 994 16539 16608
intro 16609
intro 16610
gen 16611
intro 16612
gen 16613
gen 16614
gen 16615
gen 16616
mp 1761 16538 16617
intro 16618
mp 1004 4479 4479
mp 1005 16620 4479
intro 16621
mp 1013 16622 16430
intro 16623
mp 1000 16624 16438
intro 16625
mp 1016 16626 16446
intro 16627
mp 943 16628 16454
intro 16629
mp 1019 16630 16462
intro 16631
mp 941 16632 16470
intro 16633
mp 1022 16634 4479
intro 16635
intro 16636
intro 16637
gen 16638
gen 16639
gen 16640
gen 16641
mp 1754 16619 16642
intro 16643
intro 16608
gen 16645
intro 16646
gen 16647
gen 16648
gen 16649
gen 16650
mp 1749 16644 16651
intro 16652
imp 1721 89
all 16654
imp 787 1815
all 16656
all 16657
imp 16658 881
imp 16659 89
imp 16660 89
imp 265 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
spec 1126 142 4479
spec 16672 5 16673
imp 9756 89
all 16675
imp 787 2315
all 16677
all 16678
imp 16679 881
imp 16680 89
imp 16681 89
imp 265 16682
imp 16683 89
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
spec 1126 285 4479
spec 16693 142 16694
= 8636 142
= 14525 285
imp 16697 89
all 16698
imp 16699 89
= 2337 127
imp 16701 89
all 16702
imp 16703 89
= 14525 2203
imp 16705 89
all 16706
imp 16707 89
* 14689 1
= 16709 163
imp 16710 89
all 16711
imp 16712 89
imp 16713 3066
imp 1005 16714
* 161 1
= 16716 1461
imp 16717 89
all 16718
imp 16719 89
imp 16720 1599
imp 1092 16721
all 16722
spec 1706 5 4479
spec 16723 621 16724
spec 16715 17 16725
= 285 1
subst 12875 8636 142 4479 12879
subst 16727 8636 0 12877 16728
mp 1268 4479 16729
intro 16730
mp 2471 16726 16731
= 16709 5
imp 16733 89
all 16734
imp 16735 89
subst 16736 142 8636 16728 4479
mp 16708 16732 16737
mp 16704 4479 16738
intro 16739
= 14525 5
imp 16741 89
all 16742
imp 16743 89
= 16709 17
imp 16745 89
all 16746
imp 16747 89
imp 1599 16736
imp 16748 16749
* 14870 1
= 16751 17
imp 16752 89
all 16753
imp 16754 89
= 16751 5
imp 16756 89
all 16757
imp 16758 89
imp 1599 16759
imp 16755 16760
all 16761
spec 1603 1173 4479
spec 16762 1 16763
spec 16750 142 16764
= 184 2874
imp 16766 89
all 16767
imp 16768 89
imp 16769 1815
all 16770
all 16771
s 14870
+ 16773 1
s 893
* 16775 5
s 16776
= 16774 16777
imp 16778 89
all 16779
imp 16780 89
* 1 16777
+ 16782 14870
= 17 16783
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
imp 16781 16788
imp 16789 89
imp 16790 89
imp 16772 16791
imp 16792 89
imp 16793 89
imp 265 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
= 323 621
imp 16803 89
all 16804
imp 16805 89
= 3382 628
imp 16807 89
all 16808
imp 16809 89
= 184 3283
imp 16811 89
all 16812
imp 16813 89
imp 16814 2315
all 16815
all 16816
* 285 1374
s 16818
+ 16819 1
s 1516
* 16821 5
s 16822
= 16820 16823
imp 16824 89
all 16825
imp 16826 89
* 1 16823
+ 16828 16818
= 17 16829
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
imp 16827 16834
imp 16835 89
imp 16836 89
imp 16817 16837
imp 16838 89
imp 16839 89
imp 265 16840
imp 16841 89
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 9920 16736
imp 16848 16849
imp 16810 16850
= 9063 794
imp 16852 89
all 16853
imp 16854 89
= 184 2748
imp 16856 89
all 16857
imp 16858 89
imp 16859 3035
all 16860
all 16861
s 2874
* 16863 5
s 16864
= 323 16865
imp 16866 89
all 16867
imp 16868 89
* 1 16865
+ 16870 142
= 17 16871
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
imp 16869 16876
imp 16877 89
imp 16878 89
imp 16862 16879
imp 16880 89
imp 16881 89
imp 265 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 3049 1599
imp 16890 16891
imp 16855 16892
all 16893
= 2873 127
imp 16895 89
all 16896
imp 16897 89
= 184 2750
imp 16899 89
all 16900
imp 16901 89
imp 16902 2744
all 16903
all 16904
s 3283
* 16906 5
s 16907
= 323 16908
imp 16909 89
all 16910
imp 16911 89
* 1 16908
+ 16913 142
= 17 16914
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
imp 16912 16919
imp 16920 89
imp 16921 89
imp 16905 16922
imp 16923 89
imp 16924 89
imp 265 16925
imp 16926 89
imp 16927 89
all 16928
imp 16929 89
imp 16930 89
all 16931
imp 16932 89
imp 10333 1599
imp 16933 16934
imp 16898 16935
all 16936
all 16937
imp 8423 1678
imp 16939 89
imp 16940 89
imp 265 16941
imp 16942 89
imp 16943 89
all 16944
imp 16945 89
imp 16946 89
all 16947
imp 16948 89
imp 4524 1599
imp 16949 16950
imp 147 16951
all 16952
all 16953
all 16954
spec 1696 621 4479
spec 16955 412 16956
spec 16938 285 16957
spec 16894 1173 16958
spec 16851 1 16959
= 1792 142
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
spec 16094 127 16095
mp 16965 16966 4479
mp 16806 16960 16967
imp 1273 1815
all 16969
all 16970
imp 16971 1678
imp 16972 89
imp 16973 89
imp 265 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
* 127 1374
s 16983
+ 16984 1
= 16985 16823
imp 16986 89
all 16987
imp 16988 89
+ 16828 16983
= 17 16990
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
imp 16989 16995
imp 16996 89
imp 16997 89
imp 16817 16998
imp 16999 89
imp 17000 89
imp 265 17001
imp 17002 89
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
imp 2329 17009
imp 787 3035
all 17011
all 17012
imp 17013 881
imp 17014 89
imp 17015 89
imp 265 17016
imp 17017 89
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
imp 897 3035
all 17025
all 17026
* 127 1799
s 17028
+ 17029 1
= 17030 906
imp 17031 89
all 17032
imp 17033 89
+ 911 17028
= 17 17035
imp 17036 89
all 17037
imp 17038 89
imp 17039 89
imp 17034 17040
imp 17041 89
imp 17042 89
imp 17027 17043
imp 17044 89
imp 17045 89
imp 265 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
imp 17024 17054
all 17055
spec 934 621 4479
spec 17056 127 17057
spec 17010 5 17058
mp 16982 17059 4479
mp 16802 16968 17060
mp 9756 17061 4479
mp 16744 16765 17062
imp 9920 2183
spec 17064 1 4479
mp 9756 17065 4479
mp 481 17063 17066
mp 16700 16740 17067
intro 17068
imp 2329 1830
spec 17070 5 4479
mp 16982 17071 4479
mp 16696 17069 17072
mp 89 4479 17073
intro 17074
gen 17075
mp 16676 16695 17076
intro 17077
dne 17078
mp 89 4479 17079
intro 17080
gen 17081
mp 16655 16674 17082
intro 17083
dne 17084
intro 17085
dne 17086
intro 17087
mp 1730 4479 17088
imp 16971 1292
imp 17090 89
imp 17091 89
imp 265 17092
imp 17093 89
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
all 17098
imp 17099 89
imp 17100 89
all 17101
spec 16693 17 16694
imp 1599 1010
imp 15176 17104
all 17105
spec 1603 5 4479
spec 17106 1 17107
spec 1601 142 17108
= 2293 285
imp 17110 89
all 17111
imp 17112 89
= 3382 3285
imp 17114 89
all 17115
imp 17116 89
+ 3290 285
= 17 17118
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
imp 17117 17123
imp 17124 89
imp 17125 89
imp 3281 17126
imp 17127 89
imp 17128 89
imp 265 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
imp 2329 1096
imp 17137 17138
imp 17113 17139
= 3013 621
imp 17141 89
all 17142
imp 17143 89
imp 3038 9630
imp 17145 89
imp 17146 89
imp 265 17147
imp 17148 89
imp 17149 89
all 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
imp 10166 1599
imp 17155 17156
imp 17144 17157
all 17158
= 3205 127
imp 17160 89
all 17161
imp 17162 89
imp 2747 8910
imp 17164 89
imp 17165 89
imp 265 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 17174 16934
imp 17163 17175
all 17176
all 17177
spec 16955 285 16956
spec 17178 127 17179
spec 17159 5 17180
spec 17140 1 17181
mp 16964 17182 4479
mp 9998 17183 4479
mp 17100 17184 4479
mp 1599 17109 17185
spec 479 17 4479
spec 17070 1 4479
mp 17100 17188 4479
mp 1406 17187 17189
intro 17190
mp 481 17186 17191
mp 13995 4479 17192
intro 17193
gen 17194
mp 17102 17103 17195
intro 17196
dne 17197
intro 17198
gen 17199
intro 17200
mp 1731 17089 17201
intro 17202
intro 17203
intro 17204
intro 17205
intro 17206
gen 17207
gen 17208
gen 17209
gen 17210
gen 17211
mp 1743 16653 17212
intro 17213
spec 372 1 4479
= 142 208
imp 17216 89
all 17217
spec 213 127 4479
mp 1092 17219 4479
= 163 17
* 163 208
= 17222 235
* 161 208
= 17224 9867
= 161 127
imp 17225 17226
* 1627 208
= 17228 236
= 1627 5
imp 17229 17230
all 17231
spec 244 163 4479
spec 17232 17 17233
spec 17227 1 17234
= 16716 370
= 8754 1
* 2393 17
= 17238 1
subst 17239 161 2198 8757 4479
= 1 17238
* 8622 17
= 17242 1
= 8742 1
* 11910 142
spec 12003 142 12004
= 8754 7561
spec 11967 5 11968
refl 12928
law 17249
subst 17247 163 11910 17248 17250
= 1 8754
* 142 70
= 16716 17253
spec 11990 5 11991
spec 17254 142 17255
subst 17252 12928 12919 17256 17250
subst 17244 12928 17245 17251 17257
subst 17244 17245 11932 17246 17258
* 142 7512
= 17260 1006
refl 12939
law 17262
subst 17261 1461 7547 7564 17263
* 8622 1
* 142 1417
= 17265 17266
spec 11990 142 11991
spec 17267 5 17268
subst 17243 12939 12919 17264 17269
subst 17243 12919 11932 17259 17270
= 17238 1405
spec 7562 127 7563
refl 12904
law 17274
subst 17272 1451 11931 17273 17275
subst 17239 12916 11932 17271 17276
subst 17241 12904 11932 17277 17275
subst 17237 17245 11932 17246 17251
subst 17237 11932 12904 17278 17279
subst 17237 12904 2198 17240 17280
subst 17236 142 208 4479 17281
mp 17223 17235 17282
mp 17221 4479 17283
intro 17284
gen 17285
mp 17218 17220 17286
intro 17287
dne 17288
mp 1596 17215 17289
intro 17290
mp 374 4479 17291
intro 17292
gen 17293
mp 1701 4479 17294
intro 17295
dne 17296
intro 17297
intro 17298
gen 17299
gen 17300
gen 17301
mp 1707 17214 17302
intro 17303
spec 16693 1 16694
= 3382 1518
imp 17306 89
all 17307
imp 17308 89
+ 1523 285
= 17 17310
imp 17311 89
all 17312
imp 17313 89
imp 17314 89
imp 17309 17315
imp 17316 89
imp 17317 89
imp 1818 17318
imp 17319 89
imp 17320 89
imp 265 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
imp 17326 89
all 17327
imp 17328 89
= 11807 1518
imp 17330 89
all 17331
imp 17332 89
+ 1523 7536
= 17 17334
imp 17335 89
all 17336
imp 17337 89
imp 17338 89
imp 17333 17339
imp 17340 89
imp 17341 89
imp 1818 17342
imp 17343 89
imp 17344 89
imp 265 17345
imp 17346 89
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
* 628 142
s 17354
+ 17355 1
= 17356 2876
imp 17357 89
all 17358
imp 17359 89
+ 2881 17354
= 17 17361
imp 17362 89
all 17363
imp 17364 89
imp 17365 89
imp 17360 17366
imp 17367 89
imp 17368 89
imp 15796 17369
imp 17370 89
imp 17371 89
imp 265 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 15807 15130
imp 17380 17381
= 323 3285
imp 17383 89
all 17384
imp 17385 89
+ 3290 142
= 17 17387
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
imp 17386 17392
imp 17393 89
imp 17394 89
imp 16007 17395
imp 17396 89
imp 17397 89
imp 265 17398
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
imp 17403 89
all 17404
imp 17405 89
imp 16018 119
imp 17406 17407
all 17408
imp 10333 119
imp 2979 17410
all 17411
all 17412
spec 1365 621 4479
spec 17413 142 17414
spec 17409 370 17415
spec 17382 17 17416
imp 620 2315
all 17418
all 17419
= 17356 7839
imp 17421 89
all 17422
imp 17423 89
+ 7844 17354
= 17 17425
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
imp 17424 17430
imp 17431 89
imp 17432 89
imp 17420 17433
imp 17434 89
imp 17435 89
imp 265 17436
imp 17437 89
imp 17438 89
all 17439
imp 17440 89
imp 17441 89
all 17442
imp 17443 89
+ 1799 628
= 184 17445
imp 17446 89
all 17447
imp 17448 89
imp 17449 2315
all 17450
all 17451
s 14332
+ 17453 1
+ 827 285
s 17455
* 17456 5
s 17457
= 17454 17458
imp 17459 89
all 17460
imp 17461 89
* 1 17458
+ 17463 14332
= 17 17464
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
imp 17462 17469
imp 17470 89
imp 17471 89
imp 17452 17472
imp 17473 89
imp 17474 89
imp 265 17475
imp 17476 89
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
all 17481
imp 17482 89
imp 2528 17483
imp 11802 3035
all 17485
all 17486
s 13779
+ 17488 1
= 17489 11811
imp 17490 89
all 17491
imp 17492 89
+ 11816 13779
= 17 17494
imp 17495 89
all 17496
imp 17497 89
imp 17498 89
imp 17493 17499
imp 17500 89
imp 17501 89
imp 17487 17502
imp 17503 89
imp 17504 89
imp 265 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
imp 17024 17513
all 17514
= 9063 2876
imp 17516 89
all 17517
imp 17518 89
+ 2881 621
= 17 17520
imp 17521 89
all 17522
imp 17523 89
imp 17524 89
imp 17519 17525
imp 17526 89
imp 17527 89
imp 3090 17528
imp 17529 89
imp 17530 89
imp 265 17531
imp 17532 89
imp 17533 89
all 17534
imp 17535 89
imp 17536 89
all 17537
imp 17538 89
imp 8481 2744
all 17540
all 17541
imp 17542 11865
imp 17543 89
imp 17544 89
imp 265 17545
imp 17546 89
imp 17547 89
all 17548
imp 17549 89
imp 17550 89
all 17551
imp 17552 89
imp 4566 17553
all 17554
all 17555
imp 9920 17556
imp 1623 3461
all 17558
all 17559
imp 17560 1647
imp 17561 89
imp 17562 89
imp 265 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
all 17569
imp 17570 89
imp 4582 17571
all 17572
all 17573
imp 17024 17574
all 17575
spec 1664 621 4479
spec 17576 285 17577
spec 17557 127 17578
mp 17539 17579 4479
spec 17515 5 17580
spec 17484 1 17581
mp 16669 17582 4479
subst 17444 584 142 4479 17583
mp 17353 17417 17584
mp 17329 17585 4479
= 370 370
= 1006 1461
imp 17588 89
spec 17589 1 4479
mp 17587 17590 9461
intro 17591
subst 1555 370 17 17586 17592
mp 2069 4479 17593
intro 17594
gen 17595
mp 16671 17305 17596
intro 17597
dne 17598
mp 374 4479 17599
intro 17600
gen 17601
mp 146 4479 17602
intro 17603
dne 17604
intro 17605
intro 17606
intro 17607
gen 17608
gen 17609
gen 17610
gen 17611
gen 17612
mp 1697 17304 17613
intro 17614
imp 897 963
all 17616
all 17617
imp 17618 1231
imp 17619 89
imp 17620 89
imp 265 17621
imp 17622 89
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
all 17627
imp 17628 89
+ 794 893
= 184 17630
imp 17631 89
all 17632
imp 17633 89
imp 17634 963
all 17635
all 17636
+ 621 322
s 17638
* 17639 5
s 17640
= 1629 17641
imp 17642 89
all 17643
imp 17644 89
* 1 17641
+ 17646 1627
= 17 17647
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
imp 17645 17652
imp 17653 89
imp 17654 89
imp 17637 17655
imp 17656 89
imp 17657 89
imp 265 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
imp 17629 17666
all 17667
imp 1660 17668
all 17669
imp 269 1066
all 17671
all 17672
imp 17673 1204
imp 17674 89
imp 17675 89
imp 265 17676
imp 17677 89
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
all 17682
imp 17683 89
+ 628 0
= 184 17685
imp 17686 89
all 17687
imp 17688 89
imp 17689 1066
all 17690
all 17691
+ 285 0
s 17693
* 17694 5
s 17695
= 11742 17696
imp 17697 89
all 17698
imp 17699 89
* 1 17696
+ 17701 1451
= 17 17702
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
imp 17700 17707
imp 17708 89
imp 17709 89
imp 17692 17710
imp 17711 89
imp 17712 89
imp 265 17713
imp 17714 89
imp 17715 89
all 17716
imp 17717 89
imp 17718 89
all 17719
imp 17720 89
imp 17684 17721
all 17722
ind 1660
+ 794 0
= 184 17725
imp 17726 89
all 17727
imp 17728 89
imp 17729 963
all 17730
all 17731
+ 621 0
s 17733
* 17734 5
s 17735
= 769 17736
imp 17737 89
all 17738
imp 17739 89
* 1 17736
+ 17741 127
= 17 17742
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
imp 17740 17747
imp 17748 89
imp 17749 89
imp 17732 17750
imp 17751 89
imp 17752 89
imp 265 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
all 17759
imp 17760 89
= 1 69
imp 269 963
all 17763
all 17764
imp 17765 1204
imp 17766 89
imp 17767 89
imp 265 17768
imp 17769 89
imp 17770 89
all 17771
imp 17772 89
imp 17773 89
all 17774
imp 17775 89
imp 17776 1035
spec 1217 127 4479
spec 17777 1 17778
mp 17684 17779 4479
subst 9378 1 51 17780 9455
spec 53 5 4479
subst 13033 51 1 17781 17782
refl 59
law 17784
subst 17762 59 5 17783 17785
imp 620 963
all 17787
all 17788
= 3382 7839
imp 17790 89
all 17791
imp 17792 89
+ 7844 285
= 17 17794
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
imp 17793 17799
imp 17800 89
imp 17801 89
imp 17789 17802
imp 17803 89
imp 17804 89
imp 265 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
+ 17 0
= 1 13467
add0 17
law 17816
refl 17814
law 17818
subst 17815 17814 17 17817 17819
subst 17813 17 17814 17820 4479
subst 17761 5 59 17786 17821
intro 17822
gen 17823
mp 17723 17724 17824
= 5 7561
imp 17826 89
imp 1721 17827
imp 17828 89
imp 17829 89
all 17830
= 184 1516
imp 17832 89
all 17833
imp 17834 89
imp 17835 1390
all 17836
all 17837
s 667
* 17839 5
s 17840
= 769 17841
imp 17842 89
all 17843
imp 17844 89
* 1 17841
+ 17846 127
= 17 17847
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
imp 17845 17852
imp 17853 89
imp 17854 89
imp 17838 17855
imp 17856 89
imp 17857 89
imp 265 17858
imp 17859 89
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
all 17864
imp 17865 89
= 5 8675
imp 17867 89
imp 17100 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
imp 17866 17873
imp 897 1815
all 17875
all 17876
imp 17877 1231
imp 17878 89
imp 17879 89
imp 265 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
= 5 14362
imp 17889 89
imp 2528 17890
imp 17891 89
imp 17892 89
all 17893
imp 17894 89
imp 17888 17895
all 17896
spec 1253 142 4479
spec 17897 5 17898
spec 17874 1 17899
mp 17629 17900 4479
+ 827 1516
= 184 17902
imp 17903 89
all 17904
imp 17905 89
imp 17906 1390
all 17907
all 17908
* 621 142
s 17910
+ 17911 1
+ 628 667
s 17913
* 17914 5
s 17915
= 17912 17916
imp 17917 89
all 17918
imp 17919 89
* 1 17916
+ 17921 17910
= 17 17922
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
imp 17920 17927
imp 17928 89
imp 17929 89
imp 17909 17930
imp 17931 89
imp 17932 89
imp 265 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
+ 1374 2874
= 184 17942
imp 17943 89
all 17944
imp 17945 89
imp 17946 1815
all 17947
all 17948
s 17630
* 17950 5
s 17951
= 769 17952
imp 17953 89
all 17954
imp 17955 89
* 1 17952
+ 17957 127
= 17 17958
imp 17959 89
all 17960
imp 17961 89
imp 17962 89
imp 17956 17963
imp 17964 89
imp 17965 89
imp 17949 17966
imp 17967 89
imp 17968 89
imp 265 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
imp 17974 89
all 17975
imp 17976 89
* 370 285
* 1461 621
= 17979 1
* 127 7561
* 142 1173
= 17982 1006
subst 1037 5 7561 4479 9858
refl 17981
law 17985
subst 17983 7561 5 17984 17986
* 1 901
= 1 17982
= 17982 1
* 1243 285
spec 11976 285 11977
= 17979 8675
refl 17978
law 17994
subst 17993 370 1243 11982 17995
= 1 17979
spec 8658 285 11992
subst 17997 17978 17981 17998 17995
subst 17990 17978 17991 17996 17999
subst 17990 17991 17988 17992 18000
subst 17989 17981 17988 18001 17986
subst 17980 17991 17988 17992 17996
subst 17980 17988 17981 18002 18003
subst 17980 17981 163 17987 18004
imp 620 1815
all 18006
all 18007
* 17354 827
s 18009
+ 18010 1
= 18011 7839
imp 18012 89
all 18013
imp 18014 89
+ 7844 18009
= 17 18016
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
imp 18015 18021
imp 18022 89
imp 18023 89
imp 18008 18024
imp 18025 89
imp 18026 89
imp 265 18027
imp 18028 89
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
all 18033
imp 18034 89
s 148
+ 142 183
+ 285 127
s 18038
= 18039 1
+ 51 15015
+ 285 412
= 1 18042
= 18042 1
+ 51 17
+ 142 18045
+ 51 127
+ 285 18047
= 18048 1
+ 51 148
+ 51 18038
= 18051 328
spec 14469 17 14470
refl 18050
law 18054
subst 18052 148 15015 18053 18055
+ 285 328
+ 51 1367
= 18057 18058
spec 14709 51 14710
spec 18059 17 18060
subst 18049 18050 18041 18056 18061
= 18042 1367
= 412 1
+ 17 51
spec 14753 51 14754
+ 127 51
= 1 18067
= 18067 1
s 17814
s 13467
= 18071 208
refl 18070
law 18073
subst 18072 17814 17 17817 18074
addS 17 0
law 18076
subst 18069 18070 183 18075 18077
refl 18065
law 18079
subst 18068 18065 183 18078 18080
subst 18064 18065 18045 18066 18081
refl 18037
law 18083
subst 18063 183 18045 18082 18084
subst 18044 18046 18041 18062 18085
subst 18043 18037 18041 18086 18084
+ 15015 51
+ 127 285
+ 18089 51
= 18090 1
+ 51 142
+ 17 18092
+ 127 328
+ 51 128
= 18094 18095
+ 142 8
+ 5 143
= 18097 18098
all 18099
spec 34 17 4479
spec 18100 51 18101
spec 18096 142 18102
+ 142 51
+ 17 18104
+ 285 51
+ 127 18106
= 18107 128
spec 14469 51 14470
refl 18105
law 18110
subst 18108 18104 18092 18109 18111
+ 18089 1
+ 127 1367
= 18113 18114
= 15234 18097
all 18116
spec 23 17 4479
spec 18117 142 18118
spec 18115 51 18119
subst 18091 18105 18093 18112 18120
subst 18091 18093 18041 18103 18121
s 15015
= 1 18090
+ 15015 0
s 18125
+ 18089 0
s 18127
= 18128 208
add0 15015
law 18130
refl 18126
law 18132
subst 18129 18125 15015 18131 18133
addS 15015 0
law 18135
subst 18091 18126 18123 18134 18136
refl 18088
law 18138
subst 18124 18088 18123 18137 18139
= 18039 208
refl 18036
law 18142
subst 18141 148 15015 18053 18143
subst 18040 18123 18088 18140 18144
subst 18040 18088 18041 18122 18145
subst 18040 18041 18037 18087 18146
+ 827 628
= 184 18148
imp 18149 89
all 18150
imp 18151 89
imp 18152 1390
all 18153
all 18154
+ 628 285
s 18156
* 18157 5
s 18158
= 11807 18159
imp 18160 89
all 18161
imp 18162 89
* 1 18159
+ 18164 7536
= 17 18165
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
imp 18163 18170
imp 18171 89
imp 18172 89
imp 18155 18173
imp 18174 89
imp 18175 89
imp 265 18176
imp 18177 89
imp 18178 89
all 18179
imp 18180 89
imp 18181 89
all 18182
imp 18183 89
+ 1374 794
= 184 18185
imp 18186 89
all 18187
imp 18188 89
imp 18189 1815
all 18190
all 18191
s 1619
* 18193 5
s 18194
= 769 18195
imp 18196 89
all 18197
imp 18198 89
* 1 18195
+ 18200 127
= 17 18201
imp 18202 89
all 18203
imp 18204 89
imp 18205 89
imp 18199 18206
imp 18207 89
imp 18208 89
imp 18192 18209
imp 18210 89
imp 18211 89
imp 265 18212
imp 18213 89
imp 18214 89
all 18215
imp 18216 89
imp 18217 89
all 18218
imp 18219 89
s 18185
= 184 18221
imp 18222 89
all 18223
imp 18224 89
imp 18225 1815
all 18226
all 18227
s 14832
+ 18229 1
s 18193
* 18231 5
s 18232
= 18230 18233
imp 18234 89
all 18235
imp 18236 89
* 1 18233
+ 18238 14832
= 17 18239
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
imp 18237 18244
imp 18245 89
imp 18246 89
imp 18228 18247
imp 18248 89
imp 18249 89
imp 265 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 18220 18258
imp 897 2315
all 18260
all 18261
= 16985 906
imp 18263 89
all 18264
imp 18265 89
+ 911 16983
= 17 18267
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
imp 18266 18272
imp 18273 89
imp 18274 89
imp 18262 18275
imp 18276 89
imp 18277 89
imp 265 18278
imp 18279 89
imp 18280 89
all 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
imp 16690 18286
all 18287
spec 934 285 4479
spec 18288 148 18289
spec 18259 370 18290
= 17454 18195
imp 18292 89
all 18293
imp 18294 89
+ 18200 14332
= 17 18296
imp 18297 89
all 18298
imp 18299 89
imp 18300 89
imp 18295 18301
imp 18302 89
imp 18303 89
imp 18192 18304
imp 18305 89
imp 18306 89
imp 265 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
all 18313
imp 18314 89
imp 17100 18315
spec 18316 1 4479
mp 1721 18317 4479
mp 18184 18291 18318
subst 18035 18036 18037 18147 18319
subst 17977 17978 163 18005 18320
intro 18321
mp 17826 4479 4479
intro 18323
intro 18324
mp 17828 4479 18325
intro 18326
dne 18327
mp 17826 18322 18328
intro 18329
mp 1721 4479 4479
intro 18331
intro 18332
mp 17828 4479 18333
intro 18334
dne 18335
mp 1721 18330 18336
intro 18337
mp 17829 18338 4479
mp 17941 4479 18339
intro 18340
gen 18341
mp 17831 17901 18342
intro 18343
dne 18344
intro 18345
gen 18346
intro 18347
gen 18348
mp 17670 17825 18349
intro 18350
gen 18351
gen 18352
gen 18353
mp 1665 17615 18354
intro 18355
= 8657 17
spec 15208 59 4479
* 285 69
= 18359 1
* 7512 5
= 18361 1
= 18361 64
refl 8656
law 18364
subst 18363 1461 127 4479 18365
subst 18362 370 17 4479 18366
= 1 18361
spec 8790 1 8791
subst 18368 8656 8657 18369 18365
subst 18360 8656 17 18367 18370
mp 18357 18358 18371
intro 18372
mp 15210 4479 18373
intro 18374
gen 18375
mp 373 4479 18376
intro 18377
dne 18378
mp 15176 4479 18379
intro 18380
gen 18381
mp 373 4479 18382
intro 18383
dne 18384
intro 18385
intro 18386
gen 18387
gen 18388
gen 18389
mp 1604 18356 18390
intro 18391
imp 1303 2183
imp 9781 18393
imp 9820 2561
imp 9806 18395
all 18396
imp 892 2285
imp 9846 18398
all 18399
all 18400
spec 1445 142 4479
spec 18401 127 18402
spec 18397 17 18403
spec 18394 5 18404
mp 1576 18405 4479
mp 1360 18406 4479
= 69 285
= 1481 621
imp 18409 89
imp 1145 18410
imp 18411 89
imp 18412 89
all 18413
imp 18414 89
imp 602 18415
imp 18416 89
imp 1480 18417
imp 18418 89
= 13613 628
imp 18420 89
imp 1460 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
imp 473 18426
imp 18427 89
imp 1373 18428
imp 18429 89
imp 9963 1468
imp 18430 18431
= 13518 794
imp 18433 89
imp 2909 18434
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
imp 2905 18439
imp 18440 89
imp 1859 18441
imp 18442 89
imp 1268 206
= 13725 794
imp 18445 89
imp 2909 18446
imp 18447 89
imp 18448 89
all 18449
imp 18450 89
imp 2905 18451
imp 18452 89
imp 18444 18453
imp 18454 89
imp 18455 119
imp 18443 18456
all 18457
= 1146 827
imp 18459 89
imp 1145 18460
imp 18461 89
imp 18462 89
all 18463
imp 18464 89
imp 602 18465
imp 18466 89
imp 943 18467
imp 18468 89
imp 3417 119
imp 18469 18470
all 18471
all 18472
spec 1497 285 4479
spec 18473 17 18474
spec 18458 5 18475
spec 18432 1 18476
mp 9896 18477 4479
+ 70 0
= 18479 285
imp 18480 89
imp 602 18481
imp 18482 89
= 162 628
imp 18484 89
imp 1460 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
imp 473 18490
imp 18491 89
imp 1050 18492
imp 18493 89
imp 18412 18494
imp 9956 18443
all 18496
imp 3170 18469
all 18498
all 18499
spec 1161 285 4479
spec 18500 17 18501
spec 18497 1 18502
spec 18495 0 18503
imp 1543 361
imp 9941 18505
imp 10707 3130
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 18511 3139
imp 18512 89
imp 18513 89
imp 9824 18514
imp 18515 89
imp 18516 89
imp 10693 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 2292 18522
imp 3083 940
imp 18524 89
imp 18523 18525
imp 18526 89
imp 16669 361
imp 18527 18528
all 18529
imp 1303 3051
imp 18531 89
imp 18532 89
all 18533
imp 18534 89
imp 3061 1011
imp 1004 18536
imp 18537 89
imp 18535 18538
imp 18539 89
imp 18540 89
imp 10479 18541
imp 18542 89
imp 18543 89
imp 1267 18544
imp 18545 89
imp 18546 89
all 18547
imp 18548 89
imp 1266 18549
imp 18550 1329
imp 18551 89
imp 18552 1255
all 18553
all 18554
spec 1335 285 4479
spec 18555 142 18556
spec 18530 127 18557
spec 18506 17 18558
mp 9781 18559 4479
mp 9907 18560 4479
mp 602 4479 18561
+ 163 0
= 18563 1
+ 1405 0
add0 1405
law 18566
+ 1 0
= 18563 18568
refl 18479
law 18570
subst 18569 70 1405 12565 18571
subst 18564 18565 1405 18567 18572
subst 18564 1405 70 12568 18573
subst 18564 70 285 4479 18574
mp 18480 18562 18575
intro 18576
mp 18483 18504 18577
mp 18419 18478 18578
subst 1037 5 1 18579 9858
subst 9964 1 5 18580 4479
mp 18408 4479 18581
intro 18582
gen 18583
mp 13994 18407 18584
intro 18585
dne 18586
intro 18587
intro 18588
intro 18589
gen 18590
gen 18591
gen 18592
gen 18593
gen 18594
mp 1595 18392 18595
intro 18596
mp 602 13690 13135
mp 13499 4479 4479
intro 18599
intro 18600
mp 13501 4479 18601
intro 18602
dne 18603
= 0 127
imp 18605 89
= 2 142
imp 18607 89
all 18608
imp 18609 89
spec 11703 127 11704
spec 112 127 4479
mp 18610 18611 18612
subst 206 0 127 4479 11709
mp 1049 4479 18614
intro 18615
mp 18606 18613 18616
mp 473 18604 18617
= 127 17
imp 18619 202
+ 1627 1
= 18621 621
imp 18622 89
imp 2909 18623
imp 18624 89
= 142 127
imp 18626 1469
imp 18627 89
imp 18625 18628
imp 13724 18629
spec 13754 17 13812
spec 18630 1 18631
mp 13715 18632 4479
mp 13495 18633 4479
mp 18619 4479 4479
intro 18635
intro 18636
mp 18620 18634 18637
intro 18638
dne 18639
intro 18640
mp 13492 4479 4479
intro 18642
intro 18643
mp 13494 4479 18644
intro 18645
dne 18646
mp 13492 18641 18647
intro 18648
mp 1460 4479 4479
intro 18650
intro 18651
mp 13494 4479 18652
intro 18653
dne 18654
mp 1460 18649 18655
intro 18656
mp 13495 18657 4479
mp 18619 4479 18658
intro 18659
gen 18660
mp 13497 18618 18661
intro 18662
dne 18663
intro 18664
mp 1147 18665 13870
intro 18666
mp 1145 18667 13878
intro 18668
mp 1150 18669 4479
mp 37 4479 18670
intro 18671
gen 18672
mp 1152 18598 18673
intro 18674
dne 18675
mp 119 4479 18676
intro 18677
mp 1480 4479 4479
intro 18679
intro 18680
mp 1491 4479 18681
intro 18682
dne 18683
mp 942 18684 4479
subst 9378 1 0 18685 9455
mp 1156 4479 16451
intro 18687
dne 18688
mp 942 18689 4479
subst 1468 0 1 18686 18690
mp 119 4479 18691
intro 18692
mp 1005 18678 18693
intro 18694
dne 18695
intro 18696
intro 18697
gen 18698
gen 18699
gen 18700
gen 18701
mp 1498 18597 18702
intro 18703
= 285 208
imp 18705 89
all 18706
spec 451 142 4479
= 328 412
imp 18709 89
all 18710
imp 18711 89
= 328 322
imp 18713 89
all 18714
imp 18715 89
= 323 5
imp 18717 89
all 18718
imp 18719 89
imp 18720 361
imp 18716 18721
spec 15721 183 15722
spec 18722 142 18723
spec 15725 17 15726
mp 13128 18725 13130
mp 18712 18724 18726
intro 13825
intro 18728
mp 1455 4479 18729
intro 18730
dne 18731
mp 1450 18727 18732
mp 2905 18708 18733
= 142 17
imp 1467 89
imp 18735 18736
imp 18737 89
= 323 6
imp 18739 89
all 18740
imp 18741 89
* 208 142
+ 18743 127
= 18744 621
imp 18745 89
imp 18742 18746
imp 18747 89
* 208 17
+ 18749 5
= 18750 621
imp 18751 89
imp 188 18752
imp 18753 89
= 1792 5
imp 18755 89
all 18756
imp 18757 89
= 8 621
imp 18759 89
all 18760
imp 18761 89
imp 18762 16727
imp 18758 18763
spec 229 142 4479
spec 18764 17 18765
= 769 183
imp 18767 89
all 18768
imp 18769 89
* 6 127
+ 18771 17
= 18772 628
+ 58 142
= 18774 628
imp 18775 477
imp 18773 18776
imp 18770 18777
= 323 412
imp 18779 89
all 18780
imp 18781 89
* 183 5
+ 18783 127
= 18784 794
* 183 1
+ 18786 285
= 18787 794
imp 18788 219
imp 18785 18789
imp 18782 18790
all 18791
= 3382 322
imp 18793 89
all 18794
imp 18795 89
+ 7838 142
= 18797 827
= 691 827
imp 18799 219
imp 18798 18800
imp 18796 18801
all 18802
all 18803
= 673 1374
= 676 1374
imp 18806 219
imp 18805 18807
imp 671 18808
all 18809
all 18810
all 18811
= 673 1799
= 676 1799
imp 18814 219
imp 18813 18815
imp 671 18816
all 18817
all 18818
all 18819
all 18820
spec 685 621 4479
spec 18821 1 18822
spec 18812 5 18823
spec 18804 127 18824
spec 18792 17 18825
spec 18778 142 18826
mp 188 18827 4479
mp 18751 18828 4479
mp 18745 18829 4479
mp 15993 18766 18830
= 3382 183
imp 18832 89
all 18833
imp 18834 89
* 6 285
+ 18836 142
= 18837 628
+ 58 17
= 18839 628
imp 18840 18762
imp 18838 18841
imp 18835 18842
= 9063 412
imp 18844 89
all 18845
imp 18846 89
+ 18783 285
= 18848 794
+ 18786 127
= 18850 794
imp 18851 219
imp 18849 18852
imp 18847 18853
all 18854
= 2873 322
imp 18856 89
all 18857
imp 18858 89
+ 7838 621
= 18860 827
imp 18861 18800
imp 18859 18862
all 18863
all 18864
spec 18812 127 18823
spec 18865 5 18866
spec 18855 142 18867
spec 18843 17 18868
mp 18742 18869 4479
mp 18745 18870 4479
mp 18751 18871 4479
mp 16180 18831 18872
mp 18735 4479 18873
+ 18743 5
= 18744 18875
= 14350 42
imp 18877 18735
= 14468 13
imp 18879 13748
all 18880
spec 46 127 4479
spec 18881 5 18882
spec 18878 18743 18883
= 18837 1
= 18772 18839
subst 4615 142 17 18873 7315
refl 18750
law 18888
subst 18886 17 142 18887 18889
= 1 18772
subst 18891 18750 621 4479 18889
subst 9375 18750 18875 18890 18892
subst 18885 621 18875 18893 4479
mp 18876 18884 18894
mp 1467 18874 18895
intro 18896
intro 18897
mp 18751 4479 4479
intro 18899
intro 18900
mp 18753 4479 18901
intro 18902
dne 18903
mp 18751 18898 18904
intro 18905
mp 188 4479 4479
intro 18907
intro 18908
mp 18753 4479 18909
intro 18910
dne 18911
mp 188 18906 18912
intro 18913
+ 1243 17
= 18915 628
imp 18916 89
imp 13110 18917
imp 18918 89
subst 18919 285 208 4479 4479
mp 18754 18914 18920
intro 18921
mp 18745 4479 4479
intro 18923
intro 18924
mp 18747 4479 18925
intro 18926
dne 18927
mp 18745 18922 18928
intro 18929
mp 18742 4479 4479
intro 18931
intro 18932
mp 18747 4479 18933
intro 18934
dne 18935
mp 18742 18930 18936
intro 18937
= 3382 5
imp 18939 89
all 18940
imp 18941 89
+ 7561 142
= 18943 628
imp 18944 89
imp 18942 18945
imp 18946 89
subst 18947 285 208 4479 4479
mp 18748 18938 18948
mp 18738 4479 18949
intro 18950
gen 18951
mp 18707 18734 18952
intro 18953
dne 18954
intro 18955
intro 18956
gen 18957
gen 18958
gen 18959
gen 18960
gen 18961
gen 18962
mp 1479 18704 18963
intro 18964
imp 269 877
all 18966
all 18967
imp 18968 1204
imp 18969 89
imp 18970 89
imp 265 18971
imp 18972 89
imp 18973 89
all 18974
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
imp 17684 1035
spec 1217 17 4479
spec 18980 1 18981
imp 620 1066
all 18983
all 18984
= 323 7839
imp 18986 89
all 18987
imp 18988 89
+ 7844 142
= 17 18990
imp 18991 89
all 18992
imp 18993 89
imp 18994 89
imp 18989 18995
imp 18996 89
imp 18997 89
imp 18985 18998
imp 18999 89
imp 19000 89
imp 265 19001
imp 19002 89
imp 19003 89
all 19004
imp 19005 89
imp 19006 89
all 19007
imp 19008 89
mp 1328 4479 4479
intro 19010
intro 19011
mp 1330 4479 19012
intro 19013
dne 19014
mp 1327 19015 4479
subst 19009 5 0 19016 4479
mp 18979 18982 19017
subst 9378 1 51 19018 9455
spec 97 127 4479
subst 481 51 1 19019 19020
mp 606 4479 19021
intro 19022
mp 1326 4479 4479
intro 19024
intro 19025
mp 1330 4479 19026
intro 19027
dne 19028
mp 1266 19029 4479
spec 13993 1 4479
imp 1543 2331
imp 19032 89
imp 19033 89
all 19034
imp 19035 89
imp 1551 1422
imp 1416 19037
imp 19038 89
imp 19036 19039
imp 19040 89
imp 19041 89
imp 1508 19042
imp 19043 89
imp 19044 89
imp 1506 19045
imp 19046 89
imp 1303 1304
imp 19047 19048
imp 9756 10938
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
imp 15114 89
imp 5102 19055
imp 1840 19056
imp 19057 89
imp 19054 19058
imp 19059 89
imp 19060 89
imp 9745 19061
imp 19062 89
imp 19063 89
imp 9744 19064
imp 19065 89
imp 1543 1544
imp 19066 19067
all 19068
= 1405 794
imp 19070 89
imp 2368 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
imp 5396 2342
imp 2281 19077
imp 19078 89
imp 19076 19079
imp 19080 89
imp 19081 89
imp 9784 19082
imp 19083 89
imp 19084 89
imp 2354 19085
imp 19086 89
imp 1873 5095
imp 19087 19088
all 19089
all 19090
imp 10707 1407
imp 19092 89
imp 19093 89
all 19094
imp 19095 89
imp 1092 10948
imp 3060 19097
imp 19098 89
imp 19096 19099
imp 19100 89
imp 19101 89
imp 1373 19102
imp 19103 89
imp 19104 89
imp 10693 19105
imp 19106 89
imp 2528 994
imp 19107 19108
all 19109
all 19110
all 19111
spec 1439 127 4479
spec 19112 142 19113
spec 19091 17 19114
spec 19069 1 19115
spec 19049 5 19116
mp 1322 19117 4479
mp 1360 19118 4479
mp 603 19031 19119
intro 19120
mp 13995 4479 19121
intro 19122
gen 19123
mp 1324 19030 19124
intro 19125
dne 19126
mp 606 4479 19127
intro 19128
mp 1327 19023 19129
intro 19130
dne 19131
intro 19132
intro 19133
gen 19134
gen 19135
gen 19136
gen 19137
mp 1446 18965 19138
intro 19139
imp 1393 1678
imp 19141 89
imp 19142 89
imp 265 19143
imp 19144 89
imp 19145 89
all 19146
imp 19147 89
imp 19148 89
all 19149
imp 19150 89
imp 1818 3636
imp 19152 89
imp 19153 89
imp 265 19154
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
imp 19159 89
all 19160
imp 19161 89
imp 1829 119
imp 19162 19163
imp 15796 9136
imp 19165 89
imp 19166 89
imp 265 19167
imp 19168 89
imp 19169 89
all 19170
imp 19171 89
imp 19172 89
all 19173
imp 19174 89
imp 15807 119
imp 19175 19176
all 19177
imp 10213 1349
imp 19179 89
imp 19180 89
imp 265 19181
imp 19182 89
imp 19183 89
all 19184
imp 19185 89
imp 19186 89
all 19187
imp 19188 89
imp 10224 119
imp 19189 19190
all 19191
all 19192
spec 1365 285 4479
spec 19193 127 19194
spec 19178 1 19195
spec 19164 5 19196
mp 1404 19197 4479
mp 19151 19198 4479
subst 1830 1 5 19199 4479
intro 19200
mp 1406 4479 4479
intro 19202
intro 19203
mp 1408 4479 19204
intro 19205
dne 19206
mp 1406 19201 19207
intro 19208
mp 1404 4479 4479
intro 19210
intro 19211
mp 1408 4479 19212
intro 19213
dne 19214
mp 1404 19209 19215
intro 19216
mp 1409 19217 4479
mp 16696 4479 19218
intro 19219
gen 19220
mp 1411 4479 19221
intro 19222
dne 19223
intro 19224
mp 1424 4479 4479
intro 19226
intro 19227
mp 1426 4479 19228
intro 19229
dne 19230
mp 1424 19225 19231
intro 19232
mp 1412 4479 4479
intro 19234
intro 19235
mp 1426 4479 19236
intro 19237
dne 19238
mp 1412 19233 19239
intro 19240
mp 1427 4479 4479
intro 19242
intro 19243
mp 1429 4479 19244
intro 19245
dne 19246
mp 1427 19241 19247
intro 19248
mp 1373 4479 4479
intro 19250
intro 19251
mp 1429 4479 19252
intro 19253
dne 19254
mp 1373 19249 19255
intro 19256
mp 1430 4479 4479
intro 19258
intro 19259
mp 1432 4479 19260
intro 19261
dne 19262
mp 1430 19257 19263
intro 19264
mp 1372 4479 4479
intro 19266
intro 19267
mp 1432 4479 19268
intro 19269
dne 19270
mp 1372 19265 19271
intro 19272
mp 1433 19273 4479
intro 19274
intro 19275
gen 19276
gen 19277
gen 19278
gen 19279
gen 19280
mp 1440 19140 19281
intro 19282
imp 17835 1066
all 19284
all 19285
= 323 17841
imp 19287 89
all 19288
imp 19289 89
+ 17846 142
= 17 19291
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
imp 19290 19296
imp 19297 89
imp 19298 89
imp 19286 19299
imp 19300 89
imp 19301 89
imp 265 19302
imp 19303 89
imp 19304 89
all 19305
imp 19306 89
imp 19307 89
all 19308
imp 19309 89
imp 19286 17855
imp 19311 89
imp 19312 89
imp 265 19313
imp 19314 89
imp 19315 89
all 19316
imp 19317 89
imp 19318 89
all 19319
imp 19320 89
imp 19321 119
imp 19310 19322
all 19323
all 19324
imp 1364 19325
all 19326
= 323 252
imp 19328 89
all 19329
imp 19330 89
+ 257 142
= 17 19332
imp 19333 89
all 19334
imp 19335 89
imp 19336 89
imp 19331 19337
imp 19338 89
imp 19339 89
imp 18968 19340
imp 19341 89
imp 19342 89
imp 265 19343
imp 19344 89
imp 19345 89
all 19346
imp 19347 89
imp 19348 89
all 19349
imp 19350 89
imp 18979 119
imp 19351 19352
all 19353
all 19354
ind 1364
mp 18979 18982 4479
subst 9378 1 51 19357 9455
spec 18980 5 18981
mp 19351 19359 4479
subst 1468 51 1 19358 19360
intro 19361
intro 19362
gen 19363
gen 19364
mp 19355 19356 19365
= 17 11966
imp 19367 89
imp 1303 19368
imp 19369 89
imp 19370 89
all 19371
imp 16769 963
all 19373
all 19374
= 769 16777
imp 19376 89
all 19377
imp 19378 89
+ 16782 127
= 17 19380
imp 19381 89
all 19382
imp 19383 89
imp 19384 89
imp 19379 19385
imp 19386 89
imp 19387 89
imp 19375 19388
imp 19389 89
imp 19390 89
imp 265 19391
imp 19392 89
imp 19393 89
all 19394
imp 19395 89
imp 19396 89
all 19397
imp 19398 89
imp 1543 17827
imp 19400 89
imp 19401 89
all 19402
imp 19403 89
imp 19399 19404
imp 897 1390
all 19406
all 19407
imp 19408 1231
imp 19409 89
imp 19410 89
imp 265 19411
imp 19412 89
imp 19413 89
all 19414
imp 19415 89
imp 19416 89
all 19417
imp 19418 89
imp 1873 17868
imp 19420 89
imp 19421 89
all 19422
imp 19423 89
imp 19419 19424
all 19425
spec 1253 127 4479
spec 19426 17 19427
spec 19405 5 19428
mp 19310 19429 4479
= 17 7561
imp 19431 89
imp 1543 19432
imp 19433 89
imp 19434 89
all 19435
= 323 16777
imp 19437 89
all 19438
imp 19439 89
+ 16782 142
= 17 19441
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
imp 19440 19446
imp 19447 89
imp 19448 89
imp 19375 19449
imp 19450 89
imp 19451 89
imp 265 19452
imp 19453 89
imp 19454 89
all 19455
imp 19456 89
imp 19457 89
all 19458
imp 19459 89
imp 16814 1390
all 19461
all 19462
= 769 16823
imp 19464 89
all 19465
imp 19466 89
+ 16828 127
= 17 19468
imp 19469 89
all 19470
imp 19471 89
imp 19472 89
imp 19467 19473
imp 19474 89
imp 19475 89
imp 19463 19476
imp 19477 89
imp 19478 89
imp 265 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 9756 17868
imp 19488 89
imp 19489 89
all 19490
imp 19491 89
imp 19487 19492
spec 17897 127 17898
spec 19493 5 19494
mp 19460 19495 4479
= 8683 1
mp 19431 4479 4479
intro 19498
intro 19499
mp 19433 4479 19500
intro 19501
dne 19502
subst 1260 17 7561 19503 15217
= 8683 8675
imp 1515 3636
imp 19506 89
imp 19507 89
imp 265 19508
imp 19509 89
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
all 19514
imp 19515 89
= 3382 2876
imp 19517 89
all 19518
imp 19519 89
+ 2881 285
= 17 19521
imp 19522 89
all 19523
imp 19524 89
imp 19525 89
imp 19520 19526
imp 19527 89
imp 19528 89
imp 3090 19529
imp 19530 89
imp 19531 89
imp 265 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
imp 9756 1468
imp 19540 19541
imp 3281 17395
imp 19543 89
imp 19544 89
imp 265 19545
imp 19546 89
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 9920 119
imp 19553 19554
all 19555
spec 19556 5 4479
spec 19542 1 19557
= 127 286
imp 19559 89
imp 19516 19560
mp 19516 4479 4479
intro 19562
intro 19563
mp 19561 4479 19564
intro 19565
dne 19566
mp 19516 19558 19567
mp 1543 4479 4479
intro 19569
intro 19570
mp 19433 4479 19571
intro 19572
dne 19573
mp 1543 19568 19574
refl 286
law 19576
subst 19505 5 1 19575 19577
subst 19497 7561 17 19504 19578
mp 19559 4479 4479
intro 19580
intro 19581
mp 19561 4479 19582
intro 19583
dne 19584
subst 15345 286 17 19579 19585
mp 18619 4479 19586
intro 19587
gen 19588
mp 19436 19496 19589
intro 19590
dne 19591
mp 37 4479 19592
intro 19593
gen 19594
mp 19372 19430 19595
intro 19596
dne 19597
intro 19598
intro 19599
gen 19600
gen 19601
intro 19602
gen 19603
mp 19327 19366 19604
gen 19605
mp 1366 19283 19606
intro 19607
spec 356 0 4479
subst 361 51 1 19019 19609
mp 361 4479 19610
intro 19611
imp 1080 361
imp 1618 361
all 19614
spec 1258 17 4479
= 328 249
imp 19617 89
all 19618
imp 19619 89
imp 11661 361
imp 19620 19621
spec 15721 249 15722
spec 19622 17 19623
spec 117 51 4479
mp 19620 19624 19625
mp 1091 4479 4479
intro 19627
intro 19628
mp 1265 4479 19629
intro 19630
dne 19631
mp 1091 19626 19632
mp 602 19616 19633
spec 19615 5 19634
spec 19613 1 19635
mp 892 19636 4479
mp 361 4479 19637
intro 19638
mp 1327 19612 19639
intro 19640
dne 19641
intro 19642
intro 19643
gen 19644
gen 19645
gen 19646
gen 19647
mp 1336 19608 19648
intro 19649
imp 1242 361
all 19651
imp 1256 19652
all 19653
imp 1215 361
all 19655
ind 1256
imp 18979 1035
spec 1217 5 4479
spec 19658 1 19659
mp 1215 19660 4479
subst 9378 1 51 19661 9455
spec 107 51 4479
subst 361 51 1 19662 19663
intro 19664
gen 19665
mp 19656 19657 19666
= 5 11966
imp 19668 89
imp 1303 19669
imp 19670 89
imp 19671 89
all 19672
imp 19673 89
imp 19321 19674
imp 17831 89
imp 17629 19676
all 19677
spec 1253 17 4479
spec 19678 5 19679
spec 19675 1 19680
mp 1242 19681 4479
mp 1244 4479 4479
intro 19683
intro 19684
mp 1246 4479 19685
intro 19686
dne 19687
subst 1037 5 1243 19688 9858
spec 368 1 4479
spec 367 127 19690
spec 9782 1 4479
mp 1080 4479 4479
intro 19693
intro 19694
mp 1246 4479 19695
intro 19696
dne 19697
mp 1080 19692 19698
mp 361 19691 19699
mp 473 19700 4479
subst 361 1243 5 19689 19701
mp 332 4479 19702
intro 19703
gen 19704
mp 1249 19682 19705
intro 19706
dne 19707
intro 19708
gen 19709
intro 19710
gen 19711
mp 19654 19667 19712
intro 19713
gen 19714
mp 1259 19650 19715
intro 19716
imp 19372 89
= 127 7561
imp 19719 89
imp 1543 19720
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
* 667 17
s 19726
= 7 19727
imp 19728 89
all 19729
imp 19730 89
* 1 19727
+ 19732 5
= 127 19733
imp 19734 89
all 19735
imp 19736 89
imp 19737 89
imp 19731 19738
imp 19739 89
imp 19740 89
all 19741
= 285 277
imp 19743 89
all 19744
imp 19745 89
imp 19746 89
imp 275 19747
imp 19748 89
imp 19749 89
all 19750
imp 19751 89
all 19752
spec 449 5 4479
spec 19753 1 19754
spec 447 127 19755
= 142 8675
imp 19757 89
imp 9756 19758
imp 19759 89
imp 19760 89
all 19761
imp 19762 89
spec 19761 1 4479
= 142 258
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
imp 256 19769
imp 19770 89
= 621 277
imp 19772 89
all 19773
imp 19774 89
imp 19775 89
imp 275 19776
imp 19777 89
= 621 955
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
imp 954 19783
imp 19784 89
imp 19778 19785
imp 1273 19786
all 19787
all 19788
= 184 1278
imp 19790 89
all 19791
imp 19792 89
+ 1283 17
= 142 19794
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
imp 19793 19799
imp 19800 89
imp 19801 89
imp 19789 19802
imp 19803 89
imp 19804 89
imp 19771 19805
imp 19806 89
imp 19807 89
all 19808
imp 19809 89
spec 1541 17 4479
* 51 17
s 19812
= 250 19813
imp 19814 89
all 19815
imp 19816 89
* 1 19813
+ 19818 51
= 127 19819
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
imp 19817 19824
imp 19825 89
* 289 142
s 19827
= 1053 19828
imp 19829 89
all 19830
imp 19831 89
* 1 19828
+ 19833 1051
= 285 19834
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
imp 19832 19839
imp 19840 89
imp 851 19841
imp 947 19842
all 19843
all 19844
imp 19845 19741
imp 19846 89
imp 19847 89
imp 19826 19848
imp 19849 89
spec 19808 5 4479
mp 19826 4479 4479
= 769 2874
imp 19853 89
all 19854
imp 19855 89
= 7 493
imp 19857 89
all 19858
imp 19859 89
* 1 493
+ 19861 5
= 621 19862
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
imp 19860 19867
imp 19868 89
s 412
* 19870 285
s 19871
= 950 19872
imp 19873 89
all 19874
imp 19875 89
* 1 19872
+ 19877 948
= 621 19878
imp 19879 89
all 19880
imp 19881 89
imp 19882 89
imp 19876 19883
imp 19884 89
imp 19869 19885
imp 19856 19886
* 289 621
s 19888
= 1377 19889
imp 19890 89
all 19891
imp 19892 89
* 1 19889
+ 19894 1375
= 628 19895
imp 19896 89
all 19897
imp 19898 89
imp 19899 89
imp 19893 19900
imp 19901 89
imp 637 19902
imp 16814 19903
all 19904
spec 19905 5 4479
spec 19887 1 19906
= 2293 1516
imp 19908 89
all 19909
imp 19910 89
= 3013 5
imp 19912 89
all 19913
imp 19914 89
imp 19915 13110
imp 13758 19916
= 323 17
imp 19918 89
all 19919
imp 19920 89
imp 123 18720
imp 19921 19922
all 19923
spec 140 6 4479
spec 19924 621 19925
spec 19917 893 19926
mp 947 19927 4479
spec 117 621 4479
mp 19911 19928 19929
mp 17835 19907 19930
mp 851 19931 4479
intro 19932
intro 19933
gen 19934
gen 19935
mp 19845 4479 19936
mp 19740 19937 4479
intro 19938
mp 19847 19852 19939
intro 19940
mp 19850 19851 19941
intro 19942
mp 19810 19811 19943
intro 19944
mp 1543 4479 19945
* 17839 17
s 19947
= 1175 19948
imp 19949 89
all 19950
imp 19951 89
* 1 19948
+ 19953 1173
= 127 19954
imp 19955 89
all 19956
imp 19957 89
imp 19958 89
imp 19952 19959
imp 19960 89
= 323 19948
imp 19962 89
all 19963
imp 19964 89
+ 19953 142
= 127 19966
imp 19967 89
all 19968
imp 19969 89
imp 19970 89
imp 19965 19971
imp 19972 89
* 16775 127
s 19974
= 3382 19975
imp 19976 89
all 19977
imp 19978 89
* 1 19975
+ 19980 285
= 142 19981
imp 19982 89
all 19983
imp 19984 89
imp 19985 89
imp 19979 19986
imp 19987 89
= 7 19975
imp 19989 89
all 19990
imp 19991 89
+ 19980 5
= 142 19993
imp 19994 89
all 19995
imp 19996 89
imp 19997 89
imp 19992 19998
imp 19999 89
imp 20000 15345
imp 19988 20001
* 16821 142
s 20003
= 184 20004
imp 20005 89
all 20006
imp 20007 89
* 1 20004
+ 20009 17
= 285 20010
imp 20011 89
all 20012
imp 20013 89
imp 20014 89
imp 20008 20015
imp 20016 89
= 7 20004
imp 20018 89
all 20019
imp 20020 89
+ 20009 5
= 285 20022
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
imp 20021 20027
imp 20028 89
imp 20029 119
imp 20017 20030
all 20031
= 184 493
imp 20033 89
all 20034
imp 20035 89
+ 19861 17
= 621 20037
imp 20038 89
all 20039
imp 20040 89
imp 20041 89
imp 20036 20042
imp 20043 89
imp 19869 119
imp 20044 20045
all 20046
all 20047
= 628 571
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
imp 569 20053
imp 20054 89
= 628 721
imp 20056 89
all 20057
imp 20058 89
imp 20059 89
imp 720 20060
imp 20061 89
imp 20062 119
imp 20055 20063
all 20064
all 20065
all 20066
spec 734 17 4479
spec 20067 5 20068
spec 20048 322 20069
spec 20032 127 20070
spec 20002 7561 20071
mp 19973 20072 4479
= 3382 667
imp 20074 89
all 20075
imp 20076 89
= 9063 893
imp 20078 89
all 20079
imp 20080 89
* 893 127
s 20082
= 7 20083
imp 20084 89
all 20085
imp 20086 89
* 1 20083
+ 20088 5
= 142 20089
imp 20090 89
all 20091
imp 20092 89
imp 20093 89
imp 20087 20094
imp 20095 89
= 864 19975
imp 20097 89
all 20098
imp 20099 89
+ 19980 862
= 142 20101
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
imp 20100 20106
imp 20107 89
imp 20096 20108
imp 20081 20109
imp 17835 19842
all 20111
spec 20112 142 4479
spec 20110 1 20113
spec 107 322 4479
mp 20077 20114 20115
mp 19740 20116 4479
mp 19961 20073 20117
mp 19719 19946 20118
intro 20119
mp 19722 19764 20120
intro 20121
mp 19763 4479 20122
intro 20123
gen 20124
mp 19742 19756 20125
intro 20126
dne 20127
intro 20128
mp 1230 4479 4479
intro 20130
intro 20131
mp 1232 4479 20132
intro 20133
dne 20134
mp 1230 20129 20135
intro 20136
mp 900 4479 4479
intro 20138
intro 20139
mp 1232 4479 20140
intro 20141
dne 20142
mp 900 20137 20143
intro 20144
mp 1233 4479 4479
intro 20146
intro 20147
mp 1235 4479 20148
intro 20149
dne 20150
mp 1233 20145 20151
intro 20152
mp 265 4479 4479
intro 20154
intro 20155
mp 1235 4479 20156
intro 20157
dne 20158
mp 265 20153 20159
intro 20160
mp 1236 20161 4479
mp 19725 4479 20162
intro 20163
gen 20164
mp 1238 4479 20165
intro 20166
dne 20167
mp 19718 4479 20168
intro 20169
gen 20170
mp 1241 4479 20171
intro 20172
dne 20173
intro 20174
gen 20175
gen 20176
gen 20177
mp 1254 19717 20178
intro 20179
= 5 51
= 17 51
= 323 19813
imp 20183 89
all 20184
imp 20185 89
+ 19818 142
= 127 20187
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
imp 20186 20192
imp 20193 89
= 7 19813
imp 20195 89
all 20196
imp 20197 89
+ 19818 5
= 127 20199
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
imp 20198 20204
imp 20205 89
imp 20206 10113
imp 20194 20207
* 51 127
s 20209
= 184 20210
imp 20211 89
all 20212
imp 20213 89
* 1 20210
+ 20215 17
= 142 20216
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
imp 20214 20221
imp 20222 89
= 7 20210
imp 20224 89
all 20225
imp 20226 89
+ 20215 5
= 142 20228
imp 20229 89
all 20230
imp 20231 89
imp 20232 89
imp 20227 20233
imp 20234 89
imp 20235 119
imp 20223 20236
all 20237
= 621 571
imp 20239 89
all 20240
imp 20241 89
imp 20242 89
imp 569 20243
imp 20244 89
= 621 721
imp 20246 89
all 20247
imp 20248 89
imp 20249 89
imp 720 20250
imp 20251 89
imp 20252 119
imp 20245 20253
all 20254
all 20255
all 20256
spec 734 5 4479
spec 20257 1 20258
spec 732 0 20259
spec 20238 17 20260
spec 20208 51 20261
mp 1203 20262 4479
mp 265 20263 4479
intro 20264
mp 1203 4479 4479
intro 20266
intro 20267
mp 1205 4479 20268
intro 20269
dne 20270
mp 1203 20265 20271
intro 20272
mp 1191 4479 4479
intro 20274
intro 20275
mp 1205 4479 20276
intro 20277
dne 20278
mp 1191 20273 20279
intro 20280
mp 1206 4479 4479
intro 20282
intro 20283
mp 1208 4479 20284
intro 20285
dne 20286
mp 1206 20281 20287
intro 20288
mp 1208 4479 20156
intro 20290
dne 20291
mp 265 20289 20292
intro 20293
mp 1209 20294 4479
mp 20182 4479 20295
intro 20296
gen 20297
mp 1211 4479 20298
intro 20299
dne 20300
mp 20181 4479 20301
intro 20302
gen 20303
mp 1214 4479 20304
intro 20305
dne 20306
intro 20307
gen 20308
gen 20309
mp 1218 20180 20310
intro 20311
imp 13444 89
imp 1466 89
all 20314
imp 20315 89
imp 473 20316
imp 20317 89
imp 9088 20318
imp 20319 89
imp 20320 89
all 20321
imp 20322 89
spec 20321 5 4479
imp 1150 13624
imp 1466 13529
all 20326
imp 5136 13555
all 20328
all 20329
spec 1161 127 4479
spec 20330 17 20331
spec 20327 5 20332
spec 20325 1 20333
mp 1132 20334 4479
mp 1157 20324 20335
intro 20336
mp 20323 4479 20337
intro 20338
gen 20339
mp 1134 4479 20340
intro 20341
dne 20342
mp 20313 4479 20343
intro 20344
gen 20345
mp 1137 15640 20346
intro 20347
dne 20348
mp 1170 4479 20349
intro 20350
imp 206 1762
* 5 0
+ 20353 1
= 20354 17
imp 20355 89
imp 349 20356
imp 20357 89
imp 20358 89
all 20359
imp 20360 89
imp 361 20361
imp 20362 89
imp 20352 20363
imp 20364 89
spec 1168 0 4479
intro 11709
mp 20352 4479 20367
mp 20362 20368 15698
intro 20369
mp 20365 20366 20370
intro 20371
mp 1170 4479 20372
intro 20373
mp 207 20351 20374
intro 20375
dne 20376
gen 20377
gen 20378
mp 1172 20312 20379
intro 20380
mp 943 4479 15738
spec 1151 1 4479
mp 1132 20383 4479
intro 20384
intro 20385
mp 1154 20382 20386
intro 20387
intro 20388
gen 20389
gen 20390
gen 20391
gen 20392
mp 1162 20381 20393
intro 20394
spec 451 1 4479
mp 361 20396 4479
imp 1488 89
all 20398
imp 20399 89
imp 1583 89
all 20401
imp 20402 89
subst 1037 5 208 4479 9858
= 7 183
imp 20405 89
all 20406
imp 20407 89
+ 18786 5
= 20409 142
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
imp 20408 20414
imp 20415 89
imp 20416 89
all 20417
spec 429 1 4479
spec 428 17 20419
+ 7838 1
= 20421 285
imp 20422 89
imp 13094 20423
imp 20424 89
imp 20425 89
all 20426
imp 20427 89
imp 20428 89
all 20429
imp 20430 89
= 7 667
imp 20432 89
all 20433
imp 20434 89
+ 672 1
= 20436 621
imp 20437 89
imp 20435 20438
imp 20439 89
imp 20440 89
all 20441
imp 20442 89
imp 20443 89
all 20444
imp 20445 89
spec 20444 1 4479
imp 690 20411
imp 20448 89
spec 20426 5 4479
mp 690 4479 4479
mp 20410 20451 4479
intro 20452
mp 20449 20450 20453
intro 20454
mp 20428 20447 20455
intro 20456
mp 20446 4479 20457
intro 20458
gen 20459
mp 20412 4479 20460
intro 20461
dne 20462
intro 20463
mp 20413 4479 4479
intro 20465
intro 20466
mp 20415 4479 20467
intro 20468
dne 20469
mp 20413 20464 20470
intro 20471
mp 20408 4479 4479
intro 20473
intro 20474
mp 20415 4479 20475
intro 20476
dne 20477
mp 20408 20472 20478
intro 20479
mp 20416 20480 4479
mp 20431 4479 20481
intro 20482
gen 20483
mp 20418 20420 20484
intro 20485
dne 20486
subst 20403 208 5 20404 20487
mp 20400 4479 20488
intro 20489
gen 20490
mp 211 20397 20491
intro 20492
dne 20493
intro 20494
gen 20495
gen 20496
mp 1141 20395 20497
intro 20498
imp 1242 89
all 20500
imp 20501 89
imp 1125 20502
all 20503
imp 1215 89
all 20505
imp 20506 89
ind 1125
spec 20505 51 4479
spec 320 1 4479
mp 320 20509 20510
intro 20511
mp 20507 20508 20512
imp 19321 89
all 20514
imp 20515 89
spec 20514 1405 4479
s 8627
+ 20518 1
= 20519 17841
imp 20520 89
all 20521
imp 20522 89
+ 17846 8627
= 17 20524
imp 20525 89
all 20526
imp 20527 89
imp 20528 89
imp 20523 20529
imp 20530 89
imp 20531 89
imp 19286 20532
imp 20533 89
imp 20534 89
imp 265 20535
imp 20536 89
imp 20537 89
all 20538
imp 20539 89
imp 20540 89
all 20541
imp 20542 89
imp 1080 20543
s 14406
+ 20545 1
= 20546 906
imp 20547 89
all 20548
imp 20549 89
+ 911 14406
= 17 20551
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
imp 20550 20556
imp 20557 89
imp 20558 89
imp 17618 20559
imp 20560 89
imp 20561 89
imp 265 20562
imp 20563 89
imp 20564 89
all 20565
imp 20566 89
imp 20567 89
all 20568
imp 20569 89
imp 1618 20570
all 20571
spec 934 17 4479
spec 20572 5 20573
spec 20544 1 20574
mp 892 20575 4479
mp 931 20517 20576
intro 20577
mp 20516 4479 20578
intro 20579
gen 20580
mp 1124 4479 20581
intro 20582
dne 20583
intro 20584
gen 20585
mp 20504 20513 20586
gen 20587
mp 1127 20499 20588
intro 20589
imp 1036 9378
imp 397 20591
all 20592
imp 20593 89
imp 11661 20594
imp 20595 89
imp 20596 89
= 25 51
imp 20598 89
all 20599
imp 20600 89
imp 20601 1762
imp 942 1762
imp 18979 995
imp 20604 89
imp 20605 89
all 20606
imp 20607 89
imp 1599 89
imp 1005 20609
imp 1034 20610
imp 20611 89
imp 20608 20612
imp 20613 89
imp 20614 89
imp 20603 20615
imp 20616 89
imp 20617 89
imp 20602 20618
imp 20619 89
imp 20620 89
all 20621
imp 20622 89
imp 20596 20623
imp 20597 1762
imp 20625 89
imp 20624 20626
imp 20627 89
spec 1118 0 4479
mp 20596 4479 4479
intro 20630
dne 20631
intro 20632
mp 20624 4479 20633
mp 20625 20634 20367
intro 20635
mp 20628 20629 20636
intro 20637
mp 1120 4479 20638
intro 20639
imp 1111 89
all 20641
spec 1029 1 4479
spec 1028 5 20643
imp 993 1305
imp 20645 89
imp 20646 89
all 20647
imp 20648 89
imp 20649 1314
imp 20650 89
imp 20651 89
imp 1859 20652
imp 20653 89
imp 20654 89
imp 941 20655
imp 20656 89
imp 20657 89
all 20658
imp 20659 89
imp 1266 20660
imp 1327 206
imp 20662 89
imp 20661 20663
imp 20664 89
imp 20665 89
all 20666
imp 20667 89
spec 20666 1 4479
mp 1112 4479 15762
mp 1043 4479 4479
intro 20671
dne 20672
intro 20673
mp 1114 20670 20674
intro 20675
mp 1117 20669 20676
intro 20677
mp 20668 4479 20678
intro 20679
gen 20680
mp 20642 20644 20681
intro 20682
dne 20683
mp 1120 4479 20684
intro 20685
mp 20597 20640 20686
intro 20687
dne 20688
gen 20689
gen 20690
mp 1122 20590 20691
intro 20692
imp 1371 940
imp 1721 995
imp 20695 89
imp 20696 89
all 20697
imp 20698 89
imp 1005 1556
imp 1416 20700
imp 20701 89
imp 20699 20702
imp 20703 89
imp 20704 89
imp 943 20705
imp 20706 89
imp 20707 89
imp 20694 20708
imp 20709 89
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
all 20714
imp 20715 89
spec 1029 5 4479
spec 20716 1 20717
imp 1721 1082
imp 20719 89
imp 20720 89
all 20721
imp 20722 89
imp 1092 1556
imp 1416 20724
imp 20725 89
imp 20723 20726
imp 20727 89
imp 20728 89
imp 1050 20729
imp 20730 89
imp 20731 89
imp 20694 20732
imp 20733 89
imp 20734 89
all 20735
imp 20736 89
imp 20737 89
all 20738
imp 20739 89
imp 1905 89
all 20741
imp 20742 89
imp 1404 1082
imp 20744 89
imp 20745 89
all 20746
imp 20747 89
imp 20748 20726
imp 20749 89
imp 20750 89
imp 1373 20751
imp 20752 89
imp 20753 89
imp 1372 20754
imp 20755 89
imp 20756 89
all 20757
imp 20758 89
spec 20741 5 4479
spec 20757 1 4479
mp 1022 20761 4479
intro 20762
mp 20759 20760 20763
intro 20764
mp 20743 4479 20765
intro 20766
gen 20767
mp 1024 4479 20768
intro 20769
dne 20770
mp 20740 4479 20771
intro 20772
gen 20773
mp 1027 20718 20774
intro 20775
dne 20776
gen 20777
gen 20778
mp 1030 20693 20779
intro 20780
imp 349 20716
all 20782
all 20783
= 7 6
imp 20785 89
all 20786
imp 20787 89
imp 20408 20716
imp 1873 995
imp 20790 89
imp 20791 89
all 20792
imp 20793 89
imp 1005 1883
imp 1840 20795
imp 20796 89
imp 20794 20797
imp 20798 89
imp 20799 89
imp 943 20800
imp 20801 89
imp 20802 89
imp 1858 20803
imp 20804 89
imp 20805 89
all 20806
imp 20807 89
imp 20808 89
all 20809
imp 20810 89
imp 349 20811
all 20812
spec 20813 208 4479
spec 20789 1 20814
spec 107 208 4479
mp 20788 20815 20816
gen 20817
intro 20818
all 20789
imp 20783 20820
all 20821
= 7 0
imp 20823 89
all 20824
imp 20825 89
imp 20826 1028
all 20827
ind 20783
spec 196 1 4479
imp 112 201
imp 269 20831
spec 13113 0 13114
spec 20832 1 20833
mp 20826 20834 4479
mp 112 20835 15634
mp 195 20830 20836
intro 20837
dne 20838
intro 20839
gen 20840
mp 20828 20829 20841
imp 1047 89
imp 939 1762
imp 940 1762
imp 17776 7264
imp 20846 89
imp 20847 89
all 20848
imp 20849 89
imp 2471 1011
imp 1004 20851
imp 20852 89
imp 20850 20853
imp 20854 89
imp 20855 89
imp 20845 20856
imp 20857 89
imp 20858 89
imp 20844 20859
imp 20860 89
imp 20861 89
all 20862
imp 20863 89
spec 20714 0 4479
imp 1047 1762
= 64 5
imp 20867 89
imp 17684 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
imp 207 1097
imp 1091 20874
imp 20875 89
imp 20873 20876
imp 20877 89
imp 20878 89
imp 20352 20879
imp 20880 89
imp 20881 89
imp 20866 20882
imp 20883 89
spec 20862 1 4479
mp 20866 4479 20367
imp 18968 309
imp 20887 89
imp 20888 89
imp 265 20889
imp 20890 89
imp 20891 89
all 20892
imp 20893 89
imp 20894 89
all 20895
imp 20896 89
imp 56 89
imp 20897 20898
imp 20899 89
spec 20871 51 4479
spec 320 17 4479
mp 20897 4479 20902
spec 56 1 4479
mp 56 20903 20904
intro 20905
mp 20900 20901 20906
intro 20907
mp 20873 4479 20908
mp 20875 20909 15763
intro 20910
mp 20878 20368 20911
intro 20912
mp 20881 20886 20913
intro 20914
mp 20884 20885 20915
intro 20916
mp 20864 20865 20917
intro 20918
mp 20716 4479 20919
intro 20920
imp 1873 1082
imp 20922 89
imp 20923 89
all 20924
imp 20925 89
imp 1092 1883
imp 1840 20927
imp 20928 89
imp 20926 20929
imp 20930 89
imp 20931 89
imp 1050 20932
imp 20933 89
imp 20934 89
imp 1858 20935
imp 20936 89
imp 20937 89
all 20938
imp 20939 89
imp 20940 89
all 20941
imp 20942 89
imp 2528 995
imp 20944 89
imp 20945 89
all 20946
imp 20947 89
imp 1005 2378
imp 2281 20949
imp 20950 89
imp 20948 20951
imp 20952 89
imp 20953 89
imp 943 20954
imp 20955 89
imp 20956 89
imp 2514 20957
imp 20958 89
imp 20959 89
all 20960
imp 20961 89
imp 20962 89
all 20963
imp 20964 89
imp 532 20965
spec 20966 1 4479
+ 252 1
= 20968 17
imp 20969 89
all 20970
imp 20971 89
= 7 252
imp 20973 89
all 20974
imp 20975 89
= 184 19813
imp 20977 89
all 20978
imp 20979 89
+ 19813 1
= 20981 5
imp 20982 89
all 20983
imp 20984 89
imp 20985 201
imp 20980 20986
s 55
spec 13113 20988 13114
spec 20987 5 20989
= 208 20988
= 6 1
imp 20992 201
spec 125 208 4479
spec 20993 20988 20994
= 1 252
= 252 1
+ 1 51
spec 15 1 4479
spec 14 51 20999
+ 5 51
= 1 21001
= 21001 1
s 18568
s 14268
= 21005 208
add0 1
law 21007
refl 21004
law 21009
subst 21006 18568 1 21008 21010
addS 1 0
law 21012
subst 21003 21004 208 21011 21013
refl 20998
law 21015
subst 21002 20998 208 21014 21016
= 252 208
refl 20988
law 21019
subst 21018 55 1 20904 21020
subst 20997 208 20998 21017 21021
subst 20997 20998 328 21000 21022
subst 20996 20988 328 21023 21020
subst 20992 20998 328 21000 21017
subst 20992 328 20988 21024 21025
mp 20991 20995 21026
mp 20976 20990 21027
= 1462 17
imp 21029 89
all 21030
imp 21031 89
= 20968 1461
imp 21033 89
all 21034
imp 21035 89
= 20981 7512
imp 21037 89
all 21038
imp 21039 89
= 13518 5
imp 21041 89
all 21042
imp 21043 89
imp 21044 20985
imp 21040 21045
+ 20210 1
= 21047 17
imp 21048 89
all 21049
imp 21050 89
= 21047 5
imp 21052 89
all 21053
imp 21054 89
imp 123 21055
imp 21051 21056
all 21057
spec 140 20988 4479
spec 21058 370 21059
spec 21046 5 21060
= 20981 2012
imp 21062 89
all 21063
imp 21064 89
imp 123 21065
imp 332 21066
imp 1416 21067
= 20981 8765
imp 21069 89
all 21070
imp 21071 89
imp 123 21072
imp 332 21073
imp 1840 21074
all 21075
= 20981 163
imp 21077 89
all 21078
imp 21079 89
imp 123 21080
imp 332 21081
imp 1091 21082
all 21083
all 21084
spec 344 51 4479
spec 21085 127 21086
spec 21076 1 21087
spec 21068 1 21088
imp 939 89
imp 15324 89
imp 21091 1460
spec 351 127 4479
spec 21092 51 21093
mp 21090 21094 4479
mp 1004 21089 21095
subst 9377 0 1 15694 9458
subst 1468 370 0 21097 12833
mp 940 4479 21098
intro 21099
mp 206 21100 15636
intro 21101
mp 7367 15635 21102
mp 361 21096 21103
spec 107 1 4479
mp 107 21104 21105
mp 21036 21061 21106
imp 15130 21044
spec 125 370 4479
spec 21108 5 21109
mp 1093 21110 4479
mp 21032 21107 21111
mp 20972 21028 21112
mp 349 20967 21113
imp 2544 89
all 21115
imp 21116 89
imp 10243 89
all 21118
imp 21119 89
imp 10352 89
all 21121
imp 21122 89
= 412 0
imp 3017 21124
imp 1507 21124
imp 16814 3035
all 21127
all 21128
imp 21129 19476
imp 21130 89
imp 21131 89
imp 265 21132
imp 21133 89
imp 21134 89
all 21135
imp 21136 89
imp 21137 89
all 21138
imp 21139 89
imp 21140 1545
imp 21141 89
imp 21142 89
all 21143
imp 21144 89
imp 21145 10232
imp 21146 89
imp 21147 89
imp 21126 21148
imp 21149 89
imp 21150 89
imp 21125 21151
imp 21152 89
imp 21153 89
all 21154
imp 21155 89
spec 21121 183 4479
= 183 0
imp 2297 21158
imp 1268 21158
imp 16769 2315
all 21161
all 21162
imp 21163 19388
imp 21164 89
imp 21165 89
imp 265 21166
imp 21167 89
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
all 21172
imp 21173 89
= 1405 285
imp 21175 89
imp 21174 21176
imp 21177 89
imp 21178 89
all 21179
imp 21180 89
imp 1311 2342
imp 2281 21182
imp 21183 89
imp 21181 21184
imp 21185 89
imp 21186 89
imp 21160 21187
imp 21188 89
imp 21189 89
imp 21159 21190
imp 21191 89
spec 21154 5 4479
mp 2297 4479 4479
intro 21194
dne 21195
intro 21196
mp 21159 4479 21197
mp 1268 4479 4479
intro 21199
dne 21200
intro 21201
mp 21160 4479 21202
imp 17835 1815
all 21204
all 21205
= 18230 17841
imp 21207 89
all 21208
imp 21209 89
+ 17846 14832
= 17 21211
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
imp 21210 21216
imp 21217 89
imp 21218 89
imp 21206 21219
imp 21220 89
imp 21221 89
imp 265 21222
imp 21223 89
imp 21224 89
all 21225
imp 21226 89
imp 21227 89
all 21228
imp 21229 89
* 8675 5
= 21231 142
imp 21232 89
imp 21230 21233
imp 21234 89
spec 21179 8675 4479
= 16985 16777
imp 21237 89
all 21238
imp 21239 89
+ 16782 16983
= 17 21241
imp 21242 89
all 21243
imp 21244 89
imp 21245 89
imp 21240 21246
imp 21247 89
imp 21248 89
imp 21163 21249
imp 21250 89
imp 21251 89
imp 265 21252
imp 21253 89
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
imp 2368 21260
spec 17056 17 17057
spec 21261 1 21262
mp 1873 21263 4479
mp 21230 4479 21264
* 862 17
= 21266 1
* 621 64
* 628 8636
= 21269 1
= 21269 2337
refl 21268
law 21272
subst 21271 64 127 4479 21273
subst 21270 7536 142 4479 21274
* 1 1173
= 1 21269
* 1 8765
* 5 14495
= 21279 59
refl 21278
law 21281
subst 21280 8765 1173 14498 21282
spec 14372 5 14373
* 1841 5
* 8701 17
= 21286 1405
refl 21285
law 21288
subst 21287 1841 8675 14378 21289
= 1 21286
spec 8704 5 14388
subst 21291 21285 21268 21292 21289
subst 21270 21285 21231 21290 21293
subst 21270 21231 21278 21284 21294
subst 21270 21278 21276 21283 21295
subst 21277 21268 21276 21296 21273
subst 21267 21278 21276 21283 21284
subst 21267 21276 21268 21297 21298
subst 21267 21268 142 21275 21299
mp 21232 21265 21300
intro 21301
mp 21235 21236 21302
intro 21303
mp 21181 4479 21304
mp 2281 4479 4479
= 2337 0
subst 1499 127 0 4479 9687
mul0 621
law 21309
subst 21307 0 127 21308 21310
= 1 17354
refl 7536
law 21313
subst 21312 7536 142 4479 21314
subst 16727 7536 0 21311 21315
mp 1268 4479 21316
intro 21317
mp 1092 21306 21318
intro 21319
intro 21320
mp 21183 21305 21321
intro 21322
mp 21186 21203 21323
intro 21324
mp 21189 21198 21325
intro 21326
mp 21192 21193 21327
intro 21328
mp 21156 21157 21329
intro 21330
intro 21331
mp 994 4479 4479
intro 21333
intro 21334
mp 20790 4479 21335
intro 21336
dne 21337
mp 994 21332 21338
intro 21339
mp 1873 4479 4479
intro 21341
intro 21342
mp 20790 4479 21343
intro 21344
dne 21345
mp 1873 21340 21346
intro 21347
mp 20791 21348 4479
mp 21123 4479 21349
intro 21350
gen 21351
mp 20793 4479 21352
intro 21353
dne 21354
intro 21355
mp 20796 4479 4479
intro 21357
intro 21358
mp 20798 4479 21359
intro 21360
dne 21361
mp 20796 21356 21362
intro 21363
mp 20794 4479 4479
intro 21365
intro 21366
mp 20798 4479 21367
intro 21368
dne 21369
mp 20794 21364 21370
intro 21371
mp 20799 4479 4479
intro 21373
intro 21374
mp 20801 4479 21375
intro 21376
dne 21377
mp 20799 21372 21378
intro 21379
mp 20801 4479 16451
intro 21381
dne 21382
mp 943 21380 21383
intro 21384
mp 20802 4479 4479
intro 21386
intro 21387
mp 20804 4479 21388
intro 21389
dne 21390
mp 20802 21385 21391
intro 21392
mp 1858 4479 4479
intro 21394
intro 21395
mp 20804 4479 21396
intro 21397
dne 21398
mp 1858 21393 21399
intro 21400
mp 20805 21401 4479
mp 21120 4479 21402
intro 21403
gen 21404
mp 20807 4479 21405
intro 21406
dne 21407
mp 21117 4479 21408
intro 21409
gen 21410
mp 20810 21114 21411
intro 21412
dne 21413
mp 20943 4479 21414
intro 21415
gen 21416
mp 1095 4479 21417
intro 21418
dne 21419
mp 20716 4479 21420
intro 21421
mp 1097 20921 21422
intro 21423
dne 21424
mp 20716 4479 21425
intro 21426
mp 206 4479 4479
intro 21428
dne 21429
intro 21430
intro 21431
mp 20875 20909 21432
intro 21433
mp 20878 20368 21434
intro 21435
mp 20881 20886 21436
intro 21437
mp 20884 20885 21438
intro 21439
mp 20864 20865 21440
intro 21441
mp 20716 4479 21442
intro 21443
mp 207 21427 21444
intro 21445
dne 21446
mp 20716 4479 21447
intro 21448
imp 739 11661
imp 1004 21450
spec 11666 17 11667
spec 21451 51 21452
mp 1091 21453 4479
mp 1047 21454 4479
mp 11652 11653 21455
intro 21456
dne 21457
intro 21458
intro 21459
mp 20875 20909 21460
intro 21461
mp 20878 20368 21462
intro 21463
mp 20881 20886 21464
intro 21465
mp 20884 20885 21466
intro 21467
mp 20864 20865 21468
intro 21469
mp 20716 4479 21470
intro 21471
mp 20843 21449 21472
intro 21473
dne 21474
intro 21475
imp 1145 20965
spec 21477 1 4479
imp 136 201
imp 844 21479
spec 13113 5 13114
spec 21480 17 21481
mp 349 21482 4479
= 769 6
imp 21484 89
all 21485
imp 21486 89
imp 21487 136
spec 247 5 4479
spec 21488 17 21489
mp 690 21490 4479
mp 488 21483 21491
mp 532 21478 21492
intro 21493
gen 21494
mp 20813 21476 21495
intro 21496
gen 21497
intro 21498
gen 21499
mp 20822 20842 21500
mp 20784 20819 21501
gen 21502
mp 1030 20781 21503
intro 21504
s 12639
+ 21506 1
= 21507 17841
imp 21508 89
all 21509
imp 21510 89
+ 17846 12639
= 17 21512
imp 21513 89
all 21514
imp 21515 89
imp 21516 89
imp 21511 21517
imp 21518 89
imp 21519 89
imp 19286 21520
imp 21521 89
imp 21522 89
imp 265 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
all 21529
imp 21530 89
s 12736
+ 21532 1
= 21533 16777
imp 21534 89
all 21535
imp 21536 89
+ 16782 12736
= 17 21538
imp 21539 89
all 21540
imp 21541 89
imp 21542 89
imp 21537 21543
imp 21544 89
imp 21545 89
imp 19375 21546
imp 21547 89
imp 21548 89
imp 265 21549
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
imp 21554 89
all 21555
imp 21556 89
= 7 490
imp 21558 89
all 21559
imp 21560 89
* 1 490
+ 21562 5
= 621 21563
imp 21564 89
all 21565
imp 21566 89
imp 21567 89
imp 21561 21568
imp 21569 89
imp 21570 284
imp 16769 21571
all 21572
all 21573
imp 21574 89
imp 21545 21575
imp 21576 89
imp 21577 89
all 21578
imp 21579 89
imp 21580 89
all 21581
imp 637 284
imp 16814 21583
all 21584
all 21585
imp 21586 89
imp 19475 21587
imp 21588 89
imp 21589 89
all 21590
imp 21591 89
imp 21592 89
all 21593
imp 21594 89
= 827 796
imp 21596 89
all 21597
imp 21598 89
imp 21599 89
imp 793 21600
imp 21601 89
imp 21602 284
imp 787 21603
all 21604
all 21605
imp 21606 89
imp 783 21607
imp 21608 89
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
all 21613
imp 21614 89
all 21615
all 21616
spec 819 5 4479
spec 21617 1 21618
spec 817 412 21619
spec 21595 2198 21620
* 621 794
s 21622
+ 21623 1
= 21624 16823
imp 21625 89
all 21626
imp 21627 89
+ 16828 21622
= 17 21629
imp 21630 89
all 21631
imp 21632 89
imp 21633 89
imp 21628 21634
imp 21635 89
imp 21636 89
imp 19463 21637
imp 21638 89
imp 21639 89
imp 265 21640
imp 21641 89
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
all 21646
imp 21647 89
imp 16859 1815
all 21649
all 21650
* 628 827
s 21652
+ 21653 1
= 21654 16865
imp 21655 89
all 21656
imp 21657 89
+ 16870 21652
= 17 21659
imp 21660 89
all 21661
imp 21662 89
imp 21663 89
imp 21658 21664
imp 21665 89
imp 21666 89
imp 21651 21667
imp 21668 89
imp 21669 89
imp 265 21670
imp 21671 89
imp 21672 89
all 21673
imp 21674 89
imp 21675 89
all 21676
imp 21677 89
= 127 258
imp 21679 89
all 21680
imp 21681 89
imp 21682 89
imp 256 21683
imp 21684 89
= 285 1382
imp 21686 89
all 21687
imp 21688 89
imp 21689 89
imp 1381 21690
imp 21691 89
imp 19749 21692
imp 16814 21693
all 21694
all 21695
= 127 21629
imp 21697 89
all 21698
imp 21699 89
imp 21700 89
imp 21628 21701
imp 21702 89
imp 21703 89
imp 21696 21704
imp 21705 89
imp 21706 89
imp 21685 21707
imp 21708 89
imp 21709 89
all 21710
imp 21711 89
spec 21676 5 4479
spec 21710 1 4479
= 250 20210
imp 21715 89
all 21716
imp 21717 89
+ 20215 51
= 142 21719
imp 21720 89
all 21721
imp 21722 89
imp 21723 89
imp 21718 21724
imp 21725 89
= 328 893
imp 21727 89
all 21728
imp 21729 89
= 328 1516
imp 21731 89
all 21732
imp 21733 89
* 51 142
s 21735
= 7 21736
imp 21737 89
all 21738
imp 21739 89
* 1 21736
+ 21741 5
= 285 21742
imp 21743 89
all 21744
imp 21745 89
imp 21746 89
imp 21740 21747
imp 21748 89
imp 21749 20206
imp 21734 21750
spec 21573 0 4479
spec 21751 51 21752
spec 356 285 4479
mp 21730 21753 21754
mp 21726 21755 4479
mp 265 4479 21756
= 5 628
imp 21758 89
* 289 285
s 21760
= 950 21761
imp 21762 89
all 21763
imp 21764 89
* 1 21761
+ 21766 948
= 621 21767
imp 21768 89
all 21769
imp 21770 89
imp 21771 89
imp 21765 21772
imp 21773 89
+ 289 1
= 21775 2874
imp 21776 89
all 21777
imp 21778 89
+ 19870 1
= 21780 3283
imp 21781 89
all 21782
imp 21783 89
* 19870 621
s 21785
= 7 21786
imp 21787 89
all 21788
imp 21789 89
* 1 21786
+ 21791 5
= 628 21792
imp 21793 89
all 21794
imp 21795 89
imp 21796 89
imp 21790 21797
imp 21798 89
* 19870 142
s 21800
= 7 21801
imp 21802 89
all 21803
imp 21804 89
* 1 21801
+ 21806 5
= 285 21807
imp 21808 89
all 21809
imp 21810 89
imp 21811 89
imp 21805 21812
imp 21813 89
imp 21799 21814
imp 21784 21815
imp 803 21570
imp 16859 21817
all 21818
spec 21819 6 4479
spec 21816 14726 21820
= 21780 6
imp 21822 89
all 21823
imp 21824 89
imp 13110 21825
spec 190 6 4479
spec 21826 628 21827
mp 1273 21828 4479
mp 21779 21821 21829
* 412 621
s 21831
= 7 21832
imp 21833 89
all 21834
imp 21835 89
* 1 21832
+ 21837 5
= 628 21838
imp 21839 89
all 21840
imp 21841 89
imp 21842 89
imp 21836 21843
imp 21844 89
= 1377 21786
imp 21846 89
all 21847
imp 21848 89
+ 21791 1375
= 628 21850
imp 21851 89
all 21852
imp 21853 89
imp 21854 89
imp 21849 21855
imp 21856 89
imp 21845 21857
imp 13778 21858
* 289 628
s 21860
= 1802 21861
imp 21862 89
all 21863
imp 21864 89
* 1 21861
+ 21866 1800
= 794 21867
imp 21868 89
all 21869
imp 21870 89
imp 21871 89
imp 21865 21872
imp 21873 89
imp 803 21874
imp 2869 21875
all 21876
spec 21877 5 4479
spec 21859 1 21878
mp 1273 21879 4479
all 21819
imp 16902 837
all 21882
all 21883
= 769 3283
imp 21885 89
all 21886
imp 21887 89
imp 728 21845
imp 21888 21889
imp 21884 21890
= 184 3465
imp 21892 89
all 21893
imp 21894 89
* 183 827
s 21896
= 7 21897
imp 21898 89
all 21899
imp 21900 89
* 1 21897
+ 21902 5
= 1374 21903
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
imp 21901 21908
imp 21909 89
imp 21910 803
imp 21895 21911
all 21912
all 21913
imp 21570 803
imp 16859 21915
imp 21914 21916
all 21917
* 183 1374
s 21919
= 7 21920
imp 21921 89
all 21922
imp 21923 89
* 1 21920
+ 21925 5
= 1799 21926
imp 21927 89
all 21928
imp 21929 89
imp 21930 89
imp 21924 21931
imp 21932 89
imp 21933 836
imp 620 21934
all 21935
all 21936
imp 637 836
imp 844 21938
imp 21937 21939
all 21940
all 21941
* 183 1799
s 21943
= 7 21944
imp 21945 89
all 21946
imp 21947 89
* 1 21944
+ 21949 5
= 2299 21950
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
imp 21948 21955
imp 21956 89
= 1374 630
imp 21958 89
all 21959
imp 21960 89
imp 21961 89
imp 627 21962
imp 21963 89
imp 21957 21964
imp 620 21965
all 21966
all 21967
= 794 747
imp 21969 89
all 21970
imp 21971 89
imp 21972 89
imp 745 21973
imp 21974 89
imp 21975 21910
imp 844 21976
imp 21968 21977
all 21978
all 21979
all 21980
* 183 2299
s 21982
= 7 21983
imp 21984 89
all 21985
imp 21986 89
* 1 21983
+ 21988 5
= 2655 21989
imp 21990 89
all 21991
imp 21992 89
imp 21993 89
imp 21987 21994
imp 21995 89
imp 21996 637
imp 620 21997
all 21998
all 21999
imp 851 21933
imp 844 22001
imp 22000 22002
all 22003
all 22004
all 22005
all 22006
= 2728 829
imp 22008 89
all 22009
imp 22010 89
imp 22011 89
imp 826 22012
imp 22013 89
imp 22014 637
imp 620 22015
all 22016
all 22017
= 2299 630
imp 22019 89
all 22020
imp 22021 89
imp 22022 89
imp 627 22023
imp 22024 89
imp 851 22025
imp 844 22026
imp 22018 22027
all 22028
all 22029
all 22030
all 22031
all 22032
spec 860 285 4479
spec 22033 142 22034
spec 22007 127 22035
spec 21981 17 22036
spec 21942 1516 22037
spec 21918 5 22038
spec 21891 1 22039
mp 21881 22040 4479
mp 16769 22041 4479
mp 284 22042 4479
mp 21570 21880 22043
mp 21774 21830 22044
intro 22045
= 25 794
imp 22047 89
all 22048
imp 22049 89
imp 1469 13110
imp 136 22051
spec 225 5 4479
spec 22052 628 22053
spec 21488 628 21489
mp 16769 22055 4479
mp 22050 22054 22056
mp 21759 22057 4479
mp 1273 22046 22058
mp 962 4479 22059
intro 22060
* 17 1374
s 22062
+ 22063 1
s 6
* 22065 142
s 22066
= 22064 22067
imp 22068 89
all 22069
imp 22070 89
* 1 22067
+ 22072 22062
= 285 22073
imp 22074 89
all 22075
imp 22076 89
imp 22077 89
imp 22071 22078
imp 22079 89
subst 1037 5 628 4479 9858
* 16906 142
s 22082
= 1377 22083
imp 22084 89
all 22085
imp 22086 89
* 1 22083
+ 22088 1375
= 285 22089
imp 22090 89
all 22091
imp 22092 89
imp 22093 89
imp 22087 22094
imp 22095 89
* 2874 127
s 22097
= 7 22098
imp 22099 89
all 22100
imp 22101 89
* 1 22098
+ 22103 5
= 142 22104
imp 22105 89
all 22106
imp 22107 89
imp 22108 89
imp 22102 22109
imp 22110 89
= 2873 22098
imp 22112 89
all 22113
imp 22114 89
+ 22103 628
= 142 22116
imp 22117 89
all 22118
imp 22119 89
imp 22120 89
imp 22115 22121
imp 22122 89
* 3283 142
s 22124
= 3282 22125
imp 22126 89
all 22127
imp 22128 89
* 1 22125
+ 22130 794
= 285 22131
imp 22132 89
all 22133
imp 22134 89
imp 22135 89
imp 22129 22136
imp 22137 89
= 7 22125
imp 22139 89
all 22140
imp 22141 89
+ 22130 5
= 285 22143
imp 22144 89
all 22145
imp 22146 89
imp 22147 89
imp 22142 22148
imp 22149 89
imp 22150 9375
imp 22138 22151
* 2748 285
s 22153
= 184 22154
imp 22155 89
all 22156
imp 22157 89
* 1 22154
+ 22159 17
= 621 22160
imp 22161 89
all 22162
imp 22163 89
imp 22164 89
imp 22158 22165
imp 22166 89
= 7 22154
imp 22168 89
all 22169
imp 22170 89
+ 22159 5
= 621 22172
imp 22173 89
all 22174
imp 22175 89
imp 22176 89
imp 22171 22177
imp 22178 89
imp 22179 119
imp 22167 22180
all 22181
= 184 21832
imp 22183 89
all 22184
imp 22185 89
+ 21837 17
= 628 22187
imp 22188 89
all 22189
imp 22190 89
imp 22191 89
imp 22186 22192
imp 22193 89
imp 21845 119
imp 22194 22195
all 22196
all 22197
= 794 571
imp 22199 89
all 22200
imp 22201 89
imp 22202 89
imp 569 22203
imp 22204 89
= 794 721
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
imp 720 22210
imp 22211 89
imp 22212 119
imp 22205 22213
all 22214
all 22215
all 22216
spec 734 127 4479
spec 22217 17 22218
spec 22198 628 22219
spec 22182 621 22220
spec 22152 1 22221
* 2874 285
s 22223
= 2873 22224
imp 22225 89
all 22226
imp 22227 89
* 1 22224
+ 22229 628
= 621 22230
imp 22231 89
all 22232
imp 22233 89
imp 22234 89
imp 22228 22235
imp 22236 89
= 3282 2874
imp 22238 89
all 22239
imp 22240 89
= 3524 3283
imp 22242 89
all 22243
imp 22244 89
* 3283 621
s 22246
= 7 22247
imp 22248 89
all 22249
imp 22250 89
* 1 22247
+ 22252 5
= 628 22253
imp 22254 89
all 22255
imp 22256 89
imp 22257 89
imp 22251 22258
imp 22259 89
imp 22260 22150
imp 22245 22261
spec 21819 628 4479
spec 22262 621 22263
spec 107 1516 4479
mp 22241 22264 22265
mp 22237 22266 4479
mp 22123 22222 22267
= 184 534
imp 22269 89
all 22270
imp 22271 89
* 1 534
+ 22273 17
= 285 22274
imp 22275 89
all 22276
imp 22277 89
imp 22278 89
imp 22272 22279
imp 22280 89
subst 22281 5 628 4479 4479
mp 22111 22268 22282
subst 22096 621 1 22283 4479
subst 22080 628 5 22081 22284
mp 962 4479 22285
intro 22286
mp 21759 22061 22287
intro 22288
dne 22289
intro 22290
intro 22291
gen 22292
gen 22293
mp 19375 4479 22294
mp 21545 22295 4479
intro 22296
mp 21548 21757 22297
intro 22298
mp 21551 21714 22299
intro 22300
mp 21712 21713 22301
intro 22302
intro 22303
mp 21574 4479 4479
intro 22305
intro 22306
mp 21576 4479 22307
intro 22308
dne 22309
mp 21574 22304 22310
intro 22311
mp 21545 4479 4479
intro 22313
intro 22314
mp 21576 4479 22315
intro 22316
dne 22317
mp 21545 22312 22318
intro 22319
mp 21577 22320 4479
mp 21678 4479 22321
intro 22322
gen 22323
mp 21579 4479 22324
intro 22325
dne 22326
mp 21648 4479 22327
intro 22328
gen 22329
mp 21582 21621 22330
intro 22331
dne 22332
intro 22333
mp 783 4479 4479
intro 22335
intro 22336
mp 882 4479 22337
intro 22338
dne 22339
mp 783 22334 22340
intro 22341
mp 880 4479 4479
intro 22343
intro 22344
mp 882 4479 22345
intro 22346
dne 22347
mp 880 22342 22348
intro 22349
mp 883 4479 4479
intro 22351
intro 22352
mp 885 4479 22353
intro 22354
dne 22355
mp 883 22350 22356
intro 22357
mp 885 4479 20156
intro 22359
dne 22360
mp 265 22358 22361
intro 22362
mp 886 22363 4479
mp 21557 4479 22364
intro 22365
gen 22366
mp 888 4479 22367
intro 22368
dne 22369
mp 21531 4479 22370
intro 22371
gen 22372
mp 891 4479 22373
intro 22374
dne 22375
intro 22376
gen 22377
gen 22378
gen 22379
mp 935 21505 22380
intro 22381
* 412 628
s 22383
= 7 22384
imp 22385 89
all 22386
imp 22387 89
* 1 22384
+ 22389 5
= 794 22390
imp 22391 89
all 22392
imp 22393 89
imp 22394 89
imp 22388 22395
imp 22396 89
imp 22397 89
all 22398
imp 836 89
all 22400
imp 22401 89
= 1374 277
imp 22403 89
all 22404
imp 22405 89
imp 22406 89
imp 275 22407
imp 22408 89
imp 22409 89
all 22410
imp 22411 89
all 22412
spec 449 621 4479
spec 22413 285 22414
spec 22402 5 22415
= 184 22384
imp 22417 89
all 22418
imp 22419 89
+ 22389 17
= 794 22421
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
imp 22420 22426
imp 22427 89
* 322 794
s 22429
= 7 22430
imp 22431 89
all 22432
imp 22433 89
* 1 22430
+ 22435 5
= 827 22436
imp 22437 89
all 22438
imp 22439 89
imp 22440 89
imp 22434 22441
imp 22442 89
* 322 621
s 22444
= 184 22445
imp 22446 89
all 22447
imp 22448 89
* 1 22445
+ 22450 17
= 628 22451
imp 22452 89
all 22453
imp 22454 89
imp 22455 89
imp 22449 22456
imp 22457 89
= 7 22445
imp 22459 89
all 22460
imp 22461 89
+ 22450 5
= 628 22463
imp 22464 89
all 22465
imp 22466 89
imp 22467 89
imp 22462 22468
imp 22469 89
imp 22470 119
imp 22458 22471
* 667 628
s 22473
= 184 22474
imp 22475 89
all 22476
imp 22477 89
* 1 22474
+ 22479 17
= 794 22480
imp 22481 89
all 22482
imp 22483 89
imp 22484 89
imp 22478 22485
imp 22486 89
= 7 22474
imp 22488 89
all 22489
imp 22490 89
+ 22479 5
= 794 22492
imp 22493 89
all 22494
imp 22495 89
imp 22496 89
imp 22491 22497
imp 22498 89
imp 22499 119
imp 22487 22500
all 22501
* 412 794
s 22503
= 184 22504
imp 22505 89
all 22506
imp 22507 89
* 1 22504
+ 22509 17
= 827 22510
imp 22511 89
all 22512
imp 22513 89
imp 22514 89
imp 22508 22515
imp 22516 89
= 7 22504
imp 22518 89
all 22519
imp 22520 89
+ 22509 5
= 827 22522
imp 22523 89
all 22524
imp 22525 89
imp 22526 89
imp 22521 22527
imp 22528 89
imp 22529 119
imp 22517 22530
all 22531
all 22532
= 1374 571
imp 22534 89
all 22535
imp 22536 89
imp 22537 89
imp 569 22538
imp 22539 89
= 1374 721
imp 22541 89
all 22542
imp 22543 89
imp 22544 89
imp 720 22545
imp 22546 89
imp 22547 119
imp 22540 22548
all 22549
all 22550
all 22551
spec 734 285 4479
spec 22552 142 22553
spec 22533 17 22554
spec 22502 1 22555
spec 22472 5 22556
= 769 142
imp 22558 89
all 22559
imp 22560 89
= 323 285
imp 22562 89
all 22563
imp 22564 89
imp 22443 22470
imp 22565 22566
imp 787 21911
all 22568
spec 22569 17 4479
spec 22567 1 22570
mp 22561 22571 4479
mp 22397 22572 4479
mp 19869 22557 22573
mp 20044 22574 4479
subst 22443 1 5 22575 4479
mp 22428 4479 22576
intro 22577
gen 22578
mp 22399 22416 22579
intro 22580
dne 22581
intro 22582
intro 22583
intro 22584
gen 22585
gen 22586
gen 22587
gen 22588
gen 22589
gen 22590
gen 22591
mp 861 22382 22592
intro 22593
imp 477 397
imp 361 22595
all 22596
+ 285 17
+ 22598 1
= 22599 5
imp 22600 89
all 22601
imp 22602 89
imp 22603 89
imp 22597 22604
imp 22605 89
imp 22606 89
imp 361 22607
imp 22608 89
imp 22609 89
all 22610
+ 7830 1
= 22612 5
imp 22613 89
all 22614
imp 22615 89
imp 22616 89
imp 400 22617
imp 22618 89
imp 22619 89
imp 361 22620
imp 22621 89
imp 22622 89
all 22623
imp 22624 89
spec 410 128 4479
spec 22625 5 22626
imp 836 284
imp 947 22628
all 22629
all 22630
imp 22631 89
imp 1348 22632
imp 22633 89
imp 22634 89
all 22635
imp 22636 89
imp 22637 89
all 22638
imp 22639 89
imp 803 754
imp 787 22641
all 22642
all 22643
imp 22644 89
all 22645
imp 15973 397
imp 361 22647
all 22648
imp 836 754
imp 947 22650
all 22651
all 22652
imp 22653 89
all 22654
imp 22655 89
imp 18758 22656
imp 22649 22657
imp 361 22658
imp 21910 754
imp 620 22660
all 22661
all 22662
imp 22663 89
all 22664
imp 22665 89
imp 16092 22666
imp 400 22667
imp 361 22668
all 22669
= 1799 630
imp 22671 89
all 22672
imp 22673 89
imp 22674 89
imp 627 22675
imp 22676 89
imp 22677 754
imp 620 22678
all 22679
all 22680
imp 22681 89
all 22682
imp 22683 89
imp 19915 22684
imp 400 22685
imp 361 22686
all 22687
all 22688
spec 767 142 4479
spec 22689 127 22690
spec 22670 17 22691
spec 22659 1 22692
mp 361 22693 4479
mp 22597 22694 4479
= 1367 22598
imp 22696 89
all 22697
imp 22698 89
= 1792 7830
imp 22700 89
all 22701
imp 22702 89
imp 22616 18758
imp 22703 22704
imp 123 16092
imp 16056 22706
all 22707
spec 140 142 4479
spec 22708 15096 22709
spec 22705 1 22710
= 15096 15096
spec 22697 5 4479
refl 15096
law 22714
mp 22712 22713 22715
intro 22716
mp 22699 22711 22717
mp 22603 22718 4479
mp 15324 22695 22719
imp 21910 284
imp 1273 22721
all 22722
all 22723
imp 22724 89
imp 3394 22725
imp 22726 89
imp 22727 89
all 22728
imp 22729 89
imp 22730 89
all 22731
imp 22732 89
* 667 127
s 22734
= 323 22735
imp 22736 89
all 22737
imp 22738 89
* 1 22735
+ 22740 142
= 5 22741
imp 22742 89
all 22743
imp 22744 89
imp 22745 89
imp 22739 22746
imp 22747 89
= 142 21563
imp 22749 89
all 22750
imp 22751 89
imp 22752 89
imp 21561 22753
imp 22754 89
= 127 21563
imp 22756 89
all 22757
imp 22758 89
imp 22759 89
imp 21561 22760
imp 22761 89
imp 22755 22762
imp 947 22763
all 22764
all 22765
imp 22766 89
imp 22748 22767
imp 22768 89
imp 22769 89
all 22770
imp 15973 525
imp 361 22772
all 22773
imp 18762 606
imp 361 22775
all 22776
* 893 142
s 22778
= 184 22779
imp 22780 89
all 22781
imp 22782 89
* 1 22779
+ 22784 17
= 5 22785
imp 22786 89
all 22787
imp 22788 89
imp 22789 89
imp 22783 22790
imp 22791 89
= 285 630
imp 22793 89
all 22794
imp 22795 89
imp 22796 89
imp 627 22797
imp 22798 89
imp 22799 644
imp 1273 22800
all 22801
all 22802
imp 22803 89
imp 22792 22804
imp 22805 89
imp 22806 89
all 22807
imp 22808 89
imp 393 22809
imp 22777 22810
imp 602 22811
imp 393 481
imp 361 22813
all 22814
= 5 20037
imp 22816 89
all 22817
imp 22818 89
imp 22819 89
imp 20036 22820
imp 22821 89
= 621 796
imp 22823 89
all 22824
imp 22825 89
imp 22826 89
imp 793 22827
imp 22828 89
= 127 796
imp 22830 89
all 22831
imp 22832 89
imp 22833 89
imp 793 22834
imp 22835 89
imp 22829 22836
imp 620 22837
all 22838
all 22839
imp 22840 89
imp 22822 22841
imp 22842 89
imp 22843 89
all 22844
imp 22845 89
imp 477 22846
imp 22815 22847
imp 473 22848
all 22849
spec 660 1 4479
spec 659 5 22851
spec 22850 127 22852
spec 22812 17 22853
mp 332 22854 4479
mp 22774 22855 4479
= 22612 17
imp 22857 89
all 22858
imp 22859 89
= 128 7830
imp 22861 89
all 22862
imp 22863 89
+ 628 142
= 143 22865
imp 22866 89
all 22867
imp 22868 89
+ 22865 1
= 22870 5
imp 22871 89
all 22872
imp 22873 89
imp 22874 739
imp 22869 22875
imp 123 15324
imp 15253 22877
all 22878
spec 140 17 4479
spec 22879 22598 22880
spec 22876 5 22881
+ 17 285
= 22883 22598
spec 22862 285 4479
spec 14753 285 14754
mp 22884 22885 22886
intro 22887
mp 22864 22882 22888
mp 22860 22889 4479
mp 132 22856 22890
imp 21933 284
imp 1512 22892
all 22893
all 22894
imp 22895 89
imp 9075 22896
imp 22897 89
imp 22898 89
all 22899
imp 22900 89
imp 22901 89
all 22902
imp 22903 89
spec 22902 1 4479
imp 836 22762
imp 947 22906
all 22907
all 22908
imp 22909 89
imp 22748 22910
imp 22911 89
spec 22728 17 4479
mp 22748 4479 4479
= 285 21838
imp 22915 89
all 22916
imp 22917 89
imp 22918 89
imp 21836 22919
imp 22920 89
= 142 21838
imp 22922 89
all 22923
imp 22924 89
imp 22925 89
imp 21836 22926
imp 22927 89
imp 22921 22928
imp 13758 22929
= 285 796
imp 22931 89
all 22932
imp 22933 89
imp 22934 89
imp 793 22935
imp 22936 89
imp 22829 22937
imp 1512 22938
all 22939
spec 22940 5 4479
spec 22930 1 22941
mp 947 22942 4479
* 412 827
s 22944
= 7 22945
imp 22946 89
all 22947
imp 22948 89
* 1 22945
+ 22950 5
= 1374 22951
imp 22952 89
all 22953
imp 22954 89
imp 22955 89
imp 22949 22956
imp 22957 89
imp 22958 22921
imp 13758 22959
imp 21933 22829
imp 1512 22961
all 22962
spec 22963 5 4479
spec 22960 1 22964
mp 947 22965 4479
mp 836 22966 4479
mp 22755 22943 22967
intro 22968
intro 22969
gen 22970
gen 22971
mp 22909 22914 22972
intro 22973
mp 22912 22913 22974
intro 22975
mp 22730 22905 22976
intro 22977
intro 22978
mp 22766 4479 4479
intro 22980
intro 22981
mp 22768 4479 22982
intro 22983
dne 22984
mp 22766 22979 22985
intro 22986
intro 22914
intro 22988
mp 22768 4479 22989
intro 22990
dne 22991
mp 22748 22987 22992
intro 22993
mp 22769 22994 4479
mp 22904 4479 22995
intro 22996
gen 22997
mp 22771 22891 22998
intro 22999
dne 23000
mp 22733 4479 23001
intro 23002
gen 23003
mp 22646 22720 23004
intro 23005
dne 23006
intro 23007
mp 22603 4479 4479
intro 23009
intro 23010
mp 22605 4479 23011
intro 23012
dne 23013
mp 22603 23008 23014
intro 23015
mp 22597 4479 4479
intro 23017
intro 23018
mp 22605 4479 23019
intro 23020
dne 23021
mp 22597 23016 23022
intro 23023
mp 22606 4479 4479
intro 23025
intro 23026
mp 22608 4479 23027
intro 23028
dne 23029
mp 22606 23024 23030
intro 23031
mp 361 4479 4479
intro 23033
intro 23034
mp 22608 4479 23035
intro 23036
dne 23037
mp 361 23032 23038
intro 23039
mp 22609 23040 4479
mp 22640 4479 23041
intro 23042
gen 23043
mp 22611 22627 23044
intro 23045
dne 23046
gen 23047
gen 23048
gen 23049
gen 23050
mp 820 22594 23051
intro 23052
imp 803 22762
imp 2132 23054
all 23055
all 23056
imp 23057 89
all 23058
imp 23059 89
imp 393 23060
all 23061
spec 23061 5 4479
mp 12975 23063 13001
intro 23064
= 184 322
imp 23066 89
all 23067
imp 23068 89
imp 23069 23054
all 23070
all 23071
imp 23072 89
all 23073
imp 23074 89
imp 532 23075
imp 23061 23076
all 23077
= 2 17
imp 23079 89
all 23080
imp 23081 89
imp 269 755
all 23083
all 23084
imp 23085 89
all 23086
imp 23087 89
imp 23082 23088
ind 23061
= 0 277
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
imp 275 23095
imp 23096 89
imp 21570 23097
imp 269 23098
all 23099
all 23100
spec 23086 0 4479
= 184 17
imp 23103 89
all 23104
imp 23105 89
spec 196 5 4479
= 769 0
imp 23108 89
all 23109
imp 23110 89
imp 112 13110
imp 23111 23112
spec 19924 0 19925
spec 23113 5 23114
mp 269 23115 4479
spec 112 5 4479
mp 23082 23116 23117
mp 23106 23107 23118
intro 23119
dne 23120
intro 23121
intro 23122
gen 23123
gen 23124
mp 23101 23102 23125
intro 23126
intro 23127
mp 23089 23090 23128
mp 393 4479 4479
= 184 667
imp 23131 89
all 23132
imp 23133 89
imp 836 644
imp 23134 23135
all 23136
all 23137
imp 23138 89
all 23139
imp 23140 89
imp 21845 89
all 23142
imp 803 89
all 23144
imp 23145 89
= 827 277
imp 23147 89
all 23148
imp 23149 89
imp 23150 89
imp 275 23151
imp 23152 89
imp 23153 89
all 23154
imp 23155 89
all 23156
spec 449 285 4479
spec 23157 142 23158
spec 23146 5 23159
imp 21910 22836
imp 897 23161
all 23162
all 23163
imp 23164 89
all 23165
imp 23166 89
* 322 285
s 23168
= 184 23169
imp 23170 89
all 23171
imp 23172 89
* 1 23169
+ 23174 17
= 5 23175
imp 23176 89
all 23177
imp 23178 89
imp 23179 89
imp 23173 23180
imp 23181 89
imp 22937 22836
imp 787 23183
all 23184
all 23185
imp 23186 89
imp 23182 23187
imp 23188 89
imp 23189 89
all 23190
imp 15973 2183
imp 361 23192
all 23193
* 667 621
s 23195
= 184 23196
imp 23197 89
all 23198
imp 23199 89
* 1 23196
+ 23201 17
= 5 23202
imp 23203 89
all 23204
imp 23205 89
imp 23206 89
imp 23200 23207
imp 23208 89
= 621 829
imp 23210 89
all 23211
imp 23212 89
imp 23213 89
imp 826 23214
imp 23215 89
= 127 829
imp 23217 89
all 23218
imp 23219 89
imp 23220 89
imp 826 23221
imp 23222 89
imp 23216 23223
imp 947 23224
all 23225
all 23226
imp 23227 89
imp 23209 23228
imp 23229 89
imp 23230 89
all 23231
imp 23232 89
imp 15973 23233
imp 23194 23234
imp 2905 23235
imp 393 2561
imp 361 23237
all 23238
= 5 22421
imp 23240 89
all 23241
imp 23242 89
imp 23243 89
imp 22420 23244
imp 23245 89
= 628 21903
imp 23247 89
all 23248
imp 23249 89
imp 23250 89
imp 21901 23251
imp 23252 89
= 127 21903
imp 23254 89
all 23255
imp 23256 89
imp 23257 89
imp 21901 23258
imp 23259 89
imp 23253 23260
imp 620 23261
all 23262
all 23263
imp 23264 89
imp 23246 23265
imp 23266 89
imp 23267 89
all 23268
imp 23269 89
imp 18762 23270
imp 23239 23271
imp 3315 23272
all 23273
= 794 630
imp 23275 89
all 23276
imp 23277 89
imp 23278 89
imp 627 23279
imp 23280 89
imp 23281 644
imp 620 23282
all 23283
all 23284
imp 23285 89
imp 616 23286
imp 23287 89
imp 23288 89
all 23289
imp 23290 89
imp 393 23291
imp 609 23292
imp 602 23293
all 23294
all 23295
spec 660 5 4479
spec 23296 127 23297
spec 23274 17 23298
spec 23236 1 23299
mp 473 23300 4479
= 8 628
imp 23302 89
all 23303
imp 23304 89
imp 23305 2183
imp 361 23306
spec 23307 1 4479
mp 361 23308 4479
= 143 621
imp 23310 89
all 23311
imp 23312 89
imp 15324 123
imp 13081 23314
spec 140 1 4479
spec 139 127 23316
spec 23315 285 23317
mp 477 23318 4479
mp 23313 23319 4479
mp 18762 23309 23320
intro 23321
intro 23322
gen 23323
mp 484 23301 23324
= 2293 142
imp 23326 89
all 23327
imp 23328 89
imp 19915 123
imp 22050 23330
spec 139 621 23316
spec 23331 127 23332
* 322 628
s 23334
= 7 23335
imp 23336 89
all 23337
imp 23338 89
* 1 23335
+ 23340 5
= 794 23341
imp 23342 89
all 23343
imp 23344 89
imp 23345 89
imp 23339 23346
imp 23347 89
= 8 794
imp 23349 89
all 23350
imp 23351 89
imp 23348 23352
= 8 827
imp 23354 89
all 23355
imp 23356 89
imp 836 23357
all 23358
= 8 1374
imp 23360 89
all 23361
imp 23362 89
imp 22409 23363
all 23364
all 23365
spec 665 621 4479
spec 23366 285 23367
spec 23359 17 23368
spec 23353 1 23369
mp 21845 23370 4479
mp 23305 23333 23371
mp 23329 23372 4479
mp 477 23325 23373
imp 21933 23223
imp 17835 23375
all 23376
all 23377
imp 23378 89
all 23379
imp 23380 89
spec 23379 1 4479
= 5 285
imp 23383 89
= 769 628
imp 23385 89
all 23386
imp 23387 89
= 621 22522
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
imp 22521 23393
imp 23394 89
= 142 22522
imp 23396 89
all 23397
imp 23398 89
imp 23399 89
imp 22521 23400
imp 23401 89
imp 23395 23402
imp 23388 23403
= 285 21903
imp 23405 89
all 23406
imp 23407 89
imp 23408 89
imp 21901 23409
imp 23410 89
imp 23253 23411
imp 1273 23412
all 23413
spec 23414 5 4479
spec 23404 1 23415
mp 787 23416 4479
* 412 1374
s 23418
= 7 23419
imp 23420 89
all 23421
imp 23422 89
* 1 23419
+ 23424 5
= 1799 23425
imp 23426 89
all 23427
imp 23428 89
imp 23429 89
imp 23423 23430
imp 23431 89
imp 23432 23395
imp 23388 23433
imp 21957 23253
imp 1273 23435
all 23436
spec 23437 5 4479
spec 23434 1 23438
mp 787 23439 4479
mp 21910 23440 4479
mp 22937 23417 23441
intro 23442
spec 22052 285 22053
spec 21488 285 21489
mp 897 23445 4479
mp 13086 23444 23446
mp 23384 23447 4479
mp 787 23443 23448
mp 22836 4479 23449
intro 23450
* 6 794
s 23452
= 184 23453
imp 23454 89
all 23455
imp 23456 89
* 1 23453
+ 23458 17
= 142 23459
imp 23460 89
all 23461
imp 23462 89
imp 23463 89
imp 23457 23464
imp 23465 89
subst 1037 5 285 4479 9858
* 893 827
s 23468
= 7 23469
imp 23470 89
all 23471
imp 23472 89
* 1 23469
+ 23474 5
= 1374 23475
imp 23476 89
all 23477
imp 23478 89
imp 23479 89
imp 23473 23480
imp 23481 89
* 1516 794
s 23483
= 7 23484
imp 23485 89
all 23486
imp 23487 89
* 1 23484
+ 23489 5
= 142 23490
imp 23491 89
all 23492
imp 23493 89
imp 23494 89
imp 23488 23495
imp 23496 89
= 323 23469
imp 23498 89
all 23499
imp 23500 89
+ 23474 142
= 1374 23502
imp 23503 89
all 23504
imp 23505 89
imp 23506 89
imp 23501 23507
imp 23508 89
* 1516 1374
s 23510
= 3382 23511
imp 23512 89
all 23513
imp 23514 89
* 1 23511
+ 23516 285
= 1799 23517
imp 23518 89
all 23519
imp 23520 89
imp 23521 89
imp 23515 23522
imp 23523 89
= 7 23511
imp 23525 89
all 23526
imp 23527 89
+ 23516 5
= 1799 23529
imp 23530 89
all 23531
imp 23532 89
imp 23533 89
imp 23528 23534
imp 23535 89
imp 23536 15345
imp 23524 23537
* 2874 1799
s 23539
= 184 23540
imp 23541 89
all 23542
imp 23543 89
* 1 23540
+ 23545 17
= 2299 23546
imp 23547 89
all 23548
imp 23549 89
imp 23550 89
imp 23544 23551
imp 23552 89
= 7 23540
imp 23554 89
all 23555
imp 23556 89
+ 23545 5
= 2299 23558
imp 23559 89
all 23560
imp 23561 89
imp 23562 89
imp 23557 23563
imp 23564 89
imp 23565 119
imp 23553 23566
all 23567
* 412 2299
s 23569
= 184 23570
imp 23571 89
all 23572
imp 23573 89
* 1 23570
+ 23575 17
= 2655 23576
imp 23577 89
all 23578
imp 23579 89
imp 23580 89
imp 23574 23581
imp 23582 89
= 7 23570
imp 23584 89
all 23585
imp 23586 89
+ 23575 5
= 2655 23588
imp 23589 89
all 23590
imp 23591 89
imp 23592 89
imp 23587 23593
imp 23594 89
imp 23595 119
imp 23583 23596
all 23597
all 23598
= 2728 571
imp 23600 89
all 23601
imp 23602 89
imp 23603 89
imp 569 23604
imp 23605 89
= 2728 721
imp 23607 89
all 23608
imp 23609 89
imp 23610 89
imp 720 23611
imp 23612 89
imp 23613 119
imp 23606 23614
all 23615
all 23616
all 23617
spec 734 827 4479
spec 23618 794 23619
spec 23599 285 23620
spec 23568 127 23621
spec 23538 1 23622
mp 23509 23623 4479
mp 23482 23624 4479
subst 23497 127 1 23625 4479
intro 23626
* 6 1374
s 23628
= 184 23629
imp 23630 89
all 23631
imp 23632 89
* 1 23629
+ 23634 17
= 1799 23635
imp 23636 89
all 23637
imp 23638 89
imp 23639 89
imp 23633 23640
imp 23641 89
refl 285
law 23643
subst 2562 285 5 23467 23644
subst 23642 5 285 23645 4479
mp 23482 23627 23646
subst 23466 285 5 23467 23647
mp 22836 4479 23648
intro 23649
mp 23384 23451 23650
intro 23651
dne 23652
intro 23653
intro 23654
gen 23655
gen 23656
mp 23164 23382 23657
intro 23658
intro 23659
mp 23186 4479 4479
intro 23661
intro 23662
mp 23188 4479 23663
intro 23664
dne 23665
mp 23186 23660 23666
intro 23667
mp 23182 4479 4479
intro 23669
intro 23670
mp 23188 4479 23671
intro 23672
dne 23673
mp 23182 23668 23674
intro 23675
mp 23189 23676 4479
mp 23381 4479 23677
intro 23678
gen 23679
mp 23191 23374 23680
intro 23681
dne 23682
mp 23167 4479 23683
intro 23684
gen 23685
mp 23143 23160 23686
intro 23687
dne 23688
mp 23141 4479 23689
intro 23690
gen 23691
mp 23059 23130 23692
intro 23693
dne 23694
intro 23695
= 25 183
imp 23697 89
all 23698
imp 23699 89
imp 201 123
imp 23700 23701
spec 139 208 23316
spec 23702 17 23703
spec 117 1 4479
mp 117 23704 23705
mp 532 23706 4479
mp 393 23696 23707
intro 23708
intro 23709
gen 23710
mp 23078 23129 23711
mp 23062 23065 23712
intro 23713
intro 23714
intro 23715
gen 23716
gen 23717
gen 23718
gen 23719
mp 768 23053 23720
intro 23721
+ 579 5
= 23723 285
imp 23724 89
all 23725
imp 23726 89
imp 23727 89
imp 720 23728
imp 23729 89
+ 579 17
= 23731 285
imp 23732 89
all 23733
imp 23734 89
imp 23735 89
imp 569 23736
imp 23737 89
= 769 23169
imp 23739 89
all 23740
imp 23741 89
* 23169 1
+ 23743 127
= 23744 621
imp 23745 89
all 23746
imp 23747 89
imp 23748 89
imp 23742 23749
imp 23750 89
= 7 23169
imp 23752 89
all 23753
imp 23754 89
+ 23743 5
= 23756 621
imp 23757 89
all 23758
imp 23759 89
imp 23760 89
imp 23755 23761
imp 23762 89
imp 23763 1468
imp 23751 23764
* 23196 1
+ 23766 17
= 23767 628
imp 23768 89
all 23769
imp 23770 89
imp 23771 89
imp 23200 23772
imp 23773 89
= 7 23196
imp 23775 89
all 23776
imp 23777 89
+ 23766 5
= 23779 628
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
imp 23778 23784
imp 23785 89
imp 23786 119
imp 23774 23787
all 23788
= 691 794
imp 23790 89
all 23791
imp 23792 89
imp 23793 89
imp 690 23794
imp 23795 89
= 418 794
imp 23797 89
all 23798
imp 23799 89
imp 23800 89
imp 416 23801
imp 23802 89
imp 23803 119
imp 23796 23804
all 23805
all 23806
spec 710 142 4479
spec 23807 270 23808
spec 23789 5 23809
spec 23765 1 23810
+ 23174 5
= 621 23812
imp 23813 89
all 23814
imp 23815 89
imp 23816 89
imp 23755 23817
imp 23818 89
imp 23819 23763
* 623 1
+ 23821 5
= 23822 628
imp 23823 89
all 23824
imp 23825 89
imp 23826 89
imp 627 23827
imp 23828 89
imp 637 23829
all 23830
= 794 277
imp 23832 89
all 23833
imp 23834 89
imp 23835 89
imp 275 23836
imp 23837 89
= 432 794
imp 23839 89
all 23840
imp 23841 89
imp 23842 89
imp 275 23843
imp 23844 89
imp 23838 23845
all 23846
all 23847
spec 715 142 4479
spec 23848 127 23849
spec 23831 17 23850
spec 23820 5 23851
mp 578 23852 4479
mp 23738 23811 23853
spec 23820 1 23851
mp 728 23855 4479
mp 23730 23854 23856
intro 23857
intro 23858
gen 23859
gen 23860
gen 23861
gen 23862
gen 23863
mp 735 23722 23864
intro 23865
mp 275 4479 4479
intro 23867
intro 23868
mp 283 4479 23869
intro 23870
dne 23871
mp 275 4479 23872
mp 281 4479 4479
intro 23874
intro 23875
mp 283 4479 23876
intro 23877
dne 23878
spec 23733 1 4479
* 537 5
+ 23881 17
= 23882 1
subst 4615 142 277 4479 7315
= 23882 42
= 579 570
spec 66 271 4479
spec 23886 1 23887
refl 432
law 23889
subst 23885 431 276 23888 23890
subst 23883 277 142 23884 23891
mp 433 23880 23892
intro 23893
mp 23735 4479 23894
intro 23895
gen 23896
mp 280 23879 23897
intro 23898
dne 23899
mp 436 23873 23900
intro 23901
intro 23902
gen 23903
gen 23904
gen 23905
gen 23906
mp 716 23866 23907
intro 23908
imp 677 89
all 23910
+ 672 17
= 673 23912
= 14350 14752
imp 23914 18626
spec 18881 17 18882
spec 23915 672 23916
+ 19726 142
= 23918 1
* 667 1
+ 23920 127
+ 19726 127
= 23921 23922
imp 393 1468
imp 136 23924
spec 229 5 4479
spec 23925 1 23926
= 769 667
imp 23928 89
all 23929
imp 23930 89
= 323 893
imp 23932 89
all 23933
imp 23934 89
+ 967 127
= 23936 621
+ 23920 142
= 23938 621
imp 23939 219
imp 23937 23940
imp 23935 23941
= 3382 1516
imp 23943 89
all 23944
imp 23945 89
+ 1277 142
= 23947 628
* 893 1
+ 23949 285
= 23950 628
imp 23951 219
imp 23948 23952
imp 23946 23953
all 23954
= 9063 2874
imp 23956 89
all 23957
imp 23958 89
+ 1517 285
= 23960 794
* 1516 1
+ 23962 17
= 23963 794
imp 23964 219
imp 23961 23965
imp 23959 23966
all 23967
all 23968
= 323 3283
imp 23970 89
all 23971
imp 23972 89
+ 2875 127
= 23974 827
* 2874 1
+ 23976 17
= 23977 827
imp 23978 219
imp 23975 23979
imp 23973 23980
all 23981
all 23982
all 23983
all 18812
spec 685 285 4479
spec 23985 142 23986
spec 23984 17 23987
spec 23969 127 23988
spec 23955 1 23989
spec 23942 5 23990
mp 23931 23991 4479
mp 677 23992 4479
mp 674 23993 4479
mp 123 23927 23994
= 3382 893
imp 23996 89
all 23997
imp 23998 89
= 23918 621
= 23921 621
imp 24001 393
imp 24000 24002
imp 23999 24003
= 9063 1516
imp 24005 89
all 24006
imp 24007 89
+ 1277 285
= 24009 628
+ 23949 142
= 24011 628
imp 24012 219
imp 24010 24013
imp 24008 24014
all 24015
= 2873 2874
imp 24017 89
all 24018
imp 24019 89
+ 1517 621
= 24021 794
imp 24022 23965
imp 24020 24023
all 24024
all 24025
spec 23984 127 23987
spec 24026 17 24027
spec 24016 5 24028
spec 24004 1 24029
mp 671 24030 4479
mp 674 24031 4479
mp 677 24032 4479
mp 219 23995 24033
subst 1037 5 1 24034 9858
subst 9378 1 5 24035 9455
refl 23912
law 24037
subst 23923 5 1 24036 24038
= 1 23936
refl 676
law 24041
subst 24040 676 285 4479 24042
subst 9878 676 23912 24039 24043
subst 23919 285 23912 24044 4479
mp 23913 23917 24045
mp 18619 4479 24046
intro 24047
gen 24048
mp 23911 4479 24049
intro 24050
dne 24051
mp 37 4479 24052
intro 24053
gen 24054
mp 694 4479 24055
intro 24056
dne 24057
intro 24058
mp 702 4479 4479
intro 24060
intro 24061
mp 704 4479 24062
intro 24063
dne 24064
mp 702 24059 24065
intro 24066
mp 416 4479 4479
intro 24068
intro 24069
mp 704 4479 24070
intro 24071
dne 24072
mp 416 24067 24073
intro 24074
mp 705 24075 4479
intro 24076
mp 695 4479 4479
intro 24078
intro 24079
mp 697 4479 24080
intro 24081
dne 24082
mp 695 24077 24083
intro 24084
intro 20451
intro 24086
mp 697 4479 24087
intro 24088
dne 24089
mp 690 24085 24090
intro 24091
mp 698 24092 4479
intro 24093
intro 24094
gen 24095
gen 24096
gen 24097
gen 24098
mp 711 23909 24099
intro 24100
s 23918
+ 24102 1
= 24103 23918
imp 24104 89
all 24105
imp 24106 89
spec 196 673 4479
+ 23936 1
= 24109 23918
imp 24110 89
all 24111
imp 24112 89
= 24103 23936
imp 24114 89
all 24115
imp 24116 89
+ 20082 285
s 24118
+ 24119 1
* 893 17
+ 24121 142
= 24120 24122
imp 24123 89
all 24124
imp 24125 89
+ 24122 1
= 24127 5
imp 24128 89
all 24129
imp 24130 89
= 24120 5
imp 24132 89
all 24133
imp 24134 89
imp 24131 24135
imp 24126 24136
* 1516 142
+ 24138 621
s 24139
+ 24140 1
= 24141 17
imp 24142 89
all 24143
imp 24144 89
= 24141 5
imp 24146 89
all 24147
imp 24148 89
imp 123 24149
imp 24145 24150
all 24151
s 673
spec 140 24153 4479
spec 24152 676 24154
spec 24137 673 24155
+ 19726 667
+ 24157 1
= 24158 23936
imp 24159 89
all 24160
imp 24161 89
= 24103 24157
imp 24163 89
all 24164
imp 24165 89
+ 20082 893
= 24120 24167
imp 24168 89
all 24169
imp 24170 89
+ 24167 1
= 24172 5
imp 24173 89
all 24174
imp 24175 89
imp 24176 24135
imp 24171 24177
+ 672 322
spec 24152 24179 24154
spec 24178 676 24180
+ 19726 322
+ 24182 1
= 24183 24157
imp 24184 89
all 24185
imp 24186 89
= 24103 24182
imp 24188 89
all 24189
imp 24190 89
+ 20082 667
= 24120 24192
imp 24193 89
all 24194
imp 24195 89
+ 24192 1
= 24197 5
imp 24198 89
all 24199
imp 24200 89
imp 24201 24135
imp 24196 24202
+ 672 412
spec 24152 24204 24154
spec 24203 24179 24205
= 24153 24204
= 24102 1
imp 24208 24135
spec 125 24153 4479
spec 24209 24204 24210
= 1 24182
addS 672 127
law 24213
refl 24204
law 24215
subst 24212 24204 24153 24214 24216
mp 24207 24211 24217
mp 24191 24206 24218
+ 19726 1
= 24220 19726
imp 24221 89
all 24222
imp 24223 89
+ 20082 1
= 24225 20082
imp 24226 89
all 24227
imp 24228 89
+ 20082 5
= 24197 24230
imp 24231 89
all 24232
imp 24233 89
imp 18942 24234
imp 24229 24235
+ 24138 1
= 24237 24138
imp 24238 89
all 24239
imp 24240 89
+ 24138 17
+ 24242 1
+ 24138 5
= 24243 24244
imp 24245 89
all 24246
imp 24247 89
imp 123 24248
imp 24241 24249
all 24250
+ 22223 1
= 24252 127
imp 24253 89
all 24254
imp 24255 89
+ 22223 17
+ 24257 1
= 24258 150
imp 24259 89
all 24260
imp 24261 89
imp 123 24262
imp 24256 24263
all 24264
all 24265
spec 159 672 4479
spec 24266 672 24267
spec 24251 412 24268
spec 24236 322 24269
spec 107 672 4479
mp 24224 24270 24271
mp 671 24272 4479
mp 24187 24219 24273
mp 24166 24181 24274
+ 967 1
= 24276 23936
imp 24277 89
all 24278
imp 24279 89
= 24158 967
imp 24281 89
all 24282
imp 24283 89
= 24172 24121
imp 24285 89
all 24286
imp 24287 89
+ 24121 1
= 24289 5
imp 24290 89
all 24291
imp 24292 89
imp 24293 24176
imp 24288 24294
+ 24138 1516
+ 24296 1
= 24297 17
imp 24298 89
all 24299
imp 24300 89
= 24297 5
imp 24302 89
all 24303
imp 24304 89
imp 123 24305
imp 24301 24306
all 24307
spec 140 24179 4479
spec 24308 675 24309
spec 24295 676 24310
* 667 183
+ 24312 1
= 24313 967
imp 24314 89
all 24315
imp 24316 89
= 24158 24312
imp 24318 89
all 24319
imp 24320 89
* 893 412
= 24172 24322
imp 24323 89
all 24324
imp 24325 89
+ 24322 1
= 24327 5
imp 24328 89
all 24329
imp 24330 89
imp 24331 24176
imp 24326 24332
* 322 6
spec 24308 24334 24309
spec 24333 675 24335
= 24179 24334
= 24157 1
imp 24338 24176
spec 125 24179 4479
spec 24339 24334 24340
= 1 24312
mulS 322 5
law 24343
refl 24334
law 24345
subst 24342 24334 24179 24344 24346
mp 24337 24341 24347
mp 24321 24336 24348
= 24327 1277
imp 24350 89
all 24351
imp 24352 89
imp 13110 24353
imp 20081 24354
= 2873 1516
imp 24356 89
all 24357
imp 24358 89
* 1516 17
+ 24360 1
= 24361 1517
imp 24362 89
all 24363
imp 24364 89
imp 123 24365
imp 24359 24366
all 24367
= 3282 127
imp 24369 89
all 24370
imp 24371 89
* 2874 17
+ 24373 1
= 24374 163
imp 24375 89
all 24376
imp 24377 89
imp 123 24378
imp 24372 24379
all 24380
all 24381
spec 172 322 4479
spec 24382 322 24383
spec 24368 6 24384
spec 24355 1 24385
mp 20077 24386 20115
mp 201 24387 4479
mp 24317 24349 24388
mp 24284 24311 24389
= 676 676
spec 24278 17 4479
mp 24391 24392 24042
intro 24393
mp 24280 24390 24394
mp 24162 24275 24395
mp 24117 24156 24396
= 676 673
= 23936 1
imp 24399 24131
spec 125 676 4479
spec 24400 673 24401
= 1 23918
refl 673
law 24404
subst 24403 673 285 4479 24405
subst 24399 285 673 24406 4479
mp 24398 24402 24407
mp 24113 24397 24408
mp 24107 24108 24409
intro 24410
imp 219 89
spec 351 1 4479
spec 350 5 24413
mp 24412 24414 4479
mp 201 24411 24415
intro 24416
dne 24417
intro 24418
intro 24419
intro 24420
gen 24421
gen 24422
gen 24423
gen 24424
gen 24425
gen 24426
mp 686 24101 24427
intro 24428
+ 5 276
= 24430 142
spec 13079 276 4479
* 5 537
+ 17 24433
= 24434 1
spec 13587 276 13588
subst 24435 277 142 23884 24436
mp 24431 24432 24437
intro 24438
mp 13081 4479 24439
intro 24440
gen 24441
mp 280 23879 24442
intro 24443
dne 24444
intro 24445
gen 24446
gen 24447
gen 24448
gen 24449
mp 666 24429 24450
intro 24451
s 18836
* 24453 1
* 23169 17
s 24455
= 24454 24456
imp 24457 89
all 24458
imp 24459 89
imp 1145 24460
all 24461
imp 24462 89
all 24463
imp 219 481
imp 361 24465
all 24466
* 6 621
s 24468
* 24469 1
* 21832 17
s 24471
= 24470 24472
imp 24473 89
all 24474
imp 24475 89
imp 532 24476
all 24477
imp 24478 89
all 24479
imp 24480 89
imp 24467 24481
imp 473 24482
spec 551 17 4479
spec 24483 5 24484
mp 602 24485 4479
mp 609 24486 4479
+ 23174 127
= 5 24488
imp 24489 89
all 24490
imp 24491 89
imp 24492 89
imp 23742 24493
imp 24494 89
imp 803 22836
imp 787 24496
all 24497
all 24498
imp 24499 89
imp 24495 24500
imp 24501 89
imp 24502 89
all 24503
imp 24504 89
s 23881
* 536 285
+ 24507 17
* 24506 24508
+ 285 24509
= 24510 571
imp 24511 89
all 24512
imp 24513 89
imp 24514 89
imp 569 24515
imp 24516 89
* 23196 127
s 24518
* 23195 628
+ 24520 142
* 24519 24521
+ 628 24522
= 24523 630
imp 24524 89
all 24525
imp 24526 89
imp 24527 89
imp 627 24528
imp 24529 89
imp 637 24530
imp 620 24531
all 24532
all 24533
imp 24534 89
imp 24517 24535
imp 24536 89
s 431
* 270 142
+ 24539 5
* 24538 24540
+ 142 24541
spec 24503 24542 4479
= 25 536
imp 24544 89
all 24545
imp 24546 89
imp 136 21487
spec 190 5 4479
spec 24548 270 24549
= 143 536
imp 24551 89
all 24552
imp 24553 89
imp 15324 136
imp 16180 24555
imp 123 739
imp 1729 24557
all 24558
spec 140 5 4479
spec 24559 127 24560
spec 24556 270 24561
mp 12995 24562 4479
+ 21735 1
= 24564 536
imp 24565 89
all 24566
imp 24567 89
= 143 21735
imp 24569 89
all 24570
imp 24571 89
* 51 285
= 1367 24573
imp 24574 89
all 24575
imp 24576 89
+ 24573 1
= 24578 5
imp 24579 89
all 24580
imp 24581 89
imp 24582 15324
imp 24577 24583
imp 123 18758
imp 16024 24585
all 24586
spec 140 127 4479
spec 24587 20209 24588
spec 24584 270 24589
= 127 20209
spec 15346 20209 15347
= 1 21735
spec 56 127 4479
refl 20209
law 24595
subst 24593 20209 127 24594 24596
mp 24591 24592 24597
mp 24572 24590 24598
= 143 142
imp 24600 89
all 24601
imp 24602 89
= 24578 672
imp 24604 89
all 24605
imp 24606 89
imp 15324 24607
imp 18716 24608
= 328 667
imp 24610 89
all 24611
imp 24612 89
+ 19812 1
= 24614 967
imp 24615 89
all 24616
imp 24617 89
imp 123 24618
imp 24613 24619
all 24620
= 24614 163
imp 24622 89
all 24623
imp 24624 89
imp 123 24625
imp 602 24626
all 24627
all 24628
spec 172 51 4479
spec 24629 183 24630
spec 24621 127 24631
spec 24609 127 24632
spec 356 17 4479
mp 18712 24633 24634
spec 107 127 4479
mp 24603 24635 24636
mp 24568 24599 24637
mp 24554 24563 24638
mp 24547 24550 24639
mp 569 4479 24640
* 1 24540
+ 24642 142
* 24643 271
+ 24644 5
= 24542 24645
spec 24512 24643 4479
s 579
* 24648 24508
+ 285 24649
* 1 24508
+ 24651 285
* 24652 537
+ 24653 17
= 24650 24654
s 23743
* 23168 621
+ 24657 5
* 24656 24658
+ 621 24659
* 1 24658
+ 24661 621
* 24662 23169
+ 24663 5
= 24660 24664
all 24665
s 23766
* 23195 17
+ 24668 5
* 24667 24669
+ 17 24670
* 1 24669
+ 24672 17
* 24673 23196
+ 24674 5
= 24671 24675
all 24676
all 24677
spec 564 270 4479
spec 24678 142 24679
spec 24666 5 24680
spec 24655 1 24681
mp 24646 24647 24682
intro 24683
mp 24514 24641 24684
intro 24685
mp 24517 4479 24686
= 23821 24522
imp 24688 89
all 24689
imp 24690 89
* 22384 1
= 24692 5
imp 24693 89
all 24694
imp 24695 89
+ 794 5
= 24697 22421
imp 24698 89
all 24699
imp 24700 89
imp 24701 89
imp 22420 24702
imp 24703 89
imp 24696 24704
imp 22428 24705
+ 24657 127
* 24456 24707
= 184 22430
imp 24709 89
all 24710
imp 24711 89
+ 22435 17
= 827 24713
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
imp 24712 24718
imp 24719 89
* 22430 1
= 24721 5
imp 24722 89
all 24723
imp 24724 89
+ 827 5
= 24726 24713
imp 24727 89
all 24728
imp 24729 89
imp 24730 89
imp 24712 24731
imp 24732 89
imp 24725 24733
imp 24720 24734
all 24735
= 184 22945
imp 24737 89
all 24738
imp 24739 89
+ 22950 17
= 1374 24741
imp 24742 89
all 24743
imp 24744 89
imp 24745 89
imp 24740 24746
imp 24747 89
* 22945 1
= 24749 5
imp 24750 89
all 24751
imp 24752 89
+ 1374 5
= 24754 24741
imp 24755 89
all 24756
imp 24757 89
imp 24758 89
imp 24740 24759
imp 24760 89
imp 24753 24761
imp 24748 24762
all 24763
all 24764
= 1799 571
imp 24766 89
all 24767
imp 24768 89
imp 24769 89
imp 569 24770
imp 24771 89
+ 1799 5
= 24773 571
imp 24774 89
all 24775
imp 24776 89
imp 24777 89
imp 569 24778
imp 24779 89
imp 583 24780
imp 24772 24781
all 24782
all 24783
all 24784
spec 597 621 4479
spec 24785 285 24786
spec 24765 5 24787
spec 24736 1 24788
spec 24706 24708 24789
mp 637 24790 4479
= 23821 24519
imp 24792 89
all 24793
imp 24794 89
* 893 628
s 24796
* 24797 142
s 24798
= 24692 24799
imp 24800 89
all 24801
imp 24802 89
* 24799 5
= 24692 24804
imp 24805 89
all 24806
imp 24807 89
imp 24803 24808
= 24721 17
imp 24810 89
all 24811
imp 24812 89
= 24721 69
imp 24814 89
all 24815
imp 24816 89
imp 24813 24817
all 24818
spec 381 24453 4479
spec 24819 24456 24820
spec 24809 24707 24821
* 6 628
s 24823
* 24824 1
= 24825 24799
imp 24826 89
all 24827
imp 24828 89
imp 2909 24829
spec 24830 5 4479
mp 620 24831 4479
mp 24795 24822 24832
mp 24691 24791 24833
intro 24834
intro 24835
gen 24836
gen 24837
mp 24534 24687 24838
intro 24839
mp 24537 24543 24840
intro 24841
mp 24505 4479 24842
intro 24843
gen 24844
mp 24464 24487 24845
intro 24846
dne 24847
intro 24848
intro 24849
intro 24850
gen 24851
gen 24852
gen 24853
gen 24854
mp 661 24452 24855
intro 24856
mp 569 4479 4479
intro 24858
intro 24859
mp 577 4479 24860
intro 24861
dne 24862
mp 569 4479 24863
mp 575 4479 4479
intro 24865
intro 24866
mp 577 4479 24867
intro 24868
dne 24869
= 11185 24488
imp 24871 89
all 24872
imp 24873 89
= 23743 17
imp 24875 89
all 24876
+ 628 127
+ 23201 142
= 24878 24879
imp 24880 89
all 24881
imp 24882 89
* 8 23169
+ 24884 127
= 11185 24885
spec 24881 8 4479
* 18 23196
+ 24888 142
= 14752 24889
* 5 23169
+ 24891 127
refl 621
law 24893
subst 2286 621 24892 4479 24894
* 17 23196
+ 24896 142
+ 24897 1
= 24898 24889
* 23196 5
= 1 24900
refl 23743
law 24902
subst 24901 23743 17 4479 24903
subst 1260 17 23743 24904 15217
+ 24897 24900
= 24906 1
* 1 8622
+ 286 127
+ 8630 24909
+ 5 24910
+ 7561 24911
+ 24908 24912
+ 1 24913
= 1 24889
= 24889 1
+ 8630 286
+ 5 24917
+ 7561 24918
+ 24908 24919
+ 1 24920
+ 24921 127
* 5 8632
+ 8633 8683
+ 17 24924
+ 1173 24925
+ 24923 24926
+ 5 24927
+ 24928 142
= 24929 1
+ 24920 127
+ 1 24931
+ 24927 142
+ 5 24933
= 24934 8
= 24933 1
+ 24919 127
+ 24908 24937
+ 24926 142
+ 24923 24939
+ 24923 1
= 24940 24941
= 24939 1
+ 24918 127
+ 7561 24944
+ 24925 142
+ 1173 24946
+ 1173 1
= 24947 24948
= 24946 1
+ 24917 127
+ 5 24951
+ 24924 142
+ 17 24953
= 24954 25
+ 24924 1
+ 8683 1
+ 8633 24957
= 24956 24958
* 621 628
* 127 24960
+ 24961 5
+ 24962 1
+ 24961 8
= 24963 24964
all 24965
spec 23 8630 4479
spec 24966 286 24967
spec 24959 127 24968
refl 24952
law 24970
subst 24955 24951 24910 24969 24971
+ 24925 1
+ 17 24956
= 24973 24974
+ 127 8
= 174 24976
all 24977
spec 23 5 4479
spec 24978 24917 24979
spec 24975 127 24980
subst 24950 24952 24911 24972 24981
refl 24945
law 24983
subst 24949 24944 24911 24982 24984
+ 24926 1
+ 1173 24973
= 24986 24987
+ 14478 5
+ 24989 1
+ 14478 8
= 24990 24991
all 24992
spec 23 7561 4479
spec 24993 24918 24994
spec 24988 127 24995
subst 24943 24945 24912 24985 24996
refl 24938
law 24998
subst 24942 24937 24912 24997 24999
+ 24927 1
+ 24923 24986
= 25001 25002
* 17 24960
+ 25004 5
+ 25005 1
+ 25004 8
= 25006 25007
all 25008
spec 23 24908 4479
spec 25009 24919 25010
spec 25003 127 25011
subst 24936 24938 24913 25000 25012
refl 24932
law 25014
subst 24935 24931 24913 25013 25015
+ 24928 1
+ 5 25001
= 25017 25018
spec 23 1 4479
spec 22 24920 25020
spec 25019 127 25021
subst 24930 24932 24914 25016 25022
= 24889 14350
= 24888 1
+ 8622 285
+ 51 25026
* 13 25027
+ 8632 621
+ 51 25029
* 15168 25030
= 25031 1
+ 24908 7561
+ 1 25033
+ 25034 24918
+ 24923 1173
+ 5 25036
+ 25037 24925
= 25038 1
+ 25033 24918
+ 1 25040
+ 25036 24925
+ 5 25042
= 25043 8
+ 25036 1
+ 24923 24948
= 25045 25046
spec 25009 7561 25010
spec 25047 24918 25048
refl 25041
law 25050
subst 25044 25040 24920 25049 25051
+ 25037 1
+ 5 25045
= 25053 25054
spec 22 25033 25020
spec 25055 24918 25056
subst 25039 25041 24921 25052 25057
* 1 25027
* 5 25027
+ 25059 25060
* 5 25030
* 17 25030
+ 25062 25063
= 25064 1
+ 25034 25060
+ 25037 25063
= 25067 25053
= 25063 1
* 5 51
* 5 25026
+ 25070 25071
* 17 25029
+ 12478 25073
= 25074 1
+ 5 25071
+ 17 25073
= 25077 25
+ 8632 1
* 17 25079
+ 8633 70
= 25080 25081
* 127 8
+ 163 370
= 25083 25084
all 25085
spec 74 5 4479
spec 25086 8622 25087
spec 25082 285 25088
refl 25076
law 25090
subst 25078 25071 24917 25089 25091
+ 1 25073
= 25074 25093
refl 25072
law 25095
subst 25094 25070 5 17782 25096
subst 25075 25076 24918 25092 25097
* 17 328
+ 12478 70
= 25099 25100
spec 25086 51 25087
spec 25101 25026 25102
subst 25069 25072 24918 25098 25103
refl 25066
law 25105
subst 25068 25060 24918 25104 25106
+ 1 25063
= 25064 25108
= 25062 1
* 1 25026
+ 52 25111
* 5 25029
+ 25070 25113
= 25114 1
+ 1 25111
+ 5 25113
= 25117 8
* 5 25079
+ 24923 59
= 25119 25120
spec 74 1 4479
spec 73 8622 25122
spec 25121 285 25123
refl 25116
law 25125
subst 25118 25111 25033 25124 25126
+ 1 25113
= 25114 25128
spec 53 1 4479
refl 25112
law 25131
subst 25129 52 1 25130 25132
subst 25115 25116 25034 25127 25133
* 5 328
+ 25070 59
= 25135 25136
spec 73 51 25122
spec 25137 25026 25138
subst 25110 25112 25034 25134 25139
refl 25061
law 25141
subst 25109 25059 25034 25140 25142
subst 25065 25066 25035 25107 25143
* 15168 1
+ 59 70
= 25145 25146
spec 80 1 4479
spec 79 5 25148
spec 25147 25027 25149
subst 25032 25061 25035 25144 25150
subst 25032 25035 24921 25058 25151
* 13 23169
* 15168 23196
= 25154 25145
= 23196 1
+ 25026 51
+ 25029 51
= 25158 1
+ 51 285
+ 8622 25160
+ 8632 328
+ 51 25079
= 25162 25163
+ 24960 8
+ 24960 1
+ 5 25166
= 25165 25167
all 25168
spec 34 8622 4479
spec 25169 51 25170
spec 25164 285 25171
+ 8622 18106
+ 621 51
+ 8632 25174
= 25175 25079
spec 14823 51 14824
refl 25173
law 25178
subst 25176 18106 25160 25177 25179
+ 25029 1
+ 8632 1792
= 25181 25182
+ 24960 5
+ 25184 1
= 25185 25165
all 25186
spec 23 8622 4479
spec 25187 285 25188
spec 25183 51 25189
subst 25159 25173 25161 25180 25190
subst 25159 25161 25027 25172 25191
s 25026
= 1 25158
+ 25026 0
s 25195
+ 25029 0
s 25197
= 25198 208
add0 25026
law 25200
refl 25196
law 25202
subst 25199 25195 25026 25201 25203
addS 25026 0
law 25205
subst 25159 25196 25193 25204 25206
refl 25157
law 25208
subst 25194 25157 25193 25207 25209
= 23196 208
= 23195 1
* 18092 285
* 25160 621
= 25214 1
+ 285 8622
spec 14823 8622 14824
+ 24573 8622
* 51 621
+ 25219 8632
+ 1 8632
= 25220 25221
spec 56 285 4479
refl 25218
law 25224
subst 25222 24573 285 25223 25225
* 25160 1
+ 55 1417
= 25227 25228
+ 51 5
* 25230 1
+ 55 59
= 25231 25232
all 25233
spec 80 51 4479
spec 25234 142 25235
spec 25229 285 25236
subst 25215 25218 25216 25226 25237
subst 25215 25216 25026 25217 25238
= 23195 8675
= 667 1
= 1 18106
= 18106 1
+ 142 0
s 25244
= 17694 208
add0 142
law 25247
refl 25245
law 25249
subst 25246 25244 142 25248 25250
addS 142 0
law 25252
subst 25243 25245 322 25251 25253
refl 18104
law 25255
subst 25242 18104 322 25254 25256
subst 25241 18104 18092 18109 25257
refl 23168
law 25259
subst 25240 322 18092 25258 25260
subst 25212 25213 25026 25239 25261
refl 23169
law 25263
subst 25211 23168 25026 25262 25264
subst 25156 25193 25157 25210 25265
subst 25156 25157 25027 25192 25266
refl 25153
law 25268
subst 25155 23169 25027 25267 25269
= 24888 23201
refl 24884
law 25272
subst 25271 8 13 15194 25273
subst 25025 25153 25028 25270 25274
subst 25025 25028 24921 25152 25275
refl 24885
law 25277
subst 25024 24884 24921 25276 25278
subst 24916 24922 24914 25023 25279
subst 24915 24885 24914 25280 25278
+ 24911 25034
+ 8683 142
+ 8633 25283
+ 17 25284
+ 25285 25037
= 25286 1
+ 7561 24910
+ 24908 25288
+ 1 25289
+ 5 25290
+ 1173 25284
+ 24923 25292
+ 5 25293
+ 17 25294
= 25295 1
+ 5 25289
+ 1 25297
+ 17 25293
+ 5 25299
= 25300 8
= 25299 1
+ 5 25288
+ 24908 25303
+ 17 25292
+ 24923 25305
= 25306 24941
+ 17 24948
+ 1173 25
= 25308 25309
+ 5 128
= 24976 25311
all 25312
spec 34 5 4479
spec 25313 7561 25314
spec 25310 24910 25315
refl 25304
law 25317
subst 25307 25303 24912 25316 25318
+ 17 24941
+ 24923 25
= 25320 25321
spec 25313 24908 25314
spec 25322 25288 25323
subst 25302 25304 24913 25319 25324
refl 25298
law 25326
subst 25301 25297 24913 25325 25327
spec 25313 1 25314
spec 32 25289 25329
subst 25296 25298 24914 25328 25330
+ 24910 25034
+ 5 25332
+ 25284 25037
+ 17 25334
= 25335 25
= 25334 1
+ 7561 24909
+ 24908 25338
+ 1 25339
+ 8630 25340
+ 1173 25283
+ 24923 25342
+ 5 25343
+ 8633 25344
= 25345 1
+ 8630 25339
+ 1 25347
+ 8633 25343
+ 5 25349
= 25350 8
= 25349 1
+ 8630 25338
+ 24908 25353
+ 8633 25342
+ 24923 25355
= 25356 24941
+ 8633 24948
+ 8633 1
+ 1173 25359
= 25358 25360
+ 24961 1
+ 5 25362
= 24964 25363
all 25364
spec 34 8630 4479
spec 25365 7561 25366
spec 25361 24909 25367
refl 25354
law 25369
subst 25357 25353 25288 25368 25370
+ 8633 24941
+ 24923 25359
= 25372 25373
spec 25365 24908 25366
spec 25374 25338 25375
subst 25352 25354 25289 25371 25376
refl 25348
law 25378
subst 25351 25347 25289 25377 25379
+ 8633 8
+ 5 25359
= 25381 25382
spec 25365 1 25366
spec 25383 25339 25384
subst 25346 25348 25290 25380 25385
+ 24909 25034
+ 8630 25387
+ 25283 25037
+ 8633 25389
= 25390 25359
= 25389 1
+ 7561 127
+ 24908 25393
+ 1 25394
+ 286 25395
+ 1173 142
+ 24923 25397
+ 5 25398
+ 8683 25399
= 25400 1
+ 286 25394
+ 1 25402
+ 8683 25398
+ 5 25404
= 25405 8
= 25404 1
+ 286 25393
+ 24908 25408
+ 8683 25397
+ 24923 25410
= 25411 24941
+ 8683 24948
+ 1173 24957
= 25413 25414
+ 14406 8
+ 14406 1
+ 5 25417
= 25416 25418
all 25419
spec 34 286 4479
spec 25420 7561 25421
spec 25415 127 25422
refl 25409
law 25424
subst 25412 25408 25338 25423 25425
+ 8683 24941
+ 24923 24957
= 25427 25428
spec 25420 24908 25421
spec 25429 25393 25430
subst 25407 25409 25339 25426 25431
refl 25403
law 25433
subst 25406 25402 25339 25432 25434
+ 8683 8
+ 5 24957
= 25436 25437
spec 25420 1 25421
spec 25438 25394 25439
subst 25401 25403 25340 25435 25440
+ 127 25034
+ 286 25442
+ 142 25037
+ 8683 25444
= 25445 24957
= 25444 1
+ 127 25033
+ 1 25448
+ 142 25036
+ 5 25450
= 25451 8
= 25450 1
+ 127 7561
+ 24908 25454
+ 142 1173
+ 24923 25456
= 25457 24941
spec 14351 7561 14352
refl 25455
law 25460
subst 25458 25454 25393 25459 25461
+ 142 24941
+ 24923 143
= 25463 25464
+ 285 8
+ 5 1367
= 25466 25467
all 25468
spec 34 127 4479
spec 25469 24908 25470
spec 25465 7561 25471
subst 25453 25455 25394 25462 25472
refl 25449
law 25474
subst 25452 25448 25394 25473 25475
spec 25469 1 25470
spec 18099 25033 25477
subst 25447 25449 25395 25476 25478
refl 25443
law 25480
subst 25446 25442 25395 25479 25481
+ 25283 1
+ 8683 143
= 25483 25484
+ 14406 5
+ 25486 1
= 25487 25416
all 25488
spec 23 286 4479
spec 25489 127 25490
spec 25485 25034 25491
subst 25392 25443 25396 25482 25492
subst 25392 25396 25340 25441 25493
refl 25388
law 25495
subst 25391 25387 25340 25494 25496
+ 25284 1
+ 8633 25483
= 25498 25499
spec 24966 24909 24967
spec 25500 25034 25501
subst 25337 25388 25341 25497 25502
subst 25337 25341 25290 25386 25503
refl 25333
law 25505
subst 25336 25332 25290 25504 25506
+ 25285 1
+ 17 25498
= 25508 25509
spec 24978 24910 24979
spec 25510 25034 25511
subst 25287 25333 25291 25507 25512
subst 25287 25291 24914 25331 25513
+ 24911 23743
+ 25285 24900
= 25516 25508
= 24900 1
* 25027 1
* 25030 5
= 25520 1
* 25026 1
+ 55 25522
* 25029 5
+ 251 25524
= 25525 1
+ 1 25522
+ 5 25524
= 25528 8
= 25524 1
+ 17265 1417
* 8632 5
+ 25532 8765
= 25533 1
+ 24908 1417
+ 24923 8765
= 25536 24941
spec 8676 1 8677
refl 25535
law 25539
subst 25537 1417 7561 25538 25540
= 25533 15495
= 25532 1
* 142 7561
* 285 1173
= 25545 1
* 11966 285
* 286 1
* 5 1417
= 25548 25549
spec 85 142 11939
spec 25550 285 25551
* 1006 285
* 2012 621
= 25554 8675
spec 7562 1 7563
refl 25553
law 25557
subst 25555 1006 11966 25556 25558
= 1 25554
spec 8769 1 8770
spec 11989 285 25561
subst 25560 25553 25544 25562 25558
subst 25546 25553 25547 25559 25563
subst 25546 25547 24908 25552 25564
* 285 8765
= 25566 1417
refl 17266
law 25568
subst 25567 1417 7561 25538 25569
spec 8828 1 8829
subst 25543 17266 25544 25570 25571
subst 25543 25544 24908 25565 25572
refl 25531
law 25574
subst 25542 17265 24908 25573 25575
subst 25534 25535 25033 25541 25576
* 25029 1
+ 8826 1841
= 25578 25579
* 25184 1
* 24960 1
+ 25582 59
= 25581 25583
all 25584
spec 80 8622 4479
spec 25585 285 25586
spec 25580 1 25587
subst 25530 25531 25033 25577 25588
refl 25527
law 25590
subst 25529 25522 25033 25589 25591
+ 1 25524
= 25525 25593
refl 25523
law 25595
subst 25594 55 1 20904 25596
subst 25526 25527 25034 25592 25597
* 25030 1
+ 55 25578
= 25599 25600
spec 25234 25026 25235
spec 25601 1 25602
subst 25521 25523 25034 25598 25603
= 24900 64
subst 25605 23169 25027 25267 24903
subst 25518 25519 25034 25604 25606
refl 25515
law 25608
subst 25517 23743 25034 25607 25609
+ 1 24900
= 24906 25611
= 24897 1
= 24897 14350
= 24896 1
= 24896 70
refl 24891
law 25617
subst 25616 23169 25027 25267 25618
subst 25615 25060 24918 25104 25619
refl 24892
law 25621
subst 25614 24891 24918 25620 25622
subst 25613 24944 24911 24982 25623
+ 24892 23743
refl 25625
law 25626
subst 25612 24892 24911 25624 25627
subst 24907 25515 25282 25610 25628
subst 24907 25282 24914 25514 25629
subst 24907 24914 24885 25281 25630
subst 24899 23743 17 24905 25631
subst 24890 24892 621 24895 25632
mp 24886 24887 25633
intro 25634
mp 24883 4479 25635
intro 25636
gen 25637
mp 24877 4479 25638
intro 25639
dne 25640
mp 24874 4479 25641
intro 25642
gen 25643
mp 574 24870 25644
intro 25645
dne 25646
mp 588 24864 25647
intro 25648
intro 25649
intro 25650
gen 25651
gen 25652
gen 25653
gen 25654
gen 25655
mp 598 24857 25656
intro 25657
* 770 1452
+ 127 25659
= 25660 1
* 127 127
* 17 25662
* 1 25663
+ 17 2203
+ 5 25665
+ 25664 25666
+ 11929 25667
+ 11920 25668
+ 64 25669
* 5 1452
+ 25671 127
* 25672 322
+ 25673 17
= 1 25674
= 25674 1
+ 25664 25665
+ 11929 25677
+ 11920 25678
+ 64 25679
+ 25680 5
* 5 2198
* 142 142
* 127 25683
* 5 25684
+ 127 11931
+ 25685 25686
+ 11932 25687
+ 25682 25688
+ 8636 25689
+ 25690 17
= 25691 1
+ 25679 5
+ 64 25693
+ 25689 17
+ 8636 25695
+ 8636 1
= 25696 25697
= 25695 1
+ 25678 5
+ 11920 25700
+ 25688 17
+ 25682 25702
+ 25682 1
= 25703 25704
= 25702 1
+ 25677 5
+ 11929 25707
+ 25687 17
+ 11932 25709
+ 11932 1
= 25710 25711
= 25709 1
+ 25665 5
+ 25664 25714
+ 25686 17
+ 25685 25716
+ 25685 1
= 25717 25718
= 25716 1
+ 5 2203
+ 17 25721
+ 127 25
+ 17 128
= 25723 25724
spec 18100 5 18101
spec 25725 2203 25726
+ 2203 5
+ 17 25728
+ 11931 17
+ 127 25730
= 25731 128
+ 11931 1
+ 1 11931
= 25733 25734
spec 15 2203 4479
spec 25735 5 25736
refl 25729
law 25738
subst 25732 25728 25721 25737 25739
+ 25686 1
+ 127 25733
= 25741 25742
spec 18117 2203 18118
spec 25743 5 25744
subst 25720 25729 25722 25740 25745
subst 25720 25722 25666 25727 25746
refl 25715
law 25748
subst 25719 25714 25666 25747 25749
+ 25687 1
+ 25685 25741
= 25751 25752
* 285 285
* 142 25754
* 17 25755
+ 25756 5
+ 25757 1
+ 25756 8
= 25758 25759
all 25760
spec 23 25664 4479
spec 25761 25665 25762
spec 25753 5 25763
subst 25713 25715 25667 25750 25764
refl 25708
law 25766
subst 25712 25707 25667 25765 25767
+ 25688 1
+ 11932 25751
= 25769 25770
+ 8623 5
+ 25772 1
+ 8623 8
= 25773 25774
all 25775
spec 23 11929 4479
spec 25776 25677 25777
spec 25771 5 25778
subst 25706 25708 25668 25768 25779
refl 25701
law 25781
subst 25705 25700 25668 25780 25782
+ 25689 1
+ 25682 25769
= 25784 25785
* 17 901
+ 25787 5
+ 25788 1
+ 25787 8
= 25789 25790
all 25791
spec 23 11920 4479
spec 25792 25678 25793
spec 25786 5 25794
subst 25699 25701 25669 25783 25795
refl 25694
law 25797
subst 25698 25693 25669 25796 25798
+ 25690 1
+ 8636 25784
= 25800 25801
+ 25728 1
+ 2203 8
= 25803 25804
all 25805
spec 23 64 4479
spec 25806 25679 25807
spec 25802 5 25808
subst 25692 25694 25670 25799 25809
= 25674 42
= 25673 1
+ 11929 17
+ 64 25813
* 25814 18047
+ 11932 127
+ 8636 25816
* 25817 18092
= 25818 1
+ 64 11920
+ 25820 25678
+ 8636 25682
+ 25822 1
+ 8636 25704
= 25823 25824
spec 25806 11920 25807
spec 25825 25678 25826
* 64 18047
* 25813 18047
+ 25828 25829
* 8636 18092
* 25816 18092
+ 25831 25832
= 25833 1
+ 25820 25829
+ 25822 25832
= 25836 25823
= 25832 1
+ 11929 25664
+ 25839 25665
+ 11932 25685
+ 25841 1
+ 11932 25718
= 25842 25843
spec 25776 25664 25777
spec 25844 25665 25845
* 11929 18047
* 17 18047
+ 25847 25848
* 11932 18092
* 127 18092
+ 25850 25851
= 25852 1
+ 25839 25848
+ 25841 25851
= 25855 25842
= 25851 1
+ 12478 2203
* 127 51
+ 25859 11931
= 25860 25734
refl 25858
law 25862
subst 25861 12478 17 12479 25863
* 127 328
+ 25859 370
= 25865 25866
* 142 8
+ 1461 1006
= 25868 25869
all 25870
spec 74 17 4479
spec 25871 51 25872
spec 25867 127 25873
subst 25857 25858 25665 25864 25874
refl 25854
law 25876
subst 25856 25848 25665 25875 25877
+ 1 25851
= 25852 25879
= 25850 1
* 11929 51
* 11929 127
+ 25882 25883
* 11932 51
* 11932 142
+ 25885 25886
= 25887 1
+ 11929 25883
+ 11932 25886
= 25890 25711
= 25886 1
* 2203 127
* 1 25893
* 11931 142
* 5 25895
= 25896 59
spec 12946 127 12947
refl 25894
law 25899
subst 25897 25893 25663 25898 25900
* 11932 1
* 5 12944
= 25902 25903
spec 85 2203 11939
spec 25904 127 25905
subst 25892 25894 25664 25901 25906
refl 25889
law 25908
subst 25891 25883 25664 25907 25909
+ 1 25886
= 25887 25911
spec 53 11929 4479
refl 25884
law 25914
subst 25912 25882 11929 25913 25915
subst 25888 25889 25839 25910 25916
* 11932 328
+ 25885 25902
= 25918 25919
* 8623 8
* 8623 5
* 8623 1
+ 25922 25923
= 25921 25924
all 25925
spec 74 11929 4479
spec 25926 51 25927
spec 25920 127 25928
subst 25881 25884 25839 25917 25929
refl 25849
law 25931
subst 25880 25847 25839 25930 25932
subst 25853 25854 25840 25878 25933
* 25816 1
+ 25902 370
= 25935 25936
* 25772 1
+ 25923 59
= 25938 25939
all 25940
spec 80 11929 4479
spec 25941 17 25942
spec 25937 18047 25943
subst 25838 25849 25840 25934 25944
subst 25838 25840 25678 25846 25945
refl 25835
law 25947
subst 25837 25829 25678 25946 25948
+ 1 25832
= 25833 25950
= 25831 1
* 64 51
* 64 127
+ 25953 25954
* 8636 51
* 8636 142
+ 25956 25957
= 25958 1
+ 64 25954
+ 8636 25957
= 25961 25697
spec 11938 127 11940
refl 25960
law 25964
subst 25962 25954 11920 25963 25965
+ 1 25957
= 25958 25967
spec 53 64 4479
refl 25955
law 25970
subst 25968 25953 64 25969 25971
subst 25959 25960 25820 25966 25972
* 8636 328
+ 25956 11936
= 25974 25975
* 2203 8
* 2203 5
+ 25978 8638
= 25977 25979
all 25980
spec 74 64 4479
spec 25981 51 25982
spec 25976 127 25983
subst 25952 25955 25820 25973 25984
refl 25830
law 25986
subst 25951 25828 25820 25985 25987
subst 25834 25835 25821 25949 25988
* 25817 1
+ 11936 25935
= 25990 25991
* 25728 1
+ 8638 59
= 25993 25994
all 25995
spec 80 64 4479
spec 25996 25813 25997
spec 25992 18047 25998
subst 25819 25830 25821 25989 25999
subst 25819 25821 25680 25827 26000
* 25814 412
* 25817 322
= 26003 25990
= 322 1
spec 14351 51 14352
= 1 18104
= 18104 1
= 25245 208
refl 18071
law 26010
subst 26009 13467 127 13469 26011
addS 127 0
law 26013
subst 26008 18071 412 26012 26014
refl 18067
law 26016
subst 26007 18067 412 26015 26017
subst 26005 18067 18047 26006 26018
refl 26002
law 26020
subst 26004 412 18047 26019 26021
* 1 322
= 25673 26023
= 25672 1
+ 64 11929
+ 26026 17
+ 8636 11932
+ 26028 1
+ 8636 25711
= 26029 26030
spec 25806 11929 25807
spec 26031 17 26032
= 25672 14752
= 25671 1
* 1 25721
* 5 25
+ 8636 59
= 26037 26038
spec 73 5 25122
spec 26039 2203 26040
= 25671 59
= 1452 1
= 1452 42
refl 554
law 26045
subst 26044 462 2203 11969 26046
subst 26043 25728 25721 25737 26047
refl 557
law 26049
subst 26042 554 25721 26048 26050
subst 26035 26036 26026 26041 26051
refl 558
law 26053
subst 26034 557 26026 26052 26054
subst 26025 26027 25814 26033 26055
refl 559
law 26057
subst 26024 558 25814 26056 26058
subst 25812 26002 25815 26022 26059
subst 25812 25815 25680 26001 26060
refl 560
law 26062
subst 25811 559 25680 26061 26063
subst 25676 25681 25670 25810 26064
subst 25675 560 25670 26065 26063
+ 25664 25721
+ 11929 26067
+ 11920 26068
+ 64 26069
+ 17 26070
+ 17 11931
+ 25685 26072
+ 11932 26073
+ 25682 26074
+ 8636 26075
+ 127 26076
= 26077 1
+ 17 26069
+ 64 26079
+ 127 26075
+ 8636 26081
= 26082 25697
= 26081 1
+ 17 26068
+ 11920 26085
+ 127 26074
+ 25682 26087
= 26088 25704
= 26087 1
+ 17 26067
+ 11929 26091
+ 127 26073
+ 11932 26093
= 26094 25711
= 26093 1
+ 25664 25722
+ 127 26072
+ 25685 26098
= 26099 25718
refl 26097
law 26101
subst 26100 25722 25666 25727 26102
+ 127 25718
+ 25685 128
= 26104 26105
spec 18100 25664 18101
spec 26106 25721 26107
subst 26096 26097 25667 26103 26108
refl 26092
law 26110
subst 26095 26091 25667 26109 26111
+ 127 25711
+ 11932 128
= 26113 26114
spec 18100 11929 18101
spec 26115 26067 26116
subst 26090 26092 25668 26112 26117
refl 26086
law 26119
subst 26089 26085 25668 26118 26120
+ 127 25704
+ 25682 128
= 26122 26123
spec 18100 11920 18101
spec 26124 26068 26125
subst 26084 26086 25669 26121 26126
refl 26080
law 26128
subst 26083 26079 25669 26127 26129
+ 127 25697
+ 8636 128
= 26131 26132
spec 18100 64 18101
spec 26133 26069 26134
subst 26078 26080 25670 26130 26135
= 25660 128
= 25659 1
+ 1 1243
+ 51 26139
* 26140 25721
+ 5 7547
+ 51 26142
* 26143 26072
= 26144 1
+ 11920 25839
+ 64 26146
+ 25721 26147
+ 25682 25841
+ 8636 26149
+ 26072 26150
= 26151 1
+ 25664 2203
+ 11929 26153
+ 11920 26154
+ 64 26155
+ 5 26156
+ 25685 11931
+ 11932 26158
+ 25682 26159
+ 8636 26160
+ 17 26161
= 26162 1
+ 5 26155
+ 64 26164
+ 17 26160
+ 8636 26166
= 26167 25697
= 26166 1
+ 5 26154
+ 11920 26170
+ 17 26159
+ 25682 26172
= 26173 25704
= 26172 1
+ 5 26153
+ 11929 26176
+ 17 26158
+ 11932 26178
= 26179 25711
+ 17 25718
+ 25685 25
= 26181 26182
spec 25313 25664 25314
spec 26183 2203 26184
refl 26177
law 26186
subst 26180 26176 26067 26185 26187
+ 17 25711
+ 11932 25
= 26189 26190
spec 25313 11929 25314
spec 26191 26153 26192
subst 26175 26177 26068 26188 26193
refl 26171
law 26195
subst 26174 26170 26068 26194 26196
+ 17 25704
+ 25682 25
= 26198 26199
spec 25313 11920 25314
spec 26200 26154 26201
subst 26169 26171 26069 26197 26202
refl 26165
law 26204
subst 26168 26164 26069 26203 26205
+ 17 25697
+ 8636 25
= 26207 26208
spec 25313 64 25314
spec 26209 26155 26210
subst 26163 26165 26070 26206 26211
+ 2203 26147
+ 5 26213
+ 11931 26150
+ 17 26215
= 26216 25
= 26215 1
+ 2203 26146
+ 64 26219
+ 11931 26149
+ 8636 26221
= 26222 25697
= 26221 1
+ 2203 25839
+ 11920 26225
+ 11931 25841
+ 25682 26227
= 26228 25704
= 26227 1
+ 2203 25664
+ 11929 26231
+ 11931 25685
+ 11932 26233
= 26234 25711
spec 25735 25664 25736
refl 26232
law 26237
subst 26235 26231 26153 26236 26238
+ 11931 25711
+ 11932 25733
= 26240 26241
+ 8622 8
+ 8622 1
+ 5 26244
= 26243 26245
all 26246
spec 34 2203 4479
spec 26247 11929 26248
spec 26242 25664 26249
subst 26230 26232 26154 26239 26250
refl 26226
law 26252
subst 26229 26225 26154 26251 26253
+ 11931 25704
+ 25682 25733
= 26255 26256
spec 26247 11920 26248
spec 26257 25839 26258
subst 26224 26226 26155 26254 26259
refl 26220
law 26261
subst 26223 26219 26155 26260 26262
+ 11931 25697
+ 8636 25733
= 26264 26265
spec 26247 64 26248
spec 26266 26146 26267
subst 26218 26220 26156 26263 26268
refl 26214
law 26270
subst 26217 26213 26156 26269 26271
+ 26072 1
+ 17 25733
= 26273 26274
spec 24978 2203 24979
spec 26275 26147 26276
subst 26152 26214 26157 26272 26277
subst 26152 26157 26070 26212 26278
* 51 25721
* 26139 25721
+ 26280 26281
* 51 26072
* 26142 26072
+ 26283 26284
= 26285 1
+ 25721 26281
+ 26072 26284
= 26288 26273
= 26284 1
+ 11920 25664
+ 26026 26291
+ 25682 25685
+ 26028 26293
= 26294 1
+ 11929 26291
+ 64 26296
+ 11932 26293
+ 8636 26298
= 26299 25697
+ 11932 25704
+ 25682 25711
= 26301 26302
+ 8623 1
+ 5 26304
= 25774 26305
all 26306
spec 34 11929 4479
spec 26307 11920 26308
spec 26303 25664 26309
refl 26297
law 26311
subst 26300 26296 26146 26310 26312
spec 26031 26291 26032
subst 26295 26297 26147 26313 26314
* 1243 25721
+ 26036 26316
* 5 26072
* 7547 26072
+ 26318 26319
= 26320 1
+ 26026 26316
+ 26028 26319
= 26323 26029
= 26319 1
* 1243 5
* 1243 2203
+ 26326 26327
* 7547 17
* 7547 11931
+ 26329 26330
= 26331 1
+ 11920 26327
+ 25682 26330
= 26334 25704
= 26330 1
* 127 2203
* 1 26337
* 142 11931
* 5 26339
= 26340 59
= 26339 1
* 462 127
* 1451 142
= 26344 11966
refl 26343
law 26346
subst 26345 462 2203 11969 26347
= 1 26344
* 142 370
= 12898 26350
spec 11990 17 11991
spec 26351 127 26352
subst 26349 26343 26337 26353 26347
subst 26342 26343 25893 26348 26354
subst 26342 25893 25663 25898 26355
refl 26338
law 26357
subst 26341 26337 25663 26356 26358
spec 11976 2203 11977
subst 26336 26338 25664 26359 26360
refl 26333
law 26362
subst 26335 26327 25664 26361 26363
+ 1 26330
= 26331 26365
= 26329 1
* 5 161
= 26368 59
refl 10997
law 26370
subst 26369 163 11910 17248 26371
spec 11976 5 11977
subst 26367 10997 11920 26372 26373
refl 26328
law 26375
subst 26366 26326 11920 26374 26376
subst 26332 26333 26291 26364 26377
* 7547 25
+ 26329 11974
= 26379 26380
* 2193 8
* 2193 5
+ 26383 7549
= 26382 26384
all 26385
spec 74 1243 4479
spec 26386 5 26387
spec 26381 2203 26388
subst 26325 26328 26291 26378 26389
refl 26322
law 26391
subst 26324 26316 26291 26390 26392
+ 1 26319
= 26320 26394
refl 26317
law 26396
subst 26395 26036 26026 26041 26397
subst 26321 26322 26292 26393 26398
* 26142 1
+ 59 11974
= 26400 26401
spec 79 1243 25148
spec 26402 25721 26403
subst 26290 26317 26292 26399 26404
subst 26290 26292 26147 26315 26405
refl 26287
law 26407
subst 26289 26281 26147 26406 26408
+ 1 26284
= 26285 26410
= 26283 1
* 51 2203
+ 251 26413
* 51 11931
+ 19812 26415
= 26416 1
+ 5 26413
+ 17 26415
= 26419 25
spec 56 2203 4479
refl 26418
law 26422
subst 26420 26413 2203 26421 26423
+ 1 26415
= 26416 26425
spec 56 5 4479
refl 26414
law 26428
subst 26426 251 5 26427 26429
subst 26417 26418 25721 26424 26430
* 51 25
+ 19812 55
= 26432 26433
* 51 8
+ 251 55
= 26435 26436
all 26437
spec 74 51 4479
spec 26438 5 26439
spec 26434 2203 26440
subst 26412 26414 25721 26431 26441
refl 26282
law 26443
subst 26411 26280 25721 26442 26444
subst 26286 26287 26148 26409 26445
* 26143 1
+ 55 26400
= 26447 26448
spec 25234 26139 25235
spec 26449 25721 26450
subst 26145 26282 26148 26446 26451
subst 26145 26148 26070 26279 26452
* 26140 554
* 26143 1452
= 26455 26447
refl 26454
law 26457
subst 26456 554 25721 26048 26458
* 1 1452
= 25659 26460
= 770 1
+ 26139 51
+ 26142 51
= 26464 1
+ 51 1243
+ 1 26466
+ 5 328
+ 51 8
= 26468 26469
spec 34 1 4479
spec 33 51 26471
spec 26470 1243 26472
+ 1243 51
+ 1 26474
+ 7547 51
+ 5 26476
= 26477 8
+ 7547 1
+ 1 7547
= 26479 26480
spec 15 1243 4479
spec 26481 51 26482
refl 26475
law 26484
subst 26478 26474 26466 26483 26485
+ 26142 1
+ 5 26479
= 26487 26488
spec 22 1243 25020
spec 26489 51 26490
subst 26465 26475 26467 26486 26491
subst 26465 26467 26140 26473 26492
s 26139
= 1 26464
+ 26139 0
s 26496
+ 26142 0
s 26498
= 26499 208
add0 26139
law 26501
refl 26497
law 26503
subst 26500 26496 26139 26502 26504
addS 26139 0
law 26506
subst 26465 26497 26494 26505 26507
refl 26463
law 26509
subst 26495 26463 26494 26508 26510
= 770 208
= 672 1
* 18047 1
* 18092 5
= 26515 1
+ 55 370
+ 251 1461
= 26518 1
+ 1 370
+ 5 1461
= 26521 8
refl 26520
law 26523
subst 26522 370 1243 11982 26524
+ 1 1461
= 26518 26526
refl 26517
law 26528
subst 26527 55 1 20904 26529
subst 26519 26520 26139 26525 26530
* 18092 1
+ 55 1006
= 26532 26533
spec 25234 127 25235
spec 26534 1 26535
subst 26516 26517 26139 26531 26536
= 672 64
refl 417
law 26539
subst 26538 412 18047 26019 26540
subst 26513 26514 26139 26537 26541
refl 553
law 26543
subst 26512 417 26139 26542 26544
subst 26462 26494 26463 26511 26545
subst 26462 26463 26140 26493 26546
refl 555
law 26548
subst 26461 553 26140 26547 26549
subst 26138 26454 26141 26459 26550
subst 26138 26141 26070 26453 26551
refl 556
law 26553
subst 26137 555 26070 26552 26554
subst 25661 26071 25670 26136 26555
subst 25661 25670 560 26066 26556
gen 26557
gen 26558
gen 26559
gen 26560
mp 565 25658 26561
intro 26562
imp 532 24460
all 26564
imp 26565 89
all 26566
imp 26567 89
imp 219 26568
all 26569
spec 26569 1 4479
mp 107 26571 21105
intro 26572
imp 416 24460
all 26574
imp 26575 89
all 26576
imp 26577 89
imp 349 26578
imp 26569 26579
all 26580
imp 20826 543
all 26582
imp 26583 89
all 26584
imp 26585 89
imp 112 26586
ind 26569
s 18771
* 26589 1
* 271 0
s 26591
= 26590 26592
imp 26593 89
all 26594
imp 26595 89
imp 20826 26596
all 26597
spec 26584 0 4479
mp 26598 26599 20841
intro 26600
intro 26601
mp 26587 26588 26602
spec 23702 5 23703
mp 117 26604 23705
mp 349 26605 4479
mp 219 4479 26606
* 23196 17
s 26608
= 24470 26609
imp 26610 89
all 26611
imp 26612 89
imp 13094 26613
all 26614
imp 26615 89
all 26616
imp 26617 89
* 493 5
= 26619 24656
imp 26620 89
all 26621
imp 26622 89
imp 26623 89
all 26624
* 623 5
= 26626 24667
imp 26627 89
all 26628
imp 26629 89
imp 26630 89
all 26631
imp 26632 89
imp 1145 26633
imp 24603 26634
imp 23194 26635
imp 2905 26636
imp 18762 2561
imp 361 26638
all 26639
* 789 5
s 24692
= 26641 26642
imp 26643 89
all 26644
imp 26645 89
imp 26646 89
all 26647
imp 26648 89
imp 349 26649
imp 13081 26650
imp 26640 26651
imp 3315 26652
all 26653
imp 477 2285
imp 361 26655
all 26656
* 822 5
* 22504 1
s 26659
= 26658 26660
imp 26661 89
all 26662
imp 26663 89
imp 26664 89
all 26665
imp 26666 89
imp 349 26667
imp 488 26668
imp 26657 26669
imp 3553 26670
all 26671
all 26672
spec 509 127 4479
spec 26673 17 26674
spec 26654 17 26675
spec 26637 5 26676
mp 473 26677 4479
mp 484 26678 4479
spec 107 17 4479
mp 12979 26679 26680
mp 844 26681 4479
* 24797 17
s 26683
= 24825 26684
imp 26685 89
all 26686
imp 26687 89
imp 20435 26688
all 26689
imp 26690 89
all 26691
imp 26692 89
= 7 893
imp 26694 89
all 26695
imp 26696 89
* 23453 1
* 23484 17
s 26699
= 26698 26700
imp 26701 89
all 26702
imp 26703 89
imp 26697 26704
all 26705
imp 26706 89
all 26707
imp 26708 89
* 142 26684
+ 26710 17
* 24797 26711
s 26712
= 24825 26713
imp 26714 89
all 26715
imp 26716 89
imp 20435 26717
all 26718
* 17 24656
+ 26720 1
spec 26707 26721 4479
* 822 1
= 26723 5
imp 26724 89
all 26725
imp 26726 89
s 24900
* 24519 26728
* 127 26728
+ 26730 5
* 23196 26731
s 26732
= 1 26713
* 24797 1
s 26735
* 142 26736
+ 26737 1
* 24797 26738
s 26739
* 24799 26736
= 26740 26741
* 23484 1
s 26743
* 5 26744
+ 26745 1
* 23484 26746
s 26747
* 23484 5
s 26749
* 26750 26744
= 26748 26751
all 26752
spec 520 23196 4479
spec 26753 127 26754
spec 26742 5 26755
refl 26733
law 26757
subst 26734 26733 26729 26756 26758
imp 1499 89
* 24799 26684
= 24825 26761
imp 26762 89
all 26763
imp 26764 89
* 23484 285
s 26766
= 26723 26767
imp 26768 89
all 26769
imp 26770 89
* 26767 5
= 26723 26772
imp 26773 89
all 26774
imp 26775 89
imp 26771 26776
= 24749 17
imp 26778 89
all 26779
imp 26780 89
= 24749 69
imp 26782 89
all 26783
imp 26784 89
imp 26781 26785
all 26786
* 208 621
s 26788
spec 381 26789 4479
spec 26787 24519 26790
spec 26777 26728 26791
= 26698 26767
imp 26793 89
all 26794
imp 26795 89
imp 2909 26796
spec 26797 1 4479
spec 225 1 4479
spec 224 142 26799
spec 246 142 13095
mp 20435 26801 4479
mp 15973 26800 26802
mp 26760 26803 4479
mp 1460 26798 26804
mp 24829 26792 26805
mp 26765 4479 26806
intro 26807
* 23484 127
s 26809
* 26767 26810
= 26698 26811
imp 26812 89
all 26813
imp 26814 89
subst 9378 1 142 4479 9455
* 893 794
s 26817
* 26818 1
= 26819 5
imp 26820 89
all 26821
imp 26822 89
* 26728 24519
= 1 26761
* 24799 1
* 1 24799
= 26826 26827
spec 66 24519 4479
spec 26828 26728 26829
refl 26729
law 26831
subst 26825 26729 26824 26830 26832
* 22474 1
= 26834 26684
imp 26835 89
all 26836
imp 26837 89
= 26819 26810
imp 26839 89
all 26840
imp 26841 89
* 26810 5
= 26819 26843
imp 26844 89
all 26845
imp 26846 89
imp 26842 26847
* 1516 827
s 26849
* 26850 1
= 26851 17
imp 26852 89
all 26853
imp 26854 89
= 26851 69
imp 26856 89
all 26857
imp 26858 89
imp 26855 26859
all 26860
spec 381 22445 4479
spec 26861 26728 26862
spec 26848 24519 26863
* 22445 17
= 26865 26728
spec 26836 17 4479
mp 26866 26867 4479
intro 26868
mp 26838 26864 26869
subst 26823 26824 26729 26833 26870
subst 26815 142 1 26816 26871
mp 26765 4479 26872
intro 26873
mp 26760 26808 26874
intro 26875
dne 26876
subst 26727 26729 26733 26759 26877
intro 26878
gen 26879
mp 26719 26722 26880
intro 26881
mp 26709 4479 26882
intro 26883
gen 26884
mp 26622 4479 26885
intro 26886
dne 26887
mp 26693 4479 26888
intro 26889
gen 26890
mp 26625 26682 26891
intro 26892
dne 26893
mp 26618 4479 26894
intro 26895
gen 26896
mp 26567 26607 26897
intro 26898
dne 26899
intro 26900
intro 26901
gen 26902
mp 26581 26603 26903
mp 26570 26573 26904
intro 26905
intro 26906
gen 26907
gen 26908
mp 552 26563 26909
intro 26910
s 163
* 17 26912
+ 26913 5
* 127 26914
s 26915
= 26916 1
* 17 17
* 5 26918
* 1 26919
+ 1405 8636
+ 26920 26921
+ 51 26922
s 462
* 26924 26912
= 1 26925
= 26925 1
+ 51 8636
+ 51 1405
* 26928 26929
+ 51 2203
+ 51 11910
* 26931 26932
= 26933 1
+ 26920 8636
+ 26929 26935
* 5 25663
+ 26937 2203
+ 26932 26938
= 26939 1
+ 1405 26935
+ 51 26941
+ 11910 26938
+ 51 26943
= 26944 328
+ 26937 1
+ 11910 26946
+ 11910 1
+ 26937 26948
= 26947 26949
+ 2198 8
+ 2198 1
+ 5 26952
= 26951 26953
all 26954
spec 34 1405 4479
spec 26955 26920 26956
spec 26950 8636 26957
refl 26942
law 26959
subst 26945 26941 26922 26958 26960
+ 26932 1
+ 51 26948
= 26962 26963
+ 25230 1
= 26965 26469
all 26966
spec 23 51 4479
spec 26967 1405 26968
spec 26964 26935 26969
subst 26940 26942 26923 26961 26970
* 51 26929
* 8636 26929
+ 26972 26973
* 51 26932
* 2203 26932
+ 26975 26976
= 26977 1
+ 26929 26973
+ 26932 26976
= 26980 26962
= 26976 1
+ 8636 26920
+ 2203 1
+ 1 2203
= 26984 26985
spec 15 8636 4479
spec 26986 26920 26987
* 8636 1405
+ 25956 26989
* 2203 51
* 2203 11910
+ 26991 26992
= 26993 1
+ 8636 26989
+ 2203 26992
= 26996 26984
= 26992 1
* 1 26918
* 5 26999
* 5 25662
* 17 27001
= 27002 1
* 64 26918
spec 11938 26918 11940
* 59 26918
* 69 25662
* 1 25662
= 27007 27008
refl 27006
law 27010
subst 27009 59 64 11948 27011
= 1 27007
spec 84 26918 11953
subst 27013 27006 27000 27014 27011
subst 27003 27006 27004 27012 27015
subst 27003 27004 26920 27005 27016
* 17 1405
* 5 27018
* 127 11910
* 17 27020
= 27021 70
= 27020 1
* 1405 17
spec 12924 17 12925
* 70 17
* 163 127
= 27027 1243
refl 27026
law 27029
subst 27028 70 1405 12565 27030
= 1 27027
spec 7554 17 12934
subst 27032 27026 27018 27033 27030
subst 27023 27026 27024 27031 27034
subst 27023 27024 26999 27025 27035
refl 27019
law 27037
subst 27022 27018 26999 27036 27038
spec 8640 1405 8641
subst 26998 27019 27000 27039 27040
subst 26998 27000 26920 27017 27041
refl 26995
law 27043
subst 26997 26989 26920 27042 27044
+ 1 26992
= 26993 27046
spec 53 8636 4479
refl 26990
law 27049
subst 27047 25956 8636 27048 27050
subst 26994 26995 26983 27045 27051
* 2203 328
+ 26991 8638
= 27053 27054
* 11931 8
+ 12916 12944
= 27056 27057
all 27058
spec 74 8636 4479
spec 27059 51 27060
spec 27055 1405 27061
subst 26982 26990 26983 27052 27062
subst 26982 26983 26935 26988 27063
refl 26979
law 27065
subst 26981 26973 26935 27064 27066
+ 1 26976
= 26977 27068
= 26975 1
* 51 51
* 51 1405
+ 27071 27072
* 51 11910
+ 27071 27074
= 27075 1
+ 51 27072
+ 51 27074
= 27078 328
spec 56 1405 4479
refl 27077
law 27081
subst 27079 27072 1405 27080 27082
+ 1 27074
= 27075 27084
spec 56 51 4479
refl 27073
law 27087
subst 27085 27071 51 27086 27088
subst 27076 27077 26929 27083 27089
* 51 328
+ 27071 55
= 27091 27092
spec 26438 51 26439
spec 27093 1405 27094
subst 27070 27073 26929 27090 27095
refl 26974
law 27097
subst 27069 26972 26929 27096 27098
subst 26978 26979 26936 27067 27099
* 26931 1
+ 55 8638
= 27101 27102
spec 25234 8636 25235
spec 27103 26929 27104
subst 26934 26974 26936 27100 27105
subst 26934 26936 26923 26971 27106
* 26928 511
* 26931 26912
= 27109 27101
= 26912 1
+ 1405 51
+ 1 11910
= 26948 27113
spec 15 1405 4479
spec 27114 51 27115
s 1405
+ 11910 51
= 1 27118
= 27118 1
s 18565
+ 11910 0
s 27122
= 27123 208
refl 27121
law 27125
subst 27124 18565 1405 18567 27126
addS 1405 0
law 27128
subst 27120 27121 27117 27127 27129
refl 27112
law 27131
subst 27119 27112 27117 27130 27132
= 26912 208
refl 511
law 27135
subst 27134 70 1405 12565 27136
subst 27111 27117 27112 27133 27137
subst 27111 27112 26929 27116 27138
refl 27108
law 27140
subst 27110 511 26929 27139 27141
* 1 26912
= 26925 27143
= 26924 1
+ 8636 51
spec 26986 51 26987
s 8636
+ 2203 51
= 1 27149
= 27149 1
+ 8636 0
s 27152
+ 2203 0
s 27154
= 27155 208
add0 8636
law 27157
refl 27153
law 27159
subst 27156 27152 8636 27158 27160
addS 8636 0
law 27162
subst 27151 27153 27148 27161 27163
refl 27146
law 27165
subst 27150 27146 27148 27164 27166
= 26924 208
refl 516
law 27169
subst 27168 69 8636 8649 27170
subst 27145 27148 27146 27167 27171
subst 27145 27146 26928 27147 27172
refl 517
law 27174
subst 27144 516 26928 27173 27175
subst 26927 27108 26930 27142 27176
subst 26927 26930 26923 27107 27177
subst 26926 517 26923 27178 27175
+ 26922 51
+ 11910 2203
+ 26937 27181
+ 27182 51
= 27183 1
+ 51 26921
+ 26920 27185
+ 26937 328
+ 51 26946
= 27187 27188
* 17 25684
+ 27190 8
+ 27190 1
+ 5 27192
= 27191 27193
all 27194
spec 34 26920 4479
spec 27195 51 27196
spec 27189 26921 27197
+ 26921 51
+ 26920 27199
+ 27181 51
+ 26937 27201
= 27202 26946
= 27201 1
+ 1405 26928
+ 11910 328
= 27206 26963
spec 26955 51 26956
spec 27207 8636 27208
+ 1405 27146
+ 11910 27149
= 27211 26948
refl 27210
law 27213
subst 27212 27146 26928 27147 27214
+ 27181 1
+ 11910 26984
= 27216 27217
+ 2198 5
+ 27219 1
= 27220 26951
all 27221
spec 23 1405 4479
spec 27222 8636 27223
spec 27218 51 27224
subst 27204 27210 27205 27215 27225
subst 27204 27205 27185 27209 27226
refl 27200
law 27228
subst 27203 27199 27185 27227 27229
+ 27182 1
+ 26937 27216
= 27231 27232
+ 27190 5
+ 27234 1
= 27235 27191
all 27236
spec 23 26920 4479
spec 27237 26921 27238
spec 27233 51 27239
subst 27184 27200 27186 27230 27240
subst 27184 27186 26923 27198 27241
s 26922
= 1 27183
+ 26922 0
s 27245
+ 27182 0
s 27247
= 27248 208
add0 26922
law 27250
refl 27246
law 27252
subst 27249 27245 26922 27251 27253
addS 26922 0
law 27255
subst 27184 27246 27243 27254 27256
refl 27180
law 27258
subst 27244 27180 27243 27257 27259
= 26916 208
= 26915 1
* 1 8636
+ 27263 5
+ 1 27264
* 17 27265
+ 11926 17
+ 5 27267
* 127 27268
= 27269 1
* 17 27264
+ 70 27271
* 127 27267
+ 163 27273
= 27274 1
+ 1405 27271
+ 11910 27273
= 27277 26948
= 27273 1
* 17 27263
+ 27280 69
* 127 11926
+ 27282 462
= 27283 1
+ 26920 69
+ 26937 462
= 27286 26946
refl 27285
law 27288
subst 27287 69 8636 8649 27289
+ 1 462
= 27283 27291
= 27282 1
* 17 8636
* 1 27294
* 5 26337
= 27296 59
= 26337 1
* 8636 17
spec 8640 17 8641
* 69 17
= 26343 1243
refl 27301
law 27303
subst 27302 69 8636 8649 27304
= 1 26343
spec 8655 17 8661
subst 27306 27301 27294 27307 27304
subst 27298 27301 27299 27305 27308
subst 27298 27299 26919 27300 27309
refl 27295
law 27311
subst 27297 27294 26919 27310 27312
* 1405 8636
spec 12924 8636 12925
* 70 8636
* 163 2203
= 27317 11929
refl 27316
law 27319
subst 27318 70 1405 12565 27320
= 1 27317
spec 7554 8636 12934
subst 27322 27316 27280 27323 27320
subst 27293 27316 27314 27321 27324
subst 27293 27314 27295 27315 27325
subst 27293 27295 26920 27313 27326
refl 27281
law 27328
subst 27292 27280 26920 27327 27329
subst 27284 27285 26935 27290 27330
+ 11926 1
* 127 27332
+ 27282 370
= 27333 27334
spec 25871 27263 25872
spec 27335 5 27336
subst 27279 27281 26935 27331 27337
refl 27276
law 27339
subst 27278 27271 26935 27338 27340
+ 1 27273
= 27274 27342
refl 27272
law 27344
subst 27343 70 1405 12565 27345
subst 27275 27276 26941 27341 27346
spec 25871 1 25872
spec 25085 27264 27348
subst 27270 27272 26941 27347 27349
subst 27270 26941 26922 26958 27350
= 26915 370
= 26914 1
+ 27264 1
+ 27267 5
= 27355 1
+ 27263 13
+ 11926 8
+ 5 27332
= 27358 27359
* 17 11931
+ 27361 8
+ 27361 1
+ 5 27363
= 27362 27364
all 27365
spec 34 27263 4479
spec 27366 1 27367
spec 27360 5 27368
+ 27263 8
+ 11926 18
= 27371 27332
refl 27370
law 27373
subst 27372 8 13 15194 27374
+ 27267 1
+ 11926 25
= 27376 27377
+ 27361 5
+ 27379 1
= 27380 27362
all 27381
spec 23 27263 4479
spec 27382 5 27383
spec 27378 1 27384
subst 27356 27370 27357 27375 27385
subst 27356 27357 27265 27369 27386
= 26914 13
= 26913 1
* 5 26929
* 17 26932
= 27391 1
+ 5 27263
spec 13587 27263 13588
* 5 1405
+ 25070 27395
* 17 11910
+ 12478 27397
= 27398 1
+ 5 27395
+ 17 27397
= 27401 25
= 27397 1
* 64 17
spec 11938 17 11940
* 59 17
* 69 127
= 27407 1243
refl 27406
law 27409
subst 27408 59 64 11948 27410
= 1 27407
spec 84 17 11953
subst 27412 27406 27395 27413 27410
subst 27403 27406 27404 27411 27414
subst 27403 27404 27263 27405 27415
refl 27400
law 27417
subst 27402 27395 27263 27416 27418
+ 1 27397
= 27398 27420
refl 27396
law 27422
subst 27421 25070 5 17782 27423
subst 27399 27400 27393 27419 27424
spec 25101 1405 25102
subst 27392 27396 27393 27425 27426
subst 27392 27393 27264 27394 27427
= 26913 70
refl 512
law 27430
subst 27429 511 26929 27139 27431
subst 27389 27390 27264 27428 27432
refl 513
law 27434
subst 27388 512 27264 27433 27435
subst 27353 27354 27265 27387 27436
refl 514
law 27438
subst 27352 513 27265 27437 27439
subst 27262 27266 26922 27351 27440
refl 515
law 27442
subst 27261 514 26922 27441 27443
subst 26917 27243 27180 27260 27444
subst 26917 27180 26923 27242 27445
subst 26917 26923 517 27179 27446
gen 27447
gen 27448
gen 27449
mp 521 26911 27450
intro 27451
* 21832 5
* 22445 1
s 27454
= 27453 27455
imp 27456 89
all 27457
imp 27458 89
imp 27459 89
all 27460
imp 27461 89
= 58 285
imp 27463 89
all 27464
spec 23193 208 4479
spec 356 1 4479
mp 356 27466 27467
= 128 142
imp 27469 89
all 27470
imp 27471 89
spec 13102 127 13115
+ 208 5
= 27474 17
spec 530 5 4479
+ 6 17
= 27477 1
+ 51 13
+ 183 5
= 1 27480
= 27480 1
+ 18045 5
= 27483 1
+ 51 18
= 27485 328
refl 26469
law 27487
subst 27486 8 13 15194 27488
+ 18045 1
+ 51 25
= 27490 27491
spec 26967 5 26968
spec 27492 1 27493
subst 27484 26469 27479 27489 27494
= 27480 13
= 183 1
spec 13587 51 13588
= 1 18065
= 18065 1
= 18070 208
refl 21005
law 27502
subst 27501 14268 5 14270 27503
addS 5 0
law 27505
subst 27500 21005 6 27504 27506
refl 21001
law 27508
subst 27499 21001 6 27507 27509
subst 27497 21001 25230 27498 27510
refl 7
law 27512
subst 27496 6 25230 27511 27513
subst 27482 26965 27479 27495 27514
subst 27481 7 27479 27515 27513
+ 328 5
spec 26967 1 26968
spec 26966 5 27518
= 27477 42
refl 27474
law 27521
subst 27520 208 328 21025 27522
subst 27478 27517 27479 27519 27523
subst 27478 27479 7 27516 27524
subst 27478 7 17 4479 27525
mp 27475 27476 27526
intro 27527
mp 532 27473 27528
mp 27472 27529 4479
mp 1145 27468 27530
* 23335 5
s 26834
= 27532 27533
imp 27534 89
all 27535
imp 27536 89
imp 27537 89
all 27538
imp 27539 89
* 21832 1
* 21831 21831
* 21831 27542
s 27543
= 27541 27544
imp 27545 89
all 27546
= 328 21831
imp 27548 89
all 27549
imp 27550 89
spec 460 489 4479
= 328 672
imp 27553 89
all 27554
imp 27555 89
imp 361 27556
imp 18716 27557
spec 368 183 4479
spec 27558 285 27559
mp 18712 27560 24634
mp 3315 27561 4479
mp 27551 27552 27562
* 667 794
s 27564
* 27565 5
s 26819
= 27566 27567
imp 27568 89
all 27569
imp 27570 89
imp 27571 89
all 27572
imp 27573 89
* 322 17
* 322 23334
* 27575 27576
+ 27577 5
* 23335 27578
= 27579 27533
imp 27580 89
all 27581
imp 27582 89
* 412 21831
* 7838 27584
+ 27585 1
spec 27572 27586 4479
* 21832 27586
* 22445 27585
s 27589
= 27588 27590
spec 27581 27585 4479
= 27579 1
* 21832 27585
+ 27594 27541
* 23335 27577
+ 27596 27532
= 27597 1
+ 27594 27544
* 23334 23334
* 23334 27600
s 27601
+ 27596 27602
= 27603 1
* 622 27585
s 27605
+ 27594 27606
* 22383 27577
s 27608
+ 27596 27609
= 27610 1
+ 21832 622
* 27612 27585
s 27613
+ 23335 22383
* 27615 27577
s 27616
* 1 27577
s 27618
= 27617 27619
= 1 22474
= 22474 1
+ 412 183
* 27623 621
s 27624
+ 322 412
* 27626 628
s 27627
= 27628 1
+ 21831 622
s 27630
= 1 27615
+ 23335 1
+ 23334 1
s 27634
= 27633 27635
spec 11 21831 4479
spec 27636 622 27637
refl 27612
law 27639
subst 27632 27612 27631 27638 27640
= 27628 208
* 27626 1
+ 675 417
= 27643 27644
+ 667 5
* 27646 1
+ 23920 59
= 27647 27648
all 27649
spec 80 412 4479
spec 27650 183 27651
spec 27645 621 27652
refl 27625
law 27654
subst 27642 27624 27630 27653 27655
subst 27629 27631 27612 27641 27656
s 14362
= 22474 27658
+ 412 17
s 27660
= 1 27626
addS 412 17
law 27663
refl 27623
law 27665
subst 27662 27623 27661 27664 27666
= 667 208
+ 322 127
= 1 27669
refl 27660
law 27671
subst 27670 27660 142 4479 27672
refl 322
law 27674
subst 27668 142 27660 27673 27675
subst 25241 27661 27623 27667 27676
refl 22445
law 27678
subst 27659 322 27623 27677 27679
subst 27622 27625 27612 27657 27680
subst 27621 22445 27612 27681 27679
refl 27614
law 27683
subst 27620 27612 22445 27682 27684
+ 27594 27605
s 27686
+ 27596 27608
s 27688
= 27689 208
= 1 27616
* 27615 1
* 23335 1
* 22383 1
+ 27693 27694
= 27692 27695
+ 27565 5
* 27697 1
* 27565 1
+ 27699 59
= 27698 27700
all 27701
spec 80 21832 4479
spec 27702 622 27703
spec 27696 27585 27704
refl 27613
law 27706
subst 27691 27613 27686 27705 27707
refl 27687
law 27709
subst 27690 27686 27613 27708 27710
addS 27594 27605
law 27712
subst 27611 27687 27614 27711 27713
subst 27611 27614 27590 27685 27714
+ 27596 208
= 27603 27716
= 1 27608
= 27608 1
* 183 7838
* 621 27584
* 27720 27721
* 628 27576
* 1 27723
= 27724 27601
* 412 27575
= 1 27726
= 27726 1
* 412 18783
* 412 17
* 322 27730
= 27731 675
refl 27729
law 27733
subst 27732 18783 621 4479 27734
+ 11926 11910
+ 8636 27736
+ 5 27737
= 1 27731
= 27731 1
+ 5 8636
* 18047 27741
* 18092 25665
= 27743 1
+ 27741 27736
+ 25665 1
+ 17 26984
= 27746 27747
spec 24978 8636 24979
spec 27748 27736 27749
* 51 27741
* 127 27741
+ 27751 27752
* 51 25665
* 142 25665
+ 27754 27755
= 27756 1
+ 27741 27752
+ 25665 27755
= 27759 27746
= 27755 1
+ 11910 11926
+ 1 2198
= 26952 27763
spec 15 11910 4479
spec 27764 11926 27765
* 127 8636
+ 163 27767
* 142 2203
+ 161 27769
= 27770 1
+ 11910 27767
+ 2198 27769
= 27773 26952
= 27769 1
* 5 462
* 17 1451
= 27777 70
refl 27776
law 27779
subst 27778 462 2203 11969 27780
* 11910 17
spec 12003 17 12004
* 163 17
* 161 127
= 27785 1243
refl 27784
law 27787
subst 27786 163 11910 17248 27788
= 1 27785
spec 17254 17 17255
subst 27790 27784 27767 27791 27788
subst 27775 27784 27782 27789 27792
subst 27775 27782 27776 27783 27793
subst 27775 27776 11926 27781 27794
refl 27772
law 27796
subst 27774 27767 11926 27795 27797
+ 1 27769
= 27770 27799
refl 27768
law 27801
subst 27800 163 11910 17248 27802
subst 27771 27772 27762 27798 27803
* 142 25
+ 161 1006
= 27805 27806
* 285 8
+ 2012 1417
= 27808 27809
all 27810
spec 74 127 4479
spec 27811 5 27812
spec 27807 8636 27813
subst 27761 27768 27762 27804 27814
subst 27761 27762 27736 27766 27815
refl 27758
law 27817
subst 27760 27752 27736 27816 27818
+ 1 27755
= 27756 27820
= 27754 1
* 51 8636
+ 251 27823
+ 19812 26413
= 27825 1
+ 5 27823
+ 17 26413
= 27828 25
spec 56 8636 4479
refl 27827
law 27831
subst 27829 27823 8636 27830 27832
+ 1 26413
= 27825 27834
refl 27824
law 27836
subst 27835 251 5 26427 27837
subst 27826 27827 27741 27833 27838
spec 26434 8636 26440
subst 27822 27824 27741 27839 27840
refl 27753
law 27842
subst 27821 27751 27741 27841 27843
subst 27757 27758 27745 27819 27844
spec 26534 27741 26535
subst 27744 27753 27745 27845 27846
subst 27744 27745 27738 27750 27847
* 18047 18783
* 18092 27730
= 27850 26532
= 27730 1
* 18045 5
* 18047 17
= 27854 1
+ 251 69
+ 19812 462
= 27857 1
+ 5 69
+ 17 462
= 27860 25
refl 27859
law 27862
subst 27861 69 8636 8649 27863
= 27857 27291
refl 27856
law 27866
subst 27865 251 5 26427 27867
subst 27858 27859 27741 27864 27868
= 26514 26517
spec 25234 17 25235
spec 27870 5 27871
subst 27855 27856 27741 27869 27872
= 27730 1405
refl 18783
law 27875
subst 27874 183 18045 18082 27876
subst 27852 27853 27741 27873 27877
refl 27849
law 27879
subst 27851 18783 27741 27878 27880
* 1 27730
= 27731 27882
subst 27883 412 18047 26019 27734
subst 27740 27849 27742 27881 27884
subst 27740 27742 27738 27848 27885
subst 27739 27729 27738 27886 27734
+ 5 11910
* 18045 27888
+ 17 2198
* 18047 27890
= 27891 1
+ 8636 11926
+ 27888 27893
+ 2203 27361
+ 27890 27895
= 27896 1
+ 11910 27893
+ 5 27898
+ 2198 27895
+ 17 27900
= 27901 25
= 27900 1
+ 8636 27762
+ 2198 27361
+ 2203 27905
= 27906 26984
refl 27904
law 27908
subst 27907 27762 27736 27766 27909
+ 2198 26984
+ 2203 26952
= 27911 27912
+ 901 8
+ 901 1
+ 5 27915
= 27914 27916
all 27917
spec 34 11910 4479
spec 27918 8636 27919
spec 27913 11926 27920
subst 27903 27904 27737 27910 27921
refl 27899
law 27923
subst 27902 27898 27737 27922 27924
+ 27890 1
+ 17 26952
= 27926 27927
spec 24978 11910 24979
spec 27928 27893 27929
subst 27897 27899 27738 27925 27930
* 51 27888
* 17 27888
+ 27932 27933
* 51 27890
* 127 27890
+ 27935 27936
= 27937 1
+ 27888 27933
+ 27890 27936
= 27940 27926
= 27936 1
+ 69 27397
* 127 2198
+ 462 27944
= 27945 1
+ 8636 27397
+ 2203 27944
= 27948 26984
= 27944 1
* 8636 127
spec 8640 127 8641
* 462 142
= 27953 11966
refl 27407
law 27955
subst 27954 69 8636 8649 27956
= 1 27953
spec 8655 127 8661
subst 27958 27407 27397 27959 27956
subst 27950 27407 27951 27957 27960
subst 27950 27951 11926 27952 27961
refl 27947
law 27963
subst 27949 27397 11926 27962 27964
+ 1 27944
= 27945 27966
refl 27943
law 27968
subst 27967 69 8636 8649 27969
subst 27946 27947 27893 27965 27970
* 127 25
+ 462 370
= 27972 27973
spec 25871 5 25872
spec 27974 11910 27975
subst 27942 27943 27893 27971 27976
refl 27939
law 27978
subst 27941 27933 27893 27977 27979
+ 1 27936
= 27937 27981
= 27935 1
+ 251 27074
* 51 2198
+ 19812 27985
= 27986 1
+ 5 27074
+ 17 27985
= 27989 25
spec 56 11910 4479
refl 27988
law 27992
subst 27990 27074 11910 27991 27993
+ 1 27985
= 27986 27995
refl 27984
law 27997
subst 27996 251 5 26427 27998
subst 27987 27988 27888 27994 27999
spec 26434 11910 26440
subst 27983 27984 27888 28000 28001
refl 27934
law 28003
subst 27982 27932 27888 28002 28004
subst 27938 27939 27894 27980 28005
spec 27870 27888 27871
subst 27892 27934 27894 28006 28007
subst 27892 27894 27738 27931 28008
* 18045 7838
* 18047 27575
= 28011 26514
= 27575 1
* 18047 5
* 18092 17
= 28015 1
+ 251 163
+ 19812 161
= 28018 1
+ 5 163
+ 17 161
= 28021 25
refl 28020
law 28023
subst 28022 163 11910 17248 28024
+ 1 161
= 28018 28026
refl 28017
law 28028
subst 28027 251 5 26427 28029
subst 28019 28020 27888 28025 28030
spec 26534 5 26535
subst 28016 28017 27888 28031 28032
= 27575 1405
refl 7838
law 28035
subst 28034 412 18047 26019 28036
subst 28013 28014 27888 28033 28037
refl 28010
law 28039
subst 28012 7838 27888 28038 28040
* 1 27575
= 27726 28042
refl 27720
law 28044
subst 28043 183 18045 18082 28045
subst 27728 28010 27889 28041 28046
subst 27728 27889 27738 28009 28047
subst 27728 27738 27729 27887 28048
subst 27728 27729 21831 27735 28049
subst 27727 27720 21831 28050 28045
* 23334 1
= 28052 27601
= 1 27723
= 27723 1
* 621 412
* 28056 21831
* 628 322
* 28058 23334
* 1 23334
= 28059 28060
spec 14363 412 14364
refl 28057
law 28063
subst 28061 28056 21831 28062 28064
= 1 28059
* 28058 1
* 628 675
= 28067 28068
spec 14386 412 14387
spec 28069 21831 28070
subst 28066 28057 27721 28071 28064
subst 28055 28057 27542 28065 28072
refl 27721
law 28074
subst 28054 27721 27542 28073 28075
refl 27543
law 28077
subst 28053 27542 27721 28076 28078
subst 27725 21831 27720 28051 28079
* 27575 1
* 22383 28081
* 27726 2337
= 28082 28083
* 22429 59
* 672 3062
= 28085 28086
all 28087
* 19726 59
* 967 70
= 28089 28090
all 28091
all 28092
spec 468 183 4479
spec 28093 621 28094
spec 28088 7838 28095
spec 28084 27584 28096
subst 27719 27722 27543 28080 28097
refl 27605
law 28099
subst 27718 27605 27543 28098 28100
refl 27599
law 28102
subst 27717 27543 27605 28101 28103
subst 27604 27607 27590 27715 28104
+ 27596 1
= 27597 28106
refl 27595
law 28108
subst 28107 27541 27544 4479 28109
subst 27598 27599 27590 28105 28110
+ 27577 1
* 23335 28112
+ 27596 27693
= 28113 28114
* 27565 8
+ 27566 27699
= 28116 28117
all 28118
spec 74 21832 4479
spec 28119 27585 28120
spec 28115 1 28121
subst 27593 27595 27590 28111 28122
mp 27591 27592 28123
intro 28124
mp 27583 27587 28125
intro 28126
mp 27574 4479 28127
intro 28128
gen 28129
mp 27547 27563 28130
intro 28131
dne 28132
mp 27540 4479 28133
intro 28134
gen 28135
mp 27465 27531 28136
intro 28137
dne 28138
mp 27462 4479 28139
intro 28140
gen 28141
mp 348 4479 28142
intro 28143
dne 28144
intro 28145
intro 28146
intro 28147
intro 28148
gen 28149
gen 28150
gen 28151
gen 28152
mp 510 27452 28153
intro 28154
* 1451 69
= 28156 1
* 127 83
* 127 69
* 142 28159
= 28160 1
* 127 11937
* 161 163
= 1 28163
spec 17254 70 17255
refl 464
law 28166
subst 28164 464 28162 28165 28167
= 28160 1006
= 28159 1
* 17 163
= 1 28171
= 28171 1
= 28171 70
refl 11937
law 28175
subst 28174 70 1405 12565 28176
subst 28173 27395 27263 27416 28177
subst 28172 11937 27263 28178 28176
* 17 64
= 27767 1
= 27776 59
refl 2433
law 28183
subst 28182 69 8636 8649 28184
* 1405 5
spec 12924 5 12925
* 70 5
= 27784 1405
refl 28188
law 28190
subst 28189 70 1405 12565 28191
= 1 27784
spec 7554 5 12934
subst 28193 28188 28180 28194 28191
subst 28181 28188 28186 28192 28195
subst 28181 28186 2433 28187 28196
subst 28181 2433 27263 28185 28197
= 28159 370
refl 83
law 28200
subst 28199 59 64 11948 28201
subst 28170 28180 27263 28198 28202
subst 28170 27263 11937 28179 28203
refl 28158
law 28205
subst 28169 83 11937 28204 28206
subst 28161 28162 464 28168 28207
spec 26351 59 26352
subst 28157 28158 464 28208 28209
gen 28210
gen 28211
gen 28212
gen 28213
mp 469 28155 28214
intro 28215
* 17 26918
s 28217
= 18786 28218
imp 28219 89
all 28220
imp 28221 89
s 59
* 6 28223
= 28224 455
spec 28220 28223 4479
s 64
* 208 28227
* 1 1
* 1 28229
s 28230
= 28228 28231
* 6 5
s 28233
* 22065 28234
= 28235 1
+ 28229 28230
+ 28229 28237
+ 28229 28238
+ 1 28239
+ 1 28240
+ 1 28241
+ 51 28242
+ 51 28243
* 208 208
* 208 28245
s 28246
* 6 6
* 6 28248
s 28249
= 1 28250
= 28250 1
+ 28243 51
+ 453 454
+ 453 28254
+ 453 28255
+ 5 28256
+ 5 28257
+ 5 28258
+ 51 28259
+ 28260 51
= 28261 1
+ 28242 51
+ 51 28263
+ 28259 51
+ 51 28265
= 28266 328
= 28265 1
+ 51 28241
+ 1 28269
spec 26470 28241 26472
+ 28241 51
+ 1 28272
+ 28258 51
+ 5 28274
= 28275 8
= 28274 1
+ 51 28240
+ 1 28278
spec 26470 28240 26472
+ 28240 51
+ 1 28281
+ 28257 51
+ 5 28283
= 28284 8
= 28283 1
+ 51 28239
+ 1 28287
spec 26470 28239 26472
+ 28239 51
+ 1 28290
+ 28256 51
+ 5 28292
= 28293 8
= 28292 1
+ 51 28238
+ 28229 28296
+ 453 328
+ 453 1
+ 51 28299
= 28298 28300
+ 26918 8
+ 26918 1
+ 5 28303
= 28302 28304
all 28305
spec 34 28229 4479
spec 28306 51 28307
spec 28301 28238 28308
+ 28238 51
+ 28229 28310
+ 28255 51
+ 453 28312
= 28313 28299
= 28312 1
+ 51 28237
+ 28229 28316
spec 28301 28237 28308
+ 28237 51
+ 28229 28319
+ 28254 51
+ 453 28321
= 28322 28299
= 28321 1
+ 51 28230
+ 28229 28325
spec 28301 28230 28308
+ 28230 51
+ 28229 28328
+ 454 51
+ 453 28330
= 28331 28299
+ 454 1
+ 1 454
= 28333 28334
spec 15 28230 4479
spec 28335 51 28336
refl 28329
law 28338
subst 28332 28328 28325 28337 28339
+ 28254 1
+ 453 28333
= 28341 28342
+ 26918 5
+ 28344 1
= 28345 28302
all 28346
spec 23 28229 4479
spec 28347 28230 28348
spec 28343 51 28349
subst 28324 28329 28326 28340 28350
subst 28324 28326 28316 28327 28351
refl 28320
law 28353
subst 28323 28319 28316 28352 28354
+ 28255 1
+ 453 28341
= 28356 28357
spec 28347 28237 28348
spec 28358 51 28359
subst 28315 28320 28317 28355 28360
subst 28315 28317 28296 28318 28361
refl 28311
law 28363
subst 28314 28310 28296 28362 28364
+ 28256 1
+ 453 28356
= 28366 28367
spec 28347 28238 28348
spec 28368 51 28369
subst 28295 28311 28297 28365 28370
subst 28295 28297 28287 28309 28371
refl 28291
law 28373
subst 28294 28290 28287 28372 28374
+ 28257 1
+ 5 28366
= 28376 28377
spec 22 28239 25020
spec 28378 51 28379
subst 28286 28291 28288 28375 28380
subst 28286 28288 28278 28289 28381
refl 28282
law 28383
subst 28285 28281 28278 28382 28384
+ 28258 1
+ 5 28376
= 28386 28387
spec 22 28240 25020
spec 28388 51 28389
subst 28277 28282 28279 28385 28390
subst 28277 28279 28269 28280 28391
refl 28273
law 28393
subst 28276 28272 28269 28392 28394
+ 28259 1
+ 5 28386
= 28396 28397
spec 22 28241 25020
spec 28398 51 28399
subst 28268 28273 28270 28395 28400
subst 28268 28270 28243 28271 28401
refl 28264
law 28403
subst 28267 28263 28243 28402 28404
+ 28260 1
+ 51 28396
= 28406 28407
spec 26967 28242 26968
spec 28408 51 28409
subst 28262 28264 28244 28405 28410
s 28243
= 1 28261
+ 28243 0
s 28414
+ 28260 0
s 28416
= 28417 208
add0 28243
law 28419
refl 28415
law 28421
subst 28418 28414 28243 28420 28422
addS 28243 0
law 28424
subst 28262 28415 28412 28423 28425
refl 28253
law 28427
subst 28413 28253 28412 28426 28428
= 28250 208
= 28249 1
+ 1 28229
+ 1 28432
+ 51 28433
* 328 28434
+ 5 453
+ 5 28436
+ 51 28437
* 25230 28438
= 28439 1
+ 1 28238
+ 28434 28441
+ 5 28255
+ 28438 28443
= 28444 1
+ 28433 28441
+ 51 28446
+ 28437 28443
+ 51 28448
= 28449 328
= 28448 1
+ 28432 28441
+ 1 28452
+ 28436 28443
+ 5 28454
= 28455 8
= 28454 1
+ 28229 28441
+ 1 28458
+ 453 28443
+ 5 28460
= 28461 8
+ 453 8
+ 5 28299
= 28463 28464
spec 28306 1 28307
spec 28465 28238 28466
refl 28459
law 28468
subst 28462 28458 28240 28467 28469
+ 28436 1
= 28471 28464
spec 22 28229 25020
spec 28472 28441 28473
subst 28457 28459 28241 28470 28474
refl 28453
law 28476
subst 28456 28452 28241 28475 28477
+ 28437 1
+ 5 28471
= 28479 28480
spec 22 28432 25020
spec 28481 28441 28482
subst 28451 28453 28242 28478 28483
refl 28447
law 28485
subst 28450 28446 28242 28484 28486
+ 28438 1
+ 51 28479
= 28488 28489
spec 26967 28433 26968
spec 28490 28441 28491
subst 28445 28447 28243 28487 28492
* 51 28434
* 1 28434
+ 28494 28495
* 51 28438
* 5 28438
+ 28497 28498
= 28499 1
+ 28434 28495
+ 28438 28498
= 28502 28488
= 28498 1
* 1 28433
+ 52 28505
* 5 28437
+ 25070 28507
= 28508 1
+ 1 28505
+ 5 28507
= 28511 8
= 28507 1
* 1 28432
+ 28229 28514
* 5 28436
+ 453 28516
= 28517 28299
* 5 8
+ 453 59
= 28519 28520
spec 73 1 25122
spec 28521 28229 28522
refl 28515
law 28524
subst 28518 28514 28237 28523 28525
spec 28521 28432 28522
subst 28513 28515 28238 28526 28527
refl 28510
law 28529
subst 28512 28505 28238 28528 28530
+ 1 28507
= 28508 28532
refl 28506
law 28534
subst 28533 52 1 25130 28535
subst 28509 28510 28441 28531 28536
spec 25137 28433 25138
subst 28504 28506 28441 28537 28538
refl 28501
law 28540
subst 28503 28495 28441 28539 28541
+ 1 28498
= 28499 28543
= 28497 1
* 51 28433
+ 27071 28546
* 51 28437
+ 27071 28548
= 28549 1
+ 51 28546
+ 51 28548
= 28552 328
= 28548 1
* 51 28432
+ 55 28555
* 51 28436
+ 251 28557
= 28558 1
+ 1 28555
+ 5 28557
= 28561 8
= 28557 1
* 51 28229
+ 55 28564
* 51 453
+ 251 28566
= 28567 1
+ 1 28564
+ 5 28566
= 28570 8
spec 56 28229 4479
refl 28569
law 28573
subst 28571 28564 28229 28572 28574
+ 1 28566
= 28567 28576
refl 28565
law 28578
subst 28577 55 1 20904 28579
subst 28568 28569 28432 28575 28580
spec 26438 1 26439
spec 26437 28229 28582
subst 28563 28565 28432 28581 28583
refl 28560
law 28585
subst 28562 28555 28432 28584 28586
+ 1 28557
= 28558 28588
refl 28556
law 28590
subst 28589 55 1 20904 28591
subst 28559 28560 28433 28587 28592
spec 26437 28432 28582
subst 28554 28556 28433 28593 28594
refl 28551
law 28596
subst 28553 28546 28433 28595 28597
+ 1 28548
= 28549 28599
refl 28547
law 28601
subst 28600 27071 51 27086 28602
subst 28550 28551 28434 28598 28603
spec 27093 28433 27094
subst 28545 28547 28434 28604 28605
refl 28496
law 28607
subst 28544 28494 28434 28606 28608
subst 28500 28501 28442 28542 28609
spec 25234 1 25235
spec 25233 28434 28611
subst 28440 28496 28442 28610 28612
subst 28440 28442 28243 28493 28613
* 328 28245
* 25230 28248
= 28616 25231
= 28248 1
* 328 328
* 25230 25230
= 28620 1
+ 328 28432
spec 26966 28432 27518
* 1 328
+ 27091 28624
* 51 25230
* 5 25230
+ 28626 28627
= 28628 1
+ 328 28624
+ 25230 28627
= 28631 26965
= 28627 1
+ 52 28229
+ 25070 453
+ 1 453
= 28635 28636
refl 28634
law 28638
subst 28637 52 1 25130 28639
spec 25137 1 25138
subst 28633 28634 28432 28640 28641
refl 28630
law 28643
subst 28632 28624 28432 28642 28644
+ 1 28627
= 28628 28646
= 28626 1
+ 27071 251
= 28649 1
+ 51 55
+ 51 251
= 28652 328
refl 28651
law 28654
subst 28653 55 1 20904 28655
+ 1 251
= 28649 28657
refl 27092
law 28659
subst 28658 27071 51 27086 28660
subst 28650 28651 328 28656 28661
spec 27093 1 27094
subst 28648 27092 328 28662 28663
refl 28625
law 28665
subst 28647 27091 328 28664 28666
subst 28629 28630 28622 28645 28667
spec 25233 328 28611
subst 28621 28625 28622 28668 28669
subst 28621 28622 28434 28623 28670
* 328 208
* 25230 6
= 28673 25231
refl 28672
law 28675
subst 28674 208 328 21025 28676
* 1 6
= 28248 28678
refl 28245
law 28680
subst 28679 208 328 21025 28681
subst 28618 28672 28619 28677 28682
subst 28618 28619 28434 28671 28683
refl 28615
law 28685
subst 28617 28245 28434 28684 28686
* 1 28248
= 28249 28688
refl 28246
law 28690
subst 28689 208 328 21025 28691
subst 28431 28615 28435 28687 28692
subst 28431 28435 28243 28614 28693
refl 28247
law 28695
subst 28430 28246 28243 28694 28696
subst 28252 28412 28253 28429 28697
subst 28252 28253 28244 28411 28698
subst 28251 28247 28244 28699 28696
+ 51 328
+ 51 28432
* 28701 28702
+ 51 25230
+ 51 28436
* 28704 28705
= 28706 1
+ 1 28441
+ 51 28708
+ 28702 28709
+ 5 28443
+ 51 28711
+ 28705 28712
= 28713 1
+ 28432 28709
+ 51 28715
+ 28436 28712
+ 51 28717
= 28718 328
= 28717 1
+ 28229 28709
+ 1 28721
+ 453 28712
+ 5 28723
= 28724 8
= 28723 1
+ 28229 28708
+ 51 28727
+ 453 28711
+ 51 28729
= 28730 328
= 28729 1
spec 28465 28441 28466
subst 28732 28459 28241 28470 28733
refl 28728
law 28735
subst 28731 28727 28241 28734 28736
spec 28301 28708 28308
subst 28726 28728 28269 28737 28738
refl 28722
law 28740
subst 28725 28721 28269 28739 28741
spec 28472 28709 28473
subst 28720 28722 28270 28742 28743
subst 28720 28270 28243 28271 28744
refl 28716
law 28746
subst 28719 28715 28243 28745 28747
+ 28705 1
+ 51 28471
= 28749 28750
spec 26967 28432 26968
spec 28751 28709 28752
subst 28714 28716 28244 28748 28753
* 51 28702
* 328 28702
+ 28755 28756
* 51 28705
* 25230 28705
+ 28758 28759
= 28760 1
+ 28702 28756
+ 28705 28759
= 28763 28749
= 28759 1
+ 1 28237
+ 28702 28766
+ 5 28254
+ 28705 28768
= 28769 1
+ 28432 28766
+ 51 28771
+ 28436 28768
+ 51 28773
= 28774 328
= 28773 1
+ 28229 28766
+ 1 28777
+ 453 28768
+ 5 28779
= 28780 8
spec 28465 28237 28466
refl 28778
law 28783
subst 28781 28777 28441 28782 28784
spec 28472 28766 28473
subst 28776 28778 28708 28785 28786
refl 28772
law 28788
subst 28775 28771 28708 28787 28789
spec 28751 28766 28752
subst 28770 28772 28709 28790 28791
* 1 28702
+ 28755 28793
* 5 28705
+ 28758 28795
= 28796 1
+ 28702 28793
+ 28705 28795
= 28799 28749
= 28795 1
+ 52 28514
+ 25070 28516
= 28803 1
+ 1 28514
+ 5 28516
= 28806 8
refl 28805
law 28808
subst 28807 28514 28237 28523 28809
+ 1 28516
= 28803 28811
refl 28802
law 28813
subst 28812 52 1 25130 28814
subst 28804 28805 28766 28810 28815
spec 25137 28432 25138
subst 28801 28802 28766 28816 28817
refl 28798
law 28819
subst 28800 28793 28766 28818 28820
+ 1 28795
= 28796 28822
= 28758 1
+ 27071 28555
+ 27071 28557
= 28826 1
+ 51 28555
+ 51 28557
= 28829 328
refl 28828
law 28831
subst 28830 28555 28432 28584 28832
= 28826 28588
refl 28825
law 28835
subst 28834 27071 51 27086 28836
subst 28827 28828 28702 28833 28837
spec 27093 28432 27094
subst 28824 28825 28702 28838 28839
refl 28794
law 28841
subst 28823 28755 28702 28840 28842
subst 28797 28798 28767 28821 28843
spec 25233 28702 28611
subst 28765 28794 28767 28844 28845
subst 28765 28767 28709 28792 28846
refl 28762
law 28848
subst 28764 28756 28709 28847 28849
+ 1 28759
= 28760 28851
refl 28757
law 28853
subst 28852 28755 28702 28840 28854
subst 28761 28762 28710 28850 28855
* 28704 1
+ 55 25231
= 28857 28858
spec 25234 328 25235
spec 28859 28702 28860
subst 28707 28757 28710 28856 28861
subst 28707 28710 28244 28754 28862
* 208 1
s 28864
* 28701 28865
* 28704 28234
= 28867 28857
= 28234 1
+ 28432 51
+ 28436 51
= 28871 1
+ 51 28229
+ 1 28873
spec 26470 28229 26472
+ 28229 51
+ 1 28876
+ 453 51
+ 5 28878
= 28879 8
= 28299 28636
spec 15 28229 4479
spec 28881 51 28882
refl 28877
law 28884
subst 28880 28876 28873 28883 28885
spec 28472 51 28473
subst 28872 28877 28874 28886 28887
subst 28872 28874 28702 28875 28888
s 28432
= 1 28871
+ 28432 0
s 28892
+ 28436 0
s 28894
= 28895 208
add0 28432
law 28897
refl 28893
law 28899
subst 28896 28892 28432 28898 28900
addS 28432 0
law 28902
subst 28872 28893 28890 28901 28903
refl 28870
law 28905
subst 28891 28870 28890 28904 28906
= 28234 208
= 28233 1
* 328 1
* 25230 5
= 28911 1
+ 55 28229
+ 251 453
= 28914 28636
refl 28913
law 28916
subst 28915 55 1 20904 28917
spec 25233 1 28611
subst 28912 28913 28432 28918 28919
= 28233 64
refl 28864
law 28922
subst 28921 208 328 21025 28923
subst 28909 28910 28432 28920 28924
refl 28865
law 28926
subst 28908 28864 28432 28925 28927
subst 28869 28890 28870 28907 28928
subst 28869 28870 28702 28889 28929
refl 28866
law 28931
subst 28868 28865 28702 28930 28932
* 1 28234
= 28235 28934
s 208
= 22065 1
+ 328 51
+ 25230 51
= 28939 1
+ 51 20998
+ 51 21001
= 28942 328
refl 28941
law 28944
subst 28943 20998 328 21000 28945
spec 26966 51 27518
subst 28940 28941 28701 28946 28947
s 328
= 1 28939
+ 328 0
s 28951
+ 25230 0
s 28953
= 28954 208
add0 328
law 28956
refl 28952
law 28958
subst 28955 28951 328 28957 28959
addS 328 0
law 28961
subst 28940 28952 28949 28960 28962
refl 28938
law 28964
subst 28950 28938 28949 28963 28965
= 22065 208
refl 28936
law 28968
subst 28967 208 328 21025 28969
subst 28937 28949 28938 28966 28970
subst 28937 28938 28701 28948 28971
* 28936 28865
refl 28973
law 28974
subst 28935 28936 28701 28972 28975
subst 28236 28866 28703 28933 28976
subst 28236 28703 28244 28863 28977
subst 28236 28244 28247 28700 28978
subst 28232 208 5 20404 28979
mp 28225 28226 28980
intro 28981
mp 28222 4479 28982
intro 28983
gen 28984
mp 211 20397 28985
intro 28986
dne 28987
intro 28988
gen 28989
mp 461 28216 28990
intro 28991
spec 213 1 4479
mp 207 28993 15696
intro 28994
gen 28995
mp 452 28992 28996
intro 28997
imp 439 89
all 28999
= 23723 17
imp 29001 89
all 29002
imp 29003 89
imp 29004 89
imp 720 29005
imp 29006 89
imp 29007 89
all 29008
imp 29009 89
* 208 5
spec 429 29011 4479
spec 29010 17 29012
imp 728 89
all 29014
imp 29015 89
spec 29014 1 4479
imp 23730 728
* 490 1
+ 29019 5
= 29020 621
imp 29021 89
all 29022
imp 29023 89
imp 29024 89
imp 21561 29025
imp 29026 89
imp 29027 21570
all 29028
= 432 628
imp 29030 89
all 29031
imp 29032 89
imp 29033 89
imp 275 29034
imp 29035 89
= 628 277
imp 29037 89
all 29038
imp 29039 89
imp 29040 89
imp 275 29041
imp 29042 89
imp 29036 29043
all 29044
all 29045
spec 443 127 4479
spec 29046 17 29047
spec 29029 5 29048
spec 29018 1 29049
mp 439 29050 4479
mp 284 29017 29051
intro 29052
mp 29016 4479 29053
intro 29054
gen 29055
mp 29000 29013 29056
intro 29057
dne 29058
gen 29059
gen 29060
gen 29061
mp 450 28998 29062
intro 29063
mp 438 4479 23869
intro 29065
dne 29066
mp 275 4479 29067
mp 436 4479 4479
intro 29069
intro 29070
mp 438 4479 29071
intro 29072
dne 29073
spec 573 1 4479
= 1 23882
subst 29076 432 142 4479 23890
subst 16727 432 277 23891 29077
mp 278 29075 29078
intro 29079
mp 575 4479 29080
intro 29081
gen 29082
mp 435 29074 29083
intro 29084
dne 29085
mp 281 29068 29086
intro 29087
intro 29088
gen 29089
gen 29090
gen 29091
gen 29092
mp 444 29064 29093
intro 29094
= 418 183
imp 29096 89
all 29097
imp 29098 89
imp 29099 89
imp 416 29100
imp 29101 89
imp 29102 89
all 29103
imp 29104 89
imp 428 29105
all 29106
= 20409 0
imp 29108 89
all 29109
imp 29110 89
imp 29111 89
imp 20408 29112
imp 29113 89
imp 29114 89
all 29115
imp 29116 89
ind 428
+ 58 0
= 29119 0
imp 29120 89
all 29121
imp 29122 89
imp 29123 89
imp 356 29124
imp 29125 89
spec 29115 0 4479
mp 356 4479 27467
* 208 0
+ 29129 0
= 29130 0
spec 29121 0 4479
* 6 0
+ 29133 0
= 29134 1
mul0 208
law 29136
add0 29129
law 29138
subst 29135 29129 0 29137 29139
mp 29131 29132 29140
intro 29141
mp 29123 29128 29142
intro 29143
mp 29126 29127 29144
intro 29145
mp 29117 29118 29146
+ 675 5
= 29148 412
imp 29149 89
all 29150
imp 29151 89
imp 29152 89
imp 13094 29153
imp 29154 89
imp 29155 89
all 29156
imp 29157 89
mp 422 4479 4479
intro 29159
intro 29160
mp 424 4479 29161
intro 29162
dne 29163
+ 23920 5
= 29165 322
imp 29166 89
all 29167
imp 29168 89
imp 29169 89
imp 20435 29170
imp 29171 89
imp 29172 89
all 29173
imp 29174 89
= 6 412
imp 29176 89
= 21775 322
imp 29178 89
all 29179
imp 29180 89
+ 675 183
= 29182 412
imp 29183 89
all 29184
imp 29185 89
imp 29186 89
imp 29181 29187
imp 29188 89
spec 29173 6 4479
imp 27497 89
= 21780 5
imp 29192 89
all 29193
imp 29194 89
imp 29191 29195
imp 13110 29196
spec 225 6 4479
spec 29197 412 29198
mp 23069 29199 4479
mp 29177 29200 4479
mp 29181 4479 29201
+ 417 6
= 29203 183
spec 29184 1 4479
+ 672 183
= 29206 1
s 418
s 23912
= 29209 208
refl 29208
law 29211
subst 29210 418 17 4479 29212
addS 417 5
law 29214
subst 29207 29208 183 29213 29215
mp 29204 29205 29216
intro 29217
mp 29186 29202 29218
intro 29219
mp 29189 29190 29220
intro 29221
mp 29175 4479 29222
intro 29223
+ 675 0
= 29225 412
imp 29226 89
all 29227
imp 29228 89
imp 29229 89
imp 18716 29230
imp 29231 89
spec 29173 0 4479
spec 356 127 4479
mp 18716 4479 29234
* 412 208
+ 29236 0
= 29237 183
spec 29227 208 4479
+ 24334 0
= 29240 1
+ 417 412
= 24179 1
+ 64 1
+ 64 183
= 29244 29245
= 1 322
= 1 183
refl 6
law 29249
subst 29248 6 412 4479 29250
refl 412
law 29252
subst 29247 412 6 29251 29253
+ 58 6
refl 29255
law 29256
subst 29246 6 412 29254 29257
subst 29243 29203 183 29216 29258
mulS 412 1
law 29260
add0 29236
law 29262
subst 29241 29236 29242 29261 29263
subst 29241 29242 183 29259 29264
mp 29238 29239 29265
intro 29266
mp 29229 29235 29267
intro 29268
mp 29232 29233 29269
intro 29270
mp 29175 4479 29271
intro 29272
mp 29177 29224 29273
intro 29274
dne 29275
mp 29175 4479 29276
intro 29277
gen 29278
mp 421 29164 29279
intro 29280
dne 29281
intro 29282
mp 424 4479 24070
intro 29284
dne 29285
mp 416 29283 29286
mp 29158 4479 29287
intro 29288
gen 29289
mp 427 4479 29290
intro 29291
dne 29292
intro 29293
gen 29294
mp 29107 29147 29295
gen 29296
mp 430 29095 29297
intro 29298
= 8 412
imp 29300 89
all 29301
imp 29302 89
imp 29303 397
imp 361 29304
all 29305
imp 29306 401
imp 29307 89
imp 29308 89
imp 361 29309
imp 29310 89
imp 29311 89
all 29312
imp 29313 89
imp 409 29314
all 29315
imp 1915 397
imp 361 29317
all 29318
imp 29319 215
imp 29320 89
imp 29321 89
imp 361 29322
imp 29323 89
imp 29324 89
all 29325
imp 29326 89
ind 409
= 59 183
imp 29329 89
all 29330
imp 29331 89
imp 1915 29332
imp 361 29333
all 29334
imp 117 89
imp 29335 29336
imp 29337 89
imp 29338 89
imp 356 29339
imp 29340 89
spec 29325 208 4479
= 328 0
imp 29343 89
all 29344
imp 29345 89
spec 196 0 4479
spec 15721 1 15722
spec 15720 0 29348
mp 361 29349 4479
mp 1915 29350 4479
mp 29346 29347 29351
intro 29352
dne 29353
intro 29354
intro 29355
gen 29356
mp 29335 4479 29357
mp 117 29358 23705
intro 29359
mp 29338 29128 29360
intro 29361
mp 29341 29342 29362
intro 29363
mp 29327 29328 29364
= 8 322
imp 29366 89
all 29367
imp 29368 89
imp 29369 397
imp 361 29370
all 29371
imp 739 89
imp 29372 29373
imp 29374 89
imp 29375 89
imp 361 29376
imp 29377 89
imp 29378 89
all 29379
imp 29380 89
* 5 183
= 328 29382
imp 29383 89
all 29384
imp 29385 89
* 17 412
= 59 29387
imp 29388 89
all 29389
imp 29390 89
imp 29303 29391
imp 361 29392
all 29393
= 128 29382
imp 29395 89
all 29396
imp 29397 89
imp 29398 89
imp 29394 29399
imp 29400 89
imp 29401 89
imp 29386 29402
imp 29403 89
spec 29379 28678 4479
spec 367 6 19690
mp 361 29406 4479
spec 356 5 4479
mp 15716 29407 29408
mp 29386 4479 29409
imp 29248 89
spec 12463 183 12465
imp 477 525
imp 361 29413
spec 29414 1 4479
mp 361 29415 4479
spec 246 17 13095
spec 224 183 26799
mp 29303 29418 4479
mp 29411 29419 4479
mp 416 29417 29420
mp 393 29416 29421
mp 397 29412 29422
mp 29391 4479 29423
intro 29424
= 64 29382
spec 29389 5 4479
= 1405 29387
subst 9378 1 183 4479 9455
* 1 412
= 417 29430
spec 66 183 4479
spec 29431 5 29432
subst 29428 183 1 29429 29433
mp 29426 29427 29434
intro 29435
mp 29391 4479 29436
intro 29437
mp 29411 29425 29438
intro 29439
dne 29440
intro 29441
intro 29442
gen 29443
mp 29394 4479 29444
= 8 29382
imp 29446 89
all 29447
imp 29448 89
spec 22879 1 22880
spec 24558 28678 29450
mp 136 29451 4479
spec 388 1 4479
spec 387 6 29453
mp 15716 29454 29408
mp 29449 29452 29455
mp 29398 29445 29456
intro 29457
mp 29401 29410 29458
intro 29459
mp 29404 29405 29460
intro 29461
intro 29462
mp 136 4479 4479
intro 29464
intro 29465
mp 402 4479 29466
intro 29467
dne 29468
mp 136 29463 29469
intro 29470
mp 400 4479 4479
intro 29472
intro 29473
mp 402 4479 29474
intro 29475
dne 29476
mp 400 29471 29477
intro 29478
mp 403 4479 4479
intro 29480
intro 29481
mp 405 4479 29482
intro 29483
dne 29484
mp 403 29479 29485
intro 29486
mp 405 4479 23035
intro 29488
dne 29489
mp 361 29487 29490
intro 29491
mp 406 29492 4479
mp 29381 4479 29493
intro 29494
gen 29495
mp 408 4479 29496
intro 29497
dne 29498
intro 29499
gen 29500
mp 29316 29365 29501
gen 29502
mp 411 29299 29503
intro 29504
+ 12478 1
= 29506 69
imp 29507 89
all 29508
imp 29509 89
= 25 12478
imp 29511 89
all 29512
imp 29513 89
= 128 25859
imp 29515 89
all 29516
imp 29517 89
+ 25859 1
= 29519 5
imp 29520 89
all 29521
imp 29522 89
imp 29523 136
imp 29518 29524
spec 24559 25070 24560
spec 29525 59 29526
= 5 25070
imp 1468 136
spec 125 5 4479
spec 29529 25070 29530
= 1 12478
refl 25070
law 29533
subst 29532 25070 5 17782 29534
mp 29528 29531 29535
mp 29514 29527 29536
= 29519 163
imp 29538 89
all 29539
imp 29540 89
imp 361 29541
imp 12979 29542
= 162 1461
imp 29544 89
all 29545
imp 29546 89
imp 123 29547
imp 24603 29548
all 29549
= 13518 163
imp 29551 89
all 29552
imp 29553 89
imp 123 29554
imp 15993 29555
all 29556
all 29557
spec 172 5 4479
spec 29558 5 29559
spec 29550 51 29560
spec 29543 1 29561
mp 12975 29562 13001
mp 361 29563 4479
mp 29510 29537 29564
intro 29565
gen 29566
gen 29567
mp 389 29505 29568
intro 29569
= 1006 462
imp 29571 89
all 29572
imp 29573 89
* 127 64
= 29575 69
spec 29572 64 4479
* 142 8636
= 29578 1
* 370 5
* 1461 17
= 29581 1405
refl 29580
law 29583
subst 29582 370 17 4479 29584
= 1 29581
spec 8658 5 11992
subst 29586 29580 29575 29587 29584
subst 29579 29580 69 29585 29588
mp 29576 29577 29589
intro 29590
mp 29574 4479 29591
intro 29592
gen 29593
mp 373 4479 29594
intro 29595
dne 29596
intro 29597
gen 29598
gen 29599
gen 29600
mp 382 29570 29601
intro 29602
+ 27071 1
= 29604 69
imp 29605 89
all 29606
imp 29607 89
= 328 27071
imp 29609 89
all 29610
imp 29611 89
= 29604 5
imp 29613 89
all 29614
imp 29615 89
imp 29616 361
imp 29612 29617
spec 15721 27071 15722
spec 29618 59 29619
= 51 27071
= 51 1
imp 29622 361
spec 125 51 4479
spec 29623 27071 29624
= 1 27071
refl 27071
law 29627
subst 29626 27071 51 27086 29628
mp 29621 29625 29629
mp 29612 29620 29630
= 29604 163
imp 29632 89
all 29633
imp 29634 89
imp 361 29635
imp 602 29636
= 24614 1461
imp 29638 89
all 29639
imp 29640 89
imp 123 29641
imp 473 29642
all 29643
spec 24629 5 24630
spec 29644 51 29645
spec 29637 1 29646
mp 332 29647 4479
mp 361 29648 4479
mp 29608 29631 29649
intro 29650
intro 29651
gen 29652
gen 29653
mp 369 29603 29654
intro 29655
gen 15728
mp 357 29656 29657
intro 29658
imp 9378 89
spec 224 5 26799
mp 219 29661 15475
spec 29529 1 29530
subst 9378 1 5 4479 9455
mp 119 29663 29664
mp 123 4479 29665
intro 29666
mp 29660 29662 29667
intro 29668
gen 29669
gen 29670
mp 352 29659 29671
intro 29672
+ 27575 1
= 29674 163
imp 29675 89
all 29676
imp 29677 89
= 334 27575
imp 29679 89
all 29680
imp 29681 89
= 1629 22734
imp 29683 89
all 29684
imp 29685 89
+ 22734 1
= 29687 5
imp 29688 89
all 29689
imp 29690 89
= 1629 5
imp 29692 89
all 29693
imp 29694 89
imp 29691 29695
imp 29686 29696
= 17912 17
imp 29698 89
all 29699
imp 29700 89
= 17912 5
imp 29702 89
all 29703
imp 29704 89
imp 123 29705
imp 29701 29706
all 29707
spec 140 26912 4479
spec 29708 7838 29709
spec 29697 70 29710
+ 161 51
+ 29712 1
= 29713 27575
imp 29714 89
all 29715
imp 29716 89
= 334 29712
imp 29718 89
all 29719
imp 29720 89
+ 1627 51
= 1629 29722
imp 29723 89
all 29724
imp 29725 89
+ 29722 1
= 29727 5
imp 29728 89
all 29729
imp 29730 89
imp 29731 29695
imp 29726 29732
+ 163 51
spec 29708 29734 29709
spec 29733 7838 29735
= 26912 29734
= 333 1
imp 29738 29695
spec 125 26912 4479
spec 29739 29734 29740
= 1 29712
= 29712 1
spec 27764 51 27765
= 29712 20998
refl 29734
law 29746
subst 29745 163 11910 17248 29747
subst 29743 27118 26932 29744 29748
subst 29742 29734 26932 29749 29747
s 11910
+ 2198 51
= 1 29752
= 29752 1
+ 2198 0
s 29755
= 29756 208
add0 11910
law 29758
refl 27123
law 29760
subst 29757 27122 11910 29759 29761
addS 11910 0
law 29763
subst 29754 27123 29751 29762 29764
refl 27118
law 29766
subst 29753 27118 29751 29765 29767
= 333 208
refl 26912
law 29770
subst 29769 163 11910 17248 29771
subst 29738 29751 27118 29768 29772
subst 29738 27118 26932 29744 29773
subst 29738 26932 29734 29750 29774
mp 29737 29741 29775
mp 29721 29736 29776
+ 161 17
+ 29778 1
= 29779 27575
imp 29780 89
all 29781
imp 29782 89
= 29713 29778
imp 29784 89
all 29785
imp 29786 89
+ 1627 127
= 29727 29788
imp 29789 89
all 29790
imp 29791 89
+ 29788 1
= 29793 5
imp 29794 89
all 29795
imp 29796 89
imp 29797 29731
imp 29792 29798
+ 17910 51
+ 29800 1
= 29801 17
imp 29802 89
all 29803
imp 29804 89
= 29801 5
imp 29806 89
all 29807
imp 29808 89
imp 123 29809
imp 29805 29810
all 29811
+ 163 5
spec 140 29734 4479
spec 29812 29813 29814
spec 29799 7838 29815
= 162 161
imp 29817 89
all 29818
imp 29819 89
= 18621 1627
imp 29821 89
all 29822
imp 29823 89
+ 1627 5
= 29727 29825
imp 29826 89
all 29827
imp 29828 89
imp 361 29829
imp 29824 29830
+ 17910 1
= 29832 17910
imp 29833 89
all 29834
imp 29835 89
+ 17910 17
+ 29837 1
+ 17910 5
= 29838 29839
imp 29840 89
all 29841
imp 29842 89
imp 123 29843
imp 29836 29844
all 29845
* 628 285
+ 29847 1
= 29848 127
imp 29849 89
all 29850
imp 29851 89
+ 29847 17
+ 29853 1
= 29854 150
imp 29855 89
all 29856
imp 29857 89
imp 123 29858
imp 29852 29859
all 29860
all 29861
spec 159 163 4479
spec 29862 163 29863
spec 29846 51 29864
spec 29831 5 29865
spec 107 163 4479
mp 29820 29866 29867
mp 332 29868 4479
mp 29787 29816 29869
= 29813 7838
= 29778 1
imp 29872 29797
spec 125 29813 4479
spec 29873 7838 29874
= 1 27575
subst 29876 7838 27888 28038 28036
+ 11910 5
spec 27764 5 27765
= 29778 42
refl 29813
law 29881
subst 29880 163 11910 17248 29882
subst 29872 29878 27888 29879 29883
subst 29872 27888 7838 29877 29884
mp 29871 29875 29885
mp 29783 29870 29886
mp 29717 29777 29887
mp 29682 29711 29888
= 3382 142
imp 29890 89
all 29891
imp 29892 89
= 29687 1461
imp 29894 89
all 29895
imp 29896 89
imp 136 29897
imp 29893 29898
= 9063 285
imp 29900 89
all 29901
imp 29902 89
= 24289 2012
imp 29904 89
all 29905
imp 29906 89
imp 123 29907
imp 29903 29908
all 29909
= 24361 163
imp 29911 89
all 29912
imp 29913 89
imp 123 29914
imp 16898 29915
all 29916
all 29917
spec 172 412 4479
spec 29918 17 29919
spec 29910 5 29920
spec 29899 1 29921
mp 327 29922 4479
mp 123 29923 4479
mp 29678 29889 29924
intro 29925
intro 29926
intro 29927
gen 29928
gen 29929
gen 29930
gen 29931
mp 345 29673 29932
intro 29933
= 51 258
imp 29935 89
all 29936
imp 29937 89
imp 29938 89
imp 256 29939
imp 29940 89
= 51 277
imp 29942 89
all 29943
imp 29944 89
imp 29945 89
imp 275 29946
imp 29947 89
s 7547
+ 29949 1
= 29950 291
imp 29951 89
all 29952
imp 29953 89
+ 296 7547
= 51 29955
imp 29956 89
all 29957
imp 29958 89
imp 29959 89
imp 29954 29960
imp 29961 89
imp 29948 29962
imp 269 29963
all 29964
all 29965
imp 29941 89
imp 29966 29967
imp 29968 89
imp 29969 89
imp 29941 29970
imp 29971 89
imp 29972 89
all 29973
imp 29974 89
spec 318 51 4479
s 27071
= 250 29977
imp 29978 89
all 29979
imp 29980 89
* 1 29977
+ 29982 51
= 51 29983
imp 29984 89
all 29985
imp 29986 89
imp 29987 89
imp 29981 29988
imp 29989 89
* 183 51
s 29991
= 7 29992
imp 29993 89
all 29994
imp 29995 89
* 1 29992
+ 29997 5
= 51 29998
imp 29999 89
all 30000
imp 30001 89
imp 30002 89
imp 29996 30003
imp 30004 89
+ 29751 1
* 289 51
s 30007
= 30006 30008
imp 30009 89
all 30010
imp 30011 89
* 1 30008
+ 30013 11910
= 51 30014
imp 30015 89
all 30016
imp 30017 89
imp 30018 89
imp 30012 30019
imp 30020 89
imp 30005 30021
imp 269 30022
all 30023
all 30024
imp 29990 89
imp 30025 30026
imp 30027 89
imp 30028 89
imp 29990 30029
imp 30030 89
spec 29973 51 4479
+ 249 0
= 30033 29977
spec 29979 0 4479
= 30033 1
+ 51 51
= 1 29977
= 29977 1
= 1 30037
= 30037 1
+ 51 0
s 30042
= 30043 208
add0 51
law 30045
refl 30043
law 30047
subst 30044 30042 51 30046 30048
addS 51 0
law 30050
subst 30041 30043 249 30049 30051
refl 30037
law 30053
subst 30040 30037 249 30052 30054
= 29977 208
refl 29977
law 30057
subst 30056 27071 51 27086 30058
subst 30039 249 30037 30055 30059
subst 30038 29977 30037 30060 30058
+ 30037 0
add0 30037
law 30063
= 30033 18568
refl 30033
law 30066
subst 30065 249 30037 30055 30067
subst 30036 30062 30037 30064 30068
subst 30036 30037 29977 30061 30069
mp 30034 30035 30070
intro 30071
mp 29981 4479 30072
* 0 29977
+ 30074 51
= 51 30075
spec 29985 0 4479
= 1 30075
= 30075 1
+ 0 51
spec 3 51 4479
= 30075 20998
= 30074 1
* 0 30037
spec 49 30037 4479
= 30074 48
refl 30074
law 30087
subst 30086 29977 30037 30060 30088
subst 30083 30084 0 30085 30089
refl 30075
law 30091
subst 30082 30074 0 30090 30092
subst 30079 30080 51 30081 30093
subst 30078 30075 51 30094 30092
mp 30076 30077 30095
intro 30096
mp 29987 30073 30097
intro 30098
mp 29990 4479 30099
mp 30025 4479 23125
mp 29990 30101 30099
intro 30102
mp 30028 30100 30103
intro 30104
mp 30031 30032 30105
intro 30106
mp 29975 29976 30107
intro 30108
gen 30109
mp 321 29934 30110
intro 30111
+ 18065 1
= 30113 21001
imp 30114 89
all 30115
imp 30116 89
= 15234 18
imp 30118 89
all 30119
imp 30120 89
imp 30121 1729
all 30122
spec 181 5 4479
spec 30123 1 30124
spec 179 51 30125
= 184 21001
imp 30127 89
all 30128
imp 30129 89
= 30113 183
imp 30131 89
all 30132
imp 30133 89
+ 18067 1
= 30135 412
imp 30136 89
all 30137
imp 30138 89
= 30135 5
imp 30140 89
all 30141
imp 30142 89
imp 13110 30143
imp 30139 30144
+ 18104 1
= 30146 17
imp 30147 89
all 30148
imp 30149 89
= 30146 5
imp 30151 89
all 30152
imp 30153 89
imp 123 30154
imp 30150 30155
all 30156
spec 140 21001 4479
spec 30157 6 30158
spec 30145 20998 30159
= 21001 6
imp 27500 30143
spec 125 21001 4479
spec 30162 6 30163
subst 29248 6 25230 27511 29250
subst 27500 25230 6 30165 27498
mp 30161 30164 30166
mp 30134 30160 30167
= 7 21001
imp 30169 89
all 30170
imp 30171 89
imp 201 13110
imp 18770 30173
spec 19924 208 19925
spec 30174 20998 30175
mp 188 30176 4479
= 208 20998
spec 20993 20998 20994
subst 21002 20998 328 21000 21016
subst 20992 328 20998 30180 21025
mp 30178 30179 30181
mp 30172 30177 30182
mp 30130 30168 30183
mp 30117 30126 30184
intro 30185
gen 30186
gen 30187
mp 248 30112 30188
intro 30189
imp 132 89
= 236 235
= 235 9867
imp 30193 13159
imp 27472 30194
imp 1729 9869
all 30196
spec 241 5 4479
spec 30197 17 30198
spec 30195 1 30199
imp 29373 477
spec 221 17 4479
spec 30201 5 30202
mp 30191 30203 4479
mp 488 30200 30204
* 127 6
= 1 30206
refl 235
law 30208
subst 30207 235 236 4479 30209
mp 30192 30205 30210
subst 1037 5 17 30211 9858
mp 37 4479 30212
intro 30213
= 9867 235
imp 30215 18619
imp 147 30216
* 142 208
= 30218 236
imp 30219 13730
imp 15253 30220
all 30221
spec 241 17 4479
spec 30222 5 30223
spec 30217 1 30224
mp 132 30225 4479
mp 237 30226 4479
mp 37 4479 30227
intro 30228
mp 30191 30214 30229
intro 30230
dne 30231
intro 30232
gen 30233
gen 30234
gen 30235
mp 245 30190 30236
intro 30237
= 28678 0
= 142 143
= 1 25244
refl 13467
law 30242
subst 30241 13467 127 13469 30243
subst 30240 0 1 15694 30244
subst 15345 128 17 4479 30245
intro 30246
= 29244 0
= 25697 0
imp 30249 206
spec 233 64 4479
spec 30250 1 30251
+ 8636 5
= 30253 1
= 1 29382
mulS 1 5
law 30256
refl 28678
law 30258
subst 30255 28678 29244 30257 30259
subst 30254 28678 0 4479 30260
mp 30248 30252 30261
mp 206 30247 30262
intro 30263
+ 30206 28678
+ 30206 0
= 30265 30266
+ 1 29382
= 30268 18568
= 29382 0
imp 30269 30270
+ 1 29387
= 30272 13
= 29387 5
imp 30273 30274
all 30275
spec 46 28678 4479
spec 30276 0 30277
spec 30271 30206 30278
* 142 183
+ 30280 29382
= 30281 1
* 128 6
* 15096 183
= 30284 1
* 17 6
* 127 183
= 30287 1
+ 30280 0
= 1 30289
add0 30206
law 30291
refl 30266
law 30293
subst 30290 30266 30206 30292 30294
= 1 30280
refl 30206
law 30297
subst 30296 30206 30286 4479 30298
subst 30288 30206 30266 30295 30299
* 1 183
= 30284 30301
refl 30283
law 30303
subst 30302 128 17 4479 30304
subst 30285 30286 30266 30300 30305
+ 11910 127
+ 64 30307
+ 1 30308
= 1 30284
* 14752 25230
+ 5 142
* 30312 18045
= 30313 1
+ 1 64
+ 30315 30307
+ 27741 1
+ 5 25697
= 30317 30318
spec 22 64 25020
spec 30319 30307 30320
* 1 25230
* 127 25230
+ 30322 30323
* 5 18045
* 142 18045
+ 30325 30326
= 30327 1
+ 30315 30323
+ 27741 30326
= 30330 30317
= 30326 1
+ 127 11910
spec 14351 11910 14352
+ 25859 163
+ 12510 161
= 30336 1
+ 127 163
+ 142 161
= 30339 143
refl 30338
law 30341
subst 30340 163 11910 17248 30342
= 30336 28026
spec 53 127 4479
refl 30335
law 30346
subst 30344 25859 127 30345 30347
subst 30337 30338 30333 30343 30348
* 142 328
+ 12510 1006
= 30350 30351
spec 27811 51 27812
spec 30352 5 30353
subst 30332 30335 30333 30349 30354
subst 30332 30333 30307 30334 30355
refl 30329
law 30357
subst 30331 30323 30307 30356 30358
+ 1 30326
= 30327 30360
= 30325 1
+ 52 64
+ 25070 8636
+ 1 8636
= 30364 30365
refl 30363
law 30367
subst 30366 52 1 25130 30368
spec 25137 5 25138
subst 30362 30363 30315 30369 30370
refl 30324
law 30372
subst 30361 30322 30315 30371 30373
subst 30328 30329 30316 30359 30374
* 30312 1
+ 59 1006
= 30376 30377
spec 79 127 25148
spec 30378 25230 30379
subst 30314 30324 30316 30375 30380
subst 30314 30316 30309 30321 30381
* 14752 6
* 30312 183
= 30384 30376
refl 30383
law 30386
subst 30385 6 25230 27511 30387
spec 14351 1 14352
subst 30302 128 14752 30389 30304
subst 30285 30383 30311 30388 30390
subst 30285 30311 30309 30382 30391
subst 30310 30283 30309 30392 30304
+ 30307 30315
+ 2198 142
+ 30395 27741
= 30396 1
+ 64 127
+ 1 30398
+ 11910 30399
+ 8636 142
+ 5 30401
+ 2198 30402
= 30403 1
+ 11910 30398
+ 1 30405
+ 2198 30401
+ 5 30407
= 30408 8
+ 2198 25697
+ 8636 26952
= 30410 30411
spec 27918 64 27919
spec 30412 127 30413
refl 30406
law 30415
subst 30409 30405 30308 30414 30416
spec 27918 1 27919
spec 26954 30398 30418
subst 30404 30406 30309 30417 30419
+ 127 30315
+ 11910 30421
+ 142 27741
+ 2198 30423
= 30424 26952
= 30423 1
+ 127 64
+ 1 30427
+ 142 8636
+ 5 30429
= 30430 8
spec 14351 64 14352
refl 30428
law 30433
subst 30431 30427 30398 30432 30434
spec 18099 64 25477
subst 30426 30428 30399 30435 30436
refl 30422
law 30438
subst 30425 30421 30399 30437 30439
+ 30395 1
+ 2198 143
= 30441 30442
+ 901 5
+ 30444 1
= 30445 27914
all 30446
spec 23 11910 4479
spec 30447 127 30448
spec 30443 30315 30449
subst 30397 30422 30400 30440 30450
subst 30397 30400 30309 30420 30451
+ 30307 28678
+ 30395 29382
= 30454 30441
= 29382 1
= 29382 59
subst 30457 6 25230 27511 30259
subst 30456 30322 30315 30371 30458
refl 30453
law 30460
subst 30455 28678 30315 30459 30461
= 30281 30268
= 30280 1
= 30280 1006
subst 30465 6 25230 27511 30298
subst 30464 30323 30307 30356 30466
refl 30265
law 30468
subst 30463 30206 30307 30467 30469
subst 30282 30453 30394 30462 30470
subst 30282 30394 30309 30452 30471
subst 30282 30309 30283 30393 30472
subst 30282 30283 30266 30306 30473
mp 30267 30279 30474
mp 30239 30264 30475
mp 18619 4479 30476
intro 30477
gen 30478
mp 131 4479 30479
intro 30480
dne 30481
intro 30482
intro 30483
gen 30484
gen 30485
gen 30486
mp 242 30238 30487
intro 30488
+ 5 208
= 30490 0
= 208 0
imp 30491 30492
imp 232 30493
all 30494
= 18568 0
imp 30496 1762
ind 232
mp 30497 30498 20367
= 9 0
nz 8
law 30501
s 18
= 30503 1
+ 17 6
= 1 30505
addS 5 1
law 30507
refl 30490
law 30509
subst 30506 30490 9 30508 30510
subst 30504 30490 0 4479 30511
mp 30500 30502 30512
intro 30513
dne 30514
intro 30515
intro 30516
gen 30517
mp 30495 30499 30518
gen 30519
mp 234 30489 30520
intro 30521
spec 19924 1 19925
spec 13112 5 30523
spec 22052 1 22053
mp 123 30525 4479
mp 202 30526 4479
mp 201 30524 30527
mp 219 30528 4479
mp 23106 23107 30529
intro 30530
dne 30531
intro 30532
intro 30533
gen 30534
gen 30535
mp 230 30522 30536
intro 30537
mp 207 28993 4479
spec 325 1 4479
+ 322 5
= 30541 1
= 1 148
refl 150
law 30544
subst 30543 150 17 4479 30545
subst 1260 17 150 30546 15217
= 30541 143
+ 51 14752
+ 127 208
+ 142 6
= 1 30551
= 30551 1
+ 142 25230
= 30554 1
+ 51 15096
= 30556 328
refl 18095
law 30558
subst 30557 128 14752 30389 30559
+ 142 328
+ 51 143
= 30561 30562
spec 25469 51 25470
spec 30563 1 30564
subst 30555 18095 30549 30560 30565
= 30551 143
refl 30550
law 30568
subst 30567 208 328 21025 30569
subst 30553 18094 30549 30566 30570
subst 30552 30550 30549 30571 30569
+ 18047 1
+ 18092 5
= 30574 1
+ 18092 1
= 30576 30562
spec 26967 127 26968
spec 30577 1 30578
subst 30575 18095 30549 30560 30579
= 30541 13
refl 769
law 30582
subst 30581 412 18047 26019 30583
subst 30542 30573 30549 30580 30584
subst 30542 30549 30550 30572 30585
subst 30548 208 5 20404 30586
subst 30542 150 17 30547 30587
mp 13103 30540 30588
intro 30589
mp 327 4479 30590
intro 30591
gen 30592
mp 211 30539 30593
intro 30594
dne 30595
mp 13106 4479 30596
intro 30597
= 127 128
subst 30599 0 1 15694 17820
subst 10113 25 5 4479 30600
mp 37 4479 30601
intro 30602
dne 30603
mp 13106 4479 30604
intro 30605
mp 207 30598 30606
intro 30607
dne 30608
mp 13106 4479 30609
intro 30610
gen 30611
mp 122 4479 30612
intro 30613
dne 30614
intro 30615
intro 30616
gen 30617
gen 30618
mp 226 30538 30619
intro 30620
imp 201 89
= 8 183
imp 30623 89
all 30624
imp 30625 89
imp 30622 30626
all 30627
imp 221 30628
all 30629
imp 112 89
imp 30631 1915
all 30632
ind 221
mp 112 4479 15634
intro 30635
dne 30636
intro 30637
gen 30638
mp 30633 30634 30639
spec 190 1 4479
spec 189 17 30641
spec 30201 1 4479
imp 739 18742
spec 190 17 4479
spec 30644 1 30645
mp 136 30646 4479
subst 18720 208 5 20404 30647
mp 13106 4479 30648
intro 30649
mp 401 30643 30650
mp 393 30642 30651
subst 29369 208 5 20404 30652
mp 13010 4479 30653
intro 30654
gen 30655
mp 211 30539 30656
intro 30657
dne 30658
mp 30626 4479 30659
intro 30660
spec 112 6 4479
subst 29303 0 1 15694 30662
mp 30626 4479 30663
intro 30664
mp 207 30661 30665
intro 30666
dne 30667
intro 30668
gen 30669
intro 30670
gen 30671
mp 30630 30640 30672
mp 222 30621 30673
intro 30674
imp 30492 89
= 6 208
imp 30677 89
all 30678
imp 30679 89
imp 30676 30680
imp 213 30681
all 30682
= 0 208
imp 30684 89
all 30685
imp 30686 89
imp 1771 30687
ind 213
dne 16483
intro 30690
mp 30688 30689 30691
= 208 208
spec 30678 1 4479
refl 208
law 30695
mp 30693 30694 30696
intro 30697
intro 30698
intro 30699
gen 30700
mp 30683 30692 30701
mp 214 30675 30702
intro 30703
mp 201 30524 4479
spec 125 1 4479
spec 124 5 30706
subst 1037 5 1 4479 9858
mp 9378 30707 30708
mp 219 30705 30709
mp 23106 23107 30710
intro 30711
intro 30712
gen 30713
gen 30714
mp 205 30704 30715
intro 30716
nz 1
law 30718
= 30490 14268
+ 1 6
= 30721 18568
= 6 0
imp 30722 30723
+ 1 183
= 30725 13
= 183 5
imp 30726 30727
all 30728
spec 46 208 4479
spec 30729 0 30730
spec 30724 5 30731
= 30505 1
= 1 17814
refl 14268
law 30735
subst 30734 14268 5 14270 30736
subst 27482 5 14268 30737 4479
+ 17 25230
= 30739 1
+ 17 328
= 30741 27491
spec 25313 51 25314
spec 30742 1 30743
subst 30740 26469 27479 27489 30744
= 30505 25
subst 30746 208 328 21025 30510
subst 30733 26468 27479 30745 30747
subst 30733 27479 7 27516 30748
subst 30733 7 14268 30738 30749
mp 30720 30732 30750
mp 30492 30719 30751
mp 89 4479 30752
intro 30753
gen 30754
mp 194 4479 30755
intro 30756
dne 30757
intro 30758
gen 30759
mp 197 30717 30760
intro 30761
spec 18768 1 4479
+ 412 5
= 30764 208
= 1 150
refl 25
law 30767
subst 30766 25 5 4479 30768
subst 1037 5 25 30769 9858
= 30764 1
+ 51 42
s 25
s 150
= 1 30774
= 30774 1
+ 42 51
+ 14717 51
= 30778 1
+ 1 18045
spec 26470 17 26472
+ 1 18065
+ 5 18067
= 30783 8
refl 30782
law 30785
subst 30784 18065 18045 18066 30786
+ 14717 1
= 30788 25311
spec 22 17 25020
spec 30789 51 30790
subst 30779 30782 30780 30787 30791
subst 30779 30780 30772 30781 30792
s 42
= 1 30778
+ 42 0
s 30796
+ 14717 0
s 30798
= 30799 208
add0 42
law 30801
refl 30797
law 30803
subst 30800 30796 42 30802 30804
addS 42 0
law 30806
subst 30779 30797 30794 30805 30807
refl 30777
law 30809
subst 30795 30777 30794 30808 30810
= 30774 208
refl 30773
law 30813
subst 30812 25 42 14755 30814
subst 30776 30794 30777 30811 30815
subst 30776 30777 30772 30793 30816
subst 30775 30773 30772 30817 30814
+ 18047 5
= 30819 1
+ 51 150
= 30821 328
refl 27491
law 30823
subst 30822 25 42 14755 30824
= 30573 18095
spec 26967 17 26968
spec 30826 1 30827
subst 30820 27491 30772 30825 30828
= 30764 13
refl 184
law 30831
subst 30830 183 18045 18082 30832
subst 30771 27490 30772 30829 30833
subst 30771 30772 30773 30818 30834
subst 30765 25 5 30770 30835
mp 185 30763 30836
intro 30837
mp 18770 4479 30838
intro 30839
gen 30840
mp 122 4479 30841
intro 30842
dne 30843
intro 30844
gen 30845
gen 30846
mp 191 30762 30847
intro 30848
spec 145 1 4479
+ 128 5
= 30851 18
= 15234 128
= 15096 127
imp 30853 30854
= 22599 8
= 22598 5
imp 30856 30857
all 30858
spec 40 128 4479
spec 30859 17 30860
spec 30855 5 30861
+ 15096 17
= 30863 1
+ 1 14717
+ 148 5
= 1 30866
= 30866 1
+ 15015 5
= 30869 1
+ 5 14752
spec 32 127 25329
+ 17 15096
= 30873 25
refl 25311
law 30875
subst 30874 128 14752 30389 30876
+ 15015 1
+ 17 143
= 30878 30879
spec 24978 127 24979
spec 30880 1 30881
subst 30870 25311 30871 30877 30882
subst 30870 30871 30865 30872 30883
= 30866 13
refl 174
law 30886
subst 30885 150 14717 15040 30887
subst 30868 30788 30865 30884 30888
subst 30867 174 30865 30889 30887
+ 14752 5
+ 30312 17
= 30892 1
+ 1 150
+ 5 148
= 30895 8
refl 30894
law 30897
subst 30896 150 14717 15040 30898
+ 30312 1
= 30900 18098
spec 22 127 25020
spec 30901 5 30902
subst 30893 30894 30865 30899 30903
= 30863 42
refl 30851
law 30906
subst 30905 128 14752 30389 30907
subst 30864 30891 30865 30904 30908
subst 30864 30865 174 30890 30909
subst 30864 174 18 4479 30910
mp 30852 30862 30911
mp 129 30850 30912
intro 30913
mp 147 4479 30914
intro 30915
gen 30916
mp 177 4479 30917
intro 30918
dne 30919
intro 30920
gen 30921
gen 30922
gen 30923
mp 182 30849 30924
intro 30925
= 18621 161
imp 30927 89
all 30928
imp 30929 89
= 29832 1627
imp 30931 89
all 30932
imp 30933 89
+ 11910 1006
+ 1627 30935
= 30936 161
spec 30932 30935 4479
+ 2198 64
+ 17910 30939
= 30940 1243
= 1 11185
refl 584
law 30943
subst 30942 584 142 4479 30944
subst 4615 142 584 30945 7315
* 11185 5
+ 2198 30947
+ 17910 30948
* 11185 1
= 30949 30950
= 1 15096
refl 128
law 30953
subst 30952 128 17 4479 30954
subst 1260 17 128 30955 15217
= 30949 1
+ 11910 901
+ 7561 30958
+ 64 30959
* 584 128
* 11185 15096
= 1 30962
= 30962 1
+ 5 285
* 30965 14752
+ 17 621
* 30967 30312
= 30968 1
+ 64 11910
+ 7561 901
+ 30970 30971
+ 8636 2198
+ 1173 12639
+ 30973 30974
= 30975 1
+ 11910 30971
+ 64 30977
+ 2198 30974
+ 8636 30979
= 30980 25697
+ 2198 24948
+ 1173 26952
= 30982 30983
spec 27918 7561 27919
spec 30984 901 30985
refl 30978
law 30987
subst 30981 30977 30959 30986 30988
+ 30973 1
= 30990 30411
spec 25806 11910 25807
spec 30991 30971 30992
subst 30976 30978 30960 30989 30993
* 5 14752
* 285 14752
+ 30995 30996
* 17 30312
* 621 30312
+ 30998 30999
= 31000 1
+ 30970 30996
+ 30973 30999
= 31003 30990
= 30999 1
+ 1417 1627
+ 8765 17910
= 31007 1
+ 7561 1627
+ 1173 17910
= 31010 24948
spec 8676 127 8677
refl 31009
law 31013
subst 31011 1627 901 31012 31014
+ 1 17910
= 31007 31016
refl 31006
law 31018
subst 31017 1417 7561 25538 31019
subst 31008 31009 30971 31015 31020
* 621 8
+ 8765 1841
= 31022 31023
spec 15526 1 15527
spec 31024 127 31025
subst 31005 31006 30971 31021 31026
refl 31002
law 31028
subst 31004 30996 30971 31027 31029
+ 1 30999
= 31000 31031
= 30998 1
+ 59 11910
+ 69 2198
= 31035 27763
refl 31034
law 31037
subst 31036 59 64 11948 31038
spec 25086 1 25087
spec 72 127 31040
subst 31033 31034 30970 31039 31041
refl 30997
law 31043
subst 31032 30995 30970 31042 31044
subst 31001 31002 30972 31030 31045
* 30967 1
+ 70 1841
= 31047 31048
* 150 1
+ 370 59
= 31050 31051
all 31052
spec 80 5 4479
spec 31053 285 31054
spec 31049 14752 31055
subst 30969 30997 30972 31046 31056
subst 30969 30972 30960 30994 31057
* 30965 128
* 30967 15096
= 31060 31047
refl 31059
law 31062
subst 31061 128 14752 30389 31063
* 1 15096
= 30962 31065
spec 14823 5 14824
refl 30961
law 31068
subst 31066 584 30965 31067 31069
subst 30964 31059 30966 31064 31070
subst 30964 30966 30960 31058 31071
subst 30963 30961 30960 31072 31069
+ 7561 11910
+ 64 31074
+ 901 31075
+ 1173 2198
+ 8636 31077
+ 12639 31078
= 31079 1
+ 901 31074
+ 64 31081
+ 12639 31077
+ 8636 31083
= 31084 25697
= 31083 1
+ 901 11910
+ 7561 31087
+ 12639 2198
+ 1173 31089
= 31090 24948
+ 12639 1
+ 1 12639
= 31092 31093
spec 15 901 4479
spec 31094 11910 31095
refl 31088
law 31097
subst 31091 31087 30958 31096 31098
+ 12639 24948
+ 1173 31092
= 31100 31101
+ 12736 8
+ 12736 1
+ 5 31104
= 31103 31105
all 31106
spec 34 901 4479
spec 31107 7561 31108
spec 31102 11910 31109
subst 31086 31088 30959 31099 31110
refl 31082
law 31112
subst 31085 31081 30959 31111 31113
+ 12639 25697
+ 8636 31092
= 31115 31116
spec 31107 64 31108
spec 31117 31074 31118
subst 31080 31082 30960 31114 31119
* 584 1
+ 11910 31121
+ 901 31122
+ 12639 30948
= 31124 31092
= 30948 1
+ 64 7561
+ 11910 31127
+ 8636 1173
+ 2198 31129
= 31130 1
+ 11910 7561
+ 64 31132
+ 2198 1173
+ 8636 31134
= 31135 25697
spec 27764 7561 27765
refl 31133
law 31138
subst 31136 31132 31074 31137 31139
spec 30412 7561 30413
subst 31131 31133 31075 31140 31141
= 30948 26952
= 30947 1
* 30965 1
* 30967 5
= 31146 1
+ 59 1417
+ 69 8765
= 31149 1
+ 64 1417
+ 8636 8765
= 31152 25697
refl 31151
law 31154
subst 31153 1417 7561 25538 31155
= 31149 15495
refl 31148
law 31158
subst 31157 59 64 11948 31159
subst 31150 31151 31127 31156 31160
spec 31049 1 31055
subst 31147 31148 31127 31161 31162
= 30947 64
refl 31121
law 31165
subst 31164 584 30965 31067 31166
subst 31144 31145 31127 31163 31167
refl 31122
law 31169
subst 31143 31121 31127 31168 31170
subst 31126 31128 31075 31142 31171
refl 31123
law 31173
subst 31125 31122 31075 31172 31174
+ 1 30948
= 30949 31176
+ 1627 31122
refl 31178
law 31179
subst 31177 1627 901 31012 31180
subst 30957 31123 31076 31175 31181
subst 30957 31076 30960 31120 31182
subst 30957 30960 30961 31073 31183
subst 30951 128 17 30956 31184
subst 30941 584 142 30946 31185
mp 30937 30938 31186
intro 31187
mp 30934 4479 31188
intro 31189
gen 31190
mp 131 4479 31191
intro 31192
dne 31193
mp 30930 4479 31194
intro 31195
gen 31196
mp 146 4479 31197
intro 31198
dne 31199
intro 31200
intro 31201
gen 31202
gen 31203
gen 31204
gen 31205
mp 173 30926 31206
intro 31207
+ 18038 1
= 31209 148
imp 31210 89
all 31211
imp 31212 89
+ 1630 1
= 31214 18038
imp 31215 89
all 31216
imp 31217 89
+ 18038 8
= 31219 148
spec 31216 8 4479
+ 1630 18
= 31222 14752
+ 11185 1
= 31222 31224
= 31222 1
+ 5 18089
+ 1 31227
+ 584 128
+ 11185 15096
= 1 31230
= 31230 1
+ 30965 14752
+ 30967 30312
= 31234 1
+ 1 18089
+ 5 31236
spec 32 18089 25329
+ 285 14752
+ 5 31239
+ 621 30312
+ 17 31241
= 31242 25
= 31241 1
+ 1 18038
+ 5 1630
= 31246 8
spec 14823 127 14824
refl 31245
law 31249
subst 31247 18038 18089 31248 31250
+ 628 8
+ 5 2293
= 31252 31253
all 31254
spec 34 285 4479
spec 31255 1 31256
spec 14708 127 31257
subst 31244 31245 31236 31251 31258
refl 31240
law 31260
subst 31243 31239 31236 31259 31261
+ 30967 1
+ 17 1792
= 31263 31264
spec 24978 285 24979
spec 31265 14752 31266
subst 31235 31240 31237 31262 31267
subst 31235 31237 31228 31238 31268
+ 30965 128
+ 30967 15096
= 31271 31263
refl 31270
law 31273
subst 31272 128 14752 30389 31274
+ 1 15096
= 31230 31276
refl 31229
law 31278
subst 31277 584 30965 31067 31279
subst 31232 31270 31233 31275 31280
subst 31232 31233 31228 31269 31281
subst 31231 31229 31228 31282 31279
+ 18089 13
+ 142 621
+ 31285 15168
= 31286 1
+ 1 30965
+ 127 31288
+ 5 30967
+ 142 31290
= 31291 1
+ 127 30965
+ 1 31293
+ 142 30967
+ 5 31295
= 31296 8
+ 142 25
= 31298 30879
spec 25469 5 25470
spec 31299 285 31300
refl 31294
law 31302
subst 31297 31293 31227 31301 31303
spec 18099 30965 25477
subst 31292 31294 31228 31304 31305
+ 285 13
+ 127 31307
+ 621 15168
+ 142 31309
= 31310 143
= 31309 1
+ 1 584
+ 5 11185
= 31314 8
refl 31313
law 31316
subst 31315 584 30965 31067 31317
spec 14708 5 31257
subst 31312 31313 31288 31318 31319
refl 31308
law 31321
subst 31311 31307 31288 31320 31322
+ 31285 1
+ 142 1792
= 31324 31325
= 15245 25466
all 31327
spec 23 127 4479
spec 31328 285 31329
spec 31326 13 31330
subst 31287 31308 31289 31323 31331
subst 31287 31289 31228 31306 31332
+ 18089 8
+ 31285 18
= 31335 31324
refl 31334
law 31337
subst 31336 8 13 15194 31338
+ 1 18
= 31222 31340
refl 31219
law 31342
subst 31341 18038 18089 31248 31343
subst 31226 31334 31284 31339 31344
subst 31226 31284 31228 31333 31345
subst 31226 31228 31229 31283 31346
subst 31225 128 17 30956 31347
subst 31223 584 142 30946 31348
mp 31220 31221 31349
intro 31350
mp 31218 4479 31351
intro 31352
gen 31353
mp 131 4479 31354
intro 31355
dne 31356
mp 31213 4479 31357
intro 31358
gen 31359
mp 146 4479 31360
intro 31361
dne 31362
intro 31363
intro 31364
gen 31365
gen 31366
gen 31367
gen 31368
mp 160 31208 31369
intro 31370
= 18097 17
spec 15991 8 4479
+ 285 18
= 31374 1
= 31374 13
= 1 22598
subst 31377 15096 127 4479 22715
subst 1499 127 15096 31378 9687
+ 1 30312
+ 22598 5
= 1 31381
= 31381 1
+ 22883 5
= 31384 1
+ 5 14350
spec 32 142 25329
+ 17 584
= 31388 25
spec 14469 1 14470
refl 18098
law 31391
subst 31389 143 14350 31390 31392
+ 22883 1
+ 17 1367
= 31394 31395
spec 24978 142 24979
spec 31396 1 31397
subst 31385 18098 31386 31393 31398
subst 31385 31386 31380 31387 31399
= 31381 13
spec 14469 5 14470
refl 15234
law 31403
subst 31401 15096 30312 31402 31404
subst 31383 30900 31380 31400 31405
subst 31382 15234 31380 31406 31404
+ 142 13
+ 285 15168
= 31409 1
+ 5 22598
= 31411 8
refl 31276
law 31413
subst 31412 15096 30312 31402 31414
spec 14709 1 14710
spec 25468 5 31416
subst 31410 31276 31380 31415 31417
= 31374 1367
refl 18097
law 31420
subst 31419 8 13 15194 31421
subst 31375 31408 31380 31418 31422
subst 31375 31380 15234 31407 31423
subst 31376 15096 127 31379 31424
subst 31375 128 17 30956 31425
mp 31372 31373 31426
intro 31427
mp 15993 4479 31428
intro 31429
gen 31430
mp 131 4479 31431
intro 31432
dne 31433
mp 1729 4479 31434
intro 31435
gen 31436
mp 131 4479 31437
intro 31438
dne 31439
intro 31440
intro 31441
gen 31442
gen 31443
gen 31444
mp 141 31371 31445
intro 31446
= 14268 1
spec 121 0 4479
= 17814 1
subst 31450 5 1 4479 14270
mp 31448 31449 31451
intro 31452
intro 31453
gen 31454
gen 31455
mp 126 31447 31456
intro 31457
= 20998 208
spec 115 51 4479
= 1 6
subst 31461 208 328 21025 30696
subst 21003 328 208 31462 21000
mp 31459 31460 31463
intro 31464
gen 31465
mp 118 31458 31466
intro 31467
spec 110 1 4479
mp 3 31469 13660
intro 31470
gen 31471
mp 113 31468 31472
intro 31473
= 18568 1
spec 105 0 4479
mp 31475 31476 21008
intro 31477
gen 31478
mp 108 31474 31479
intro 31480
* 1 0
= 31482 0
spec 100 0 4479
mul0 1
law 31485
mp 31483 31484 31486
intro 31487
gen 31488
mp 103 31481 31489
intro 31490
spec 95 1 4479
mp 56 31492 20904
intro 31493
gen 31494
mp 98 31491 31495
intro 31496
spec 90 51 4479
mp 53 31498 25130
intro 31499
gen 31500
mp 93 31497 31501
intro 31502
* 69 208
* 17 236
= 31504 31505
imp 84 31506
all 31507
* 59 0
* 5 31482
= 31509 31510
ind 84
* 69 0
= 31513 1
= 13456 70
= 1 20353
refl 31482
law 31517
subst 31516 31482 0 31486 31518
refl 20353
law 31520
subst 31515 0 31482 31519 31521
= 1 13456
mul0 5
law 31524
subst 31523 20353 0 31525 31521
subst 7366 20353 31510 31522 31526
mul0 59
law 31528
subst 31514 0 31510 31527 31529
mp 31511 31512 31530
* 462 6
= 31532 1
+ 82 69
* 462 5
+ 31535 462
= 31536 1
+ 83 69
+ 28159 462
= 31539 1
+ 59 5
* 17 31541
+ 69 17
* 127 31543
= 31544 370
= 1 30286
mulS 5 1
law 31547
refl 236
law 31549
subst 31546 236 31541 31548 31550
refl 31542
law 31552
subst 31545 31541 236 31551 31553
= 1 31544
* 127 1128
+ 28159 370
= 31556 31557
spec 25871 59 25872
spec 31558 5 31559
subst 31555 31542 31538 31560 31553
subst 31540 31542 31505 31554 31561
= 31536 27291
refl 31534
law 31564
subst 31563 82 83 4479 31565
subst 31537 31538 31505 31562 31566
mulS 69 1
law 31568
subst 31533 31534 31505 31567 31569
intro 31570
gen 31571
mp 31508 31531 31572
gen 31573
gen 31574
mp 87 31503 31575
intro 31576
* 2390 5
= 31578 1
* 1 18
* 5 2390
= 31581 1
+ 1405 64
+ 11910 8636
= 31584 1
+ 70 64
+ 163 8636
= 31587 1481
spec 66 1 4479
spec 65 5 31589
refl 31586
law 31591
subst 31588 64 59 31590 31592
= 31584 30365
spec 65 17 31589
refl 31583
law 31596
subst 31594 1405 70 31595 31597
subst 31585 31586 77 31593 31598
* 5 128
+ 11910 59
= 31600 31601
spec 73 17 25122
spec 31602 5 31603
subst 31582 31583 77 31599 31604
* 2390 1
* 1 2390
= 31606 31607
spec 66 18 4479
spec 31608 1 31609
subst 31579 31580 77 31605 31610
gen 31611
gen 31612
gen 31613
mp 81 31577 31614
intro 31615
* 17 30490
+ 69 235
= 31617 31618
imp 72 31619
all 31620
* 5 18568
+ 59 20353
= 31622 31623
ind 72
* 17 14268
= 31626 1
= 69 1
+ 59 0
+ 69 0
= 31630 1128
refl 31629
law 31632
subst 31631 0 20353 31526 31633
= 1 31630
add0 59
law 31636
subst 31635 31629 59 31637 31633
subst 31628 31629 31623 31634 31638
= 31626 70
refl 31622
law 31641
subst 31640 18568 1 21008 31642
subst 31627 59 31623 31639 31643
mp 31624 31625 31644
* 127 30505
= 31646 1
* 17 9
* 127 30503
= 31649 1
+ 68 17
* 127 18
+ 31652 127
= 31653 1
+ 71 17
+ 462 163
+ 31656 127
= 31657 1
+ 70 17
+ 69 31659
+ 163 127
+ 462 31661
= 31662 1146
mulS 17 1
law 31664
subst 30207 235 31659 31665 30209
refl 31660
law 31667
subst 31663 31659 235 31666 31668
+ 31656 1
+ 462 1481
= 31670 31671
+ 13711 1
+ 1451 8
= 31673 31674
all 31675
spec 23 69 4479
spec 31676 70 31677
spec 31672 17 31678
subst 31658 31660 31618 31669 31679
= 31653 14752
refl 31651
law 31682
subst 31681 68 71 4479 31683
subst 31654 31655 31618 31680 31684
mulS 17 8
law 31686
subst 31650 31651 31618 31685 31687
= 31646 370
refl 31617
law 31690
subst 31689 30490 9 30508 31691
subst 31647 31648 31618 31688 31692
intro 31693
gen 31694
mp 31621 31645 31695
gen 31696
gen 31697
mp 75 31616 31698
intro 31699
= 236 29011
imp 65 31701
all 31702
= 31482 48
ind 65
= 20353 1
= 1 13662
refl 48
law 31708
subst 31707 48 0 9689 31709
subst 31706 0 48 31710 31486
mp 31704 31705 31711
= 30286 1
= 31543 1
+ 64 5
* 6 17
= 1 31716
spec 62 1 4479
spec 61 5 31718
refl 29011
law 31720
subst 31717 29011 31715 31719 31721
= 31543 42
refl 31541
law 31724
subst 31723 59 64 4479 31725
subst 31714 31715 29011 31722 31726
subst 31713 31541 29011 31727 31548
intro 31728
gen 31729
mp 31703 31712 31730
gen 31731
mp 67 31700 31732
intro 31733
* 6 208
+ 236 208
= 31735 31736
imp 61 31737
all 31738
+ 31482 0
= 29129 31740
ind 61
= 29133 1
+ 20353 0
= 1 31744
add0 31482
law 31746
refl 31740
law 31748
subst 31745 31740 31482 31747 31749
subst 7366 31482 31740 31750 31519
subst 31743 0 31740 31751 29137
mp 31741 31742 31752
* 183 6
= 31754 1
+ 18783 183
= 31756 1
+ 60 6
+ 69 5
+ 31759 183
= 31760 1
+ 60 5
s 31762
+ 31759 17
s 31764
= 31765 1
+ 31541 1
s 31767
+ 31543 5
s 31769
= 31770 1
+ 31541 208
+ 31543 6
= 31773 30721
refl 31772
law 31775
subst 31774 31541 236 31551 31776
= 1 31773
addS 31541 1
law 31779
subst 31778 31772 31768 31780 31776
subst 31771 31772 31736 31777 31781
= 31765 208
+ 31759 1
+ 1128 5
= 31784 31785
+ 554 1
+ 1146 5
= 31787 31788
all 31789
spec 29 59 4479
spec 31790 1 31791
spec 31786 5 31792
refl 31763
law 31794
subst 31783 31762 31767 31793 31795
subst 31766 31768 31736 31782 31796
addS 60 5
law 31798
subst 31761 31763 31736 31797 31799
= 31756 30725
subst 31801 58 60 4479 29257
subst 31757 31758 31736 31800 31802
mulS 6 1
law 31804
subst 31755 29255 31736 31803 31805
intro 31806
gen 31807
mp 31739 31753 31808
gen 31809
mp 63 31734 31810
intro 31811
* 51 208
= 31813 208
imp 56 31814
all 31815
* 51 0
= 31817 0
ind 56
mul0 51
law 31820
mp 31818 31819 31821
* 51 6
= 31823 1
+ 55 51
+ 251 51
= 31826 1
+ 55 0
s 31828
+ 251 0
s 31830
= 31831 1
subst 21018 55 1 4479 21020
= 31831 208
add0 55
law 31835
refl 31829
law 31837
subst 31834 31828 55 31836 31838
subst 31832 20988 208 31833 31839
addS 55 0
law 31841
subst 31827 31829 208 31840 31842
mulS 51 1
law 31844
subst 31824 31825 208 31843 31845
intro 31846
gen 31847
mp 31816 31822 31848
mp 57 31812 31849
intro 31850
= 25070 1
+ 31482 1
+ 20353 5
= 31854 1
= 31854 13
refl 31853
law 31857
subst 31856 31482 0 31486 31858
subst 31855 2 1 13660 31859
mulS 1 0
law 31861
subst 31852 31853 1 31860 31862
gen 31863
mp 54 31851 31864
intro 31865
= 9863 0
imp 49 31867
all 31868
* 0 0
= 31870 0
ind 49
mul0 0
law 31873
mp 31871 31872 31874
* 0 6
= 31876 1
+ 48 0
+ 13662 0
= 31879 1
add0 48
law 31881
subst 31880 48 0 4479 31882
mulS 0 1
law 31884
subst 31877 31878 0 31883 31885
intro 31886
gen 31887
mp 31869 31875 31888
mp 50 31866 31889
intro 31890
= 128 25
imp 31892 18619
= 143 8
imp 31894 13730
all 31895
spec 40 17 4479
spec 31896 5 31897
spec 31893 1 31898
= 150 1
= 14717 1
spec 14 5 20999
subst 31901 13 8 31902 4479
subst 31900 42 8 31903 14755
mp 36 31899 31904
intro 31905
gen 31906
gen 31907
gen 31908
mp 47 31891 31909
intro 31910
+ 17 208
= 31912 30490
imp 31913 37
imp 38 31914
all 31915
= 14268 18568
imp 31917 119
ind 38
subst 31450 18568 1 21008 4479
subst 1468 14268 1 31920 30737
intro 31921
mp 31918 31919 31922
= 30773 9
inj 25 8
law 31925
+ 127 6
= 31927 1
subst 31928 30490 9 30508 4479
= 1 31927
addS 17 1
law 31931
refl 31912
law 31933
subst 31930 31912 30773 31932 31934
subst 30776 31912 9 31929 31935
mp 31924 31926 31936
mp 36 4479 31937
intro 31938
intro 31939
gen 31940
mp 31916 31923 31941
gen 31942
gen 31943
mp 41 31911 31944
intro 31945
+ 127 18
= 31947 1
+ 2390 5
= 31949 1
+ 15168 1
+ 15298 1
= 31952 25724
spec 24978 17 24979
spec 31953 1 31954
= 31949 13
spec 14753 5 14754
refl 19
law 31958
subst 31956 18 15168 31957 31959
subst 31950 31951 31 31955 31960
= 1 31949
+ 2390 1
= 31963 25723
spec 18117 5 18118
spec 31964 1 31965
subst 31962 19 20 31966 31959
subst 31948 19 31 31961 31967
gen 31968
gen 31969
gen 31970
mp 35 31946 31971
intro 31972
+ 17 13
+ 150 17
= 1 31975
spec 18117 1 18118
spec 24977 5 31977
refl 26
law 31979
subst 31976 26 31974 31978 31980
= 31947 128
refl 20
law 31983
subst 31982 8 13 15194 31984
subst 31948 31974 26 31981 31985
subst 31950 20 26 31986 31966
gen 31987
gen 31988
gen 31989
mp 30 31973 31990
intro 31991
+ 18 208
+ 17 30490
= 31993 31994
imp 21 31995
all 31996
+ 8 0
+ 5 18568
= 31998 31999
ind 21
+ 18 0
= 32002 1
= 18 25
= 1 14268
refl 18568
law 32006
subst 32005 18568 1 21008 32007
subst 32004 1 18568 32008 10138
add0 8
law 32010
subst 32003 8 31999 32009 32011
mp 32000 32001 32012
+ 2390 6
= 32014 1
s 19
s 31949
= 32017 1
s 20
s 31947
= 32020 1
+ 17 9
+ 127 30503
= 32023 128
refl 32022
law 32025
subst 32024 9 30490 30511 32026
= 1 32023
addS 17 8
law 32029
subst 32028 32022 32019 32030 32026
subst 32021 32022 31994 32027 32031
= 32017 208
refl 32016
law 32034
subst 32033 19 20 4479 32035
subst 32018 32019 31994 32032 32036
addS 18 1
law 32038
subst 32015 32016 31994 32037 32039
intro 32040
gen 32041
mp 31997 32013 32042
gen 32043
gen 32044
mp 24 31992 32045
intro 32046
= 30490 27474
imp 14 32048
all 32049
= 18568 2
ind 14
= 1 15235
refl 2
law 32054
subst 32053 2 1 13660 32055
subst 31448 1 2 32056 21008
mp 32051 32052 32057
s 13
= 1 27477
spec 11 1 4479
spec 10 5 32061
subst 32060 27474 32059 32062 27522
= 30503 208
refl 9
law 32065
subst 32064 8 13 4479 32066
subst 30504 32059 27474 32063 32067
subst 30733 9 27474 32068 30508
intro 32069
gen 32070
mp 32050 32058 32071
gen 32072
mp 16 32047 32073
intro 32074
+ 6 208
s 30490
= 32076 32077
imp 10 32078
all 32079
+ 208 0
= 32081 21004
ind 10
+ 6 0
= 32084 1
subst 30677 1 18568 32008 30696
add0 208
law 32087
subst 32085 208 21004 32086 32088
mp 32082 32083 32089
+ 183 6
= 32091 1
s 7
s 27480
= 32094 1
s 9
s 30503
= 32097 208
refl 32096
law 32099
subst 32098 9 30490 30511 32100
= 32094 208
refl 32093
law 32103
subst 32102 7 9 4479 32104
subst 32095 32096 32077 32101 32105
addS 6 1
law 32107
subst 32092 32093 32077 32106 32108
intro 32109
gen 32110
mp 32080 32090 32111
gen 32112
mp 12 32075 32113
intro 32114
+ 0 208
= 32116 208
imp 3 32117
all 32118
+ 0 0
= 32120 0
ind 3
mp 32121 32122 10134
+ 0 6
= 32124 1
s 2
s 15235
= 32127 208
refl 32126
law 32129
subst 32128 2 1 4479 32130
addS 0 1
law 32132
subst 32125 32126 208 32131 32133
intro 32134
gen 32135
mp 32119 32123 32136
mp 4 32115 32137"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 12
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 5
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 12 result15
    (link Peanis.Theory.pa target part15.rest 5 result16
    (link Peanis.Theory.pa target part16.rest 2 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n2) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2)))) → False)) → False) → ((∀ n9 : Nat, ((((((∀ n10 : Nat, (((n2 + n10) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n0) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n10 : Nat, (((n2 * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n2) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n4) → False)) → False) → ((∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n4) → False)) → False) → ((((n4 * n5) + n9) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n2) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2)))) → False)) → False) → ((∀ n9 : Nat, ((((((∀ n10 : Nat, (((n2 + n10) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n1 = 0) → (n6 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n1) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n2) → False)) → False) → (((n1 = 0) → False) → (((∀ n10 : Nat, (((n2 * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n2) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2)))) → False)) → False) → False) → (n6 = 0)) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 = 0) → (n8 = 0)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n7) → False)) → False) → ((∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n7) → False)) → False) → ((((n7 * n8) + n9) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n9 : Nat, (((n5 * n9) = n8) → False)) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n2)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n2)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2))))) → (∃ n9 : Nat, (((∃ n10 : Nat, ((n2 + n10) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n10)))))))) ∧ ((n10 * n9) = n0))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n2)) → (((n0 = 0) → False) → ((∃ n10 : Nat, ((n2 * n10) = n9)) → False)))))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n2)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n2)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2))))) → False) → (n3 = 0))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n4)))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n4)) → (∃ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n4)) ∧ (((n4 * n5) + n9) = n0))))) → (((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n2)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n2)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2))))) → (∃ n9 : Nat, (((∃ n10 : Nat, ((n2 + n10) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n1 = 0) → (n6 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n10)))))))) ∧ ((n10 * n9) = n1))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n2)) → (((n1 = 0) → False) → ((∃ n10 : Nat, ((n2 * n10) = n9)) → False)))))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n2)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n2)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2))))) → False) → (n6 = 0))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n7)))))))) → ((((n7 = 0) → (n8 = 0)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n7)) → (∃ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n7)) ∧ (((n7 * n8) + n9) = n1))))) → (∃ n9 : Nat, ((n5 * n9) = n8)))))))))))))))))) :=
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
