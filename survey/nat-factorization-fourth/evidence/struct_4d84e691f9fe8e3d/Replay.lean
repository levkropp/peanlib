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
= 5 0
imp 26 7
v n4
= 4 28
imp 29 7
all 30
imp 31 7
v n5
= 11 33
imp 34 7
all 35
imp 36 7
= 3 28
imp 18 38
imp 37 39
all 40
imp 41 7
imp 32 42
imp 43 7
+ 33 3
= 45 1
imp 46 7
all 47
imp 48 7
v n3
= 50 0
imp 49 51
= 33 0
imp 53 51
* 1 5
s 55
= 4 56
imp 57 7
all 58
imp 59 7
* 3 56
+ 61 1
= 12 62
imp 63 7
all 64
imp 65 7
imp 66 7
imp 60 67
imp 68 7
s 12
+ 70 3
v n9
= 71 72
imp 73 7
all 74
imp 75 7
s 5
+ 77 3
* 70 50
s 79
= 78 80
imp 81 7
all 82
imp 83 7
* 3 80
+ 85 5
= 28 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 84 91
imp 92 7
v n10
* 5 94
s 95
+ 96 3
s 70
* 98 50
s 99
= 97 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 95
= 28 106
imp 107 7
all 108
imp 109 7
imp 110 7
imp 104 111
imp 112 7
imp 93 113
imp 76 114
all 115
all 116
s 50
+ 118 3
v n7
s 120
* 121 5
s 122
= 119 123
imp 124 7
all 125
imp 126 7
* 3 123
+ 128 50
= 12 129
imp 130 7
all 131
imp 132 7
imp 133 7
imp 127 134
imp 135 7
imp 136 7
imp 117 137
imp 138 7
imp 139 7
imp 69 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 145 7
all 146
imp 147 7
* 3 5
v n6
= 149 150
imp 151 7
imp 148 152
imp 153 7
imp 154 7
all 155
imp 156 7
= 4 33
imp 158 7
all 159
imp 160 7
imp 53 7
* 33 3
= 163 5
imp 164 7
all 165
imp 166 7
imp 167 7
imp 162 168
imp 161 169
imp 170 7
imp 157 171
imp 172 7
imp 173 7
imp 54 174
imp 175 7
imp 176 7
imp 52 177
imp 178 7
imp 179 7
all 180
imp 181 7
imp 44 182
imp 44 7
= 12 0
imp 184 185
imp 186 7
imp 183 187
imp 188 7
= 71 120
imp 190 7
all 191
imp 192 7
v n8
* 5 194
s 195
+ 196 3
= 197 100
imp 198 7
all 199
imp 200 7
+ 105 195
= 28 202
imp 203 7
all 204
imp 205 7
imp 206 7
imp 201 207
imp 208 7
imp 93 209
imp 193 210
all 211
all 212
s 28
+ 214 3
s 33
* 216 5
s 217
= 215 218
imp 219 7
all 220
imp 221 7
* 3 218
+ 223 28
= 12 224
imp 225 7
all 226
imp 227 7
imp 228 7
imp 222 229
imp 230 7
imp 231 7
imp 213 232
imp 233 7
imp 234 7
imp 69 235
imp 236 7
imp 237 7
all 238
imp 239 7
imp 240 7
all 241
imp 242 7
= 3 0
imp 26 244
+ 1 3
= 246 12
imp 247 7
all 248
imp 249 7
= 78 50
imp 251 7
all 252
imp 253 7
* 12 5
+ 255 3
= 256 33
imp 257 7
imp 254 258
imp 259 7
imp 260 7
all 261
imp 262 7
imp 250 263
imp 264 7
imp 245 265
imp 266 7
imp 16 17
imp 37 268
all 269
imp 267 270
imp 243 271
imp 189 272
all 273
all 274
all 275
imp 27 276
imp 25 277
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
= 55 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
s 17
+ 158 1
= 159 6
imp 160 83
all 161
imp 162 83
imp 107 163
all 164
all 165
= 7 5
imp 167 83
all 168
imp 169 83
imp 170 83
all 171
= 159 5
imp 173 83
all 174
imp 175 83
imp 103 83
imp 176 177
all 178
all 179
= 1 0
imp 181 83
s 1
= 5 183
imp 184 83
all 185
imp 186 83
imp 182 187
all 188
imp 107 83
= 8 17
imp 191 83
all 192
imp 193 83
imp 190 194
all 195
all 196
imp 177 176
imp 107 198
all 199
all 200
imp 194 103
imp 107 202
all 203
all 204
= 8 0
imp 206 181
all 207
all 208
* 17 183
* 5 183
= 210 211
imp 212 37
imp 116 213
all 214
all 215
all 216
all 213
all 218
all 219
= 127 51
imp 221 83
all 222
imp 223 83
= 5 0
imp 224 225
= 17 0
imp 227 225
s 51
+ 229 1
* 51 5
s 231
= 230 232
imp 233 83
all 234
imp 235 83
* 1 232
+ 237 51
= 17 238
imp 239 83
all 240
imp 241 83
imp 242 83
imp 236 243
imp 244 83
v n7
= 159 246
imp 247 83
all 248
imp 249 83
* 158 111
s 251
= 7 252
imp 253 83
all 254
imp 255 83
* 1 252
+ 257 5
= 126 258
imp 259 83
all 260
imp 261 83
imp 262 83
imp 256 263
imp 264 83
v n9
* 5 266
s 267
+ 268 1
s 158
* 270 111
s 271
= 269 272
imp 273 83
all 274
imp 275 83
* 1 272
+ 277 267
= 126 278
imp 279 83
all 280
imp 281 83
imp 282 83
imp 276 283
imp 284 83
imp 265 285
imp 250 286
all 287
all 288
s 111
+ 290 1
v n5
s 292
* 293 5
s 294
= 291 295
imp 296 83
all 297
imp 298 83
* 1 295
+ 300 111
= 17 301
imp 302 83
all 303
imp 304 83
imp 305 83
imp 299 306
imp 307 83
imp 308 83
imp 289 309
imp 310 83
imp 311 83
imp 245 312
imp 313 83
imp 314 83
all 315
imp 316 83
imp 317 83
all 318
imp 319 83
= 64 111
imp 321 83
imp 320 322
imp 323 83
imp 324 83
all 325
imp 326 83
= 230 126
imp 328 83
all 329
imp 330 83
imp 227 83
* 126 1
= 333 5
imp 334 83
all 335
imp 336 83
imp 337 83
imp 332 338
imp 331 339
imp 340 83
imp 327 341
imp 342 83
imp 343 83
imp 228 344
imp 345 83
imp 346 83
imp 226 347
imp 348 83
imp 349 340
all 350
all 351
all 352
all 353
= 7 17
imp 355 83
all 356
imp 357 83
imp 190 358
all 359
all 360
s 126
+ 362 1
= 363 293
imp 364 83
all 365
imp 366 83
* 362 5
+ 368 111
= 369 292
* 362 1
+ 371 17
= 372 292
imp 373 194
imp 370 374
imp 367 375
all 376
all 377
all 378
all 379
all 380
all 381
= 159 290
imp 383 83
all 384
imp 385 83
* 290 1
+ 387 17
= 388 126
imp 389 83
all 390
imp 391 83
imp 392 83
imp 386 393
imp 394 83
= 7 290
imp 396 83
all 397
imp 398 83
+ 387 5
= 400 126
imp 401 83
all 402
imp 403 83
imp 404 83
imp 399 405
imp 406 83
imp 407 103
imp 395 408
all 409
all 410
all 411
all 412
* 252 1
+ 414 5
= 415 126
imp 416 83
all 417
imp 418 83
imp 419 83
imp 256 420
imp 421 83
imp 265 422
all 423
all 424
all 425
all 426
* 290 126
s 428
= 159 429
imp 430 83
all 431
imp 432 83
* 1 429
+ 434 17
= 292 435
imp 436 83
all 437
imp 438 83
imp 439 83
imp 433 440
imp 441 83
= 7 429
imp 443 83
all 444
imp 445 83
+ 434 5
= 292 447
imp 448 83
all 449
imp 450 83
imp 451 83
imp 446 452
imp 453 83
imp 454 103
imp 442 455
all 456
all 457
all 458
all 459
all 460
= 159 0
imp 462 83
all 463
imp 464 83
v n6
* 5 466
s 467
+ 468 1
= 469 272
imp 470 83
all 471
imp 472 83
+ 277 467
= 126 474
imp 475 83
all 476
imp 477 83
imp 478 83
imp 473 479
imp 480 83
imp 265 481
imp 465 482
all 483
all 484
= 291 232
imp 486 83
all 487
imp 488 83
+ 237 111
= 17 490
imp 491 83
all 492
imp 493 83
imp 494 83
imp 489 495
imp 496 83
imp 497 83
imp 485 498
imp 499 83
imp 500 83
imp 245 501
imp 502 83
imp 503 83
all 504
imp 505 83
imp 506 83
all 507
imp 508 83
= 1 51
imp 509 510
all 511
all 512
+ 51 1
= 514 6
imp 515 83
all 516
imp 517 83
all 518
= 400 17
imp 520 83
all 521
imp 522 83
imp 523 83
imp 399 524
imp 525 83
imp 526 83
all 527
imp 528 83
all 529
all 530
imp 422 265
all 532
all 533
all 534
all 535
imp 265 83
all 537
imp 538 83
all 539
all 540
all 541
s 466
= 159 543
imp 544 83
all 545
imp 546 83
* 5 246
s 548
+ 549 1
= 550 272
imp 551 83
all 552
imp 553 83
+ 277 548
= 126 555
imp 556 83
all 557
imp 558 83
imp 559 83
imp 554 560
imp 561 83
imp 265 562
imp 547 563
all 564
all 565
s 362
* 567 5
s 568
= 291 569
imp 570 83
all 571
imp 572 83
* 1 569
+ 574 111
= 17 575
imp 576 83
all 577
imp 578 83
imp 579 83
imp 573 580
imp 581 83
imp 582 83
imp 566 583
imp 584 83
imp 585 83
imp 245 586
imp 587 83
imp 588 83
all 589
imp 590 83
imp 591 83
all 592
imp 593 83
v n8
* 5 595
s 596
+ 597 1
= 598 272
imp 599 83
all 600
imp 601 83
+ 277 596
= 126 603
imp 604 83
all 605
imp 606 83
imp 607 83
imp 602 608
imp 609 83
imp 265 610
imp 250 611
all 612
all 613
imp 614 309
imp 615 83
imp 616 83
imp 245 617
imp 618 83
imp 619 83
all 620
imp 621 83
imp 622 83
all 623
imp 624 83
* 1 111
= 5 626
imp 627 83
imp 625 628
imp 629 83
imp 630 83
all 631
imp 632 83
imp 594 633
all 634
all 635
all 636
= 514 17
imp 638 83
all 639
imp 640 83
= 514 5
imp 642 83
all 643
imp 644 83
= 514 69
imp 646 83
all 647
imp 648 83
imp 645 649
imp 641 650
all 651
all 652
= 159 466
imp 654 83
all 655
imp 656 83
imp 657 563
all 658
all 659
s 368
= 291 661
imp 662 83
all 663
imp 664 83
* 1 661
+ 666 111
= 17 667
imp 668 83
all 669
imp 670 83
imp 671 83
imp 665 672
imp 673 83
imp 674 83
imp 660 675
imp 676 83
imp 677 83
imp 245 678
imp 679 83
imp 680 83
all 681
imp 682 83
imp 683 83
all 684
imp 685 83
imp 686 645
all 687
all 688
imp 645 689
all 690
= 230 111
imp 692 83
all 693
imp 694 83
= 59 126
imp 696 83
all 697
imp 698 83
imp 510 83
= 1 111
imp 700 701
imp 699 702
all 703
imp 704 83
imp 695 705
imp 706 83
imp 224 227
= 126 0
imp 709 227
= 159 595
imp 711 83
all 712
imp 713 83
imp 714 286
all 715
all 716
* 543 5
s 718
= 291 719
imp 720 83
all 721
imp 722 83
* 1 719
+ 724 111
= 17 725
imp 726 83
all 727
imp 728 83
imp 729 83
imp 723 730
imp 731 83
imp 732 83
imp 717 733
imp 734 83
imp 735 83
imp 245 736
imp 737 83
imp 738 83
all 739
imp 740 83
imp 741 83
all 742
imp 743 83
= 64 292
imp 745 83
imp 744 746
imp 747 83
imp 748 83
all 749
imp 750 83
imp 709 83
imp 752 338
imp 331 753
imp 754 83
imp 751 755
imp 756 83
imp 757 83
imp 710 758
imp 759 83
imp 760 83
imp 708 761
imp 762 83
imp 763 83
all 764
imp 765 83
imp 707 766
imp 707 83
imp 768 225
imp 769 83
imp 767 770
imp 771 83
imp 772 687
all 773
all 774
all 775
all 776
= 363 295
imp 778 83
all 779
imp 780 83
+ 300 126
= 17 782
imp 783 83
all 784
imp 785 83
imp 786 83
imp 781 787
imp 788 83
imp 789 83
imp 614 790
imp 791 83
imp 792 83
imp 245 793
imp 794 83
imp 795 83
all 796
imp 797 83
imp 798 83
all 799
imp 800 83
imp 625 103
imp 801 802
all 803
all 804
all 805
all 806
+ 292 1
= 808 51
imp 809 83
all 810
imp 811 83
imp 812 227
= 111 0
imp 814 227
v n10
* 5 816
s 817
+ 818 1
= 819 272
imp 820 83
all 821
imp 822 83
+ 277 817
= 126 824
imp 825 83
all 826
imp 827 83
imp 828 83
imp 823 829
imp 830 83
imp 265 831
imp 714 832
all 833
all 834
imp 835 733
imp 836 83
imp 837 83
imp 245 838
imp 839 83
imp 840 83
all 841
imp 842 83
imp 843 83
all 844
imp 845 83
* 1 17
= 847 126
imp 848 83
imp 846 849
imp 850 83
imp 851 83
all 852
imp 853 83
= 230 292
imp 855 83
all 856
imp 857 83
imp 814 83
* 292 1
= 860 17
imp 861 83
all 862
imp 863 83
imp 864 83
imp 859 865
imp 858 866
imp 867 83
imp 854 868
imp 869 83
imp 870 83
imp 815 871
imp 872 83
imp 873 83
imp 813 874
imp 875 83
imp 320 321
imp 876 877
all 878
all 879
all 880
all 881
all 882
imp 686 699
imp 772 884
all 885
all 886
all 887
all 888
imp 645 187
all 890
= 291 292
imp 892 83
all 893
imp 894 83
* 126 111
+ 896 17
= 897 292
imp 898 83
imp 895 899
imp 900 83
= 7 292
imp 902 83
all 903
imp 904 83
* 126 5
+ 906 1
= 907 292
imp 908 83
imp 905 909
imp 910 83
= 111 5
= 17 1
imp 913 83
imp 912 914
imp 915 83
imp 911 916
imp 901 917
all 918
all 919
all 920
all 921
all 922
all 923
= 514 111
imp 925 83
all 926
imp 927 83
= 7 126
imp 929 83
all 930
imp 931 83
* 111 17
+ 933 1
= 934 126
imp 935 83
imp 932 936
imp 937 83
imp 938 83
all 939
imp 940 83
imp 928 941
imp 942 83
imp 228 943
imp 944 83
imp 227 181
+ 147 1
= 947 126
imp 948 83
imp 932 949
imp 950 83
imp 951 83
all 952
imp 953 83
imp 928 954
imp 955 83
imp 946 956
imp 957 83
imp 958 103
imp 945 959
all 960
all 961
all 962
all 963
= 7 111
imp 965 83
all 966
imp 967 83
+ 69 1
= 969 111
imp 970 83
imp 968 971
imp 972 83
imp 973 945
all 974
all 975
all 976
all 977
= 59 292
imp 979 83
all 980
imp 981 83
= 1 126
imp 700 983
imp 982 984
all 985
imp 986 83
imp 331 987
imp 988 83
imp 812 814
= 292 0
imp 991 814
= 159 266
imp 993 83
all 994
imp 995 83
imp 996 832
all 997
all 998
s 246
* 1000 5
s 1001
= 291 1002
imp 1003 83
all 1004
imp 1005 83
* 1 1002
+ 1007 111
= 17 1008
imp 1009 83
all 1010
imp 1011 83
imp 1012 83
imp 1006 1013
imp 1014 83
imp 1015 83
imp 999 1016
imp 1017 83
imp 1018 83
imp 245 1019
imp 1020 83
imp 1021 83
all 1022
imp 1023 83
imp 1024 83
all 1025
imp 1026 83
= 64 466
imp 1028 83
imp 1027 1029
imp 1030 83
imp 1031 83
all 1032
imp 1033 83
imp 991 83
= 860 5
imp 1036 83
all 1037
imp 1038 83
imp 1039 83
imp 1035 1040
imp 858 1041
imp 1042 83
imp 1034 1043
imp 1044 83
imp 1045 83
imp 992 1046
imp 1047 83
imp 1048 83
imp 990 1049
imp 1050 83
imp 1051 83
all 1052
imp 1053 83
imp 989 1054
imp 989 83
imp 1056 227
imp 1057 83
imp 1055 1058
imp 1059 83
imp 225 181
= 969 292
imp 1062 83
imp 968 1063
imp 1064 83
imp 1065 83
all 1066
imp 1067 83
imp 641 1068
imp 1069 83
imp 1061 1070
imp 1071 83
imp 1072 696
imp 801 1073
imp 1060 1074
all 1075
all 1076
all 1077
all 1078
all 1079
= 230 5
imp 1081 83
all 1082
imp 1083 83
= 59 17
imp 1085 83
all 1086
imp 1087 83
= 1 5
imp 700 1089
imp 1088 1090
all 1091
imp 1092 83
imp 1084 1093
imp 1094 83
imp 225 83
imp 1072 338
imp 801 1097
imp 1060 1098
all 1099
all 1100
all 1101
imp 1096 1102
imp 1095 1103
all 1104
all 1105
= 934 466
imp 1107 83
imp 932 1108
imp 1109 83
imp 1110 83
all 1111
imp 1112 83
imp 928 1113
imp 1114 83
imp 228 1115
imp 1116 83
+ 293 1
= 1118 719
imp 1119 83
all 1120
imp 1121 83
+ 724 292
= 17 1123
imp 1124 83
all 1125
imp 1126 83
imp 1127 83
imp 1122 1128
imp 1129 83
imp 1130 83
imp 717 1131
imp 1132 83
imp 1133 83
imp 245 1134
imp 1135 83
imp 1136 83
all 1137
imp 1138 83
imp 1139 83
all 1140
imp 1141 83
= 59 466
imp 1143 83
all 1144
imp 1145 83
= 1 292
imp 700 1147
imp 1146 1148
all 1149
imp 1150 83
imp 858 1151
imp 1152 83
+ 466 1
= 1154 51
imp 1155 83
all 1156
imp 1157 83
imp 1158 709
= 466 0
imp 1160 709
= 159 816
imp 1162 83
all 1163
imp 1164 83
v n11
* 5 1166
s 1167
+ 1168 1
= 1169 272
imp 1170 83
all 1171
imp 1172 83
+ 277 1167
= 126 1174
imp 1175 83
all 1176
imp 1177 83
imp 1178 83
imp 1173 1179
imp 1180 83
imp 265 1181
imp 1165 1182
all 1183
all 1184
s 595
* 1186 5
s 1187
= 291 1188
imp 1189 83
all 1190
imp 1191 83
* 1 1188
+ 1193 111
= 17 1194
imp 1195 83
all 1196
imp 1197 83
imp 1198 83
imp 1192 1199
imp 1200 83
imp 1201 83
imp 1185 1202
imp 1203 83
imp 1204 83
imp 245 1205
imp 1206 83
imp 1207 83
all 1208
imp 1209 83
imp 1210 83
all 1211
imp 1212 83
= 64 246
imp 1214 83
imp 1213 1215
imp 1216 83
imp 1217 83
all 1218
imp 1219 83
= 230 466
imp 1221 83
all 1222
imp 1223 83
imp 1160 83
* 466 1
= 1226 5
imp 1227 83
all 1228
imp 1229 83
imp 1230 83
imp 1225 1231
imp 1224 1232
imp 1233 83
imp 1220 1234
imp 1235 83
imp 1236 83
imp 1161 1237
imp 1238 83
imp 1239 83
imp 1159 1240
imp 1241 83
imp 1242 83
all 1243
imp 1244 83
imp 1153 1245
imp 1153 83
imp 1247 814
imp 1248 83
imp 1246 1249
imp 1250 83
= 59 246
imp 1252 83
all 1253
imp 1254 83
= 1 466
imp 700 1256
imp 1255 1257
all 1258
imp 1259 83
imp 1224 1260
imp 1261 83
+ 246 1
= 1263 51
imp 1264 83
all 1265
imp 1266 83
imp 1267 991
= 246 0
imp 1269 991
= 159 1166
imp 1271 83
all 1272
imp 1273 83
v n12
* 5 1275
s 1276
+ 1277 1
= 1278 272
imp 1279 83
all 1280
imp 1281 83
+ 277 1276
= 126 1283
imp 1284 83
all 1285
imp 1286 83
imp 1287 83
imp 1282 1288
imp 1289 83
imp 265 1290
imp 1274 1291
all 1292
all 1293
s 266
* 1295 5
s 1296
= 291 1297
imp 1298 83
all 1299
imp 1300 83
* 1 1297
+ 1302 111
= 17 1303
imp 1304 83
all 1305
imp 1306 83
imp 1307 83
imp 1301 1308
imp 1309 83
imp 1310 83
imp 1294 1311
imp 1312 83
imp 1313 83
imp 245 1314
imp 1315 83
imp 1316 83
all 1317
imp 1318 83
imp 1319 83
all 1320
imp 1321 83
= 64 595
imp 1323 83
imp 1322 1324
imp 1325 83
imp 1326 83
all 1327
imp 1328 83
= 230 246
imp 1330 83
all 1331
imp 1332 83
imp 1269 83
* 246 1
= 1335 5
imp 1336 83
all 1337
imp 1338 83
imp 1339 83
imp 1334 1340
imp 1333 1341
imp 1342 83
imp 1329 1343
imp 1344 83
imp 1345 83
imp 1270 1346
imp 1347 83
imp 1348 83
imp 1268 1349
imp 1350 83
imp 1351 83
all 1352
imp 1353 83
imp 1262 1354
imp 1262 83
imp 1356 709
imp 1357 83
imp 1355 1358
imp 1359 83
+ 543 1
= 1361 1002
imp 1362 83
all 1363
imp 1364 83
+ 1007 466
= 17 1366
imp 1367 83
all 1368
imp 1369 83
imp 1370 83
imp 1365 1371
imp 1372 83
imp 1373 83
imp 999 1374
imp 1375 83
imp 1376 83
imp 245 1377
imp 1378 83
imp 1379 83
all 1380
imp 1381 83
imp 1382 83
all 1383
imp 1384 83
imp 814 181
= 514 126
imp 1387 83
all 1388
imp 1389 83
= 907 246
imp 1391 83
imp 905 1392
imp 1393 83
imp 1394 83
all 1395
imp 1396 83
imp 1390 1397
imp 1398 83
imp 1386 1399
imp 1400 83
imp 1401 1231
imp 1385 1402
imp 1360 1403
= 59 595
imp 1405 83
all 1406
imp 1407 83
= 1 246
imp 700 1409
imp 1408 1410
all 1411
imp 1412 83
imp 1333 1413
imp 1414 83
+ 595 1
= 1416 51
imp 1417 83
all 1418
imp 1419 83
imp 1420 1160
= 595 0
imp 1422 1160
= 159 1275
imp 1424 83
all 1425
imp 1426 83
v n13
* 5 1428
s 1429
+ 1430 1
= 1431 272
imp 1432 83
all 1433
imp 1434 83
+ 277 1429
= 126 1436
imp 1437 83
all 1438
imp 1439 83
imp 1440 83
imp 1435 1441
imp 1442 83
imp 265 1443
imp 1427 1444
all 1445
all 1446
s 816
* 1448 5
s 1449
= 291 1450
imp 1451 83
all 1452
imp 1453 83
* 1 1450
+ 1455 111
= 17 1456
imp 1457 83
all 1458
imp 1459 83
imp 1460 83
imp 1454 1461
imp 1462 83
imp 1463 83
imp 1447 1464
imp 1465 83
imp 1466 83
imp 245 1467
imp 1468 83
imp 1469 83
all 1470
imp 1471 83
imp 1472 83
all 1473
imp 1474 83
= 64 266
imp 1476 83
imp 1475 1477
imp 1478 83
imp 1479 83
all 1480
imp 1481 83
= 230 595
imp 1483 83
all 1484
imp 1485 83
imp 1422 83
* 595 1
= 1488 5
imp 1489 83
all 1490
imp 1491 83
imp 1492 83
imp 1487 1493
imp 1486 1494
imp 1495 83
imp 1482 1496
imp 1497 83
imp 1498 83
imp 1423 1499
imp 1500 83
imp 1501 83
imp 1421 1502
imp 1503 83
imp 1504 83
all 1505
imp 1506 83
imp 1415 1507
imp 1415 83
imp 1509 991
imp 1510 83
imp 1508 1511
imp 1512 83
= 363 1188
imp 1514 83
all 1515
imp 1516 83
+ 1193 126
= 17 1518
imp 1519 83
all 1520
imp 1521 83
imp 1522 83
imp 1517 1523
imp 1524 83
imp 1525 83
imp 1185 1526
imp 1527 83
imp 1528 83
imp 245 1529
imp 1530 83
imp 1531 83
all 1532
imp 1533 83
imp 1534 83
all 1535
imp 1536 83
= 969 595
imp 1538 83
imp 968 1539
imp 1540 83
imp 1541 83
all 1542
imp 1543 83
imp 641 1544
imp 1545 83
imp 1061 1546
imp 1547 83
imp 1548 1340
imp 1537 1549
imp 1513 1550
all 1551
= 59 266
imp 1553 83
all 1554
imp 1555 83
= 1 595
imp 700 1557
imp 1556 1558
all 1559
imp 1560 83
imp 1486 1561
imp 1562 83
+ 266 1
= 1564 51
imp 1565 83
all 1566
imp 1567 83
imp 1568 814
= 266 0
imp 1570 814
v n14
* 5 1572
s 1573
+ 1574 1
= 1575 272
imp 1576 83
all 1577
imp 1578 83
+ 277 1573
= 126 1580
imp 1581 83
all 1582
imp 1583 83
imp 1584 83
imp 1579 1585
imp 1586 83
imp 265 1587
imp 996 1588
all 1589
all 1590
imp 1591 1016
imp 1592 83
imp 1593 83
imp 245 1594
imp 1595 83
imp 1596 83
all 1597
imp 1598 83
imp 1599 83
all 1600
imp 1601 83
= 64 816
imp 1603 83
imp 1602 1604
imp 1605 83
imp 1606 83
all 1607
imp 1608 83
= 230 266
imp 1610 83
all 1611
imp 1612 83
imp 1570 83
* 266 1
= 1615 5
imp 1616 83
all 1617
imp 1618 83
imp 1619 83
imp 1614 1620
imp 1613 1621
imp 1622 83
imp 1609 1623
imp 1624 83
imp 1625 83
imp 1571 1626
imp 1627 83
imp 1628 83
imp 1569 1629
imp 1630 83
imp 1631 83
all 1632
imp 1633 83
imp 1563 1634
imp 1563 83
imp 1636 227
imp 1637 83
imp 1635 1638
imp 1639 83
imp 250 1291
all 1641
all 1642
imp 1643 790
imp 1644 83
imp 1645 83
imp 245 1646
imp 1647 83
imp 1648 83
all 1649
imp 1650 83
imp 1651 83
all 1652
imp 1653 83
= 969 266
imp 1655 83
imp 968 1656
imp 1657 83
imp 1658 83
all 1659
imp 1660 83
imp 641 1661
imp 1662 83
imp 1061 1663
imp 1664 83
imp 1665 1493
imp 1654 1666
imp 1640 1667
all 1668
all 1669
= 816 0
imp 1671 814
= 64 1166
imp 1673 83
imp 1027 1674
imp 1675 83
imp 1676 83
all 1677
imp 1678 83
imp 1671 83
imp 1680 1040
imp 858 1681
imp 1682 83
imp 1679 1683
imp 1684 83
imp 1685 83
imp 1672 1686
imp 1687 83
imp 1688 83
imp 990 1689
imp 1690 83
imp 1691 83
all 1692
imp 1693 83
imp 989 1694
imp 1695 1058
imp 1696 83
= 969 816
imp 1698 83
imp 968 1699
imp 1700 83
imp 1701 83
all 1702
imp 1703 83
imp 641 1704
imp 1705 83
imp 1061 1706
imp 1707 83
imp 1708 338
imp 801 1709
imp 1697 1710
all 1711
all 1712
all 1713
imp 1225 1714
imp 1095 1715
hyp
spec 1105 292 1717
spec 1716 126 1718
mp 1153 1719 1717
mp 1035 1720 1717
spec 1670 111 1721
spec 1552 17 1722
spec 1404 5 1723
mp 1251 1724 1717
mp 1142 1725 1717
mp 1117 1726 1717
= 59 111
imp 1728 83
all 1729
imp 1730 83
mp 1150 1717 1717
intro 1732
intro 1733
mp 1152 1717 1734
intro 1735
dne 1736
spec 1149 1 1737
mp 982 1738 1717
mp 700 1739 1717
subst 1731 1 126 1740 1717
mp 864 1727 1741
intro 1742
dne 1743
intro 1744
intro 1745
gen 1746
intro 1747
intro 1748
intro 1749
gen 1750
gen 1751
gen 1752
intro 1753
intro 1754
gen 1755
gen 1756
intro 1757
mp 1055 1717 1717
intro 1759
intro 1760
mp 1059 1717 1761
intro 1762
dne 1763
mp 989 1764 1717
imp 1242 1233
imp 1267 225
imp 1269 225
imp 1643 309
imp 1769 83
imp 1770 83
imp 245 1771
imp 1772 83
imp 1773 83
all 1774
imp 1775 83
imp 1776 83
all 1777
imp 1778 83
imp 1779 1324
imp 1780 83
imp 1781 83
all 1782
imp 1783 83
imp 1784 1343
imp 1785 83
imp 1786 83
imp 1768 1787
imp 1788 83
imp 1789 83
imp 1767 1790
imp 1791 83
imp 1792 1342
all 1793
imp 1420 225
imp 250 1444
all 1796
all 1797
imp 1798 309
imp 1799 83
imp 1800 83
imp 245 1801
imp 1802 83
imp 1803 83
all 1804
imp 1805 83
imp 1806 83
all 1807
imp 1808 83
imp 1809 322
imp 1810 83
imp 1811 83
all 1812
imp 1813 83
imp 332 1493
imp 1486 1815
imp 1816 83
imp 1814 1817
imp 1818 83
imp 1819 83
imp 228 1820
imp 1821 83
imp 1822 83
imp 1795 1823
imp 1824 83
imp 1825 1816
all 1826
all 1827
spec 353 126 1717
spec 1828 292 1829
spec 1794 111 1830
spec 1766 1 1831
mp 1051 1832 1717
mp 858 1717 1717
intro 1834
intro 1835
mp 1152 1717 1836
intro 1837
dne 1838
mp 858 1833 1839
mp 1035 1840 1717
= 111 183
imp 1842 83
all 1843
spec 188 17 1717
= 0 17
= 0 1
imp 1847 83
imp 645 1848
spec 179 0 1717
spec 1849 17 1850
imp 1027 645
imp 1360 1852
imp 1420 227
imp 1422 227
imp 714 1444
all 1856
all 1857
imp 1858 733
imp 1859 83
imp 1860 83
imp 245 1861
imp 1862 83
imp 1863 83
all 1864
imp 1865 83
imp 1866 83
all 1867
imp 1868 83
imp 1869 1477
imp 1870 83
imp 1871 83
all 1872
imp 1873 83
imp 1874 1496
imp 1875 83
imp 1876 83
imp 1855 1877
imp 1878 83
imp 1879 83
imp 1854 1880
imp 1881 83
imp 1882 83
all 1883
imp 1884 83
imp 1415 1885
imp 1509 225
imp 1887 83
imp 1886 1888
imp 1889 83
imp 657 1182
all 1891
all 1892
imp 1893 675
imp 1894 83
imp 1895 83
imp 245 1896
imp 1897 83
imp 1898 83
all 1899
imp 1900 83
imp 1901 83
all 1902
imp 1903 83
imp 1904 645
imp 1890 1905
all 1906
imp 1570 227
imp 744 1604
imp 1909 83
imp 1910 83
all 1911
imp 1912 83
imp 1614 338
imp 331 1914
imp 1915 83
imp 1913 1916
imp 1917 83
imp 1918 83
imp 1908 1919
imp 1920 83
imp 1921 83
imp 708 1922
imp 1923 83
imp 1924 83
all 1925
imp 1926 83
imp 707 1927
imp 1928 770
imp 1929 83
imp 1930 687
all 1931
all 1932
spec 776 292 1717
spec 1933 126 1934
spec 1907 111 1935
spec 1853 17 1936
mp 1251 1937 1717
mp 1142 1938 1717
mp 928 1851 1939
refl 17
law 1941
subst 701 17 0 1717 1942
mp 1846 1940 1943
intro 1944
mp 332 1845 1945
* 111 183
= 1947 210
= 111 17
imp 1948 1949
* 126 183
= 1951 211
= 126 5
imp 1952 1953
all 1954
spec 219 17 1717
spec 1955 5 1956
spec 1950 1 1957
* 111 1
= 1959 70
* 111 126
= 1961 1
* 5 111
= 896 1
= 246 1
* 1 126
= 333 1966
spec 66 111 1717
spec 1967 5 1968
= 1 145
= 847 246
imp 1971 83
imp 1213 1972
imp 1973 83
imp 1974 83
all 1975
imp 1976 83
= 1226 17
imp 1978 83
all 1979
imp 1980 83
imp 1981 83
imp 1225 1982
imp 1224 1983
imp 1984 83
imp 1977 1985
imp 1986 83
imp 1987 83
imp 1161 1988
imp 1989 83
imp 1990 83
imp 1159 1991
imp 1992 83
= 626 595
imp 1994 83
imp 1322 1995
imp 1996 83
imp 1997 83
all 1998
imp 1999 83
= 1335 111
imp 2001 83
all 2002
imp 2003 83
imp 2004 83
imp 1334 2005
imp 1333 2006
imp 2007 83
imp 2000 2008
imp 2009 83
imp 2010 83
imp 1270 2011
imp 2012 83
imp 2013 83
imp 1268 2014
imp 2015 83
imp 1213 1971
imp 2016 2017
= 847 266
imp 2019 83
imp 1475 2020
imp 2021 83
imp 2022 83
all 2023
imp 2024 83
= 1488 17
imp 2026 83
all 2027
imp 2028 83
imp 2029 83
imp 1487 2030
imp 1486 2031
imp 2032 83
imp 2025 2033
imp 2034 83
imp 2035 83
imp 1423 2036
imp 2037 83
imp 2038 83
imp 1421 2039
imp 2040 83
imp 1322 1323
imp 2041 2042
all 2043
imp 1568 227
imp 714 1588
all 2046
all 2047
imp 2048 733
imp 2049 83
imp 2050 83
imp 245 2051
imp 2052 83
imp 2053 83
all 2054
imp 2055 83
imp 2056 83
all 2057
imp 2058 83
= 847 816
imp 2060 83
imp 2059 2061
imp 2062 83
imp 2063 83
all 2064
imp 2065 83
= 1615 17
imp 2067 83
all 2068
imp 2069 83
imp 2070 83
imp 1614 2071
imp 1613 2072
imp 2073 83
imp 2066 2074
imp 2075 83
imp 2076 83
imp 1908 2077
imp 2078 83
imp 2079 83
imp 2045 2080
imp 2081 83
imp 1809 1476
imp 2082 2083
all 2084
all 2085
+ 816 1
= 2087 51
imp 2088 83
all 2089
imp 2090 83
imp 2091 227
v n15
* 5 2093
s 2094
+ 2095 1
= 2096 272
imp 2097 83
all 2098
imp 2099 83
+ 277 2094
= 126 2101
imp 2102 83
all 2103
imp 2104 83
imp 2105 83
imp 2100 2106
imp 2107 83
imp 265 2108
imp 714 2109
all 2110
all 2111
imp 2112 733
imp 2113 83
imp 2114 83
imp 245 2115
imp 2116 83
imp 2117 83
all 2118
imp 2119 83
imp 2120 83
all 2121
imp 2122 83
imp 2123 849
imp 2124 83
imp 2125 83
all 2126
imp 2127 83
= 230 816
imp 2129 83
all 2130
imp 2131 83
* 816 1
= 2133 17
imp 2134 83
all 2135
imp 2136 83
imp 2137 83
imp 859 2138
imp 2132 2139
imp 2140 83
imp 2128 2141
imp 2142 83
imp 2143 83
imp 815 2144
imp 2145 83
imp 2146 83
imp 2092 2147
imp 2148 83
imp 250 1588
all 2150
all 2151
imp 2152 309
imp 2153 83
imp 2154 83
imp 245 2155
imp 2156 83
imp 2157 83
all 2158
imp 2159 83
imp 2160 83
all 2161
imp 2162 83
imp 2163 321
imp 2149 2164
all 2165
all 2166
all 2167
spec 882 292 1717
spec 2168 466 2169
spec 2086 126 2170
spec 2044 5 2171
spec 2018 111 2172
mp 1993 2173 1717
mp 1385 2174 1717
refl 147
law 2176
subst 1970 147 466 2175 2177
subst 1965 147 1963 1969 2178
+ 896 1
= 2180 246
imp 2181 83
imp 905 2182
imp 2183 83
imp 2184 83
all 2185
imp 2186 83
imp 1390 2187
imp 2188 83
imp 815 2189
imp 2190 83
+ 1000 1
= 2192 1188
imp 2193 83
all 2194
imp 2195 83
+ 1193 246
= 17 2197
imp 2198 83
all 2199
imp 2200 83
imp 2201 83
imp 2196 2202
imp 2203 83
imp 2204 83
imp 1185 2205
imp 2206 83
imp 2207 83
imp 245 2208
imp 2209 83
imp 2210 83
all 2211
imp 2212 83
imp 2213 83
all 2214
imp 2215 83
imp 709 181
= 514 292
imp 2218 83
all 2219
imp 2220 83
= 7 466
imp 2222 83
all 2223
imp 2224 83
* 292 5
+ 2226 1
= 2227 595
imp 2228 83
imp 2225 2229
imp 2230 83
imp 2231 83
all 2232
imp 2233 83
imp 2221 2234
imp 2235 83
imp 2217 2236
imp 2237 83
= 333 246
imp 2238 2239
imp 2216 2240
imp 1513 2241
imp 1568 1269
imp 1570 1269
= 159 1428
imp 2245 83
all 2246
imp 2247 83
imp 2248 1588
all 2249
all 2250
s 1166
* 2252 5
s 2253
= 291 2254
imp 2255 83
all 2256
imp 2257 83
* 1 2254
+ 2259 111
= 17 2260
imp 2261 83
all 2262
imp 2263 83
imp 2264 83
imp 2258 2265
imp 2266 83
imp 2267 83
imp 2251 2268
imp 2269 83
imp 2270 83
imp 245 2271
imp 2272 83
imp 2273 83
all 2274
imp 2275 83
imp 2276 83
all 2277
imp 2278 83
imp 2279 1604
imp 2280 83
imp 2281 83
all 2282
imp 2283 83
imp 2284 1623
imp 2285 83
imp 2286 83
imp 2244 2287
imp 2288 83
imp 2289 83
imp 2243 2290
imp 2291 83
imp 2292 83
all 2293
imp 2294 83
imp 1563 2295
imp 1636 1160
imp 2297 83
imp 2296 2298
imp 2299 83
= 363 1297
imp 2301 83
all 2302
imp 2303 83
+ 1302 126
= 17 2305
imp 2306 83
all 2307
imp 2308 83
imp 2309 83
imp 2304 2310
imp 2311 83
imp 2312 83
imp 1294 2313
imp 2314 83
imp 2315 83
imp 245 2316
imp 2317 83
imp 2318 83
all 2319
imp 2320 83
imp 2321 83
all 2322
imp 2323 83
imp 1665 1405
imp 2324 2325
imp 2300 2326
all 2327
= 59 816
imp 2329 83
all 2330
imp 2331 83
= 1 266
imp 700 2333
imp 2332 2334
all 2335
imp 2336 83
imp 1613 2337
imp 2338 83
imp 2091 814
imp 996 2109
all 2341
all 2342
imp 2343 1016
imp 2344 83
imp 2345 83
imp 245 2346
imp 2347 83
imp 2348 83
all 2349
imp 2350 83
imp 2351 83
all 2352
imp 2353 83
imp 2354 1674
imp 2355 83
imp 2356 83
all 2357
imp 2358 83
= 2133 5
imp 2360 83
all 2361
imp 2362 83
imp 2363 83
imp 1680 2364
imp 2132 2365
imp 2366 83
imp 2359 2367
imp 2368 83
imp 2369 83
imp 1672 2370
imp 2371 83
imp 2372 83
imp 2340 2373
imp 2374 83
imp 2375 83
all 2376
imp 2377 83
imp 2339 2378
imp 2339 83
imp 2380 227
imp 2381 83
imp 2379 2382
imp 2383 83
imp 1798 790
imp 2385 83
imp 2386 83
imp 245 2387
imp 2388 83
imp 2389 83
all 2390
imp 2391 83
imp 2392 83
all 2393
imp 2394 83
imp 1708 1553
imp 2395 2396
imp 2384 2397
all 2398
all 2399
= 1166 0
imp 2401 814
= 64 1275
imp 2403 83
imp 1027 2404
imp 2405 83
imp 2406 83
all 2407
imp 2408 83
imp 2401 83
imp 2410 1040
imp 858 2411
imp 2412 83
imp 2409 2413
imp 2414 83
imp 2415 83
imp 2402 2416
imp 2417 83
imp 2418 83
imp 990 2419
imp 2420 83
imp 2421 83
all 2422
imp 2423 83
imp 989 2424
imp 2425 1058
imp 2426 83
= 969 1166
imp 2428 83
imp 968 2429
imp 2430 83
imp 2431 83
all 2432
imp 2433 83
imp 641 2434
imp 2435 83
imp 1061 2436
imp 2437 83
imp 2438 2329
imp 801 2439
imp 2427 2440
all 2441
all 2442
all 2443
spec 1079 466 1717
spec 2444 292 2445
spec 2400 126 2446
spec 2328 111 2447
spec 2242 17 2448
mp 1360 2449 1717
mp 1385 2450 1717
mp 2191 2451 1717
subst 1964 466 1963 2179 2452
= 1 896
* 17 111
spec 1967 17 1968
refl 933
law 2457
subst 2454 933 2455 2456 2458
subst 1962 933 1963 2453 2459
subst 1960 111 183 1717 2460
mp 212 1958 2461
mp 37 1717 2462
intro 2463
gen 2464
mp 1844 1946 2465
intro 2466
dne 2467
subst 1230 5 1 2468 1717
mp 1039 1841 2469
intro 2470
mp 865 1717 2471
intro 2472
gen 2473
mp 1053 1765 2474
intro 2475
dne 2476
intro 2477
intro 2478
intro 2479
gen 2480
gen 2481
gen 2482
intro 2483
intro 2484
gen 2485
gen 2486
mp 1106 1758 2487
intro 2488
= 70 292
imp 2490 83
all 2491
imp 744 1146
imp 1251 2493
imp 1267 227
imp 1269 227
imp 714 1291
all 2497
all 2498
imp 2499 733
imp 2500 83
imp 2501 83
imp 245 2502
imp 2503 83
imp 2504 83
all 2505
imp 2506 83
imp 2507 83
all 2508
imp 2509 83
imp 2510 1324
imp 2511 83
imp 2512 83
all 2513
imp 2514 83
imp 2515 1343
imp 2516 83
imp 2517 83
imp 2496 2518
imp 2519 83
imp 2520 83
imp 2495 2521
imp 2522 83
imp 2523 83
all 2524
imp 2525 83
imp 1262 2526
imp 1356 225
imp 2528 83
imp 2527 2529
imp 2530 83
imp 657 832
all 2532
all 2533
imp 2534 675
imp 2535 83
imp 2536 83
imp 245 2537
imp 2538 83
imp 2539 83
all 2540
imp 2541 83
imp 2542 83
all 2543
imp 2544 83
imp 2545 1255
imp 2531 2546
all 2547
imp 744 1477
imp 2549 83
imp 2550 83
all 2551
imp 2552 83
imp 1487 338
imp 331 2554
imp 2555 83
imp 2553 2556
imp 2557 83
imp 2558 83
imp 1855 2559
imp 2560 83
imp 2561 83
imp 708 2562
imp 2563 83
imp 2564 83
all 2565
imp 2566 83
imp 707 2567
imp 2568 770
imp 2569 83
imp 686 1408
imp 2570 2571
all 2572
all 2573
spec 888 126 1717
spec 2574 111 2575
spec 2548 17 2576
spec 2494 5 2577
mp 1060 2578 1717
mp 801 2579 1717
= 69 292
= 1959 466
= 1 17
= 947 466
imp 2584 83
imp 932 2585
imp 2586 83
imp 2587 83
all 2588
imp 2589 83
imp 928 2590
imp 2591 83
imp 946 2592
imp 2593 83
imp 1401 913
imp 2191 2595
imp 709 225
* 292 17
+ 2598 1
= 2599 595
imp 2600 83
imp 2225 2601
imp 2602 83
imp 2603 83
all 2604
imp 2605 83
imp 2221 2606
imp 2607 83
imp 2597 2608
imp 2609 83
imp 2238 103
imp 2610 2611
all 2612
= 934 266
imp 2614 83
imp 932 2615
imp 2616 83
imp 2617 83
all 2618
imp 2619 83
imp 928 2620
imp 2621 83
imp 228 2622
imp 2623 83
= 947 266
imp 2625 83
imp 932 2626
imp 2627 83
imp 2628 83
all 2629
imp 2630 83
imp 928 2631
imp 2632 83
imp 946 2633
imp 2634 83
imp 2635 103
imp 2624 2636
all 2637
all 2638
spec 963 292 1717
spec 2639 17 2640
spec 2613 5 2641
spec 2596 1 2642
mp 1117 2643 1717
+ 70 0
= 2645 292
imp 2646 83
imp 928 2647
imp 2648 83
imp 814 225
= 146 246
imp 2651 83
imp 905 2652
imp 2653 83
imp 2654 83
all 2655
imp 2656 83
imp 1390 2657
imp 2658 83
imp 2650 2659
imp 2660 83
imp 2587 2661
imp 1394 2610
all 2663
imp 1541 2624
all 2665
all 2666
spec 977 292 1717
spec 2667 17 2668
spec 2664 1 2669
spec 2662 0 2670
mp 928 1717 1939
+ 147 0
= 2673 1
= 1 147
= 1959 626
spec 66 17 1717
spec 2676 1 2677
refl 70
law 2679
subst 2675 70 847 2678 2680
+ 847 0
add0 847
law 2683
+ 1 0
= 2673 2685
refl 2645
law 2687
subst 2686 70 847 2678 2688
subst 2674 2682 847 2684 2689
subst 2674 847 70 2681 2690
subst 2674 70 292 1717 2691
mp 2646 2672 2692
intro 2693
mp 2649 2671 2694
mp 2594 2644 2695
refl 5
law 2697
subst 2583 5 1 2696 2698
subst 2582 1 5 2699 1717
mp 2581 1717 2700
intro 2701
gen 2702
mp 2492 2580 2703
intro 2704
dne 2705
intro 2706
intro 2707
intro 2708
gen 2709
gen 2710
gen 2711
gen 2712
gen 2713
mp 1080 2489 2714
intro 2715
= 514 158
imp 2717 83
all 2718
imp 2719 83
imp 176 645
imp 2720 2721
imp 107 645
imp 641 2723
all 2724
spec 124 51 1717
spec 2725 183 2726
spec 2722 17 2727
imp 96 518
spec 165 0 1717
spec 2729 1 2730
spec 96 1 1717
mp 96 2731 2732
mp 518 2728 2733
mp 968 1717 1717
intro 2735
intro 2736
mp 972 1717 2737
intro 2738
dne 2739
mp 968 2734 2740
mp 928 1851 2741
mp 1846 2742 1943
intro 2743
dne 2744
intro 2745
mp 228 1717 2746
spec 939 1 1717
mp 973 2748 1717
intro 2749
intro 2750
mp 942 2747 2751
intro 2752
intro 2753
gen 2754
gen 2755
gen 2756
gen 2757
mp 978 2716 2758
intro 2759
mp 942 1717 1717
intro 2761
intro 2762
mp 944 1717 2763
intro 2764
dne 2765
imp 1846 83
= 2 111
imp 2768 83
all 2769
imp 2770 83
imp 1848 645
imp 96 2772
spec 200 0 1717
spec 2773 17 2774
spec 96 17 1717
mp 2771 2775 2776
refl 0
law 2778
subst 181 0 17 1717 2779
mp 227 1717 2780
intro 2781
mp 2767 2777 2782
mp 928 2766 2783
= 146 292
imp 2785 83
imp 905 2786
imp 2787 83
imp 2788 83
all 2789
imp 2790 83
imp 1390 2791
imp 2792 83
imp 2650 2793
mp 2792 1717 1717
intro 2795
intro 2796
mp 2794 1717 2797
intro 2798
dne 2799
= 0 111
imp 2801 83
= 2 126
imp 2803 83
all 2804
imp 2805 83
spec 2773 111 2774
spec 96 111 1717
mp 2806 2807 2808
subst 181 0 111 1717 2779
mp 814 1717 2810
intro 2811
mp 2802 2809 2812
mp 1390 2800 2813
imp 1949 177
= 159 292
imp 2816 83
all 2817
imp 2818 83
+ 896 5
= 2820 292
imp 2821 83
imp 2819 2822
imp 2823 83
= 291 466
imp 2825 83
all 2826
imp 2827 83
* 292 126
+ 2829 17
= 2830 466
imp 2831 83
imp 2828 2832
imp 2833 83
* 292 111
+ 2835 1
= 2836 466
imp 2837 83
imp 2225 2838
imp 2839 83
= 126 111
imp 2841 914
imp 2842 83
imp 2840 2843
imp 2834 2844
= 363 246
imp 2846 83
all 2847
imp 2848 83
* 466 292
+ 2850 111
= 2851 246
imp 2852 83
imp 2849 2853
imp 2854 83
= 7 246
imp 2856 83
all 2857
imp 2858 83
* 466 5
+ 2860 1
= 2861 246
imp 2862 83
imp 2859 2863
imp 2864 83
= 292 5
= 111 1
imp 2867 83
imp 2866 2868
imp 2869 83
imp 2865 2870
imp 2855 2871
all 2872
= 291 595
imp 2874 83
all 2875
imp 2876 83
* 246 466
+ 2878 17
= 2879 595
imp 2880 83
imp 2877 2881
imp 2882 83
= 7 595
imp 2884 83
all 2885
imp 2886 83
* 246 5
+ 2888 1
= 2889 595
imp 2890 83
imp 2887 2891
imp 2892 83
= 466 5
imp 2894 914
imp 2895 83
imp 2893 2896
imp 2883 2897
all 2898
all 2899
= 291 266
imp 2901 83
all 2902
imp 2903 83
* 595 111
+ 2905 17
= 2906 266
imp 2907 83
imp 2904 2908
imp 2909 83
= 7 266
imp 2911 83
all 2912
imp 2913 83
* 595 5
+ 2915 1
= 2916 266
imp 2917 83
imp 2914 2918
imp 2919 83
imp 2920 916
imp 2910 2921
all 2922
all 2923
all 2924
= 897 816
imp 2926 83
imp 895 2927
imp 2928 83
= 907 816
imp 2930 83
imp 905 2931
imp 2932 83
imp 2933 916
imp 2929 2934
all 2935
all 2936
all 2937
all 2938
spec 923 292 1717
spec 2939 126 2940
spec 2925 111 2941
spec 2900 5 2942
spec 2873 17 2943
spec 2845 1 2944
mp 2824 2945 1717
mp 2788 2946 1717
mp 1949 1717 1717
intro 2948
intro 2949
mp 2815 2947 2950
intro 2951
dne 2952
intro 2953
mp 2785 1717 1717
intro 2955
intro 2956
mp 2787 1717 2957
intro 2958
dne 2959
mp 2785 2954 2960
intro 2961
mp 905 1717 1717
intro 2963
intro 2964
mp 2787 1717 2965
intro 2966
dne 2967
mp 905 2962 2968
intro 2969
mp 2788 2970 1717
mp 1949 1717 2971
intro 2972
gen 2973
mp 2790 2814 2974
intro 2975
dne 2976
intro 2977
mp 935 1717 1717
intro 2979
intro 2980
mp 937 1717 2981
intro 2982
dne 2983
mp 935 2978 2984
intro 2985
mp 932 1717 1717
intro 2987
intro 2988
mp 937 1717 2989
intro 2990
dne 2991
mp 932 2986 2992
intro 2993
mp 938 2994 1717
mp 37 1717 2995
intro 2996
gen 2997
mp 940 2784 2998
intro 2999
dne 3000
mp 103 1717 3001
intro 3002
mp 946 1717 1717
intro 3004
intro 3005
mp 957 1717 3006
intro 3007
dne 3008
mp 227 3009 1717
refl 1
law 3011
subst 1089 1 0 3010 3012
mp 228 1717 1717
intro 3014
intro 3015
mp 944 1717 3016
intro 3017
dne 3018
mp 227 3019 1717
subst 913 0 1 3013 3020
mp 103 1717 3021
intro 3022
mp 332 3003 3023
intro 3024
dne 3025
intro 3026
intro 3027
gen 3028
gen 3029
gen 3030
gen 3031
mp 964 2760 3032
intro 3033
= 292 183
imp 3035 83
all 3036
spec 890 126 1717
= 514 290
imp 3039 83
all 3040
imp 3041 83
= 514 362
imp 3043 83
all 3044
imp 3045 83
= 363 5
imp 3047 83
all 3048
imp 3049 83
imp 3050 645
imp 3046 3051
spec 2725 158 2726
spec 3052 126 3053
spec 2729 17 2730
mp 2771 3055 2776
mp 3042 3054 3056
mp 895 1717 1717
intro 3058
intro 3059
mp 900 1717 3060
intro 3061
dne 3062
mp 895 3057 3063
mp 2221 3038 3064
= 126 17
imp 912 83
imp 3066 3067
imp 3068 83
= 363 6
imp 3070 83
all 3071
imp 3072 83
* 183 126
+ 3074 111
= 3075 466
imp 3076 83
imp 3073 3077
imp 3078 83
* 183 17
+ 3080 5
= 3081 466
imp 3082 83
imp 163 3083
imp 3084 83
= 112 292
imp 3086 83
all 3087
imp 3088 83
= 808 111
imp 3090 83
all 3091
imp 3092 83
= 1154 5
imp 3094 83
all 3095
imp 3096 83
= 8 466
imp 3098 83
all 3099
imp 3100 83
= 292 1
imp 3101 3102
imp 3097 3103
spec 204 126 1717
spec 3104 17 3105
= 291 158
imp 3107 83
all 3108
imp 3109 83
* 6 111
+ 3111 17
= 3112 246
+ 58 126
= 3114 246
= 8 126
imp 3116 83
all 3117
imp 3118 83
imp 3115 3119
imp 3113 3120
imp 3110 3121
= 363 290
imp 3123 83
all 3124
imp 3125 83
* 158 5
+ 3127 111
= 3128 595
* 158 1
+ 3130 292
= 3131 595
imp 3132 194
imp 3129 3133
imp 3126 3134
all 3135
= 1118 362
imp 3137 83
all 3138
imp 3139 83
* 290 5
+ 3141 126
= 3142 266
= 388 266
imp 3144 194
imp 3143 3145
imp 3140 3146
all 3147
all 3148
= 369 816
= 372 816
imp 3151 194
imp 3150 3152
imp 367 3153
all 3154
all 3155
all 3156
= 369 1166
= 372 1166
imp 3159 194
imp 3158 3160
imp 367 3161
all 3162
all 3163
all 3164
all 3165
spec 381 466 1717
spec 3166 1 3167
spec 3157 5 3168
spec 3149 111 3169
spec 3136 17 3170
spec 3122 126 3171
mp 163 3172 1717
mp 3082 3173 1717
mp 3076 3174 1717
mp 3093 3106 3175
= 1118 158
imp 3177 83
all 3178
imp 3179 83
* 6 292
+ 3181 126
= 3182 246
+ 58 17
= 3184 246
imp 3185 3101
imp 3183 3186
imp 3180 3187
= 1361 290
imp 3189 83
all 3190
imp 3191 83
+ 3127 292
= 3193 595
+ 3130 111
= 3195 595
imp 3196 194
imp 3194 3197
imp 3192 3198
all 3199
= 2192 362
imp 3201 83
all 3202
imp 3203 83
+ 3141 466
= 3205 266
imp 3206 3145
imp 3204 3207
all 3208
all 3209
spec 3157 111 3168
spec 3210 5 3211
spec 3200 126 3212
spec 3188 17 3213
mp 3073 3214 1717
mp 3076 3215 1717
mp 3082 3216 1717
mp 3089 3176 3217
mp 3066 1717 3218
+ 3074 5
= 3075 3220
+ 1 126
= 3222 42
imp 3223 3066
+ 1 292
= 3225 13
imp 3226 2866
all 3227
spec 46 111 1717
spec 3228 5 3229
spec 3224 3074 3230
= 3182 1
= 3112 3184
refl 126
law 3234
subst 1147 126 17 3218 3235
refl 3081
law 3237
subst 3233 17 126 3236 3238
= 1 3112
subst 3240 3081 466 1717 3238
subst 1965 3081 3220 3239 3241
subst 3232 466 3220 3242 1717
mp 3221 3231 3243
mp 912 3219 3244
intro 3245
intro 3246
mp 3082 1717 1717
intro 3248
intro 3249
mp 3084 1717 3250
intro 3251
dne 3252
mp 3082 3247 3253
intro 3254
mp 163 1717 1717
intro 3256
intro 3257
mp 3084 1717 3258
intro 3259
dne 3260
mp 163 3255 3261
intro 3262
= 291 5
imp 3264 83
all 3265
imp 3266 83
+ 626 17
= 3268 246
imp 3269 83
imp 3267 3270
imp 3271 83
subst 3272 292 183 1717 1717
mp 3085 3263 3273
intro 3274
mp 3076 1717 1717
intro 3276
intro 3277
mp 3078 1717 3278
intro 3279
dne 3280
mp 3076 3275 3281
intro 3282
mp 3073 1717 1717
intro 3284
intro 3285
mp 3078 1717 3286
intro 3287
dne 3288
mp 3073 3283 3289
intro 3290
= 1118 5
imp 3292 83
all 3293
imp 3294 83
* 1 292
+ 3296 126
= 3297 246
imp 3298 83
imp 3295 3299
imp 3300 83
subst 3301 292 183 1717 1717
mp 3079 3291 3302
mp 3069 1717 3303
intro 3304
gen 3305
mp 3037 3065 3306
intro 3307
dne 3308
intro 3309
intro 3310
gen 3311
gen 3312
gen 3313
gen 3314
gen 3315
gen 3316
mp 924 3034 3317
intro 3318
spec 188 1 1717
spec 1849 1 1850
mp 645 3321 1717
subst 1089 1 0 1717 3012
mp 1847 3322 3323
intro 3324
mp 182 3320 3325
intro 3326
gen 3327
mp 891 3319 3328
intro 3329
imp 465 563
all 3331
all 3332
imp 3333 498
imp 3334 83
imp 3335 83
imp 245 3336
imp 3337 83
imp 3338 83
all 3339
imp 3340 83
imp 3341 83
all 3342
imp 3343 83
imp 465 611
all 3345
all 3346
imp 3347 498
imp 3348 83
imp 3349 83
imp 245 3350
imp 3351 83
imp 3352 83
all 3353
imp 3354 83
imp 3355 83
all 3356
imp 3357 83
imp 3358 510
spec 512 17 1717
spec 3359 1 3360
imp 2819 611
all 3362
all 3363
s 3141
= 363 3365
imp 3366 83
all 3367
imp 3368 83
* 1 3365
+ 3370 126
= 17 3371
imp 3372 83
all 3373
imp 3374 83
imp 3375 83
imp 3369 3376
imp 3377 83
imp 3378 83
imp 3364 3379
imp 3380 83
imp 3381 83
imp 245 3382
imp 3383 83
imp 3384 83
all 3385
imp 3386 83
imp 3387 83
all 3388
imp 3389 83
mp 769 1717 1717
intro 3391
intro 3392
mp 771 1717 3393
intro 3394
dne 3395
mp 768 3396 1717
subst 3390 5 0 3397 1717
mp 3344 3361 3398
subst 1089 1 51 3399 3012
spec 86 111 1717
subst 982 51 1 3400 3401
mp 699 1717 3402
intro 3403
mp 767 1717 1717
intro 3405
intro 3406
mp 771 1717 3407
intro 3408
dne 3409
mp 707 3410 1717
imp 2492 83
spec 2491 1 1717
= 847 466
imp 3414 83
imp 1027 3415
imp 3416 83
imp 3417 83
all 3418
imp 3419 83
imp 1035 865
imp 858 3421
imp 3422 83
imp 3420 3423
imp 3424 83
imp 3425 83
imp 992 3426
imp 3427 83
imp 3428 83
imp 990 3429
imp 3430 83
imp 744 745
imp 3431 3432
imp 1027 1028
imp 1993 3434
all 3435
= 847 595
imp 3437 83
imp 2510 3438
imp 3439 83
imp 3440 83
all 3441
imp 3442 83
= 1335 17
imp 3444 83
all 3445
imp 3446 83
imp 3447 83
imp 1334 3448
imp 1333 3449
imp 3450 83
imp 3443 3451
imp 3452 83
imp 3453 83
imp 2496 3454
imp 3455 83
imp 3456 83
imp 2495 3457
imp 3458 83
imp 250 1182
all 3460
all 3461
imp 3462 309
imp 3463 83
imp 3464 83
imp 245 3465
imp 3466 83
imp 3467 83
all 3468
imp 3469 83
imp 3470 83
all 3471
imp 3472 83
imp 3473 1214
imp 3459 3474
all 3475
all 3476
imp 1869 849
imp 3478 83
imp 3479 83
all 3480
imp 3481 83
imp 859 2030
imp 1486 3483
imp 3484 83
imp 3482 3485
imp 3486 83
imp 3487 83
imp 815 3488
imp 3489 83
imp 3490 83
imp 1854 3491
imp 3492 83
imp 1779 321
imp 3493 3494
all 3495
all 3496
all 3497
spec 882 111 1717
spec 3498 126 3499
spec 3477 17 3500
spec 3436 1 3501
spec 3433 5 3502
mp 763 3503 1717
mp 801 3504 1717
mp 696 3413 3505
intro 3506
mp 3412 1717 3507
intro 3508
gen 3509
mp 765 3411 3510
intro 3511
dne 3512
mp 699 1717 3513
intro 3514
mp 768 3404 3515
intro 3516
dne 3517
intro 3518
intro 3519
gen 3520
gen 3521
gen 3522
gen 3523
mp 889 3330 3524
intro 3525
* 5 17
= 3527 126
= 626 292
= 363 719
imp 3530 83
all 3531
imp 3532 83
+ 724 126
= 17 3534
imp 3535 83
all 3536
imp 3537 83
imp 3538 83
imp 3533 3539
imp 3540 83
imp 3541 83
imp 835 3542
imp 3543 83
imp 3544 83
imp 245 3545
imp 3546 83
imp 3547 83
all 3548
imp 3549 83
imp 3550 83
all 3551
imp 3552 83
imp 996 1182
all 3554
all 3555
= 363 1002
imp 3557 83
all 3558
imp 3559 83
+ 1007 126
= 17 3561
imp 3562 83
all 3563
imp 3564 83
imp 3565 83
imp 3560 3566
imp 3567 83
imp 3568 83
imp 3556 3569
imp 3570 83
imp 3571 83
imp 245 3572
imp 3573 83
imp 3574 83
all 3575
imp 3576 83
imp 3577 83
all 3578
imp 3579 83
imp 3556 1016
imp 3581 83
imp 3582 83
imp 245 3583
imp 3584 83
imp 3585 83
all 3586
imp 3587 83
imp 3588 83
all 3589
imp 3590 83
imp 3591 103
imp 3580 3592
imp 1165 1291
all 3594
all 3595
imp 3596 1526
imp 3597 83
imp 3598 83
imp 245 3599
imp 3600 83
imp 3601 83
all 3602
imp 3603 83
imp 3604 83
all 3605
imp 3606 83
imp 3596 1202
imp 3608 83
imp 3609 83
imp 245 3610
imp 3611 83
imp 3612 83
all 3613
imp 3614 83
imp 3615 83
all 3616
imp 3617 83
imp 3618 103
imp 3607 3619
all 3620
imp 1809 103
imp 2395 3622
all 3623
all 3624
spec 806 292 1717
spec 3625 111 3626
spec 3621 1 3627
spec 3593 5 3628
mp 846 3629 1717
mp 3553 3630 1717
subst 3529 1 5 3631 1717
intro 3632
mp 848 1717 1717
intro 3634
intro 3635
mp 850 1717 3636
intro 3637
dne 3638
mp 848 3633 3639
intro 3640
mp 846 1717 1717
intro 3642
intro 3643
mp 850 1717 3644
intro 3645
dne 3646
mp 846 3641 3647
intro 3648
mp 851 3649 1717
mp 3528 1717 3650
intro 3651
gen 3652
mp 853 1717 3653
intro 3654
dne 3655
intro 3656
mp 867 1717 1717
intro 3658
intro 3659
mp 869 1717 3660
intro 3661
dne 3662
mp 867 3657 3663
intro 3664
mp 854 1717 1717
intro 3666
intro 3667
mp 869 1717 3668
intro 3669
dne 3670
mp 854 3665 3671
intro 3672
mp 870 1717 1717
intro 3674
intro 3675
mp 872 1717 3676
intro 3677
dne 3678
mp 870 3673 3679
intro 3680
mp 815 1717 1717
intro 3682
intro 3683
mp 872 1717 3684
intro 3685
dne 3686
mp 815 3681 3687
intro 3688
mp 873 1717 1717
intro 3690
intro 3691
mp 875 1717 3692
intro 3693
dne 3694
mp 873 3689 3695
intro 3696
mp 813 1717 1717
intro 3698
intro 3699
mp 875 1717 3700
intro 3701
dne 3702
mp 813 3697 3703
intro 3704
mp 876 3705 1717
intro 3706
intro 3707
gen 3708
gen 3709
gen 3710
gen 3711
gen 3712
mp 883 3526 3713
intro 3714
= 159 1000
imp 3716 83
all 3717
imp 3718 83
imp 3719 611
all 3720
all 3721
s 293
* 3723 5
s 3724
= 363 3725
imp 3726 83
all 3727
imp 3728 83
* 1 3725
+ 3730 126
= 17 3731
imp 3732 83
all 3733
imp 3734 83
imp 3735 83
imp 3729 3736
imp 3737 83
imp 3738 83
imp 3722 3739
imp 3740 83
imp 3741 83
imp 245 3742
imp 3743 83
imp 3744 83
all 3745
imp 3746 83
imp 3747 83
all 3748
imp 3749 83
= 291 3725
imp 3751 83
all 3752
imp 3753 83
+ 3730 111
= 17 3755
imp 3756 83
all 3757
imp 3758 83
imp 3759 83
imp 3754 3760
imp 3761 83
imp 3762 83
imp 3722 3763
imp 3764 83
imp 3765 83
imp 245 3766
imp 3767 83
imp 3768 83
all 3769
imp 3770 83
imp 3771 83
all 3772
imp 3773 83
imp 3774 103
imp 3750 3775
all 3776
all 3777
imp 805 3778
all 3779
= 363 232
imp 3781 83
all 3782
imp 3783 83
+ 237 126
= 17 3785
imp 3786 83
all 3787
imp 3788 83
imp 3789 83
imp 3784 3790
imp 3791 83
imp 3792 83
imp 3333 3793
imp 3794 83
imp 3795 83
imp 245 3796
imp 3797 83
imp 3798 83
all 3799
imp 3800 83
imp 3801 83
all 3802
imp 3803 83
imp 3344 103
imp 3804 3805
all 3806
all 3807
ind 805
mp 3344 3361 1717
subst 1089 1 51 3810 3012
spec 3359 5 3360
mp 3804 3812 1717
subst 913 51 1 3811 3813
intro 3814
intro 3815
gen 3816
gen 3817
mp 3808 3809 3818
= 17 1966
imp 3820 83
imp 744 3821
imp 3822 83
imp 3823 83
all 3824
= 159 1186
imp 3826 83
all 3827
imp 3828 83
imp 3829 286
all 3830
all 3831
s 543
* 3833 5
s 3834
= 291 3835
imp 3836 83
all 3837
imp 3838 83
* 1 3835
+ 3840 111
= 17 3841
imp 3842 83
all 3843
imp 3844 83
imp 3845 83
imp 3839 3846
imp 3847 83
imp 3848 83
imp 3832 3849
imp 3850 83
imp 3851 83
imp 245 3852
imp 3853 83
imp 3854 83
all 3855
imp 3856 83
imp 3857 83
all 3858
imp 3859 83
= 5 3296
imp 3861 83
imp 1027 3862
imp 3863 83
imp 3864 83
all 3865
imp 3866 83
imp 3860 3867
imp 547 832
all 3869
all 3870
imp 3871 583
imp 3872 83
imp 3873 83
imp 245 3874
imp 3875 83
imp 3876 83
all 3877
imp 3878 83
imp 3879 83
all 3880
imp 3881 83
* 1 466
= 5 3883
imp 3884 83
imp 3473 3885
imp 3886 83
imp 3887 83
all 3888
imp 3889 83
imp 3882 3890
all 3891
spec 636 111 1717
spec 3892 17 3893
spec 3868 5 3894
mp 3750 3895 1717
= 17 3296
imp 3897 83
imp 1027 3898
imp 3899 83
imp 3900 83
all 3901
= 363 3835
imp 3903 83
all 3904
imp 3905 83
+ 3840 126
= 17 3907
imp 3908 83
all 3909
imp 3910 83
imp 3911 83
imp 3906 3912
imp 3913 83
imp 3914 83
imp 3832 3915
imp 3916 83
imp 3917 83
imp 245 3918
imp 3919 83
imp 3920 83
all 3921
imp 3922 83
imp 3923 83
all 3924
imp 3925 83
= 159 1295
imp 3927 83
all 3928
imp 3929 83
imp 3930 832
all 3931
all 3932
s 1000
* 3934 5
s 3935
= 291 3936
imp 3937 83
all 3938
imp 3939 83
* 1 3936
+ 3941 111
= 17 3942
imp 3943 83
all 3944
imp 3945 83
imp 3946 83
imp 3940 3947
imp 3948 83
imp 3949 83
imp 3933 3950
imp 3951 83
imp 3952 83
imp 245 3953
imp 3954 83
imp 3955 83
all 3956
imp 3957 83
imp 3958 83
all 3959
imp 3960 83
imp 1213 3885
imp 3962 83
imp 3963 83
all 3964
imp 3965 83
imp 3961 3966
imp 547 1182
all 3968
all 3969
imp 3970 583
imp 3971 83
imp 3972 83
imp 245 3973
imp 3974 83
imp 3975 83
all 3976
imp 3977 83
imp 3978 83
all 3979
imp 3980 83
* 1 246
= 5 3982
imp 3983 83
imp 1779 3984
imp 3985 83
imp 3986 83
all 3987
imp 3988 83
imp 3981 3989
all 3990
spec 636 126 1717
spec 3991 111 3992
spec 3967 5 3993
mp 3926 3994 1717
= 126 1
* 5 292
* 17 466
= 3998 1
mp 3897 1717 1717
intro 4000
intro 4001
mp 3899 1717 4002
intro 4003
dne 4004
subst 701 17 3296 4005 1942
= 3998 3883
imp 999 3569
imp 4008 83
imp 4009 83
imp 245 4010
imp 4011 83
imp 4012 83
all 4013
imp 4014 83
imp 4015 83
all 4016
imp 4017 83
= 1118 1188
imp 4019 83
all 4020
imp 4021 83
+ 1193 292
= 17 4023
imp 4024 83
all 4025
imp 4026 83
imp 4027 83
imp 4022 4028
imp 4029 83
imp 4030 83
imp 1185 4031
imp 4032 83
imp 4033 83
imp 245 4034
imp 4035 83
imp 4036 83
all 4037
imp 4038 83
imp 4039 83
all 4040
imp 4041 83
imp 1213 913
imp 4042 4043
imp 1322 103
imp 2324 4045
all 4046
spec 4047 5 1717
spec 4044 1 4048
= 111 3997
imp 4050 83
imp 4018 4051
mp 4018 1717 1717
intro 4053
intro 4054
mp 4052 1717 4055
intro 4056
dne 4057
mp 4018 4049 4058
mp 1027 1717 1717
intro 4060
intro 4061
mp 3899 1717 4062
intro 4063
dne 4064
mp 1027 4059 4065
refl 3997
law 4067
subst 4007 5 1 4066 4068
subst 3999 3296 17 4006 4069
mp 4050 1717 1717
intro 4071
intro 4072
mp 4052 1717 4073
intro 4074
dne 4075
subst 3996 3997 17 4070 4076
mp 1949 1717 4077
intro 4078
gen 4079
mp 3902 3995 4080
intro 4081
dne 4082
mp 37 1717 4083
intro 4084
gen 4085
mp 3825 3896 4086
intro 4087
dne 4088
intro 4089
intro 4090
gen 4091
gen 4092
intro 4093
gen 4094
mp 3780 3819 4095
gen 4096
mp 807 3715 4097
intro 4098
spec 518 0 1717
subst 645 51 1 3400 4100
mp 645 1717 4101
intro 4102
imp 625 645
imp 657 286
all 4105
all 4106
imp 4107 675
imp 4108 83
imp 4109 83
imp 245 4110
imp 4111 83
imp 4112 83
all 4113
imp 4114 83
imp 4115 83
all 4116
imp 4117 83
imp 4118 645
all 4119
spec 690 17 1717
= 514 229
imp 4122 83
all 4123
imp 4124 83
imp 1084 645
imp 4125 4126
spec 2725 229 2726
spec 4127 17 4128
spec 101 51 1717
mp 4125 4129 4130
mp 695 1717 1717
intro 4132
intro 4133
mp 706 1717 4134
intro 4135
dne 4136
mp 695 4131 4137
mp 928 4121 4138
spec 4120 5 4139
spec 4104 1 4140
mp 686 4141 1717
mp 645 1717 4142
intro 4143
mp 768 4103 4144
intro 4145
dne 4146
intro 4147
intro 4148
gen 4149
gen 4150
gen 4151
gen 4152
mp 777 4099 4153
intro 4154
imp 594 645
all 4156
imp 688 4157
all 4158
imp 509 645
all 4160
ind 688
imp 3344 510
spec 512 5 1717
spec 4163 1 4164
mp 509 4165 1717
subst 1089 1 51 4166 3012
spec 91 51 1717
subst 645 51 1 4167 4168
intro 4169
gen 4170
mp 4161 4162 4171
= 5 1966
imp 4173 83
imp 744 4174
imp 4175 83
imp 4176 83
all 4177
imp 4178 83
imp 3774 4179
imp 547 286
all 4181
all 4182
imp 4183 583
imp 4184 83
imp 4185 83
imp 245 4186
imp 4187 83
imp 4188 83
all 4189
imp 4190 83
imp 4191 83
all 4192
imp 4193 83
imp 250 832
all 4195
all 4196
imp 4197 309
imp 4198 83
imp 4199 83
imp 245 4200
imp 4201 83
imp 4202 83
all 4203
imp 4204 83
imp 4205 83
all 4206
imp 4207 83
imp 4208 3862
imp 4209 83
imp 4210 83
all 4211
imp 4212 83
imp 4194 4213
all 4214
spec 636 17 1717
spec 4215 5 4216
spec 4180 1 4217
mp 594 4218 1717
mp 627 1717 1717
intro 4220
intro 4221
mp 629 1717 4222
intro 4223
dne 4224
subst 2583 5 626 4225 2698
spec 652 1 1717
spec 651 111 4227
imp 744 645
spec 4229 1 1717
mp 625 1717 1717
intro 4231
intro 4232
mp 629 1717 4233
intro 4234
dne 4235
mp 625 4230 4236
mp 645 4228 4237
mp 1390 4238 1717
subst 645 626 5 4226 4239
mp 641 1717 4240
intro 4241
gen 4242
mp 632 4219 4243
intro 4244
dne 4245
intro 4246
gen 4247
intro 4248
gen 4249
mp 4159 4172 4250
intro 4251
gen 4252
mp 691 4155 4253
intro 4254
* 51 51
+ 4256 1
= 4257 69
imp 4258 83
all 4259
imp 4260 83
= 514 4256
imp 4262 83
all 4263
imp 4264 83
= 4257 5
imp 4266 83
all 4267
imp 4268 83
imp 4269 645
imp 4265 4270
spec 2725 4256 2726
spec 4271 59 4272
= 51 4256
= 51 1
imp 4275 645
spec 109 51 1717
spec 4276 4256 4277
= 1 4256
spec 56 51 1717
refl 4256
law 4281
subst 4279 4256 51 4280 4282
mp 4274 4278 4283
mp 4265 4273 4284
= 4257 147
imp 4286 83
all 4287
imp 4288 83
imp 645 4289
imp 928 4290
* 51 17
+ 4292 1
= 4293 906
imp 4294 83
all 4295
imp 4296 83
imp 107 4297
imp 1390 4298
all 4299
= 4293 147
imp 4301 83
all 4302
imp 4303 83
imp 107 4304
imp 928 4305
all 4306
all 4307
spec 156 51 1717
spec 4308 5 4309
spec 4300 51 4310
spec 4291 1 4311
mp 641 4312 1717
mp 645 4313 1717
mp 4261 4285 4314
intro 4315
intro 4316
gen 4317
gen 4318
mp 653 4255 4319
intro 4320
imp 3825 83
= 111 3296
imp 4323 83
imp 1027 4324
imp 4325 83
imp 4326 83
all 4327
imp 4328 83
* 293 17
s 4330
= 7 4331
imp 4332 83
all 4333
imp 4334 83
* 1 4331
+ 4336 5
= 111 4337
imp 4338 83
all 4339
imp 4340 83
imp 4341 83
imp 4335 4342
imp 4343 83
imp 4344 83
all 4345
= 292 258
imp 4347 83
all 4348
imp 4349 83
imp 4350 83
imp 256 4351
imp 4352 83
imp 4353 83
all 4354
imp 4355 83
all 4356
spec 541 5 1717
spec 4357 1 4358
spec 539 111 4359
= 126 3883
imp 4361 83
imp 1213 4362
imp 4363 83
imp 4364 83
all 4365
imp 4366 83
spec 4365 1 1717
= 126 238
imp 4369 83
all 4370
imp 4371 83
imp 4372 83
imp 236 4373
imp 4374 83
= 466 258
imp 4376 83
all 4377
imp 4378 83
imp 4379 83
imp 256 4380
imp 4381 83
= 466 278
imp 4383 83
all 4384
imp 4385 83
imp 4386 83
imp 276 4387
imp 4388 83
imp 4382 4389
imp 714 4390
all 4391
all 4392
= 159 719
imp 4394 83
all 4395
imp 4396 83
+ 724 17
= 126 4398
imp 4399 83
all 4400
imp 4401 83
imp 4402 83
imp 4397 4403
imp 4404 83
imp 4405 83
imp 4393 4406
imp 4407 83
imp 4408 83
imp 4375 4409
imp 4410 83
imp 4411 83
all 4412
imp 4413 83
spec 1025 17 1717
s 4292
= 230 4416
imp 4417 83
all 4418
imp 4419 83
* 1 4416
+ 4421 51
= 111 4422
imp 4423 83
all 4424
imp 4425 83
imp 4426 83
imp 4420 4427
imp 4428 83
* 158 126
s 4430
= 7 4431
imp 4432 83
all 4433
imp 4434 83
* 1 4431
+ 4436 5
= 292 4437
imp 4438 83
all 4439
imp 4440 83
imp 4441 83
imp 4435 4442
imp 4443 83
* 270 126
s 4445
= 598 4446
imp 4447 83
all 4448
imp 4449 83
* 1 4446
+ 4451 596
= 292 4452
imp 4453 83
all 4454
imp 4455 83
imp 4456 83
imp 4450 4457
imp 4458 83
imp 4444 4459
imp 250 4460
all 4461
all 4462
imp 4463 4345
imp 4464 83
imp 4465 83
imp 4429 4466
imp 4467 83
spec 4412 5 1717
mp 4429 1717 1717
= 291 1186
imp 4471 83
all 4472
imp 4473 83
* 290 292
s 4475
= 7 4476
imp 4477 83
all 4478
imp 4479 83
* 1 4476
+ 4481 5
= 466 4482
imp 4483 83
all 4484
imp 4485 83
imp 4486 83
imp 4480 4487
imp 4488 83
s 290
* 4490 292
s 4491
= 269 4492
imp 4493 83
all 4494
imp 4495 83
* 1 4492
+ 4497 267
= 466 4498
imp 4499 83
all 4500
imp 4501 83
imp 4502 83
imp 4496 4503
imp 4504 83
imp 4489 4505
imp 4474 4506
* 158 466
s 4508
= 7 4509
imp 4510 83
all 4511
imp 4512 83
* 1 4509
+ 4514 5
= 246 4515
imp 4516 83
all 4517
imp 4518 83
imp 4519 83
imp 4513 4520
imp 4521 83
* 270 466
s 4523
= 819 4524
imp 4525 83
all 4526
imp 4527 83
* 1 4524
+ 4529 817
= 246 4530
imp 4531 83
all 4532
imp 4533 83
imp 4534 83
imp 4528 4535
imp 4536 83
imp 4522 4537
imp 3930 4538
all 4539
spec 4540 5 1717
spec 4507 1 4541
= 1263 1000
imp 4543 83
all 4544
imp 4545 83
= 1416 5
imp 4547 83
all 4548
imp 4549 83
imp 4550 3267
imp 2877 4551
= 363 17
imp 4553 83
all 4554
imp 4555 83
imp 107 3050
imp 4556 4557
all 4558
spec 124 6 1717
spec 4559 466 4560
spec 4552 543 4561
mp 250 4562 1717
spec 101 466 1717
mp 4546 4563 4564
mp 3719 4542 4565
mp 4444 4566 1717
intro 4567
intro 4568
gen 4569
gen 4570
mp 4463 1717 4571
mp 4344 4572 1717
intro 4573
mp 4465 4470 4574
intro 4575
mp 4468 4469 4576
intro 4577
mp 4414 4415 4578
intro 4579
mp 1027 1717 4580
* 3723 17
s 4582
= 469 4583
imp 4584 83
all 4585
imp 4586 83
* 1 4583
+ 4588 467
= 111 4589
imp 4590 83
all 4591
imp 4592 83
imp 4593 83
imp 4587 4594
imp 4595 83
= 363 4583
imp 4597 83
all 4598
imp 4599 83
+ 4588 126
= 111 4601
imp 4602 83
all 4603
imp 4604 83
imp 4605 83
imp 4600 4606
imp 4607 83
* 3833 111
s 4609
= 1118 4610
imp 4611 83
all 4612
imp 4613 83
* 1 4610
+ 4615 292
= 126 4616
imp 4617 83
all 4618
imp 4619 83
imp 4620 83
imp 4614 4621
imp 4622 83
= 7 4610
imp 4624 83
all 4625
imp 4626 83
+ 4615 5
= 126 4628
imp 4629 83
all 4630
imp 4631 83
imp 4632 83
imp 4627 4633
imp 4634 83
imp 4635 3996
imp 4623 4636
* 3934 126
s 4638
= 159 4639
imp 4640 83
all 4641
imp 4642 83
* 1 4639
+ 4644 17
= 292 4645
imp 4646 83
all 4647
imp 4648 83
imp 4649 83
imp 4643 4650
imp 4651 83
= 7 4639
imp 4653 83
all 4654
imp 4655 83
+ 4644 5
= 292 4657
imp 4658 83
all 4659
imp 4660 83
imp 4661 83
imp 4656 4662
imp 4663 83
imp 4664 103
imp 4652 4665
all 4666
= 159 4476
imp 4668 83
all 4669
imp 4670 83
+ 4481 17
= 466 4672
imp 4673 83
all 4674
imp 4675 83
imp 4676 83
imp 4671 4677
imp 4678 83
imp 4489 103
imp 4679 4680
all 4681
all 4682
= 246 435
imp 4684 83
all 4685
imp 4686 83
imp 4687 83
imp 433 4688
imp 4689 83
= 246 447
imp 4691 83
all 4692
imp 4693 83
imp 4694 83
imp 446 4695
imp 4696 83
imp 4697 103
imp 4690 4698
all 4699
all 4700
all 4701
spec 460 17 1717
spec 4702 5 4703
spec 4683 362 4704
spec 4667 111 4705
spec 4637 3296 4706
mp 4608 4707 1717
= 1118 293
imp 4709 83
all 4710
imp 4711 83
= 1361 543
imp 4713 83
all 4714
imp 4715 83
* 543 111
s 4717
= 7 4718
imp 4719 83
all 4720
imp 4721 83
* 1 4718
+ 4723 5
= 126 4724
imp 4725 83
all 4726
imp 4727 83
imp 4728 83
imp 4722 4729
imp 4730 83
= 550 4610
imp 4732 83
all 4733
imp 4734 83
+ 4615 548
= 126 4736
imp 4737 83
all 4738
imp 4739 83
imp 4740 83
imp 4735 4741
imp 4742 83
imp 4731 4743
imp 4716 4744
imp 3719 4460
all 4746
spec 4747 126 1717
spec 4745 1 4748
spec 91 362 1717
mp 4712 4749 4750
mp 4344 4751 1717
mp 4596 4708 4752
mp 4323 4581 4753
intro 4754
mp 4326 4368 4755
intro 4756
mp 4367 1717 4757
intro 4758
gen 4759
mp 4346 4360 4760
intro 4761
dne 4762
intro 4763
mp 582 1717 1717
intro 4765
intro 4766
mp 584 1717 4767
intro 4768
dne 4769
mp 582 4764 4770
intro 4771
mp 566 1717 1717
intro 4773
intro 4774
mp 584 1717 4775
intro 4776
dne 4777
mp 566 4772 4778
intro 4779
mp 585 1717 1717
intro 4781
intro 4782
mp 587 1717 4783
intro 4784
dne 4785
mp 585 4780 4786
intro 4787
mp 245 1717 1717
intro 4789
intro 4790
mp 587 1717 4791
intro 4792
dne 4793
mp 245 4788 4794
intro 4795
mp 588 4796 1717
mp 4329 1717 4797
intro 4798
gen 4799
mp 590 1717 4800
intro 4801
dne 4802
mp 4322 1717 4803
intro 4804
gen 4805
mp 593 1717 4806
intro 4807
dne 4808
intro 4809
gen 4810
gen 4811
gen 4812
mp 637 4321 4813
intro 4814
imp 422 83
all 4816
* 429 1
+ 4818 5
= 4819 17
imp 4820 83
all 4821
imp 4822 83
imp 4823 83
imp 446 4824
imp 4825 83
imp 4826 83
all 4827
imp 4828 83
* 183 5
spec 530 4830 1717
spec 4829 17 4831
imp 454 83
all 4833
imp 4834 83
spec 4833 1 1717
= 4819 292
imp 4837 83
all 4838
imp 4839 83
imp 4840 83
imp 446 4841
imp 4842 83
imp 4843 454
* 158 292
s 4845
= 7 4846
imp 4847 83
all 4848
imp 4849 83
* 4846 1
+ 4851 5
= 4852 466
imp 4853 83
all 4854
imp 4855 83
imp 4856 83
imp 4850 4857
imp 4858 83
* 1 4846
+ 4860 5
= 466 4861
imp 4862 83
all 4863
imp 4864 83
imp 4865 83
imp 4850 4866
imp 4867 83
imp 4859 4868
all 4869
= 415 246
imp 4871 83
all 4872
imp 4873 83
imp 4874 83
imp 256 4875
imp 4876 83
= 246 258
imp 4878 83
all 4879
imp 4880 83
imp 4881 83
imp 256 4882
imp 4883 83
imp 4877 4884
all 4885
all 4886
spec 535 111 1717
spec 4887 17 4888
spec 4870 5 4889
spec 4844 1 4890
mp 422 4891 1717
mp 265 4836 4892
intro 4893
mp 4835 1717 4894
intro 4895
gen 4896
mp 4817 4832 4897
intro 4898
dne 4899
gen 4900
gen 4901
gen 4902
mp 542 4815 4903
intro 4904
mp 256 1717 1717
intro 4906
intro 4907
mp 421 1717 4908
intro 4909
dne 4910
mp 256 1717 4911
mp 419 1717 1717
intro 4913
intro 4914
mp 421 1717 4915
intro 4916
dne 4917
spec 437 1 1717
* 429 5
+ 4920 17
= 4921 42
= 4818 434
spec 66 252 1717
spec 4923 1 4924
refl 415
law 4926
subst 4922 414 257 4925 4927
= 1 4921
subst 4929 415 126 1717 4927
subst 3102 415 258 4928 4930
mp 259 4919 4931
intro 4932
mp 439 1717 4933
intro 4934
gen 4935
mp 418 4918 4936
intro 4937
dne 4938
mp 262 4912 4939
intro 4940
intro 4941
gen 4942
gen 4943
gen 4944
gen 4945
mp 536 4905 4946
intro 4947
= 400 158
imp 4949 83
all 4950
imp 4951 83
imp 4952 83
imp 399 4953
imp 4954 83
imp 4955 83
all 4956
imp 4957 83
imp 529 4958
all 4959
= 7 158
imp 4961 83
all 4962
imp 4963 83
+ 3130 5
= 4965 0
imp 4966 83
all 4967
imp 4968 83
imp 4969 83
imp 4964 4970
imp 4971 83
imp 4972 83
all 4973
imp 4974 83
ind 529
+ 58 0
= 4977 0
imp 4978 83
all 4979
imp 4980 83
imp 4981 83
imp 518 4982
imp 4983 83
spec 4973 0 1717
spec 518 1 1717
mp 518 1717 4986
* 183 0
+ 4988 0
= 4989 0
spec 4979 0 1717
* 6 0
+ 4992 0
= 4993 1
mul0 183
law 4995
add0 4988
law 4997
subst 4994 4988 0 4996 4998
mp 4990 4991 4999
intro 5000
mp 4981 4987 5001
intro 5002
mp 4984 4985 5003
intro 5004
mp 4975 4976 5005
= 7 362
imp 5007 83
all 5008
imp 5009 83
+ 371 5
= 5011 290
imp 5012 83
all 5013
imp 5014 83
imp 5015 83
imp 5010 5016
imp 5017 83
imp 5018 83
all 5019
imp 5020 83
mp 523 1717 1717
intro 5022
intro 5023
mp 525 1717 5024
intro 5025
dne 5026
= 7 293
imp 5028 83
all 5029
imp 5030 83
* 293 1
+ 5032 5
= 5033 362
imp 5034 83
all 5035
imp 5036 83
imp 5037 83
imp 5031 5038
imp 5039 83
imp 5040 83
all 5041
imp 5042 83
= 6 290
imp 5044 83
+ 270 1
= 5046 362
imp 5047 83
all 5048
imp 5049 83
+ 371 158
= 5051 290
imp 5052 83
all 5053
imp 5054 83
imp 5055 83
imp 5050 5056
imp 5057 83
spec 5041 6 1717
= 159 362
imp 5060 83
all 5061
imp 5062 83
= 158 1
imp 5064 83
+ 4490 1
= 5066 5
imp 5067 83
all 5068
imp 5069 83
imp 5065 5070
imp 3267 5071
spec 200 6 1717
spec 5072 290 5073
mp 5063 5074 1717
mp 5045 5075 1717
mp 5050 1717 5076
+ 387 6
= 5078 158
spec 5053 1 1717
+ 368 158
= 5081 1
s 400
+ 368 17
s 5084
= 5085 183
refl 5083
law 5087
subst 5086 400 17 1717 5088
addS 387 5
law 5090
subst 5082 5083 158 5089 5091
mp 5079 5080 5092
intro 5093
mp 5055 5077 5094
intro 5095
mp 5058 5059 5096
intro 5097
mp 5043 1717 5098
intro 5099
+ 371 0
= 5101 290
imp 5102 83
all 5103
imp 5104 83
imp 5105 83
imp 3046 5106
imp 5107 83
spec 5041 0 1717
spec 518 111 1717
mp 3046 1717 5110
* 290 183
+ 5112 0
= 5113 158
spec 5103 183 1717
* 362 6
+ 5116 0
= 5117 1
+ 387 290
+ 368 362
= 5120 1
+ 64 1
+ 64 158
= 5122 5123
= 1 362
= 1 158
refl 6
law 5127
subst 5126 6 290 1717 5128
refl 290
law 5130
subst 5125 290 6 5129 5131
+ 58 6
refl 5133
law 5134
subst 5124 6 290 5132 5135
subst 5121 5078 158 5092 5136
mulS 290 1
law 5138
add0 5112
law 5140
subst 5118 5112 5119 5139 5141
subst 5118 5119 158 5137 5142
mp 5114 5115 5143
intro 5144
mp 5105 5111 5145
intro 5146
mp 5108 5109 5147
intro 5148
mp 5043 1717 5149
intro 5150
mp 5045 5100 5151
intro 5152
dne 5153
mp 5043 1717 5154
intro 5155
gen 5156
mp 522 5027 5157
intro 5158
dne 5159
intro 5160
mp 399 1717 1717
intro 5162
intro 5163
mp 525 1717 5164
intro 5165
dne 5166
mp 399 5161 5167
mp 5021 1717 5168
intro 5169
gen 5170
mp 528 1717 5171
intro 5172
dne 5173
intro 5174
gen 5175
mp 4960 5006 5176
gen 5177
mp 531 4948 5178
intro 5179
gen 2733
mp 519 5180 5181
intro 5182
= 5 51
= 17 51
= 363 4416
imp 5186 83
all 5187
imp 5188 83
+ 4421 126
= 111 5190
imp 5191 83
all 5192
imp 5193 83
imp 5194 83
imp 5189 5195
imp 5196 83
= 7 4416
imp 5198 83
all 5199
imp 5200 83
+ 4421 5
= 111 5202
imp 5203 83
all 5204
imp 5205 83
imp 5206 83
imp 5201 5207
imp 5208 83
imp 5209 2867
imp 5197 5210
* 51 111
s 5212
= 159 5213
imp 5214 83
all 5215
imp 5216 83
* 1 5213
+ 5218 17
= 126 5219
imp 5220 83
all 5221
imp 5222 83
imp 5223 83
imp 5217 5224
imp 5225 83
= 7 5213
imp 5227 83
all 5228
imp 5229 83
+ 5218 5
= 126 5231
imp 5232 83
all 5233
imp 5234 83
imp 5235 83
imp 5230 5236
imp 5237 83
imp 5238 103
imp 5226 5239
all 5240
= 466 435
imp 5242 83
all 5243
imp 5244 83
imp 5245 83
imp 433 5246
imp 5247 83
= 466 447
imp 5249 83
all 5250
imp 5251 83
imp 5252 83
imp 446 5253
imp 5254 83
imp 5255 103
imp 5248 5256
all 5257
all 5258
all 5259
spec 460 5 1717
spec 5260 1 5261
spec 458 0 5262
spec 5241 17 5263
spec 5211 51 5264
mp 497 5265 1717
mp 245 5266 1717
intro 5267
mp 497 1717 1717
intro 5269
intro 5270
mp 499 1717 5271
intro 5272
dne 5273
mp 497 5268 5274
intro 5275
mp 485 1717 1717
intro 5277
intro 5278
mp 499 1717 5279
intro 5280
dne 5281
mp 485 5276 5282
intro 5283
mp 500 1717 1717
intro 5285
intro 5286
mp 502 1717 5287
intro 5288
dne 5289
mp 500 5284 5290
intro 5291
mp 502 1717 4791
intro 5293
dne 5294
mp 245 5292 5295
intro 5296
mp 503 5297 1717
mp 5185 1717 5298
intro 5299
gen 5300
mp 505 1717 5301
intro 5302
dne 5303
mp 5184 1717 5304
intro 5305
gen 5306
mp 508 1717 5307
intro 5308
dne 5309
intro 5310
gen 5311
gen 5312
mp 513 5183 5313
intro 5314
+ 4818 17
= 5316 292
imp 5317 83
all 5318
imp 5319 83
imp 5320 83
imp 433 5321
imp 5322 83
* 362 292
s 5324
= 291 5325
imp 5326 83
all 5327
imp 5328 83
* 5325 1
+ 5330 111
= 5331 466
imp 5332 83
all 5333
imp 5334 83
imp 5335 83
imp 5329 5336
imp 5337 83
= 7 5325
imp 5339 83
all 5340
imp 5341 83
+ 5330 5
= 5343 466
imp 5344 83
all 5345
imp 5346 83
imp 5347 83
imp 5342 5348
imp 5349 83
imp 5350 913
imp 5338 5351
* 293 466
s 5353
= 159 5354
imp 5355 83
all 5356
imp 5357 83
* 5354 1
+ 5359 17
= 5360 246
imp 5361 83
all 5362
imp 5363 83
imp 5364 83
imp 5358 5365
imp 5366 83
= 7 5354
imp 5368 83
all 5369
imp 5370 83
+ 5359 5
= 5372 246
imp 5373 83
all 5374
imp 5375 83
imp 5376 83
imp 5371 5377
imp 5378 83
imp 5379 103
imp 5367 5380
all 5381
= 388 595
imp 5383 83
all 5384
imp 5385 83
imp 5386 83
imp 386 5387
imp 5388 83
= 400 595
imp 5390 83
all 5391
imp 5392 83
imp 5393 83
imp 399 5394
imp 5395 83
imp 5396 103
imp 5389 5397
all 5398
all 5399
spec 412 126 1717
spec 5400 251 5401
spec 5382 5 5402
spec 5352 1 5403
* 1 5325
+ 5405 5
= 466 5406
imp 5407 83
all 5408
imp 5409 83
imp 5410 83
imp 5342 5411
imp 5412 83
imp 5413 5350
* 4509 1
+ 5415 5
= 5416 246
imp 5417 83
all 5418
imp 5419 83
imp 5420 83
imp 4513 5421
imp 5422 83
imp 4522 5423
all 5424
= 595 258
imp 5426 83
all 5427
imp 5428 83
imp 5429 83
imp 256 5430
imp 5431 83
= 415 595
imp 5433 83
all 5434
imp 5435 83
imp 5436 83
imp 256 5437
imp 5438 83
imp 5432 5439
all 5440
all 5441
spec 426 126 1717
spec 5442 111 5443
spec 5425 17 5444
spec 5414 5 5445
mp 442 5446 1717
mp 5323 5404 5447
spec 5414 1 5445
mp 454 5449 1717
mp 4843 5448 5450
intro 5451
intro 5452
gen 5453
gen 5454
gen 5455
gen 5456
gen 5457
mp 461 5315 5458
intro 5459
mp 264 1717 4908
intro 5461
dne 5462
mp 256 1717 5463
mp 262 1717 1717
intro 5465
intro 5466
mp 264 1717 5467
intro 5468
dne 5469
spec 5318 1 1717
= 4921 1
subst 1147 126 258 1717 3235
subst 5472 258 126 5473 4928
mp 416 5471 5474
intro 5475
mp 5320 1717 5476
intro 5477
gen 5478
mp 261 5470 5479
intro 5480
dne 5481
mp 419 5464 5482
intro 5483
intro 5484
gen 5485
gen 5486
gen 5487
gen 5488
mp 427 5460 5489
intro 5490
imp 373 83
all 5492
= 369 5084
+ 1 111
= 3222 5495
imp 5496 2841
spec 3228 17 3229
spec 5497 368 5498
+ 4330 126
= 5500 1
= 466 1
+ 5032 111
+ 4330 111
= 5503 5504
= 8 111
imp 5506 83
all 5507
imp 5508 83
imp 5509 913
imp 120 5510
spec 204 5 1717
spec 5511 1 5512
= 291 293
imp 5514 83
all 5515
imp 5516 83
= 363 543
imp 5518 83
all 5519
imp 5520 83
+ 294 111
= 5522 466
+ 5032 126
= 5524 466
imp 5525 194
imp 5523 5526
imp 5521 5527
= 1118 1000
imp 5529 83
all 5530
imp 5531 83
+ 718 126
= 5533 246
* 543 1
+ 5535 292
= 5536 246
imp 5537 194
imp 5534 5538
imp 5532 5539
all 5540
= 1361 1186
imp 5542 83
all 5543
imp 5544 83
+ 1001 292
= 5546 595
* 1000 1
+ 5548 17
= 5549 595
imp 5550 194
imp 5547 5551
imp 5545 5552
all 5553
all 5554
= 363 1295
imp 5556 83
all 5557
imp 5558 83
+ 1187 111
= 5560 266
* 1186 1
+ 5562 17
= 5563 266
imp 5564 194
imp 5561 5565
imp 5559 5566
all 5567
all 5568
all 5569
all 3157
spec 381 292 1717
spec 5571 126 5572
spec 5570 17 5573
spec 5555 111 5574
spec 5541 1 5575
spec 5528 5 5576
mp 5517 5577 1717
mp 373 5578 1717
mp 370 5579 1717
mp 107 5513 5580
= 1118 543
imp 5582 83
all 5583
imp 5584 83
= 5500 466
= 5503 466
imp 5587 5509
imp 5586 5588
imp 5585 5589
= 1361 1000
imp 5591 83
all 5592
imp 5593 83
+ 718 292
= 5595 246
+ 5535 126
= 5597 246
imp 5598 194
imp 5596 5599
imp 5594 5600
all 5601
= 2192 1186
imp 5603 83
all 5604
imp 5605 83
+ 1001 466
= 5607 595
imp 5608 5551
imp 5606 5609
all 5610
all 5611
spec 5570 111 5573
spec 5612 17 5613
spec 5602 5 5614
spec 5590 1 5615
mp 367 5616 1717
mp 370 5617 1717
mp 373 5618 1717
mp 194 5581 5619
subst 2583 5 1 5620 2698
subst 1089 1 5 5621 3012
refl 5084
law 5623
subst 5505 5 1 5622 5624
= 1 5522
refl 372
law 5627
subst 5626 372 292 1717 5628
subst 5502 372 5084 5625 5629
subst 5501 292 5084 5630 1717
mp 5494 5499 5631
mp 1949 1717 5632
intro 5633
gen 5634
mp 5493 1717 5635
intro 5636
dne 5637
mp 37 1717 5638
intro 5639
gen 5640
mp 391 1717 5641
intro 5642
dne 5643
intro 5644
mp 404 1717 1717
intro 5646
intro 5647
mp 406 1717 5648
intro 5649
dne 5650
mp 404 5645 5651
intro 5652
mp 406 1717 5164
intro 5654
dne 5655
mp 399 5653 5656
intro 5657
mp 407 5658 1717
intro 5659
mp 392 1717 1717
intro 5661
intro 5662
mp 394 1717 5663
intro 5664
dne 5665
mp 392 5660 5666
intro 5667
mp 386 1717 1717
intro 5669
intro 5670
mp 394 1717 5671
intro 5672
dne 5673
mp 386 5668 5674
intro 5675
mp 395 5676 1717
intro 5677
intro 5678
gen 5679
gen 5680
gen 5681
gen 5682
mp 413 5491 5683
intro 5684
s 5500
+ 5686 1
= 5687 5500
imp 5688 83
all 5689
imp 5690 83
spec 171 369 1717
+ 5522 1
= 5693 5500
imp 5694 83
all 5695
imp 5696 83
= 5687 5522
imp 5698 83
all 5699
imp 5700 83
+ 4717 292
s 5702
+ 5703 1
* 543 17
+ 5705 126
= 5704 5706
imp 5707 83
all 5708
imp 5709 83
+ 5706 1
= 5711 5
imp 5712 83
all 5713
imp 5714 83
= 5704 5
imp 5716 83
all 5717
imp 5718 83
imp 5715 5719
imp 5710 5720
* 1000 126
+ 5722 466
s 5723
+ 5724 1
= 5725 17
imp 5726 83
all 5727
imp 5728 83
= 5725 5
imp 5730 83
all 5731
imp 5732 83
imp 107 5733
imp 5729 5734
all 5735
s 369
spec 124 5737 1717
spec 5736 372 5738
spec 5721 369 5739
+ 4330 293
+ 5741 1
= 5742 5522
imp 5743 83
all 5744
imp 5745 83
= 5687 5741
imp 5747 83
all 5748
imp 5749 83
+ 4717 543
= 5704 5751
imp 5752 83
all 5753
imp 5754 83
+ 5751 1
= 5756 5
imp 5757 83
all 5758
imp 5759 83
imp 5760 5719
imp 5755 5761
spec 5736 5120 5738
spec 5762 372 5763
+ 4330 362
+ 5765 1
= 5766 5741
imp 5767 83
all 5768
imp 5769 83
= 5687 5765
imp 5771 83
all 5772
imp 5773 83
+ 4717 293
= 5704 5775
imp 5776 83
all 5777
imp 5778 83
+ 5775 1
= 5780 5
imp 5781 83
all 5782
imp 5783 83
imp 5784 5719
imp 5779 5785
+ 368 290
spec 5736 5787 5738
spec 5786 5120 5788
= 5737 5787
= 5686 1
imp 5791 5719
spec 109 5737 1717
spec 5792 5787 5793
= 1 5765
addS 368 111
law 5796
refl 5787
law 5798
subst 5795 5787 5737 5797 5799
mp 5790 5794 5800
mp 5774 5789 5801
+ 4330 1
= 5803 4330
imp 5804 83
all 5805
imp 5806 83
+ 4717 1
= 5808 4717
imp 5809 83
all 5810
imp 5811 83
+ 4717 5
= 5780 5813
imp 5814 83
all 5815
imp 5816 83
imp 3295 5817
imp 5812 5818
+ 5722 1
= 5820 5722
imp 5821 83
all 5822
imp 5823 83
+ 5722 17
+ 5825 1
+ 5722 5
= 5826 5827
imp 5828 83
all 5829
imp 5830 83
imp 107 5831
imp 5824 5832
all 5833
* 1186 292
+ 5835 1
= 5836 111
imp 5837 83
all 5838
imp 5839 83
+ 5835 17
+ 5841 1
= 5842 134
imp 5843 83
all 5844
imp 5845 83
imp 107 5846
imp 5840 5847
all 5848
all 5849
spec 143 368 1717
spec 5850 368 5851
spec 5834 290 5852
spec 5819 362 5853
spec 91 368 1717
mp 5807 5854 5855
mp 367 5856 1717
mp 5770 5802 5857
mp 5750 5764 5858
+ 294 1
= 5860 5522
imp 5861 83
all 5862
imp 5863 83
= 5742 294
imp 5865 83
all 5866
imp 5867 83
= 5756 5705
imp 5869 83
all 5870
imp 5871 83
+ 5705 1
= 5873 5
imp 5874 83
all 5875
imp 5876 83
imp 5877 5760
imp 5872 5878
+ 5722 1000
+ 5880 1
= 5881 17
imp 5882 83
all 5883
imp 5884 83
= 5881 5
imp 5886 83
all 5887
imp 5888 83
imp 107 5889
imp 5885 5890
all 5891
spec 124 5120 1717
spec 5892 371 5893
spec 5879 372 5894
* 293 158
+ 5896 1
= 5897 294
imp 5898 83
all 5899
imp 5900 83
= 5742 5896
imp 5902 83
all 5903
imp 5904 83
* 543 290
= 5756 5906
imp 5907 83
all 5908
imp 5909 83
+ 5906 1
= 5911 5
imp 5912 83
all 5913
imp 5914 83
imp 5915 5760
imp 5910 5916
spec 5892 5116 5893
spec 5917 371 5918
= 5120 5116
= 5741 1
imp 5921 5760
spec 109 5120 1717
spec 5922 5116 5923
= 1 5896
mulS 362 5
law 5926
refl 5116
law 5928
subst 5925 5116 5120 5927 5929
mp 5920 5924 5930
mp 5905 5919 5931
= 5911 718
imp 5933 83
all 5934
imp 5935 83
imp 3267 5936
imp 4716 5937
= 2192 1000
imp 5939 83
all 5940
imp 5941 83
* 1000 17
+ 5943 1
= 5944 1001
imp 5945 83
all 5946
imp 5947 83
imp 107 5948
imp 5942 5949
all 5950
+ 1186 1
= 5952 111
imp 5953 83
all 5954
imp 5955 83
* 1186 17
+ 5957 1
= 5958 147
imp 5959 83
all 5960
imp 5961 83
imp 107 5962
imp 5956 5963
all 5964
all 5965
spec 156 362 1717
spec 5966 362 5967
spec 5951 6 5968
spec 5938 1 5969
mp 4712 5970 4750
mp 176 5971 1717
mp 5901 5932 5972
mp 5868 5895 5973
= 372 372
spec 5862 17 1717
mp 5975 5976 5628
intro 5977
mp 5864 5974 5978
mp 5746 5859 5979
mp 5701 5740 5980
= 372 369
= 5522 1
imp 5983 5715
spec 109 372 1717
spec 5984 369 5985
= 1 5500
refl 369
law 5988
subst 5987 369 292 1717 5989
subst 5983 292 369 5990 1717
mp 5982 5986 5991
mp 5697 5981 5992
mp 5691 5692 5993
intro 5994
imp 194 83
spec 360 1 1717
spec 359 5 5997
mp 5996 5998 1717
mp 176 5995 5999
intro 6000
dne 6001
intro 6002
intro 6003
intro 6004
gen 6005
gen 6006
gen 6007
gen 6008
gen 6009
gen 6010
mp 382 5685 6011
intro 6012
imp 1089 83
spec 200 1 1717
spec 199 5 6015
imp 120 83
imp 6017 5509
spec 196 5 1717
spec 6018 1 6019
mp 190 6020 1717
mp 194 6016 6021
imp 913 120
spec 109 5 1717
spec 6023 1 6024
subst 1089 1 5 1717 3012
mp 103 6025 6026
mp 107 1717 6027
intro 6028
mp 6014 6022 6029
intro 6030
gen 6031
gen 6032
mp 361 6013 6033
intro 6034
mp 331 1717 1717
mp 332 6036 1717
intro 6037
mp 340 1717 1717
intro 6039
intro 6040
mp 342 1717 6041
intro 6042
dne 6043
mp 340 6038 6044
intro 6045
mp 327 1717 1717
intro 6047
intro 6048
mp 342 1717 6049
intro 6050
dne 6051
mp 327 6046 6052
intro 6053
mp 343 1717 1717
intro 6055
intro 6056
mp 345 1717 6057
intro 6058
dne 6059
mp 343 6054 6060
intro 6061
mp 345 1717 3016
intro 6063
dne 6064
mp 228 6062 6065
intro 6066
mp 346 1717 1717
intro 6068
intro 6069
mp 348 1717 6070
intro 6071
dne 6072
mp 346 6067 6073
intro 6074
mp 226 1717 1717
intro 6076
intro 6077
mp 348 1717 6078
intro 6079
dne 6080
mp 226 6075 6081
intro 6082
mp 349 6083 1717
intro 6084
intro 6085
intro 6086
gen 6087
gen 6088
gen 6089
gen 6090
mp 354 6035 6091
intro 6092
imp 116 83
= 211 210
= 25 111
imp 6096 83
all 6097
imp 6098 83
= 112 126
imp 6100 83
all 6101
imp 6102 83
= 210 1947
= 17 111
imp 6104 6105
imp 6103 6106
= 127 17
imp 6108 83
all 6109
imp 6110 83
= 1947 211
imp 6112 912
imp 6111 6113
all 6114
spec 216 5 1717
spec 6115 17 6116
spec 6107 1 6117
= 127 5
imp 6119 83
all 6120
imp 6121 83
imp 6122 83
imp 6123 3119
spec 196 17 1717
spec 6124 5 6125
mp 6094 6126 1717
mp 6099 6118 6127
* 111 6
= 1 6129
refl 210
law 6131
subst 6130 210 211 1717 6132
mp 6095 6128 6133
subst 2583 5 17 6134 2698
mp 37 1717 6135
intro 6136
imp 131 1950
= 808 17
imp 6139 83
all 6140
imp 6141 83
imp 6142 1954
all 6143
spec 216 17 1717
spec 6144 5 6145
spec 6138 1 6146
mp 116 6147 1717
mp 212 6148 1717
mp 37 1717 6149
intro 6150
mp 6094 6137 6151
intro 6152
dne 6153
intro 6154
gen 6155
gen 6156
gen 6157
mp 220 6093 6158
intro 6159
* 1 6
= 6161 0
= 126 127
+ 126 0
= 1 6164
+ 111 0
add0 111
law 6167
refl 6166
law 6169
subst 6165 6166 111 6168 6170
subst 6163 0 1 3323 6171
subst 3996 112 17 1717 6172
intro 6173
= 5122 0
+ 3527 1
= 6176 0
imp 6177 181
spec 208 64 1717
spec 6178 1 6179
+ 3527 5
= 6181 1
* 5 158
= 1 6183
mulS 1 5
law 6185
refl 6161
law 6187
subst 6184 6161 5122 6186 6188
subst 6182 6161 0 1717 6189
mp 6175 6180 6190
mp 181 6174 6191
intro 6192
+ 6129 6161
+ 6129 0
= 6194 6195
+ 1 6183
= 6197 2685
= 6183 0
imp 6198 6199
* 17 290
+ 1 6201
= 6202 13
= 6201 5
imp 6203 6204
all 6205
spec 46 6161 1717
spec 6206 0 6207
spec 6200 6129 6208
* 126 158
+ 6210 6183
= 6211 1
* 112 6
+ 126 5
* 6214 158
= 6215 1
* 17 6
* 111 158
= 6218 1
+ 6210 0
= 1 6220
add0 6129
law 6222
refl 6195
law 6224
subst 6221 6195 6129 6223 6225
= 1 6210
refl 6129
law 6228
subst 6227 6129 6217 1717 6229
subst 6219 6129 6195 6226 6230
* 1 158
= 6215 6232
refl 6213
law 6234
subst 6233 112 17 1717 6235
subst 6216 6217 6195 6231 6236
+ 1963 111
+ 64 6238
+ 1 6239
= 1 6215
+ 51 5
* 5495 6242
+ 5 126
+ 51 17
* 6244 6245
= 6246 1
+ 1 64
+ 6248 6238
+ 5 3527
+ 6250 1
+ 5 6176
= 6251 6252
spec 23 1 1717
spec 22 64 6254
spec 6253 6238 6255
* 1 6242
* 111 6242
+ 6257 6258
* 5 6245
* 126 6245
+ 6260 6261
= 6262 1
+ 6248 6258
+ 6250 6261
= 6265 6251
= 6261 1
+ 111 1963
= 127 3222
spec 15 111 1717
spec 6269 1963 6270
* 111 51
+ 6272 147
* 126 51
+ 6274 145
= 6275 1
+ 111 147
+ 126 145
= 6278 127
refl 6277
law 6280
subst 6279 147 1963 1969 6281
+ 1 145
= 6275 6283
spec 53 111 1717
refl 6273
law 6286
subst 6284 6272 111 6285 6287
subst 6276 6277 6268 6282 6288
* 126 514
+ 6274 333
= 6290 6291
* 292 8
+ 2226 860
= 6293 6294
all 6295
spec 74 111 1717
spec 6296 51 6297
spec 6292 5 6298
subst 6267 6273 6268 6289 6299
subst 6267 6268 6238 6271 6300
refl 6264
law 6302
subst 6266 6258 6238 6301 6303
+ 1 6261
= 6262 6305
= 6260 1
+ 52 64
* 5 51
+ 6309 3527
+ 1 3527
= 6310 6311
spec 53 1 1717
refl 6308
law 6314
subst 6312 52 1 6313 6315
* 5 514
+ 6309 59
= 6317 6318
spec 74 1 1717
spec 73 51 6320
spec 6319 5 6321
subst 6307 6308 6248 6316 6322
refl 6259
law 6324
subst 6306 6257 6248 6323 6325
subst 6263 6264 6249 6304 6326
* 6244 1
+ 59 333
= 6328 6329
spec 80 1 1717
spec 79 111 6331
spec 6330 6242 6332
subst 6247 6259 6249 6327 6333
subst 6247 6249 6240 6256 6334
* 5495 6
* 6244 158
= 6337 6328
+ 5 51
= 25 42
spec 15 5 1717
spec 6340 51 6341
+ 17 51
= 1 6343
= 6343 1
+ 5 0
s 6346
+ 17 0
s 6348
= 6349 183
add0 5
law 6351
refl 6347
law 6353
subst 6350 6346 5 6352 6354
addS 5 0
law 6356
subst 6345 6347 6 6355 6357
refl 6339
law 6359
subst 6344 6339 6 6358 6360
subst 5064 6339 6242 6342 6361
refl 6336
law 6363
subst 6338 6 6242 6362 6364
spec 6269 1 6270
subst 6233 112 5495 6366 6235
subst 6216 6336 6243 6365 6367
subst 6216 6243 6240 6335 6368
subst 6241 6213 6240 6369 6235
+ 6238 6248
* 17 126
+ 6372 126
+ 6373 6250
= 6374 1
+ 64 111
+ 1 6376
+ 1963 6377
+ 3527 126
+ 5 6379
+ 6372 6380
= 6381 1
+ 1963 6376
+ 1 6383
+ 6372 6379
+ 5 6385
= 6386 8
+ 6372 6176
+ 6372 1
+ 3527 6389
= 6388 6390
* 111 292
+ 6392 8
+ 6392 1
+ 5 6394
= 6393 6395
all 6396
spec 34 1963 1717
spec 6397 64 6398
spec 6391 111 6399
refl 6384
law 6401
subst 6387 6383 6239 6400 6402
+ 6372 8
+ 5 6389
= 6404 6405
spec 6397 1 6398
spec 6406 6376 6407
subst 6382 6384 6240 6403 6408
+ 111 6248
+ 1963 6410
+ 126 6250
+ 6372 6412
= 6413 6389
= 6412 1
+ 111 64
+ 1 6416
+ 126 3527
+ 5 6418
= 6419 8
spec 6269 64 6270
refl 6417
law 6422
subst 6420 6416 6376 6421 6423
+ 126 8
+ 5 127
= 6425 6426
+ 292 8
+ 5 808
= 6428 6429
all 6430
spec 34 111 1717
spec 6431 1 6432
spec 6427 64 6433
subst 6415 6417 6377 6424 6434
refl 6411
law 6436
subst 6414 6410 6377 6435 6437
+ 6373 1
+ 6372 127
= 6439 6440
+ 6392 5
+ 6442 1
= 6443 6393
all 6444
spec 23 1963 1717
spec 6445 111 6446
spec 6441 6248 6447
subst 6375 6411 6378 6438 6448
subst 6375 6378 6240 6409 6449
+ 6238 6161
+ 6373 6183
= 6452 6439
= 6183 1
= 6183 59
subst 6455 6 6242 6362 6188
subst 6454 6257 6248 6323 6456
refl 6451
law 6458
subst 6453 6161 6248 6457 6459
= 6211 6197
= 6210 1
= 6210 333
subst 6463 6 6242 6362 6229
subst 6462 6258 6238 6301 6464
refl 6194
law 6466
subst 6461 6129 6238 6465 6467
subst 6212 6451 6371 6460 6468
subst 6212 6371 6240 6450 6469
subst 6212 6240 6213 6370 6470
subst 6212 6213 6195 6237 6471
mp 6196 6209 6472
mp 6162 6193 6473
mp 1949 1717 6474
intro 6475
gen 6476
mp 115 1717 6477
intro 6478
dne 6479
intro 6480
intro 6481
gen 6482
gen 6483
gen 6484
mp 217 6160 6485
intro 6486
+ 5 183
= 6488 0
= 183 0
imp 6489 6490
imp 207 6491
all 6492
= 2685 0
= 0 0
imp 6494 6495
ind 207
intro 2779
mp 6496 6497 6498
= 9 0
nz 8
law 6501
s 18
= 6503 1
+ 17 6
= 1 6505
addS 5 1
law 6507
refl 6488
law 6509
subst 6506 6488 9 6508 6510
subst 6504 6488 0 1717 6511
mp 6500 6502 6512
intro 6513
dne 6514
intro 6515
intro 6516
gen 6517
mp 6493 6499 6518
gen 6519
mp 209 6487 6520
intro 6521
= 159 17
imp 6523 83
all 6524
imp 6525 83
spec 171 5 1717
= 291 17
imp 6528 83
all 6529
imp 6530 83
imp 107 3267
imp 6531 6532
spec 4559 1 4560
spec 6533 5 6534
imp 914 3267
imp 120 6536
spec 200 5 1717
spec 6537 1 6538
mp 107 6539 1717
mp 177 6540 1717
mp 176 6535 6541
mp 194 6542 1717
mp 6526 6527 6543
intro 6544
dne 6545
intro 6546
intro 6547
gen 6548
gen 6549
mp 205 6522 6550
intro 6551
mp 182 3320 1717
= 363 111
imp 6554 83
all 6555
imp 6556 83
spec 6555 1 1717
+ 362 5
= 6559 1
= 1 132
refl 134
law 6562
subst 6561 134 17 1717 6563
subst 701 17 134 6564 1942
= 6559 127
subst 2583 5 183 1717 2698
+ 51 5495
+ 111 183
+ 126 6
= 1 6570
= 6570 1
+ 111 514
+ 126 6242
= 6574 1
+ 51 112
+ 51 6214
= 6577 514
refl 6576
law 6579
subst 6578 112 5495 6366 6580
+ 126 514
+ 51 127
= 6582 6583
spec 6431 51 6432
spec 6584 1 6585
subst 6575 6576 6568 6581 6586
= 6570 127
= 6 1
+ 1 51
spec 15 1 1717
spec 14 51 6591
= 1 6339
= 6339 1
s 2685
= 6347 183
add0 1
law 6597
refl 6595
law 6599
subst 6596 2685 1 6598 6600
addS 1 0
law 6602
subst 6594 6595 183 6601 6603
refl 6590
law 6605
subst 6593 6590 183 6604 6606
subst 6589 6590 514 6592 6607
refl 6569
law 6609
subst 6588 183 514 6608 6610
subst 6572 6573 6568 6587 6611
subst 6571 6569 6568 6612 6610
+ 51 111
+ 6614 1
+ 51 126
+ 6616 5
= 6617 1
+ 6616 1
= 6619 6583
+ 6242 1
+ 51 8
= 6621 6622
all 6623
spec 23 51 1717
spec 6624 111 6625
spec 6620 1 6626
subst 6618 6576 6568 6581 6627
= 6559 13
= 362 1
+ 111 51
spec 6269 51 6270
+ 126 51
= 1 6633
= 6633 1
s 6166
s 6164
= 6637 183
refl 6636
law 6639
subst 6638 6166 111 6168 6640
addS 111 0
law 6642
subst 6635 6636 290 6641 6643
refl 6631
law 6645
subst 6634 6631 290 6644 6646
subst 6630 6631 6614 6632 6647
refl 291
law 6649
subst 6629 290 6614 6648 6650
subst 6560 6615 6568 6628 6651
subst 6560 6568 6569 6613 6652
subst 6566 183 5 6567 6653
subst 6560 134 17 6565 6654
mp 6528 6558 6655
intro 6656
mp 6557 1717 6657
intro 6658
gen 6659
mp 186 6553 6660
intro 6661
dne 6662
mp 6531 1717 6663
intro 6664
= 111 112
= 1 6166
add0 17
law 6668
refl 6348
law 6670
subst 6667 6348 17 6669 6671
subst 6666 0 1 3323 6672
subst 2867 25 5 1717 6673
mp 37 1717 6674
intro 6675
dne 6676
mp 6531 1717 6677
intro 6678
mp 182 6665 6679
intro 6680
dne 6681
mp 6531 1717 6682
intro 6683
gen 6684
mp 106 1717 6685
intro 6686
dne 6687
intro 6688
intro 6689
gen 6690
gen 6691
mp 201 6552 6692
intro 6693
imp 176 83
= 8 158
imp 6696 83
all 6697
imp 6698 83
imp 6695 6699
all 6700
imp 196 6701
all 6702
imp 96 83
imp 206 83
all 6705
imp 6706 83
imp 6704 6707
all 6708
ind 196
mp 96 1717 2732
intro 6711
dne 6712
intro 6713
gen 6714
mp 6709 6710 6715
= 25 290
imp 6717 83
all 6718
imp 6719 83
= 8 362
imp 6721 83
all 6722
imp 6723 83
spec 165 1 1717
spec 164 17 6725
spec 6124 1 1717
imp 6122 3073
spec 165 17 1717
spec 6728 1 6729
mp 120 6730 1717
subst 3050 183 5 6567 6731
mp 6531 1717 6732
intro 6733
mp 6017 6727 6734
mp 5509 6726 6735
subst 6724 183 5 6567 6736
mp 6720 1717 6737
intro 6738
gen 6739
mp 186 6553 6740
intro 6741
dne 6742
mp 6699 1717 6743
intro 6744
= 8 290
imp 6746 83
all 6747
imp 6748 83
spec 96 6 1717
subst 6749 0 1 3323 6750
mp 6699 1717 6751
intro 6752
mp 182 6745 6753
intro 6754
dne 6755
intro 6756
gen 6757
intro 6758
gen 6759
mp 6703 6716 6760
mp 197 6694 6761
intro 6762
imp 6490 83
= 6 183
imp 6765 83
all 6766
imp 6767 83
imp 6764 6768
imp 188 6769
all 6770
imp 6495 83
= 0 183
imp 6773 83
all 6774
imp 6775 83
imp 6772 6776
ind 188
mp 6495 1717 2779
intro 6779
dne 6780
intro 6781
mp 6777 6778 6782
= 183 183
spec 6766 1 1717
refl 183
law 6786
mp 6784 6785 6787
intro 6788
intro 6789
intro 6790
gen 6791
mp 6771 6783 6792
mp 189 6763 6793
intro 6794
mp 176 6535 1717
spec 109 1 1717
spec 108 5 6797
subst 2583 5 1 1717 2698
mp 1089 6798 6799
mp 194 6796 6800
mp 6526 6527 6801
intro 6802
intro 6803
gen 6804
gen 6805
mp 180 6795 6806
intro 6807
nz 1
law 6809
= 6488 6346
+ 1 6
= 6812 2685
= 6 0
imp 6813 6814
+ 1 158
= 6816 13
= 158 5
imp 6817 6818
all 6819
spec 46 183 1717
spec 6820 0 6821
spec 6815 5 6822
= 6505 1
+ 158 5
= 6825 1
= 1 6348
refl 6346
law 6828
subst 6827 6346 5 6352 6829
subst 6826 5 6346 6830 1717
+ 51 13
= 1 6825
+ 6245 5
= 6834 1
+ 51 18
= 6836 514
spec 6340 1 6341
refl 6622
law 6839
subst 6837 8 13 6838 6840
+ 6245 1
+ 51 25
= 6842 6843
spec 6624 5 6625
spec 6844 1 6845
subst 6835 6622 6832 6841 6846
= 6825 13
refl 7
law 6849
subst 6848 6 6242 6362 6850
subst 6826 6621 6832 6847 6851
subst 6833 7 6832 6852 6850
+ 5 514
+ 17 6242
= 6855 1
+ 17 514
= 6857 6843
+ 111 8
+ 5 112
= 6859 6860
all 6861
spec 34 5 1717
spec 6862 51 6863
spec 6858 1 6864
subst 6856 6622 6832 6841 6865
= 6505 25
subst 6867 183 514 6608 6510
subst 6824 6854 6832 6866 6868
subst 6824 6832 7 6853 6869
subst 6824 7 6346 6831 6870
mp 6811 6823 6871
mp 6490 6810 6872
mp 83 1717 6873
intro 6874
gen 6875
mp 169 1717 6876
intro 6877
dne 6878
intro 6879
gen 6880
mp 172 6808 6881
intro 6882
spec 3108 1 1717
+ 290 5
= 6885 183
= 1 134
refl 25
law 6888
subst 6887 25 5 1717 6889
subst 2583 5 25 6890 2698
= 6885 1
+ 51 42
s 25
s 134
= 1 6895
= 6895 1
+ 42 51
+ 5 111
+ 6899 51
= 6900 1
+ 1 6245
= 6854 6622
spec 34 1 1717
spec 33 51 6904
spec 6903 17 6905
+ 1 6343
+ 5 6631
= 6908 8
= 112 5495
spec 15 17 1717
spec 6910 51 6911
refl 6907
law 6913
subst 6909 6343 6245 6912 6914
+ 6899 1
= 6916 6860
spec 22 17 6254
spec 6917 51 6918
subst 6901 6907 6902 6915 6919
subst 6901 6902 6893 6906 6920
s 42
= 1 6900
+ 42 0
s 6924
+ 6899 0
s 6926
= 6927 183
add0 42
law 6929
refl 6925
law 6931
subst 6928 6924 42 6930 6932
addS 42 0
law 6934
subst 6901 6925 6922 6933 6935
refl 6898
law 6937
subst 6923 6898 6922 6936 6938
= 6895 183
spec 6910 1 6911
refl 6894
law 6942
subst 6940 25 42 6941 6943
subst 6897 6922 6898 6939 6944
subst 6897 6898 6893 6921 6945
subst 6896 6894 6893 6946 6943
+ 6614 5
= 6948 1
+ 51 134
= 6950 514
refl 6843
law 6952
subst 6951 25 42 6941 6953
= 6615 6576
spec 6624 17 6625
spec 6955 1 6956
subst 6949 6843 6893 6954 6957
= 6885 13
= 290 1
= 1 6631
= 6631 1
= 6636 183
refl 6349
law 6964
subst 6963 6348 17 6669 6965
addS 17 0
law 6967
subst 6962 6349 158 6966 6968
refl 6343
law 6970
subst 6961 6343 158 6969 6971
subst 6960 6343 6245 6912 6972
refl 159
law 6974
subst 6959 158 6245 6973 6975
subst 6892 6842 6893 6958 6976
subst 6892 6893 6894 6947 6977
subst 6886 25 5 6891 6978
mp 160 6884 6979
intro 6980
mp 3110 1717 6981
intro 6982
gen 6983
mp 106 1717 6984
intro 6985
dne 6986
intro 6987
gen 6988
gen 6989
mp 166 6883 6990
intro 6991
= 2836 145
imp 6993 83
all 6994
imp 6995 83
* 466 126
+ 6997 1
= 6998 2835
imp 6999 83
all 7000
imp 7001 83
+ 1963 333
+ 2835 7003
= 7004 145
spec 7000 7003 1717
+ 6372 64
+ 6997 7007
= 7008 626
+ 292 5
+ 466 17
= 1 7011
refl 7010
law 7013
subst 7012 7010 126 1717 7014
subst 1147 126 7010 7015 3235
* 7011 5
+ 6372 7017
+ 6997 7018
* 7011 1
= 7019 7020
= 1 6214
refl 112
law 7023
subst 7022 112 17 1717 7024
subst 701 17 112 7025 1942
= 7019 1
+ 1963 6392
+ 3296 7028
+ 64 7029
* 7010 112
* 7011 6214
= 1 7032
= 7032 1
+ 5 292
* 7035 5495
+ 17 466
* 7037 6244
= 7038 1
+ 64 1963
+ 3296 6392
+ 7040 7041
+ 3527 6372
* 126 466
+ 467 7044
+ 7043 7045
= 7046 1
+ 1963 7041
+ 64 7048
+ 6372 7045
+ 3527 7050
= 7051 6176
+ 467 1
+ 6372 7053
+ 467 6389
= 7054 7055
spec 6397 3296 6398
spec 7056 6392 7057
refl 7049
law 7059
subst 7052 7048 7029 7058 7060
+ 7043 1
= 7062 6390
+ 2455 5
+ 7064 1
+ 2455 8
= 7065 7066
all 7067
spec 23 64 1717
spec 7068 1963 7069
spec 7063 7041 7070
subst 7047 7049 7030 7061 7071
* 5 5495
* 292 5495
+ 7073 7074
* 17 6244
* 466 6244
+ 7076 7077
= 7078 1
+ 7040 7074
+ 7043 7077
= 7081 7062
= 7077 1
+ 860 2835
+ 2860 6997
= 7085 1
+ 3296 2835
+ 467 6997
= 7088 7053
= 1226 3883
spec 66 292 1717
spec 7090 111 7091
refl 7087
law 7093
subst 7089 2835 6392 7092 7094
+ 1 6997
= 7085 7096
spec 7090 1 7091
refl 7084
law 7099
subst 7097 860 3296 7098 7100
subst 7086 7087 7041 7095 7101
* 466 8
+ 2860 1226
= 7103 7104
* 246 8
+ 2888 1335
= 7106 7107
all 7108
spec 74 292 1717
spec 7109 1 7110
spec 7105 111 7111
subst 7083 7084 7041 7102 7112
refl 7080
law 7114
subst 7082 7074 7041 7113 7115
+ 1 7077
= 7078 7117
= 7076 1
+ 59 1963
+ 69 6372
+ 1 6372
= 7121 7122
= 70 847
spec 66 5 1717
spec 7124 1 7125
refl 7120
law 7127
subst 7123 59 64 7126 7128
* 111 8
+ 147 1959
= 7130 7131
all 7132
spec 74 5 1717
spec 7133 1 7134
spec 72 111 7135
subst 7119 7120 7040 7129 7136
refl 7075
law 7138
subst 7118 7073 7040 7137 7139
subst 7079 7080 7042 7116 7140
* 7037 1
+ 70 1226
= 7142 7143
* 134 1
+ 1959 59
= 7145 7146
all 7147
spec 80 5 1717
spec 7148 292 7149
spec 7144 5495 7150
subst 7039 7075 7042 7141 7151
subst 7039 7042 7030 7072 7152
* 7035 112
* 7037 6214
= 7155 7142
refl 7154
law 7157
subst 7156 112 5495 6366 7158
* 1 6214
= 7032 7160
+ 1 466
= 1154 7162
spec 15 292 1717
spec 7163 5 7164
refl 7031
law 7166
subst 7161 7010 7035 7165 7167
subst 7034 7154 7036 7159 7168
subst 7034 7036 7030 7153 7169
subst 7033 7031 7030 7170 7167
+ 3296 1963
+ 64 7172
+ 6392 7173
+ 467 6372
+ 3527 7175
+ 7044 7176
= 7177 1
+ 6392 7172
+ 64 7179
+ 7044 7175
+ 3527 7181
= 7182 6176
= 7181 1
+ 6392 1963
+ 3296 7185
+ 7044 6372
+ 467 7187
= 7188 7053
+ 7044 1
+ 1 7044
= 7190 7191
spec 15 6392 1717
spec 7192 1963 7193
refl 7186
law 7195
subst 7189 7185 7028 7194 7196
+ 7044 7053
+ 467 7190
= 7198 7199
* 292 246
+ 7201 8
+ 7201 1
+ 5 7203
= 7202 7204
all 7205
spec 34 6392 1717
spec 7206 3296 7207
spec 7200 1963 7208
subst 7184 7186 7029 7197 7209
refl 7180
law 7211
subst 7183 7179 7029 7210 7212
+ 7044 6176
+ 3527 7190
= 7214 7215
spec 7206 64 7207
spec 7216 7172 7217
subst 7178 7180 7030 7213 7218
* 7010 1
+ 1963 7220
+ 6392 7221
+ 7044 7018
= 7223 7190
= 7018 1
+ 64 3296
+ 1963 7226
+ 3527 467
+ 6372 7228
= 7229 1
+ 1963 3296
+ 64 7231
+ 6372 467
+ 3527 7233
= 7234 6176
= 6389 7122
spec 15 1963 1717
spec 7236 3296 7237
refl 7232
law 7239
subst 7235 7231 7172 7238 7240
spec 6391 3296 6399
subst 7230 7232 7173 7241 7242
= 7018 6389
= 7017 1
* 7035 1
* 7037 5
= 7247 1
+ 59 860
+ 69 2860
= 7250 1
+ 64 860
+ 3527 2860
= 7253 6176
refl 7252
law 7255
subst 7254 860 3296 7098 7256
+ 1 2860
= 7250 7258
refl 7249
law 7260
subst 7259 59 64 7126 7261
subst 7251 7252 7226 7257 7262
spec 7144 1 7150
subst 7248 7249 7226 7263 7264
= 7017 64
refl 7220
law 7267
subst 7266 7010 7035 7165 7268
subst 7245 7246 7226 7265 7269
refl 7221
law 7271
subst 7244 7220 7226 7270 7272
subst 7225 7227 7173 7243 7273
refl 7222
law 7275
subst 7224 7221 7173 7274 7276
+ 1 7018
= 7019 7278
+ 2835 7221
refl 7280
law 7281
subst 7279 2835 6392 7092 7282
subst 7027 7222 7174 7277 7283
subst 7027 7174 7030 7219 7284
subst 7027 7030 7031 7171 7285
subst 7021 112 17 7026 7286
subst 7009 7010 126 7016 7287
mp 7005 7006 7288
intro 7289
mp 7002 1717 7290
intro 7291
gen 7292
mp 115 1717 7293
intro 7294
dne 7295
mp 6996 1717 7296
intro 7297
gen 7298
mp 130 1717 7299
intro 7300
dne 7301
intro 7302
intro 7303
gen 7304
gen 7305
gen 7306
gen 7307
mp 157 6992 7308
intro 7309
+ 292 111
+ 7311 1
= 7312 132
imp 7313 83
all 7314
imp 7315 83
+ 466 126
+ 7317 1
= 7318 7311
imp 7319 83
all 7320
imp 7321 83
+ 7311 8
= 7323 132
spec 7320 8 1717
+ 7317 18
= 7326 5495
+ 7011 1
= 7326 7328
= 7326 1
+ 111 292
+ 5 7331
+ 1 7332
+ 7010 112
+ 7011 6214
= 1 7335
= 7335 1
+ 7035 5495
+ 7037 6244
= 7339 1
+ 1 7331
+ 5 7341
spec 6862 1 6863
spec 32 7331 7343
+ 292 5495
+ 5 7345
+ 466 6244
+ 17 7347
= 7348 25
= 7347 1
+ 1 7311
+ 5 7317
= 7352 8
spec 7163 111 7164
refl 7351
law 7355
subst 7353 7311 7331 7354 7356
+ 466 8
+ 5 1154
= 7358 7359
+ 246 8
+ 5 1263
= 7361 7362
all 7363
spec 34 292 1717
spec 7364 1 7365
spec 7360 111 7366
subst 7350 7351 7341 7357 7367
refl 7346
law 7369
subst 7349 7345 7341 7368 7370
+ 7037 1
+ 17 1154
= 7372 7373
+ 134 1
= 7375 6859
all 7376
spec 23 5 1717
spec 7377 292 7378
spec 7374 5495 7379
subst 7340 7346 7342 7371 7380
subst 7340 7342 7333 7344 7381
+ 7035 112
+ 7037 6214
= 7384 7372
refl 7383
law 7386
subst 7385 112 5495 6366 7387
+ 1 6214
= 7335 7389
refl 7334
law 7391
subst 7390 7010 7035 7165 7392
subst 7337 7383 7338 7388 7393
subst 7337 7338 7333 7382 7394
subst 7336 7334 7333 7395 7392
+ 7331 13
+ 126 466
+ 5 17
+ 7398 7399
= 7400 1
+ 1 7035
+ 111 7402
+ 5 7037
+ 126 7404
= 7405 1
+ 111 7035
+ 1 7407
+ 126 7037
+ 5 7409
= 7410 8
+ 126 25
+ 17 127
= 7412 7413
spec 6431 5 6432
spec 7414 292 7415
refl 7408
law 7417
subst 7411 7407 7332 7416 7418
spec 6427 7035 6433
subst 7406 7408 7333 7419 7420
+ 292 13
+ 111 7422
+ 466 7399
+ 126 7424
= 7425 127
= 7424 1
+ 1 7010
+ 5 7011
= 7429 8
refl 7428
law 7431
subst 7430 7010 7035 7165 7432
spec 7360 5 7366
subst 7427 7428 7402 7433 7434
refl 7423
law 7436
subst 7426 7422 7402 7435 7437
+ 7398 1
+ 126 1154
= 7439 7440
+ 7010 1
= 7442 6428
all 7443
spec 23 111 1717
spec 7444 292 7445
spec 7441 13 7446
subst 7401 7423 7403 7438 7447
subst 7401 7403 7333 7421 7448
+ 7331 8
+ 7398 18
= 7451 7439
refl 7450
law 7453
subst 7452 8 13 6838 7454
+ 1 18
= 7326 7456
refl 7323
law 7458
subst 7457 7311 7331 7354 7459
subst 7330 7450 7397 7455 7460
subst 7330 7397 7333 7449 7461
subst 7330 7333 7334 7396 7462
subst 7329 112 17 7026 7463
subst 7327 7010 126 7016 7464
mp 7324 7325 7465
intro 7466
mp 7322 1717 7467
intro 7468
gen 7469
mp 115 1717 7470
intro 7471
dne 7472
mp 7316 1717 7473
intro 7474
gen 7475
mp 130 1717 7476
intro 7477
dne 7478
intro 7479
intro 7480
gen 7481
gen 7482
gen 7483
gen 7484
mp 144 7310 7485
intro 7486
= 6425 17
spec 3091 8 1717
+ 292 18
= 7490 1
= 7490 13
+ 292 17
= 1 7493
refl 6214
law 7495
subst 7494 6214 111 1717 7496
refl 111
law 7498
subst 983 111 6214 7497 7499
+ 1 6244
+ 6214 1
+ 7493 5
= 1 7503
= 7503 1
+ 6244 1
+ 17 292
+ 7507 5
= 7508 1
+ 5 3222
spec 32 126 7343
+ 17 7010
= 7512 25
= 808 3225
spec 15 126 1717
spec 7514 1 7515
refl 6426
law 7517
subst 7513 127 3222 7516 7518
+ 7507 1
+ 17 808
= 7520 7521
spec 7377 126 7378
spec 7522 1 7523
subst 7509 6426 7510 7519 7524
subst 7509 7510 7501 7511 7525
= 7503 13
spec 7514 5 7515
refl 7502
law 7529
subst 7527 6214 6244 7528 7530
subst 7505 7506 7501 7526 7531
subst 7504 7502 7501 7532 7530
+ 126 13
+ 292 7399
= 7535 1
+ 5 7493
= 7537 8
refl 7389
law 7539
subst 7538 6214 6244 7528 7540
all 7360
spec 34 126 1717
spec 7542 1 7543
spec 6430 5 7544
subst 7536 7389 7501 7541 7545
= 7490 808
refl 6425
law 7548
subst 7547 8 13 6838 7549
subst 7491 7534 7501 7546 7550
subst 7491 7501 7502 7533 7551
subst 7492 6214 111 7500 7552
subst 7491 112 17 7026 7553
mp 7488 7489 7554
intro 7555
mp 3093 1717 7556
intro 7557
gen 7558
mp 115 1717 7559
intro 7560
dne 7561
mp 6111 1717 7562
intro 7563
gen 7564
mp 115 1717 7565
intro 7566
dne 7567
intro 7568
intro 7569
gen 7570
gen 7571
gen 7572
mp 125 7487 7573
intro 7574
= 6346 1
spec 105 0 1717
= 6348 1
subst 7578 5 1 1717 6352
mp 7576 7577 7579
intro 7580
intro 7581
gen 7582
gen 7583
mp 110 7575 7584
intro 7585
= 6590 183
spec 99 51 1717
= 1 6
subst 7589 183 514 6608 6787
subst 6594 514 183 7590 6592
mp 7587 7588 7591
intro 7592
gen 7593
mp 102 7586 7594
intro 7595
spec 94 1 1717
spec 3 1 1717
mp 3 7597 7598
intro 7599
gen 7600
mp 97 7596 7601
intro 7602
= 2685 1
spec 89 0 1717
mp 7604 7605 6598
intro 7606
gen 7607
mp 92 7603 7608
intro 7609
spec 84 1 1717
spec 56 1 1717
mp 56 7611 7612
intro 7613
gen 7614
mp 87 7610 7615
intro 7616
+ 111 17
* 7618 5
= 7619 1
* 1 18
* 5 7618
= 7622 1
+ 847 64
+ 1963 3527
= 7625 1
+ 70 64
+ 147 3527
= 7628 947
spec 66 1 1717
spec 65 5 7630
refl 7627
law 7632
subst 7629 64 59 7631 7633
= 7625 6311
spec 65 17 7630
refl 7624
law 7637
subst 7635 847 70 7636 7638
subst 7626 7627 77 7634 7639
* 5 112
+ 1963 59
= 7641 7642
spec 73 17 6320
spec 7643 5 7644
subst 7623 7624 77 7640 7645
* 7618 1
* 1 7618
= 7647 7648
spec 66 18 1717
spec 7649 1 7650
subst 7620 7621 77 7646 7651
gen 7652
gen 7653
gen 7654
mp 81 7617 7655
intro 7656
* 17 6488
+ 69 210
= 7658 7659
imp 72 7660
all 7661
* 5 2685
* 5 0
+ 59 7664
= 7663 7665
ind 72
* 17 6346
= 7668 1
= 69 1
+ 59 0
+ 69 0
= 7672 969
* 17 0
= 1 7674
mul0 5
law 7676
refl 7664
law 7678
subst 7675 7664 0 7677 7679
refl 7671
law 7681
subst 7673 0 7664 7680 7682
= 1 7672
add0 59
law 7685
subst 7684 7671 59 7686 7682
subst 7670 7671 7665 7683 7687
= 7668 70
refl 7663
law 7690
subst 7689 2685 1 6598 7691
subst 7669 59 7665 7688 7692
mp 7666 7667 7693
* 111 6505
= 7695 1
* 17 9
* 111 6503
= 7698 1
+ 68 17
* 111 18
+ 7701 111
= 7702 1
+ 71 17
+ 933 147
+ 7705 111
= 7706 1
+ 70 17
+ 69 7708
+ 147 111
+ 933 7710
= 7711 934
mulS 17 1
law 7713
subst 6130 210 7708 7714 6132
refl 7709
law 7716
subst 7712 7708 210 7715 7717
+ 7705 1
+ 933 947
= 7719 7720
+ 2820 1
+ 896 8
= 7722 7723
all 7724
spec 23 69 1717
spec 7725 70 7726
spec 7721 17 7727
subst 7707 7709 7659 7718 7728
= 7702 5495
refl 7700
law 7731
subst 7730 68 71 1717 7732
subst 7703 7704 7659 7729 7733
mulS 17 8
law 7735
subst 7699 7700 7659 7734 7736
= 7695 1959
refl 7658
law 7739
subst 7738 6488 9 6508 7740
subst 7696 7697 7659 7737 7741
intro 7742
gen 7743
mp 7662 7694 7744
gen 7745
gen 7746
mp 75 7657 7747
intro 7748
= 211 4830
imp 65 7750
all 7751
* 1 0
= 7753 48
ind 65
= 7664 1
* 0 5
= 1 7757
spec 49 1 1717
refl 48
law 7760
subst 7758 48 0 7759 7761
mul0 1
law 7763
subst 7756 0 48 7762 7764
mp 7754 7755 7765
= 6217 1
+ 59 5
+ 69 17
= 7769 1
+ 64 5
* 6 17
= 1 7772
spec 62 1 1717
spec 61 5 7774
refl 4830
law 7776
subst 7773 4830 7771 7775 7777
= 7769 42
refl 7768
law 7780
subst 7779 59 64 1717 7781
subst 7770 7771 4830 7778 7782
mulS 5 1
law 7784
subst 7767 7768 4830 7783 7785
intro 7786
gen 7787
mp 7752 7766 7788
gen 7789
mp 67 7749 7790
intro 7791
* 6 183
+ 211 183
= 7793 7794
imp 61 7795
all 7796
+ 7753 0
= 4988 7798
ind 61
= 4992 1
+ 7664 0
= 1 7802
add0 7753
law 7804
refl 7798
law 7806
subst 7803 7798 7753 7805 7807
= 1 7664
refl 7753
law 7810
subst 7809 7753 0 7764 7811
subst 1847 7753 7798 7808 7812
subst 7801 0 7798 7813 4996
mp 7799 7800 7814
* 158 6
= 7816 1
+ 3127 158
= 7818 1
+ 60 6
+ 69 5
+ 7821 158
= 7822 1
+ 60 5
s 7824
+ 7821 17
s 7826
= 7827 1
+ 7768 1
s 7829
+ 7769 5
s 7831
= 7832 1
+ 7768 183
+ 7769 6
= 7835 6812
= 1 6217
refl 211
law 7838
subst 7837 211 7768 7785 7839
refl 7834
law 7841
subst 7836 7768 211 7840 7842
= 1 7835
addS 7768 1
law 7845
subst 7844 7834 7830 7846 7842
subst 7833 7834 7794 7843 7847
= 7827 183
+ 7821 1
+ 969 5
= 7850 7851
+ 933 5
+ 7853 1
+ 934 5
= 7854 7855
all 7856
spec 29 59 1717
spec 7857 1 7858
spec 7852 5 7859
refl 7825
law 7861
subst 7849 7824 7829 7860 7862
subst 7828 7830 7794 7848 7863
addS 60 5
law 7865
subst 7823 7825 7794 7864 7866
= 7818 6816
subst 7868 58 60 1717 5135
subst 7819 7820 7794 7867 7869
mulS 6 1
law 7871
subst 7817 5133 7794 7870 7872
intro 7873
gen 7874
mp 7797 7815 7875
gen 7876
mp 63 7792 7877
intro 7878
* 51 183
= 7880 183
imp 56 7881
all 7882
* 51 0
= 7884 0
ind 56
mul0 51
law 7887
mp 7885 7886 7888
* 51 6
= 7890 1
+ 55 51
+ 231 51
= 7893 1
+ 55 0
s 7895
+ 231 0
s 7897
= 7898 1
s 55
= 232 183
refl 7900
law 7902
subst 7901 55 1 1717 7903
= 7898 183
add0 55
law 7906
refl 7896
law 7908
subst 7905 7895 55 7907 7909
subst 7899 7900 183 7904 7910
addS 55 0
law 7912
subst 7894 7896 183 7911 7913
mulS 51 1
law 7915
subst 7891 7892 183 7914 7916
intro 7917
gen 7918
mp 7883 7889 7919
mp 57 7879 7920
intro 7921
= 6309 1
+ 7753 1
+ 7664 5
= 7925 1
= 7925 13
refl 7924
law 7928
subst 7927 7753 0 7764 7929
subst 7926 2 1 7598 7930
mulS 1 0
law 7932
subst 7923 7924 1 7931 7933
gen 7934
mp 54 7922 7935
intro 7936
* 0 183
= 7938 0
imp 49 7939
all 7940
* 0 0
= 7942 0
ind 49
mul0 0
law 7945
mp 7943 7944 7946
* 0 6
= 7948 1
+ 48 0
+ 7757 0
= 7951 1
add0 48
law 7953
subst 7952 48 0 1717 7954
mulS 0 1
law 7956
subst 7949 7950 0 7955 7957
intro 7958
gen 7959
mp 7941 7947 7960
mp 50 7937 7961
intro 7962
= 112 25
imp 7964 1949
= 127 8
imp 7966 1953
all 7967
spec 40 17 1717
spec 7968 5 7969
spec 7965 1 7970
= 134 1
= 6899 1
spec 14 5 6591
subst 7973 13 8 7974 1717
subst 7972 42 8 7975 6941
mp 36 7971 7976
intro 7977
gen 7978
gen 7979
gen 7980
mp 47 7963 7981
intro 7982
+ 17 183
= 7984 6488
imp 7985 37
imp 38 7986
all 7987
= 6346 2685
imp 7989 103
ind 38
subst 7578 2685 1 6598 1717
subst 913 6346 1 7992 6830
intro 7993
mp 7990 7991 7994
= 6894 9
inj 25 8
law 7997
+ 111 6
= 7999 1
subst 8000 6488 9 6508 1717
= 1 7999
addS 17 1
law 8003
refl 7984
law 8005
subst 8002 7984 6894 8004 8006
subst 6897 7984 9 8001 8007
mp 7996 7998 8008
mp 36 1717 8009
intro 8010
intro 8011
gen 8012
mp 7988 7995 8013
gen 8014
gen 8015
mp 41 7983 8016
intro 8017
+ 111 18
= 8019 1
+ 7618 5
= 8021 1
+ 7399 1
+ 17 111
+ 8024 1
+ 17 112
= 8025 8026
spec 7377 17 7378
spec 8027 1 8028
= 8021 13
spec 6910 5 6911
refl 19
law 8032
subst 8030 18 7399 8031 8033
subst 8022 8023 31 8029 8034
= 1 8021
+ 7618 1
+ 111 25
= 8037 8038
= 7502 6425
all 8040
spec 23 17 1717
spec 8041 5 8042
spec 8039 1 8043
subst 8036 19 20 8044 8033
subst 8020 19 31 8035 8045
gen 8046
gen 8047
gen 8048
mp 35 8018 8049
intro 8050
+ 17 13
+ 134 17
= 1 8053
spec 8041 1 8042
spec 7376 5 8055
refl 26
law 8057
subst 8054 26 8052 8056 8058
= 8019 112
refl 20
law 8061
subst 8060 8 13 6838 8062
subst 8020 8052 26 8059 8063
subst 8022 20 26 8064 8044
gen 8065
gen 8066
gen 8067
mp 30 8051 8068
intro 8069
+ 18 183
+ 17 6488
= 8071 8072
imp 21 8073
all 8074
+ 8 0
+ 5 2685
= 8076 8077
ind 21
+ 18 0
= 8080 1
= 18 25
= 1 6346
refl 2685
law 8084
subst 8083 2685 1 6598 8085
refl 8
law 8087
subst 8082 1 2685 8086 8088
add0 8
law 8090
subst 8081 8 8077 8089 8091
mp 8078 8079 8092
+ 7618 6
= 8094 1
s 19
s 8021
= 8097 1
s 20
s 8019
= 8100 1
+ 17 9
+ 111 6503
= 8103 112
refl 8102
law 8105
subst 8104 9 6488 6511 8106
= 1 8103
addS 17 8
law 8109
subst 8108 8102 8099 8110 8106
subst 8101 8102 8072 8107 8111
= 8097 183
refl 8096
law 8114
subst 8113 19 20 1717 8115
subst 8098 8099 8072 8112 8116
addS 18 1
law 8118
subst 8095 8096 8072 8117 8119
intro 8120
gen 8121
mp 8075 8093 8122
gen 8123
gen 8124
mp 24 8070 8125
intro 8126
+ 183 5
= 6488 8128
imp 14 8129
all 8130
= 2685 2
ind 14
+ 0 5
= 1 8134
refl 2
law 8136
subst 8135 2 1 7598 8137
subst 7576 1 2 8138 6598
mp 8132 8133 8139
s 13
+ 6 17
= 1 8142
spec 11 1 1717
spec 10 5 8144
refl 8128
law 8146
subst 8143 8128 8141 8145 8147
= 6503 183
refl 9
law 8150
subst 8149 8 13 1717 8151
subst 6504 8141 8128 8148 8152
subst 6824 9 8128 8153 6508
intro 8154
gen 8155
mp 8131 8140 8156
gen 8157
mp 16 8127 8158
intro 8159
+ 6 183
s 6488
= 8161 8162
imp 10 8163
all 8164
+ 183 0
= 8166 6595
ind 10
+ 6 0
= 8169 1
subst 6765 1 2685 8086 6787
add0 183
law 8172
subst 8170 183 6595 8171 8173
mp 8167 8168 8174
+ 158 6
= 8176 1
s 7
s 6825
= 8179 1
s 9
s 6503
= 8182 183
refl 8181
law 8184
subst 8183 9 6488 6511 8185
= 8179 183
refl 8178
law 8188
subst 8187 7 9 1717 8189
subst 8180 8181 8162 8186 8190
addS 6 1
law 8192
subst 8177 8178 8162 8191 8193
intro 8194
gen 8195
mp 8165 8175 8196
gen 8197
mp 12 8160 8198
intro 8199
+ 0 183
= 8201 183
imp 3 8202
all 8203
+ 0 0
= 8205 0
ind 3
add0 0
law 8208
mp 8206 8207 8209
+ 0 6
= 8211 1
s 2
s 8134
= 8214 183
refl 8213
law 8216
subst 8215 2 1 1717 8217
addS 0 1
law 8219
subst 8212 8213 183 8218 8220
intro 8221
gen 8222
mp 8204 8210 8223
mp 4 8200 8224"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 3 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((n0 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((n0 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n1 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → False) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n0))))) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))))))))))))) :=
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
