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
v n10
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n11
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
+ 13 3
= 27 1
imp 28 7
all 29
imp 30 7
v n9
= 32 0
imp 31 33
v n12
* 35 13
= 36 0
imp 37 33
* 1 11
s 39
= 4 40
imp 41 7
all 42
imp 43 7
v n2
* 3 40
+ 46 1
= 45 47
imp 48 7
all 49
imp 50 7
imp 51 7
imp 44 52
imp 53 7
s 45
+ 55 3
v n15
= 56 57
imp 58 7
all 59
imp 60 7
s 11
+ 62 3
v n3
* 55 64
s 65
= 63 66
imp 67 7
all 68
imp 69 7
v n4
* 3 66
+ 72 11
= 71 73
imp 74 7
all 75
imp 76 7
imp 77 7
imp 70 78
imp 79 7
v n16
* 11 81
s 82
+ 83 3
s 55
* 85 64
s 86
= 84 87
imp 88 7
all 89
imp 90 7
* 3 87
+ 92 82
= 71 93
imp 94 7
all 95
imp 96 7
imp 97 7
imp 91 98
imp 99 7
imp 80 100
imp 61 101
all 102
all 103
s 64
+ 105 3
v n13
s 107
* 108 11
s 109
= 106 110
imp 111 7
all 112
imp 113 7
* 3 110
+ 115 64
= 45 116
imp 117 7
all 118
imp 119 7
imp 120 7
imp 114 121
imp 122 7
imp 123 7
imp 104 124
imp 125 7
imp 126 7
imp 54 127
imp 128 7
imp 129 7
all 130
imp 131 7
imp 132 7
all 133
imp 134 7
* 3 11
* 107 35
= 136 137
imp 138 7
imp 135 139
imp 140 7
imp 141 7
all 142
imp 143 7
= 4 13
imp 145 7
all 146
imp 147 7
imp 37 7
* 13 3
= 150 11
imp 151 7
all 152
imp 153 7
imp 154 7
imp 149 155
imp 148 156
imp 157 7
imp 144 158
imp 159 7
imp 160 7
imp 38 161
imp 162 7
imp 163 7
imp 34 164
imp 165 7
imp 166 7
all 167
imp 168 7
imp 26 169
imp 26 7
v n8
= 172 0
imp 171 173
imp 174 7
imp 170 175
imp 176 7
= 56 107
imp 178 7
all 179
imp 180 7
v n14
* 11 182
s 183
+ 184 3
= 185 87
imp 186 7
all 187
imp 188 7
+ 92 183
= 71 190
imp 191 7
all 192
imp 193 7
imp 194 7
imp 189 195
imp 196 7
imp 80 197
imp 181 198
all 199
all 200
s 5
+ 202 3
s 13
* 204 11
s 205
= 203 206
imp 207 7
all 208
imp 209 7
* 3 206
+ 211 5
= 45 212
imp 213 7
all 214
imp 215 7
imp 216 7
imp 210 217
imp 218 7
imp 219 7
imp 201 220
imp 221 7
imp 222 7
imp 54 223
imp 224 7
imp 225 7
all 226
imp 227 7
imp 228 7
all 229
imp 230 7
v n7
= 232 0
v n6
= 234 0
imp 233 235
+ 1 3
= 237 172
imp 238 7
all 239
imp 240 7
= 63 32
imp 242 7
all 243
imp 244 7
* 172 232
+ 246 3
= 247 36
imp 248 7
imp 245 249
imp 250 7
imp 251 7
all 252
imp 253 7
imp 241 254
imp 255 7
imp 236 256
imp 257 7
imp 31 235
= 35 0
imp 260 235
= 56 35
imp 262 7
all 263
imp 264 7
imp 265 101
all 266
all 267
* 202 11
s 269
= 106 270
imp 271 7
all 272
imp 273 7
* 3 270
+ 275 64
= 45 276
imp 277 7
all 278
imp 279 7
imp 280 7
imp 274 281
imp 282 7
imp 283 7
imp 268 284
imp 285 7
imp 286 7
imp 54 287
imp 288 7
imp 289 7
all 290
imp 291 7
imp 292 7
all 293
imp 294 7
= 136 107
imp 296 7
imp 295 297
imp 298 7
imp 299 7
all 300
imp 301 7
imp 260 7
imp 303 155
imp 148 304
imp 305 7
imp 302 306
imp 307 7
imp 308 7
imp 261 309
imp 310 7
imp 311 7
imp 259 312
imp 313 7
imp 314 7
all 315
imp 316 7
imp 26 317
v n5
= 319 0
imp 171 320
imp 321 7
imp 318 322
imp 323 7
= 56 5
imp 325 7
all 326
imp 327 7
imp 328 198
all 329
all 330
s 232
+ 332 3
s 172
* 334 11
s 335
= 333 336
imp 337 7
all 338
imp 339 7
* 3 336
+ 341 232
= 45 342
imp 343 7
all 344
imp 345 7
imp 346 7
imp 340 347
imp 348 7
imp 349 7
imp 331 350
imp 351 7
imp 352 7
imp 54 353
imp 354 7
imp 355 7
all 356
imp 357 7
imp 358 7
all 359
imp 360 7
= 71 0
= 64 0
imp 362 363
= 237 319
imp 365 7
all 366
imp 367 7
= 63 234
imp 369 7
all 370
imp 371 7
* 319 71
+ 373 3
= 374 35
imp 375 7
imp 372 376
imp 377 7
imp 378 7
all 379
imp 380 7
imp 368 381
imp 382 7
imp 364 383
imp 384 7
imp 31 363
= 13 0
imp 387 363
= 56 32
imp 389 7
all 390
imp 391 7
imp 392 101
all 393
all 394
* 332 11
s 396
= 106 397
imp 398 7
all 399
imp 400 7
* 3 397
+ 402 64
= 45 403
imp 404 7
all 405
imp 406 7
imp 407 7
imp 401 408
imp 409 7
imp 410 7
imp 395 411
imp 412 7
imp 413 7
imp 54 414
imp 415 7
imp 416 7
all 417
imp 418 7
imp 419 7
all 420
imp 421 7
= 136 35
imp 423 7
imp 422 424
imp 425 7
imp 426 7
all 427
imp 428 7
imp 387 7
imp 430 155
imp 148 431
imp 432 7
imp 429 433
imp 434 7
imp 435 7
imp 388 436
imp 437 7
imp 438 7
imp 386 439
imp 440 7
imp 441 7
all 442
imp 443 7
imp 26 444
= 45 0
imp 171 446
imp 447 7
imp 445 448
imp 449 7
= 56 232
imp 451 7
all 452
imp 453 7
imp 454 198
all 455
all 456
s 71
+ 458 3
s 319
* 460 11
s 461
= 459 462
imp 463 7
all 464
imp 465 7
* 3 462
+ 467 71
= 45 468
imp 469 7
all 470
imp 471 7
imp 472 7
imp 466 473
imp 474 7
imp 475 7
imp 457 476
imp 477 7
imp 478 7
imp 54 479
imp 480 7
imp 481 7
all 482
imp 483 7
imp 484 7
all 485
imp 486 7
= 11 0
= 3 0
imp 488 489
= 237 45
imp 491 7
all 492
imp 493 7
= 63 64
imp 495 7
all 496
imp 497 7
* 45 11
+ 499 3
= 500 13
imp 501 7
imp 498 502
imp 503 7
imp 504 7
all 505
imp 506 7
imp 494 507
imp 508 7
imp 490 509
imp 510 7
* 64 3
= 234 512
imp 511 513
imp 487 514
imp 450 515
imp 385 516
imp 361 517
imp 324 518
imp 258 519
imp 231 520
imp 177 521
all 522
all 523
all 524
all 525
all 526
all 527
all 528
all 529
all 530
all 531
all 532
all 533"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
s 51
+ 371 1
* 51 5
s 373
= 372 374
imp 375 89
all 376
imp 377 89
* 1 374
+ 379 51
= 17 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
= 184 0
imp 388 89
all 389
imp 390 89
v n6
* 5 392
s 393
+ 394 1
s 183
* 396 127
s 397
= 395 398
imp 399 89
all 400
imp 401 89
* 1 398
+ 403 393
= 142 404
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 322 411
imp 391 412
all 413
all 414
+ 276 1
= 416 374
imp 417 89
all 418
imp 419 89
+ 379 127
= 17 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 420 426
imp 427 89
imp 428 89
imp 415 429
imp 430 89
imp 431 89
imp 387 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 1 51
imp 440 441
all 442
all 443
+ 51 1
= 445 6
imp 446 89
all 447
imp 448 89
all 449
= 294 17
imp 451 89
all 452
imp 453 89
imp 454 89
imp 293 455
imp 456 89
imp 457 89
all 458
imp 459 89
all 460
all 461
imp 331 322
all 463
all 464
all 465
all 466
imp 322 89
all 468
imp 469 89
all 470
all 471
all 472
s 392
= 184 474
imp 475 89
all 476
imp 477 89
v n7
* 5 479
s 480
+ 481 1
= 482 398
imp 483 89
all 484
imp 485 89
+ 403 480
= 142 487
imp 488 89
all 489
imp 490 89
imp 491 89
imp 486 492
imp 493 89
imp 322 494
imp 478 495
all 496
all 497
s 253
* 499 5
s 500
= 416 501
imp 502 89
all 503
imp 504 89
* 1 501
+ 506 127
= 17 507
imp 508 89
all 509
imp 510 89
imp 511 89
imp 505 512
imp 513 89
imp 514 89
imp 498 515
imp 516 89
imp 517 89
imp 387 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 523 89
all 524
imp 525 89
= 184 479
imp 527 89
all 528
imp 529 89
v n8
* 5 531
s 532
+ 533 1
= 534 398
imp 535 89
all 536
imp 537 89
+ 403 532
= 142 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 538 544
imp 545 89
imp 322 546
imp 530 547
all 548
all 549
* 256 5
s 551
= 416 552
imp 553 89
all 554
imp 555 89
* 1 552
+ 557 127
= 17 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 556 563
imp 564 89
imp 565 89
imp 550 566
imp 567 89
imp 568 89
imp 387 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 574 89
all 575
imp 576 89
* 1 127
= 5 578
imp 579 89
imp 577 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 526 585
all 586
all 587
all 588
= 445 17
imp 590 89
all 591
imp 592 89
= 445 5
imp 594 89
all 595
imp 596 89
= 445 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
= 184 392
imp 606 89
all 607
imp 608 89
imp 609 495
all 610
all 611
s 261
= 416 613
imp 614 89
all 615
imp 616 89
* 1 613
+ 618 127
= 17 619
imp 620 89
all 621
imp 622 89
imp 623 89
imp 617 624
imp 625 89
imp 626 89
imp 612 627
imp 628 89
imp 629 89
imp 387 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 638 597
all 639
all 640
imp 597 641
all 642
= 372 127
imp 644 89
all 645
imp 646 89
= 59 142
imp 648 89
all 649
imp 650 89
imp 441 89
= 1 127
imp 652 653
imp 651 654
all 655
imp 656 89
imp 647 657
imp 658 89
= 143 51
imp 660 89
all 661
imp 662 89
= 17 0
imp 663 664
= 142 0
imp 666 664
= 184 531
imp 668 89
all 669
imp 670 89
v n9
* 5 672
s 673
+ 674 1
= 675 398
imp 676 89
all 677
imp 678 89
+ 403 673
= 142 680
imp 681 89
all 682
imp 683 89
imp 684 89
imp 679 685
imp 686 89
imp 322 687
imp 671 688
all 689
all 690
* 474 5
s 692
= 416 693
imp 694 89
all 695
imp 696 89
* 1 693
+ 698 127
= 17 699
imp 700 89
all 701
imp 702 89
imp 703 89
imp 697 704
imp 705 89
imp 706 89
imp 691 707
imp 708 89
imp 709 89
imp 387 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 715 89
all 716
imp 717 89
= 64 255
imp 719 89
imp 718 720
imp 721 89
imp 722 89
all 723
imp 724 89
= 372 142
imp 726 89
all 727
imp 728 89
imp 666 89
* 142 1
= 731 5
imp 732 89
all 733
imp 734 89
imp 735 89
imp 730 736
imp 729 737
imp 738 89
imp 725 739
imp 740 89
imp 741 89
imp 667 742
imp 743 89
imp 744 89
imp 665 745
imp 746 89
imp 747 89
all 748
imp 749 89
imp 659 750
imp 659 89
= 5 0
imp 752 753
imp 754 89
imp 751 755
imp 756 89
imp 757 639
all 758
all 759
all 760
all 761
= 254 552
imp 763 89
all 764
imp 765 89
+ 557 142
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 766 772
imp 773 89
imp 774 89
imp 550 775
imp 776 89
imp 777 89
imp 387 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 577 119
imp 786 787
all 788
all 789
all 790
all 791
+ 255 1
= 793 51
imp 794 89
all 795
imp 796 89
imp 797 664
= 127 0
imp 799 664
v n10
* 5 801
s 802
+ 803 1
= 804 398
imp 805 89
all 806
imp 807 89
+ 403 802
= 142 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 808 814
imp 815 89
imp 322 816
imp 671 817
all 818
all 819
imp 820 707
imp 821 89
imp 822 89
imp 387 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
* 1 17
= 832 142
imp 833 89
imp 831 834
imp 835 89
imp 836 89
all 837
imp 838 89
= 372 255
imp 840 89
all 841
imp 842 89
imp 799 89
* 255 1
= 845 17
imp 846 89
all 847
imp 848 89
imp 849 89
imp 844 850
imp 843 851
imp 852 89
imp 839 853
imp 854 89
imp 855 89
imp 800 856
imp 857 89
imp 858 89
imp 798 859
imp 860 89
imp 530 688
all 862
all 863
imp 864 566
imp 865 89
imp 866 89
imp 387 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
= 64 127
imp 875 876
imp 861 877
all 878
all 879
all 880
all 881
all 882
imp 638 651
imp 757 884
all 885
all 886
all 887
all 888
imp 597 212
all 890
= 416 255
imp 892 89
all 893
imp 894 89
* 142 127
+ 896 17
= 897 255
imp 898 89
imp 895 899
imp 900 89
= 7 255
imp 902 89
all 903
imp 904 89
* 142 5
+ 906 1
= 907 255
imp 908 89
imp 905 909
imp 910 89
= 127 5
= 17 1
imp 913 89
imp 912 914
imp 915 89
imp 911 916
imp 901 917
all 918
all 919
all 920
all 921
all 922
all 923
imp 664 753
= 445 127
imp 926 89
all 927
imp 928 89
= 7 142
imp 930 89
all 931
imp 932 89
* 127 17
+ 934 1
= 935 142
imp 936 89
imp 933 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 929 942
imp 943 89
imp 925 944
imp 945 89
imp 664 206
+ 163 1
= 948 142
imp 949 89
imp 933 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 929 955
imp 956 89
imp 947 957
imp 958 89
imp 959 119
imp 946 960
all 961
all 962
all 963
all 964
= 7 127
imp 966 89
all 967
imp 968 89
+ 69 1
= 970 127
imp 971 89
imp 969 972
imp 973 89
imp 974 946
all 975
all 976
all 977
all 978
= 59 255
imp 980 89
all 981
imp 982 89
= 1 142
imp 652 984
imp 983 985
all 986
imp 987 89
imp 729 988
imp 989 89
imp 797 799
= 255 0
imp 992 799
= 184 672
imp 994 89
all 995
imp 996 89
imp 997 817
all 998
all 999
s 479
* 1001 5
s 1002
= 416 1003
imp 1004 89
all 1005
imp 1006 89
* 1 1003
+ 1008 127
= 17 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1007 1014
imp 1015 89
imp 1016 89
imp 1000 1017
imp 1018 89
imp 1019 89
imp 387 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
= 64 392
imp 1029 89
imp 1028 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 992 89
= 845 5
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1036 1041
imp 843 1042
imp 1043 89
imp 1035 1044
imp 1045 89
imp 1046 89
imp 993 1047
imp 1048 89
imp 1049 89
imp 991 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 990 1055
imp 990 89
imp 1057 664
imp 1058 89
imp 1056 1059
imp 1060 89
imp 753 206
= 970 255
imp 1063 89
imp 969 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 593 1069
imp 1070 89
imp 1062 1071
imp 1072 89
imp 1073 648
imp 786 1074
imp 1061 1075
all 1076
all 1077
all 1078
all 1079
all 1080
* 5 255
s 1082
+ 1083 1
= 1084 398
imp 1085 89
all 1086
imp 1087 89
+ 403 1082
= 142 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1088 1094
imp 1095 89
imp 322 1096
imp 391 1097
all 1098
all 1099
imp 387 89
imp 1100 1101
imp 1102 89
imp 1103 89
imp 387 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
all 1112
* 127 1
= 1114 17
imp 1115 89
all 1116
imp 1117 89
= 1114 69
imp 1119 89
all 1120
imp 1121 89
imp 1118 1122
all 1123
all 1124
all 1125
imp 188 123
all 1127
all 1128
= 25 69
imp 1130 89
all 1131
imp 1132 89
imp 597 1133
all 1134
all 1135
= 8 127
imp 1137 89
all 1138
imp 1139 89
= 59 17
imp 1141 89
all 1142
imp 1143 89
imp 1140 1144
imp 597 1145
all 1146
imp 136 89
imp 1147 1148
imp 1149 89
imp 1150 89
imp 597 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
all 1156
all 1157
* 5 5
* 5 1159
s 1160
= 58 1161
imp 1162 89
all 1163
imp 1164 89
imp 597 1165
all 1166
* 934 59
* 163 70
= 1168 1169
all 1170
all 1171
all 1172
all 1173
= 445 142
imp 1175 89
all 1176
imp 1177 89
= 8 142
imp 1179 89
all 1180
imp 1181 89
imp 1182 983
imp 597 1183
all 1184
= 25 127
imp 1186 89
all 1187
imp 1188 89
* 183 255
s 1190
* 1191 5
* 276 255
s 1193
* 1194 1
s 1195
= 1192 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 249 1203
imp 1189 1204
imp 1185 1205
imp 1178 1206
all 1207
all 1208
all 1209
all 1210
s 70
* 5 1212
+ 1213 1
* 17 1214
s 1215
s 69
* 1217 1212
= 1216 1218
all 1219
all 1220
all 1221
= 59 127
imp 1223 89
all 1224
imp 1225 89
imp 219 1226
imp 597 1227
all 1228
* 6 142
s 1230
* 1231 1
* 338 17
s 1233
= 1232 1234
imp 1235 89
all 1236
imp 1237 89
imp 969 1238
all 1239
imp 1240 89
all 1241
imp 1242 89
imp 1229 1243
imp 593 1244
all 1245
all 1246
s 281
+ 934 5
* 1248 1249
+ 17 1250
* 1 1249
+ 1252 17
* 1253 276
+ 1254 5
= 1251 1255
all 1256
all 1257
all 1258
all 1259
* 338 1
= 1261 5
imp 1262 89
all 1263
imp 1264 89
+ 255 5
= 1266 344
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 342 1271
imp 1272 89
imp 1265 1273
imp 351 1274
all 1275
all 1276
all 1277
all 1278
all 1279
imp 1140 651
imp 597 1281
all 1282
= 5 344
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 342 1288
imp 1289 89
= 184 255
imp 1291 89
all 1292
imp 1293 89
* 183 392
s 1295
= 7 1296
imp 1297 89
all 1298
imp 1299 89
* 1 1296
+ 1301 5
= 479 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1300 1307
imp 1308 89
= 127 1302
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1300 1314
imp 1315 89
imp 1309 1316
imp 1294 1317
all 1318
all 1319
imp 1320 89
imp 1290 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1140 1326
imp 1283 1327
imp 929 1328
all 1329
all 1330
all 1331
all 1332
imp 322 1182
all 1334
all 1335
all 1336
all 1337
= 143 5
imp 1339 89
all 1340
imp 1341 89
* 183 142
s 1343
= 7 1344
imp 1345 89
all 1346
imp 1347 89
* 1 1344
+ 1349 5
= 127 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1348 1355
imp 1356 89
imp 1309 1357
imp 1294 1358
all 1359
all 1360
imp 1361 89
all 1362
imp 1363 89
imp 1342 1364
imp 1147 1365
imp 597 1366
all 1367
all 1368
all 1369
all 1370
* 183 479
s 1372
= 7 1373
imp 1374 89
all 1375
imp 1376 89
* 1 1373
+ 1378 5
= 531 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1377 1384
imp 1385 89
imp 1386 322
imp 609 1387
all 1388
all 1389
imp 1390 89
imp 626 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
all 1399
all 1400
all 1401
all 1402
* 183 531
s 1404
= 7 1405
imp 1406 89
all 1407
imp 1408 89
* 1 1405
+ 1410 5
= 672 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1409 1416
imp 1417 89
imp 1418 1309
imp 1294 1419
all 1420
all 1421
= 184 127
imp 1423 89
all 1424
imp 1425 89
= 255 1350
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1348 1431
imp 1432 89
imp 1433 1309
imp 1426 1434
imp 1422 1435
all 1436
all 1437
all 1438
all 1439
all 1440
all 1441
all 1442
* 127 255
s 1444
+ 1445 1
= 1446 501
imp 1447 89
all 1448
imp 1449 89
+ 506 1444
= 17 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1450 1456
imp 1457 89
imp 1458 89
imp 498 1459
imp 1460 89
imp 1461 89
imp 387 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 638 1470
all 1471
all 1472
all 1473
imp 638 89
all 1475
imp 1476 89
all 1477
all 1478
= 70 5
imp 1480 89
all 1481
imp 1482 89
= 1114 5
imp 1484 89
all 1485
imp 1486 89
imp 1483 1487
imp 1118 1488
all 1489
all 1490
all 1491
imp 609 688
all 1493
all 1494
imp 1495 627
imp 1496 89
imp 1497 89
imp 387 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
+ 531 392
= 184 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 688
all 1512
all 1513
* 255 127
s 1515
+ 1516 1
+ 392 142
s 1518
* 1519 5
s 1520
= 1517 1521
imp 1522 89
all 1523
imp 1524 89
* 1 1521
+ 1526 1515
= 17 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1525 1532
imp 1533 89
imp 1534 89
imp 1514 1535
imp 1536 89
imp 1537 89
imp 387 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1506 1546
all 1547
all 1548
imp 638 1549
all 1550
all 1551
all 1552
= 254 693
imp 1554 89
all 1555
imp 1556 89
+ 698 142
= 17 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1557 1563
imp 1564 89
imp 1565 89
imp 691 1566
imp 1567 89
imp 1568 89
imp 387 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 875 1483
imp 1577 1578
imp 147 1579
all 1580
all 1581
all 1582
all 1583
all 1584
imp 664 89
* 934 1
= 1587 163
imp 1588 89
all 1589
imp 1590 89
imp 1591 1483
imp 1586 1592
all 1593
all 1594
all 1595
imp 530 817
all 1597
all 1598
imp 1599 566
imp 1600 89
imp 1601 89
imp 387 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 876
all 1611
imp 1028 651
all 1613
= 143 17
imp 1615 89
all 1616
imp 1617 89
imp 1614 1618
imp 1618 1614
imp 1620 89
imp 1619 1621
imp 1622 89
imp 1041 1623
imp 1612 1624
imp 1586 1625
imp 843 1626
all 1627
all 1628
all 1629
all 1630
all 1631
imp 663 753
imp 876 89
imp 875 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1586 736
imp 729 1640
imp 1641 89
imp 1639 1642
imp 1643 89
imp 1644 89
imp 925 1645
imp 1646 89
imp 1647 89
imp 1633 1648
imp 1649 89
all 877
imp 1650 1651
all 1652
all 1653
all 1654
all 1655
imp 1650 1641
all 1657
all 1658
all 1659
all 1660
imp 875 651
all 1662
imp 1650 1663
all 1664
all 1665
all 1666
all 1667
= 128 51
imp 1669 89
all 1670
imp 1671 89
imp 1672 753
= 0 0
imp 1674 753
= 64 0
imp 1676 89
imp 577 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1674 89
imp 1487 89
imp 1683 1684
imp 647 1685
imp 1686 89
imp 1682 1687
imp 1688 89
imp 1689 89
imp 1675 1690
imp 1691 89
imp 1692 89
imp 1673 1693
imp 1694 89
imp 1695 753
all 1696
all 1697
all 1698
imp 1650 1633
all 1700
all 1701
all 1702
all 1703
+ 392 1
= 1705 51
imp 1706 89
all 1707
imp 1708 89
imp 1709 799
imp 666 799
v n11
* 5 1712
s 1713
+ 1714 1
= 1715 398
imp 1716 89
all 1717
imp 1718 89
+ 403 1713
= 142 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1719 1725
imp 1726 89
imp 322 1727
imp 997 1728
all 1729
all 1730
imp 1731 1017
imp 1732 89
imp 1733 89
imp 387 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
= 578 255
imp 1743 89
imp 1742 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
= 372 392
imp 1750 89
all 1751
imp 1752 89
* 392 1
= 1754 127
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 730 1759
imp 1753 1760
imp 1761 89
imp 1749 1762
imp 1763 89
imp 1764 89
imp 1711 1765
imp 1766 89
imp 1767 89
imp 1710 1768
imp 1769 89
imp 1709 753
imp 666 753
imp 530 1728
all 1773
all 1774
imp 1775 566
imp 1776 89
imp 1777 89
imp 387 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 720
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
= 1754 5
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 730 1796
imp 1753 1797
imp 1798 89
imp 1791 1799
imp 1800 89
imp 1801 89
imp 1772 1802
imp 1803 89
imp 1804 89
imp 1771 1805
imp 1806 89
imp 1807 912
imp 1770 1808
all 1809
all 1810
all 1811
all 1812
all 1813
all 1814
imp 1807 89
all 1816
imp 1817 89
= 1 17
imp 1818 1819
all 1820
imp 1650 1821
all 1822
all 1823
all 1824
all 1825
imp 231 89
all 1827
imp 1828 89
imp 1829 206
all 1830
imp 1144 1144
imp 102 1832
all 1833
imp 1834 89
imp 92 1835
imp 1836 89
imp 1837 89
imp 102 1838
imp 1839 89
all 1840
imp 974 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 597 1847
all 1848
all 1849
imp 664 653
+ 1114 5
= 1852 142
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 969 1857
imp 1858 89
imp 929 1859
imp 1860 89
imp 1851 1861
imp 1862 89
imp 974 1863
all 1864
all 1865
all 1866
all 1867
imp 753 1819
+ 70 5
= 1870 127
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 249 1875
imp 1876 89
imp 593 1877
imp 1878 89
imp 1869 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
all 1884
all 1885
imp 1226 1144
imp 651 1887
all 1888
imp 1889 89
imp 1144 1890
imp 1891 89
imp 1892 89
imp 1226 1893
imp 1894 89
imp 651 1144
imp 1226 1896
all 1897
imp 1898 89
imp 1226 1899
imp 1900 89
imp 1901 89
imp 1144 1902
imp 1903 89
imp 1895 1904
all 1905
all 1906
all 1907
= 1114 18
imp 1909 89
all 1910
imp 1911 89
imp 1912 1487
imp 1118 1913
all 1914
all 1915
all 1916
imp 1912 1118
imp 1487 1918
all 1919
all 1920
all 1921
+ 17 163
+ 0 1114
= 1923 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 1483
all 1932
all 1933
* 255 5
+ 142 1935
+ 127 845
= 1936 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
+ 127 1935
+ 17 845
= 1945 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
= 1936 1946
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1953 1960
imp 1944 1961
all 1962
all 1963
all 1964
all 1965
+ 127 906
+ 17 731
= 1967 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
+ 17 906
+ 127 731
= 1976 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1975 1984
all 1985
all 1986
all 1987
= 731 127
imp 1989 89
all 1990
imp 1991 89
imp 1975 1953
imp 1992 1993
all 1994
all 1995
all 1996
all 1997
imp 1483 1931
all 1999
all 2000
imp 983 1144
imp 651 2002
all 2003
imp 2004 89
imp 651 2005
imp 2006 89
imp 2007 89
imp 1226 2008
imp 2009 89
imp 1226 2002
all 2011
imp 2012 89
imp 651 2013
imp 2014 89
imp 2015 89
imp 1144 2016
imp 2017 89
imp 2010 2018
imp 1944 2019
all 2020
all 2021
all 2022
all 2023
imp 593 1844
imp 2025 89
imp 1062 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
all 2031
all 2032
imp 1863 974
imp 946 2034
imp 929 2035
all 2036
all 2037
all 2038
all 2039
imp 1863 971
imp 946 2041
all 2042
all 2043
all 2044
all 2045
+ 142 1114
= 1923 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 1881 2054
all 2055
all 2056
all 2057
= 5 17
imp 799 2059
= 184 142
imp 2061 89
all 2062
imp 2063 89
+ 731 17
= 2065 127
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2064 2070
imp 2071 89
imp 1178 2072
imp 2073 89
imp 2060 2074
imp 2075 89
imp 983 1896
all 2077
imp 2078 89
imp 1226 2079
imp 2080 89
imp 2081 89
imp 651 2082
imp 2083 89
imp 2018 2084
imp 2076 2085
all 2086
all 2087
all 2088
all 2089
imp 1895 89
all 2091
imp 2092 89
imp 1189 2093
all 2094
all 2095
all 2096
all 2093
all 2098
imp 1483 1591
all 2100
all 2101
all 2102
= 1114 255
imp 2104 89
all 2105
imp 2106 89
= 1114 142
imp 2108 89
all 2109
imp 2110 89
= 59 392
imp 2112 89
all 2113
imp 2114 89
imp 983 651
imp 2115 2116
all 2117
imp 2118 89
imp 2111 2119
imp 2120 89
imp 2121 89
imp 2107 2122
imp 2123 89
* 17 255
= 59 2125
imp 2126 89
all 2127
imp 2128 89
* 17 142
= 59 2130
imp 2131 89
all 2132
imp 2133 89
* 17 127
= 59 2135
imp 2136 89
all 2137
imp 2138 89
imp 2134 2139
imp 2129 2140
imp 2124 2141
all 2142
all 2143
all 2144
all 2145
all 2146
imp 119 1483
all 2148
all 2149
imp 1144 441
imp 1226 2151
all 2152
= 55 17
imp 2154 89
all 2155
imp 2156 89
= 59 51
imp 2158 89
all 2159
imp 2160 89
imp 1144 2161
imp 1226 2162
all 2163
imp 2164 89
imp 97 2165
imp 2166 89
imp 2167 89
imp 2157 2168
imp 2169 89
imp 2153 2170
all 2171
all 2172
imp 1226 441
imp 1144 2174
all 2175
= 59 934
imp 2177 89
all 2178
imp 2179 89
imp 2180 1226
imp 1226 2180
imp 2182 89
imp 2181 2183
imp 2184 89
imp 2176 2185
all 2186
all 2187
all 2188
imp 651 441
imp 1144 2190
all 2191
imp 2180 1144
imp 1144 2180
imp 2194 89
imp 2193 2195
imp 2196 89
imp 2192 2197
all 2198
all 2199
all 2200
imp 1118 89
imp 1122 89
imp 1684 2203
imp 2202 2204
imp 659 2205
all 2206
all 2207
all 2208
= 372 479
imp 2210 89
all 2211
imp 2212 89
= 59 531
imp 2214 89
all 2215
imp 2216 89
= 1 479
imp 652 2218
imp 2217 2219
all 2220
imp 2221 89
imp 2213 2222
imp 2223 89
+ 479 1
= 2225 51
imp 2226 89
all 2227
imp 2228 89
imp 2229 799
v n12
* 5 2231
s 2232
+ 2233 1
= 2234 398
imp 2235 89
all 2236
imp 2237 89
+ 403 2232
= 142 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2238 2244
imp 2245 89
imp 322 2246
imp 997 2247
all 2248
all 2249
imp 2250 1017
imp 2251 89
imp 2252 89
imp 387 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
= 832 392
imp 2262 89
imp 2261 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
* 479 1
= 2269 17
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 1036 2274
imp 2213 2275
imp 2276 89
imp 2268 2277
imp 2278 89
imp 2279 89
imp 993 2280
imp 2281 89
imp 2282 89
imp 2230 2283
imp 2284 89
imp 2229 664
imp 671 2247
all 2287
all 2288
imp 2289 707
imp 2290 89
imp 2291 89
imp 387 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 720
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
= 2269 5
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 730 2310
imp 2213 2311
imp 2312 89
imp 2305 2313
imp 2314 89
imp 2315 89
imp 667 2316
imp 2317 89
imp 2318 89
imp 2286 2319
imp 2320 89
+ 127 17
= 2322 0
imp 2229 2323
* 255 142
= 2325 0
imp 2326 2323
+ 672 531
= 184 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 2247
all 2333
all 2334
+ 479 392
s 2336
* 2337 5
s 2338
= 416 2339
imp 2340 89
all 2341
imp 2342 89
* 1 2339
+ 2344 127
= 17 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2343 2350
imp 2351 89
imp 2352 89
imp 2335 2353
imp 2354 89
imp 2355 89
imp 387 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
* 1 69
* 392 255
= 2365 2366
imp 2367 89
imp 2364 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2326 89
= 2269 69
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2374 2379
imp 2213 2380
imp 2381 89
imp 2373 2382
imp 2383 89
imp 2384 89
imp 2327 2385
imp 2386 89
imp 2387 89
imp 2324 2388
imp 2389 89
imp 2321 2390
imp 2285 2391
imp 730 2392
imp 1036 2393
imp 2224 2394
all 2395
all 2396
all 2397
all 2398
all 2399
all 2400
all 2401
imp 753 89
imp 2326 799
= 64 2366
imp 2405 89
imp 2261 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2374 2310
imp 2213 2412
imp 2413 89
imp 2411 2414
imp 2415 89
imp 2416 89
imp 2404 2417
imp 2418 89
imp 2419 89
imp 2230 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 992 664
imp 2300 1030
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 1036 2310
imp 2213 2432
imp 2433 89
imp 2431 2434
imp 2435 89
imp 2436 89
imp 2426 2437
imp 2438 89
imp 2439 89
imp 2286 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2229 753
imp 530 2247
all 2447
all 2448
imp 2449 566
imp 2450 89
imp 2451 89
imp 387 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 720
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 2313
imp 2466 89
imp 2467 89
imp 1772 2468
imp 2469 89
imp 2470 89
imp 2446 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
= 17 8
imp 2476 2477
imp 2445 2478
imp 2425 2479
all 2480
all 2481
all 2482
imp 207 2483
imp 2403 2484
imp 659 2485
all 2486
all 2487
all 2488
= 59 479
imp 2490 89
all 2491
imp 2492 89
= 1 392
imp 652 2494
imp 2493 2495
all 2496
imp 2497 89
imp 1753 2498
imp 2499 89
imp 2500 2425
imp 2500 89
imp 2502 664
imp 2503 89
imp 2501 2504
imp 2505 89
imp 2500 2445
imp 2502 753
imp 2508 89
imp 2507 2509
imp 2510 89
imp 2500 2476
imp 2502 206
imp 2513 89
imp 2512 2514
imp 2515 89
imp 2516 2477
imp 2511 2517
imp 2506 2518
all 2519
all 2520
all 2521
imp 207 2522
imp 2403 2523
all 2524
all 2525
all 2526
imp 1073 206
imp 786 2528
imp 1061 2529
imp 666 2530
all 2531
all 2532
all 2533
all 2534
all 2535
= 1712 0
imp 2537 89
= 392 1114
hyp
= 801 0
imp 2541 89
= 531 208
imp 2543 89
all 2544
= 479 0
imp 2546 89
spec 213 479 2540
= 0 479
= 445 531
imp 2550 89
all 2551
imp 2552 89
= 0 1
imp 2554 89
imp 597 2555
spec 204 0 2540
spec 2556 479 2557
v n13
= 184 2559
imp 2560 89
all 2561
imp 2562 89
v n14
* 5 2564
s 2565
+ 2566 1
= 2567 398
imp 2568 89
all 2569
imp 2570 89
+ 403 2565
= 142 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2571 2577
imp 2578 89
imp 322 2579
imp 2563 2580
all 2581
all 2582
s 801
+ 2584 1
s 1712
* 2586 5
s 2587
= 2585 2588
imp 2589 89
all 2590
imp 2591 89
* 1 2588
+ 2593 801
= 17 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2592 2599
imp 2600 89
imp 2601 89
imp 2583 2602
imp 2603 89
imp 2604 89
imp 387 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
= 372 801
imp 2614 89
all 2615
imp 2616 89
= 59 1712
imp 2618 89
all 2619
imp 2620 89
= 1 801
imp 652 2622
imp 2621 2623
all 2624
imp 2625 89
imp 2617 2626
imp 2627 89
+ 1712 1
= 2629 51
imp 2630 89
all 2631
imp 2632 89
= 672 0
imp 2633 2634
* 2231 1712
= 2636 0
imp 2637 2634
v n15
= 184 2639
imp 2640 89
all 2641
imp 2642 89
v n16
* 5 2644
s 2645
+ 2646 1
= 2647 398
imp 2648 89
all 2649
imp 2650 89
+ 403 2645
= 142 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2651 2657
imp 2658 89
imp 322 2659
imp 2643 2660
all 2661
all 2662
s 2559
* 2664 5
s 2665
= 416 2666
imp 2667 89
all 2668
imp 2669 89
* 1 2666
+ 2671 127
= 17 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2670 2677
imp 2678 89
imp 2679 89
imp 2663 2680
imp 2681 89
imp 2682 89
imp 387 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
* 2559 2231
= 64 2692
imp 2693 89
imp 2691 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
= 372 1712
imp 2700 89
all 2701
imp 2702 89
imp 2637 89
* 1712 1
= 2705 5
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2704 2710
imp 2703 2711
imp 2712 89
imp 2699 2713
imp 2714 89
imp 2715 89
imp 2638 2716
imp 2717 89
imp 2718 89
imp 2635 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2628 2724
imp 2628 89
= 531 0
imp 2726 2727
imp 2728 89
imp 2725 2729
imp 2730 89
= 59 2231
imp 2732 89
all 2733
imp 2734 89
= 1 1712
imp 652 2736
imp 2735 2737
all 2738
imp 2739 89
imp 2703 2740
imp 2741 89
+ 2231 1
= 2743 51
imp 2744 89
all 2745
imp 2746 89
imp 2747 2541
= 2692 0
imp 2749 2541
= 184 2644
imp 2751 89
all 2752
imp 2753 89
v n17
* 5 2755
s 2756
+ 2757 1
= 2758 398
imp 2759 89
all 2760
imp 2761 89
+ 403 2756
= 142 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2762 2768
imp 2769 89
imp 322 2770
imp 2754 2771
all 2772
all 2773
s 2564
* 2775 5
s 2776
= 416 2777
imp 2778 89
all 2779
imp 2780 89
* 1 2777
+ 2782 127
= 17 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2781 2788
imp 2789 89
imp 2790 89
imp 2774 2791
imp 2792 89
imp 2793 89
imp 387 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
* 2564 2559
= 64 2803
imp 2804 89
imp 2802 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
= 372 2231
imp 2811 89
all 2812
imp 2813 89
imp 2749 89
* 2231 1
= 2816 5
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2815 2821
imp 2814 2822
imp 2823 89
imp 2810 2824
imp 2825 89
imp 2826 89
imp 2750 2827
imp 2828 89
imp 2829 89
imp 2748 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2742 2835
imp 2742 89
imp 2837 2634
imp 2838 89
imp 2836 2839
imp 2840 89
= 184 2564
imp 2842 89
all 2843
imp 2844 89
* 5 2639
s 2846
+ 2847 1
= 2848 398
imp 2849 89
all 2850
imp 2851 89
+ 403 2846
= 142 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2852 2858
imp 2859 89
imp 322 2860
imp 2845 2861
all 2862
all 2863
s 2231
* 2865 5
s 2866
= 416 2867
imp 2868 89
all 2869
imp 2870 89
* 1 2867
+ 2872 127
= 17 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2871 2878
imp 2879 89
imp 2880 89
imp 2864 2881
imp 2882 89
imp 2883 89
imp 387 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 597
imp 2841 2893
= 59 2559
imp 2895 89
all 2896
imp 2897 89
= 1 2231
imp 652 2899
imp 2898 2900
all 2901
imp 2902 89
imp 2814 2903
imp 2904 89
+ 2559 1
= 2906 51
imp 2907 89
all 2908
imp 2909 89
imp 2910 664
= 2803 0
imp 2912 664
v n18
* 5 2914
s 2915
+ 2916 1
= 2917 398
imp 2918 89
all 2919
imp 2920 89
+ 403 2915
= 142 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2921 2927
imp 2928 89
imp 322 2929
imp 671 2930
all 2931
all 2932
imp 2933 707
imp 2934 89
imp 2935 89
imp 387 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
* 2639 2564
= 64 2945
imp 2946 89
imp 2944 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
= 372 2559
imp 2953 89
all 2954
imp 2955 89
imp 2912 89
* 2559 1
= 2958 5
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2957 2963
imp 2956 2964
imp 2965 89
imp 2952 2966
imp 2967 89
imp 2968 89
imp 2913 2969
imp 2970 89
imp 2971 89
imp 2911 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2905 2977
imp 2905 89
imp 2979 753
imp 2980 89
imp 2978 2981
imp 2982 89
imp 609 2660
all 2984
all 2985
imp 2986 627
imp 2987 89
imp 2988 89
imp 387 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 597
imp 2983 2998
all 2999
= 2945 0
imp 3001 664
* 2644 2639
= 64 3003
imp 3004 89
imp 718 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3001 89
imp 3011 736
imp 729 3012
imp 3013 89
imp 3010 3014
imp 3015 89
imp 3016 89
imp 3002 3017
imp 3018 89
imp 3019 89
imp 665 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 659 3025
imp 3026 755
imp 3027 89
imp 3028 639
all 3029
all 3030
* 1712 801
spec 761 3032 2540
spec 3031 672 3033
spec 3000 531 3034
spec 2894 479 3035
mp 2731 3036 2540
mp 2613 3037 2540
mp 2553 2558 3038
= 1 531
refl 479
law 3041
subst 3040 479 0 2540 3042
mp 2549 3039 3043
intro 3044
mp 2547 2548 3045
= 479 906
* 479 208
* 906 208
= 3048 3049
* 531 208
* 255 17
* 3052 208
= 3051 3053
= 531 3052
imp 3054 3055
* 672 208
= 3057 236
= 672 5
imp 3058 3059
all 3060
spec 244 479 2540
spec 3061 906 3062
spec 3056 1 3063
* 531 1
* 3052 1
= 3065 3066
* 531 672
= 3068 1
* 531 479
* 906 531
* 672 531
= 3072 1
= 2692 1
* 2325 69
* 2366 934
= 3076 1
* 3052 906
* 392 127
* 3079 3052
= 3080 1
* 531 906
* 672 3052
= 3083 1
* 142 531
* 5 3085
* 3052 672
= 1 3087
= 3087 1
* 5 142
* 3090 531
* 2125 1
* 17 845
= 3092 3093
* 163 1
* 127 59
= 3095 3096
all 3097
spec 86 5 2540
spec 3098 142 3099
spec 3094 531 3100
* 1 672
= 3087 3102
* 1 255
= 845 3104
spec 66 142 2540
spec 3105 5 3106
refl 3071
law 3108
subst 3103 906 3090 3107 3109
subst 3089 3091 3086 3101 3110
subst 3088 3071 3086 3111 3109
* 531 3090
* 672 2125
= 3114 1
* 531 142
* 5 3116
* 672 255
* 17 3118
= 3119 70
* 672 1
= 3121 3102
spec 66 531 2540
spec 3122 142 3123
refl 3117
law 3125
subst 3120 3116 3085 3124 3126
* 532 142
* 17 672
* 3129 1
* 17 3121
= 3130 3131
spec 3098 531 3099
spec 3132 142 3133
* 531 5
* 3135 142
* 672 17
* 3137 255
= 3138 3104
spec 3122 5 3123
refl 3136
law 3141
subst 3139 3135 532 3140 3142
= 1 3138
* 3137 1
* 672 70
= 3145 3146
* 801 5
* 3148 1
* 801 59
= 3149 3150
all 3151
spec 86 531 2540
spec 3152 5 3153
spec 3147 142 3154
subst 3144 3136 3113 3155 3142
subst 3115 3136 3128 3143 3156
subst 3115 3128 3117 3134 3157
subst 3115 3117 3086 3127 3158
= 3083 3121
refl 3082
law 3161
subst 3160 906 3090 3107 3162
subst 3084 3113 3086 3159 3163
subst 3084 3086 3071 3112 3164
* 1 3052
= 3080 3166
= 1 672
+ 1712 531
= 184 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 2861
all 3174
all 3175
* 531 255
s 3177
+ 3178 1
+ 672 392
s 3180
* 3181 5
s 3182
= 3179 3183
imp 3184 89
all 3185
imp 3186 89
* 1 3183
+ 3188 3177
= 17 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3187 3194
imp 3195 89
imp 3196 89
imp 3176 3197
imp 3198 89
imp 3199 89
imp 387 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
+ 2586 1
= 3209 3183
imp 3210 89
all 3211
imp 3212 89
+ 3188 1712
= 17 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3213 3219
imp 3220 89
imp 3221 89
imp 3176 3222
imp 3223 89
imp 3224 89
imp 387 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
+ 2231 672
= 184 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 2660
all 3239
all 3240
+ 2865 1
+ 801 479
s 3243
* 3244 5
s 3245
= 3242 3246
imp 3247 89
all 3248
imp 3249 89
* 1 3246
+ 3251 2231
= 17 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3250 3257
imp 3258 89
imp 3259 89
imp 3241 3260
imp 3261 89
imp 3262 89
imp 387 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
= 416 3246
imp 3272 89
all 3273
imp 3274 89
+ 3251 127
= 17 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3275 3281
imp 3282 89
imp 3283 89
imp 3241 3284
imp 3285 89
imp 3286 89
imp 387 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
= 672 1
imp 3295 3296
imp 3271 3297
+ 2559 801
= 184 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 2771
all 3304
all 3305
s 3169
* 3307 5
s 3308
= 254 3309
imp 3310 89
all 3311
imp 3312 89
* 1 3309
+ 3314 142
= 17 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3313 3320
imp 3321 89
imp 3322 89
imp 3306 3323
imp 3324 89
imp 3325 89
imp 387 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
= 416 3309
imp 3335 89
all 3336
imp 3337 89
+ 3314 127
= 17 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3338 3344
imp 3345 89
imp 3346 89
imp 3306 3347
imp 3348 89
imp 3349 89
imp 387 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 119
imp 3334 3359
all 3360
imp 530 2930
all 3362
all 3363
imp 3364 775
imp 3365 89
imp 3366 89
imp 387 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3364 566
imp 3376 89
imp 3377 89
imp 387 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 119
imp 3375 3387
all 3388
all 3389
+ 392 127
spec 791 801 2540
spec 3390 3391 3392
spec 3361 531 3393
spec 3298 3052 3394
imp 1294 2660
all 3396
all 3397
* 276 5
s 3399
= 3242 3400
imp 3401 89
all 3402
imp 3403 89
* 1 3400
+ 3405 2231
= 17 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3404 3411
imp 3412 89
imp 3413 89
imp 3398 3414
imp 3415 89
imp 3416 89
imp 387 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 2747 666
= 2231 0
imp 3427 666
= 184 801
imp 3429 89
all 3430
imp 3431 89
imp 3432 2771
all 3433
all 3434
s 531
* 3436 5
s 3437
= 416 3438
imp 3439 89
all 3440
imp 3441 89
* 1 3438
+ 3443 127
= 17 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 3442 3449
imp 3450 89
imp 3451 89
imp 3435 3452
imp 3453 89
imp 3454 89
imp 387 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
= 64 2559
imp 3464 89
imp 3463 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3427 89
imp 3471 2821
imp 2814 3472
imp 3473 89
imp 3470 3474
imp 3475 89
imp 3476 89
imp 3428 3477
imp 3478 89
imp 3479 89
imp 3426 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 2742 3485
imp 2837 799
imp 3487 89
imp 3486 3488
imp 3489 89
imp 2747 2546
= 2559 0
imp 3492 2546
imp 2563 2771
all 3494
all 3495
= 416 2588
imp 3497 89
all 3498
imp 3499 89
+ 2593 127
= 17 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3500 3506
imp 3507 89
imp 3508 89
imp 3496 3509
imp 3510 89
imp 3511 89
imp 387 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
= 64 2564
imp 3521 89
imp 3520 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3492 89
imp 3528 2821
imp 2814 3529
imp 3530 89
imp 3527 3531
imp 3532 89
imp 3533 89
imp 3493 3534
imp 3535 89
imp 3536 89
imp 3491 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 2742 3542
= 392 0
imp 2837 3544
imp 3545 89
imp 3543 3546
imp 3547 89
imp 2910 2537
imp 2912 2537
= 184 2755
imp 3551 89
all 3552
imp 3553 89
imp 3554 2930
all 3555
all 3556
s 2639
* 3558 5
s 3559
= 416 3560
imp 3561 89
all 3562
imp 3563 89
* 1 3560
+ 3565 127
= 17 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 3564 3571
imp 3572 89
imp 3573 89
imp 3557 3574
imp 3575 89
imp 3576 89
imp 387 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 2947
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 2966
imp 3591 89
imp 3592 89
imp 3550 3593
imp 3594 89
imp 3595 89
imp 3549 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 2905 3601
imp 2979 2541
imp 3603 89
imp 3602 3604
imp 3605 89
imp 2910 2727
= 2564 0
imp 3608 2727
imp 2845 2930
all 3610
all 3611
imp 3612 2881
imp 3613 89
imp 3614 89
imp 387 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
= 64 2639
imp 3624 89
imp 3623 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3608 89
imp 3631 2963
imp 2956 3632
imp 3633 89
imp 3630 3634
imp 3635 89
imp 3636 89
imp 3609 3637
imp 3638 89
imp 3639 89
imp 3607 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 2905 3645
imp 2979 2546
imp 3647 89
imp 3646 3648
imp 3649 89
imp 2910 753
imp 3492 753
imp 3386 3522
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3528 2963
imp 2956 3658
imp 3659 89
imp 3657 3660
imp 3661 89
imp 3662 89
imp 3652 3663
imp 3664 89
imp 3665 89
imp 3651 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 2905 3671
imp 2979 206
imp 3673 89
imp 3672 3674
imp 3675 89
= 801 2225
imp 3676 3677
imp 3650 3678
imp 3606 3679
= 59 2564
imp 3681 89
all 3682
imp 3683 89
= 1 2559
imp 652 3685
imp 3684 3686
all 3687
imp 3688 89
imp 2956 3689
imp 3690 89
+ 2564 1
= 3692 51
imp 3693 89
all 3694
imp 3695 89
imp 3696 3427
imp 3001 3427
= 184 2914
imp 3699 89
all 3700
imp 3701 89
v n19
* 5 3703
s 3704
+ 3705 1
= 3706 398
imp 3707 89
all 3708
imp 3709 89
+ 403 3704
= 142 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3710 3716
imp 3717 89
imp 322 3718
imp 3702 3719
all 3720
all 3721
s 2644
* 3723 5
s 3724
= 416 3725
imp 3726 89
all 3727
imp 3728 89
* 1 3725
+ 3730 127
= 17 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3729 3736
imp 3737 89
imp 3738 89
imp 3722 3739
imp 3740 89
imp 3741 89
imp 387 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 3005
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
= 372 2564
imp 3756 89
all 3757
imp 3758 89
* 2564 1
= 3760 5
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3011 3765
imp 3759 3766
imp 3767 89
imp 3755 3768
imp 3769 89
imp 3770 89
imp 3698 3771
imp 3772 89
imp 3773 89
imp 3697 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3691 3779
imp 3691 89
imp 3781 2537
imp 3782 89
imp 3780 3783
imp 3784 89
imp 3696 664
= 2639 0
imp 3787 664
imp 671 3719
all 3789
all 3790
imp 3791 707
imp 3792 89
imp 3793 89
imp 387 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
= 64 2644
imp 3803 89
imp 3802 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3787 89
imp 3810 3765
imp 3759 3811
imp 3812 89
imp 3809 3813
imp 3814 89
imp 3815 89
imp 3788 3816
imp 3817 89
imp 3818 89
imp 3786 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3691 3824
imp 3781 753
imp 3826 89
imp 3825 3827
imp 3828 89
imp 3696 753
imp 3608 753
imp 530 3719
all 3832
all 3833
imp 3834 566
imp 3835 89
imp 3836 89
imp 387 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 3625
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3631 3765
imp 3759 3851
imp 3852 89
imp 3850 3853
imp 3854 89
imp 3855 89
imp 3831 3856
imp 3857 89
imp 3858 89
imp 3830 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3691 3864
imp 3781 206
imp 3866 89
imp 3865 3867
imp 3868 89
= 1712 8
imp 3869 3870
imp 3829 3871
imp 3785 3872
all 3873
= 59 2639
imp 3875 89
all 3876
imp 3877 89
= 1 2564
imp 652 3879
imp 3878 3880
all 3881
imp 3882 89
imp 3759 3883
imp 3884 89
+ 2639 1
= 3886 51
imp 3887 89
all 3888
imp 3889 89
imp 3890 799
= 3003 0
imp 3892 799
v n20
* 5 3894
s 3895
+ 3896 1
= 3897 398
imp 3898 89
all 3899
imp 3900 89
+ 403 3895
= 142 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 3901 3907
imp 3908 89
imp 322 3909
imp 997 3910
all 3911
all 3912
imp 3913 1017
imp 3914 89
imp 3915 89
imp 387 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
* 2755 2644
= 64 3925
imp 3926 89
imp 3924 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
= 372 2639
imp 3933 89
all 3934
imp 3935 89
imp 3892 89
* 2639 1
= 3938 5
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3937 3943
imp 3936 3944
imp 3945 89
imp 3932 3946
imp 3947 89
imp 3948 89
imp 3893 3949
imp 3950 89
imp 3951 89
imp 3891 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3885 3957
imp 3885 89
imp 3959 664
imp 3960 89
imp 3958 3961
imp 3962 89
imp 3890 664
= 2644 0
imp 3965 664
imp 671 3910
all 3967
all 3968
imp 3969 707
imp 3970 89
imp 3971 89
imp 387 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
= 64 2755
imp 3981 89
imp 3980 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3965 89
imp 3988 3943
imp 3936 3989
imp 3990 89
imp 3987 3991
imp 3992 89
imp 3993 89
imp 3966 3994
imp 3995 89
imp 3996 89
imp 3964 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 3885 4002
imp 3959 753
imp 4004 89
imp 4003 4005
imp 4006 89
imp 3890 753
imp 3787 753
imp 530 3910
all 4010
all 4011
imp 4012 566
imp 4013 89
imp 4014 89
imp 387 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 3804
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 3810 3943
imp 3936 4029
imp 4030 89
imp 4028 4031
imp 4032 89
imp 4033 89
imp 4009 4034
imp 4035 89
imp 4036 89
imp 4008 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 3885 4042
imp 3959 206
imp 4044 89
imp 4043 4045
imp 4046 89
imp 4047 2477
imp 4007 4048
imp 3963 4049
all 4050
all 4051
= 59 2644
imp 4053 89
all 4054
imp 4055 89
= 1 2639
imp 652 4057
imp 4056 4058
all 4059
imp 4060 89
imp 3936 4061
imp 4062 89
+ 2644 1
= 4064 51
imp 4065 89
all 4066
imp 4067 89
imp 4068 799
* 2755 142
= 4070 0
imp 4071 799
v n21
* 5 4073
s 4074
+ 4075 1
= 4076 398
imp 4077 89
all 4078
imp 4079 89
+ 403 4074
= 142 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4080 4086
imp 4087 89
imp 322 4088
imp 997 4089
all 4090
all 4091
imp 4092 1017
imp 4093 89
imp 4094 89
imp 387 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
* 2914 255
= 64 4104
imp 4105 89
imp 4103 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
= 372 2644
imp 4112 89
all 4113
imp 4114 89
imp 4071 89
* 2644 1
= 4117 5
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4116 4122
imp 4115 4123
imp 4124 89
imp 4111 4125
imp 4126 89
imp 4127 89
imp 4072 4128
imp 4129 89
imp 4130 89
imp 4069 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4063 4136
imp 4063 89
imp 4138 664
imp 4139 89
imp 4137 4140
imp 4141 89
imp 4068 664
= 2755 0
imp 4144 664
imp 671 4089
all 4146
all 4147
imp 4148 707
imp 4149 89
imp 4150 89
imp 387 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
= 64 2914
imp 4160 89
imp 4159 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4144 89
imp 4167 4122
imp 4115 4168
imp 4169 89
imp 4166 4170
imp 4171 89
imp 4172 89
imp 4145 4173
imp 4174 89
imp 4175 89
imp 4143 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4063 4181
imp 4138 753
imp 4183 89
imp 4182 4184
imp 4185 89
imp 4068 753
imp 530 4089
all 4188
all 4189
imp 4190 566
imp 4191 89
imp 4192 89
imp 387 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 720
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 730 4122
imp 4115 4207
imp 4208 89
imp 4206 4209
imp 4210 89
imp 4211 89
imp 1772 4212
imp 4213 89
imp 4214 89
imp 4187 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4063 4220
imp 4138 206
imp 4222 89
imp 4221 4223
imp 4224 89
imp 4225 2477
imp 4186 4226
imp 4142 4227
all 4228
all 4229
all 4230
imp 207 4231
imp 3528 4232
= 59 2755
imp 4234 89
all 4235
imp 4236 89
= 1 2644
imp 652 4238
imp 4237 4239
all 4240
imp 4241 89
imp 4115 4242
imp 4243 89
+ 2755 1
= 4245 51
imp 4246 89
all 4247
imp 4248 89
imp 4249 799
v n22
* 5 4251
s 4252
+ 4253 1
= 4254 398
imp 4255 89
all 4256
imp 4257 89
+ 403 4252
= 142 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4258 4264
imp 4265 89
imp 322 4266
imp 997 4267
all 4268
all 4269
imp 4270 1017
imp 4271 89
imp 4272 89
imp 387 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 2406
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
= 372 2755
imp 4287 89
all 4288
imp 4289 89
* 2755 1
= 4291 5
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 2374 4296
imp 4290 4297
imp 4298 89
imp 4286 4299
imp 4300 89
imp 4301 89
imp 2404 4302
imp 4303 89
imp 4304 89
imp 4250 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4244 4310
imp 4244 89
imp 4312 664
imp 4313 89
imp 4311 4314
imp 4315 89
imp 4249 664
imp 671 4267
all 4318
all 4319
imp 4320 707
imp 4321 89
imp 4322 89
imp 387 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 1030
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 1036 4296
imp 4290 4337
imp 4338 89
imp 4336 4339
imp 4340 89
imp 4341 89
imp 2426 4342
imp 4343 89
imp 4344 89
imp 4317 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4244 4350
imp 4312 753
imp 4352 89
imp 4351 4353
imp 4354 89
imp 4249 753
imp 530 4267
all 4357
all 4358
imp 4359 566
imp 4360 89
imp 4361 89
imp 387 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 720
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 730 4296
imp 4290 4376
imp 4377 89
imp 4375 4378
imp 4379 89
imp 4380 89
imp 1772 4381
imp 4382 89
imp 4383 89
imp 4356 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4244 4389
imp 4312 206
imp 4391 89
imp 4390 4392
imp 4393 89
imp 4394 2477
imp 4355 4395
imp 4316 4396
all 4397
all 4398
all 4399
imp 207 4400
imp 2403 4401
all 4402
spec 2526 801 2540
spec 4403 2231 4404
spec 4233 1712 4405
mp 3471 4406 2540
mp 2538 4407 2540
spec 4052 672 4408
spec 3874 392 4409
spec 3680 127 4410
mp 2841 4411 2540
mp 3548 4412 2540
mp 3490 4413 2540
subst 3425 672 3391 4414 2540
mp 3233 3395 4415
imp 671 2861
all 4417
all 4418
+ 256 1
= 4420 693
imp 4421 89
all 4422
imp 4423 89
+ 698 255
= 17 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4424 4430
imp 4431 89
imp 4432 89
imp 4419 4433
imp 4434 89
imp 4435 89
imp 387 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 997 2660
all 4445
all 4446
imp 4447 1017
imp 4448 89
imp 4449 89
imp 387 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
* 672 127
s 4459
+ 4460 1
= 4461 3246
imp 4462 89
all 4463
imp 4464 89
+ 3251 4459
= 17 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4465 4471
imp 4472 89
imp 4473 89
imp 3241 4474
imp 4475 89
imp 4476 89
imp 387 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4458 4485
imp 609 2771
all 4487
all 4488
imp 4489 627
imp 4490 89
imp 4491 89
imp 387 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
+ 2559 392
= 184 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 2771
all 4506
all 4507
* 801 127
s 4509
+ 4510 1
+ 1712 142
s 4512
* 4513 5
s 4514
= 4511 4515
imp 4516 89
all 4517
imp 4518 89
* 1 4515
+ 4520 4509
= 17 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4519 4526
imp 4527 89
imp 4528 89
imp 4508 4529
imp 4530 89
imp 4531 89
imp 387 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4500 4540
all 4541
= 184 1712
imp 4543 89
all 4544
imp 4545 89
imp 4546 2861
all 4547
all 4548
+ 3436 1
s 672
* 4551 5
s 4552
= 4550 4553
imp 4554 89
all 4555
imp 4556 89
* 1 4553
+ 4558 531
= 17 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4557 4564
imp 4565 89
imp 4566 89
imp 4549 4567
imp 4568 89
imp 4569 89
imp 387 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
= 184 2231
imp 4579 89
all 4580
imp 4581 89
imp 4582 2660
all 4583
all 4584
* 2584 5
s 4586
= 416 4587
imp 4588 89
all 4589
imp 4590 89
* 1 4587
+ 4592 127
= 17 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4591 4598
imp 4599 89
imp 4600 89
imp 4585 4601
imp 4602 89
imp 4603 89
imp 387 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 609 2930
all 4613
all 4614
imp 4615 627
imp 4616 89
imp 4617 89
imp 387 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
+ 2564 392
= 184 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 2930
all 4632
all 4633
+ 2231 142
s 4635
* 4636 5
s 4637
= 1517 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 1515
= 17 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
imp 4651 89
imp 4634 4652
imp 4653 89
imp 4654 89
imp 387 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4626 4663
all 4664
all 4665
imp 4612 4666
imp 609 3719
all 4668
all 4669
imp 4670 627
imp 4671 89
imp 4672 89
imp 387 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 1511 3719
all 4682
all 4683
imp 4684 1535
imp 4685 89
imp 4686 89
imp 387 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4681 4695
all 4696
all 4697
imp 4500 4698
all 4699
spec 1552 801 2540
spec 4700 392 4701
spec 4667 255 4702
mp 4578 4703 2540
spec 4542 127 4704
spec 4486 17 4705
mp 4444 4706 2540
mp 3208 4416 4707
refl 531
law 4709
subst 3168 531 3052 4708 4710
refl 3078
law 4712
subst 3167 3052 531 4711 4713
subst 3081 3082 3071 3165 4714
* 142 255
* 17 4716
* 5 4717
= 1 3080
* 2125 3090
* 127 392
* 4721 2125
= 4722 1
* 5 4716
* 17 4724
* 255 392
* 17 4726
* 127 4727
= 4728 1
* 5 17
* 4730 4716
* 2135 1
* 17 1114
= 4732 4733
spec 3098 17 3099
spec 4734 4716 4735
* 69 4716
* 934 4726
* 1 4726
= 4738 4739
= 1114 578
spec 66 17 2540
spec 4741 5 4742
refl 4737
law 4744
subst 4740 69 4730 4743 4745
= 1 4738
* 127 70
= 1587 4748
* 906 1
* 142 59
= 4750 4751
all 4752
spec 86 17 2540
spec 4753 5 4754
spec 4749 4716 4755
subst 4747 4737 4725 4756 4745
subst 4729 4737 4731 4746 4757
subst 4729 4731 4718 4736 4758
* 255 3090
* 17 4760
* 392 2125
* 127 4762
= 4763 1114
= 4762 1
* 5 2325
* 17 2366
= 4767 70
* 1 392
= 1754 4769
spec 66 255 2540
spec 4770 142 4771
refl 4766
law 4773
subst 4768 2325 4716 4772 4774
* 1082 142
* 17 392
* 4777 1
* 17 1754
= 4778 4779
spec 3098 255 3099
spec 4780 142 4781
* 1935 142
* 392 17
* 4784 255
= 4785 3104
spec 4770 5 4771
refl 4783
law 4788
subst 4786 1935 1082 4787 4789
= 1 4785
* 4784 1
* 392 70
= 4792 4793
* 479 5
* 4795 1
* 479 59
= 4796 4797
all 4798
spec 86 255 2540
spec 4799 5 4800
spec 4794 142 4801
subst 4791 4783 4760 4802 4789
subst 4765 4783 4776 4790 4803
subst 4765 4776 4766 4782 4804
subst 4765 4766 4724 4775 4805
refl 4761
law 4807
subst 4764 4760 4724 4806 4808
* 4721 1
* 127 1754
= 4810 4811
spec 4753 255 4754
spec 4812 3090 4813
subst 4723 4761 4725 4809 4814
subst 4723 4725 4718 4759 4815
* 2125 906
* 4721 3052
= 4818 4810
refl 4817
law 4820
subst 4819 906 3090 3107 4821
spec 4770 17 4771
subst 3167 3052 2125 4823 4713
subst 3081 4817 4720 4822 4824
subst 3081 4720 4718 4816 4825
subst 4719 3078 4718 4826 4713
* 4716 4730
* 4726 2135
= 4829 1
* 5 2125
* 142 4831
* 17 4721
* 255 4833
= 4834 1
* 142 2125
* 5 4836
* 255 4721
* 17 4838
= 4839 70
= 4838 1
* 2130 255
* 1444 1
* 127 845
= 4843 4844
spec 4753 142 4754
spec 4845 255 4846
* 161 255
* 1515 392
= 4849 4769
spec 3105 17 3106
refl 4848
law 4852
subst 4850 161 2130 4851 4853
= 1 4849
* 1515 1
* 255 1114
= 4856 4857
* 392 5
* 4859 1
* 392 59
= 4860 4861
all 4862
spec 86 142 2540
spec 4863 17 4864
spec 4858 255 4865
subst 4855 4848 4836 4866 4853
subst 4841 4848 4842 4854 4867
subst 4841 4842 4717 4847 4868
refl 4837
law 4870
subst 4840 4836 4717 4869 4871
* 3090 2125
spec 3094 2125 3100
* 906 2125
* 3052 4721
* 1 4721
= 4876 4877
refl 4875
law 4879
subst 4878 906 3090 3107 4880
= 1 4876
* 255 70
= 3066 4883
spec 4863 5 4864
spec 4884 2125 4885
subst 4882 4875 4832 4886 4880
subst 4835 4875 4873 4881 4887
subst 4835 4873 4837 4874 4888
subst 4835 4837 4718 4872 4889
* 255 4730
* 142 4891
* 392 2135
* 255 4893
= 4894 845
= 4893 1
* 5 3052
* 17 3079
= 4898 70
refl 4897
law 4900
subst 4899 3052 2125 4823 4901
* 1082 17
spec 4780 17 4781
* 1935 17
* 4784 127
= 4906 578
refl 4905
law 4908
subst 4907 1935 1082 4787 4909
= 1 4906
spec 4794 17 4801
subst 4911 4905 4891 4912 4909
subst 4896 4905 4903 4910 4913
subst 4896 4903 4897 4904 4914
subst 4896 4897 4831 4902 4915
refl 4892
law 4917
subst 4895 4891 4831 4916 4918
* 4726 1
* 255 1754
= 4920 4921
spec 4863 255 4864
spec 4922 4730 4923
subst 4830 4892 4832 4919 4924
subst 4830 4832 4718 4890 4925
* 4716 69
* 4726 934
= 4928 4920
refl 4927
law 4930
subst 4929 69 4730 4743 4931
* 1 934
= 3076 4933
refl 3075
law 4935
subst 4934 2325 4716 4772 4936
subst 3077 4927 4828 4932 4937
subst 3077 4828 4718 4926 4938
subst 3077 4718 3078 4827 4939
subst 3077 3078 3071 4715 4940
= 2692 4933
= 1 2366
imp 992 666
= 445 392
imp 4945 89
all 4946
imp 4947 89
= 7 479
imp 4949 89
all 4950
imp 4951 89
+ 2366 1
= 4953 2559
imp 4954 89
imp 4952 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4948 4960
imp 4961 89
imp 4944 4962
imp 4963 89
+ 4551 1
= 4965 4587
imp 4966 89
all 4967
imp 4968 89
+ 4592 672
= 17 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4969 4975
imp 4976 89
imp 4977 89
imp 4585 4978
imp 4979 89
imp 4980 89
imp 387 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 3544 206
= 445 479
imp 4991 89
all 4992
imp 4993 89
= 7 531
imp 4995 89
all 4996
imp 4997 89
+ 4795 1
= 4999 2564
imp 5000 89
imp 4998 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 4994 5006
imp 5007 89
imp 4990 5008
imp 5009 89
= 1754 2559
imp 5010 5011
imp 4989 5012
imp 3650 5013
imp 3696 2634
imp 3787 2634
imp 2643 3719
all 5017
all 5018
imp 5019 2680
imp 5020 89
imp 5021 89
imp 387 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 3804
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 3813
imp 5036 89
imp 5037 89
imp 5016 5038
imp 5039 89
imp 5040 89
imp 5015 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 3691 5046
imp 3781 2727
imp 5048 89
imp 5047 5049
imp 5050 89
= 254 2588
imp 5052 89
all 5053
imp 5054 89
+ 2593 142
= 17 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5055 5061
imp 5062 89
imp 5063 89
imp 3496 5064
imp 5065 89
imp 5066 89
imp 387 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
= 970 2639
imp 5076 89
imp 969 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 593 5082
imp 5083 89
imp 1062 5084
imp 5085 89
imp 5086 3681
imp 5075 5087
imp 5051 5088
all 5089
imp 3965 799
imp 3924 3982
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 3991
imp 5097 89
imp 5098 89
imp 5091 5099
imp 5100 89
imp 5101 89
imp 3891 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 3885 5107
imp 5108 3961
imp 5109 89
= 970 2644
imp 5111 89
imp 969 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 593 5117
imp 5118 89
imp 1062 5119
imp 5120 89
imp 5121 3875
imp 3375 5122
imp 5110 5123
all 5124
all 5125
imp 4144 799
imp 1028 4161
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 4167 1041
imp 843 5133
imp 5134 89
imp 5132 5135
imp 5136 89
imp 5137 89
imp 5127 5138
imp 5139 89
imp 5140 89
imp 991 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 990 5146
imp 5147 1059
imp 5148 89
= 970 2755
imp 5150 89
imp 969 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 593 5156
imp 5157 89
imp 1062 5158
imp 5159 89
imp 5160 4053
imp 786 5161
imp 5149 5162
all 5163
all 5164
all 5165
spec 1080 2231 2540
spec 5166 801 5167
spec 5126 392 5168
spec 5090 255 5169
spec 5014 142 5170
mp 3548 5171 2540
mp 4578 5172 2540
mp 4964 5173 2540
refl 2325
law 5175
subst 4943 2325 2231 5174 5176
= 2692 2958
= 1 934
= 935 2231
imp 5180 89
imp 933 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 929 5186
imp 5187 89
imp 925 5188
imp 5189 89
imp 2910 992
imp 3492 992
imp 4546 2930
all 5193
all 5194
= 416 4553
imp 5196 89
all 5197
imp 5198 89
+ 4558 127
= 17 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 5207 89
imp 5195 5208
imp 5209 89
imp 5210 89
imp 387 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 3522
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 3660
imp 5225 89
imp 5226 89
imp 5192 5227
imp 5228 89
imp 5229 89
imp 5191 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 2905 5235
imp 2979 666
imp 5237 89
imp 5236 5238
imp 5239 89
+ 474 1
= 5241 1003
imp 5242 89
all 5243
imp 5244 89
+ 1008 392
= 17 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5245 5251
imp 5252 89
imp 5253 89
imp 4447 5254
imp 5255 89
imp 5256 89
imp 387 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 799 206
= 907 2559
imp 5267 89
imp 905 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 1178 5273
imp 5274 89
imp 5266 5275
imp 5276 89
= 1114 2231
imp 5277 5278
imp 5265 5279
imp 5240 5280
imp 3696 3544
imp 3608 3544
imp 4582 3719
all 5284
all 5285
imp 5286 4601
imp 5287 89
imp 5288 89
imp 387 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 3625
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 3853
imp 5303 89
imp 5304 89
imp 5283 5305
imp 5306 89
imp 5307 89
imp 5282 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 3691 5313
imp 3781 992
imp 5315 89
imp 5314 5316
imp 5317 89
= 254 3438
imp 5319 89
all 5320
imp 5321 89
+ 3443 142
= 17 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5322 5328
imp 5329 89
imp 5330 89
imp 3435 5331
imp 5332 89
imp 5333 89
imp 387 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
= 970 2564
imp 5343 89
imp 969 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 593 5349
imp 5350 89
imp 1062 5351
imp 5352 89
imp 5353 2895
imp 5342 5354
imp 5318 5355
all 5356
imp 3787 799
imp 3924 3804
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 4031
imp 5364 89
imp 5365 89
imp 5358 5366
imp 5367 89
imp 5368 89
imp 3891 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 3885 5374
imp 5375 3961
imp 5376 89
imp 3375 5087
imp 5377 5378
all 5379
all 5380
imp 1028 3982
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 3988 1041
imp 843 5387
imp 5388 89
imp 5386 5389
imp 5390 89
imp 5391 89
imp 5091 5392
imp 5393 89
imp 5394 89
imp 991 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 990 5400
imp 5401 1059
imp 5402 89
imp 786 5122
imp 5403 5404
all 5405
all 5406
all 5407
spec 1080 1712 2540
spec 5408 801 5409
spec 5381 127 5410
spec 5357 17 5411
spec 5281 5 5412
mp 3490 5413 2540
mp 4444 5414 2540
mp 5190 5415 2540
refl 69
law 5417
subst 5179 69 1712 5416 5418
refl 2636
law 5420
subst 5178 1712 69 5419 5421
subst 4942 2231 2325 5177 5422
subst 3074 3075 3071 4941 5423
imp 2727 2546
= 445 672
imp 5426 89
all 5427
imp 5428 89
= 7 801
imp 5430 89
all 5431
imp 5432 89
+ 3072 1
= 5434 2692
imp 5435 89
imp 5433 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5429 5441
imp 5442 89
imp 5425 5443
imp 5444 89
= 3209 2867
imp 5446 89
all 5447
imp 5448 89
+ 2872 1712
= 17 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 5449 5455
imp 5456 89
imp 5457 89
imp 2864 5458
imp 5459 89
imp 5460 89
imp 387 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
= 3242 2666
imp 5470 89
all 5471
imp 5472 89
+ 2671 2231
= 17 5474
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 5473 5479
imp 5480 89
imp 5481 89
imp 2663 5482
imp 5483 89
imp 5484 89
imp 387 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 2634 206
= 445 801
imp 5495 89
all 5496
imp 5497 89
= 7 1712
imp 5499 89
all 5500
imp 5501 89
+ 3148 1
= 5503 2803
imp 5504 89
imp 5502 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5498 5510
imp 5511 89
imp 5494 5512
imp 5513 89
= 3121 2692
imp 5514 5515
imp 5493 5516
imp 3606 5517
= 254 2777
imp 5519 89
all 5520
imp 5521 89
+ 2782 142
= 17 5523
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 5522 5528
imp 5529 89
imp 5530 89
imp 2774 5531
imp 5532 89
imp 5533 89
imp 387 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
= 970 2945
imp 5543 89
imp 969 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 593 5549
imp 5550 89
imp 1062 5551
imp 5552 89
= 59 2803
imp 5553 5554
imp 5542 5555
imp 3785 5556
all 5557
= 970 3003
imp 5559 89
imp 969 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 593 5565
imp 5566 89
imp 1062 5567
imp 5568 89
= 59 2945
imp 5569 5570
imp 3375 5571
imp 3963 5572
all 5573
all 5574
= 3925 0
imp 5576 799
* 2914 2755
= 64 5578
imp 5579 89
imp 1028 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5576 89
imp 5586 1041
imp 843 5587
imp 5588 89
imp 5585 5589
imp 5590 89
imp 5591 89
imp 5577 5592
imp 5593 89
imp 5594 89
imp 991 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 990 5600
imp 5601 1059
imp 5602 89
= 970 3925
imp 5604 89
imp 969 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 593 5610
imp 5611 89
imp 1062 5612
imp 5613 89
= 59 3003
imp 5614 5615
imp 786 5616
imp 5603 5617
all 5618
all 5619
all 5620
spec 1080 2636 2540
spec 5621 801 5622
spec 5575 672 5623
spec 5558 531 5624
spec 5518 479 5625
mp 2841 5626 2540
mp 5469 5627 2540
mp 5445 5628 2540
subst 3073 2636 3071 5424 5629
= 1 3072
* 479 531
spec 3122 479 3123
refl 3070
law 5634
subst 5631 3070 5632 5633 5635
subst 3069 3070 3071 5630 5636
subst 3067 531 208 2540 5637
mp 3050 3064 5638
mp 3047 2540 5639
intro 5640
gen 5641
mp 2545 3046 5642
intro 5643
dne 5644
mp 2539 2540 5645
intro 5646
= 479 1
= 1 906
= 731 0
= 1 5
= 970 1712
imp 5652 89
imp 969 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 593 5658
imp 5659 89
imp 1062 5660
imp 5661 89
imp 530 2580
all 5663
all 5664
imp 5665 775
imp 5666 89
imp 5667 89
imp 387 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 2633 799
imp 2537 799
= 64 2231
imp 5679 89
imp 4458 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 2538 2710
imp 2703 5686
imp 5687 89
imp 5685 5688
imp 5689 89
imp 5690 89
imp 5678 5691
imp 5692 89
imp 5693 89
imp 5677 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 2628 5699
imp 2726 664
imp 5701 89
imp 5700 5702
imp 5703 89
= 948 2231
imp 5705 89
imp 933 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 929 5711
imp 5712 89
imp 947 5713
imp 5714 89
imp 5715 206
imp 4444 5716
imp 3490 5717
imp 2537 5718
= 254 1003
imp 5720 89
all 5721
imp 5722 89
+ 1008 142
= 17 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5723 5729
imp 5730 89
imp 5731 89
imp 4447 5732
imp 5733 89
imp 5734 89
imp 387 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
= 970 2559
imp 5744 89
imp 969 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 593 5750
imp 5751 89
imp 1062 5752
imp 5753 89
imp 5754 206
imp 5743 5755
imp 5240 5756
imp 3427 5757
all 5758
imp 3696 799
imp 3608 799
imp 997 3719
all 5762
all 5763
imp 5764 1017
imp 5765 89
imp 5766 89
imp 387 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 3625
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 3853
imp 5781 89
imp 5782 89
imp 5761 5783
imp 5784 89
imp 5785 89
imp 5760 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 3691 5791
imp 3781 664
imp 5793 89
imp 5792 5794
imp 5795 89
imp 530 2771
all 5797
all 5798
imp 5799 775
imp 5800 89
imp 5801 89
imp 387 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5353 206
imp 5810 5811
imp 5796 5812
imp 3492 5813
all 5814
all 5815
imp 1028 3804
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 3810 1041
imp 843 5822
imp 5823 89
imp 5821 5824
imp 5825 89
imp 5826 89
imp 5358 5827
imp 5828 89
imp 5829 89
imp 991 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 990 5835
imp 5836 1059
imp 5837 89
imp 5086 206
imp 786 5839
imp 5838 5840
imp 3608 5841
all 5842
all 5843
all 5844
spec 2535 801 2540
spec 5845 672 5846
spec 5816 17 5847
spec 5759 5 5848
spec 5719 1 5849
mp 2541 5850 2540
mp 5704 5851 2540
mp 5676 5852 2540
mp 5662 5853 2540
refl 1
law 5855
subst 5651 1 0 5854 5856
mul0 127
law 5858
subst 5650 0 1 5857 5859
refl 1114
law 5861
subst 5649 1114 0 5860 5862
imp 2546 3544
= 7 672
imp 5865 89
all 5866
imp 5867 89
+ 3070 1
= 5869 2636
imp 5870 89
imp 5868 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 2553 5876
imp 5877 89
imp 5864 5878
imp 5879 89
= 3032 0
imp 2727 206
* 672 5
+ 5883 1
= 5884 2692
imp 5885 89
imp 5433 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5429 5891
imp 5892 89
imp 5882 5893
imp 5894 89
imp 5895 206
imp 5469 5896
imp 2841 5897
imp 2637 5898
= 254 2666
imp 5900 89
all 5901
imp 5902 89
+ 2671 142
= 17 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5903 5909
imp 5910 89
imp 5911 89
imp 2663 5912
imp 5913 89
imp 5914 89
imp 387 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
= 970 2803
imp 5924 89
imp 969 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 593 5930
imp 5931 89
imp 1062 5932
imp 5933 89
imp 5934 206
imp 5923 5935
imp 3606 5936
imp 2749 5937
all 5938
imp 3001 799
imp 5775 3005
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 3768
imp 5946 89
imp 5947 89
imp 5940 5948
imp 5949 89
imp 5950 89
imp 5760 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 3691 5956
imp 5957 5794
imp 5958 89
imp 5553 206
imp 5810 5960
imp 5959 5961
imp 2912 5962
all 5963
all 5964
imp 1028 3927
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 3937 1041
imp 843 5971
imp 5972 89
imp 5970 5973
imp 5974 89
imp 5975 89
imp 3893 5976
imp 5977 89
imp 5978 89
imp 991 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 990 5984
imp 5985 1059
imp 5986 89
imp 5569 206
imp 786 5988
imp 5987 5989
imp 3001 5990
all 5991
all 5992
all 5993
spec 2535 3032 2540
spec 5994 672 5995
spec 5965 531 5996
spec 5939 479 5997
spec 5899 392 5998
= 2816 0
refl 801
law 6001
subst 2736 801 0 2540 6002
mul0 1712
law 6004
subst 6000 0 801 6003 6005
mp 5881 5999 6006
mp 2731 6007 2540
mp 2613 6008 2540
mp 5880 6009 2540
subst 5648 0 1114 5863 6010
mp 2539 2540 6011
intro 6012
mp 2542 5647 6013
intro 6014
dne 6015
mp 2539 2540 6016
intro 6017
= 445 255
imp 6019 89
all 6020
imp 6021 89
= 7 392
imp 6023 89
all 6024
imp 6025 89
+ 2325 1
= 6027 2231
imp 6028 89
imp 6026 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6022 6034
imp 6035 89
imp 1711 6036
imp 6037 89
imp 3432 2580
all 6039
all 6040
+ 1001 1
= 6042 3438
imp 6043 89
all 6044
imp 6045 89
+ 3443 479
= 17 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6046 6052
imp 6053 89
imp 6054 89
imp 6041 6055
imp 6056 89
imp 6057 89
imp 387 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 2633 3544
imp 3427 3544
imp 4612 3465
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 3471 2710
imp 2703 6074
imp 6075 89
imp 6073 6076
imp 6077 89
imp 6078 89
imp 6068 6079
imp 6080 89
imp 6081 89
imp 6067 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 2628 6087
imp 2726 992
imp 6089 89
imp 6088 6090
imp 6091 89
imp 992 206
+ 4859 1
= 6094 2559
imp 6095 89
imp 4952 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 4948 6101
imp 6102 89
imp 6093 6103
imp 6104 89
imp 6105 206
imp 4578 6106
imp 3548 6107
imp 3427 6108
= 254 4587
imp 6110 89
all 6111
imp 6112 89
+ 4592 142
= 17 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6113 6119
imp 6120 89
imp 6121 89
imp 4585 6122
imp 6123 89
imp 6124 89
imp 387 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 5811
imp 3650 6134
imp 3492 6135
all 6136
imp 5775 3804
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 3813
imp 6143 89
imp 6144 89
imp 5358 6145
imp 6146 89
imp 6147 89
imp 5760 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 3691 6153
imp 6154 5794
imp 6155 89
imp 5810 5839
imp 6156 6157
imp 3608 6158
all 6159
all 6160
imp 5121 206
imp 786 6162
imp 5403 6163
imp 3787 6164
all 6165
all 6166
all 6167
spec 2535 1712 2540
spec 6168 672 6169
spec 6161 255 6170
spec 6137 142 6171
spec 6109 127 6172
mp 2537 6173 2540
mp 6092 6174 2540
mp 6066 6175 2540
mp 6038 6176 2540
refl 127
law 6178
subst 984 127 0 6177 6179
spec 49 1 2540
subst 1676 0 127 6180 6181
subst 5649 1114 0 6182 5862
* 1 1712
= 6184 0
refl 1712
law 6186
subst 2899 1712 0 2540 6187
spec 49 801 2540
subst 6185 0 1712 6188 6189
mp 5881 5999 6190
mp 2731 6191 2540
mp 2613 6192 2540
mp 5880 6193 2540
subst 5648 0 1114 6183 6194
mp 2539 2540 6195
intro 6196
mp 2538 6018 6197
intro 6198
dne 6199
intro 6200
intro 6201
intro 6202
intro 6203
intro 6204
intro 6205
intro 6206
intro 6207
intro 6208
gen 6209
gen 6210
gen 6211
gen 6212
gen 6213
gen 6214
gen 6215
gen 6216
gen 6217
gen 6218
gen 6219
gen 6220
intro 6221
= 17 208
imp 6223 89
all 6224
spec 213 5 2540
= 0 5
spec 2556 5 2557
= 1 255
imp 652 6229
imp 2115 6230
all 6231
imp 6232 89
imp 843 6233
imp 6234 89
imp 1709 666
imp 3544 666
imp 3432 1728
all 6238
all 6239
imp 6240 3452
imp 6241 89
imp 6242 89
imp 387 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
= 64 479
imp 6252 89
imp 6251 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 3544 89
imp 6259 1796
imp 1753 6260
imp 6261 89
imp 6258 6262
imp 6263 89
imp 6264 89
imp 6237 6265
imp 6266 89
imp 6267 89
imp 6236 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6235 6273
imp 6235 89
imp 6275 799
imp 6276 89
imp 6274 6277
imp 6278 89
imp 718 597
imp 6279 6280
imp 2546 664
= 64 531
imp 6283 89
imp 2300 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 2547 2310
imp 2213 6290
imp 6291 89
imp 6289 6292
imp 6293 89
imp 6294 89
imp 6282 6295
imp 6296 89
imp 6297 89
imp 2286 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 2500 6303
imp 6304 2509
imp 6305 89
imp 609 817
all 6307
all 6308
imp 6309 627
imp 6310 89
imp 6311 89
imp 387 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 597
imp 6306 6321
all 6322
imp 2727 664
= 64 672
imp 6325 89
imp 718 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 2727 89
imp 6332 736
imp 729 6333
imp 6334 89
imp 6331 6335
imp 6336 89
imp 6337 89
imp 6324 6338
imp 6339 89
imp 6340 89
imp 665 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 659 6346
imp 6347 755
imp 6348 89
imp 6349 639
all 6350
all 6351
spec 761 142 2540
spec 6352 127 6353
spec 6323 17 6354
spec 6281 5 6355
mp 1061 6356 2540
mp 786 6357 2540
mp 593 6228 6358
refl 5
law 6360
subst 1819 5 0 2540 6361
mp 6227 6359 6362
intro 6363
mp 2403 6226 6364
* 0 208
= 236 6366
= 235 6366
imp 6368 664
* 127 208
= 6370 236
imp 6371 912
all 6372
spec 244 5 2540
spec 6373 0 6374
spec 6369 1 6375
= 70 48
= 2135 1
* 0 17
= 934 1
= 392 1
* 0 127
= 1 6382
spec 49 17 2540
refl 6379
law 6385
subst 6383 6379 0 6384 6386
subst 6381 0 6379 6387 2540
= 935 392
imp 6389 89
imp 933 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 929 6395
imp 6396 89
imp 925 6397
imp 6398 89
imp 691 4433
imp 6400 89
imp 6401 89
imp 387 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 2229 992
imp 2546 992
imp 4546 2247
all 6413
all 6414
imp 6415 5208
imp 6416 89
imp 6417 89
imp 387 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 6284
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 6292
imp 6432 89
imp 6433 89
imp 6412 6434
imp 6435 89
imp 6436 89
imp 6411 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 2500 6442
imp 2502 666
imp 6444 89
imp 6443 6445
imp 6446 89
imp 1000 5254
imp 6448 89
imp 6449 89
imp 387 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
= 907 479
imp 6459 89
imp 905 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 1178 6465
imp 6466 89
imp 5266 6467
imp 6468 89
= 1114 392
imp 6469 6470
imp 6458 6471
imp 6447 6472
+ 531 1
= 6474 51
imp 6475 89
all 6476
imp 6477 89
imp 6478 3544
imp 2727 3544
* 5 2559
s 6481
+ 6482 1
= 6483 398
imp 6484 89
all 6485
imp 6486 89
+ 403 6481
= 142 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6487 6493
imp 6494 89
imp 322 6495
imp 4582 6496
all 6497
all 6498
imp 6499 4601
imp 6500 89
imp 6501 89
imp 387 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 6326
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
= 372 531
imp 6516 89
all 6517
imp 6518 89
= 3065 5
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6332 6524
imp 6519 6525
imp 6526 89
imp 6515 6527
imp 6528 89
imp 6529 89
imp 6480 6530
imp 6531 89
imp 6532 89
imp 6479 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 2224 6538
imp 2224 89
imp 6540 992
imp 6541 89
imp 6539 6542
imp 6543 89
imp 6240 5331
imp 6545 89
imp 6546 89
imp 387 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
= 970 531
imp 6556 89
imp 969 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 593 6562
imp 6563 89
imp 1062 6564
imp 6565 89
imp 6566 2490
imp 6555 6567
imp 6544 6568
all 6569
= 59 672
imp 6571 89
all 6572
imp 6573 89
imp 652 3040
imp 6574 6575
all 6576
imp 6577 89
imp 6519 6578
imp 6579 89
+ 672 1
= 6581 51
imp 6582 89
all 6583
imp 6584 89
imp 6585 799
imp 2634 799
imp 997 2580
all 6588
all 6589
imp 6590 1017
imp 6591 89
imp 6592 89
imp 387 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
= 64 801
imp 6602 89
imp 6601 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
= 372 672
imp 6609 89
all 6610
imp 6611 89
imp 2634 89
= 3121 5
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6613 6618
imp 6612 6619
imp 6620 89
imp 6608 6621
imp 6622 89
imp 6623 89
imp 6587 6624
imp 6625 89
imp 6626 89
imp 6586 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6580 6632
imp 6580 89
imp 6634 664
imp 6635 89
imp 6633 6636
imp 6637 89
imp 2449 775
imp 6639 89
imp 6640 89
imp 387 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
= 970 672
imp 6650 89
imp 969 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 593 6656
imp 6657 89
imp 1062 6658
imp 6659 89
imp 6660 2214
imp 6649 6661
imp 6638 6662
all 6663
all 6664
imp 2541 799
= 64 1712
imp 6667 89
imp 1028 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 2542 1041
imp 843 6674
imp 6675 89
imp 6673 6676
imp 6677 89
imp 6678 89
imp 6666 6679
imp 6680 89
imp 6681 89
imp 991 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 990 6687
imp 6688 1059
imp 6689 89
= 970 801
imp 6691 89
imp 969 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 593 6697
imp 6698 89
imp 1062 6699
imp 6700 89
imp 6701 6571
imp 786 6702
imp 6690 6703
all 6704
all 6705
all 6706
spec 1080 255 2540
spec 6707 142 6708
spec 6665 127 6709
spec 6570 17 6710
spec 6473 5 6711
mp 6279 6712 2540
mp 6410 6713 2540
mp 6399 6714 2540
subst 6380 255 6379 6388 6715
subst 5179 69 4730 4743 5418
subst 6378 69 6379 6716 6717
subst 6377 17 208 2540 6718
mp 6367 6376 6719
mp 753 2540 6720
intro 6721
gen 6722
mp 6225 6365 6723
intro 6724
dne 6725
intro 6726
intro 6727
intro 6728
intro 6729
gen 6730
gen 6731
gen 6732
gen 6733
gen 6734
mp 2536 6222 6735
intro 6736
= 127 1
= 1 18
= 13 0
mp 2508 2540 2540
intro 6741
intro 6742
mp 2510 2540 6743
intro 6744
dne 6745
mp 2502 6746 2540
subst 1819 5 0 6747 6361
= 2 0
mp 2513 2540 2540
intro 6750
intro 6751
mp 2515 2540 6752
intro 6753
dne 6754
mp 2502 6755 2540
subst 5651 1 0 6756 5856
add0 0
law 6758
subst 6749 0 1 6757 6759
subst 6740 0 5 6748 6760
refl 8
law 6762
subst 6739 8 0 6761 6763
mp 2503 2540 2540
intro 6765
intro 6766
mp 2505 2540 6767
intro 6768
dne 6769
mp 2502 6770 2540
subst 6738 0 8 6764 6771
mp 2477 2540 6772
intro 6773
imp 6478 666
= 2366 0
imp 6776 666
imp 3432 6496
all 6778
all 6779
imp 6780 3452
imp 6781 89
imp 6782 89
imp 387 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
* 479 392
= 64 6792
imp 6793 89
imp 6791 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6776 89
imp 6800 6524
imp 6519 6801
imp 6802 89
imp 6799 6803
imp 6804 89
imp 6805 89
imp 6777 6806
imp 6807 89
imp 6808 89
imp 6775 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6478 799
imp 3544 799
imp 997 6496
all 6817
all 6818
imp 6819 1017
imp 6820 89
imp 6821 89
imp 387 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 6253
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6259 6524
imp 6519 6836
imp 6837 89
imp 6835 6838
imp 6839 89
imp 6840 89
imp 6816 6841
imp 6842 89
imp 6843 89
imp 6815 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6478 753
imp 992 753
imp 530 6496
all 6852
all 6853
imp 6854 566
imp 6855 89
imp 6856 89
imp 387 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 1030
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 1036 6524
imp 6519 6871
imp 6872 89
imp 6870 6873
imp 6874 89
imp 6875 89
imp 6851 6876
imp 6877 89
imp 6878 89
imp 6850 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
= 127 25
imp 6884 6885
imp 6849 6886
imp 6814 6887
imp 6585 992
= 6792 0
imp 6890 992
imp 4546 2580
all 6892
all 6893
imp 6894 5208
imp 6895 89
imp 6896 89
imp 387 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
= 64 3070
imp 6906 89
imp 6905 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6890 89
imp 6913 6618
imp 6612 6914
imp 6915 89
imp 6912 6916
imp 6917 89
imp 6918 89
imp 6891 6919
imp 6920 89
imp 6921 89
imp 6889 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6585 664
imp 671 2580
all 6929
all 6930
imp 6931 707
imp 6932 89
imp 6933 89
imp 387 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 6284
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 2547 6618
imp 6612 6948
imp 6949 89
imp 6947 6950
imp 6951 89
imp 6952 89
imp 6282 6953
imp 6954 89
imp 6955 89
imp 6928 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6585 753
imp 3544 753
imp 5665 566
imp 6964 89
imp 6965 89
imp 387 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 6253
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6259 6618
imp 6612 6980
imp 6981 89
imp 6979 6982
imp 6983 89
imp 6984 89
imp 6963 6985
imp 6986 89
imp 6987 89
imp 6962 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
= 142 8
imp 6993 6994
imp 6961 6995
imp 6927 6996
all 6997
+ 801 1
= 6999 51
imp 7000 89
all 7001
imp 7002 89
imp 7003 799
= 3070 0
imp 7005 799
imp 997 2861
all 7007
all 7008
imp 7009 1017
imp 7010 89
imp 7011 89
imp 387 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
= 64 3072
imp 7021 89
imp 7020 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7005 89
* 801 1
= 7029 5
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
imp 7028 7034
imp 2617 7035
imp 7036 89
imp 7027 7037
imp 7038 89
imp 7039 89
imp 7006 7040
imp 7041 89
imp 7042 89
imp 7004 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7003 664
imp 4419 707
imp 7050 89
imp 7051 89
imp 387 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 6326
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 6332 7034
imp 2617 7066
imp 7067 89
imp 7065 7068
imp 7069 89
imp 7070 89
imp 6324 7071
imp 7072 89
imp 7073 89
imp 7049 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7003 753
imp 2546 753
imp 530 2861
all 7082
all 7083
imp 7084 566
imp 7085 89
imp 7086 89
imp 387 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 6284
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 2547 7034
imp 2617 7101
imp 7102 89
imp 7100 7103
imp 7104 89
imp 7105 89
imp 7081 7106
imp 7107 89
imp 7108 89
imp 7080 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 2477
imp 7079 7115
imp 7048 7116
all 7117
all 7118
* 672 142
= 7120 0
imp 7121 799
* 801 255
= 64 7123
imp 7124 89
imp 4458 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7121 89
imp 7131 2710
imp 2703 7132
imp 7133 89
imp 7130 7134
imp 7135 89
imp 7136 89
imp 7122 7137
imp 7138 89
imp 7139 89
imp 5677 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 2633 664
imp 2634 664
imp 671 2660
all 7148
all 7149
imp 7150 707
imp 7151 89
imp 7152 89
imp 387 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 6603
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 6613 2710
imp 2703 7167
imp 7168 89
imp 7166 7169
imp 7170 89
imp 7171 89
imp 7147 7172
imp 7173 89
imp 7174 89
imp 7146 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 2633 753
imp 530 2660
all 7182
all 7183
imp 7184 566
imp 7185 89
imp 7186 89
imp 387 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 720
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 730 2710
imp 2703 7201
imp 7202 89
imp 7200 7203
imp 7204 89
imp 7205 89
imp 1772 7206
imp 7207 89
imp 7208 89
imp 7181 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 2477
imp 7180 7215
imp 7145 7216
all 7217
all 7218
all 7219
imp 207 7220
imp 1036 7221
imp 2224 7222
imp 2747 799
imp 997 2771
all 7225
all 7226
imp 7227 1017
imp 7228 89
imp 7229 89
imp 387 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 2406
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 2374 2821
imp 2814 7244
imp 7245 89
imp 7243 7246
imp 7247 89
imp 7248 89
imp 2404 7249
imp 7250 89
imp 7251 89
imp 7224 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 2747 664
imp 671 2771
all 7259
all 7260
imp 7261 707
imp 7262 89
imp 7263 89
imp 387 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 1030
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 1036 2821
imp 2814 7278
imp 7279 89
imp 7277 7280
imp 7281 89
imp 7282 89
imp 2426 7283
imp 7284 89
imp 7285 89
imp 7258 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 2747 753
imp 5799 566
imp 7293 89
imp 7294 89
imp 387 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 720
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 730 2821
imp 2814 7309
imp 7310 89
imp 7308 7311
imp 7312 89
imp 7313 89
imp 1772 7314
imp 7315 89
imp 7316 89
imp 7292 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 2477
imp 7291 7323
imp 7257 7324
all 7325
all 7326
all 7327
imp 207 7328
imp 2403 7329
imp 6580 7330
all 7331
spec 2488 255 2540
spec 7332 142 7333
spec 7223 127 7334
mp 2500 7335 2540
mp 730 7336 2540
mp 844 7337 2540
spec 7119 17 7338
spec 6998 5 7339
spec 6888 1 7340
mp 2501 2540 2540
intro 7342
intro 7343
mp 2505 2540 7344
intro 7345
dne 7346
mp 2500 7347 2540
mp 2425 7341 7348
mp 2507 2540 2540
intro 7350
intro 7351
mp 2510 2540 7352
intro 7353
dne 7354
mp 2500 7355 2540
mp 2445 7349 7356
mp 2512 2540 2540
intro 7358
intro 7359
mp 2515 2540 7360
intro 7361
dne 7362
mp 2500 7363 2540
mp 2476 7357 7364
mp 2477 2540 7365
intro 7366
mp 2502 6774 7367
intro 7368
dne 7369
intro 7370
intro 7371
intro 7372
gen 7373
gen 7374
gen 7375
intro 7376
intro 7377
gen 7378
gen 7379
gen 7380
mp 2527 6737 7381
intro 7382
= 127 18
imp 6478 664
imp 671 6496
all 7386
all 7387
imp 7388 707
imp 7389 89
imp 7390 89
imp 387 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 1030
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 6873
imp 7405 89
imp 7406 89
imp 2426 7407
imp 7408 89
imp 7409 89
imp 7385 7410
imp 7411 89
imp 7412 89
all 7413
= 142 2322
imp 7005 753
imp 7095 7022
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 7037
imp 7422 89
imp 7423 89
imp 7416 7424
imp 7425 89
imp 7426 89
imp 7080 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
+ 142 127
= 1 7433
imp 7432 7434
imp 6478 2323
imp 6776 2323
imp 2332 6496
all 7438
all 7439
imp 7440 2353
imp 7441 89
imp 7442 89
imp 387 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
= 2365 6792
imp 7452 89
imp 7451 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
= 3065 69
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 6800 7463
imp 6519 7464
imp 7465 89
imp 7458 7466
imp 7467 89
imp 7468 89
imp 7437 7469
imp 7470 89
imp 7471 89
imp 7436 7472
imp 7473 89
= 7433 0
imp 6585 7475
imp 6890 7475
+ 801 672
= 184 7478
imp 7479 89
all 7480
imp 7481 89
imp 7482 2580
all 7483
all 7484
+ 531 479
s 7486
* 7487 5
s 7488
= 416 7489
imp 7490 89
all 7491
imp 7492 89
* 1 7489
+ 7494 127
= 17 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7493 7500
imp 7501 89
imp 7502 89
imp 7485 7503
imp 7504 89
imp 7505 89
imp 387 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 6907
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 6916
imp 7520 89
imp 7521 89
imp 7477 7522
imp 7523 89
imp 7524 89
imp 7476 7525
imp 7526 89
= 3072 0
imp 7528 753
* 801 672
= 64 7530
imp 7531 89
imp 7195 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7528 89
imp 7538 2710
imp 2703 7539
imp 7540 89
imp 7537 7541
imp 7542 89
imp 7543 89
imp 7529 7544
imp 7545 89
imp 7546 89
imp 7181 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
+ 255 142
= 1 7553
imp 7552 7554
all 7555
imp 7527 7556
= 7530 0
imp 7558 753
= 64 3032
imp 7560 89
imp 7303 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7558 89
imp 7567 2821
imp 2814 7568
imp 7569 89
imp 7566 7570
imp 7571 89
imp 7572 89
imp 7559 7573
imp 7574 89
imp 7575 89
imp 7292 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
imp 7581 1819
all 7582
imp 7429 7583
all 7584
imp 7195 1634
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 1586 2710
imp 2703 7591
imp 7592 89
imp 7590 7593
imp 7594 89
imp 7595 89
imp 925 7596
imp 7597 89
imp 7598 89
imp 7181 7599
imp 7600 89
imp 3386 720
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 730 2963
imp 2956 7607
imp 7608 89
imp 7606 7609
imp 7610 89
imp 7611 89
imp 1772 7612
imp 7613 89
imp 7614 89
imp 3651 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 1819
all 7621
imp 7601 7622
all 7623
all 7624
spec 1825 479 2540
spec 7625 2366 7626
spec 7585 2322 7627
spec 7557 59 7628
= 832 479
imp 7630 89
imp 6830 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
= 3065 17
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 6259 7641
imp 6519 7642
imp 7643 89
imp 7636 7644
imp 7645 89
imp 7646 89
imp 6816 7647
imp 7648 89
imp 7649 89
imp 6815 7650
imp 7651 89
= 59 801
imp 7653 89
all 7654
imp 7655 89
imp 652 3168
imp 7656 7657
all 7658
imp 7659 89
imp 6612 7660
imp 7661 89
imp 6585 666
imp 2546 666
imp 6041 3452
imp 7665 89
imp 7666 89
imp 387 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
= 578 531
imp 7676 89
imp 7675 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
= 3121 127
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 2547 7687
imp 6612 7688
imp 7689 89
imp 7682 7690
imp 7691 89
imp 7692 89
imp 7664 7693
imp 7694 89
imp 7695 89
imp 7663 7696
imp 7697 89
imp 6601 6253
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 6982
imp 7704 89
imp 7705 89
imp 6816 7706
imp 7707 89
imp 7708 89
imp 6586 7709
imp 7710 89
* 1 163
= 7712 3070
imp 7713 89
imp 7514 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
= 3121 163
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 6913 7724
imp 6612 7725
imp 7726 89
imp 7719 7727
imp 7728 89
imp 7729 89
imp 7477 7730
imp 7731 89
imp 7732 89
imp 7476 7733
imp 7734 89
imp 7711 7735
imp 7698 7736
imp 6259 7737
imp 2547 7738
imp 7662 7739
imp 7003 992
imp 2727 992
imp 4549 5208
imp 7743 89
imp 7744 89
imp 387 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
= 832 672
imp 7754 89
imp 7753 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
= 7029 17
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 6332 7765
imp 2617 7766
imp 7767 89
imp 7760 7768
imp 7769 89
imp 7770 89
imp 7742 7771
imp 7772 89
imp 7773 89
imp 7741 7774
imp 7775 89
imp 7003 666
imp 3432 2861
all 7778
all 7779
imp 7780 3452
imp 7781 89
imp 7782 89
imp 387 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 6284
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 7103
imp 7797 89
imp 7798 89
imp 7664 7799
imp 7800 89
imp 7801 89
imp 7777 7802
imp 7803 89
= 7553 0
imp 7003 7805
imp 7005 7805
+ 1712 801
= 184 7808
imp 7809 89
all 7810
imp 7811 89
imp 7812 2861
all 7813
all 7814
s 2328
* 7816 5
s 7817
= 416 7818
imp 7819 89
all 7820
imp 7821 89
* 1 7818
+ 7823 127
= 17 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 7822 7829
imp 7830 89
imp 7831 89
imp 7815 7832
imp 7833 89
imp 7834 89
imp 387 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
= 2365 3072
imp 7844 89
imp 7843 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
= 7029 69
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
imp 7028 7855
imp 2617 7856
imp 7857 89
imp 7850 7858
imp 7859 89
imp 7860 89
imp 7807 7861
imp 7862 89
imp 7863 89
imp 7806 7864
imp 7865 89
imp 7804 7866
imp 7776 7867
imp 2547 7868
imp 6332 7869
imp 2628 7870
all 7871
imp 2634 3544
= 832 801
imp 7874 89
imp 4612 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
= 2705 17
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 6613 7885
imp 2703 7886
imp 7887 89
imp 7880 7888
imp 7889 89
imp 7890 89
imp 7873 7891
imp 7892 89
imp 7893 89
imp 6067 7894
imp 7895 89
imp 7161 6326
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 6332 2710
imp 2703 7902
imp 7903 89
imp 7901 7904
imp 7905 89
imp 7906 89
imp 6324 7907
imp 7908 89
imp 7909 89
imp 7146 7910
imp 7911 89
+ 392 17
= 7913 0
imp 2633 7914
imp 7528 7914
+ 2231 531
= 184 7917
imp 7918 89
all 7919
imp 7920 89
imp 7921 2660
all 7922
all 7923
+ 801 392
s 7925
* 7926 5
s 7927
= 416 7928
imp 7929 89
all 7930
imp 7931 89
* 1 7928
+ 7933 127
= 17 7934
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 7932 7939
imp 7940 89
imp 7941 89
imp 7924 7942
imp 7943 89
imp 7944 89
imp 387 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
= 2365 7530
imp 7954 89
imp 7953 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
= 2705 69
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 7538 7965
imp 2703 7966
imp 7967 89
imp 7960 7968
imp 7969 89
imp 7970 89
imp 7916 7971
imp 7972 89
imp 7973 89
imp 7915 7974
imp 7975 89
imp 7912 7976
imp 7896 7977
imp 6332 7978
imp 6613 7979
imp 2742 7980
all 7981
all 7982
= 832 1712
imp 7984 89
imp 7238 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
= 2816 17
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 2542 7995
imp 2814 7996
imp 7997 89
imp 7990 7998
imp 7999 89
imp 8000 89
imp 6666 8001
imp 8002 89
imp 8003 89
imp 7224 8004
imp 8005 89
imp 7272 6603
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 6613 2821
imp 2814 8012
imp 8013 89
imp 8011 8014
imp 8015 89
imp 8016 89
imp 7147 8017
imp 8018 89
imp 8019 89
imp 7258 8020
imp 8021 89
imp 2747 2323
imp 7558 2323
imp 2332 2771
all 8025
all 8026
imp 8027 2353
imp 8028 89
imp 8029 89
imp 387 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
= 2365 3032
imp 8039 89
imp 8038 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
= 2816 69
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 7567 8050
imp 2814 8051
imp 8052 89
imp 8045 8053
imp 8054 89
imp 8055 89
imp 8024 8056
imp 8057 89
imp 8058 89
imp 8023 8059
imp 8060 89
imp 8022 8061
imp 8006 8062
imp 6613 8063
imp 2542 8064
imp 2905 8065
all 8066
all 8067
all 8068
imp 2910 799
imp 997 2930
all 8071
all 8072
imp 8073 1017
imp 8074 89
imp 8075 89
imp 387 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
= 832 2231
imp 8085 89
imp 8084 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
= 2958 17
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
imp 2538 8096
imp 2956 8097
imp 8098 89
imp 8091 8099
imp 8100 89
imp 8101 89
imp 5678 8102
imp 8103 89
imp 8104 89
imp 8070 8105
imp 8106 89
imp 2944 720
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 7609
imp 8113 89
imp 8114 89
imp 667 8115
imp 8116 89
imp 8117 89
imp 2911 8118
imp 8119 89
imp 2910 2323
* 1712 142
= 8122 0
imp 8123 2323
imp 2332 2930
all 8125
all 8126
imp 8127 2353
imp 8128 89
imp 8129 89
imp 387 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
* 2231 255
= 2365 8139
imp 8140 89
imp 8138 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8123 89
= 2958 69
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 8147 8152
imp 2956 8153
imp 8154 89
imp 8146 8155
imp 8156 89
imp 8157 89
imp 8124 8158
imp 8159 89
imp 8160 89
imp 8121 8161
imp 8162 89
imp 8120 8163
imp 8107 8164
imp 730 8165
imp 2538 8166
imp 3691 8167
all 8168
all 8169
all 8170
all 8171
imp 5775 2263
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
= 3760 17
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 1036 8182
imp 3759 8183
imp 8184 89
imp 8177 8185
imp 8186 89
imp 8187 89
imp 993 8188
imp 8189 89
imp 8190 89
imp 5760 8191
imp 8192 89
imp 3802 720
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 730 3765
imp 3759 8199
imp 8200 89
imp 8198 8201
imp 8202 89
imp 8203 89
imp 667 8204
imp 8205 89
imp 8206 89
imp 3786 8207
imp 8208 89
imp 3696 2323
imp 2332 3719
all 8211
all 8212
imp 8213 2353
imp 8214 89
imp 8215 89
imp 387 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 2368
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
= 3760 69
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 2374 8234
imp 3759 8235
imp 8236 89
imp 8229 8237
imp 8238 89
imp 8239 89
imp 2327 8240
imp 8241 89
imp 8242 89
imp 8210 8243
imp 8244 89
imp 8209 8245
imp 8193 8246
imp 730 8247
imp 1036 8248
imp 3885 8249
all 8250
all 8251
all 8252
all 8253
all 8254
spec 2401 479 2540
spec 8255 392 8256
spec 8172 255 8257
spec 8069 127 8258
spec 7983 17 8259
spec 7872 5 8260
spec 7740 1 8261
mp 6580 8262 2540
mp 6259 8263 2540
mp 1036 8264 2540
mp 7652 8265 2540
mp 7412 8266 2540
mp 7474 7629 8267
spec 7435 142 8268
mp 6927 8269 2540
mp 7415 2540 8270
intro 8271
gen 8272
mp 7414 2540 8273
intro 8274
dne 8275
mp 7384 2540 8276
intro 8277
gen 8278
mp 2444 2540 8279
intro 8280
dne 8281
intro 8282
intro 8283
intro 8284
gen 8285
gen 8286
gen 8287
intro 8288
intro 8289
intro 8290
gen 8291
gen 8292
gen 8293
mp 2489 7383 8294
intro 8295
imp 6478 7475
imp 6776 7475
imp 7482 6496
all 8299
all 8300
imp 8301 7503
imp 8302 89
imp 8303 89
imp 387 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
= 4933 6792
imp 8313 89
imp 8312 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
= 3065 934
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 6800 8324
imp 6519 8325
imp 8326 89
imp 8319 8327
imp 8328 89
imp 8329 89
imp 8298 8330
imp 8331 89
imp 8332 89
imp 8297 8333
imp 8334 89
imp 6830 2263
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 1036 7641
imp 6519 8341
imp 8342 89
imp 8340 8343
imp 8344 89
imp 8345 89
imp 993 8346
imp 8347 89
imp 8348 89
imp 6815 8349
imp 8350 89
imp 6585 7805
imp 6890 7805
imp 7812 2580
all 8354
all 8355
imp 8356 7832
imp 8357 89
imp 8358 89
imp 387 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
* 1 896
= 8368 3070
imp 8369 89
imp 8367 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
= 3121 896
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 6913 8380
imp 6612 8381
imp 8382 89
imp 8375 8383
imp 8384 89
imp 8385 89
imp 8353 8386
imp 8387 89
imp 8388 89
imp 8352 8389
imp 8390 89
= 372 51
imp 8392 89
all 8393
imp 8394 89
spec 196 51 2540
= 6999 5
imp 8397 89
all 8398
imp 8399 89
= 372 5
imp 8401 89
all 8402
imp 8403 89
imp 8400 8404
imp 2617 8405
= 372 17
imp 8407 89
all 8408
imp 8409 89
imp 123 8404
imp 8410 8411
all 8412
spec 140 371 2540
spec 8413 531 8414
spec 8406 51 8415
mp 6612 2540 2540
intro 8417
intro 8418
mp 7661 2540 8419
intro 8420
dne 8421
mp 6612 8416 8422
mp 6585 8423 2540
mp 8395 8396 8424
intro 8425
dne 8426
intro 8427
mp 8352 2540 8428
= 0 6792
= 445 3070
imp 8431 89
all 8432
imp 8433 89
spec 2556 6792 2557
= 445 5883
imp 8436 89
all 8437
imp 8438 89
imp 597 8439
imp 5429 8440
spec 604 479 2540
spec 8441 392 8442
imp 2549 89
= 2 531
imp 8445 89
all 8446
imp 8447 89
imp 2555 597
imp 112 8449
spec 225 0 2540
spec 8450 479 8451
spec 112 479 2540
mp 8448 8452 8453
refl 0
law 8455
subst 206 0 479 2540 8456
mp 2546 2540 8457
intro 8458
mp 8444 8454 8459
mp 2553 8443 8460
= 0 392
imp 8462 89
= 2 479
imp 8464 89
all 8465
imp 8466 89
spec 8450 392 8451
spec 112 392 2540
mp 8467 8468 8469
subst 206 0 392 2540 8456
mp 3544 2540 8471
intro 8472
mp 8463 8470 8473
mp 4994 8461 8474
mp 8434 8435 8475
= 1 3070
refl 6792
law 8478
subst 8477 6792 0 2540 8479
mp 8430 8476 8480
intro 8481
mp 6890 8482 2540
intro 8483
dne 8484
intro 8485
mp 8353 2540 8486
s 896
+ 8488 1
= 8489 7489
imp 8490 89
all 8491
imp 8492 89
+ 7494 896
= 17 8494
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
imp 8493 8499
imp 8500 89
imp 8501 89
imp 8301 8502
imp 8503 89
imp 8504 89
imp 387 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
* 59 934
= 8514 6792
imp 8515 89
imp 8513 8516
imp 8517 89
spec 8373 59 2540
= 1517 7818
imp 8520 89
all 8521
imp 8522 89
+ 7823 1515
= 17 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8523 8529
imp 8530 89
imp 8531 89
imp 8356 8532
imp 8533 89
imp 8534 89
imp 387 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 7675 8543
imp 609 2861
all 8545
all 8546
imp 8547 627
imp 8548 89
imp 8549 89
imp 387 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
+ 2231 392
= 184 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 2861
all 8564
all 8565
s 3079
+ 8567 1
+ 801 142
s 8569
* 8570 5
s 8571
= 8568 8572
imp 8573 89
all 8574
imp 8575 89
* 1 8572
+ 8577 3079
= 17 8578
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8576 8583
imp 8584 89
imp 8585 89
imp 8566 8586
imp 8587 89
imp 8588 89
imp 387 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8558 8597
all 8598
imp 6780 5331
imp 8600 89
imp 8601 89
imp 387 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 4505 2660
all 8611
all 8612
= 1517 4515
imp 8614 89
all 8615
imp 8616 89
+ 4520 1515
= 17 8618
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 8617 8623
imp 8624 89
imp 8625 89
imp 8613 8626
imp 8627 89
imp 8628 89
imp 387 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 2997 8637
all 8638
all 8639
imp 6905 8640
imp 1511 2771
all 8642
all 8643
imp 8644 1535
imp 8645 89
imp 8646 89
imp 387 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 4500 8655
all 8656
all 8657
imp 8558 8658
all 8659
spec 1552 531 2540
spec 8660 255 8661
spec 8641 5 8662
mp 8610 8663 2540
spec 8599 142 8664
spec 8544 1 8665
mp 6830 8666 2540
mp 8513 2540 8667
* 69 896
= 8669 1
* 5 127
* 8671 832
* 2130 8671
= 8673 1
* 479 832
* 531 8671
= 8676 3065
refl 8675
law 8678
subst 8677 832 392 2540 8679
* 1 8671
= 8673 8681
refl 8672
law 8683
subst 8682 8671 479 2540 8684
subst 8674 8675 6792 8680 8685
* 5 2135
* 1 8687
= 1 8673
* 1 2135
* 5 8690
* 127 142
* 5 8692
* 17 8693
= 8694 1
* 64 2135
* 4730 1
* 5 70
= 8697 8698
spec 86 1 2540
spec 85 5 8700
spec 8699 2135 8701
* 59 2135
* 69 8692
* 1 8692
= 8704 8705
= 70 832
spec 66 5 2540
spec 8707 1 8708
refl 8703
law 8710
subst 8706 59 64 8709 8711
= 1 8704
spec 3098 1 3099
spec 84 2135 8714
subst 8713 8703 8691 8715 8711
subst 8695 8703 8696 8712 8716
subst 8695 8696 8688 8702 8717
* 127 832
* 5 8719
* 142 8671
* 17 8721
= 8722 70
= 8721 1
* 5 896
= 8725 59
* 1 142
= 731 8727
spec 66 127 2540
spec 8728 17 8729
refl 4933
law 8731
subst 8726 934 2135 8730 8732
* 578 17
* 3090 1
* 5 731
= 8735 8736
spec 85 127 8700
spec 8737 17 8738
* 1114 17
* 906 127
= 8741 578
spec 8728 1 8729
refl 8740
law 8744
subst 8742 1114 578 8743 8745
= 1 8741
* 1935 1
* 255 59
= 8748 8749
all 8750
spec 86 127 2540
spec 8751 1 8752
spec 4752 17 8753
subst 8747 8740 8719 8754 8745
subst 8724 8740 8734 8746 8755
subst 8724 8734 4933 8739 8756
subst 8724 4933 8690 8733 8757
refl 8720
law 8759
subst 8723 8719 8690 8758 8760
* 2130 1
* 17 731
= 8762 8763
spec 3098 127 3099
spec 8764 832 8765
subst 8674 8720 8691 8761 8766
subst 8674 8691 8688 8718 8767
subst 8689 8672 8688 8768 8684
* 64 934
* 4730 896
= 8771 8697
refl 8770
law 8773
subst 8772 934 2135 8730 8774
= 8669 8368
refl 8514
law 8777
subst 8776 59 64 8709 8778
subst 8670 8770 8696 8775 8779
subst 8670 8696 8688 8702 8780
subst 8670 8688 8672 8769 8781
subst 8670 8672 6792 8686 8782
mp 8515 8668 8783
intro 8784
mp 8518 8519 8785
intro 8786
mp 8375 2540 8787
= 3121 142
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
= 7029 255
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
= 7029 1935
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 7034 8803
imp 8798 8804
imp 2628 8805
imp 2710 7965
imp 7885 8807
imp 2742 8808
all 8809
spec 2208 531 2540
spec 8810 127 8811
spec 8806 17 8812
mp 7662 8813 2540
= 8727 531
imp 8815 89
imp 6905 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 2547 8793
imp 6612 8822
imp 8823 89
imp 8821 8824
imp 8825 89
imp 8826 89
imp 6412 8827
imp 8828 89
imp 8829 89
imp 6889 8830
imp 8831 89
imp 7003 3544
imp 4582 2861
all 8834
all 8835
imp 8836 4601
imp 8837 89
imp 8838 89
imp 387 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8847 6326
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 7068
imp 8853 89
imp 8854 89
imp 6480 8855
imp 8856 89
imp 8857 89
imp 8833 8858
imp 8859 89
imp 8860 7067
imp 2634 753
imp 7195 6603
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 7169
imp 8868 89
imp 8869 89
imp 8862 8870
imp 8871 89
imp 8872 89
imp 7181 8873
imp 8874 89
imp 8875 7168
all 8876
imp 7303 1634
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 1586 2821
imp 2814 8883
imp 8884 89
imp 8882 8885
imp 8886 89
imp 8887 89
imp 925 8888
imp 8889 89
imp 8890 89
imp 7292 8891
imp 8892 89
imp 8893 8884
all 8894
all 8895
spec 1660 531 2540
spec 8896 479 8897
spec 8877 255 8898
spec 8861 127 8899
mp 8832 8900 2540
mp 6612 8901 8422
mp 2547 8902 2540
mp 8793 8814 8903
= 578 479
imp 8905 89
imp 7675 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 6259 7687
imp 6612 8912
imp 8913 89
imp 8911 8914
imp 8915 89
imp 8916 89
imp 6237 8917
imp 8918 89
imp 8919 89
imp 7663 8920
imp 8921 89
imp 7753 6284
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 7103
imp 8928 89
imp 8929 89
imp 6412 8930
imp 8931 89
imp 8932 89
imp 7741 8933
imp 8934 89
imp 8935 7102
imp 2727 753
imp 7195 6326
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 7904
imp 8943 89
imp 8944 89
imp 8937 8945
imp 8946 89
imp 8947 89
imp 7181 8948
imp 8949 89
imp 8950 7903
all 8951
spec 8896 392 8897
spec 8952 142 8953
spec 8936 17 8954
mp 8922 8955 2540
mp 6612 8956 8422
mp 6259 8957 2540
mp 7687 8904 8958
intro 8959
intro 8960
mp 8382 8788 8961
intro 8962
mp 8385 8487 8963
intro 8964
mp 8388 8429 8965
intro 8966
intro 8967
mp 2262 2540 2540
intro 8969
intro 8970
mp 8336 2540 8971
intro 8972
dne 8973
mp 2262 8968 8974
intro 8975
mp 6830 2540 2540
intro 8977
intro 8978
mp 8336 2540 8979
intro 8980
dne 8981
mp 6830 8976 8982
intro 8983
mp 8337 8984 2540
mp 8391 2540 8985
intro 8986
gen 8987
mp 8339 2540 8988
intro 8989
dne 8990
intro 8991
mp 8342 2540 2540
intro 8993
intro 8994
mp 8344 2540 8995
intro 8996
dne 8997
mp 8342 8992 8998
intro 8999
mp 8340 2540 2540
intro 9001
intro 9002
mp 8344 2540 9003
intro 9004
dne 9005
mp 8340 9000 9006
intro 9007
mp 8345 2540 2540
intro 9009
intro 9010
mp 8347 2540 9011
intro 9012
dne 9013
mp 8345 9008 9014
intro 9015
mp 993 2540 2540
intro 9017
intro 9018
mp 8347 2540 9019
intro 9020
dne 9021
mp 993 9016 9022
intro 9023
mp 8348 2540 2540
intro 9025
intro 9026
mp 8350 2540 9027
intro 9028
dne 9029
mp 8348 9024 9030
intro 9031
mp 6815 2540 2540
intro 9033
intro 9034
mp 8350 2540 9035
intro 9036
dne 9037
mp 6815 9032 9038
intro 9039
mp 8351 9040 2540
intro 9041
mp 2264 2540 8971
intro 9043
dne 9044
mp 2262 9042 9045
intro 9046
mp 2261 2540 2540
intro 9048
intro 9049
mp 2264 2540 9050
intro 9051
dne 9052
mp 2261 9047 9053
intro 9054
mp 2265 9055 2540
mp 8335 2540 9056
intro 9057
gen 9058
mp 2267 2540 9059
intro 9060
dne 9061
intro 9062
mp 2276 2540 2540
intro 9064
intro 9065
mp 2278 2540 9066
intro 9067
dne 9068
mp 2276 9063 9069
intro 9070
mp 2268 2540 2540
intro 9072
intro 9073
mp 2278 2540 9074
intro 9075
dne 9076
mp 2268 9071 9077
intro 9078
mp 2279 2540 2540
intro 9080
intro 9081
mp 2281 2540 9082
intro 9083
dne 9084
mp 2279 9079 9085
intro 9086
mp 2281 2540 9019
intro 9088
dne 9089
mp 993 9087 9090
intro 9091
mp 2282 2540 2540
intro 9093
intro 9094
mp 2284 2540 9095
intro 9096
dne 9097
mp 2282 9092 9098
intro 9099
mp 2230 2540 2540
intro 9101
intro 9102
mp 2284 2540 9103
intro 9104
dne 9105
mp 2230 9100 9106
intro 9107
mp 2285 9108 2540
intro 9109
intro 9110
intro 9111
intro 9112
intro 9113
gen 9114
gen 9115
gen 9116
gen 9117
gen 9118
gen 9119
gen 9120
mp 2402 8296 9121
intro 9122
imp 1122 1487
imp 1487 1122
imp 9125 89
imp 9124 9126
imp 651 2174
all 9128
imp 983 441
imp 1144 9130
all 9131
= 59 161
imp 9133 89
all 9134
imp 9135 89
imp 9136 1144
imp 1144 9136
imp 9138 89
imp 9137 9139
imp 9140 89
imp 9132 9141
all 9142
spec 2200 5 2540
spec 9143 1 9144
spec 2198 17 9145
mp 987 2540 2540
intro 9147
intro 9148
mp 989 2540 9149
intro 9150
dne 9151
spec 986 1 9152
mp 651 9153 2540
mp 652 9154 2540
subst 651 1 127 9155 2540
mp 1992 2540 9156
intro 9157
dne 9158
intro 9159
intro 9160
gen 9161
mp 9129 9146 9162
mp 9124 2540 2540
intro 9164
intro 9165
mp 9127 9163 9166
intro 9167
dne 9168
mp 1122 9169 2540
mp 1487 2540 9170
intro 9171
intro 9172
intro 9173
intro 9174
gen 9175
gen 9176
gen 9177
mp 2209 9123 9178
intro 9179
imp 2139 1144
imp 1144 2139
imp 9182 89
imp 9181 9183
= 59 8692
imp 9185 89
all 9186
imp 9187 89
imp 9188 1226
imp 1226 9188
imp 9190 89
imp 9189 9191
imp 9192 89
imp 9132 9193
imp 9136 651
imp 651 9136
imp 9196 89
imp 9195 9197
imp 9198 89
imp 2176 9199
all 9200
spec 2188 5 2540
spec 9201 17 9202
spec 9194 1 9203
mp 2192 9204 2540
mp 9181 2540 2540
intro 9206
intro 9207
mp 9184 9205 9208
intro 9209
dne 9210
subst 1483 69 4730 4743 2540
mp 2139 9211 9212
intro 9213
mp 2193 2540 9214
= 70 127
imp 9216 89
all 9217
imp 9218 89
= 70 163
imp 9220 89
all 9221
imp 9222 89
imp 9219 9223
spec 1125 1 2540
spec 1124 5 9225
spec 9224 17 9226
mp 1144 9227 2540
subst 1483 4730 69 6717 9228
intro 9229
mp 2194 9215 9230
intro 9231
intro 9232
gen 9233
gen 9234
gen 9235
mp 2201 9180 9236
intro 9237
* 17 51
spec 53 17 2540
= 59 163
imp 9241 89
all 9242
imp 9243 89
imp 1226 2161
imp 1144 9245
all 9246
imp 9247 89
imp 2157 9248
imp 9249 89
imp 9250 89
imp 97 9251
imp 9252 89
= 55 127
imp 9254 89
all 9255
imp 9256 89
imp 651 2161
imp 1226 9258
all 9259
imp 9260 89
imp 9257 9261
imp 9262 89
imp 9263 89
imp 2157 9264
imp 9265 89
= 59 896
imp 9267 89
all 9268
imp 9269 89
* 142 51
= 59 9271
imp 9272 89
all 9273
imp 9274 89
imp 9270 9275
imp 9136 9276
imp 9266 9277
= 55 142
imp 9279 89
all 9280
imp 9281 89
imp 983 2161
imp 651 9283
all 9284
imp 9285 89
imp 9282 9286
imp 9287 89
imp 9288 89
imp 9257 9289
imp 9290 89
= 59 9239
imp 9292 89
all 9293
imp 9294 89
imp 2134 9295
imp 2139 9296
imp 9291 9297
all 9298
imp 2115 651
imp 983 9300
all 9301
imp 9302 89
imp 2107 9303
imp 9304 89
imp 9305 89
imp 2111 9306
imp 9307 89
imp 2129 2139
imp 2134 9309
imp 9308 9310
all 9311
all 9312
spec 2146 1 2540
spec 2145 5 9314
spec 9313 51 9315
spec 9299 17 9316
spec 9278 1 9317
spec 2172 1 2540
spec 2171 5 9319
mp 2176 9320 2540
mp 9253 9318 9321
= 832 70
spec 9242 17 2540
= 1 163
spec 4741 1 4742
refl 70
law 9327
subst 9325 70 832 9326 9328
mp 9323 9324 9329
intro 9330
mp 9244 9322 9331
mp 2180 9332 2540
subst 1483 9239 17 9240 9333
intro 9334
mp 2181 2540 9335
= 70 142
imp 9337 89
all 9338
imp 9339 89
= 70 906
imp 9341 89
all 9342
imp 9343 89
imp 9340 9344
spec 1124 17 9225
spec 9345 5 9346
mp 1226 9347 2540
intro 9348
mp 2182 9336 9349
intro 9350
intro 9351
gen 9352
gen 9353
gen 9354
mp 2189 9238 9355
intro 9356
spec 97 5 2540
mp 2157 2540 9358
spec 97 1 2540
mp 97 2540 9360
spec 2149 1 2540
spec 2148 51 9362
spec 9128 1 2540
mp 1226 9364 2540
mp 1144 9365 2540
mp 441 9363 9366
intro 9367
intro 9368
gen 9369
mp 2164 9361 9370
intro 9371
mp 2167 9359 9372
intro 9373
intro 9374
gen 9375
gen 9376
mp 2173 9357 9377
intro 9378
spec 92 5 2540
subst 1487 5 1 2540 9380
intro 9381
gen 9382
gen 9383
mp 2150 9379 9384
intro 9385
= 59 4721
imp 9387 89
all 9388
imp 9389 89
= 59 1444
imp 9391 89
all 9392
imp 9393 89
* 142 479
= 59 9395
imp 9396 89
all 9397
imp 9398 89
* 142 392
= 59 9400
imp 9401 89
all 9402
imp 9403 89
imp 9404 1144
imp 9399 9405
all 9406
imp 9407 89
imp 9394 9408
imp 9409 89
imp 9410 89
imp 9390 9411
imp 9412 89
imp 9413 89
all 9414
* 255 531
= 59 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 1887
all 9421
imp 9422 89
imp 1144 9423
imp 9424 89
imp 9425 89
imp 9399 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
spec 2098 3090 2540
spec 9431 8671 9432
= 70 8692
imp 9434 89
all 9435
imp 9436 89
= 1114 1444
imp 9438 89
all 9439
imp 9440 89
= 1114 4721
imp 9442 89
all 9443
imp 9444 89
mp 9410 2540 2540
intro 9446
intro 9447
mp 9412 2540 9448
intro 9449
dne 9450
mp 9407 2540 2540
intro 9452
intro 9453
mp 9409 9451 9454
intro 9455
dne 9456
spec 9406 17 9457
= 2125 2125
spec 9443 255 2540
refl 2125
law 9461
mp 9459 9460 9462
intro 9463
mp 9445 9458 9464
= 2130 2130
spec 9439 142 2540
refl 2130
law 9468
mp 9466 9467 9469
intro 9470
mp 9441 9465 9471
= 1114 4716
imp 9473 89
all 9474
imp 9475 89
= 70 4716
imp 9477 89
all 9478
imp 9479 89
imp 1487 735
imp 1992 9481
imp 1483 1040
imp 849 9483
all 9484
spec 1491 17 2540
spec 9485 5 9486
spec 9482 8692 9487
= 1114 9400
imp 9489 89
all 9490
imp 9491 89
= 1114 9395
imp 9493 89
all 9494
imp 9495 89
* 255 479
= 59 9497
imp 9498 89
all 9499
imp 9500 89
imp 9501 1226
imp 9420 9502
= 70 9400
imp 9504 89
all 9505
imp 9506 89
all 9503
imp 9508 89
imp 9507 9509
= 70 9395
imp 9511 89
all 9512
imp 9513 89
imp 9510 89
imp 9515 89
imp 9514 9516
mp 9515 2540 2540
intro 9518
intro 9519
mp 9517 2540 9520
intro 9521
dne 9522
mp 9508 2540 2540
intro 9524
intro 9525
mp 9510 9523 9526
intro 9527
dne 9528
spec 9503 17 9529
mp 9496 9530 2540
mp 9492 9531 2540
mp 1118 9488 9532
= 59 4726
imp 9534 89
all 9535
imp 9536 89
= 3066 1935
imp 9538 89
all 9539
imp 9540 89
imp 1483 9541
= 4792 4859
imp 9543 89
all 9544
imp 9545 89
imp 1483 9546
all 9547
spec 2102 127 2540
spec 9548 1 9549
spec 9542 142 9550
imp 2493 2115
imp 2217 9552
= 845 392
imp 9554 89
all 9555
imp 9556 89
all 9553
imp 9558 89
imp 9557 9559
= 845 479
imp 9561 89
all 9562
imp 9563 89
imp 9560 89
imp 9565 89
imp 9564 9566
mp 9565 2540 2540
intro 9568
intro 9569
mp 9567 2540 9570
intro 9571
dne 9572
mp 9558 2540 2540
intro 9574
intro 9575
mp 9560 9573 9576
intro 9577
dne 9578
spec 9553 1 9579
= 4750 9395
imp 9581 89
all 9582
imp 9583 89
imp 9541 1483
imp 730 9585
imp 9546 1483
imp 1036 9587
all 9588
spec 1595 127 2540
spec 9589 1 9590
spec 9586 392 9591
mp 844 9592 2540
subst 5649 1114 5 2540 5862
mp 9514 2540 2540
intro 9595
intro 9596
mp 9517 2540 9597
intro 9598
dne 9599
subst 9420 5 1114 9594 9600
mp 9584 9593 9601
mp 2493 9580 9602
= 4750 9400
imp 9604 89
all 9605
imp 9606 89
spec 9586 255 9591
mp 844 9608 2540
mp 9507 2540 2540
intro 9610
intro 9611
mp 9510 9523 9612
intro 9613
dne 9614
subst 9501 5 1114 9594 9615
mp 9607 9609 9616
mp 2115 9603 9617
mp 983 9551 9618
subst 9537 1114 5 2540 9619
mp 9480 9533 9620
mp 9476 2540 9621
intro 9622
gen 9623
mp 1486 9472 9624
intro 9625
dne 9626
mp 9437 2540 9627
intro 9628
gen 9629
mp 9415 9433 9630
intro 9631
dne 9632
mp 2139 2540 9633
intro 9634
= 1 2135
= 578 0
subst 9637 0 5 6362 6384
refl 4730
law 9639
subst 9636 4730 0 9638 9640
spec 102 1 2540
subst 1483 0 4730 9641 9642
mp 2139 2540 9643
intro 9644
mp 2403 9635 9645
intro 9646
dne 9647
intro 9648
intro 9649
intro 9650
gen 9651
gen 9652
gen 9653
gen 9654
gen 9655
mp 2147 9386 9656
intro 9657
* 896 1
= 9659 161
imp 9660 89
all 9661
imp 9662 89
spec 9661 1 2540
* 896 5
= 9665 1
* 142 163
= 9667 731
refl 4748
law 9669
subst 9668 70 5 2540 9670
= 1 9667
= 9667 1
subst 9668 70 832 9326 9670
subst 9673 8719 8690 8758 9674
subst 9672 4748 8690 9675 9670
* 8692 5
= 9677 1
* 17 578
* 127 3090
= 9680 1
* 832 127
* 8671 1
* 5 1114
= 9683 9684
spec 85 17 8700
spec 9685 127 9686
* 70 127
* 163 142
= 9689 8727
refl 9688
law 9691
subst 9690 70 832 9326 9692
= 1 9689
spec 4753 1 4754
spec 3097 127 9695
subst 9694 9688 9679 9696 9692
subst 9681 9688 9682 9693 9697
subst 9681 9682 8690 9687 9698
* 127 906
= 9700 1114
refl 4733
law 9702
subst 9701 1114 578 8743 9703
* 8692 1
* 127 731
= 9705 9706
spec 4753 127 4754
spec 9707 1 9708
subst 9678 4733 9679 9704 9709
subst 9678 9679 8690 9699 9710
= 9665 64
refl 1587
law 9713
subst 9712 934 2135 8730 9714
subst 9666 4732 8690 9711 9715
subst 9666 8690 4748 9676 9716
subst 9666 4748 163 9671 9717
mp 1588 9664 9718
intro 9719
mp 9663 2540 9720
intro 9721
gen 9722
mp 1482 2540 9723
intro 9724
dne 9725
intro 9726
gen 9727
gen 9728
gen 9729
mp 2103 9658 9730
intro 9731
= 25 17
imp 9733 89
all 9734
imp 9735 89
= 128 127
imp 9737 89
all 9738
imp 9739 89
imp 983 1887
all 9741
imp 9742 89
imp 1144 9743
imp 9744 89
imp 9745 89
imp 651 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9740 9751
= 25 142
imp 9753 89
all 9754
imp 9755 89
imp 9756 2093
all 9757
spec 2096 5 2540
spec 9758 5 9759
spec 9752 1 9760
spec 107 5 2540
mp 9736 9761 9762
gen 9763
gen 9764
mp 2099 9732 9765
intro 9766
= 25 276
imp 9768 89
all 9769
imp 9770 89
imp 9771 2093
all 9772
all 9773
imp 2096 9774
all 9775
= 25 0
imp 9777 89
all 9778
imp 9779 89
imp 9780 2093
all 9781
all 9782
ind 2096
imp 1226 1832
all 9785
imp 9786 89
imp 92 9787
imp 9788 89
imp 9789 89
imp 1144 9790
imp 9791 89
spec 2091 1 2540
= 70 17
imp 9794 89
all 9795
imp 9796 89
imp 1226 1226
imp 1144 9798
all 9799
imp 9800 89
imp 9797 9801
imp 9802 89
imp 9803 89
imp 1483 9804
imp 9805 89
spec 1830 5 2540
mp 9780 9807 2540
subst 1819 5 0 9808 6361
spec 1840 1 2540
subst 9806 0 5 9809 9810
mp 9792 9793 9811
intro 9812
intro 9813
gen 9814
gen 9815
mp 9783 9784 9816
imp 664 5651
= 1852 17
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 969 9823
imp 9824 89
imp 929 9825
imp 9826 89
imp 9818 9827
imp 9828 89
imp 9829 89
all 9830
spec 1885 1 2540
spec 1884 5 9832
imp 2084 89
all 9834
imp 9835 89
imp 2018 89
all 9837
= 25 255
imp 9839 89
all 9840
imp 9841 89
imp 9842 2093
= 25 392
imp 9844 89
all 9845
imp 9846 89
imp 9847 2093
all 9848
spec 9849 1 2540
spec 9843 17 9850
= 7 253
imp 9852 89
all 9853
imp 9854 89
spec 1128 1 2540
spec 1127 127 9856
= 128 253
imp 9858 89
all 9859
imp 9860 89
imp 1342 201
imp 2064 9862
= 416 17
imp 9864 89
all 9865
imp 9866 89
= 416 5
imp 9868 89
all 9869
imp 9870 89
imp 123 9871
imp 9867 9872
all 9873
spec 140 208 2540
spec 9874 17 9875
spec 9863 276 9876
mp 9826 2540 2540
intro 9878
intro 9879
mp 9828 2540 9880
intro 9881
dne 9882
= 0 17
imp 9884 89
= 2 127
imp 9886 89
all 9887
imp 9888 89
spec 8450 17 8451
spec 112 17 2540
mp 9889 9890 9891
subst 206 0 17 2540 8456
mp 664 2540 9893
intro 9894
mp 9885 9892 9895
mp 929 9883 9896
mp 969 2540 2540
intro 9898
intro 9899
mp 9824 9897 9900
intro 9901
dne 9902
mp 969 9877 9903
mp 9861 9904 2540
mp 9855 9857 9905
mp 1182 9851 9906
imp 2115 2002
all 9908
imp 9909 89
imp 651 9910
imp 9911 89
imp 9912 89
imp 983 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
spec 9916 1 2540
= 17 127
imp 666 9920
+ 845 127
= 9922 142
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
imp 895 9927
imp 9928 89
imp 6022 9929
imp 9930 89
imp 9921 9931
imp 9932 89
imp 2115 1144
imp 651 9934
all 9935
imp 9936 89
imp 983 9937
imp 9938 89
imp 9939 89
imp 1226 9940
imp 9941 89
imp 9942 9915
imp 9933 9943
= 5 142
imp 992 9945
+ 1754 17
= 9947 255
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 609 9952
imp 9953 89
imp 4948 9954
imp 9955 89
imp 9946 9956
imp 9957 89
imp 2493 1144
imp 1226 9959
all 9960
imp 9961 89
imp 2115 9962
imp 9963 89
imp 9964 89
imp 1144 9965
imp 9966 89
imp 2493 9934
all 9968
imp 9969 89
imp 983 9970
imp 9971 89
imp 9972 89
imp 2115 9973
imp 9974 89
imp 9967 9975
imp 9958 9976
all 9977
imp 3544 2059
+ 2269 17
= 9980 127
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
imp 530 9985
imp 9986 89
imp 4994 9987
imp 9988 89
imp 9979 9989
imp 9990 89
imp 2217 1144
imp 1226 9992
all 9993
imp 9994 89
imp 2493 9995
imp 9996 89
imp 9997 89
imp 1144 9998
imp 9999 89
imp 2217 1896
all 10001
imp 10002 89
imp 1226 10003
imp 10004 89
imp 10005 89
imp 2493 10006
imp 10007 89
imp 10000 10008
imp 9991 10009
all 10010
all 10011
spec 2089 127 2540
spec 10012 17 10013
spec 9978 5 10014
spec 9944 1 10015
mp 2076 10016 2540
mp 2018 10017 2540
mp 2084 9919 10018
intro 10019
mp 9918 2540 10020
intro 10021
gen 10022
mp 9838 9907 10023
intro 10024
dne 10025
mp 9836 2540 10026
intro 10027
gen 10028
mp 9831 9833 10029
intro 10030
dne 10031
mp 2093 2540 10032
intro 10033
subst 9806 0 5 6362 9810
mp 9792 9793 10035
intro 10036
mp 2093 2540 10037
intro 10038
mp 2403 10034 10039
intro 10040
dne 10041
intro 10042
gen 10043
gen 10044
intro 10045
gen 10046
mp 9776 9817 10047
mp 2097 9767 10048
intro 10049
imp 983 9934
all 10051
imp 10052 89
imp 983 10053
imp 10054 89
imp 10055 89
imp 651 10056
imp 10057 89
imp 10058 9915
imp 2115 1887
all 10060
imp 10061 89
imp 1144 10062
imp 10063 89
imp 10064 89
imp 983 10065
imp 10066 89
imp 1226 9934
all 10068
imp 10069 89
imp 983 10070
imp 10071 89
imp 10072 89
imp 1144 10073
imp 10074 89
imp 10067 10075
all 10076
spec 1907 17 2540
spec 10077 127 10078
spec 10059 1 10079
+ 142 845
= 1945 10081
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
+ 142 4859
+ 255 1754
= 10089 10090
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 9942 10058
imp 10097 10098
+ 255 4795
+ 127 2269
= 10100 10101
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 983 9959
all 10109
imp 10110 89
imp 2115 10111
imp 10112 89
imp 10113 89
imp 651 10114
imp 10115 89
imp 10116 9967
imp 10108 10117
all 10118
+ 142 3135
+ 127 3065
= 10120 10121
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 651 9992
all 10129
imp 10130 89
imp 2493 10131
imp 10132 89
imp 10133 89
imp 1226 10134
imp 10135 89
imp 10136 10000
imp 10128 10137
all 10138
all 10139
spec 2023 127 2540
spec 10140 5 10141
spec 10119 17 10142
spec 10099 1 10143
imp 666 653
+ 845 5
= 10146 142
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 905 10151
imp 10152 89
imp 6022 10153
imp 10154 89
imp 10145 10155
imp 10156 89
+ 17 4859
= 10158 10090
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10157 10165
imp 753 984
= 1870 255
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
imp 249 10172
imp 10173 89
imp 593 10174
imp 10175 89
imp 10167 10176
imp 10177 89
+ 392 1114
= 1923 10179
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 10178 10186
all 10187
spec 2057 17 2540
spec 10188 127 10189
spec 10166 5 10190
mp 2076 10191 2540
mp 10088 10144 10192
mp 2018 10193 2540
mp 2010 10080 10194
intro 10195
intro 10196
gen 10197
gen 10198
gen 10199
gen 10200
mp 2090 10050 10201
intro 10202
imp 959 89
all 10204
imp 1073 89
all 10206
imp 10207 89
spec 2032 17 2540
spec 10208 5 10209
+ 255 731
= 1967 10211
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
spec 10216 1 2540
+ 5 70
* 17 0
+ 127 10221
= 10220 10222
spec 2049 0 2540
= 1923 1
+ 163 17
= 10226 1
* 127 0
+ 142 10228
= 1 10229
= 10229 1
+ 127 0
add0 127
law 10233
= 10229 143
mul0 17
law 10236
refl 10222
law 10238
subst 10235 10221 0 10237 10239
subst 10231 10232 127 10234 10240
subst 10230 10222 127 10241 10239
= 5 127
imp 664 10243
+ 1114 17
= 10245 142
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
imp 1426 10250
imp 10251 89
imp 929 10252
imp 10253 89
imp 10244 10254
imp 10255 89
imp 799 753
= 162 255
imp 10258 89
imp 905 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 1178 10264
imp 10265 89
imp 10257 10266
imp 10267 89
imp 799 984
+ 731 5
= 10270 255
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 933 10275
imp 10276 89
imp 1178 10277
imp 10278 89
imp 10269 10279
imp 10280 89
imp 10281 949
imp 10268 10282
+ 3052 1
= 10284 392
imp 10285 89
imp 6026 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 6022 10291
imp 10292 89
imp 1772 10293
imp 10294 89
imp 666 6229
= 10146 392
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 905 10301
imp 10302 89
imp 6022 10303
imp 10304 89
imp 10296 10305
imp 10306 89
imp 10307 908
imp 10295 10308
all 10309
= 935 479
imp 10311 89
imp 933 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 929 10317
imp 10318 89
imp 925 10319
imp 10320 89
imp 664 2494
= 1852 479
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
imp 969 10327
imp 10328 89
imp 929 10329
imp 10330 89
imp 10322 10331
imp 10332 89
= 970 392
imp 10333 10334
imp 10321 10335
all 10336
all 10337
spec 2045 127 2540
spec 10338 17 10339
spec 10310 1 10340
spec 10283 5 10341
mp 959 10342 2540
mp 10256 10343 2540
subst 10227 127 10222 10242 10344
+ 832 5
= 1 10226
= 10226 42
refl 1870
law 10349
subst 10348 70 832 9326 10350
subst 10347 1870 10346 10351 10350
+ 5 832
= 25 42
spec 15 5 2540
spec 10354 832 10355
= 1923 25
refl 10220
law 10358
subst 10357 70 832 9326 10359
subst 10225 10353 10346 10356 10360
subst 10225 10346 1870 10352 10361
subst 10225 1870 10222 10345 10362
mp 10223 10224 10363
intro 10364
mp 2051 10219 10365
intro 10366
mp 10218 2540 10367
intro 10368
gen 10369
mp 10205 10210 10370
intro 10371
dne 10372
intro 10373
gen 10374
gen 10375
gen 10376
mp 2058 10203 10377
intro 10378
+ 896 1
= 10380 255
imp 10381 89
imp 905 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 1178 10387
imp 10388 89
imp 800 10389
imp 10390 89
imp 10281 939
imp 10391 10392
imp 1178 10393
imp 10307 911
imp 10295 10395
imp 6022 10396
all 10397
imp 10334 89
imp 969 10399
imp 10400 89
imp 10333 10401
imp 10321 10402
imp 929 10403
all 10404
all 10405
spec 2039 127 2540
spec 10406 17 10407
spec 10398 5 10408
spec 10394 1 10409
mp 929 10410 9896
mp 946 10411 2540
mp 1863 10412 2540
mp 971 2540 2540
intro 10414
intro 10415
mp 973 10413 10416
intro 10417
dne 10418
mp 971 2540 10419
intro 10420
= 1249 1
mp 1851 2540 2540
intro 10423
intro 10424
mp 1862 2540 10425
intro 10426
dne 10427
mp 664 10428 2540
spec 3 1 2540
= 1249 13
* 0 5
spec 49 5 2540
= 934 832
subst 10434 17 0 2540 5418
subst 6380 10432 0 10433 10435
refl 970
law 10437
subst 10431 69 0 10436 10438
subst 10422 2 1 10430 10439
subst 10422 1 127 10429 10440
mp 971 2540 10441
intro 10442
mp 1586 10421 10443
intro 10444
dne 10445
intro 10446
intro 10447
gen 10448
gen 10449
gen 10450
gen 10451
mp 2046 10379 10452
intro 10453
mp 943 2540 2540
intro 10455
intro 10456
mp 945 2540 10457
intro 10458
dne 10459
mp 929 10460 2540
= 1249 142
imp 10462 89
imp 2064 10463
imp 10464 89
= 2065 255
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 2064 10470
imp 10471 89
imp 895 10467
imp 10473 89
= 6027 392
imp 10475 89
imp 6026 10476
imp 10477 89
imp 2059 89
imp 6738 10479
+ 896 5
= 10481 255
imp 10482 89
imp 1294 10483
imp 10484 89
= 416 392
imp 10486 89
all 10487
imp 10488 89
+ 2325 17
= 10490 392
imp 10491 89
imp 10489 10492
imp 10493 89
+ 1935 1
= 10495 392
imp 10496 89
imp 6026 10497
imp 10498 89
= 142 5
imp 10500 914
imp 10501 89
imp 10499 10502
imp 10494 10503
= 254 479
imp 10505 89
all 10506
imp 10507 89
+ 2366 127
= 10509 479
imp 10510 89
imp 10508 10511
imp 10512 89
= 6094 479
imp 10514 89
imp 4952 10515
imp 10516 89
= 255 5
imp 6738 89
imp 10518 10519
imp 10520 89
imp 10517 10521
imp 10513 10522
all 10523
= 416 531
imp 10525 89
all 10526
imp 10527 89
+ 6792 17
= 10529 531
imp 10530 89
imp 10528 10531
imp 10532 89
= 4999 531
imp 10534 89
imp 4998 10535
imp 10536 89
= 392 5
imp 10538 914
imp 10539 89
imp 10537 10540
imp 10533 10541
all 10542
all 10543
= 416 672
imp 10545 89
all 10546
imp 10547 89
* 531 127
+ 10549 17
= 10550 672
imp 10551 89
imp 10548 10552
imp 10553 89
+ 3135 1
= 10555 672
imp 10556 89
imp 5868 10557
imp 10558 89
imp 10559 916
imp 10554 10560
all 10561
all 10562
all 10563
= 897 801
imp 10565 89
imp 895 10566
imp 10567 89
= 907 801
imp 10569 89
imp 905 10570
imp 10571 89
imp 10572 916
imp 10568 10573
all 10574
all 10575
all 10576
all 10577
spec 923 255 2540
spec 10578 142 10579
spec 10564 127 10580
spec 10544 5 10581
spec 10524 1 10582
spec 10504 17 10583
mp 10485 10584 2540
mp 10474 10585 2540
mp 2059 2540 2540
intro 10587
intro 10588
mp 10480 10586 10589
intro 10590
dne 10591
subst 10478 5 17 10592 2540
intro 10593
mp 895 2540 2540
mp 10466 10595 2540
intro 10596
mp 10474 10594 10597
mp 901 2540 10598
intro 10599
gen 10600
mp 10468 2540 10601
intro 10602
dne 10603
intro 10604
mp 10469 2540 2540
intro 10606
intro 10607
mp 10471 2540 10608
intro 10609
dne 10610
mp 10469 10605 10611
intro 10612
mp 2064 2540 2540
intro 10614
intro 10615
mp 10471 2540 10616
intro 10617
dne 10618
mp 2064 10613 10619
intro 10620
imp 799 9945
imp 1178 10472
imp 10623 89
imp 10622 10624
mp 10623 2540 2540
intro 10626
intro 10627
mp 10625 2540 10628
intro 10629
dne 10630
mp 1178 10631 2540
mp 10472 10621 10632
intro 10633
mp 936 2540 2540
intro 10635
intro 10636
mp 938 2540 10637
intro 10638
dne 10639
mp 936 10634 10640
intro 10641
mp 933 2540 2540
intro 10643
intro 10644
mp 938 2540 10645
intro 10646
dne 10647
mp 933 10642 10648
intro 10649
mp 939 10650 2540
mp 10465 2540 10651
intro 10652
gen 10653
mp 941 10461 10654
intro 10655
dne 10656
intro 10657
intro 10658
intro 10659
gen 10660
gen 10661
gen 10662
gen 10663
mp 2040 10454 10664
intro 10665
= 970 142
imp 10667 89
imp 969 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 597 10676
spec 1849 5 2540
spec 10677 1 10678
spec 8450 1 8451
spec 112 1 2540
mp 112 10680 10681
subst 206 0 1 2540 8456
mp 206 2540 10683
intro 10684
mp 2555 10682 10685
mp 597 10679 10686
imp 10205 89
imp 911 89
all 10689
imp 10690 89
imp 1178 10691
imp 10692 89
imp 5266 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
spec 10696 5 2540
imp 939 10391
imp 911 10295
all 10701
imp 10401 10321
all 10703
all 10704
spec 978 127 2540
spec 10705 17 10706
spec 10702 5 10707
spec 10700 1 10708
mp 974 10709 2540
mp 946 10699 10710
intro 10711
mp 10698 2540 10712
intro 10713
gen 10714
mp 1843 2540 10715
intro 10716
dne 10717
mp 10688 2540 10718
intro 10719
gen 10720
mp 1846 10687 10721
intro 10722
dne 10723
mp 2031 2540 10724
intro 10725
imp 206 1674
* 5 0
+ 10728 1
= 10729 17
imp 10730 89
imp 249 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 597 10736
imp 10737 89
imp 10727 10738
imp 10739 89
spec 2029 0 2540
intro 8456
mp 10727 2540 10742
spec 2556 1 2557
mp 597 10744 2540
subst 5651 1 0 2540 5856
mp 2554 10745 10746
intro 10747
dne 10748
intro 10749
mp 10737 10743 10750
intro 10751
mp 10740 10741 10752
intro 10753
mp 2031 2540 10754
intro 10755
mp 207 10726 10756
intro 10757
dne 10758
gen 10759
gen 10760
mp 2033 10666 10761
intro 10762
+ 127 69
+ 0 70
= 10764 10765
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
spec 1933 1 2540
spec 1932 5 10773
+ 142 69
= 10775 10765
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
+ 142 70
= 10764 10783
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
+ 142 163
+ 255 1114
= 10791 10792
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
+ 255 163
+ 17 1114
= 10800 10801
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
= 10791 10801
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 10808 10815
imp 10799 10816
+ 255 906
= 10818 1977
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
= 10818 1968
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 1975 10832
imp 10825 10833
all 10834
spec 1965 1 2540
spec 1964 5 10836
spec 10835 17 10837
spec 10817 0 10838
+ 127 70
= 10775 10840
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
= 1923 10792
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10808 10854
spec 1987 1 2540
spec 1986 17 10856
spec 10855 5 10857
= 70 255
imp 10859 89
all 10860
imp 10861 89
+ 255 4859
+ 17 1754
= 10863 10864
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 10871 10808
imp 10862 10872
imp 6470 89
all 10874
imp 10875 89
+ 127 4795
+ 17 2269
= 10877 10878
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 10885 1975
imp 10876 10886
all 10887
spec 1997 1 2540
spec 1996 127 10889
spec 10888 17 10890
spec 10873 5 10891
mp 2007 2540 2540
intro 10893
intro 10894
mp 2009 2540 10895
intro 10896
dne 10897
mp 651 2540 2540
intro 10899
intro 10900
mp 2006 10898 10901
intro 10902
dne 10903
mp 651 10892 10904
mp 1944 10905 2540
mp 10847 10858 10906
mp 10790 10839 10907
spec 2000 1 2540
spec 1999 17 10909
mp 1226 2540 2540
intro 10911
intro 10912
mp 2009 2540 10913
intro 10914
dne 10915
mp 1226 10910 10916
mp 10782 10908 10917
mp 10772 10774 10918
mp 1144 2540 10919
mp 651 2540 10904
imp 2115 1226
imp 983 10922
all 10923
imp 10924 89
imp 10862 10925
imp 10926 89
imp 10927 89
imp 9340 10928
mp 10927 2540 2540
intro 10930
intro 10931
mp 10929 2540 10932
intro 10933
dne 10934
mp 10924 2540 2540
intro 10936
intro 10937
mp 10926 10935 10938
intro 10939
dne 10940
spec 10923 1 10941
+ 255 69
= 10943 10765
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
spec 1932 127 10773
= 10943 10783
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
+ 392 163
= 10959 10792
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
= 10959 10801
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 10808 10973
imp 10966 10974
+ 479 906
= 10976 1977
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
= 10976 1968
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 1975 10990
imp 10983 10991
all 10992
spec 1964 127 10836
spec 10993 17 10994
spec 10975 0 10995
+ 255 70
= 10775 10997
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
spec 10855 127 10857
= 70 392
imp 11006 89
all 11007
imp 11008 89
= 10100 10878
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 11016 10808
imp 11009 11017
= 1114 479
imp 11019 89
all 11020
imp 11021 89
+ 127 3135
+ 17 3065
= 11023 11024
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11031 1975
imp 11022 11032
all 11033
spec 1996 142 10889
spec 11034 17 11035
spec 11018 127 11036
mp 983 11037 2540
+ 142 1754
= 10863 11039
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
+ 392 4795
= 11047 10878
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
all 11052
imp 11053 89
+ 17 4795
+ 392 2269
= 11055 11056
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 11054 11063
+ 17 3135
= 11065 10121
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 11031 11072
all 11073
spec 1987 142 2540
spec 11074 127 11075
spec 11064 17 11076
mp 11046 11077 2540
mp 10097 11038 11078
mp 11004 11005 11079
mp 10958 10996 11080
mp 1226 10910 2540
mp 10782 11081 11082
mp 10950 10951 11083
mp 651 10942 11084
mp 983 11085 2540
intro 11086
intro 11087
gen 11088
mp 2012 10921 11089
intro 11090
mp 2015 10920 11091
intro 11092
intro 11093
intro 11094
gen 11095
gen 11096
gen 11097
gen 11098
mp 2024 10763 11099
intro 11100
+ 0 731
= 1967 11102
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
+ 17 10228
= 11110 1924
imp 11111 89
all 11112
imp 11113 89
spec 11107 0 2540
+ 5 10221
= 11116 10765
spec 11112 1 2540
= 11110 1
= 163 1
+ 0 163
= 1 11121
= 11121 1
+ 0 832
spec 3 832 2540
= 11121 2
refl 10765
law 11127
subst 11126 70 832 9326 11128
subst 11123 11124 832 11125 11129
subst 11122 10765 832 11130 11128
subst 11120 832 10765 11131 9326
subst 9325 70 5 2540 9328
subst 913 70 10765 11132 11133
+ 5 0
add0 5
law 11136
= 11110 25
refl 11116
law 11139
subst 11138 10221 0 10237 11140
subst 11119 11135 5 11137 11141
subst 11119 5 10765 11134 11142
mp 11117 11118 11143
intro 11144
mp 11114 11115 11145
intro 11146
mp 11109 2540 11147
intro 11148
gen 11149
mp 1482 2540 11150
intro 11151
dne 11152
intro 11153
gen 11154
gen 11155
mp 2001 11101 11156
intro 11157
+ 127 1754
= 10089 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
+ 142 2269
= 10100 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
+ 392 3135
+ 255 3065
= 11175 11176
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
* 479 934
+ 255 11184
= 11185 11167
imp 11186 89
all 11187
imp 11188 89
spec 11181 69 2540
* 392 69
+ 142 11191
+ 127 4793
= 11192 11193
spec 11187 70 2540
= 11185 1
* 4784 5
+ 142 11197
* 479 127
* 11199 17
+ 255 11200
= 11201 1
+ 255 4784
= 11203 1
= 10089 1
+ 127 4792
* 11199 5
+ 142 11207
= 11208 1
* 1 4777
+ 11210 127
* 479 163
+ 142 11212
= 1 11213
= 11213 1
+ 127 11210
+ 1 142
= 143 11217
spec 15 127 2540
spec 11218 11210 11219
= 11213 143
= 11212 1
* 392 832
* 479 8671
= 11224 1
* 1 4784
* 5 11199
= 11227 59
* 1 479
= 2269 11229
spec 66 392 2540
spec 11230 17 11231
refl 11226
law 11233
subst 11228 4784 4777 11232 11234
* 4769 17
* 480 1
* 5 2269
= 11237 11238
spec 85 392 8700
spec 11239 17 11240
* 1754 17
* 4795 127
= 11243 578
spec 11230 1 11231
refl 11242
law 11246
subst 11244 1754 4769 11245 11247
= 1 11243
* 3135 1
* 531 59
= 11250 11251
all 11252
spec 86 392 2540
spec 11253 1 11254
spec 4798 17 11255
subst 11249 11242 11223 11256 11247
subst 11225 11242 11236 11248 11257
subst 11225 11236 11226 11241 11258
subst 11225 11226 11210 11235 11259
= 11212 2269
refl 4793
law 11262
subst 11261 70 832 9326 11263
subst 11222 11223 11210 11260 11264
refl 11193
law 11266
subst 11221 4793 11210 11265 11267
subst 11215 11216 11211 11220 11268
subst 11214 11193 11211 11269 11267
= 11208 143
= 11207 1
* 127 479
* 11273 5
= 11274 1
* 17 4769
* 127 480
= 11277 1
* 832 392
spec 9685 392 9686
* 70 392
* 163 479
= 11282 11229
refl 11281
law 11284
subst 11283 70 832 9326 11285
= 1 11282
spec 3097 392 9695
subst 11287 11281 11276 11288 11285
subst 11278 11281 11279 11286 11289
subst 11278 11279 11210 11280 11290
* 127 4795
= 11292 1114
refl 4779
law 11294
subst 11293 1754 4769 11245 11295
* 11273 1
* 127 2269
= 11297 11298
spec 4753 392 4754
spec 11299 1 11300
subst 11275 4779 11276 11296 11301
subst 11275 11276 11210 11291 11302
= 11207 64
refl 4792
law 11305
subst 11304 4784 4777 11232 11306
subst 11272 4778 11210 11303 11307
refl 11206
law 11309
subst 11271 4792 11210 11308 11310
subst 11209 11216 11211 11220 11311
subst 11209 11211 11193 11270 11312
+ 142 64
= 10089 11314
= 1 11199
refl 4784
law 11317
subst 11316 4784 255 2540 11318
refl 1937
law 11320
subst 11315 255 4784 11319 11321
subst 11205 11206 11193 11313 11322
subst 11204 1937 11193 11323 2540
+ 255 832
= 11201 11325
refl 11198
law 11327
subst 11326 4784 255 2540 11328
subst 11202 1936 11193 11324 11329
* 5 4777
+ 11331 142
= 1 11201
+ 142 11331
+ 1 255
= 793 11335
spec 15 142 2540
spec 11336 11331 11337
= 11201 793
= 11200 1
* 4777 5
* 11273 17
= 11342 1
* 17 393
* 17 479
* 127 11345
= 11346 1
* 4730 392
spec 4734 392 4735
* 69 392
* 934 479
= 11351 11229
refl 11350
law 11353
subst 11352 69 4730 4743 11354
= 1 11351
spec 4749 392 4755
subst 11356 11350 11344 11357 11354
subst 11347 11350 11348 11355 11358
subst 11347 11348 11331 11349 11359
* 17 4859
* 479 17
* 127 11362
= 11363 1114
spec 11230 5 11231
refl 11361
law 11366
subst 11364 4859 393 11365 11367
spec 11299 5 11300
subst 11343 11361 11344 11368 11369
subst 11343 11344 11331 11360 11370
= 11200 832
refl 11197
law 11373
subst 11372 4784 4777 11232 11374
subst 11340 11341 11331 11371 11375
subst 11339 11197 11331 11376 11328
subst 11202 11334 11332 11338 11377
subst 11333 11198 11332 11378 11328
= 11185 793
= 11184 1
* 392 4730
* 479 2135
= 11383 1
* 5 4784
* 17 11199
= 11386 70
refl 11385
law 11388
subst 11387 4784 4777 11232 11389
* 393 17
* 11345 1
* 17 2269
= 11392 11393
spec 3098 392 3099
spec 11394 17 11395
* 4859 17
* 11362 127
= 11398 578
refl 11397
law 11400
subst 11399 4859 393 11365 11401
= 1 11398
* 11362 1
* 479 70
= 11404 11405
spec 11253 5 11254
spec 11406 17 11407
subst 11403 11397 11382 11408 11401
subst 11384 11397 11391 11402 11409
subst 11384 11391 11385 11396 11410
subst 11384 11385 11331 11390 11411
= 11184 2269
refl 11191
law 11414
subst 11413 69 4730 4743 11415
subst 11381 11382 11331 11412 11416
refl 11192
law 11418
subst 11380 11191 11331 11417 11419
subst 11196 11334 11332 11338 11420
subst 11196 11332 11198 11379 11421
subst 11196 11198 11193 11330 11422
mp 11194 11195 11423
intro 11424
mp 11189 11190 11425
intro 11426
mp 11183 2540 11427
intro 11428
gen 11429
mp 1940 2540 11430
intro 11431
dne 11432
mp 11174 2540 11433
intro 11434
gen 11435
mp 1943 2540 11436
intro 11437
dne 11438
mp 11166 2540 11439
intro 11440
gen 11441
mp 1991 2540 11442
intro 11443
dne 11444
intro 11445
intro 11446
gen 11447
gen 11448
gen 11449
gen 11450
mp 1998 11158 11451
intro 11452
spec 10095 1 2540
= 1968 1967
spec 10083 5 2540
+ 142 3052
= 1 11457
refl 1967
law 11459
subst 11458 1967 1968 2540 11460
mp 11455 11456 11461
intro 11462
mp 10085 11454 11463
intro 11464
mp 10097 2540 11465
intro 11466
gen 11467
mp 1971 2540 11468
intro 11469
dne 11470
mp 10088 2540 11471
intro 11472
gen 11473
mp 1974 2540 11474
intro 11475
dne 11476
intro 11477
gen 11478
gen 11479
gen 11480
mp 1988 11453 11481
intro 11482
= 10863 11159
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
= 11047 11167
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
+ 479 3135
= 11498 11176
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
+ 531 5883
+ 392 3121
= 11506 11507
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
* 531 148
+ 479 11515
= 11516 11176
imp 11517 89
all 11518
imp 11519 89
spec 11512 150 2540
* 479 150
+ 392 11522
* 479 25
+ 142 11524
= 11523 11525
spec 11518 25 2540
= 11516 1
+ 392 11199
+ 11529 4795
+ 479 3116
* 531 17
+ 11531 11532
= 11533 1
+ 255 11362
+ 11535 4795
+ 392 10549
+ 11537 11532
= 11538 1
+ 10100 11362
+ 392 11532
+ 11541 10549
= 11542 1
+ 11167 11362
+ 255 3135
+ 11545 10549
= 11546 1
+ 11345 142
+ 11229 11548
* 531 150
+ 255 11550
= 1 11551
= 11551 1
+ 11229 11345
+ 142 11554
* 127 531
+ 532 11556
+ 255 11557
= 11558 1
+ 142 11345
+ 11229 11560
+ 255 11556
+ 532 11562
+ 532 1
= 11563 11564
spec 11336 11345 11337
refl 11561
law 11567
subst 11565 11560 11548 11566 11568
+ 255 11564
+ 532 793
= 11570 11571
+ 392 8
+ 5 1705
= 11573 11574
all 11575
spec 34 142 2540
spec 11576 11229 11577
spec 11572 11345 11578
subst 11559 11561 11549 11569 11579
= 11551 793
= 11550 1
* 479 42
+ 5 127
* 531 11584
= 11585 1
+ 2269 11362
+ 3135 10549
= 11588 1
+ 11229 11362
+ 532 10549
= 11591 11564
* 1 531
= 3065 11593
spec 66 479 2540
spec 11594 17 11595
refl 11590
law 11597
subst 11592 11362 11345 11596 11598
+ 1 10549
= 11588 11600
spec 11594 1 11595
refl 11587
law 11603
subst 11601 2269 11229 11602 11604
subst 11589 11590 11554 11599 11605
* 531 8
+ 3135 3065
= 11607 11608
* 672 8
+ 5883 3121
= 11610 11611
all 11612
spec 74 479 2540
spec 11613 1 11614
spec 11609 17 11615
subst 11586 11587 11554 11606 11616
= 11550 3065
+ 1 127
= 128 11619
spec 15 17 2540
spec 11620 1 11621
refl 11524
law 11623
subst 11618 25 42 11622 11624
subst 11582 11583 11554 11617 11625
refl 11525
law 11627
subst 11581 11524 11554 11626 11628
subst 11553 11555 11549 11580 11629
subst 11552 11525 11549 11630 11628
+ 11229 142
+ 11632 11345
+ 532 255
+ 11634 11556
= 11635 1
+ 11634 1
= 11637 11571
+ 3129 5
+ 11639 1
+ 3129 8
= 11640 11641
all 11642
spec 23 11229 2540
spec 11643 142 11644
spec 11638 11345 11645
subst 11636 11561 11549 11569 11646
+ 11632 11362
+ 11634 10549
= 11649 11637
refl 11648
law 11651
subst 11650 11362 11345 11596 11652
= 11546 11600
= 11545 1
+ 142 11229
spec 11336 11229 11337
= 11545 793
refl 11167
law 11659
subst 11658 2269 11229 11602 11660
subst 11655 11656 11632 11657 11661
refl 11544
law 11663
subst 11654 11167 11632 11662 11664
subst 11547 11648 11633 11653 11665
subst 11547 11633 11549 11647 11666
subst 11547 11549 11525 11631 11667
= 11542 11600
refl 11540
law 11670
subst 11669 10100 11167 2540 11671
subst 11543 11544 11525 11668 11672
+ 11345 255
+ 480 11674
= 1 11542
+ 480 255
+ 11677 11345
* 17 531
+ 11679 392
+ 11680 11556
= 11681 1
+ 255 11345
+ 480 11683
+ 392 11556
+ 11679 11685
+ 11679 1
= 11686 11687
+ 1 392
= 1705 11689
spec 15 255 2540
spec 11690 11345 11691
refl 11684
law 11693
subst 11688 11683 11674 11692 11694
+ 11680 1
+ 11679 1705
= 11696 11697
* 127 672
+ 11699 5
+ 11700 1
+ 11699 8
= 11701 11702
all 11703
spec 23 480 2540
spec 11704 255 11705
spec 11698 11345 11706
subst 11682 11684 11675 11695 11707
+ 11677 11362
+ 11680 10549
= 11710 11696
refl 11709
law 11712
subst 11711 11362 11345 11596 11713
= 11541 1
+ 255 480
spec 11690 480 11691
= 11541 1705
spec 11594 5 11595
refl 10100
law 11720
subst 11718 4795 480 11719 11721
subst 11715 11716 11677 11717 11722
subst 11669 10100 11677 11723 11671
subst 11543 11709 11678 11714 11724
subst 11543 11678 11675 11708 11725
subst 11676 11540 11675 11726 11671
+ 11674 480
+ 11556 392
+ 11729 11679
= 11730 1
+ 11345 11677
+ 11556 11687
+ 11556 1
+ 11679 11734
= 11733 11735
* 142 672
+ 11737 8
+ 11737 1
+ 5 11739
= 11738 11740
all 11741
spec 34 11345 2540
spec 11742 480 11743
spec 11736 255 11744
+ 11345 11716
+ 392 11679
+ 11556 11747
= 11748 11734
refl 11746
law 11750
subst 11749 11716 11677 11717 11751
+ 11729 1
+ 11556 1705
= 11753 11754
+ 11737 5
+ 11756 1
= 11757 11738
all 11758
spec 23 11345 2540
spec 11759 255 11760
spec 11755 480 11761
subst 11731 11746 11732 11752 11762
subst 11731 11732 11675 11745 11763
+ 11674 4795
+ 11729 11532
= 11766 11753
refl 11765
law 11768
subst 11767 4795 480 11719 11769
+ 1 11532
= 11538 11771
= 11537 1
= 11537 1705
refl 11535
law 11775
subst 11774 11362 11345 11596 11776
subst 11773 11683 11674 11692 11777
refl 11536
law 11779
subst 11772 11535 11674 11778 11780
subst 11539 11765 11728 11770 11781
subst 11539 11728 11675 11764 11782
subst 11539 11675 11540 11727 11783
subst 11539 11540 11525 11673 11784
= 11533 11771
refl 11530
law 11787
subst 11786 11529 11535 2540 11788
subst 11534 11536 11525 11785 11789
+ 11273 392
+ 480 11791
= 1 11533
+ 11791 480
+ 3085 479
+ 11795 11679
= 11796 1
+ 480 392
+ 11273 11798
+ 3085 11687
+ 3085 1
+ 11679 11801
= 11800 11802
* 255 672
+ 11804 8
+ 11804 1
+ 5 11806
= 11805 11807
all 11808
spec 34 11273 2540
spec 11809 480 11810
spec 11803 392 11811
+ 392 480
+ 11273 11813
+ 479 11679
+ 3085 11815
= 11816 11801
+ 1 479
= 2225 11818
spec 15 392 2540
spec 11819 480 11820
refl 11814
law 11822
subst 11817 11813 11798 11821 11823
+ 11795 1
+ 3085 2225
= 11825 11826
+ 11804 5
+ 11828 1
= 11829 11805
all 11830
spec 23 11273 2540
spec 11831 392 11832
spec 11827 480 11833
subst 11797 11814 11799 11824 11834
subst 11797 11799 11792 11812 11835
+ 11791 4795
+ 11795 11532
= 11838 11825
refl 11837
law 11840
subst 11839 4795 480 11719 11841
= 11531 1
+ 392 11273
spec 11819 11273 11820
= 11531 2225
spec 11594 127 11595
refl 11529
law 11848
subst 11846 11199 11273 11847 11849
subst 11843 11844 11791 11845 11850
subst 11786 11529 11791 11851 11788
subst 11534 11837 11794 11842 11852
subst 11534 11794 11792 11836 11853
subst 11793 11530 11792 11854 11788
+ 480 11273
+ 392 11856
+ 11679 3085
+ 479 11858
= 11859 1
+ 480 11844
+ 479 3085
+ 11679 11862
= 11863 11687
refl 11861
law 11865
subst 11864 11844 11791 11845 11866
+ 479 11687
+ 11679 2225
= 11868 11869
+ 531 8
+ 5 6474
= 11871 11872
all 11873
spec 34 392 2540
spec 11874 480 11875
spec 11870 11273 11876
subst 11860 11861 11792 11867 11877
= 11516 2225
= 11515 1
* 479 11584
+ 17 142
* 531 11882
= 11883 1
+ 4795 11199
+ 11532 3116
= 11886 1
+ 480 11199
+ 11679 3116
= 11889 11687
refl 11888
law 11891
subst 11890 11199 11273 11847 11892
+ 1 3116
= 11886 11894
refl 11885
law 11896
subst 11895 4795 480 11719 11897
subst 11887 11888 11856 11893 11898
* 531 25
+ 11532 3065
= 11900 11901
spec 11613 5 11614
spec 11902 127 11903
subst 11884 11885 11856 11899 11904
= 11515 3065
spec 11218 5 11219
refl 11522
law 11908
subst 11906 150 11584 11907 11909
subst 11880 11881 11856 11905 11910
refl 11523
law 11912
subst 11879 11522 11856 11911 11913
subst 11528 11857 11792 11878 11914
subst 11528 11792 11530 11855 11915
subst 11528 11530 11525 11790 11916
mp 11526 11527 11917
intro 11918
mp 11520 11521 11919
intro 11920
mp 11514 2540 11921
intro 11922
gen 11923
mp 11170 2540 11924
intro 11925
dne 11926
mp 11505 2540 11927
intro 11928
gen 11929
mp 11173 2540 11930
intro 11931
dne 11932
mp 11497 2540 11933
intro 11934
gen 11935
mp 1940 2540 11936
intro 11937
dne 11938
mp 11490 2540 11939
intro 11940
gen 11941
mp 1943 2540 11942
intro 11943
dne 11944
intro 11945
intro 11946
gen 11947
gen 11948
gen 11949
gen 11950
mp 1966 11483 11951
intro 11952
+ 127 161
= 731 11954
imp 11955 89
all 11956
imp 11957 89
= 731 161
imp 11959 89
all 11960
imp 11961 89
+ 142 5
= 845 11963
imp 11964 89
all 11965
imp 11966 89
= 845 142
imp 11968 89
all 11969
imp 11970 89
imp 11967 11971
imp 1040 11972
= 1754 18
imp 11974 89
all 11975
imp 11976 89
= 1754 17
imp 11978 89
all 11979
imp 11980 89
imp 11977 11981
imp 1795 11982
all 11983
spec 1921 127 2540
spec 11984 17 11985
spec 11973 163 11986
= 163 163
spec 11960 5 2540
refl 163
law 11990
mp 11988 11989 11991
intro 11992
mp 11962 11987 11993
= 1114 1923
spec 11956 1 2540
= 906 1
= 1 11954
refl 1923
law 11999
subst 11998 1923 1924 2540 12000
+ 0 906
= 1 12002
= 12002 1
+ 0 578
spec 3 578 2540
= 12002 2
refl 1924
law 12008
subst 12007 1114 578 8743 12009
subst 12004 12005 578 12006 12010
subst 12003 1924 578 12011 12009
subst 11997 578 1924 12012 8743
subst 11997 1924 1923 12001 12013
mp 11995 11996 12014
intro 12015
mp 11958 11994 12016
mp 1992 2540 12017
intro 12018
gen 12019
mp 1927 2540 12020
intro 12021
dne 12022
mp 1118 2540 12023
intro 12024
gen 12025
mp 1930 2540 12026
intro 12027
dne 12028
intro 12029
gen 12030
gen 12031
mp 1934 11953 12032
intro 12033
+ 5 17
= 1114 12035
imp 12036 89
all 12037
imp 12038 89
= 731 17
imp 12040 89
all 12041
imp 12042 89
= 731 18
imp 12044 89
all 12045
imp 12046 89
imp 12047 735
imp 12043 12048
= 845 18
imp 12050 89
all 12051
imp 12052 89
imp 12053 1040
imp 849 12054
all 12055
spec 1916 17 2540
spec 12056 1 12057
spec 12049 5 12058
mp 1487 12059 2540
spec 10354 1 10355
subst 735 8 13 12061 2540
mp 12039 12060 12062
intro 12063
intro 12064
gen 12065
gen 12066
gen 12067
mp 1922 12034 12068
intro 12069
= 731 2322
imp 12071 89
all 12072
= 845 127
imp 12074 89
all 12075
imp 12076 89
+ 7433 1
= 12078 142
imp 12079 89
all 12080
imp 12081 89
refl 17
law 12083
subst 653 17 0 2540 12084
spec 102 142 2540
subst 1795 0 17 12085 12086
intro 12087
= 128 0
imp 12089 89
all 12090
imp 12091 89
spec 1830 17 2540
+ 127 142
+ 12094 1
+ 0 142
= 12095 12096
imp 12097 89
all 12098
imp 12099 89
+ 11963 1
+ 0 5
= 12101 12102
imp 12103 89
all 12104
imp 12105 89
= 143 0
imp 12107 89
all 12108
imp 12109 89
imp 12106 12110
+ 1266 1
= 12112 18
imp 12113 89
all 12114
imp 12115 89
= 793 17
imp 12117 89
all 12118
imp 12119 89
imp 12116 12120
all 12121
spec 181 17 2540
spec 12122 0 12123
spec 12111 127 12124
= 12078 12096
imp 12126 89
all 12127
imp 12128 89
= 12095 7433
imp 12130 89
all 12131
imp 12132 89
+ 142 255
+ 12134 1
= 12135 7553
imp 12136 89
all 12137
imp 12138 89
+ 7553 1
= 12140 5
imp 12141 89
all 12142
imp 12143 89
= 12135 5
imp 12145 89
all 12146
imp 12147 89
imp 12144 12148
imp 12139 12149
+ 0 127
+ 255 392
+ 12152 1
= 12153 17
imp 12154 89
all 12155
imp 12156 89
= 12153 5
imp 12158 89
all 12159
imp 12160 89
imp 123 12161
imp 12157 12162
all 12163
+ 17 127
spec 140 12165 2540
spec 12164 2322 12166
spec 12150 12151 12167
= 12165 2322
= 12094 1
imp 12170 12148
spec 125 12165 2540
spec 12171 2322 12172
spec 11218 17 11219
refl 2322
law 12175
subst 7434 2322 12165 12174 12176
mp 12169 12173 12177
mp 12133 12168 12178
= 143 12096
imp 12180 89
all 12181
imp 12182 89
= 12140 255
imp 12184 89
all 12185
imp 12186 89
= 793 5
imp 12188 89
all 12189
imp 12190 89
imp 12191 12144
imp 12187 12192
+ 392 255
+ 12194 1
= 12195 17
imp 12196 89
all 12197
imp 12198 89
= 12195 5
imp 12200 89
all 12201
imp 12202 89
imp 123 12203
imp 12199 12204
all 12205
spec 140 2322 2540
spec 12206 127 12207
spec 12193 12151 12208
mp 12082 12209 2540
= 127 12151
= 142 1
imp 12212 12191
spec 125 127 2540
spec 12213 12151 12214
= 1 12096
spec 3 127 2540
refl 12151
law 12218
subst 12216 12151 127 12217 12219
mp 12211 12215 12220
mp 12183 12210 12221
mp 12129 12179 12222
mp 12100 12125 12223
mp 12092 12093 12224
mp 664 12088 12225
intro 12226
= 10495 142
imp 12228 89
all 12229
imp 12230 89
= 12078 1935
imp 12232 89
all 12233
imp 12234 89
= 12140 4784
imp 12236 89
all 12237
imp 12238 89
+ 4784 1
= 12240 5
imp 12241 89
all 12242
imp 12243 89
imp 12244 12144
imp 12239 12245
spec 12206 731 12207
spec 12246 127 12247
= 2322 731
= 7433 1
imp 12250 12144
spec 125 2322 2540
spec 12251 731 12252
= 1 1935
refl 731
law 12255
subst 12254 731 2322 2540 12256
mp 12249 12253 12257
mp 12235 12248 12258
= 10284 142
imp 12260 89
all 12261
imp 12262 89
= 10495 3052
imp 12264 89
all 12265
imp 12266 89
= 12240 3079
imp 12268 89
all 12269
imp 12270 89
+ 3079 1
= 12272 5
imp 12273 89
all 12274
imp 12275 89
imp 12276 12244
imp 12271 12277
+ 11199 1
= 12279 17
imp 12280 89
all 12281
imp 12282 89
= 12279 5
imp 12284 89
all 12285
imp 12286 89
imp 123 12287
imp 12283 12288
all 12289
spec 140 731 2540
spec 12290 906 12291
spec 12278 127 12292
= 793 255
imp 12294 89
all 12295
imp 12296 89
= 1705 392
imp 12298 89
all 12299
imp 12300 89
= 12240 4859
imp 12302 89
all 12303
imp 12304 89
imp 123 12305
imp 12301 12306
= 2225 479
imp 12308 89
all 12309
imp 12310 89
+ 11362 1
= 12312 4795
imp 12313 89
all 12314
imp 12315 89
imp 123 12316
imp 12311 12317
all 12318
= 6474 127
imp 12320 89
all 12321
imp 12322 89
+ 11532 1
= 12324 163
imp 12325 89
all 12326
imp 12327 89
imp 123 12328
imp 12323 12329
all 12330
all 12331
spec 172 142 2540
spec 12332 142 12333
spec 12319 1 12334
spec 12307 5 12335
spec 107 142 2540
mp 12297 12336 12337
imp 1148 1140
spec 221 5 2540
spec 12339 1 12340
mp 215 12341 2540
mp 219 12338 12342
mp 12267 12293 12343
= 906 127
= 3052 1
imp 12346 12276
spec 125 906 2540
spec 12347 127 12348
mp 12345 12349 2540
mp 12263 12344 12350
mp 12231 12259 12351
mp 12082 12227 12352
mp 12077 2540 12353
intro 12354
= 1754 142
imp 12356 89
all 12357
imp 12358 89
spec 12357 1 2540
= 10081 7433
+ 1 4859
= 12362 11217
= 4859 142
imp 12363 12364
+ 1 11362
= 12366 13
= 11362 5
imp 12367 12368
all 12369
spec 46 845 2540
spec 12370 127 12371
spec 12365 142 12372
= 10863 1
+ 3052 845
+ 3079 4859
= 12376 1
* 255 25
* 392 150
= 12379 1
= 12379 1754
refl 12378
law 12382
subst 12381 25 5 2540 12383
subst 12380 1935 7433 2540 12384
= 1 12379
* 392 128
+ 3079 1754
= 12387 12388
* 479 8
+ 4795 2269
= 12390 12391
all 12392
spec 74 255 2540
spec 12393 17 12394
spec 12389 1 12395
subst 12386 12378 12375 12396 12383
subst 12377 12378 7433 12385 12397
= 10863 12362
= 1 3079
refl 3052
law 12401
subst 12400 3052 142 2540 12402
refl 10081
law 12404
subst 12399 142 3052 12403 12405
subst 12374 12375 7433 12398 12406
mp 12361 12373 12407
mp 12074 12360 12408
intro 12409
mp 12359 2540 12410
intro 12411
gen 12412
mp 122 2540 12413
intro 12414
dne 12415
mp 12077 2540 12416
intro 12417
mp 215 12355 12418
intro 12419
dne 12420
mp 12077 2540 12421
intro 12422
gen 12423
mp 12073 2540 12424
intro 12425
dne 12426
mp 12043 2540 12427
intro 12428
gen 12429
mp 1117 2540 12430
intro 12431
dne 12432
intro 12433
intro 12434
gen 12435
gen 12436
gen 12437
mp 1917 12070 12438
intro 12439
mp 1892 2540 2540
intro 12441
intro 12442
mp 1894 2540 12443
intro 12444
dne 12445
mp 1144 2540 2540
intro 12447
intro 12448
mp 1891 12446 12449
intro 12450
dne 12451
mp 1144 2540 12452
mp 1894 2540 10913
intro 12454
dne 12455
mp 1226 2540 12456
imp 651 1226
imp 983 12458
all 12459
imp 12460 89
imp 9219 12461
imp 12462 89
imp 12463 89
imp 9340 12464
mp 12463 2540 2540
intro 12466
intro 12467
mp 12465 2540 12468
intro 12469
dne 12470
mp 12460 2540 2540
intro 12472
intro 12473
mp 12462 12471 12474
intro 12475
dne 12476
spec 12459 1 12477
mp 651 12478 2540
mp 1226 12479 2540
intro 12480
intro 12481
gen 12482
mp 1898 12457 12483
intro 12484
mp 1901 12453 12485
intro 12486
intro 12487
gen 12488
gen 12489
gen 12490
mp 1908 12440 12491
intro 12492
imp 1863 89
all 12494
imp 12495 89
imp 10281 89
all 12497
imp 12498 89
spec 12497 1 2540
imp 939 10281
imp 911 10307
all 12502
imp 10401 10333
all 12504
all 12505
spec 1867 127 2540
spec 12506 17 12507
spec 12503 5 12508
spec 12501 1 12509
mp 974 12510 2540
mp 1863 12500 12511
intro 12512
mp 12499 2540 12513
intro 12514
gen 12515
mp 1843 2540 12516
intro 12517
dne 12518
mp 12496 2540 12519
intro 12520
gen 12521
mp 1846 10687 12522
intro 12523
dne 12524
mp 1884 2540 12525
intro 12526
= 5 5
imp 206 12528
+ 59 17
= 12530 17
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
imp 201 12535
imp 12536 89
imp 597 12537
imp 12538 89
imp 12529 12539
imp 12540 89
spec 1882 5 2540
intro 6361
mp 12529 2540 12543
mp 12538 12544 10750
intro 12545
mp 12541 12542 12546
intro 12547
mp 1884 2540 12548
intro 12549
mp 207 12527 12550
intro 12551
dne 12552
gen 12553
gen 12554
mp 1886 12493 12555
intro 12556
spec 2556 17 2557
= 445 183
imp 12559 89
all 12560
imp 12561 89
imp 201 597
imp 12562 12563
imp 123 597
imp 593 12565
all 12566
spec 140 51 2540
spec 12567 208 12568
spec 12564 17 12569
imp 112 449
spec 190 0 2540
spec 12571 1 12572
mp 112 12573 10681
mp 449 12570 12574
mp 973 2540 9900
intro 12576
dne 12577
mp 969 12575 12578
mp 929 12558 12579
mp 9884 12580 12085
intro 12581
dne 12582
intro 12583
mp 1851 2540 12584
mp 969 2540 12578
spec 1854 5 2540
mp 973 2540 10416
intro 12588
dne 12589
mp 971 12587 12590
intro 12591
mp 1856 12586 12592
intro 12593
intro 12594
mp 1860 12585 12595
intro 12596
intro 12597
gen 12598
gen 12599
gen 12600
gen 12601
mp 1868 12557 12602
intro 12603
spec 890 1 2540
mp 597 12605 2540
imp 955 89
all 12607
imp 12608 89
imp 1069 89
all 12610
imp 12611 89
subst 1819 5 208 2540 6361
= 7 183
imp 12614 89
all 12615
imp 12616 89
* 183 1
+ 12618 5
= 12619 142
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
imp 12617 12624
imp 12625 89
imp 12626 89
all 12627
spec 461 1 2540
spec 460 17 12629
+ 3399 1
= 12631 255
imp 12632 89
imp 9855 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
= 7 256
imp 12642 89
all 12643
imp 12644 89
+ 261 1
= 12646 392
imp 12647 89
imp 12645 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
spec 12654 1 2540
imp 280 12621
imp 12658 89
spec 12636 5 2540
mp 280 2540 2540
mp 12620 12661 2540
intro 12662
mp 12659 12660 12663
intro 12664
mp 12638 12657 12665
intro 12666
mp 12656 2540 12667
intro 12668
gen 12669
mp 12622 2540 12670
intro 12671
dne 12672
intro 12673
mp 12623 2540 2540
intro 12675
intro 12676
mp 12625 2540 12677
intro 12678
dne 12679
mp 12623 12674 12680
intro 12681
mp 12617 2540 2540
intro 12683
intro 12684
mp 12625 2540 12685
intro 12686
dne 12687
mp 12617 12682 12688
intro 12689
mp 12626 12690 2540
mp 12641 2540 12691
intro 12692
gen 12693
mp 12628 12630 12694
intro 12695
dne 12696
subst 12612 208 5 12613 12697
mp 12609 2540 12698
intro 12699
gen 12700
mp 211 12606 12701
intro 12702
dne 12703
intro 12704
gen 12705
gen 12706
mp 1850 12604 12707
intro 12708
mp 102 2540 9642
spec 92 1 2540
mp 92 2540 12711
intro 2540
intro 12713
gen 12714
mp 1834 12712 12715
intro 12716
mp 1837 12710 12717
intro 12718
gen 12719
mp 1841 12709 12720
intro 12721
spec 229 1 2540
spec 228 0 12723
mp 1829 12724 2540
mp 112 12725 10681
intro 12726
gen 12727
mp 1831 12722 12728
intro 12729
imp 2300 2263
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12735 2277
imp 12736 89
imp 12737 89
imp 2426 12738
imp 12739 89
imp 12740 89
imp 2286 12741
imp 12742 89
imp 2229 666
imp 3432 2247
all 12745
all 12746
imp 12747 3452
imp 12748 89
imp 12749 89
imp 387 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 12758 1030
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 2434
imp 12764 89
imp 12765 89
imp 4944 12766
imp 12767 89
imp 12768 89
imp 12744 12769
imp 12770 89
= 17 142
imp 12771 12772
imp 12743 12773
imp 6830 8906
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
= 3065 127
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
imp 6259 12784
imp 6519 12785
imp 12786 89
imp 12779 12787
imp 12788 89
imp 12789 89
imp 6816 12790
imp 12791 89
imp 12792 89
imp 6815 12793
imp 12794 89
imp 6865 6253
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12800 6838
imp 12801 89
imp 12802 89
imp 6963 12803
imp 12804 89
imp 12805 89
imp 6850 12806
imp 12807 89
imp 12808 912
imp 12795 12809
all 12810
imp 6974 6284
imp 12812 89
imp 12813 89
all 12814
imp 12815 89
imp 12816 6950
imp 12817 89
imp 12818 89
imp 7081 12819
imp 12820 89
imp 12821 89
imp 6962 12822
imp 12823 89
imp 12824 10500
imp 7698 12825
all 12826
all 12827
imp 2727 799
= 578 672
imp 12830 89
imp 7020 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
= 7029 127
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 6332 12841
imp 2617 12842
imp 12843 89
imp 12836 12844
imp 12845 89
imp 12846 89
imp 12829 12847
imp 12848 89
imp 12849 89
imp 7004 12850
imp 12851 89
imp 7095 6326
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 12857 7068
imp 12858 89
imp 12859 89
imp 8937 12860
imp 12861 89
imp 12862 89
imp 7080 12863
imp 12864 89
imp 12865 912
imp 12852 12866
all 12867
all 12868
all 12869
imp 4458 1744
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
= 2705 127
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
imp 730 12880
imp 2703 12881
imp 12882 89
imp 12875 12883
imp 12884 89
imp 12885 89
imp 1711 12886
imp 12887 89
imp 12888 89
imp 5677 12889
imp 12890 89
imp 7211 912
imp 12891 12892
all 12893
all 12894
all 12895
all 12896
spec 1814 255 2540
spec 12897 142 12898
spec 12870 5 12899
spec 12828 1 12900
spec 12811 127 12901
spec 12774 17 12902
mp 1807 12903 2540
mp 1770 12904 2540
mp 10243 2540 12905
intro 12906
gen 12907
mp 1817 2540 12908
intro 12909
dne 12910
intro 12911
gen 12912
intro 12913
gen 12914
gen 12915
gen 12916
gen 12917
mp 1826 12730 12918
intro 12919
imp 1709 89
= 8 255
imp 12922 89
all 12923
imp 12924 89
imp 12925 12212
imp 12191 12926
spec 229 127 2540
spec 12927 5 12928
imp 1742 2115
all 12930
imp 12931 1618
imp 1618 12931
imp 12933 89
imp 12932 12934
imp 1786 719
all 12936
imp 2300 1029
all 12938
imp 12758 2493
all 12940
= 793 127
imp 12942 89
all 12943
imp 12944 89
imp 12941 12945
imp 12945 12941
imp 12947 89
imp 12946 12948
imp 12949 89
imp 2310 12950
imp 12939 12951
imp 1036 12952
imp 2213 12953
imp 6865 6252
all 12955
imp 4546 6496
all 12957
all 12958
imp 12959 5208
imp 12960 89
imp 12961 89
imp 387 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12970 2217
all 12971
= 1705 17
imp 12973 89
all 12974
imp 12975 89
imp 12972 12976
imp 12976 12972
imp 12978 89
imp 12977 12979
imp 12980 89
imp 6524 12981
imp 12956 12982
imp 6259 12983
imp 6519 12984
all 12985
imp 6974 876
all 12987
imp 4582 2580
all 12989
all 12990
imp 12991 4601
imp 12992 89
imp 12993 89
imp 387 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 651
all 13003
= 2225 17
imp 13005 89
all 13006
imp 13007 89
imp 13004 13008
imp 13008 13004
imp 13010 89
imp 13009 13011
imp 13012 89
imp 6618 13013
imp 12988 13014
imp 1586 13015
imp 6612 13016
all 13017
all 13018
imp 7095 876
all 13020
imp 7020 651
all 13022
imp 13023 1618
imp 1618 13023
imp 13025 89
imp 13024 13026
imp 13027 89
imp 7034 13028
imp 13021 13029
imp 1586 13030
imp 2617 13031
all 13032
all 13033
all 13034
spec 1631 255 2540
spec 13035 127 13036
spec 13019 142 13037
spec 12986 5 13038
spec 12954 1 13039
= 2225 5
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
imp 13045 4952
spec 251 255 2540
spec 13046 51 13047
mp 12921 13048 2540
mp 1753 13040 13049
mp 730 13050 2540
imp 2442 12939
imp 12808 12956
all 13053
imp 6974 1634
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
imp 1586 6618
imp 6612 13060
imp 13061 89
imp 13059 13062
imp 13063 89
imp 13064 89
imp 925 13065
imp 13066 89
imp 13067 89
imp 6962 13068
imp 13069 89
imp 13070 12988
all 13071
all 13072
spec 1655 255 2540
spec 13073 142 13074
spec 13054 5 13075
spec 13052 1 13076
mp 1807 13077 2540
mp 12937 13051 13078
imp 2442 2433
imp 12808 6837
all 13081
imp 13070 13061
all 13083
all 13084
spec 1660 255 2540
spec 13085 142 13086
spec 13082 5 13087
spec 13080 1 13088
mp 1807 13089 2540
mp 1753 13090 13049
mp 730 13091 2540
mp 1796 13079 13092
mp 12932 2540 2540
intro 13094
intro 13095
mp 12935 13093 13096
intro 13097
dne 13098
imp 12771 12941
imp 6865 2217
all 13101
imp 12808 13102
all 13103
imp 6974 651
all 13105
imp 13070 13106
all 13107
all 13108
spec 1667 255 2540
spec 13109 142 13110
spec 13104 127 13111
spec 13100 17 13112
mp 1770 13113 2540
mp 12931 13099 13114
mp 1618 12929 13115
imp 1786 2115
all 13117
imp 13118 9756
imp 9756 13118
imp 13120 89
imp 13119 13121
imp 1742 1743
all 13123
imp 12758 1029
all 13125
imp 2300 2493
all 13127
= 128 255
imp 13129 89
all 13130
imp 13131 89
imp 13128 13132
imp 13132 13128
imp 13134 89
imp 13133 13135
imp 13136 89
imp 2310 13137
imp 13126 13138
imp 1036 13139
imp 2213 13140
imp 6830 2217
all 13142
imp 13143 1618
imp 1618 13143
imp 13145 89
imp 13144 13146
imp 13147 89
imp 6524 13148
imp 12956 13149
imp 6259 13150
imp 6519 13151
all 13152
imp 7675 651
all 13154
imp 13155 12120
imp 12120 13155
imp 13157 89
imp 13156 13158
imp 13159 89
imp 6618 13160
imp 12988 13161
imp 1586 13162
imp 6612 13163
all 13164
all 13165
spec 13035 5 13036
spec 13166 142 13167
spec 13153 127 13168
spec 13141 17 13169
mp 1753 13170 13049
mp 730 13171 2540
imp 12771 13126
spec 13054 127 13075
spec 13173 17 13174
mp 1770 13175 2540
mp 13124 13172 13176
imp 12771 2433
spec 13082 127 13087
spec 13178 17 13179
mp 1770 13180 2540
mp 1753 13181 13049
mp 730 13182 2540
mp 1759 13177 13183
mp 13119 2540 2540
intro 13185
intro 13186
mp 13122 13184 13187
intro 13188
dne 13189
imp 2442 13128
spec 13104 5 13111
spec 13191 1 13192
mp 1807 13193 2540
mp 13118 13190 13194
mp 9756 13116 13195
mp 912 2540 13196
intro 13197
imp 1786 1677
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 1683 1796
imp 1753 13204
imp 13205 89
imp 13203 13206
imp 13207 89
imp 13208 89
imp 1675 13209
imp 13210 89
imp 13211 89
imp 1771 13212
imp 13213 89
imp 1674 664
imp 2300 1677
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
imp 1683 2310
imp 2213 13221
imp 13222 89
imp 13220 13223
imp 13224 89
imp 13225 89
imp 13215 13226
imp 13227 89
imp 13228 89
imp 2286 13229
imp 13230 89
imp 13231 664
imp 6865 1677
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 1683 6524
imp 6519 13238
imp 13239 89
imp 13237 13240
imp 13241 89
imp 13242 89
imp 1675 13243
imp 13244 89
imp 13245 89
imp 6850 13246
imp 13247 89
imp 13248 753
all 13249
spec 1698 255 2540
spec 13250 5 13251
spec 13232 1 13252
imp 206 664
= 832 5
imp 13255 89
imp 2300 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 207 2274
imp 2213 13262
imp 13263 89
imp 13261 13264
imp 13265 89
imp 13266 89
imp 13254 13267
imp 13268 89
imp 13269 89
imp 2286 13270
imp 13271 89
subst 13272 142 0 2540 2540
mp 13214 13253 13273
subst 1819 5 0 13274 6361
imp 1674 799
imp 9637 89
imp 1742 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
imp 1683 1759
imp 1753 13283
imp 13284 89
imp 13282 13285
imp 13286 89
imp 13287 89
imp 13276 13288
imp 13289 89
imp 13290 89
imp 1710 13291
imp 13292 89
imp 1674 666
imp 12758 1677
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 13299 13223
imp 13300 89
imp 13301 89
imp 13294 13302
imp 13303 89
imp 13304 89
imp 12744 13305
imp 13306 89
imp 13307 666
spec 13250 127 13251
spec 13308 17 13309
imp 206 666
= 8727 5
imp 13312 89
imp 12758 13313
imp 13314 89
imp 13315 89
all 13316
imp 13317 89
= 2269 142
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 207 13323
imp 2213 13324
imp 13325 89
imp 13318 13326
imp 13327 89
imp 13328 89
imp 13311 13329
imp 13330 89
imp 13331 89
imp 12744 13332
imp 13333 89
subst 13334 142 0 2540 2540
mp 13293 13310 13335
subst 12212 0 5 13275 13336
mp 912 2540 13337
intro 13338
mp 730 13198 13339
intro 13340
dne 13341
mp 912 2540 13342
intro 13343
imp 2442 2286
imp 12808 6850
all 13346
imp 13070 6962
all 13348
all 13349
spec 1703 255 2540
spec 13350 142 13351
spec 13347 5 13352
spec 13345 1 13353
mp 1807 13354 2540
mp 1709 13355 2540
subst 1819 5 0 13356 6361
imp 12771 12744
spec 13347 127 13352
spec 13358 17 13359
mp 1770 13360 2540
mp 1709 13361 2540
subst 12212 0 5 13357 13362
mp 912 2540 13363
intro 13364
mp 12921 13344 13365
intro 13366
dne 13367
intro 13368
intro 13369
gen 13370
gen 13371
gen 13372
gen 13373
gen 13374
gen 13375
mp 1815 12920 13376
intro 13377
mp 663 2540 2540
intro 13379
mp 1641 2540 2540
intro 13381
intro 13382
mp 1643 2540 13383
intro 13384
dne 13385
mp 1641 13380 13386
intro 13387
mp 1639 2540 2540
intro 13389
intro 13390
mp 1643 2540 13391
intro 13392
dne 13393
mp 1639 13388 13394
intro 13395
mp 1644 2540 2540
intro 13397
intro 13398
mp 1646 2540 13399
intro 13400
dne 13401
mp 1644 13396 13402
intro 13403
mp 925 2540 2540
intro 13405
intro 13406
mp 1646 2540 13407
intro 13408
dne 13409
mp 925 13404 13410
intro 13411
mp 1647 2540 2540
intro 13413
intro 13414
mp 1649 2540 13415
intro 13416
dne 13417
mp 1647 13412 13418
intro 13419
mp 1633 2540 2540
intro 13421
intro 13422
mp 1649 2540 13423
intro 13424
dne 13425
mp 1633 13420 13426
intro 13427
mp 1650 13428 2540
intro 13429
intro 13430
gen 13431
gen 13432
gen 13433
gen 13434
mp 1704 13378 13435
intro 13436
mp 1674 2540 8456
intro 13438
mp 1686 2540 2540
intro 13440
intro 13441
mp 1688 2540 13442
intro 13443
dne 13444
mp 1686 13439 13445
intro 13446
mp 1682 2540 2540
intro 13448
intro 13449
mp 1688 2540 13450
intro 13451
dne 13452
mp 1682 13447 13453
intro 13454
mp 1689 2540 2540
intro 13456
intro 13457
mp 1691 2540 13458
intro 13459
dne 13460
mp 1689 13455 13461
intro 13462
mp 1675 2540 2540
intro 13464
intro 13465
mp 1691 2540 13466
intro 13467
dne 13468
mp 1675 13463 13469
intro 13470
mp 1692 2540 2540
intro 13472
intro 13473
mp 1694 2540 13474
intro 13475
dne 13476
mp 1692 13471 13477
intro 13478
mp 1673 2540 2540
intro 13480
intro 13481
mp 1694 2540 13482
intro 13483
dne 13484
mp 1673 13479 13485
intro 13486
mp 1695 13487 2540
intro 13488
gen 13489
gen 13490
gen 13491
mp 1699 13437 13492
intro 13493
spec 649 5 2540
imp 831 833
imp 1770 13496
imp 12758 2263
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 2277
imp 13503 89
imp 13504 89
imp 4944 13505
imp 13506 89
imp 13507 89
imp 12744 13508
imp 13509 89
imp 1742 719
imp 13510 13511
all 13512
imp 3544 664
imp 7399 7631
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 13519 7644
imp 13520 89
imp 13521 89
imp 13514 13522
imp 13523 89
imp 13524 89
imp 7385 13525
imp 13526 89
imp 2460 1029
imp 13527 13528
all 13529
all 13530
imp 6942 834
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
= 3121 17
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
imp 844 13541
imp 6612 13542
imp 13543 89
imp 13536 13544
imp 13545 89
imp 13546 89
imp 800 13547
imp 13548 89
imp 13549 89
imp 6928 13550
imp 13551 89
imp 6865 876
imp 13552 13553
all 13554
all 13555
all 13556
spec 882 142 2540
spec 13557 127 13558
spec 13531 17 13559
spec 13513 5 13560
spec 13497 1 13561
mp 861 13562 2540
mp 875 13563 2540
mp 876 13495 13564
intro 13565
intro 13566
gen 13567
intro 13568
gen 13569
gen 13570
gen 13571
gen 13572
mp 1668 13494 13573
intro 13574
mp 729 2540 2540
mp 1586 13576 2540
intro 13577
mp 1641 13578 13386
intro 13579
mp 1639 13580 13394
intro 13581
mp 1644 13582 13402
intro 13583
mp 925 13584 13410
intro 13585
mp 1647 13586 13418
intro 13587
mp 1633 13588 13426
intro 13589
mp 1650 13590 2540
intro 13591
intro 13592
intro 13593
gen 13594
gen 13595
gen 13596
gen 13597
mp 1661 13575 13598
intro 13599
intro 13564
gen 13601
intro 13602
gen 13603
gen 13604
gen 13605
gen 13606
mp 1656 13600 13607
intro 13608
imp 1610 89
all 13610
imp 609 1728
all 13612
all 13613
imp 13614 627
imp 13615 89
imp 13616 89
imp 387 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
spec 1478 142 2540
spec 13628 5 13629
imp 6251 89
all 13631
imp 609 2247
all 13633
all 13634
imp 13635 627
imp 13636 89
imp 13637 89
imp 387 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
spec 1478 255 2540
spec 13649 142 13650
= 4730 142
= 11392 255
imp 13653 89
all 13654
imp 13655 89
= 2269 127
imp 13657 89
all 13658
imp 13659 89
= 11392 2135
imp 13661 89
all 13662
imp 13663 89
* 11556 1
= 13665 163
imp 13666 89
all 13667
imp 13668 89
imp 13669 6523
imp 1586 13670
* 161 1
= 13672 906
imp 13673 89
all 13674
imp 13675 89
imp 13676 1483
imp 844 13677
all 13678
spec 1595 5 2540
spec 13679 392 13680
spec 13671 17 13681
= 255 1
subst 9636 4730 142 2540 9640
subst 13683 4730 0 9638 13684
mp 666 2540 13685
intro 13686
mp 2403 13682 13687
= 13665 5
imp 13689 89
all 13690
imp 13691 89
subst 13692 142 4730 13684 2540
mp 13664 13688 13693
mp 13660 2540 13694
intro 13695
= 11392 5
imp 13697 89
all 13698
imp 13699 89
= 13665 17
imp 13701 89
all 13702
imp 13703 89
imp 1483 13692
imp 13704 13705
* 11737 1
= 13707 17
imp 13708 89
all 13709
imp 13710 89
= 13707 5
imp 13712 89
all 13713
imp 13714 89
imp 1483 13715
imp 13711 13716
all 13717
spec 1491 393 2540
spec 13718 1 13719
spec 13706 142 13720
= 184 3436
imp 13722 89
all 13723
imp 13724 89
imp 13725 1728
all 13726
all 13727
s 11737
+ 13729 1
s 474
* 13731 5
s 13732
= 13730 13733
imp 13734 89
all 13735
imp 13736 89
* 1 13733
+ 13738 11737
= 17 13739
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
imp 13737 13744
imp 13745 89
imp 13746 89
imp 13728 13747
imp 13748 89
imp 13749 89
imp 387 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
= 254 392
imp 13759 89
all 13760
imp 13761 89
= 4420 479
imp 13763 89
all 13764
imp 13765 89
= 184 4551
imp 13767 89
all 13768
imp 13769 89
imp 13770 2247
all 13771
all 13772
* 255 801
s 13774
+ 13775 1
s 1001
* 13777 5
s 13778
= 13776 13779
imp 13780 89
all 13781
imp 13782 89
* 1 13779
+ 13784 13774
= 17 13785
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 13783 13790
imp 13791 89
imp 13792 89
imp 13773 13793
imp 13794 89
imp 13795 89
imp 387 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
all 13802
imp 13803 89
imp 6426 13692
imp 13804 13805
imp 13766 13806
= 5241 531
imp 13808 89
all 13809
imp 13810 89
= 184 2584
imp 13812 89
all 13813
imp 13814 89
imp 13815 6496
all 13816
all 13817
s 3436
* 13819 5
s 13820
= 254 13821
imp 13822 89
all 13823
imp 13824 89
* 1 13821
+ 13826 142
= 17 13827
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
imp 13825 13832
imp 13833 89
imp 13834 89
imp 13818 13835
imp 13836 89
imp 13837 89
imp 387 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 6510 1483
imp 13846 13847
imp 13811 13848
all 13849
= 6042 127
imp 13851 89
all 13852
imp 13853 89
= 184 2586
imp 13855 89
all 13856
imp 13857 89
imp 13858 2580
all 13859
all 13860
s 4551
* 13862 5
s 13863
= 254 13864
imp 13865 89
all 13866
imp 13867 89
* 1 13864
+ 13869 142
= 17 13870
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
imp 13868 13875
imp 13876 89
imp 13877 89
imp 13861 13878
imp 13879 89
imp 13880 89
imp 387 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
imp 6974 1483
imp 13889 13890
imp 13854 13891
all 13892
all 13893
imp 4419 1566
imp 13895 89
imp 13896 89
imp 387 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 7095 1483
imp 13905 13906
imp 147 13907
all 13908
all 13909
all 13910
spec 1584 392 2540
spec 13911 276 13912
spec 13894 255 13913
spec 13850 393 13914
spec 13807 1 13915
= 1705 142
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
spec 13046 127 13047
mp 13921 13922 2540
mp 13762 13916 13923
imp 671 1728
all 13925
all 13926
imp 13927 1566
imp 13928 89
imp 13929 89
imp 387 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
* 127 801
s 13939
+ 13940 1
= 13941 13779
imp 13942 89
all 13943
imp 13944 89
+ 13784 13939
= 17 13946
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 13945 13951
imp 13952 89
imp 13953 89
imp 13773 13954
imp 13955 89
imp 13956 89
imp 387 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 2261 13965
imp 609 6496
all 13967
all 13968
imp 13969 627
imp 13970 89
imp 13971 89
imp 387 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
imp 478 6496
all 13981
all 13982
* 127 1712
s 13984
+ 13985 1
= 13986 501
imp 13987 89
all 13988
imp 13989 89
+ 506 13984
= 17 13991
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
imp 13990 13996
imp 13997 89
imp 13998 89
imp 13983 13999
imp 14000 89
imp 14001 89
imp 387 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 13980 14010
all 14011
spec 1473 392 2540
spec 14012 127 14013
spec 13966 5 14014
mp 13938 14015 2540
mp 13758 13924 14016
mp 6251 14017 2540
mp 13700 13721 14018
imp 6426 2115
spec 14020 1 2540
mp 6251 14021 2540
mp 983 14019 14022
mp 13656 13696 14023
intro 14024
imp 2261 1743
spec 14026 5 2540
mp 13938 14027 2540
mp 13652 14025 14028
mp 89 2540 14029
intro 14030
gen 14031
mp 13632 13651 14032
intro 14033
dne 14034
mp 89 2540 14035
intro 14036
gen 14037
mp 13611 13630 14038
intro 14039
dne 14040
intro 14041
dne 14042
intro 14043
mp 1619 2540 14044
imp 13927 707
imp 14046 89
imp 14047 89
imp 387 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 14056 89
all 14057
spec 13649 17 13650
imp 1483 735
imp 12043 14060
all 14061
spec 1491 5 2540
spec 14062 1 14063
spec 1489 142 14064
= 2225 255
imp 14066 89
all 14067
imp 14068 89
= 4420 4553
imp 14070 89
all 14071
imp 14072 89
+ 4558 255
= 17 14074
imp 14075 89
all 14076
imp 14077 89
imp 14078 89
imp 14073 14079
imp 14080 89
imp 14081 89
imp 6415 14082
imp 14083 89
imp 14084 89
imp 387 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
imp 2261 1487
imp 14093 14094
imp 14069 14095
= 6474 392
imp 14097 89
all 14098
imp 14099 89
imp 6499 6122
imp 14101 89
imp 14102 89
imp 387 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
imp 6791 1483
imp 14111 14112
imp 14100 14113
all 14114
= 6581 127
imp 14116 89
all 14117
imp 14118 89
imp 2583 5064
imp 14120 89
imp 14121 89
imp 387 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
imp 14130 13890
imp 14119 14131
all 14132
all 14133
spec 13911 255 13912
spec 14134 127 14135
spec 14115 5 14136
spec 14096 1 14137
mp 13920 14138 2540
mp 6555 14139 2540
mp 14056 14140 2540
mp 1483 14065 14141
spec 981 17 2540
spec 14026 1 2540
mp 14056 14144 2540
mp 833 14143 14145
intro 14146
mp 983 14142 14147
mp 10862 2540 14148
intro 14149
gen 14150
mp 14058 14059 14151
intro 14152
dne 14153
intro 14154
gen 14155
intro 14156
mp 1620 14045 14157
intro 14158
intro 14159
intro 14160
intro 14161
intro 14162
gen 14163
gen 14164
gen 14165
gen 14166
gen 14167
mp 1632 13609 14168
intro 14169
spec 1116 1 2540
= 142 208
imp 14172 89
all 14173
spec 213 127 2540
mp 844 14175 2540
= 163 17
* 163 208
= 14178 235
* 161 208
= 14180 6370
= 161 127
imp 14181 14182
* 1515 208
= 14184 236
= 1515 5
imp 14185 14186
all 14187
spec 244 163 2540
spec 14188 17 14189
spec 14183 1 14190
= 13672 1114
= 4848 1
* 2325 17
= 14194 1
subst 14195 161 2130 4851 2540
= 1 14194
* 4716 17
= 14198 1
= 4836 1
* 8671 142
spec 8764 142 8765
= 4848 3104
spec 8728 5 8729
refl 9689
law 14205
subst 14203 163 8671 14204 14206
= 1 4848
* 142 70
= 13672 14209
spec 8751 5 8752
spec 14210 142 14211
subst 14208 9689 9680 14212 14206
subst 14200 9689 14201 14207 14213
subst 14200 14201 8693 14202 14214
* 142 3052
= 14216 731
refl 9700
law 14218
subst 14217 906 3090 3107 14219
* 4716 1
* 142 845
= 14221 14222
spec 8751 142 8752
spec 14223 5 14224
subst 14199 9700 9680 14220 14225
subst 14199 9680 8693 14215 14226
= 14194 832
spec 3105 127 3106
refl 9665
law 14230
subst 14228 896 8692 14229 14231
subst 14195 9677 8693 14227 14232
subst 14197 9665 8693 14233 14231
subst 14193 14201 8693 14202 14207
subst 14193 8693 9665 14234 14235
subst 14193 9665 2130 14196 14236
subst 14192 142 208 2540 14237
mp 14179 14191 14238
mp 14177 2540 14239
intro 14240
gen 14241
mp 14174 14176 14242
intro 14243
dne 14244
mp 1480 14171 14245
intro 14246
mp 1118 2540 14247
intro 14248
gen 14249
mp 1590 2540 14250
intro 14251
dne 14252
intro 14253
intro 14254
gen 14255
gen 14256
gen 14257
mp 1596 14170 14258
intro 14259
spec 13649 1 13650
= 4420 1003
imp 14262 89
all 14263
imp 14264 89
+ 1008 255
= 17 14266
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 14265 14271
imp 14272 89
imp 14273 89
imp 1731 14274
imp 14275 89
imp 14276 89
imp 387 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
= 8568 1003
imp 14286 89
all 14287
imp 14288 89
+ 1008 3079
= 17 14290
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
imp 14289 14295
imp 14296 89
imp 14297 89
imp 1731 14298
imp 14299 89
imp 14300 89
imp 387 14301
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
* 479 142
s 14310
+ 14311 1
= 14312 3438
imp 14313 89
all 14314
imp 14315 89
+ 3443 14310
= 17 14317
imp 14318 89
all 14319
imp 14320 89
imp 14321 89
imp 14316 14322
imp 14323 89
imp 14324 89
imp 12747 14325
imp 14326 89
imp 14327 89
imp 387 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 12758 11997
imp 14336 14337
= 254 4553
imp 14339 89
all 14340
imp 14341 89
+ 4558 142
= 17 14343
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
imp 14342 14348
imp 14349 89
imp 14350 89
imp 12959 14351
imp 14352 89
imp 14353 89
imp 387 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 12970 119
imp 14362 14363
all 14364
imp 6974 119
imp 5676 14366
all 14367
all 14368
spec 791 392 2540
spec 14369 142 14370
spec 14365 1114 14371
spec 14338 17 14372
imp 1294 2247
all 14374
all 14375
= 14312 3400
imp 14377 89
all 14378
imp 14379 89
+ 3405 14310
= 17 14381
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
imp 14380 14386
imp 14387 89
imp 14388 89
imp 14376 14389
imp 14390 89
imp 14391 89
imp 387 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
+ 1712 479
= 184 14401
imp 14402 89
all 14403
imp 14404 89
imp 14405 2247
all 14406
all 14407
s 11199
+ 14409 1
+ 672 255
s 14411
* 14412 5
s 14413
= 14410 14414
imp 14415 89
all 14416
imp 14417 89
* 1 14414
+ 14419 11199
= 17 14420
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 14418 14425
imp 14426 89
imp 14427 89
imp 14408 14428
imp 14429 89
imp 14430 89
imp 387 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 2460 14439
imp 8563 6496
all 14441
all 14442
s 10549
+ 14444 1
= 14445 8572
imp 14446 89
all 14447
imp 14448 89
+ 8577 10549
= 17 14450
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
imp 14449 14455
imp 14456 89
imp 14457 89
imp 14443 14458
imp 14459 89
imp 14460 89
imp 387 14461
imp 14462 89
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
imp 13980 14469
all 14470
= 5241 3438
imp 14472 89
all 14473
imp 14474 89
+ 3443 392
= 17 14476
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 14475 14481
imp 14482 89
imp 14483 89
imp 6240 14484
imp 14485 89
imp 14486 89
imp 387 14487
imp 14488 89
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
imp 609 2580
all 14496
all 14497
imp 14498 627
imp 14499 89
imp 14500 89
imp 387 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 4505 2580
all 14510
all 14511
imp 14512 8626
imp 14513 89
imp 14514 89
imp 387 14515
imp 14516 89
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
all 14521
imp 14522 89
imp 14509 14523
all 14524
all 14525
imp 6426 14526
imp 1511 2861
all 14528
all 14529
imp 14530 1535
imp 14531 89
imp 14532 89
imp 387 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
imp 8558 14541
all 14542
all 14543
imp 13980 14544
all 14545
spec 1552 392 2540
spec 14546 255 14547
spec 14527 127 14548
mp 14495 14549 2540
spec 14471 5 14550
spec 14440 1 14551
mp 13625 14552 2540
subst 14400 1266 142 2540 14553
mp 14309 14373 14554
mp 14285 14555 2540
= 1114 1114
= 731 906
imp 14558 89
spec 14559 1 2540
mp 14557 14560 5862
intro 14561
subst 1040 1114 17 14556 14562
mp 1992 2540 14563
intro 14564
gen 14565
mp 13627 14261 14566
intro 14567
dne 14568
mp 1118 2540 14569
intro 14570
gen 14571
mp 146 2540 14572
intro 14573
dne 14574
intro 14575
intro 14576
intro 14577
gen 14578
gen 14579
gen 14580
gen 14581
gen 14582
mp 1585 14260 14583
intro 14584
imp 478 688
all 14586
all 14587
imp 14588 515
imp 14589 89
imp 14590 89
imp 387 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
+ 531 474
= 184 14600
imp 14601 89
all 14602
imp 14603 89
imp 14604 688
all 14605
all 14606
+ 392 253
s 14608
* 14609 5
s 14610
= 1517 14611
imp 14612 89
all 14613
imp 14614 89
* 1 14611
+ 14616 1515
= 17 14617
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
imp 14615 14622
imp 14623 89
imp 14624 89
imp 14607 14625
imp 14626 89
imp 14627 89
imp 387 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 14599 14636
all 14637
imp 1548 14638
all 14639
imp 391 547
all 14641
all 14642
imp 14643 429
imp 14644 89
imp 14645 89
imp 387 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
+ 479 0
= 184 14655
imp 14656 89
all 14657
imp 14658 89
imp 14659 547
all 14660
all 14661
+ 255 0
s 14663
* 14664 5
s 14665
= 8489 14666
imp 14667 89
all 14668
imp 14669 89
* 1 14666
+ 14671 896
= 17 14672
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 14670 14677
imp 14678 89
imp 14679 89
imp 14662 14680
imp 14681 89
imp 14682 89
imp 387 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 14654 14691
all 14692
ind 1548
+ 531 0
= 184 14695
imp 14696 89
all 14697
imp 14698 89
imp 14699 688
all 14700
all 14701
+ 392 0
s 14703
* 14704 5
s 14705
= 416 14706
imp 14707 89
all 14708
imp 14709 89
* 1 14706
+ 14711 127
= 17 14712
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 14710 14717
imp 14718 89
imp 14719 89
imp 14702 14720
imp 14721 89
imp 14722 89
imp 387 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
= 1 69
imp 391 688
all 14733
all 14734
imp 14735 429
imp 14736 89
imp 14737 89
imp 387 14738
imp 14739 89
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
imp 14746 441
spec 443 127 2540
spec 14747 1 14748
mp 14654 14749 2540
subst 5651 1 51 14750 5856
spec 53 5 2540
subst 9794 51 1 14751 14752
refl 59
law 14754
subst 14732 59 5 14753 14755
imp 1294 688
all 14757
all 14758
= 4420 3400
imp 14760 89
all 14761
imp 14762 89
+ 3405 255
= 17 14764
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
imp 14763 14769
imp 14770 89
imp 14771 89
imp 14759 14772
imp 14773 89
imp 14774 89
imp 387 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
+ 17 0
= 1 10232
add0 17
law 14786
refl 14784
law 14788
subst 14785 14784 17 14787 14789
subst 14783 17 14784 14790 2540
subst 14731 5 59 14756 14791
intro 14792
gen 14793
mp 14693 14694 14794
= 5 3104
imp 14796 89
imp 1610 14797
imp 14798 89
imp 14799 89
all 14800
= 184 1001
imp 14802 89
all 14803
imp 14804 89
imp 14805 817
all 14806
all 14807
s 256
* 14809 5
s 14810
= 416 14811
imp 14812 89
all 14813
imp 14814 89
* 1 14811
+ 14816 127
= 17 14817
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 14815 14822
imp 14823 89
imp 14824 89
imp 14808 14825
imp 14826 89
imp 14827 89
imp 387 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
= 5 4769
imp 14837 89
imp 14056 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14836 14843
imp 478 1728
all 14845
all 14846
imp 14847 515
imp 14848 89
imp 14849 89
imp 387 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
= 5 11229
imp 14859 89
imp 2460 14860
imp 14861 89
imp 14862 89
all 14863
imp 14864 89
imp 14858 14865
all 14866
spec 588 142 2540
spec 14867 5 14868
spec 14844 1 14869
mp 14599 14870 2540
+ 672 1001
= 184 14872
imp 14873 89
all 14874
imp 14875 89
imp 14876 817
all 14877
all 14878
* 392 142
s 14880
+ 14881 1
+ 479 256
s 14883
* 14884 5
s 14885
= 14882 14886
imp 14887 89
all 14888
imp 14889 89
* 1 14886
+ 14891 14880
= 17 14892
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 14890 14897
imp 14898 89
imp 14899 89
imp 14879 14900
imp 14901 89
imp 14902 89
imp 387 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
+ 801 3436
= 184 14912
imp 14913 89
all 14914
imp 14915 89
imp 14916 1728
all 14917
all 14918
s 14600
* 14920 5
s 14921
= 416 14922
imp 14923 89
all 14924
imp 14925 89
* 1 14922
+ 14927 127
= 17 14928
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 14926 14933
imp 14934 89
imp 14935 89
imp 14919 14936
imp 14937 89
imp 14938 89
imp 387 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
* 1114 255
* 906 392
= 14949 1
* 127 3104
* 142 393
= 14952 731
subst 1819 5 3104 2540 6361
refl 14951
law 14955
subst 14953 3104 5 14954 14956
* 1 1444
= 1 14952
= 14952 1
* 578 255
spec 8737 255 8738
= 14949 4769
refl 14948
law 14964
subst 14963 1114 578 8743 14965
= 1 14949
spec 4752 255 8753
subst 14967 14948 14951 14968 14965
subst 14960 14948 14961 14966 14969
subst 14960 14961 14958 14962 14970
subst 14959 14951 14958 14971 14956
subst 14950 14961 14958 14962 14966
subst 14950 14958 14951 14972 14973
subst 14950 14951 163 14957 14974
imp 1294 1728
all 14976
all 14977
* 14310 672
s 14979
+ 14980 1
= 14981 3400
imp 14982 89
all 14983
imp 14984 89
+ 3405 14979
= 17 14986
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 14985 14991
imp 14992 89
imp 14993 89
imp 14978 14994
imp 14995 89
imp 14996 89
imp 387 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
s 148
+ 142 183
+ 255 127
s 15008
= 15009 1
+ 51 11882
+ 255 276
= 1 15012
= 15012 1
+ 51 17
+ 142 15015
+ 51 127
+ 255 15017
= 15018 1
+ 51 148
+ 51 15008
= 15021 445
spec 11336 17 11337
refl 15020
law 15024
subst 15022 148 11882 15023 15025
+ 255 445
+ 51 793
= 15027 15028
spec 11576 51 11577
spec 15029 17 15030
subst 15019 15020 15011 15026 15031
= 15012 793
= 276 1
+ 17 51
spec 11620 51 11621
+ 127 51
= 1 15037
= 15037 1
s 14784
s 10232
= 15041 208
refl 15040
law 15043
subst 15042 14784 17 14787 15044
addS 17 0
law 15046
subst 15039 15040 183 15045 15047
refl 15035
law 15049
subst 15038 15035 183 15048 15050
subst 15034 15035 15015 15036 15051
refl 15007
law 15053
subst 15033 183 15015 15052 15054
subst 15014 15016 15011 15032 15055
subst 15013 15007 15011 15056 15054
+ 11882 51
+ 127 255
+ 15059 51
= 15060 1
+ 51 142
+ 17 15062
+ 127 445
+ 51 128
= 15064 15065
+ 142 8
+ 5 143
= 15067 15068
all 15069
spec 34 17 2540
spec 15070 51 15071
spec 15066 142 15072
+ 142 51
+ 17 15074
+ 255 51
+ 127 15076
= 15077 128
spec 11336 51 11337
refl 15075
law 15080
subst 15078 15074 15062 15079 15081
+ 15059 1
+ 127 793
= 15083 15084
= 12101 15067
all 15086
spec 23 17 2540
spec 15087 142 15088
spec 15085 51 15089
subst 15061 15075 15063 15082 15090
subst 15061 15063 15011 15073 15091
s 11882
= 1 15060
+ 11882 0
s 15095
+ 15059 0
s 15097
= 15098 208
add0 11882
law 15100
refl 15096
law 15102
subst 15099 15095 11882 15101 15103
addS 11882 0
law 15105
subst 15061 15096 15093 15104 15106
refl 15058
law 15108
subst 15094 15058 15093 15107 15109
= 15009 208
refl 15006
law 15112
subst 15111 148 11882 15023 15113
subst 15010 15093 15058 15110 15114
subst 15010 15058 15011 15092 15115
subst 15010 15011 15007 15057 15116
+ 672 479
= 184 15118
imp 15119 89
all 15120
imp 15121 89
imp 15122 817
all 15123
all 15124
+ 479 255
s 15126
* 15127 5
s 15128
= 8568 15129
imp 15130 89
all 15131
imp 15132 89
* 1 15129
+ 15134 3079
= 17 15135
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
imp 15133 15140
imp 15141 89
imp 15142 89
imp 15125 15143
imp 15144 89
imp 15145 89
imp 387 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
+ 801 531
= 184 15155
imp 15156 89
all 15157
imp 15158 89
imp 15159 1728
all 15160
all 15161
s 1507
* 15163 5
s 15164
= 416 15165
imp 15166 89
all 15167
imp 15168 89
* 1 15165
+ 15170 127
= 17 15171
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
imp 15169 15176
imp 15177 89
imp 15178 89
imp 15162 15179
imp 15180 89
imp 15181 89
imp 387 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
s 15155
= 184 15191
imp 15192 89
all 15193
imp 15194 89
imp 15195 1728
all 15196
all 15197
s 11699
+ 15199 1
s 15163
* 15201 5
s 15202
= 15200 15203
imp 15204 89
all 15205
imp 15206 89
* 1 15203
+ 15208 11699
= 17 15209
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 15207 15214
imp 15215 89
imp 15216 89
imp 15198 15217
imp 15218 89
imp 15219 89
imp 387 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 15190 15228
imp 478 2247
all 15230
all 15231
= 13941 501
imp 15233 89
all 15234
imp 15235 89
+ 506 13939
= 17 15237
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
imp 15236 15242
imp 15243 89
imp 15244 89
imp 15232 15245
imp 15246 89
imp 15247 89
imp 387 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
all 15254
imp 15255 89
imp 13646 15256
all 15257
spec 1473 255 2540
spec 15258 148 15259
spec 15229 1114 15260
= 14410 15165
imp 15262 89
all 15263
imp 15264 89
+ 15170 11199
= 17 15266
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
imp 15265 15271
imp 15272 89
imp 15273 89
imp 15162 15274
imp 15275 89
imp 15276 89
imp 387 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
imp 14056 15285
spec 15286 1 2540
mp 1610 15287 2540
mp 15154 15261 15288
subst 15005 15006 15007 15117 15289
subst 14947 14948 163 14975 15290
intro 15291
mp 14796 2540 2540
intro 15293
intro 15294
mp 14798 2540 15295
intro 15296
dne 15297
mp 14796 15292 15298
intro 15299
mp 1610 2540 2540
intro 15301
intro 15302
mp 14798 2540 15303
intro 15304
dne 15305
mp 1610 15300 15306
intro 15307
mp 14799 15308 2540
mp 14911 2540 15309
intro 15310
gen 15311
mp 14801 14871 15312
intro 15313
dne 15314
intro 15315
gen 15316
intro 15317
gen 15318
mp 14640 14795 15319
intro 15320
gen 15321
gen 15322
gen 15323
mp 1553 14585 15324
intro 15325
= 4751 17
spec 12075 59 2540
* 255 69
= 15329 1
* 3052 5
= 15331 1
= 15331 64
refl 4750
law 15334
subst 15333 906 127 2540 15335
subst 15332 1114 17 2540 15336
= 1 15331
spec 4884 1 4885
subst 15338 4750 4751 15339 15335
subst 15330 4750 17 15337 15340
mp 15327 15328 15341
intro 15342
mp 12077 2540 15343
intro 15344
gen 15345
mp 1117 2540 15346
intro 15347
dne 15348
mp 12043 2540 15349
intro 15350
gen 15351
mp 1117 2540 15352
intro 15353
dne 15354
intro 15355
intro 15356
gen 15357
gen 15358
gen 15359
mp 1492 15326 15360
intro 15361
imp 526 89
all 15363
imp 15364 89
imp 1477 15365
all 15366
imp 440 89
all 15368
imp 15369 89
ind 1477
spec 15368 51 2540
spec 1112 1 2540
mp 1112 15372 15373
intro 15374
mp 15370 15371 15375
imp 14805 547
all 15377
all 15378
imp 15379 14825
imp 15380 89
imp 15381 89
imp 387 15382
imp 15383 89
imp 15384 89
all 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
spec 15391 832 2540
s 4721
+ 15395 1
= 15396 14811
imp 15397 89
all 15398
imp 15399 89
+ 14816 4721
= 17 15401
imp 15402 89
all 15403
imp 15404 89
imp 15405 89
imp 15400 15406
imp 15407 89
imp 15408 89
imp 15379 15409
imp 15410 89
imp 15411 89
imp 387 15412
imp 15413 89
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
all 15418
imp 15419 89
imp 577 15420
s 11273
+ 15422 1
= 15423 501
imp 15424 89
all 15425
imp 15426 89
+ 506 11273
= 17 15428
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
imp 15427 15433
imp 15434 89
imp 15435 89
imp 14588 15436
imp 15437 89
imp 15438 89
imp 387 15439
imp 15440 89
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
imp 1506 15447
all 15448
spec 1473 17 2540
spec 15449 5 15450
spec 15421 1 15451
mp 638 15452 2540
mp 1470 15394 15453
intro 15454
mp 15393 2540 15455
intro 15456
gen 15457
mp 1476 2540 15458
intro 15459
dne 15460
intro 15461
gen 15462
mp 15367 15376 15463
gen 15464
mp 1479 15362 15465
intro 15466
s 9400
+ 15468 1
= 15469 14811
imp 15470 89
all 15471
imp 15472 89
+ 14816 9400
= 17 15474
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 15473 15479
imp 15480 89
imp 15481 89
imp 15379 15482
imp 15483 89
imp 15484 89
imp 387 15485
imp 15486 89
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 13725 688
all 15494
all 15495
s 9497
+ 15497 1
= 15498 13733
imp 15499 89
all 15500
imp 15501 89
+ 13738 9497
= 17 15503
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
imp 15502 15508
imp 15509 89
imp 15510 89
imp 15496 15511
imp 15512 89
imp 15513 89
imp 387 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
= 7 1191
imp 15523 89
all 15524
imp 15525 89
* 1 1191
+ 15527 5
= 392 15528
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 15526 15533
imp 15534 89
imp 15535 322
imp 13725 15536
all 15537
all 15538
imp 15539 89
imp 15510 15540
imp 15541 89
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
all 15546
= 416 13779
imp 15548 89
all 15549
imp 15550 89
+ 13784 127
= 17 15552
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
imp 15551 15557
imp 15558 89
imp 1309 322
imp 13770 15560
all 15561
all 15562
imp 15563 89
imp 15559 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
= 672 1379
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
imp 1377 15577
imp 15578 89
imp 15579 322
imp 609 15580
all 15581
all 15582
imp 15583 89
imp 626 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
all 15592
all 15593
spec 1402 5 2540
spec 15594 1 15595
spec 1400 276 15596
spec 15572 2130 15597
imp 13770 817
all 15599
all 15600
* 392 531
s 15602
+ 15603 1
= 15604 13779
imp 15605 89
all 15606
imp 15607 89
+ 13784 15602
= 17 15609
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
imp 15608 15614
imp 15615 89
imp 15616 89
imp 15601 15617
imp 15618 89
imp 15619 89
imp 387 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 13815 1728
all 15629
all 15630
* 479 672
s 15632
+ 15633 1
= 15634 13821
imp 15635 89
all 15636
imp 15637 89
+ 13826 15632
= 17 15639
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
imp 15638 15644
imp 15645 89
imp 15646 89
imp 15631 15647
imp 15648 89
imp 15649 89
imp 387 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
= 127 380
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
imp 378 15663
imp 15664 89
= 255 315
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
imp 313 15670
imp 15671 89
= 255 809
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
imp 808 15677
imp 15678 89
imp 15672 15679
imp 13770 15680
all 15681
all 15682
= 127 15609
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
imp 15608 15688
imp 15689 89
imp 15690 89
imp 15683 15691
imp 15692 89
imp 15693 89
imp 15665 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
spec 15656 5 2540
spec 15697 1 2540
* 51 127
s 15702
= 372 15703
imp 15704 89
all 15705
imp 15706 89
* 1 15703
+ 15708 51
= 142 15709
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
imp 15707 15714
imp 15715 89
= 445 474
imp 15717 89
all 15718
imp 15719 89
= 445 1001
imp 15721 89
all 15722
imp 15723 89
* 51 142
s 15725
= 7 15726
imp 15727 89
all 15728
imp 15729 89
* 1 15726
+ 15731 5
= 255 15732
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
imp 15730 15737
imp 15738 89
* 51 17
s 15740
= 7 15741
imp 15742 89
all 15743
imp 15744 89
* 1 15741
+ 15746 5
= 127 15747
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
imp 15745 15752
imp 15753 89
imp 15739 15754
imp 15724 15755
spec 15538 0 2540
spec 15756 51 15757
spec 449 255 2540
mp 15720 15758 15759
mp 15716 15760 2540
mp 387 2540 15761
= 5 479
imp 15763 89
* 396 255
s 15765
= 675 15766
imp 15767 89
all 15768
imp 15769 89
* 1 15766
+ 15771 673
= 392 15772
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 15770 15777
imp 15778 89
+ 396 1
= 15780 3436
imp 15781 89
all 15782
imp 15783 89
s 276
+ 15785 1
= 15786 4551
imp 15787 89
all 15788
imp 15789 89
* 15785 392
s 15791
= 7 15792
imp 15793 89
all 15794
imp 15795 89
* 1 15792
+ 15797 5
= 479 15798
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 15796 15803
imp 15804 89
* 15785 142
s 15806
= 7 15807
imp 15808 89
all 15809
imp 15810 89
* 1 15807
+ 15812 5
= 255 15813
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
imp 15811 15818
imp 15819 89
imp 15805 15820
imp 15790 15821
imp 1386 15535
imp 13815 15823
all 15824
spec 15825 6 2540
spec 15822 11593 15826
= 15786 6
imp 15828 89
all 15829
imp 15830 89
imp 9871 15831
spec 190 6 2540
spec 15832 479 15833
mp 671 15834 2540
mp 15784 15827 15835
* 276 392
s 15837
= 7 15838
imp 15839 89
all 15840
imp 15841 89
* 1 15838
+ 15843 5
= 479 15844
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
imp 15842 15849
imp 15850 89
= 804 15792
imp 15852 89
all 15853
imp 15854 89
+ 15797 802
= 479 15856
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 15855 15861
imp 15862 89
imp 15851 15863
imp 10548 15864
* 396 479
s 15866
= 1715 15867
imp 15868 89
all 15869
imp 15870 89
* 1 15867
+ 15872 1713
= 531 15873
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
imp 15871 15878
imp 15879 89
imp 1386 15880
imp 3432 15881
all 15882
spec 15883 5 2540
spec 15865 1 15884
mp 671 15885 2540
all 15825
imp 13858 1419
all 15888
all 15889
= 416 4551
imp 15891 89
all 15892
imp 15893 89
imp 363 15851
imp 15894 15895
imp 15890 15896
= 184 2865
imp 15898 89
all 15899
imp 15900 89
* 183 672
s 15902
= 7 15903
imp 15904 89
all 15905
imp 15906 89
* 1 15903
+ 15908 5
= 801 15909
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
imp 15907 15914
imp 15915 89
imp 15916 1386
imp 15901 15917
all 15918
all 15919
imp 15535 1386
imp 13815 15921
imp 15920 15922
all 15923
* 183 801
s 15925
= 7 15926
imp 15927 89
all 15928
imp 15929 89
* 1 15926
+ 15931 5
= 1712 15932
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
imp 15930 15937
imp 15938 89
imp 15939 1418
imp 1294 15940
all 15941
all 15942
imp 1309 1418
imp 1426 15944
imp 15943 15945
all 15946
all 15947
* 183 1712
s 15949
= 7 15950
imp 15951 89
all 15952
imp 15953 89
* 1 15950
+ 15955 5
= 2231 15956
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
imp 15954 15961
imp 15962 89
= 801 1302
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
imp 1300 15968
imp 15969 89
imp 15963 15970
imp 1294 15971
all 15972
all 15973
= 531 1350
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
imp 1348 15979
imp 15980 89
imp 15981 15916
imp 1426 15982
imp 15974 15983
all 15984
all 15985
all 15986
* 183 2231
s 15988
= 7 15989
imp 15990 89
all 15991
imp 15992 89
* 1 15989
+ 15994 5
= 2559 15995
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 15993 16000
imp 16001 89
imp 16002 1309
imp 1294 16003
all 16004
all 16005
imp 1433 15939
imp 1426 16007
imp 16006 16008
all 16009
all 16010
all 16011
all 16012
= 2564 1411
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
imp 1409 16018
imp 16019 89
imp 16020 1309
imp 1294 16021
all 16022
all 16023
= 2231 1302
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
imp 1300 16029
imp 16030 89
imp 1433 16031
imp 1426 16032
imp 16024 16033
all 16034
all 16035
all 16036
all 16037
all 16038
spec 1442 255 2540
spec 16039 142 16040
spec 16013 127 16041
spec 15987 17 16042
spec 15948 1001 16043
spec 15924 5 16044
spec 15897 1 16045
mp 15887 16046 2540
mp 13725 16047 2540
mp 322 16048 2540
mp 15535 15886 16049
mp 15779 15836 16050
intro 16051
= 25 531
imp 16053 89
all 16054
imp 16055 89
imp 914 9871
imp 136 16057
spec 225 5 2540
spec 16058 479 16059
= 416 6
imp 16061 89
all 16062
imp 16063 89
imp 16064 136
spec 1128 5 2540
spec 16065 479 16066
mp 13725 16067 2540
mp 16056 16060 16068
mp 15764 16069 2540
mp 671 16052 16070
mp 687 2540 16071
intro 16072
* 17 801
s 16074
+ 16075 1
s 6
* 16077 142
s 16078
= 16076 16079
imp 16080 89
all 16081
imp 16082 89
* 1 16079
+ 16084 16074
= 255 16085
imp 16086 89
all 16087
imp 16088 89
imp 16089 89
imp 16083 16090
imp 16091 89
subst 1819 5 479 2540 6361
* 13862 142
s 16094
= 804 16095
imp 16096 89
all 16097
imp 16098 89
* 1 16095
+ 16100 802
= 255 16101
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 16099 16106
imp 16107 89
* 3436 127
s 16109
= 7 16110
imp 16111 89
all 16112
imp 16113 89
* 1 16110
+ 16115 5
= 142 16116
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
imp 16114 16121
imp 16122 89
= 6042 16110
imp 16124 89
all 16125
imp 16126 89
+ 16115 479
= 142 16128
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 16127 16133
imp 16134 89
* 4551 142
s 16136
= 4550 16137
imp 16138 89
all 16139
imp 16140 89
* 1 16137
+ 16142 531
= 255 16143
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
imp 16141 16148
imp 16149 89
= 7 16137
imp 16151 89
all 16152
imp 16153 89
+ 16142 5
= 255 16155
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
imp 16154 16160
imp 16161 89
imp 16162 5648
imp 16150 16163
* 2584 255
s 16165
= 184 16166
imp 16167 89
all 16168
imp 16169 89
* 1 16166
+ 16171 17
= 392 16172
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
imp 16170 16177
imp 16178 89
= 7 16166
imp 16180 89
all 16181
imp 16182 89
+ 16171 5
= 392 16184
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 16183 16189
imp 16190 89
imp 16191 119
imp 16179 16192
all 16193
= 184 15838
imp 16195 89
all 16196
imp 16197 89
+ 15843 17
= 479 16199
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
imp 16198 16204
imp 16205 89
imp 15851 119
imp 16206 16207
all 16208
all 16209
= 531 344
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
imp 342 16215
imp 16216 89
= 531 356
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
imp 355 16222
imp 16223 89
imp 16224 119
imp 16217 16225
all 16226
all 16227
all 16228
spec 369 127 2540
spec 16229 17 16230
spec 16210 479 16231
spec 16194 392 16232
spec 16164 1 16233
* 3436 255
s 16235
= 6042 16236
imp 16237 89
all 16238
imp 16239 89
* 1 16236
+ 16241 479
= 392 16242
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
imp 16240 16247
imp 16248 89
= 4550 3436
imp 16250 89
all 16251
imp 16252 89
= 4965 4551
imp 16254 89
all 16255
imp 16256 89
* 4551 392
s 16258
= 7 16259
imp 16260 89
all 16261
imp 16262 89
* 1 16259
+ 16264 5
= 479 16265
imp 16266 89
all 16267
imp 16268 89
imp 16269 89
imp 16263 16270
imp 16271 89
imp 16272 16162
imp 16257 16273
spec 15825 479 2540
spec 16274 392 16275
spec 107 1001 2540
mp 16253 16276 16277
mp 16249 16278 2540
mp 16135 16234 16279
= 184 1231
imp 16281 89
all 16282
imp 16283 89
* 1 1231
+ 16285 17
= 255 16286
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 16284 16291
imp 16292 89
subst 16293 5 479 2540 2540
mp 16123 16280 16294
subst 16108 392 1 16295 2540
subst 16092 479 5 16093 16296
mp 687 2540 16297
intro 16298
mp 15764 16073 16299
intro 16300
dne 16301
intro 16302
intro 16303
gen 16304
gen 16305
mp 15496 2540 16306
mp 15510 16307 2540
intro 16308
mp 15513 15762 16309
intro 16310
mp 15516 15701 16311
intro 16312
mp 15699 15700 16313
intro 16314
intro 16315
mp 15539 2540 2540
intro 16317
intro 16318
mp 15541 2540 16319
intro 16320
dne 16321
mp 15539 16316 16322
intro 16323
mp 15510 2540 2540
intro 16325
intro 16326
mp 15541 2540 16327
intro 16328
dne 16329
mp 15510 16324 16330
intro 16331
mp 15542 16332 2540
mp 15658 2540 16333
intro 16334
gen 16335
mp 15544 2540 16336
intro 16337
dne 16338
mp 15628 2540 16339
intro 16340
gen 16341
mp 15547 15598 16342
intro 16343
dne 16344
intro 16345
mp 626 2540 2540
intro 16347
intro 16348
mp 628 2540 16349
intro 16350
dne 16351
mp 626 16346 16352
intro 16353
mp 612 2540 2540
intro 16355
intro 16356
mp 628 2540 16357
intro 16358
dne 16359
mp 612 16354 16360
intro 16361
mp 629 2540 2540
intro 16363
intro 16364
mp 631 2540 16365
intro 16366
dne 16367
mp 629 16362 16368
intro 16369
mp 387 2540 2540
intro 16371
intro 16372
mp 631 2540 16373
intro 16374
dne 16375
mp 387 16370 16376
intro 16377
mp 632 16378 2540
mp 15522 2540 16379
intro 16380
gen 16381
mp 634 2540 16382
intro 16383
dne 16384
mp 15493 2540 16385
intro 16386
gen 16387
mp 637 2540 16388
intro 16389
dne 16390
intro 16391
gen 16392
gen 16393
gen 16394
mp 1474 15467 16395
intro 16396
* 276 479
s 16398
= 7 16399
imp 16400 89
all 16401
imp 16402 89
* 1 16399
+ 16404 5
= 531 16405
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
imp 16403 16410
imp 16411 89
imp 16412 89
all 16413
imp 1418 89
all 16415
imp 16416 89
= 801 315
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
imp 313 16422
imp 16423 89
imp 16424 89
all 16425
imp 16426 89
all 16427
spec 472 392 2540
spec 16428 255 16429
spec 16417 5 16430
= 184 16399
imp 16432 89
all 16433
imp 16434 89
+ 16404 17
= 531 16436
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
imp 16435 16441
imp 16442 89
* 253 531
s 16444
= 7 16445
imp 16446 89
all 16447
imp 16448 89
* 1 16445
+ 16450 5
= 672 16451
imp 16452 89
all 16453
imp 16454 89
imp 16455 89
imp 16449 16456
imp 16457 89
= 184 1194
imp 16459 89
all 16460
imp 16461 89
* 1 1194
+ 16463 17
= 392 16464
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
imp 16462 16469
imp 16470 89
= 7 1194
imp 16472 89
all 16473
imp 16474 89
+ 16463 5
= 392 16476
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
imp 16475 16481
imp 16482 89
* 253 392
s 16484
= 184 16485
imp 16486 89
all 16487
imp 16488 89
* 1 16485
+ 16490 17
= 479 16491
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
imp 16489 16496
imp 16497 89
= 7 16485
imp 16499 89
all 16500
imp 16501 89
+ 16490 5
= 479 16503
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
imp 16502 16508
imp 16509 89
imp 16510 119
imp 16498 16511
* 256 479
s 16513
= 184 16514
imp 16515 89
all 16516
imp 16517 89
* 1 16514
+ 16519 17
= 531 16520
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
imp 16518 16525
imp 16526 89
= 7 16514
imp 16528 89
all 16529
imp 16530 89
+ 16519 5
= 531 16532
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
imp 16531 16537
imp 16538 89
imp 16539 119
imp 16527 16540
all 16541
* 276 531
s 16543
= 184 16544
imp 16545 89
all 16546
imp 16547 89
* 1 16544
+ 16549 17
= 672 16550
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
imp 16548 16555
imp 16556 89
= 7 16544
imp 16558 89
all 16559
imp 16560 89
+ 16549 5
= 672 16562
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
imp 16561 16567
imp 16568 89
imp 16569 119
imp 16557 16570
all 16571
all 16572
= 801 344
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
imp 342 16578
imp 16579 89
= 801 356
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
imp 355 16585
imp 16586 89
imp 16587 119
imp 16580 16588
all 16589
all 16590
all 16591
spec 369 255 2540
spec 16592 142 16593
spec 16573 17 16594
spec 16542 1 16595
spec 16512 5 16596
= 416 142
imp 16598 89
all 16599
imp 16600 89
= 254 255
imp 16602 89
all 16603
imp 16604 89
imp 16458 16510
imp 16605 16606
imp 609 15917
all 16608
spec 16609 17 2540
spec 16607 1 16610
mp 16601 16611 2540
mp 16412 16612 2540
mp 16483 16597 16613
mp 16471 16614 2540
subst 16458 1 5 16615 2540
mp 16443 2540 16616
intro 16617
gen 16618
mp 16414 16431 16619
intro 16620
dne 16621
intro 16622
intro 16623
intro 16624
gen 16625
gen 16626
gen 16627
gen 16628
gen 16629
gen 16630
gen 16631
mp 1443 16397 16632
intro 16633
imp 1182 1144
imp 597 16635
all 16636
+ 255 17
+ 16638 1
= 16639 5
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
imp 16637 16644
imp 16645 89
imp 16646 89
imp 597 16647
imp 16648 89
imp 16649 89
all 16650
+ 3391 1
= 16652 5
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
imp 1147 16657
imp 16658 89
imp 16659 89
imp 597 16660
imp 16661 89
imp 16662 89
all 16663
imp 16664 89
spec 1157 128 2540
spec 16665 5 16666
imp 1418 322
imp 530 16668
all 16669
all 16670
imp 16671 89
imp 774 16672
imp 16673 89
imp 16674 89
all 16675
imp 16676 89
imp 16677 89
all 16678
imp 16679 89
imp 1386 1357
imp 609 16681
all 16682
all 16683
imp 16684 89
all 16685
imp 12925 1144
imp 597 16687
all 16688
= 1705 5
imp 16690 89
all 16691
imp 16692 89
imp 1418 1357
imp 530 16694
all 16695
all 16696
imp 16697 89
all 16698
imp 16699 89
imp 16693 16700
imp 16689 16701
imp 597 16702
imp 15916 1357
imp 1294 16704
all 16705
all 16706
imp 16707 89
all 16708
imp 16709 89
imp 13044 16710
imp 1147 16711
imp 597 16712
all 16713
= 6474 5
imp 16715 89
all 16716
imp 16717 89
= 1712 1302
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
imp 1300 16723
imp 16724 89
imp 16725 1357
imp 1294 16726
all 16727
all 16728
imp 16729 89
all 16730
imp 16731 89
imp 16718 16732
imp 1147 16733
imp 597 16734
all 16735
all 16736
spec 1370 142 2540
spec 16737 127 16738
spec 16714 17 16739
spec 16703 1 16740
mp 597 16741 2540
mp 16637 16742 2540
= 793 16638
imp 16744 89
all 16745
imp 16746 89
= 1705 3391
imp 16748 89
all 16749
imp 16750 89
imp 16656 16693
imp 16751 16752
imp 123 13044
imp 13008 16754
all 16755
spec 140 142 2540
spec 16756 11963 16757
spec 16753 1 16758
= 11963 11963
spec 16745 5 2540
refl 11963
law 16762
mp 16760 16761 16763
intro 16764
mp 16747 16759 16765
mp 16643 16766 2540
mp 12191 16743 16767
imp 15916 322
imp 671 16769
all 16770
all 16771
imp 16772 89
imp 4432 16773
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
* 256 127
s 16782
= 254 16783
imp 16784 89
all 16785
imp 16786 89
* 1 16783
+ 16788 142
= 5 16789
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
imp 16787 16794
imp 16795 89
= 142 15528
imp 16797 89
all 16798
imp 16799 89
imp 16800 89
imp 15526 16801
imp 16802 89
= 127 15528
imp 16804 89
all 16805
imp 16806 89
imp 16807 89
imp 15526 16808
imp 16809 89
imp 16803 16810
imp 530 16811
all 16812
all 16813
imp 16814 89
imp 16796 16815
imp 16816 89
imp 16817 89
all 16818
imp 12925 1226
imp 597 16820
all 16821
= 8 392
imp 16823 89
all 16824
imp 16825 89
imp 16826 651
imp 597 16827
all 16828
* 474 142
s 16830
= 184 16831
imp 16832 89
all 16833
imp 16834 89
* 1 16831
+ 16836 17
= 5 16837
imp 16838 89
all 16839
imp 16840 89
imp 16841 89
imp 16835 16842
imp 16843 89
= 255 1302
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
imp 1300 16849
imp 16850 89
imp 16851 1316
imp 671 16852
all 16853
all 16854
imp 16855 89
imp 16844 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 1140 16861
imp 16829 16862
imp 929 16863
imp 1140 983
imp 597 16865
all 16866
= 5 16464
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
imp 16462 16872
imp 16873 89
= 392 1379
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
imp 1377 16879
imp 16880 89
= 127 1379
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
imp 1377 16886
imp 16887 89
imp 16881 16888
imp 1294 16889
all 16890
all 16891
imp 16892 89
imp 16874 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 1182 16898
imp 16867 16899
imp 1178 16900
all 16901
spec 1332 1 2540
spec 1331 5 16903
spec 16902 127 16904
spec 16864 17 16905
mp 593 16906 2540
mp 16822 16907 2540
= 16652 17
imp 16909 89
all 16910
imp 16911 89
= 128 3391
imp 16913 89
all 16914
imp 16915 89
+ 479 142
= 143 16917
imp 16918 89
all 16919
imp 16920 89
+ 16917 1
= 16922 5
imp 16923 89
all 16924
imp 16925 89
imp 16926 1342
imp 16921 16927
imp 123 12191
imp 12120 16929
all 16930
spec 140 17 2540
spec 16931 16638 16932
spec 16928 5 16933
+ 17 255
= 16935 16638
spec 16914 255 2540
spec 11620 255 11621
mp 16936 16937 16938
intro 16939
mp 16916 16934 16940
mp 16912 16941 2540
mp 132 16908 16942
imp 15939 322
imp 997 16944
all 16945
all 16946
imp 16947 89
imp 5253 16948
imp 16949 89
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
all 16954
imp 16955 89
spec 16954 1 2540
imp 1418 16810
imp 530 16958
all 16959
all 16960
imp 16961 89
imp 16796 16962
imp 16963 89
spec 16776 17 2540
mp 16796 2540 2540
= 255 15844
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
imp 15842 16971
imp 16972 89
= 142 15844
imp 16974 89
all 16975
imp 16976 89
imp 16977 89
imp 15842 16978
imp 16979 89
imp 16973 16980
imp 10528 16981
= 255 1379
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
imp 1377 16987
imp 16988 89
imp 16881 16989
imp 997 16990
all 16991
spec 16992 5 2540
spec 16982 1 16993
mp 530 16994 2540
* 276 672
s 16996
= 7 16997
imp 16998 89
all 16999
imp 17000 89
* 1 16997
+ 17002 5
= 801 17003
imp 17004 89
all 17005
imp 17006 89
imp 17007 89
imp 17001 17008
imp 17009 89
imp 17010 16973
imp 10528 17011
imp 15939 16881
imp 997 17013
all 17014
spec 17015 5 2540
spec 17012 1 17016
mp 530 17017 2540
mp 1418 17018 2540
mp 16803 16995 17019
intro 17020
intro 17021
gen 17022
gen 17023
mp 16961 16966 17024
intro 17025
mp 16964 16965 17026
intro 17027
mp 16778 16957 17028
intro 17029
intro 17030
mp 16814 2540 2540
intro 17032
intro 17033
mp 16816 2540 17034
intro 17035
dne 17036
mp 16814 17031 17037
intro 17038
intro 16966
intro 17040
mp 16816 2540 17041
intro 17042
dne 17043
mp 16796 17039 17044
intro 17045
mp 16817 17046 2540
mp 16956 2540 17047
intro 17048
gen 17049
mp 16819 16943 17050
intro 17051
dne 17052
mp 16781 2540 17053
intro 17054
gen 17055
mp 16686 16768 17056
intro 17057
dne 17058
intro 17059
mp 16643 2540 2540
intro 17061
intro 17062
mp 16645 2540 17063
intro 17064
dne 17065
mp 16643 17060 17066
intro 17067
mp 16637 2540 2540
intro 17069
intro 17070
mp 16645 2540 17071
intro 17072
dne 17073
mp 16637 17068 17074
intro 17075
mp 16646 2540 2540
intro 17077
intro 17078
mp 16648 2540 17079
intro 17080
dne 17081
mp 16646 17076 17082
intro 17083
mp 597 2540 2540
intro 17085
intro 17086
mp 16648 2540 17087
intro 17088
dne 17089
mp 597 17084 17090
intro 17091
mp 16649 17092 2540
mp 16680 2540 17093
intro 17094
gen 17095
mp 16651 16667 17096
intro 17097
dne 17098
gen 17099
gen 17100
gen 17101
gen 17102
mp 1403 16634 17103
intro 17104
imp 1386 16810
imp 2064 17106
all 17107
all 17108
imp 17109 89
all 17110
imp 17111 89
imp 1140 17112
all 17113
spec 17113 5 2540
mp 9736 17115 9762
intro 17116
= 184 253
imp 17118 89
all 17119
imp 17120 89
imp 17121 17106
all 17122
all 17123
imp 17124 89
all 17125
imp 17126 89
imp 969 17127
imp 17113 17128
all 17129
= 2 17
imp 17131 89
all 17132
imp 17133 89
imp 391 1358
all 17135
all 17136
imp 17137 89
all 17138
imp 17139 89
imp 17134 17140
ind 17113
= 0 315
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
imp 313 17147
imp 17148 89
imp 15535 17149
imp 391 17150
all 17151
all 17152
spec 17138 0 2540
= 184 17
imp 17155 89
all 17156
imp 17157 89
spec 196 5 2540
= 416 0
imp 17160 89
all 17161
imp 17162 89
imp 112 9871
imp 17163 17164
= 254 17
imp 17166 89
all 17167
imp 17168 89
= 254 5
imp 17170 89
all 17171
imp 17172 89
imp 123 17173
imp 17169 17174
all 17175
spec 140 6 2540
spec 17176 0 17177
spec 17165 5 17178
mp 391 17179 2540
spec 112 5 2540
mp 17134 17180 17181
mp 17158 17159 17182
intro 17183
dne 17184
intro 17185
intro 17186
gen 17187
gen 17188
mp 17153 17154 17189
intro 17190
intro 17191
mp 17141 17142 17192
mp 1140 2540 2540
= 184 256
imp 17195 89
all 17196
imp 17197 89
imp 1418 1316
imp 17198 17199
all 17200
all 17201
imp 17202 89
all 17203
imp 17204 89
imp 15851 89
all 17206
imp 1386 89
all 17208
imp 17209 89
= 672 315
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
imp 313 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
all 17220
spec 472 255 2540
spec 17221 142 17222
spec 17210 5 17223
imp 15916 16888
imp 478 17225
all 17226
all 17227
imp 17228 89
all 17229
imp 17230 89
* 253 255
s 17232
= 184 17233
imp 17234 89
all 17235
imp 17236 89
* 1 17233
+ 17238 17
= 5 17239
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
imp 17237 17244
imp 17245 89
imp 16989 16888
imp 609 17247
all 17248
all 17249
imp 17250 89
imp 17246 17251
imp 17252 89
imp 17253 89
all 17254
imp 12925 2115
imp 597 17256
all 17257
* 256 392
s 17259
= 184 17260
imp 17261 89
all 17262
imp 17263 89
* 1 17260
+ 17265 17
= 5 17266
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
imp 17264 17271
imp 17272 89
= 392 1411
imp 17274 89
all 17275
imp 17276 89
imp 17277 89
imp 1409 17278
imp 17279 89
= 127 1411
imp 17281 89
all 17282
imp 17283 89
imp 17284 89
imp 1409 17285
imp 17286 89
imp 17280 17287
imp 530 17288
all 17289
all 17290
imp 17291 89
imp 17273 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
imp 12925 17297
imp 17258 17298
imp 6022 17299
imp 1140 2493
imp 597 17301
all 17302
= 5 16436
imp 17304 89
all 17305
imp 17306 89
imp 17307 89
imp 16435 17308
imp 17309 89
= 479 15909
imp 17311 89
all 17312
imp 17313 89
imp 17314 89
imp 15907 17315
imp 17316 89
= 127 15909
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
imp 15907 17322
imp 17323 89
imp 17317 17324
imp 1294 17325
all 17326
all 17327
imp 17328 89
imp 17310 17329
imp 17330 89
imp 17331 89
all 17332
imp 17333 89
imp 16826 17334
imp 17303 17335
imp 4948 17336
all 17337
= 531 1302
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
imp 1300 17343
imp 17344 89
imp 17345 1316
imp 1294 17346
all 17347
all 17348
imp 17349 89
imp 1290 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
imp 1140 17355
imp 1283 17356
imp 929 17357
all 17358
all 17359
spec 1332 5 2540
spec 17360 127 17361
spec 17338 17 17362
spec 17300 1 17363
mp 1178 17364 2540
= 8 479
imp 17366 89
all 17367
imp 17368 89
imp 17369 2115
imp 597 17370
spec 17371 1 2540
mp 597 17372 2540
= 143 392
imp 17374 89
all 17375
imp 17376 89
imp 12191 123
imp 9842 17378
spec 140 1 2540
spec 139 127 17380
spec 17379 255 17381
mp 1182 17382 2540
mp 17377 17383 2540
mp 16826 17373 17384
intro 17385
intro 17386
gen 17387
mp 1185 17365 17388
= 2225 142
imp 17390 89
all 17391
imp 17392 89
imp 16718 123
imp 16056 17394
spec 139 392 17380
spec 17395 127 17396
* 253 479
s 17398
= 7 17399
imp 17400 89
all 17401
imp 17402 89
* 1 17399
+ 17404 5
= 531 17405
imp 17406 89
all 17407
imp 17408 89
imp 17409 89
imp 17403 17410
imp 17411 89
= 8 531
imp 17413 89
all 17414
imp 17415 89
imp 17412 17416
= 8 672
imp 17418 89
all 17419
imp 17420 89
imp 1418 17421
all 17422
= 8 801
imp 17424 89
all 17425
imp 17426 89
imp 16424 17427
all 17428
all 17429
spec 1337 392 2540
spec 17430 255 17431
spec 17423 17 17432
spec 17417 1 17433
mp 15851 17434 2540
mp 17369 17397 17435
mp 17393 17436 2540
mp 1182 17389 17437
imp 15939 17287
imp 14805 17439
all 17440
all 17441
imp 17442 89
all 17443
imp 17444 89
spec 17443 1 2540
= 5 255
imp 17447 89
= 416 479
imp 17449 89
all 17450
imp 17451 89
= 392 16562
imp 17453 89
all 17454
imp 17455 89
imp 17456 89
imp 16561 17457
imp 17458 89
= 142 16562
imp 17460 89
all 17461
imp 17462 89
imp 17463 89
imp 16561 17464
imp 17465 89
imp 17459 17466
imp 17452 17467
= 255 15909
imp 17469 89
all 17470
imp 17471 89
imp 17472 89
imp 15907 17473
imp 17474 89
imp 17317 17475
imp 671 17476
all 17477
spec 17478 5 2540
spec 17468 1 17479
mp 609 17480 2540
* 276 801
s 17482
= 7 17483
imp 17484 89
all 17485
imp 17486 89
* 1 17483
+ 17488 5
= 1712 17489
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
imp 17487 17494
imp 17495 89
imp 17496 17459
imp 17452 17497
imp 15963 17317
imp 671 17499
all 17500
spec 17501 5 2540
spec 17498 1 17502
mp 609 17503 2540
mp 15916 17504 2540
mp 16989 17481 17505
intro 17506
spec 16058 255 16059
spec 16065 255 16066
mp 478 17509 2540
mp 9847 17508 17510
mp 17448 17511 2540
mp 609 17507 17512
mp 16888 2540 17513
intro 17514
* 6 531
s 17516
= 184 17517
imp 17518 89
all 17519
imp 17520 89
* 1 17517
+ 17522 17
= 142 17523
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
imp 17521 17528
imp 17529 89
subst 1819 5 255 2540 6361
* 474 672
s 17532
= 7 17533
imp 17534 89
all 17535
imp 17536 89
* 1 17533
+ 17538 5
= 801 17539
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 17537 17544
imp 17545 89
* 1001 531
s 17547
= 7 17548
imp 17549 89
all 17550
imp 17551 89
* 1 17548
+ 17553 5
= 142 17554
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
imp 17552 17559
imp 17560 89
= 254 17533
imp 17562 89
all 17563
imp 17564 89
+ 17538 142
= 801 17566
imp 17567 89
all 17568
imp 17569 89
imp 17570 89
imp 17565 17571
imp 17572 89
* 1001 801
s 17574
= 4420 17575
imp 17576 89
all 17577
imp 17578 89
* 1 17575
+ 17580 255
= 1712 17581
imp 17582 89
all 17583
imp 17584 89
imp 17585 89
imp 17579 17586
imp 17587 89
= 7 17575
imp 17589 89
all 17590
imp 17591 89
+ 17580 5
= 1712 17593
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
imp 17592 17598
imp 17599 89
imp 17600 12212
imp 17588 17601
* 3436 1712
s 17603
= 184 17604
imp 17605 89
all 17606
imp 17607 89
* 1 17604
+ 17609 17
= 2231 17610
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
imp 17608 17615
imp 17616 89
= 7 17604
imp 17618 89
all 17619
imp 17620 89
+ 17609 5
= 2231 17622
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
imp 17621 17627
imp 17628 89
imp 17629 119
imp 17617 17630
all 17631
* 276 2231
s 17633
= 184 17634
imp 17635 89
all 17636
imp 17637 89
* 1 17634
+ 17639 17
= 2559 17640
imp 17641 89
all 17642
imp 17643 89
imp 17644 89
imp 17638 17645
imp 17646 89
= 7 17634
imp 17648 89
all 17649
imp 17650 89
+ 17639 5
= 2559 17652
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
imp 17651 17657
imp 17658 89
imp 17659 119
imp 17647 17660
all 17661
all 17662
= 2564 344
imp 17664 89
all 17665
imp 17666 89
imp 17667 89
imp 342 17668
imp 17669 89
= 2564 356
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
imp 355 17675
imp 17676 89
imp 17677 119
imp 17670 17678
all 17679
all 17680
all 17681
spec 369 672 2540
spec 17682 531 17683
spec 17663 255 17684
spec 17632 127 17685
spec 17602 1 17686
mp 17573 17687 2540
mp 17546 17688 2540
subst 17561 127 1 17689 2540
intro 17690
* 6 801
s 17692
= 184 17693
imp 17694 89
all 17695
imp 17696 89
* 1 17693
+ 17698 17
= 1712 17699
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
imp 17697 17704
imp 17705 89
refl 255
law 17707
subst 2494 255 5 17531 17708
subst 17706 5 255 17709 2540
mp 17546 17691 17710
subst 17530 255 5 17531 17711
mp 16888 2540 17712
intro 17713
mp 17448 17515 17714
intro 17715
dne 17716
intro 17717
intro 17718
gen 17719
gen 17720
mp 17228 17446 17721
intro 17722
intro 17723
mp 17250 2540 2540
intro 17725
intro 17726
mp 17252 2540 17727
intro 17728
dne 17729
mp 17250 17724 17730
intro 17731
mp 17246 2540 2540
intro 17733
intro 17734
mp 17252 2540 17735
intro 17736
dne 17737
mp 17246 17732 17738
intro 17739
mp 17253 17740 2540
mp 17445 2540 17741
intro 17742
gen 17743
mp 17255 17438 17744
intro 17745
dne 17746
mp 17231 2540 17747
intro 17748
gen 17749
mp 17207 17224 17750
intro 17751
dne 17752
mp 17205 2540 17753
intro 17754
gen 17755
mp 17111 17194 17756
intro 17757
dne 17758
intro 17759
= 25 183
imp 17761 89
all 17762
imp 17763 89
imp 201 123
imp 17764 17765
spec 139 208 17380
spec 17766 17 17767
spec 117 1 2540
mp 117 17768 17769
mp 969 17770 2540
mp 1140 17760 17771
intro 17772
intro 17773
gen 17774
mp 17130 17193 17775
mp 17114 17117 17776
intro 17777
intro 17778
intro 17779
gen 17780
gen 17781
gen 17782
gen 17783
mp 1371 17105 17784
intro 17785
mp 319 2540 2540
intro 17787
intro 17788
mp 321 2540 17789
intro 17790
dne 17791
+ 5 314
= 17793 142
spec 9840 314 2540
* 5 338
+ 17 17796
= 17797 1
refl 142
law 17799
subst 6229 142 315 2540 17800
spec 10354 314 10355
subst 17798 315 142 17801 17802
mp 17794 17795 17803
intro 17804
mp 9842 2540 17805
intro 17806
gen 17807
mp 318 17792 17808
intro 17809
dne 17810
intro 17811
gen 17812
gen 17813
gen 17814
gen 17815
mp 1338 17786 17816
intro 17817
* 6 255
s 17819
* 17820 1
* 17233 17
s 17822
= 17821 17823
imp 17824 89
all 17825
imp 17826 89
imp 933 17827
all 17828
imp 17829 89
all 17830
imp 219 983
imp 597 17832
all 17833
* 6 392
s 17835
* 17836 1
* 15838 17
s 17838
= 17837 17839
imp 17840 89
all 17841
imp 17842 89
imp 969 17843
all 17844
imp 17845 89
all 17846
imp 17847 89
imp 17834 17848
imp 1178 17849
spec 1246 17 2540
spec 17850 5 17851
mp 929 17852 2540
mp 1283 17853 2540
= 416 17233
imp 17855 89
all 17856
imp 17857 89
+ 17238 127
= 5 17859
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
imp 17858 17864
imp 17865 89
imp 1386 16888
imp 609 17867
all 17868
all 17869
imp 17870 89
imp 17866 17871
imp 17872 89
imp 17873 89
all 17874
imp 17875 89
* 338 5
s 17877
* 337 255
+ 17879 17
* 17878 17880
+ 255 17881
= 17882 344
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
imp 342 17887
imp 17888 89
* 17260 127
s 17890
* 17259 479
+ 17892 142
* 17891 17893
+ 479 17894
= 17895 1302
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
imp 1300 17900
imp 17901 89
imp 1309 17902
imp 1294 17903
all 17904
all 17905
imp 17906 89
imp 17889 17907
imp 17908 89
s 323
* 308 142
+ 17911 5
* 17910 17912
+ 142 17913
spec 17874 17914 2540
= 25 337
imp 17916 89
all 17917
imp 17918 89
imp 136 16064
spec 190 5 2540
spec 17920 308 17921
= 143 337
imp 17923 89
all 17924
imp 17925 89
imp 12191 136
imp 13132 17927
imp 123 1342
imp 1618 17929
all 17930
spec 140 5 2540
spec 17931 127 17932
spec 17928 308 17933
mp 9756 17934 2540
+ 15725 1
= 17936 337
imp 17937 89
all 17938
imp 17939 89
= 143 15725
imp 17941 89
all 17942
imp 17943 89
* 51 255
= 793 17945
imp 17946 89
all 17947
imp 17948 89
+ 17945 1
= 17950 5
imp 17951 89
all 17952
imp 17953 89
imp 17954 12191
imp 17949 17955
imp 123 16693
imp 12976 17957
all 17958
spec 140 127 2540
spec 17959 15702 17960
spec 17956 308 17961
= 127 15702
spec 12213 15702 12214
= 1 15725
spec 56 127 2540
refl 15702
law 17967
subst 17965 15702 127 17966 17968
mp 17963 17964 17969
mp 17944 17962 17970
= 143 142
imp 17972 89
all 17973
imp 17974 89
= 445 276
imp 17976 89
all 17977
imp 17978 89
= 445 253
imp 17980 89
all 17981
imp 17982 89
= 17950 261
imp 17984 89
all 17985
imp 17986 89
imp 12191 17987
imp 17983 17988
= 445 256
imp 17990 89
all 17991
imp 17992 89
+ 15740 1
= 17994 551
imp 17995 89
all 17996
imp 17997 89
imp 123 17998
imp 17993 17999
all 18000
= 17994 163
imp 18002 89
all 18003
imp 18004 89
imp 123 18005
imp 929 18006
all 18007
all 18008
spec 172 51 2540
spec 18009 183 18010
spec 18001 127 18011
spec 17989 127 18012
spec 449 17 2540
mp 17979 18013 18014
spec 107 127 2540
mp 17975 18015 18016
mp 17940 17971 18017
mp 17926 17935 18018
mp 17919 17922 18019
mp 342 2540 18020
* 1 17912
+ 18022 142
* 18023 309
+ 18024 5
= 17914 18025
spec 17884 18023 2540
s 1261
* 18028 17880
+ 255 18029
* 1 17880
+ 18031 255
* 18032 338
+ 18033 17
= 18030 18034
* 17233 1
s 18036
* 17232 392
+ 18038 5
* 18037 18039
+ 392 18040
* 1 18039
+ 18042 392
* 18043 17233
+ 18044 5
= 18041 18045
all 18046
* 17260 1
s 18048
* 17259 17
+ 18050 5
* 18049 18051
+ 17 18052
* 1 18051
+ 18054 17
* 18055 17260
+ 18056 5
= 18053 18057
all 18058
all 18059
spec 1259 308 2540
spec 18060 142 18061
spec 18047 5 18062
spec 18035 1 18063
mp 18026 18027 18064
intro 18065
mp 17886 18021 18066
intro 18067
mp 17889 2540 18068
* 1296 1
= 18070 17894
imp 18071 89
all 18072
imp 18073 89
* 16399 1
= 18075 5
imp 18076 89
all 18077
imp 18078 89
+ 531 5
= 18080 16436
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
imp 16435 18085
imp 18086 89
imp 18079 18087
imp 16443 18088
+ 18038 127
* 17823 18090
= 184 16445
imp 18092 89
all 18093
imp 18094 89
+ 16450 17
= 672 18096
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
imp 18095 18101
imp 18102 89
* 16445 1
= 18104 5
imp 18105 89
all 18106
imp 18107 89
+ 672 5
= 18109 18096
imp 18110 89
all 18111
imp 18112 89
imp 18113 89
imp 18095 18114
imp 18115 89
imp 18108 18116
imp 18103 18117
all 18118
= 184 16997
imp 18120 89
all 18121
imp 18122 89
+ 17002 17
= 801 18124
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
imp 18123 18129
imp 18130 89
* 16997 1
= 18132 5
imp 18133 89
all 18134
imp 18135 89
+ 801 5
= 18137 18124
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
imp 18123 18142
imp 18143 89
imp 18136 18144
imp 18131 18145
all 18146
all 18147
= 1712 344
imp 18149 89
all 18150
imp 18151 89
imp 18152 89
imp 342 18153
imp 18154 89
+ 1712 5
= 18156 344
imp 18157 89
all 18158
imp 18159 89
imp 18160 89
imp 342 18161
imp 18162 89
imp 1265 18163
imp 18155 18164
all 18165
all 18166
all 18167
spec 1279 392 2540
spec 18168 255 18169
spec 18148 5 18170
spec 18119 1 18171
spec 18089 18091 18172
mp 1309 18173 2540
= 18070 17891
imp 18175 89
all 18176
imp 18177 89
* 474 479
s 18179
* 18180 142
s 18181
= 18075 18182
imp 18183 89
all 18184
imp 18185 89
* 18182 5
= 18075 18187
imp 18188 89
all 18189
imp 18190 89
imp 18186 18191
= 18104 17
imp 18193 89
all 18194
imp 18195 89
= 18104 69
imp 18197 89
all 18198
imp 18199 89
imp 18196 18200
all 18201
spec 1125 17820 2540
spec 18202 17823 18203
spec 18192 18090 18204
* 6 479
s 18206
* 18207 1
= 18208 18182
imp 18209 89
all 18210
imp 18211 89
imp 6026 18212
spec 18213 5 2540
mp 1294 18214 2540
mp 18178 18205 18215
mp 18074 18174 18216
intro 18217
intro 18218
gen 18219
gen 18220
mp 17906 18069 18221
intro 18222
mp 17909 17915 18223
intro 18224
mp 17876 2540 18225
intro 18226
gen 18227
mp 17831 17854 18228
intro 18229
dne 18230
intro 18231
intro 18232
intro 18233
gen 18234
gen 18235
gen 18236
gen 18237
mp 1333 17818 18238
intro 18239
mp 342 2540 2540
intro 18241
intro 18242
mp 350 2540 18243
intro 18244
dne 18245
mp 342 2540 18246
mp 348 2540 2540
intro 18248
intro 18249
mp 350 2540 18250
intro 18251
dne 18252
= 7913 17859
imp 18254 89
all 18255
imp 18256 89
= 18036 17
imp 18258 89
all 18259
+ 479 127
+ 17265 142
= 18261 18262
imp 18263 89
all 18264
imp 18265 89
* 8 17233
+ 18267 127
= 7913 18268
spec 18264 8 2540
* 18 17260
+ 18271 142
= 11619 18272
* 5 17233
+ 18274 127
refl 392
law 18276
subst 2218 392 18275 2540 18277
* 17 17260
+ 18279 142
+ 18280 1
= 18281 18272
* 17260 5
= 1 18283
refl 18036
law 18285
subst 18284 18036 17 2540 18286
subst 653 17 18036 18287 12084
+ 18280 18283
= 18289 1
* 1 4716
+ 1082 127
+ 4724 18292
+ 5 18293
+ 3104 18294
+ 18291 18295
+ 1 18296
= 1 18272
= 18272 1
+ 4724 1082
+ 5 18300
+ 3104 18301
+ 18291 18302
+ 1 18303
+ 18304 127
* 5 4726
+ 4727 4777
+ 17 18307
+ 393 18308
+ 18306 18309
+ 5 18310
+ 18311 142
= 18312 1
+ 18303 127
+ 1 18314
+ 18310 142
+ 5 18316
= 18317 8
= 18316 1
+ 18302 127
+ 18291 18320
+ 18309 142
+ 18306 18322
+ 18306 1
= 18323 18324
= 18322 1
+ 18301 127
+ 3104 18327
+ 18308 142
+ 393 18329
+ 393 1
= 18330 18331
= 18329 1
+ 18300 127
+ 5 18334
+ 18307 142
+ 17 18336
= 18337 25
+ 18307 1
+ 4777 1
+ 4727 18340
= 18339 18341
* 392 479
* 127 18343
+ 18344 5
+ 18345 1
+ 18344 8
= 18346 18347
all 18348
spec 23 4724 2540
spec 18349 1082 18350
spec 18342 127 18351
refl 18335
law 18353
subst 18338 18334 18293 18352 18354
+ 18308 1
+ 17 18339
= 18356 18357
+ 127 8
= 174 18359
all 18360
spec 23 5 2540
spec 18361 18300 18362
spec 18358 127 18363
subst 18333 18335 18294 18355 18364
refl 18328
law 18366
subst 18332 18327 18294 18365 18367
+ 18309 1
+ 393 18356
= 18369 18370
+ 11345 5
+ 18372 1
+ 11345 8
= 18373 18374
all 18375
spec 23 3104 2540
spec 18376 18301 18377
spec 18371 127 18378
subst 18326 18328 18295 18368 18379
refl 18321
law 18381
subst 18325 18320 18295 18380 18382
+ 18310 1
+ 18306 18369
= 18384 18385
* 17 18343
+ 18387 5
+ 18388 1
+ 18387 8
= 18389 18390
all 18391
spec 23 18291 2540
spec 18392 18302 18393
spec 18386 127 18394
subst 18319 18321 18296 18383 18395
refl 18315
law 18397
subst 18318 18314 18296 18396 18398
+ 18311 1
+ 5 18384
= 18400 18401
spec 23 1 2540
spec 22 18303 18403
spec 18402 127 18404
subst 18313 18315 18297 18399 18405
= 18272 11217
= 18271 1
+ 4716 255
+ 51 18409
* 13 18410
+ 4726 392
+ 51 18412
* 12035 18413
= 18414 1
+ 18291 3104
+ 1 18416
+ 18417 18301
+ 18306 393
+ 5 18419
+ 18420 18308
= 18421 1
+ 18416 18301
+ 1 18423
+ 18419 18308
+ 5 18425
= 18426 8
+ 18419 1
+ 18306 18331
= 18428 18429
spec 18392 3104 18393
spec 18430 18301 18431
refl 18424
law 18433
subst 18427 18423 18303 18432 18434
+ 18420 1
+ 5 18428
= 18436 18437
spec 22 18416 18403
spec 18438 18301 18439
subst 18422 18424 18304 18435 18440
* 1 18410
* 5 18410
+ 18442 18443
* 5 18413
* 17 18413
+ 18445 18446
= 18447 1
+ 18417 18443
+ 18420 18446
= 18450 18436
= 18446 1
* 5 51
* 5 18409
+ 18453 18454
* 17 18412
+ 9239 18456
= 18457 1
+ 5 18454
+ 17 18456
= 18460 25
+ 4726 1
* 17 18462
+ 4727 70
= 18463 18464
* 127 8
+ 163 1114
= 18466 18467
all 18468
spec 74 5 2540
spec 18469 4716 18470
spec 18465 255 18471
refl 18459
law 18473
subst 18461 18454 18300 18472 18474
+ 1 18456
= 18457 18476
refl 18455
law 18478
subst 18477 18453 5 14752 18479
subst 18458 18459 18301 18475 18480
* 17 445
+ 9239 70
= 18482 18483
spec 18469 51 18470
spec 18484 18409 18485
subst 18452 18455 18301 18481 18486
refl 18449
law 18488
subst 18451 18443 18301 18487 18489
+ 1 18446
= 18447 18491
= 18445 1
* 1 18409
+ 52 18494
* 5 18412
+ 18453 18496
= 18497 1
+ 1 18494
+ 5 18496
= 18500 8
* 5 18462
+ 18306 59
= 18502 18503
spec 74 1 2540
spec 73 4716 18505
spec 18504 255 18506
refl 18499
law 18508
subst 18501 18494 18416 18507 18509
+ 1 18496
= 18497 18511
spec 53 1 2540
refl 18495
law 18514
subst 18512 52 1 18513 18515
subst 18498 18499 18417 18510 18516
* 5 445
+ 18453 59
= 18518 18519
spec 73 51 18505
spec 18520 18409 18521
subst 18493 18495 18417 18517 18522
refl 18444
law 18524
subst 18492 18442 18417 18523 18525
subst 18448 18449 18418 18490 18526
* 12035 1
+ 59 70
= 18528 18529
spec 80 1 2540
spec 79 5 18531
spec 18530 18410 18532
subst 18415 18444 18418 18527 18533
subst 18415 18418 18304 18441 18534
* 13 17233
* 12035 17260
= 18537 18528
= 17260 1
+ 18409 51
+ 18412 51
= 18541 1
+ 51 255
+ 4716 18543
+ 4726 445
+ 51 18462
= 18545 18546
+ 18343 8
+ 18343 1
+ 5 18549
= 18548 18550
all 18551
spec 34 4716 2540
spec 18552 51 18553
spec 18547 255 18554
+ 4716 15076
+ 392 51
+ 4726 18557
= 18558 18462
spec 11690 51 11691
refl 18556
law 18561
subst 18559 15076 18543 18560 18562
+ 18412 1
+ 4726 1705
= 18564 18565
+ 18343 5
+ 18567 1
= 18568 18548
all 18569
spec 23 4716 2540
spec 18570 255 18571
spec 18566 51 18572
subst 18542 18556 18544 18563 18573
subst 18542 18544 18410 18555 18574
s 18409
= 1 18541
+ 18409 0
s 18578
+ 18412 0
s 18580
= 18581 208
add0 18409
law 18583
refl 18579
law 18585
subst 18582 18578 18409 18584 18586
addS 18409 0
law 18588
subst 18542 18579 18576 18587 18589
refl 18540
law 18591
subst 18577 18540 18576 18590 18592
= 17260 208
= 17259 1
* 15062 255
* 18543 392
= 18597 1
+ 255 4716
spec 11690 4716 11691
+ 17945 4716
* 51 392
+ 18602 4726
+ 1 4726
= 18603 18604
spec 56 255 2540
refl 18601
law 18607
subst 18605 17945 255 18606 18608
* 18543 1
+ 55 845
= 18610 18611
+ 51 5
* 18613 1
+ 55 59
= 18614 18615
all 18616
spec 80 51 2540
spec 18617 142 18618
spec 18612 255 18619
subst 18598 18601 18599 18609 18620
subst 18598 18599 18409 18600 18621
= 17259 4769
= 256 1
= 1 15076
= 15076 1
+ 142 0
s 18627
= 14664 208
add0 142
law 18630
refl 18628
law 18632
subst 18629 18627 142 18631 18633
addS 142 0
law 18635
subst 18626 18628 253 18634 18636
refl 15074
law 18638
subst 18625 15074 253 18637 18639
subst 18624 15074 15062 15079 18640
refl 17232
law 18642
subst 18623 253 15062 18641 18643
subst 18595 18596 18409 18622 18644
refl 17233
law 18646
subst 18594 17232 18409 18645 18647
subst 18539 18576 18540 18593 18648
subst 18539 18540 18410 18575 18649
refl 18536
law 18651
subst 18538 17233 18410 18650 18652
= 18271 17265
refl 18267
law 18655
subst 18654 8 13 12061 18656
subst 18408 18536 18411 18653 18657
subst 18408 18411 18304 18535 18658
refl 18268
law 18660
subst 18407 18267 18304 18659 18661
subst 18299 18305 18297 18406 18662
subst 18298 18268 18297 18663 18661
+ 18294 18417
+ 4777 142
+ 4727 18666
+ 17 18667
+ 18668 18420
= 18669 1
+ 3104 18293
+ 18291 18671
+ 1 18672
+ 5 18673
+ 393 18667
+ 18306 18675
+ 5 18676
+ 17 18677
= 18678 1
+ 5 18672
+ 1 18680
+ 17 18676
+ 5 18682
= 18683 8
= 18682 1
+ 5 18671
+ 18291 18686
+ 17 18675
+ 18306 18688
= 18689 18324
+ 17 18331
+ 393 25
= 18691 18692
+ 5 128
= 18359 18694
all 18695
spec 34 5 2540
spec 18696 3104 18697
spec 18693 18293 18698
refl 18687
law 18700
subst 18690 18686 18295 18699 18701
+ 17 18324
+ 18306 25
= 18703 18704
spec 18696 18291 18697
spec 18705 18671 18706
subst 18685 18687 18296 18702 18707
refl 18681
law 18709
subst 18684 18680 18296 18708 18710
spec 18696 1 18697
spec 32 18672 18712
subst 18679 18681 18297 18711 18713
+ 18293 18417
+ 5 18715
+ 18667 18420
+ 17 18717
= 18718 25
= 18717 1
+ 3104 18292
+ 18291 18721
+ 1 18722
+ 4724 18723
+ 393 18666
+ 18306 18725
+ 5 18726
+ 4727 18727
= 18728 1
+ 4724 18722
+ 1 18730
+ 4727 18726
+ 5 18732
= 18733 8
= 18732 1
+ 4724 18721
+ 18291 18736
+ 4727 18725
+ 18306 18738
= 18739 18324
+ 4727 18331
+ 4727 1
+ 393 18742
= 18741 18743
+ 18344 1
+ 5 18745
= 18347 18746
all 18747
spec 34 4724 2540
spec 18748 3104 18749
spec 18744 18292 18750
refl 18737
law 18752
subst 18740 18736 18671 18751 18753
+ 4727 18324
+ 18306 18742
= 18755 18756
spec 18748 18291 18749
spec 18757 18721 18758
subst 18735 18737 18672 18754 18759
refl 18731
law 18761
subst 18734 18730 18672 18760 18762
+ 4727 8
+ 5 18742
= 18764 18765
spec 18748 1 18749
spec 18766 18722 18767
subst 18729 18731 18673 18763 18768
+ 18292 18417
+ 4724 18770
+ 18666 18420
+ 4727 18772
= 18773 18742
= 18772 1
+ 3104 127
+ 18291 18776
+ 1 18777
+ 1082 18778
+ 393 142
+ 18306 18780
+ 5 18781
+ 4777 18782
= 18783 1
+ 1082 18777
+ 1 18785
+ 4777 18781
+ 5 18787
= 18788 8
= 18787 1
+ 1082 18776
+ 18291 18791
+ 4777 18780
+ 18306 18793
= 18794 18324
+ 4777 18331
+ 393 18340
= 18796 18797
+ 11273 8
+ 11273 1
+ 5 18800
= 18799 18801
all 18802
spec 34 1082 2540
spec 18803 3104 18804
spec 18798 127 18805
refl 18792
law 18807
subst 18795 18791 18721 18806 18808
+ 4777 18324
+ 18306 18340
= 18810 18811
spec 18803 18291 18804
spec 18812 18776 18813
subst 18790 18792 18722 18809 18814
refl 18786
law 18816
subst 18789 18785 18722 18815 18817
+ 4777 8
+ 5 18340
= 18819 18820
spec 18803 1 18804
spec 18821 18777 18822
subst 18784 18786 18723 18818 18823
+ 127 18417
+ 1082 18825
+ 142 18420
+ 4777 18827
= 18828 18340
= 18827 1
+ 127 18416
+ 1 18831
+ 142 18419
+ 5 18833
= 18834 8
= 18833 1
+ 127 3104
+ 18291 18837
+ 142 393
+ 18306 18839
= 18840 18324
spec 11218 3104 11219
refl 18838
law 18843
subst 18841 18837 18776 18842 18844
+ 142 18324
+ 18306 143
= 18846 18847
+ 255 8
+ 5 793
= 18849 18850
all 18851
spec 34 127 2540
spec 18852 18291 18853
spec 18848 3104 18854
subst 18836 18838 18777 18845 18855
refl 18832
law 18857
subst 18835 18831 18777 18856 18858
spec 18852 1 18853
spec 15069 18416 18860
subst 18830 18832 18778 18859 18861
refl 18826
law 18863
subst 18829 18825 18778 18862 18864
+ 18666 1
+ 4777 143
= 18866 18867
+ 11273 5
+ 18869 1
= 18870 18799
all 18871
spec 23 1082 2540
spec 18872 127 18873
spec 18868 18417 18874
subst 18775 18826 18779 18865 18875
subst 18775 18779 18723 18824 18876
refl 18771
law 18878
subst 18774 18770 18723 18877 18879
+ 18667 1
+ 4727 18866
= 18881 18882
spec 18349 18292 18350
spec 18883 18417 18884
subst 18720 18771 18724 18880 18885
subst 18720 18724 18673 18769 18886
refl 18716
law 18888
subst 18719 18715 18673 18887 18889
+ 18668 1
+ 17 18881
= 18891 18892
spec 18361 18293 18362
spec 18893 18417 18894
subst 18670 18716 18674 18890 18895
subst 18670 18674 18297 18714 18896
+ 18294 18036
+ 18668 18283
= 18899 18891
= 18283 1
* 18410 1
* 18413 5
= 18903 1
* 18409 1
+ 55 18905
* 18412 5
+ 373 18907
= 18908 1
+ 1 18905
+ 5 18907
= 18911 8
= 18907 1
+ 14221 845
* 4726 5
+ 18915 4859
= 18916 1
+ 18291 845
+ 18306 4859
= 18919 18324
spec 4770 1 4771
refl 18918
law 18922
subst 18920 845 3104 18921 18923
= 18916 12362
= 18915 1
* 142 3104
* 255 393
= 18928 1
* 8727 255
* 1082 1
* 5 845
= 18931 18932
spec 85 142 8700
spec 18933 255 18934
* 731 255
* 1935 392
= 18937 4769
spec 3105 1 3106
refl 18936
law 18940
subst 18938 731 8727 18939 18941
= 1 18937
spec 4863 1 4864
spec 8750 255 18944
subst 18943 18936 18927 18945 18941
subst 18929 18936 18930 18942 18946
subst 18929 18930 18291 18935 18947
* 255 4859
= 18949 845
refl 14222
law 18951
subst 18950 845 3104 18921 18952
spec 4922 1 4923
subst 18926 14222 18927 18953 18954
subst 18926 18927 18291 18948 18955
refl 18914
law 18957
subst 18925 14221 18291 18956 18958
subst 18917 18918 18416 18924 18959
* 18412 1
+ 4920 1754
= 18961 18962
* 18567 1
* 18343 1
+ 18965 59
= 18964 18966
all 18967
spec 80 4716 2540
spec 18968 255 18969
spec 18963 1 18970
subst 18913 18914 18416 18960 18971
refl 18910
law 18973
subst 18912 18905 18416 18972 18974
+ 1 18907
= 18908 18976
spec 56 1 2540
refl 18906
law 18979
subst 18977 55 1 18978 18980
subst 18909 18910 18417 18975 18981
* 18413 1
+ 55 18961
= 18983 18984
spec 18617 18409 18618
spec 18985 1 18986
subst 18904 18906 18417 18982 18987
= 18283 64
subst 18989 17233 18410 18650 18286
subst 18901 18902 18417 18988 18990
refl 18898
law 18992
subst 18900 18036 18417 18991 18993
+ 1 18283
= 18289 18995
= 18280 1
= 18280 11217
= 18279 1
= 18279 70
refl 18274
law 19001
subst 19000 17233 18410 18650 19002
subst 18999 18443 18301 18487 19003
refl 18275
law 19005
subst 18998 18274 18301 19004 19006
subst 18997 18327 18294 18365 19007
+ 18275 18036
refl 19009
law 19010
subst 18996 18275 18294 19008 19011
subst 18290 18898 18665 18994 19012
subst 18290 18665 18297 18897 19013
subst 18290 18297 18268 18664 19014
subst 18282 18036 17 18288 19015
subst 18273 18275 392 18278 19016
mp 18269 18270 19017
intro 19018
mp 18266 2540 19019
intro 19020
gen 19021
mp 18260 2540 19022
intro 19023
dne 19024
mp 18257 2540 19025
intro 19026
gen 19027
mp 347 18253 19028
intro 19029
dne 19030
mp 1270 18247 19031
intro 19032
intro 19033
intro 19034
gen 19035
gen 19036
gen 19037
gen 19038
gen 19039
mp 1280 18240 19040
intro 19041
* 613 897
+ 127 19043
= 19044 1
* 127 127
* 17 19046
* 1 19047
+ 17 2135
+ 5 19049
+ 19048 19050
+ 8690 19051
+ 8681 19052
+ 64 19053
* 5 897
+ 19055 127
* 19056 253
+ 19057 17
= 1 19058
= 19058 1
+ 19048 19049
+ 8690 19061
+ 8681 19062
+ 64 19063
+ 19064 5
* 5 2130
* 142 142
* 127 19067
* 5 19068
+ 127 8692
+ 19069 19070
+ 8693 19071
+ 19066 19072
+ 4730 19073
+ 19074 17
= 19075 1
+ 19063 5
+ 64 19077
+ 19073 17
+ 4730 19079
+ 4730 1
= 19080 19081
= 19079 1
+ 19062 5
+ 8681 19084
+ 19072 17
+ 19066 19086
+ 19066 1
= 19087 19088
= 19086 1
+ 19061 5
+ 8690 19091
+ 19071 17
+ 8693 19093
+ 8693 1
= 19094 19095
= 19093 1
+ 19049 5
+ 19048 19098
+ 19070 17
+ 19069 19100
+ 19069 1
= 19101 19102
= 19100 1
+ 5 2135
+ 17 19105
+ 127 25
+ 17 128
= 19107 19108
spec 15070 5 15071
spec 19109 2135 19110
+ 2135 5
+ 17 19112
+ 8692 17
+ 127 19114
= 19115 128
+ 8692 1
+ 1 8692
= 19117 19118
spec 15 2135 2540
spec 19119 5 19120
refl 19113
law 19122
subst 19116 19112 19105 19121 19123
+ 19070 1
+ 127 19117
= 19125 19126
spec 15087 2135 15088
spec 19127 5 19128
subst 19104 19113 19106 19124 19129
subst 19104 19106 19050 19111 19130
refl 19099
law 19132
subst 19103 19098 19050 19131 19133
+ 19071 1
+ 19069 19125
= 19135 19136
* 255 255
* 142 19138
* 17 19139
+ 19140 5
+ 19141 1
+ 19140 8
= 19142 19143
all 19144
spec 23 19048 2540
spec 19145 19049 19146
spec 19137 5 19147
subst 19097 19099 19051 19134 19148
refl 19092
law 19150
subst 19096 19091 19051 19149 19151
+ 19072 1
+ 8693 19135
= 19153 19154
+ 4717 5
+ 19156 1
+ 4717 8
= 19157 19158
all 19159
spec 23 8690 2540
spec 19160 19061 19161
spec 19155 5 19162
subst 19090 19092 19052 19152 19163
refl 19085
law 19165
subst 19089 19084 19052 19164 19166
+ 19073 1
+ 19066 19153
= 19168 19169
* 17 1444
+ 19171 5
+ 19172 1
+ 19171 8
= 19173 19174
all 19175
spec 23 8681 2540
spec 19176 19062 19177
spec 19170 5 19178
subst 19083 19085 19053 19167 19179
refl 19078
law 19181
subst 19082 19077 19053 19180 19182
+ 19074 1
+ 4730 19168
= 19184 19185
+ 19112 1
+ 2135 8
= 19187 19188
all 19189
spec 23 64 2540
spec 19190 19063 19191
spec 19186 5 19192
subst 19076 19078 19054 19183 19193
= 19058 42
= 19057 1
+ 8690 17
+ 64 19197
* 19198 15017
+ 8693 127
+ 4730 19200
* 19201 15062
= 19202 1
+ 64 8681
+ 19204 19062
+ 4730 19066
+ 19206 1
+ 4730 19088
= 19207 19208
spec 19190 8681 19191
spec 19209 19062 19210
* 64 15017
* 19197 15017
+ 19212 19213
* 4730 15062
* 19200 15062
+ 19215 19216
= 19217 1
+ 19204 19213
+ 19206 19216
= 19220 19207
= 19216 1
+ 8690 19048
+ 19223 19049
+ 8693 19069
+ 19225 1
+ 8693 19102
= 19226 19227
spec 19160 19048 19161
spec 19228 19049 19229
* 8690 15017
* 17 15017
+ 19231 19232
* 8693 15062
* 127 15062
+ 19234 19235
= 19236 1
+ 19223 19232
+ 19225 19235
= 19239 19226
= 19235 1
+ 9239 2135
* 127 51
+ 19243 8692
= 19244 19118
refl 19242
law 19246
subst 19245 9239 17 9240 19247
* 127 445
+ 19243 1114
= 19249 19250
* 142 8
+ 906 731
= 19252 19253
all 19254
spec 74 17 2540
spec 19255 51 19256
spec 19251 127 19257
subst 19241 19242 19049 19248 19258
refl 19238
law 19260
subst 19240 19232 19049 19259 19261
+ 1 19235
= 19236 19263
= 19234 1
* 8690 51
* 8690 127
+ 19266 19267
* 8693 51
* 8693 142
+ 19269 19270
= 19271 1
+ 8690 19267
+ 8693 19270
= 19274 19095
= 19270 1
* 2135 127
* 1 19277
* 8692 142
* 5 19279
= 19280 59
spec 9707 127 9708
refl 19278
law 19283
subst 19281 19277 19047 19282 19284
* 8693 1
* 5 9705
= 19286 19287
spec 85 2135 8700
spec 19288 127 19289
subst 19276 19278 19048 19285 19290
refl 19273
law 19292
subst 19275 19267 19048 19291 19293
+ 1 19270
= 19271 19295
spec 53 8690 2540
refl 19268
law 19298
subst 19296 19266 8690 19297 19299
subst 19272 19273 19223 19294 19300
* 8693 445
+ 19269 19286
= 19302 19303
* 4717 8
* 4717 5
* 4717 1
+ 19306 19307
= 19305 19308
all 19309
spec 74 8690 2540
spec 19310 51 19311
spec 19304 127 19312
subst 19265 19268 19223 19301 19313
refl 19233
law 19315
subst 19264 19231 19223 19314 19316
subst 19237 19238 19224 19262 19317
* 19200 1
+ 19286 1114
= 19319 19320
* 19156 1
+ 19307 59
= 19322 19323
all 19324
spec 80 8690 2540
spec 19325 17 19326
spec 19321 15017 19327
subst 19222 19233 19224 19318 19328
subst 19222 19224 19062 19230 19329
refl 19219
law 19331
subst 19221 19213 19062 19330 19332
+ 1 19216
= 19217 19334
= 19215 1
* 64 51
* 64 127
+ 19337 19338
* 4730 51
* 4730 142
+ 19340 19341
= 19342 1
+ 64 19338
+ 4730 19341
= 19345 19081
spec 8699 127 8701
refl 19344
law 19348
subst 19346 19338 8681 19347 19349
+ 1 19341
= 19342 19351
spec 53 64 2540
refl 19339
law 19354
subst 19352 19337 64 19353 19355
subst 19343 19344 19204 19350 19356
* 4730 445
+ 19340 8697
= 19358 19359
* 2135 8
* 2135 5
+ 19362 4732
= 19361 19363
all 19364
spec 74 64 2540
spec 19365 51 19366
spec 19360 127 19367
subst 19336 19339 19204 19357 19368
refl 19214
law 19370
subst 19335 19212 19204 19369 19371
subst 19218 19219 19205 19333 19372
* 19201 1
+ 8697 19319
= 19374 19375
* 19112 1
+ 4732 59
= 19377 19378
all 19379
spec 80 64 2540
spec 19380 19197 19381
spec 19376 15017 19382
subst 19203 19214 19205 19373 19383
subst 19203 19205 19064 19211 19384
* 19198 276
* 19201 253
= 19387 19374
= 253 1
spec 11218 51 11219
= 1 15074
= 15074 1
= 18628 208
refl 15041
law 19394
subst 19393 10232 127 10234 19395
addS 127 0
law 19397
subst 19392 15041 276 19396 19398
refl 15037
law 19400
subst 19391 15037 276 19399 19401
subst 19389 15037 15017 19390 19402
refl 19386
law 19404
subst 19388 276 15017 19403 19405
* 1 253
= 19057 19407
= 19056 1
+ 64 8690
+ 19410 17
+ 4730 8693
+ 19412 1
+ 4730 19095
= 19413 19414
spec 19190 8690 19191
spec 19415 17 19416
= 19056 11619
= 19055 1
* 1 19105
* 5 25
+ 4730 59
= 19421 19422
spec 73 5 18505
spec 19423 2135 19424
= 19055 59
= 897 1
= 897 42
refl 1249
law 19429
subst 19428 934 2135 8730 19430
subst 19427 19112 19105 19121 19431
refl 1252
law 19433
subst 19426 1249 19105 19432 19434
subst 19419 19420 19410 19425 19435
refl 1253
law 19437
subst 19418 1252 19410 19436 19438
subst 19409 19411 19198 19417 19439
refl 1254
law 19441
subst 19408 1253 19198 19440 19442
subst 19196 19386 19199 19406 19443
subst 19196 19199 19064 19385 19444
refl 1255
law 19446
subst 19195 1254 19064 19445 19447
subst 19060 19065 19054 19194 19448
subst 19059 1255 19054 19449 19447
+ 19048 19105
+ 8690 19451
+ 8681 19452
+ 64 19453
+ 17 19454
+ 17 8692
+ 19069 19456
+ 8693 19457
+ 19066 19458
+ 4730 19459
+ 127 19460
= 19461 1
+ 17 19453
+ 64 19463
+ 127 19459
+ 4730 19465
= 19466 19081
= 19465 1
+ 17 19452
+ 8681 19469
+ 127 19458
+ 19066 19471
= 19472 19088
= 19471 1
+ 17 19451
+ 8690 19475
+ 127 19457
+ 8693 19477
= 19478 19095
= 19477 1
+ 19048 19106
+ 127 19456
+ 19069 19482
= 19483 19102
refl 19481
law 19485
subst 19484 19106 19050 19111 19486
+ 127 19102
+ 19069 128
= 19488 19489
spec 15070 19048 15071
spec 19490 19105 19491
subst 19480 19481 19051 19487 19492
refl 19476
law 19494
subst 19479 19475 19051 19493 19495
+ 127 19095
+ 8693 128
= 19497 19498
spec 15070 8690 15071
spec 19499 19451 19500
subst 19474 19476 19052 19496 19501
refl 19470
law 19503
subst 19473 19469 19052 19502 19504
+ 127 19088
+ 19066 128
= 19506 19507
spec 15070 8681 15071
spec 19508 19452 19509
subst 19468 19470 19053 19505 19510
refl 19464
law 19512
subst 19467 19463 19053 19511 19513
+ 127 19081
+ 4730 128
= 19515 19516
spec 15070 64 15071
spec 19517 19453 19518
subst 19462 19464 19054 19514 19519
= 19044 128
= 19043 1
+ 1 578
+ 51 19523
* 19524 19105
+ 5 3090
+ 51 19526
* 19527 19456
= 19528 1
+ 8681 19223
+ 64 19530
+ 19105 19531
+ 19066 19225
+ 4730 19533
+ 19456 19534
= 19535 1
+ 19048 2135
+ 8690 19537
+ 8681 19538
+ 64 19539
+ 5 19540
+ 19069 8692
+ 8693 19542
+ 19066 19543
+ 4730 19544
+ 17 19545
= 19546 1
+ 5 19539
+ 64 19548
+ 17 19544
+ 4730 19550
= 19551 19081
= 19550 1
+ 5 19538
+ 8681 19554
+ 17 19543
+ 19066 19556
= 19557 19088
= 19556 1
+ 5 19537
+ 8690 19560
+ 17 19542
+ 8693 19562
= 19563 19095
+ 17 19102
+ 19069 25
= 19565 19566
spec 18696 19048 18697
spec 19567 2135 19568
refl 19561
law 19570
subst 19564 19560 19451 19569 19571
+ 17 19095
+ 8693 25
= 19573 19574
spec 18696 8690 18697
spec 19575 19537 19576
subst 19559 19561 19452 19572 19577
refl 19555
law 19579
subst 19558 19554 19452 19578 19580
+ 17 19088
+ 19066 25
= 19582 19583
spec 18696 8681 18697
spec 19584 19538 19585
subst 19553 19555 19453 19581 19586
refl 19549
law 19588
subst 19552 19548 19453 19587 19589
+ 17 19081
+ 4730 25
= 19591 19592
spec 18696 64 18697
spec 19593 19539 19594
subst 19547 19549 19454 19590 19595
+ 2135 19531
+ 5 19597
+ 8692 19534
+ 17 19599
= 19600 25
= 19599 1
+ 2135 19530
+ 64 19603
+ 8692 19533
+ 4730 19605
= 19606 19081
= 19605 1
+ 2135 19223
+ 8681 19609
+ 8692 19225
+ 19066 19611
= 19612 19088
= 19611 1
+ 2135 19048
+ 8690 19615
+ 8692 19069
+ 8693 19617
= 19618 19095
spec 19119 19048 19120
refl 19616
law 19621
subst 19619 19615 19537 19620 19622
+ 8692 19095
+ 8693 19117
= 19624 19625
+ 4716 8
+ 4716 1
+ 5 19628
= 19627 19629
all 19630
spec 34 2135 2540
spec 19631 8690 19632
spec 19626 19048 19633
subst 19614 19616 19538 19623 19634
refl 19610
law 19636
subst 19613 19609 19538 19635 19637
+ 8692 19088
+ 19066 19117
= 19639 19640
spec 19631 8681 19632
spec 19641 19223 19642
subst 19608 19610 19539 19638 19643
refl 19604
law 19645
subst 19607 19603 19539 19644 19646
+ 8692 19081
+ 4730 19117
= 19648 19649
spec 19631 64 19632
spec 19650 19530 19651
subst 19602 19604 19540 19647 19652
refl 19598
law 19654
subst 19601 19597 19540 19653 19655
+ 19456 1
+ 17 19117
= 19657 19658
spec 18361 2135 18362
spec 19659 19531 19660
subst 19536 19598 19541 19656 19661
subst 19536 19541 19454 19596 19662
* 51 19105
* 19523 19105
+ 19664 19665
* 51 19456
* 19526 19456
+ 19667 19668
= 19669 1
+ 19105 19665
+ 19456 19668
= 19672 19657
= 19668 1
+ 8681 19048
+ 19410 19675
+ 19066 19069
+ 19412 19677
= 19678 1
+ 8690 19675
+ 64 19680
+ 8693 19677
+ 4730 19682
= 19683 19081
+ 8693 19088
+ 19066 19095
= 19685 19686
+ 4717 1
+ 5 19688
= 19158 19689
all 19690
spec 34 8690 2540
spec 19691 8681 19692
spec 19687 19048 19693
refl 19681
law 19695
subst 19684 19680 19530 19694 19696
spec 19415 19675 19416
subst 19679 19681 19531 19697 19698
* 578 19105
+ 19420 19700
* 5 19456
* 3090 19456
+ 19702 19703
= 19704 1
+ 19410 19700
+ 19412 19703
= 19707 19413
= 19703 1
* 578 5
* 578 2135
+ 19710 19711
* 3090 17
* 3090 8692
+ 19713 19714
= 19715 1
+ 8681 19711
+ 19066 19714
= 19718 19088
= 19714 1
* 127 2135
* 1 19721
* 142 8692
* 5 19723
= 19724 59
= 19723 1
* 934 127
* 896 142
= 19728 8727
refl 19727
law 19730
subst 19729 934 2135 8730 19731
= 1 19728
* 142 1114
= 9659 19734
spec 8751 17 8752
spec 19735 127 19736
subst 19733 19727 19721 19737 19731
subst 19726 19727 19277 19732 19738
subst 19726 19277 19047 19282 19739
refl 19722
law 19741
subst 19725 19721 19047 19740 19742
spec 8737 2135 8738
subst 19720 19722 19048 19743 19744
refl 19717
law 19746
subst 19719 19711 19048 19745 19747
+ 1 19714
= 19715 19749
= 19713 1
* 5 161
= 19752 59
refl 7712
law 19754
subst 19753 163 8671 14204 19755
spec 8737 5 8738
subst 19751 7712 8681 19756 19757
refl 19712
law 19759
subst 19750 19710 8681 19758 19760
subst 19716 19717 19675 19748 19761
* 3090 25
+ 19713 8735
= 19763 19764
* 2125 8
* 2125 5
+ 19767 3092
= 19766 19768
all 19769
spec 74 578 2540
spec 19770 5 19771
spec 19765 2135 19772
subst 19709 19712 19675 19762 19773
refl 19706
law 19775
subst 19708 19700 19675 19774 19776
+ 1 19703
= 19704 19778
refl 19701
law 19780
subst 19779 19420 19410 19425 19781
subst 19705 19706 19676 19777 19782
* 19526 1
+ 59 8735
= 19784 19785
spec 79 578 18531
spec 19786 19105 19787
subst 19674 19701 19676 19783 19788
subst 19674 19676 19531 19699 19789
refl 19671
law 19791
subst 19673 19665 19531 19790 19792
+ 1 19668
= 19669 19794
= 19667 1
* 51 2135
+ 373 19797
* 51 8692
+ 15740 19799
= 19800 1
+ 5 19797
+ 17 19799
= 19803 25
spec 56 2135 2540
refl 19802
law 19806
subst 19804 19797 2135 19805 19807
+ 1 19799
= 19800 19809
spec 56 5 2540
refl 19798
law 19812
subst 19810 373 5 19811 19813
subst 19801 19802 19105 19808 19814
* 51 25
+ 15740 55
= 19816 19817
* 51 8
+ 373 55
= 19819 19820
all 19821
spec 74 51 2540
spec 19822 5 19823
spec 19818 2135 19824
subst 19796 19798 19105 19815 19825
refl 19666
law 19827
subst 19795 19664 19105 19826 19828
subst 19670 19671 19532 19793 19829
* 19527 1
+ 55 19784
= 19831 19832
spec 18617 19523 18618
spec 19833 19105 19834
subst 19529 19666 19532 19830 19835
subst 19529 19532 19454 19663 19836
* 19524 1249
* 19527 897
= 19839 19831
refl 19838
law 19841
subst 19840 1249 19105 19432 19842
* 1 897
= 19043 19844
= 613 1
+ 19523 51
+ 19526 51
= 19848 1
+ 51 578
+ 1 19850
+ 5 445
+ 51 8
= 19852 19853
spec 34 1 2540
spec 33 51 19855
spec 19854 578 19856
+ 578 51
+ 1 19858
+ 3090 51
+ 5 19860
= 19861 8
+ 3090 1
+ 1 3090
= 19863 19864
spec 15 578 2540
spec 19865 51 19866
refl 19859
law 19868
subst 19862 19858 19850 19867 19869
+ 19526 1
+ 5 19863
= 19871 19872
spec 22 578 18403
spec 19873 51 19874
subst 19849 19859 19851 19870 19875
subst 19849 19851 19524 19857 19876
s 19523
= 1 19848
+ 19523 0
s 19880
+ 19526 0
s 19882
= 19883 208
add0 19523
law 19885
refl 19881
law 19887
subst 19884 19880 19523 19886 19888
addS 19523 0
law 19890
subst 19849 19881 19878 19889 19891
refl 19847
law 19893
subst 19879 19847 19878 19892 19894
= 613 208
= 261 1
* 15017 1
* 15062 5
= 19899 1
+ 55 1114
+ 373 906
= 19902 1
+ 1 1114
+ 5 906
= 19905 8
refl 19904
law 19907
subst 19906 1114 578 8743 19908
+ 1 906
= 19902 19910
refl 19901
law 19912
subst 19911 55 1 18978 19913
subst 19903 19904 19523 19909 19914
* 15062 1
+ 55 731
= 19916 19917
spec 18617 127 18618
spec 19918 1 19919
subst 19900 19901 19523 19915 19920
= 261 64
refl 281
law 19923
subst 19922 276 15017 19403 19924
subst 19897 19898 19523 19921 19925
refl 1248
law 19927
subst 19896 281 19523 19926 19928
subst 19846 19878 19847 19895 19929
subst 19846 19847 19524 19877 19930
refl 1250
law 19932
subst 19845 1248 19524 19931 19933
subst 19522 19838 19525 19843 19934
subst 19522 19525 19454 19837 19935
refl 1251
law 19937
subst 19521 1250 19454 19936 19938
subst 19045 19455 19054 19520 19939
subst 19045 19054 1255 19450 19940
gen 19941
gen 19942
gen 19943
gen 19944
mp 1260 19042 19945
intro 19946
imp 969 17827
all 19948
imp 19949 89
all 19950
imp 19951 89
imp 219 19952
all 19953
spec 19953 1 2540
spec 107 1 2540
mp 107 19955 19956
intro 19957
imp 293 17827
all 19959
imp 19960 89
all 19961
imp 19962 89
imp 249 19963
imp 19953 19964
all 19965
= 7 0
imp 19967 89
all 19968
imp 19969 89
imp 19970 1238
all 19971
imp 19972 89
all 19973
imp 19974 89
imp 112 19975
ind 19953
* 6 127
s 19978
* 19979 1
* 309 0
s 19981
= 19980 19982
imp 19983 89
all 19984
imp 19985 89
imp 19970 19986
all 19987
spec 19973 0 2540
spec 196 1 2540
imp 112 201
imp 391 19991
spec 9874 0 9875
spec 19992 1 19993
mp 19970 19994 2540
mp 112 19995 10681
mp 195 19990 19996
intro 19997
dne 19998
intro 19999
gen 20000
mp 19988 19989 20001
intro 20002
intro 20003
mp 19976 19977 20004
spec 17766 5 17767
mp 117 20006 17769
mp 249 20007 2540
mp 219 2540 20008
* 17260 17
s 20010
= 17837 20011
imp 20012 89
all 20013
imp 20014 89
imp 9855 20015
all 20016
imp 20017 89
all 20018
imp 20019 89
* 1194 5
= 20021 18037
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
all 20026
* 1296 5
= 20028 18049
imp 20029 89
all 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
imp 933 20035
imp 17975 20036
imp 17258 20037
imp 6022 20038
imp 16826 2493
imp 597 20040
all 20041
* 1373 5
s 18075
= 20043 20044
imp 20045 89
all 20046
imp 20047 89
imp 20048 89
all 20049
imp 20050 89
imp 249 20051
imp 9842 20052
imp 20042 20053
imp 4948 20054
all 20055
imp 1182 2217
imp 597 20057
all 20058
* 1405 5
* 16544 1
s 20061
= 20060 20062
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
all 20067
imp 20068 89
imp 249 20069
imp 1189 20070
imp 20059 20071
imp 4994 20072
all 20073
all 20074
spec 1210 127 2540
spec 20075 17 20076
spec 20056 17 20077
spec 20039 5 20078
mp 1178 20079 2540
mp 1185 20080 2540
spec 107 17 2540
mp 9740 20081 20082
mp 1426 20083 2540
* 18180 17
s 20085
= 18208 20086
imp 20087 89
all 20088
imp 20089 89
imp 12645 20090
all 20091
imp 20092 89
all 20093
imp 20094 89
= 7 474
imp 20096 89
all 20097
imp 20098 89
* 17517 1
* 17548 17
s 20101
= 20100 20102
imp 20103 89
all 20104
imp 20105 89
imp 20099 20106
all 20107
imp 20108 89
all 20109
imp 20110 89
* 142 20086
+ 20112 17
* 18180 20113
s 20114
= 18208 20115
imp 20116 89
all 20117
imp 20118 89
imp 12645 20119
all 20120
* 17 18037
+ 20122 1
spec 20109 20123 2540
* 1405 1
= 20125 5
imp 20126 89
all 20127
imp 20128 89
s 18283
* 17891 20130
* 127 20130
+ 20132 5
* 17260 20133
s 20134
= 1 20115
* 18180 1
s 20137
* 142 20138
+ 20139 1
* 18180 20140
s 20141
* 18182 20138
= 20142 20143
* 17548 1
s 20145
* 5 20146
+ 20147 1
* 17548 20148
s 20149
* 17548 5
s 20151
* 20152 20146
= 20150 20153
all 20154
spec 1221 17260 2540
spec 20155 127 20156
spec 20144 5 20157
refl 20135
law 20159
subst 20136 20135 20131 20158 20160
imp 984 89
* 18182 20086
= 18208 20163
imp 20164 89
all 20165
imp 20166 89
* 17548 255
s 20168
= 20125 20169
imp 20170 89
all 20171
imp 20172 89
* 20169 5
= 20125 20174
imp 20175 89
all 20176
imp 20177 89
imp 20173 20178
= 18132 17
imp 20180 89
all 20181
imp 20182 89
= 18132 69
imp 20184 89
all 20185
imp 20186 89
imp 20183 20187
all 20188
* 208 392
s 20190
spec 1125 20191 2540
spec 20189 17891 20192
spec 20179 20130 20193
= 20100 20169
imp 20195 89
all 20196
imp 20197 89
imp 6026 20198
spec 20199 1 2540
spec 225 1 2540
spec 224 142 20201
spec 1127 142 9856
mp 12645 20203 2540
mp 12925 20202 20204
mp 20162 20205 2540
mp 905 20200 20206
mp 18212 20194 20207
mp 20167 2540 20208
intro 20209
* 17548 127
s 20211
* 20169 20212
= 20100 20213
imp 20214 89
all 20215
imp 20216 89
subst 5651 1 142 2540 5856
* 474 531
s 20219
* 20220 1
= 20221 5
imp 20222 89
all 20223
imp 20224 89
* 20130 17891
= 1 20163
* 18182 1
* 1 18182
= 20228 20229
spec 66 17891 2540
spec 20230 20130 20231
refl 20131
law 20233
subst 20227 20131 20226 20232 20234
* 16514 1
= 20236 20086
imp 20237 89
all 20238
imp 20239 89
= 20221 20212
imp 20241 89
all 20242
imp 20243 89
* 20212 5
= 20221 20245
imp 20246 89
all 20247
imp 20248 89
imp 20244 20249
* 1001 672
s 20251
* 20252 1
= 20253 17
imp 20254 89
all 20255
imp 20256 89
= 20253 69
imp 20258 89
all 20259
imp 20260 89
imp 20257 20261
all 20262
spec 1125 16485 2540
spec 20263 20130 20264
spec 20250 17891 20265
* 16485 17
= 20267 20130
spec 20238 17 2540
mp 20268 20269 2540
intro 20270
mp 20240 20266 20271
subst 20225 20226 20131 20235 20272
subst 20217 142 1 20218 20273
mp 20167 2540 20274
intro 20275
mp 20162 20210 20276
intro 20277
dne 20278
subst 20129 20131 20135 20161 20279
intro 20280
gen 20281
mp 20121 20124 20282
intro 20283
mp 20111 2540 20284
intro 20285
gen 20286
mp 20024 2540 20287
intro 20288
dne 20289
mp 20095 2540 20290
intro 20291
gen 20292
mp 20027 20084 20293
intro 20294
dne 20295
mp 20020 2540 20296
intro 20297
gen 20298
mp 19951 20009 20299
intro 20300
dne 20301
intro 20302
intro 20303
gen 20304
mp 19966 20005 20305
mp 19954 19958 20306
intro 20307
intro 20308
gen 20309
gen 20310
mp 1247 19947 20311
intro 20312
s 163
* 17 20314
+ 20315 5
* 127 20316
s 20317
= 20318 1
* 17 17
* 5 20320
* 1 20321
+ 832 4730
+ 20322 20323
+ 51 20324
s 934
* 20326 20314
= 1 20327
= 20327 1
+ 51 4730
+ 51 832
* 20330 20331
+ 51 2135
+ 51 8671
* 20333 20334
= 20335 1
+ 20322 4730
+ 20331 20337
* 5 19047
+ 20339 2135
+ 20334 20340
= 20341 1
+ 832 20337
+ 51 20343
+ 8671 20340
+ 51 20345
= 20346 445
+ 20339 1
+ 8671 20348
+ 8671 1
+ 20339 20350
= 20349 20351
+ 2130 8
+ 2130 1
+ 5 20354
= 20353 20355
all 20356
spec 34 832 2540
spec 20357 20322 20358
spec 20352 4730 20359
refl 20344
law 20361
subst 20347 20343 20324 20360 20362
+ 20334 1
+ 51 20350
= 20364 20365
+ 18613 1
= 20367 19853
all 20368
spec 23 51 2540
spec 20369 832 20370
spec 20366 20337 20371
subst 20342 20344 20325 20363 20372
* 51 20331
* 4730 20331
+ 20374 20375
* 51 20334
* 2135 20334
+ 20377 20378
= 20379 1
+ 20331 20375
+ 20334 20378
= 20382 20364
= 20378 1
+ 4730 20322
+ 2135 1
+ 1 2135
= 20386 20387
spec 15 4730 2540
spec 20388 20322 20389
* 4730 832
+ 19340 20391
* 2135 51
* 2135 8671
+ 20393 20394
= 20395 1
+ 4730 20391
+ 2135 20394
= 20398 20386
= 20394 1
* 1 20320
* 5 20401
* 5 19046
* 17 20403
= 20404 1
* 64 20320
spec 8699 20320 8701
* 59 20320
* 69 19046
* 1 19046
= 20409 20410
refl 20408
law 20412
subst 20411 59 64 8709 20413
= 1 20409
spec 84 20320 8714
subst 20415 20408 20402 20416 20413
subst 20405 20408 20406 20414 20417
subst 20405 20406 20322 20407 20418
* 17 832
* 5 20420
* 127 8671
* 17 20422
= 20423 70
= 20422 1
* 832 17
spec 9685 17 9686
* 70 17
* 163 127
= 20429 578
refl 20428
law 20431
subst 20430 70 832 9326 20432
= 1 20429
spec 3097 17 9695
subst 20434 20428 20420 20435 20432
subst 20425 20428 20426 20433 20436
subst 20425 20426 20401 20427 20437
refl 20421
law 20439
subst 20424 20420 20401 20438 20440
spec 4734 832 4735
subst 20400 20421 20402 20441 20442
subst 20400 20402 20322 20419 20443
refl 20397
law 20445
subst 20399 20391 20322 20444 20446
+ 1 20394
= 20395 20448
spec 53 4730 2540
refl 20392
law 20451
subst 20449 19340 4730 20450 20452
subst 20396 20397 20385 20447 20453
* 2135 445
+ 20393 4732
= 20455 20456
* 8692 8
+ 9677 9705
= 20458 20459
all 20460
spec 74 4730 2540
spec 20461 51 20462
spec 20457 832 20463
subst 20384 20392 20385 20454 20464
subst 20384 20385 20337 20390 20465
refl 20381
law 20467
subst 20383 20375 20337 20466 20468
+ 1 20378
= 20379 20470
= 20377 1
* 51 51
* 51 832
+ 20473 20474
* 51 8671
+ 20473 20476
= 20477 1
+ 51 20474
+ 51 20476
= 20480 445
spec 56 832 2540
refl 20479
law 20483
subst 20481 20474 832 20482 20484
+ 1 20476
= 20477 20486
spec 56 51 2540
refl 20475
law 20489
subst 20487 20473 51 20488 20490
subst 20478 20479 20331 20485 20491
* 51 445
+ 20473 55
= 20493 20494
spec 19822 51 19823
spec 20495 832 20496
subst 20472 20475 20331 20492 20497
refl 20376
law 20499
subst 20471 20374 20331 20498 20500
subst 20380 20381 20338 20469 20501
* 20333 1
+ 55 4732
= 20503 20504
spec 18617 4730 18618
spec 20505 20331 20506
subst 20336 20376 20338 20502 20507
subst 20336 20338 20325 20373 20508
* 20330 1212
* 20333 20314
= 20511 20503
= 20314 1
+ 832 51
+ 1 8671
= 20350 20515
spec 15 832 2540
spec 20516 51 20517
s 832
+ 8671 51
= 1 20520
= 20520 1
+ 832 0
s 20523
+ 8671 0
s 20525
= 20526 208
add0 832
law 20528
refl 20524
law 20530
subst 20527 20523 832 20529 20531
addS 832 0
law 20533
subst 20522 20524 20519 20532 20534
refl 20514
law 20536
subst 20521 20514 20519 20535 20537
= 20314 208
refl 1212
law 20540
subst 20539 70 832 9326 20541
subst 20513 20519 20514 20538 20542
subst 20513 20514 20331 20518 20543
refl 20510
law 20545
subst 20512 1212 20331 20544 20546
* 1 20314
= 20327 20548
= 20326 1
+ 4730 51
spec 20388 51 20389
s 4730
+ 2135 51
= 1 20554
= 20554 1
+ 4730 0
s 20557
+ 2135 0
s 20559
= 20560 208
add0 4730
law 20562
refl 20558
law 20564
subst 20561 20557 4730 20563 20565
addS 4730 0
law 20567
subst 20556 20558 20553 20566 20568
refl 20551
law 20570
subst 20555 20551 20553 20569 20571
= 20326 208
refl 1217
law 20574
subst 20573 69 4730 4743 20575
subst 20550 20553 20551 20572 20576
subst 20550 20551 20330 20552 20577
refl 1218
law 20579
subst 20549 1217 20330 20578 20580
subst 20329 20510 20332 20547 20581
subst 20329 20332 20325 20509 20582
subst 20328 1218 20325 20583 20580
+ 20324 51
+ 8671 2135
+ 20339 20586
+ 20587 51
= 20588 1
+ 51 20323
+ 20322 20590
+ 20339 445
+ 51 20348
= 20592 20593
* 17 19068
+ 20595 8
+ 20595 1
+ 5 20597
= 20596 20598
all 20599
spec 34 20322 2540
spec 20600 51 20601
spec 20594 20323 20602
+ 20323 51
+ 20322 20604
+ 20586 51
+ 20339 20606
= 20607 20348
= 20606 1
+ 832 20330
+ 8671 445
= 20611 20365
spec 20357 51 20358
spec 20612 4730 20613
+ 832 20551
+ 8671 20554
= 20616 20350
refl 20615
law 20618
subst 20617 20551 20330 20552 20619
+ 20586 1
+ 8671 20386
= 20621 20622
+ 2130 5
+ 20624 1
= 20625 20353
all 20626
spec 23 832 2540
spec 20627 4730 20628
spec 20623 51 20629
subst 20609 20615 20610 20620 20630
subst 20609 20610 20590 20614 20631
refl 20605
law 20633
subst 20608 20604 20590 20632 20634
+ 20587 1
+ 20339 20621
= 20636 20637
+ 20595 5
+ 20639 1
= 20640 20596
all 20641
spec 23 20322 2540
spec 20642 20323 20643
spec 20638 51 20644
subst 20589 20605 20591 20635 20645
subst 20589 20591 20325 20603 20646
s 20324
= 1 20588
+ 20324 0
s 20650
+ 20587 0
s 20652
= 20653 208
add0 20324
law 20655
refl 20651
law 20657
subst 20654 20650 20324 20656 20658
addS 20324 0
law 20660
subst 20589 20651 20648 20659 20661
refl 20585
law 20663
subst 20649 20585 20648 20662 20664
= 20318 208
= 20317 1
* 1 4730
+ 20668 5
+ 1 20669
* 17 20670
+ 8687 17
+ 5 20672
* 127 20673
= 20674 1
* 17 20669
+ 70 20676
* 127 20672
+ 163 20678
= 20679 1
+ 832 20676
+ 8671 20678
= 20682 20350
= 20678 1
* 17 20668
+ 20685 69
* 127 8687
+ 20687 934
= 20688 1
+ 20322 69
+ 20339 934
= 20691 20348
refl 20690
law 20693
subst 20692 69 4730 4743 20694
+ 1 934
= 20688 20696
= 20687 1
* 17 4730
* 1 20699
* 5 19721
= 20701 59
= 19721 1
* 4730 17
spec 4734 17 4735
* 69 17
= 19727 578
refl 20706
law 20708
subst 20707 69 4730 4743 20709
= 1 19727
spec 4749 17 4755
subst 20711 20706 20699 20712 20709
subst 20703 20706 20704 20710 20713
subst 20703 20704 20321 20705 20714
refl 20700
law 20716
subst 20702 20699 20321 20715 20717
* 832 4730
spec 9685 4730 9686
* 70 4730
* 163 2135
= 20722 8690
refl 20721
law 20724
subst 20723 70 832 9326 20725
= 1 20722
spec 3097 4730 9695
subst 20727 20721 20685 20728 20725
subst 20698 20721 20719 20726 20729
subst 20698 20719 20700 20720 20730
subst 20698 20700 20322 20718 20731
refl 20686
law 20733
subst 20697 20685 20322 20732 20734
subst 20689 20690 20337 20695 20735
+ 8687 1
* 127 20737
+ 20687 1114
= 20738 20739
spec 19255 20668 19256
spec 20740 5 20741
subst 20684 20686 20337 20736 20742
refl 20681
law 20744
subst 20683 20676 20337 20743 20745
+ 1 20678
= 20679 20747
refl 20677
law 20749
subst 20748 70 832 9326 20750
subst 20680 20681 20343 20746 20751
spec 19255 1 19256
spec 18468 20669 20753
subst 20675 20677 20343 20752 20754
subst 20675 20343 20324 20360 20755
= 20317 1114
= 20316 1
+ 20669 1
+ 20672 5
= 20760 1
+ 20668 13
+ 8687 8
+ 5 20737
= 20763 20764
* 17 8692
+ 20766 8
+ 20766 1
+ 5 20768
= 20767 20769
all 20770
spec 34 20668 2540
spec 20771 1 20772
spec 20765 5 20773
+ 20668 8
+ 8687 18
= 20776 20737
refl 20775
law 20778
subst 20777 8 13 12061 20779
+ 20672 1
+ 8687 25
= 20781 20782
+ 20766 5
+ 20784 1
= 20785 20767
all 20786
spec 23 20668 2540
spec 20787 5 20788
spec 20783 1 20789
subst 20761 20775 20762 20780 20790
subst 20761 20762 20670 20774 20791
= 20316 13
= 20315 1
* 5 20331
* 17 20334
= 20796 1
+ 5 20668
spec 10354 20668 10355
* 5 832
+ 18453 20800
* 17 8671
+ 9239 20802
= 20803 1
+ 5 20800
+ 17 20802
= 20806 25
= 20802 1
* 64 17
spec 8699 17 8701
* 59 17
* 69 127
= 20812 578
refl 20811
law 20814
subst 20813 59 64 8709 20815
= 1 20812
spec 84 17 8714
subst 20817 20811 20800 20818 20815
subst 20808 20811 20809 20816 20819
subst 20808 20809 20668 20810 20820
refl 20805
law 20822
subst 20807 20800 20668 20821 20823
+ 1 20802
= 20803 20825
refl 20801
law 20827
subst 20826 18453 5 14752 20828
subst 20804 20805 20798 20824 20829
spec 18484 832 18485
subst 20797 20801 20798 20830 20831
subst 20797 20798 20669 20799 20832
= 20315 70
refl 1213
law 20835
subst 20834 1212 20331 20544 20836
subst 20794 20795 20669 20833 20837
refl 1214
law 20839
subst 20793 1213 20669 20838 20840
subst 20758 20759 20670 20792 20841
refl 1215
law 20843
subst 20757 1214 20670 20842 20844
subst 20667 20671 20324 20756 20845
refl 1216
law 20847
subst 20666 1215 20324 20846 20848
subst 20319 20648 20585 20665 20849
subst 20319 20585 20325 20647 20850
subst 20319 20325 1218 20584 20851
gen 20852
gen 20853
gen 20854
mp 1222 20313 20855
intro 20856
* 15838 5
* 16485 1
s 20859
= 20858 20860
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
all 20865
imp 20866 89
= 58 255
imp 20868 89
all 20869
spec 17257 208 2540
spec 449 1 2540
mp 449 20871 20872
= 128 142
imp 20874 89
all 20875
imp 20876 89
spec 9863 127 9876
+ 208 5
= 20879 17
spec 967 5 2540
+ 6 17
= 20882 1
+ 51 13
+ 183 5
= 1 20885
= 20885 1
+ 15015 5
= 20888 1
+ 51 18
= 20890 445
refl 19853
law 20892
subst 20891 8 13 12061 20893
+ 15015 1
+ 51 25
= 20895 20896
spec 20369 5 20370
spec 20897 1 20898
subst 20889 19853 20884 20894 20899
= 20885 13
= 183 1
+ 5 51
spec 10354 51 10355
= 1 15035
= 15035 1
s 11135
= 15040 208
refl 20907
law 20909
subst 20908 11135 5 11137 20910
addS 5 0
law 20912
subst 20906 20907 6 20911 20913
refl 20903
law 20915
subst 20905 20903 6 20914 20916
subst 20902 20903 18613 20904 20917
refl 7
law 20919
subst 20901 6 18613 20918 20920
subst 20887 20367 20884 20900 20921
subst 20886 7 20884 20922 20920
+ 445 5
spec 20369 1 20370
spec 20368 5 20925
= 20882 42
= 6 1
+ 1 51
spec 15 1 2540
spec 14 51 20930
= 1 20903
= 20903 1
+ 1 0
s 20934
= 20907 208
add0 1
law 20937
refl 20935
law 20939
subst 20936 20934 1 20938 20940
addS 1 0
law 20942
subst 20933 20935 208 20941 20943
refl 20929
law 20945
subst 20932 20929 208 20944 20946
subst 20928 20929 445 20931 20947
refl 20879
law 20949
subst 20927 208 445 20948 20950
subst 20883 20924 20884 20926 20951
subst 20883 20884 7 20923 20952
subst 20883 7 17 2540 20953
mp 20880 20881 20954
intro 20955
mp 969 20878 20956
mp 20877 20957 2540
mp 933 20873 20958
* 17399 5
s 20236
= 20960 20961
imp 20962 89
all 20963
imp 20964 89
imp 20965 89
all 20966
imp 20967 89
* 15838 1
* 15837 15837
* 15837 20970
s 20971
= 20969 20972
imp 20973 89
all 20974
= 445 15837
imp 20976 89
all 20977
imp 20978 89
spec 1166 1190 2540
= 445 261
imp 20981 89
all 20982
imp 20983 89
imp 597 20984
imp 17983 20985
spec 604 183 2540
spec 20986 255 20987
mp 17979 20988 18014
mp 4948 20989 2540
mp 20979 20980 20990
* 256 531
s 20992
* 20993 5
s 20221
= 20994 20995
imp 20996 89
all 20997
imp 20998 89
imp 20999 89
all 21000
imp 21001 89
* 253 17
* 253 17398
* 21003 21004
+ 21005 5
* 17399 21006
= 21007 20961
imp 21008 89
all 21009
imp 21010 89
* 276 15837
* 3399 21012
+ 21013 1
spec 21000 21014 2540
* 15838 21014
* 16485 21013
s 21017
= 21016 21018
spec 21009 21013 2540
= 21007 1
* 15838 21013
+ 21022 20969
* 17399 21005
+ 21024 20960
= 21025 1
+ 21022 20972
* 17398 17398
* 17398 21028
s 21029
+ 21024 21030
= 21031 1
* 1295 21013
s 21033
+ 21022 21034
* 16398 21005
s 21036
+ 21024 21037
= 21038 1
+ 15838 1295
* 21040 21013
s 21041
+ 17399 16398
* 21043 21005
s 21044
* 1 21005
s 21046
= 21045 21047
= 1 16514
= 16514 1
+ 276 183
* 21051 392
s 21052
+ 253 276
* 21054 479
s 21055
= 21056 1
+ 15837 1295
s 21058
= 1 21043
+ 17399 1
+ 17398 1
s 21062
= 21061 21063
spec 11 15837 2540
spec 21064 1295 21065
refl 21040
law 21067
subst 21060 21040 21059 21066 21068
= 21056 208
* 21054 1
+ 264 281
= 21071 21072
+ 256 5
* 21074 1
* 256 1
+ 21076 59
= 21075 21077
all 21078
spec 80 276 2540
spec 21079 183 21080
spec 21073 392 21081
refl 21053
law 21083
subst 21070 21052 21058 21082 21084
subst 21057 21059 21040 21069 21085
s 11229
= 16514 21087
+ 276 17
s 21089
= 1 21054
addS 276 17
law 21092
refl 21051
law 21094
subst 21091 21051 21090 21093 21095
= 256 208
+ 253 127
= 1 21098
refl 21089
law 21100
subst 21099 21089 142 2540 21101
refl 253
law 21103
subst 21097 142 21089 21102 21104
subst 18624 21090 21051 21096 21105
refl 16485
law 21107
subst 21088 253 21051 21106 21108
subst 21050 21053 21040 21086 21109
subst 21049 16485 21040 21110 21108
refl 21042
law 21112
subst 21048 21040 16485 21111 21113
+ 21022 21033
s 21115
+ 21024 21036
s 21117
= 21118 208
= 1 21044
* 21043 1
* 17399 1
* 16398 1
+ 21122 21123
= 21121 21124
+ 20993 5
* 21126 1
* 20993 1
+ 21128 59
= 21127 21129
all 21130
spec 80 15838 2540
spec 21131 1295 21132
spec 21125 21013 21133
refl 21041
law 21135
subst 21120 21041 21115 21134 21136
refl 21116
law 21138
subst 21119 21115 21041 21137 21139
addS 21022 21033
law 21141
subst 21039 21116 21042 21140 21142
subst 21039 21042 21018 21114 21143
+ 21024 208
= 21031 21145
= 1 21036
= 21036 1
* 183 3399
* 392 21012
* 21149 21150
* 479 21004
* 1 21152
= 21153 21029
* 276 21003
= 1 21155
= 21155 1
* 183 5
* 276 21158
* 276 17
* 253 21160
= 21161 264
refl 21159
law 21163
subst 21162 21158 392 2540 21164
+ 8687 8671
+ 4730 21166
+ 5 21167
= 1 21161
= 21161 1
+ 5 4730
* 15017 21171
* 15062 19049
= 21173 1
+ 21171 21166
+ 19049 1
+ 17 20386
= 21176 21177
spec 18361 4730 18362
spec 21178 21166 21179
* 51 21171
* 127 21171
+ 21181 21182
* 51 19049
* 142 19049
+ 21184 21185
= 21186 1
+ 21171 21182
+ 19049 21185
= 21189 21176
= 21185 1
+ 8671 8687
+ 1 2130
= 20354 21193
spec 15 8671 2540
spec 21194 8687 21195
* 127 4730
+ 163 21197
* 142 2135
+ 161 21199
= 21200 1
+ 8671 21197
+ 2130 21199
= 21203 20354
= 21199 1
* 5 934
* 17 896
= 21207 70
refl 21206
law 21209
subst 21208 934 2135 8730 21210
* 8671 17
spec 8764 17 8765
* 163 17
* 161 127
= 21215 578
refl 21214
law 21217
subst 21216 163 8671 14204 21218
= 1 21215
spec 14210 17 14211
subst 21220 21214 21197 21221 21218
subst 21205 21214 21212 21219 21222
subst 21205 21212 21206 21213 21223
subst 21205 21206 8687 21211 21224
refl 21202
law 21226
subst 21204 21197 8687 21225 21227
+ 1 21199
= 21200 21229
refl 21198
law 21231
subst 21230 163 8671 14204 21232
subst 21201 21202 21192 21228 21233
* 142 25
+ 161 731
= 21235 21236
* 255 8
+ 1935 845
= 21238 21239
all 21240
spec 74 127 2540
spec 21241 5 21242
spec 21237 4730 21243
subst 21191 21198 21192 21234 21244
subst 21191 21192 21166 21196 21245
refl 21188
law 21247
subst 21190 21182 21166 21246 21248
+ 1 21185
= 21186 21250
= 21184 1
* 51 4730
+ 373 21253
+ 15740 19797
= 21255 1
+ 5 21253
+ 17 19797
= 21258 25
spec 56 4730 2540
refl 21257
law 21261
subst 21259 21253 4730 21260 21262
+ 1 19797
= 21255 21264
refl 21254
law 21266
subst 21265 373 5 19811 21267
subst 21256 21257 21171 21263 21268
spec 19818 4730 19824
subst 21252 21254 21171 21269 21270
refl 21183
law 21272
subst 21251 21181 21171 21271 21273
subst 21187 21188 21175 21249 21274
spec 19918 21171 19919
subst 21174 21183 21175 21275 21276
subst 21174 21175 21168 21180 21277
* 15017 21158
* 15062 21160
= 21280 19916
= 21160 1
* 15015 5
* 15017 17
= 21284 1
+ 373 69
+ 15740 934
= 21287 1
+ 5 69
+ 17 934
= 21290 25
refl 21289
law 21292
subst 21291 69 4730 4743 21293
= 21287 20696
refl 21286
law 21296
subst 21295 373 5 19811 21297
subst 21288 21289 21171 21294 21298
= 19898 19901
spec 18617 17 18618
spec 21300 5 21301
subst 21285 21286 21171 21299 21302
= 21160 832
refl 21158
law 21305
subst 21304 183 15015 15052 21306
subst 21282 21283 21171 21303 21307
refl 21279
law 21309
subst 21281 21158 21171 21308 21310
* 1 21160
= 21161 21312
subst 21313 276 15017 19403 21164
subst 21170 21279 21172 21311 21314
subst 21170 21172 21168 21278 21315
subst 21169 21159 21168 21316 21164
+ 5 8671
* 15015 21318
+ 17 2130
* 15017 21320
= 21321 1
+ 4730 8687
+ 21318 21323
+ 2135 20766
+ 21320 21325
= 21326 1
+ 8671 21323
+ 5 21328
+ 2130 21325
+ 17 21330
= 21331 25
= 21330 1
+ 4730 21192
+ 2130 20766
+ 2135 21335
= 21336 20386
refl 21334
law 21338
subst 21337 21192 21166 21196 21339
+ 2130 20386
+ 2135 20354
= 21341 21342
+ 1444 8
+ 1444 1
+ 5 21345
= 21344 21346
all 21347
spec 34 8671 2540
spec 21348 4730 21349
spec 21343 8687 21350
subst 21333 21334 21167 21340 21351
refl 21329
law 21353
subst 21332 21328 21167 21352 21354
+ 21320 1
+ 17 20354
= 21356 21357
spec 18361 8671 18362
spec 21358 21323 21359
subst 21327 21329 21168 21355 21360
* 51 21318
* 17 21318
+ 21362 21363
* 51 21320
* 127 21320
+ 21365 21366
= 21367 1
+ 21318 21363
+ 21320 21366
= 21370 21356
= 21366 1
+ 69 20802
* 127 2130
+ 934 21374
= 21375 1
+ 4730 20802
+ 2135 21374
= 21378 20386
= 21374 1
* 4730 127
spec 4734 127 4735
* 934 142
= 21383 8727
refl 20812
law 21385
subst 21384 69 4730 4743 21386
= 1 21383
spec 4749 127 4755
subst 21388 20812 20802 21389 21386
subst 21380 20812 21381 21387 21390
subst 21380 21381 8687 21382 21391
refl 21377
law 21393
subst 21379 20802 8687 21392 21394
+ 1 21374
= 21375 21396
refl 21373
law 21398
subst 21397 69 4730 4743 21399
subst 21376 21377 21323 21395 21400
* 127 25
+ 934 1114
= 21402 21403
spec 19255 5 19256
spec 21404 8671 21405
subst 21372 21373 21323 21401 21406
refl 21369
law 21408
subst 21371 21363 21323 21407 21409
+ 1 21366
= 21367 21411
= 21365 1
+ 373 20476
* 51 2130
+ 15740 21415
= 21416 1
+ 5 20476
+ 17 21415
= 21419 25
spec 56 8671 2540
refl 21418
law 21422
subst 21420 20476 8671 21421 21423
+ 1 21415
= 21416 21425
refl 21414
law 21427
subst 21426 373 5 19811 21428
subst 21417 21418 21318 21424 21429
spec 19818 8671 19824
subst 21413 21414 21318 21430 21431
refl 21364
law 21433
subst 21412 21362 21318 21432 21434
subst 21368 21369 21324 21410 21435
spec 21300 21318 21301
subst 21322 21364 21324 21436 21437
subst 21322 21324 21168 21361 21438
* 15015 3399
* 15017 21003
= 21441 19898
= 21003 1
* 15017 5
* 15062 17
= 21445 1
+ 373 163
+ 15740 161
= 21448 1
+ 5 163
+ 17 161
= 21451 25
refl 21450
law 21453
subst 21452 163 8671 14204 21454
+ 1 161
= 21448 21456
refl 21447
law 21458
subst 21457 373 5 19811 21459
subst 21449 21450 21318 21455 21460
spec 19918 5 19919
subst 21446 21447 21318 21461 21462
= 21003 832
refl 3399
law 21465
subst 21464 276 15017 19403 21466
subst 21443 21444 21318 21463 21467
refl 21440
law 21469
subst 21442 3399 21318 21468 21470
* 1 21003
= 21155 21472
refl 21149
law 21474
subst 21473 183 15015 15052 21475
subst 21157 21440 21319 21471 21476
subst 21157 21319 21168 21439 21477
subst 21157 21168 21159 21317 21478
subst 21157 21159 15837 21165 21479
subst 21156 21149 15837 21480 21475
* 17398 1
= 21482 21029
= 1 21152
= 21152 1
* 392 276
* 21486 15837
* 479 253
* 21488 17398
* 1 17398
= 21489 21490
spec 11230 276 11231
refl 21487
law 21493
subst 21491 21486 15837 21492 21494
= 1 21489
* 21488 1
* 479 264
= 21497 21498
spec 11253 276 11254
spec 21499 15837 21500
subst 21496 21487 21150 21501 21494
subst 21485 21487 20970 21495 21502
refl 21150
law 21504
subst 21484 21150 20970 21503 21505
refl 20971
law 21507
subst 21483 20970 21150 21506 21508
subst 21154 15837 21149 21481 21509
* 21003 1
* 16398 21511
* 21155 2269
= 21512 21513
* 16444 59
* 261 3065
= 21515 21516
all 21517
* 256 17
* 21519 59
* 551 70
= 21520 21521
all 21522
all 21523
spec 1173 183 2540
spec 21524 392 21525
spec 21518 3399 21526
spec 21514 21012 21527
subst 21148 21151 20971 21510 21528
refl 21033
law 21530
subst 21147 21033 20971 21529 21531
refl 21027
law 21533
subst 21146 20971 21033 21532 21534
subst 21032 21035 21018 21144 21535
+ 21024 1
= 21025 21537
refl 21023
law 21539
subst 21538 20969 20972 2540 21540
subst 21026 21027 21018 21536 21541
+ 21005 1
* 17399 21543
+ 21024 21122
= 21544 21545
* 20993 8
+ 20994 21128
= 21547 21548
all 21549
spec 74 15838 2540
spec 21550 21013 21551
spec 21546 1 21552
subst 21021 21023 21018 21542 21553
mp 21019 21020 21554
intro 21555
mp 21011 21015 21556
intro 21557
mp 21002 2540 21558
intro 21559
gen 21560
mp 20975 20991 21561
intro 21562
dne 21563
mp 20968 2540 21564
intro 21565
gen 21566
mp 20870 20959 21567
intro 21568
dne 21569
mp 20867 2540 21570
intro 21571
gen 21572
mp 248 2540 21573
intro 21574
dne 21575
intro 21576
intro 21577
intro 21578
intro 21579
gen 21580
gen 21581
gen 21582
gen 21583
mp 1211 20857 21584
intro 21585
* 896 69
= 21587 1
* 127 83
* 127 69
* 142 21590
= 21591 1
* 127 8698
* 161 163
= 1 21594
spec 14210 70 14211
refl 1169
law 21597
subst 21595 1169 21593 21596 21598
= 21591 731
= 21590 1
* 17 163
= 1 21602
= 21602 1
= 21602 70
refl 8698
law 21606
subst 21605 70 832 9326 21607
subst 21604 20800 20668 20821 21608
subst 21603 8698 20668 21609 21607
* 17 64
= 21197 1
= 21206 59
refl 2365
law 21614
subst 21613 69 4730 4743 21615
* 832 5
spec 9685 5 9686
* 70 5
= 21214 832
refl 21619
law 21621
subst 21620 70 832 9326 21622
= 1 21214
spec 3097 5 9695
subst 21624 21619 21611 21625 21622
subst 21612 21619 21617 21623 21626
subst 21612 21617 2365 21618 21627
subst 21612 2365 20668 21616 21628
= 21590 1114
refl 83
law 21631
subst 21630 59 64 8709 21632
subst 21601 21611 20668 21629 21633
subst 21601 20668 8698 21610 21634
refl 21589
law 21636
subst 21600 83 8698 21635 21637
subst 21592 21593 1169 21599 21638
spec 19735 59 19736
subst 21588 21589 1169 21639 21640
gen 21641
gen 21642
gen 21643
gen 21644
mp 1174 21586 21645
intro 21646
* 17 20320
s 21648
= 12618 21649
imp 21650 89
all 21651
imp 21652 89
s 59
* 6 21654
= 21655 1161
spec 21651 21654 2540
s 64
* 208 21658
* 1 1
* 1 21660
s 21661
= 21659 21662
* 6 5
s 21664
* 16077 21665
= 21666 1
+ 21660 21661
+ 21660 21668
+ 21660 21669
+ 1 21670
+ 1 21671
+ 1 21672
+ 51 21673
+ 51 21674
* 208 208
* 208 21676
s 21677
* 6 6
* 6 21679
s 21680
= 1 21681
= 21681 1
+ 21674 51
+ 1159 1160
+ 1159 21685
+ 1159 21686
+ 5 21687
+ 5 21688
+ 5 21689
+ 51 21690
+ 21691 51
= 21692 1
+ 21673 51
+ 51 21694
+ 21690 51
+ 51 21696
= 21697 445
= 21696 1
+ 51 21672
+ 1 21700
spec 19854 21672 19856
+ 21672 51
+ 1 21703
+ 21689 51
+ 5 21705
= 21706 8
= 21705 1
+ 51 21671
+ 1 21709
spec 19854 21671 19856
+ 21671 51
+ 1 21712
+ 21688 51
+ 5 21714
= 21715 8
= 21714 1
+ 51 21670
+ 1 21718
spec 19854 21670 19856
+ 21670 51
+ 1 21721
+ 21687 51
+ 5 21723
= 21724 8
= 21723 1
+ 51 21669
+ 21660 21727
+ 1159 445
+ 1159 1
+ 51 21730
= 21729 21731
+ 20320 8
+ 20320 1
+ 5 21734
= 21733 21735
all 21736
spec 34 21660 2540
spec 21737 51 21738
spec 21732 21669 21739
+ 21669 51
+ 21660 21741
+ 21686 51
+ 1159 21743
= 21744 21730
= 21743 1
+ 51 21668
+ 21660 21747
spec 21732 21668 21739
+ 21668 51
+ 21660 21750
+ 21685 51
+ 1159 21752
= 21753 21730
= 21752 1
+ 51 21661
+ 21660 21756
spec 21732 21661 21739
+ 21661 51
+ 21660 21759
+ 1160 51
+ 1159 21761
= 21762 21730
+ 1160 1
+ 1 1160
= 21764 21765
spec 15 21661 2540
spec 21766 51 21767
refl 21760
law 21769
subst 21763 21759 21756 21768 21770
+ 21685 1
+ 1159 21764
= 21772 21773
+ 20320 5
+ 21775 1
= 21776 21733
all 21777
spec 23 21660 2540
spec 21778 21661 21779
spec 21774 51 21780
subst 21755 21760 21757 21771 21781
subst 21755 21757 21747 21758 21782
refl 21751
law 21784
subst 21754 21750 21747 21783 21785
+ 21686 1
+ 1159 21772
= 21787 21788
spec 21778 21668 21779
spec 21789 51 21790
subst 21746 21751 21748 21786 21791
subst 21746 21748 21727 21749 21792
refl 21742
law 21794
subst 21745 21741 21727 21793 21795
+ 21687 1
+ 1159 21787
= 21797 21798
spec 21778 21669 21779
spec 21799 51 21800
subst 21726 21742 21728 21796 21801
subst 21726 21728 21718 21740 21802
refl 21722
law 21804
subst 21725 21721 21718 21803 21805
+ 21688 1
+ 5 21797
= 21807 21808
spec 22 21670 18403
spec 21809 51 21810
subst 21717 21722 21719 21806 21811
subst 21717 21719 21709 21720 21812
refl 21713
law 21814
subst 21716 21712 21709 21813 21815
+ 21689 1
+ 5 21807
= 21817 21818
spec 22 21671 18403
spec 21819 51 21820
subst 21708 21713 21710 21816 21821
subst 21708 21710 21700 21711 21822
refl 21704
law 21824
subst 21707 21703 21700 21823 21825
+ 21690 1
+ 5 21817
= 21827 21828
spec 22 21672 18403
spec 21829 51 21830
subst 21699 21704 21701 21826 21831
subst 21699 21701 21674 21702 21832
refl 21695
law 21834
subst 21698 21694 21674 21833 21835
+ 21691 1
+ 51 21827
= 21837 21838
spec 20369 21673 20370
spec 21839 51 21840
subst 21693 21695 21675 21836 21841
s 21674
= 1 21692
+ 21674 0
s 21845
+ 21691 0
s 21847
= 21848 208
add0 21674
law 21850
refl 21846
law 21852
subst 21849 21845 21674 21851 21853
addS 21674 0
law 21855
subst 21693 21846 21843 21854 21856
refl 21684
law 21858
subst 21844 21684 21843 21857 21859
= 21681 208
= 21680 1
+ 1 21660
+ 1 21863
+ 51 21864
* 445 21865
+ 5 1159
+ 5 21867
+ 51 21868
* 18613 21869
= 21870 1
+ 1 21669
+ 21865 21872
+ 5 21686
+ 21869 21874
= 21875 1
+ 21864 21872
+ 51 21877
+ 21868 21874
+ 51 21879
= 21880 445
= 21879 1
+ 21863 21872
+ 1 21883
+ 21867 21874
+ 5 21885
= 21886 8
= 21885 1
+ 21660 21872
+ 1 21889
+ 1159 21874
+ 5 21891
= 21892 8
+ 1159 8
+ 5 21730
= 21894 21895
spec 21737 1 21738
spec 21896 21669 21897
refl 21890
law 21899
subst 21893 21889 21671 21898 21900
+ 21867 1
= 21902 21895
spec 22 21660 18403
spec 21903 21872 21904
subst 21888 21890 21672 21901 21905
refl 21884
law 21907
subst 21887 21883 21672 21906 21908
+ 21868 1
+ 5 21902
= 21910 21911
spec 22 21863 18403
spec 21912 21872 21913
subst 21882 21884 21673 21909 21914
refl 21878
law 21916
subst 21881 21877 21673 21915 21917
+ 21869 1
+ 51 21910
= 21919 21920
spec 20369 21864 20370
spec 21921 21872 21922
subst 21876 21878 21674 21918 21923
* 51 21865
* 1 21865
+ 21925 21926
* 51 21869
* 5 21869
+ 21928 21929
= 21930 1
+ 21865 21926
+ 21869 21929
= 21933 21919
= 21929 1
* 1 21864
+ 52 21936
* 5 21868
+ 18453 21938
= 21939 1
+ 1 21936
+ 5 21938
= 21942 8
= 21938 1
* 1 21863
+ 21660 21945
* 5 21867
+ 1159 21947
= 21948 21730
* 5 8
+ 1159 59
= 21950 21951
spec 73 1 18505
spec 21952 21660 21953
refl 21946
law 21955
subst 21949 21945 21668 21954 21956
spec 21952 21863 21953
subst 21944 21946 21669 21957 21958
refl 21941
law 21960
subst 21943 21936 21669 21959 21961
+ 1 21938
= 21939 21963
refl 21937
law 21965
subst 21964 52 1 18513 21966
subst 21940 21941 21872 21962 21967
spec 18520 21864 18521
subst 21935 21937 21872 21968 21969
refl 21932
law 21971
subst 21934 21926 21872 21970 21972
+ 1 21929
= 21930 21974
= 21928 1
* 51 21864
+ 20473 21977
* 51 21868
+ 20473 21979
= 21980 1
+ 51 21977
+ 51 21979
= 21983 445
= 21979 1
* 51 21863
+ 55 21986
* 51 21867
+ 373 21988
= 21989 1
+ 1 21986
+ 5 21988
= 21992 8
= 21988 1
* 51 21660
+ 55 21995
* 51 1159
+ 373 21997
= 21998 1
+ 1 21995
+ 5 21997
= 22001 8
spec 56 21660 2540
refl 22000
law 22004
subst 22002 21995 21660 22003 22005
+ 1 21997
= 21998 22007
refl 21996
law 22009
subst 22008 55 1 18978 22010
subst 21999 22000 21863 22006 22011
spec 19822 1 19823
spec 19821 21660 22013
subst 21994 21996 21863 22012 22014
refl 21991
law 22016
subst 21993 21986 21863 22015 22017
+ 1 21988
= 21989 22019
refl 21987
law 22021
subst 22020 55 1 18978 22022
subst 21990 21991 21864 22018 22023
spec 19821 21863 22013
subst 21985 21987 21864 22024 22025
refl 21982
law 22027
subst 21984 21977 21864 22026 22028
+ 1 21979
= 21980 22030
refl 21978
law 22032
subst 22031 20473 51 20488 22033
subst 21981 21982 21865 22029 22034
spec 20495 21864 20496
subst 21976 21978 21865 22035 22036
refl 21927
law 22038
subst 21975 21925 21865 22037 22039
subst 21931 21932 21873 21973 22040
spec 18617 1 18618
spec 18616 21865 22042
subst 21871 21927 21873 22041 22043
subst 21871 21873 21674 21924 22044
* 445 21676
* 18613 21679
= 22047 18614
= 21679 1
* 445 445
* 18613 18613
= 22051 1
+ 445 21863
spec 20368 21863 20925
* 1 445
+ 20493 22055
* 51 18613
* 5 18613
+ 22057 22058
= 22059 1
+ 445 22055
+ 18613 22058
= 22062 20367
= 22058 1
+ 52 21660
+ 18453 1159
+ 1 1159
= 22066 22067
refl 22065
law 22069
subst 22068 52 1 18513 22070
spec 18520 1 18521
subst 22064 22065 21863 22071 22072
refl 22061
law 22074
subst 22063 22055 21863 22073 22075
+ 1 22058
= 22059 22077
= 22057 1
+ 20473 373
= 22080 1
+ 51 55
+ 51 373
= 22083 445
refl 22082
law 22085
subst 22084 55 1 18978 22086
+ 1 373
= 22080 22088
refl 20494
law 22090
subst 22089 20473 51 20488 22091
subst 22081 22082 445 22087 22092
spec 20495 1 20496
subst 22079 20494 445 22093 22094
refl 22056
law 22096
subst 22078 20493 445 22095 22097
subst 22060 22061 22053 22076 22098
spec 18616 445 22042
subst 22052 22056 22053 22099 22100
subst 22052 22053 21865 22054 22101
* 445 208
* 18613 6
= 22104 18614
refl 22103
law 22106
subst 22105 208 445 20948 22107
* 1 6
= 21679 22109
refl 21676
law 22111
subst 22110 208 445 20948 22112
subst 22049 22103 22050 22108 22113
subst 22049 22050 21865 22102 22114
refl 22046
law 22116
subst 22048 21676 21865 22115 22117
* 1 21679
= 21680 22119
refl 21677
law 22121
subst 22120 208 445 20948 22122
subst 21862 22046 21866 22118 22123
subst 21862 21866 21674 22045 22124
refl 21678
law 22126
subst 21861 21677 21674 22125 22127
subst 21683 21843 21684 21860 22128
subst 21683 21684 21675 21842 22129
subst 21682 21678 21675 22130 22127
+ 51 445
+ 51 21863
* 22132 22133
+ 51 18613
+ 51 21867
* 22135 22136
= 22137 1
+ 1 21872
+ 51 22139
+ 22133 22140
+ 5 21874
+ 51 22142
+ 22136 22143
= 22144 1
+ 21863 22140
+ 51 22146
+ 21867 22143
+ 51 22148
= 22149 445
= 22148 1
+ 21660 22140
+ 1 22152
+ 1159 22143
+ 5 22154
= 22155 8
= 22154 1
+ 21660 22139
+ 51 22158
+ 1159 22142
+ 51 22160
= 22161 445
= 22160 1
spec 21896 21872 21897
subst 22163 21890 21672 21901 22164
refl 22159
law 22166
subst 22162 22158 21672 22165 22167
spec 21732 22139 21739
subst 22157 22159 21700 22168 22169
refl 22153
law 22171
subst 22156 22152 21700 22170 22172
spec 21903 22140 21904
subst 22151 22153 21701 22173 22174
subst 22151 21701 21674 21702 22175
refl 22147
law 22177
subst 22150 22146 21674 22176 22178
+ 22136 1
+ 51 21902
= 22180 22181
spec 20369 21863 20370
spec 22182 22140 22183
subst 22145 22147 21675 22179 22184
* 51 22133
* 445 22133
+ 22186 22187
* 51 22136
* 18613 22136
+ 22189 22190
= 22191 1
+ 22133 22187
+ 22136 22190
= 22194 22180
= 22190 1
+ 1 21668
+ 22133 22197
+ 5 21685
+ 22136 22199
= 22200 1
+ 21863 22197
+ 51 22202
+ 21867 22199
+ 51 22204
= 22205 445
= 22204 1
+ 21660 22197
+ 1 22208
+ 1159 22199
+ 5 22210
= 22211 8
spec 21896 21668 21897
refl 22209
law 22214
subst 22212 22208 21872 22213 22215
spec 21903 22197 21904
subst 22207 22209 22139 22216 22217
refl 22203
law 22219
subst 22206 22202 22139 22218 22220
spec 22182 22197 22183
subst 22201 22203 22140 22221 22222
* 1 22133
+ 22186 22224
* 5 22136
+ 22189 22226
= 22227 1
+ 22133 22224
+ 22136 22226
= 22230 22180
= 22226 1
+ 52 21945
+ 18453 21947
= 22234 1
+ 1 21945
+ 5 21947
= 22237 8
refl 22236
law 22239
subst 22238 21945 21668 21954 22240
+ 1 21947
= 22234 22242
refl 22233
law 22244
subst 22243 52 1 18513 22245
subst 22235 22236 22197 22241 22246
spec 18520 21863 18521
subst 22232 22233 22197 22247 22248
refl 22229
law 22250
subst 22231 22224 22197 22249 22251
+ 1 22226
= 22227 22253
= 22189 1
+ 20473 21986
+ 20473 21988
= 22257 1
+ 51 21986
+ 51 21988
= 22260 445
refl 22259
law 22262
subst 22261 21986 21863 22015 22263
= 22257 22019
refl 22256
law 22266
subst 22265 20473 51 20488 22267
subst 22258 22259 22133 22264 22268
spec 20495 21863 20496
subst 22255 22256 22133 22269 22270
refl 22225
law 22272
subst 22254 22186 22133 22271 22273
subst 22228 22229 22198 22252 22274
spec 18616 22133 22042
subst 22196 22225 22198 22275 22276
subst 22196 22198 22140 22223 22277
refl 22193
law 22279
subst 22195 22187 22140 22278 22280
+ 1 22190
= 22191 22282
refl 22188
law 22284
subst 22283 22186 22133 22271 22285
subst 22192 22193 22141 22281 22286
* 22135 1
+ 55 18614
= 22288 22289
spec 18617 445 18618
spec 22290 22133 22291
subst 22138 22188 22141 22287 22292
subst 22138 22141 21675 22185 22293
* 208 1
s 22295
* 22132 22296
* 22135 21665
= 22298 22288
= 21665 1
+ 21863 51
+ 21867 51
= 22302 1
+ 51 21660
+ 1 22304
spec 19854 21660 19856
+ 21660 51
+ 1 22307
+ 1159 51
+ 5 22309
= 22310 8
= 21730 22067
spec 15 21660 2540
spec 22312 51 22313
refl 22308
law 22315
subst 22311 22307 22304 22314 22316
spec 21903 51 21904
subst 22303 22308 22305 22317 22318
subst 22303 22305 22133 22306 22319
s 21863
= 1 22302
+ 21863 0
s 22323
+ 21867 0
s 22325
= 22326 208
add0 21863
law 22328
refl 22324
law 22330
subst 22327 22323 21863 22329 22331
addS 21863 0
law 22333
subst 22303 22324 22321 22332 22334
refl 22301
law 22336
subst 22322 22301 22321 22335 22337
= 21665 208
= 21664 1
* 445 1
* 18613 5
= 22342 1
+ 55 21660
+ 373 1159
= 22345 22067
refl 22344
law 22347
subst 22346 55 1 18978 22348
spec 18616 1 22042
subst 22343 22344 21863 22349 22350
= 21664 64
refl 22295
law 22353
subst 22352 208 445 20948 22354
subst 22340 22341 21863 22351 22355
refl 22296
law 22357
subst 22339 22295 21863 22356 22358
subst 22300 22321 22301 22338 22359
subst 22300 22301 22133 22320 22360
refl 22297
law 22362
subst 22299 22296 22133 22361 22363
* 1 21665
= 21666 22365
s 208
= 16077 1
+ 445 51
+ 18613 51
= 22370 1
+ 51 20929
+ 51 20903
= 22373 445
refl 22372
law 22375
subst 22374 20929 445 20931 22376
spec 20368 51 20925
subst 22371 22372 22132 22377 22378
s 445
= 1 22370
+ 445 0
s 22382
+ 18613 0
s 22384
= 22385 208
add0 445
law 22387
refl 22383
law 22389
subst 22386 22382 445 22388 22390
addS 445 0
law 22392
subst 22371 22383 22380 22391 22393
refl 22369
law 22395
subst 22381 22369 22380 22394 22396
= 16077 208
refl 22367
law 22399
subst 22398 208 445 20948 22400
subst 22368 22380 22369 22397 22401
subst 22368 22369 22132 22379 22402
* 22367 22296
refl 22404
law 22405
subst 22366 22367 22132 22403 22406
subst 21667 22297 22134 22364 22407
subst 21667 22134 21675 22294 22408
subst 21667 21675 21678 22131 22409
subst 21663 208 5 12613 22410
mp 21656 21657 22411
intro 22412
mp 21653 2540 22413
intro 22414
gen 22415
mp 211 12606 22416
intro 22417
dne 22418
intro 22419
gen 22420
mp 1167 21647 22421
intro 22422
= 8 276
imp 22424 89
all 22425
imp 22426 89
imp 22427 1144
imp 597 22428
all 22429
imp 22430 1148
imp 22431 89
imp 22432 89
imp 597 22433
imp 22434 89
imp 22435 89
all 22436
imp 22437 89
imp 1156 22438
all 22439
imp 1829 1144
imp 597 22441
all 22442
imp 22443 215
imp 22444 89
imp 22445 89
imp 597 22446
imp 22447 89
imp 22448 89
all 22449
imp 22450 89
ind 1156
= 59 183
imp 22453 89
all 22454
imp 22455 89
imp 1829 22456
imp 597 22457
all 22458
imp 117 89
imp 22459 22460
imp 22461 89
imp 22462 89
imp 449 22463
imp 22464 89
spec 22449 208 2540
mp 449 2540 20872
= 445 0
imp 22468 89
all 22469
imp 22470 89
spec 196 0 2540
spec 12567 1 12568
spec 12566 0 22473
mp 597 22474 2540
mp 1829 22475 2540
mp 22471 22472 22476
intro 22477
dne 22478
intro 22479
intro 22480
gen 22481
mp 22459 2540 22482
mp 117 22483 17769
intro 22484
mp 22462 22467 22485
intro 22486
mp 22465 22466 22487
intro 22488
mp 22451 22452 22489
= 8 253
imp 22491 89
all 22492
imp 22493 89
imp 22494 1144
imp 597 22495
all 22496
imp 1342 89
imp 22497 22498
imp 22499 89
imp 22500 89
imp 597 22501
imp 22502 89
imp 22503 89
all 22504
imp 22505 89
* 5 183
= 445 22507
imp 22508 89
all 22509
imp 22510 89
* 17 276
= 59 22512
imp 22513 89
all 22514
imp 22515 89
imp 22427 22516
imp 597 22517
all 22518
= 128 22507
imp 22520 89
all 22521
imp 22522 89
imp 22523 89
imp 22519 22524
imp 22525 89
imp 22526 89
imp 22511 22527
imp 22528 89
spec 22504 22109 2540
spec 604 1 2540
spec 603 6 22531
mp 597 22532 2540
spec 449 5 2540
mp 12562 22533 22534
mp 22511 2540 22535
= 1 183
imp 22537 89
spec 9224 183 9226
imp 1182 1226
imp 597 22540
spec 22541 1 2540
mp 597 22542 2540
spec 1127 17 9856
spec 224 183 20201
mp 22427 22545 2540
mp 22538 22546 2540
mp 293 22544 22547
mp 1140 22543 22548
mp 1144 22539 22549
mp 22516 2540 22550
intro 22551
= 64 22507
spec 22514 5 2540
= 832 22512
subst 5651 1 183 2540 5856
* 1 276
= 281 22557
spec 66 183 2540
spec 22558 5 22559
subst 22555 183 1 22556 22560
mp 22553 22554 22561
intro 22562
mp 22516 2540 22563
intro 22564
mp 22538 22552 22565
intro 22566
dne 22567
intro 22568
intro 22569
gen 22570
mp 22519 2540 22571
= 8 22507
imp 22573 89
all 22574
imp 22575 89
spec 16931 1 16932
spec 17930 22109 22577
mp 136 22578 2540
spec 1135 1 2540
spec 1134 6 22580
mp 12562 22581 22534
mp 22576 22579 22582
mp 22523 22572 22583
intro 22584
mp 22526 22536 22585
intro 22586
mp 22529 22530 22587
intro 22588
intro 22589
mp 136 2540 2540
intro 22591
intro 22592
mp 1149 2540 22593
intro 22594
dne 22595
mp 136 22590 22596
intro 22597
mp 1147 2540 2540
intro 22599
intro 22600
mp 1149 2540 22601
intro 22602
dne 22603
mp 1147 22598 22604
intro 22605
mp 1150 2540 2540
intro 22607
intro 22608
mp 1152 2540 22609
intro 22610
dne 22611
mp 1150 22606 22612
intro 22613
mp 1152 2540 17087
intro 22615
dne 22616
mp 597 22614 22617
intro 22618
mp 1153 22619 2540
mp 22506 2540 22620
intro 22621
gen 22622
mp 1155 2540 22623
intro 22624
dne 22625
intro 22626
gen 22627
mp 22440 22490 22628
gen 22629
mp 1158 22423 22630
intro 22631
+ 9239 1
= 22633 69
imp 22634 89
all 22635
imp 22636 89
= 25 9239
imp 22638 89
all 22639
imp 22640 89
= 128 19243
imp 22642 89
all 22643
imp 22644 89
+ 19243 1
= 22646 5
imp 22647 89
all 22648
imp 22649 89
imp 22650 136
imp 22645 22651
spec 17931 18453 17932
spec 22652 59 22653
= 5 18453
imp 913 136
spec 125 5 2540
spec 22656 18453 22657
= 1 9239
refl 18453
law 22660
subst 22659 18453 5 14752 22661
mp 22655 22658 22662
mp 22641 22654 22663
= 22646 163
imp 22665 89
all 22666
imp 22667 89
imp 597 22668
imp 9740 22669
= 162 906
imp 22671 89
all 22672
imp 22673 89
imp 123 22674
imp 17975 22675
all 22676
= 10284 163
imp 22678 89
all 22679
imp 22680 89
imp 123 22681
imp 12945 22682
all 22683
all 22684
spec 172 5 2540
spec 22685 5 22686
spec 22677 51 22687
spec 22670 1 22688
mp 9736 22689 9762
mp 597 22690 2540
mp 22637 22664 22691
intro 22692
gen 22693
gen 22694
mp 1136 22632 22695
intro 22696
+ 15035 1
= 22698 20903
imp 22699 89
all 22700
imp 22701 89
= 12101 18
imp 22703 89
all 22704
imp 22705 89
imp 22706 1618
all 22707
spec 181 5 2540
spec 22708 1 22709
spec 179 51 22710
= 184 20903
imp 22712 89
all 22713
imp 22714 89
= 22698 183
imp 22716 89
all 22717
imp 22718 89
+ 15037 1
= 22720 276
imp 22721 89
all 22722
imp 22723 89
= 22720 5
imp 22725 89
all 22726
imp 22727 89
imp 9871 22728
imp 22724 22729
+ 15074 1
= 22731 17
imp 22732 89
all 22733
imp 22734 89
= 22731 5
imp 22736 89
all 22737
imp 22738 89
imp 123 22739
imp 22735 22740
all 22741
spec 140 20903 2540
spec 22742 6 22743
spec 22730 20929 22744
= 20903 6
imp 20906 22728
spec 125 20903 2540
spec 22747 6 22748
refl 6
law 22750
subst 22537 6 18613 20918 22751
subst 20906 18613 6 22752 20904
mp 22746 22749 22753
mp 22719 22745 22754
= 7 20903
imp 22756 89
all 22757
imp 22758 89
= 416 183
imp 22760 89
all 22761
imp 22762 89
imp 201 9871
imp 22763 22764
spec 17176 208 17177
spec 22765 20929 22766
mp 188 22767 2540
= 208 20929
imp 20928 201
spec 125 208 2540
spec 22770 20929 22771
subst 20932 20929 445 20931 20946
subst 20928 445 20929 22773 20948
mp 22769 22772 22774
mp 22759 22768 22775
mp 22715 22755 22776
mp 22702 22711 22777
intro 22778
gen 22779
gen 22780
mp 1129 22697 22781
intro 22782
= 731 934
imp 22784 89
all 22785
imp 22786 89
* 127 64
= 22788 69
spec 22785 64 2540
* 142 4730
= 22791 1
* 1114 5
* 906 17
= 22794 832
refl 22793
law 22796
subst 22795 1114 17 2540 22797
= 1 22794
spec 4752 5 8753
subst 22799 22793 22788 22800 22797
subst 22792 22793 69 22798 22801
mp 22789 22790 22802
intro 22803
mp 22787 2540 22804
intro 22805
gen 22806
mp 1117 2540 22807
intro 22808
dne 22809
intro 22810
gen 22811
gen 22812
gen 22813
mp 1126 22783 22814
intro 22815
= 51 380
imp 22817 89
all 22818
imp 22819 89
imp 22820 89
imp 378 22821
imp 22822 89
= 51 315
imp 22824 89
all 22825
imp 22826 89
imp 22827 89
imp 313 22828
imp 22829 89
s 3090
+ 22831 1
= 22832 398
imp 22833 89
all 22834
imp 22835 89
+ 403 3090
= 51 22837
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
imp 22836 22842
imp 22843 89
imp 22830 22844
imp 391 22845
all 22846
all 22847
imp 22823 89
imp 22848 22849
imp 22850 89
imp 22851 89
imp 22823 22852
imp 22853 89
imp 22854 89
all 22855
imp 22856 89
spec 1110 51 2540
s 20473
= 372 22859
imp 22860 89
all 22861
imp 22862 89
* 1 22859
+ 22864 51
= 51 22865
imp 22866 89
all 22867
imp 22868 89
imp 22869 89
imp 22863 22870
imp 22871 89
* 183 51
s 22873
= 7 22874
imp 22875 89
all 22876
imp 22877 89
* 1 22874
+ 22879 5
= 51 22880
imp 22881 89
all 22882
imp 22883 89
imp 22884 89
imp 22878 22885
imp 22886 89
s 8671
+ 22888 1
* 396 51
s 22890
= 22889 22891
imp 22892 89
all 22893
imp 22894 89
* 1 22891
+ 22896 8671
= 51 22897
imp 22898 89
all 22899
imp 22900 89
imp 22901 89
imp 22895 22902
imp 22903 89
imp 22887 22904
imp 391 22905
all 22906
all 22907
imp 22872 89
imp 22908 22909
imp 22910 89
imp 22911 89
imp 22872 22912
imp 22913 89
spec 22855 51 2540
+ 371 0
= 22916 22859
spec 22861 0 2540
= 22916 1
+ 51 51
= 1 22859
= 22859 1
= 1 22920
= 22920 1
+ 51 0
s 22925
= 22926 208
add0 51
law 22928
refl 22926
law 22930
subst 22927 22925 51 22929 22931
addS 51 0
law 22933
subst 22924 22926 371 22932 22934
refl 22920
law 22936
subst 22923 22920 371 22935 22937
= 22859 208
refl 22859
law 22940
subst 22939 20473 51 20488 22941
subst 22922 371 22920 22938 22942
subst 22921 22859 22920 22943 22941
+ 22920 0
add0 22920
law 22946
= 22916 20934
refl 22916
law 22949
subst 22948 371 22920 22938 22950
subst 22919 22945 22920 22947 22951
subst 22919 22920 22859 22944 22952
mp 22917 22918 22953
intro 22954
mp 22863 2540 22955
* 0 22859
+ 22957 51
= 51 22958
spec 22867 0 2540
= 1 22958
= 22958 1
+ 0 51
spec 3 51 2540
= 22958 20929
= 22957 1
* 0 22920
spec 49 22920 2540
= 22957 48
refl 22957
law 22970
subst 22969 22859 22920 22943 22971
subst 22966 22967 0 22968 22972
refl 22958
law 22974
subst 22965 22957 0 22973 22975
subst 22962 22963 51 22964 22976
subst 22961 22958 51 22977 22975
mp 22959 22960 22978
intro 22979
mp 22869 22956 22980
intro 22981
mp 22872 2540 22982
mp 22908 2540 17189
mp 22872 22984 22982
intro 22985
mp 22911 22983 22986
intro 22987
mp 22914 22915 22988
intro 22989
mp 22857 22858 22990
intro 22991
gen 22992
mp 1113 22816 22993
intro 22994
imp 718 2115
imp 6279 22996
imp 6320 2493
imp 6306 22998
all 22999
imp 638 2217
imp 6349 23001
all 23002
all 23003
spec 888 142 2540
spec 23004 127 23005
spec 23000 17 23006
spec 22997 5 23007
mp 1061 23008 2540
mp 786 23009 2540
= 69 255
= 948 392
imp 23012 89
imp 933 23013
imp 23014 89
imp 23015 89
all 23016
imp 23017 89
imp 929 23018
imp 23019 89
imp 947 23020
imp 23021 89
= 10380 479
imp 23023 89
imp 905 23024
imp 23025 89
imp 23026 89
all 23027
imp 23028 89
imp 1178 23029
imp 23030 89
imp 800 23031
imp 23032 89
imp 6469 913
imp 23033 23034
= 10284 531
imp 23036 89
imp 6026 23037
imp 23038 89
imp 23039 89
all 23040
imp 23041 89
imp 6022 23042
imp 23043 89
imp 1772 23044
imp 23045 89
imp 666 206
= 10495 531
imp 23048 89
imp 6026 23049
imp 23050 89
imp 23051 89
all 23052
imp 23053 89
imp 6022 23054
imp 23055 89
imp 23047 23056
imp 23057 89
imp 23058 119
imp 23046 23059
all 23060
= 935 672
imp 23062 89
imp 933 23063
imp 23064 89
imp 23065 89
all 23066
imp 23067 89
imp 929 23068
imp 23069 89
imp 925 23070
imp 23071 89
= 948 672
imp 23073 89
imp 933 23074
imp 23075 89
imp 23076 89
all 23077
imp 23078 89
imp 929 23079
imp 23080 89
imp 947 23081
imp 23082 89
imp 23083 119
imp 23072 23084
all 23085
all 23086
spec 964 255 2540
spec 23087 17 23088
spec 23061 5 23089
spec 23035 1 23090
mp 6399 23091 2540
+ 70 0
= 23093 255
imp 23094 89
imp 929 23095
imp 23096 89
= 162 479
imp 23098 89
imp 905 23099
imp 23100 89
imp 23101 89
all 23102
imp 23103 89
imp 1178 23104
imp 23105 89
imp 10257 23106
imp 23107 89
imp 23015 23108
imp 6462 23046
all 23110
imp 6559 23072
all 23112
all 23113
spec 978 255 2540
spec 23114 17 23115
spec 23111 1 23116
spec 23109 0 23117
imp 1028 597
imp 6447 23119
imp 7399 6326
imp 23121 89
imp 23122 89
all 23123
imp 23124 89
imp 23125 6527
imp 23126 89
imp 23127 89
imp 6324 23128
imp 23129 89
imp 23130 89
imp 7385 23131
imp 23132 89
imp 23133 89
all 23134
imp 23135 89
imp 2224 23136
imp 6540 753
imp 23138 89
imp 23137 23139
imp 23140 89
imp 13625 597
imp 23141 23142
all 23143
imp 718 6603
imp 23145 89
imp 23146 89
all 23147
imp 23148 89
imp 6613 736
imp 729 23150
imp 23151 89
imp 23149 23152
imp 23153 89
imp 23154 89
imp 7147 23155
imp 23156 89
imp 23157 89
imp 665 23158
imp 23159 89
imp 23160 89
all 23161
imp 23162 89
imp 659 23163
imp 23164 755
imp 23165 89
imp 23166 639
all 23167
all 23168
spec 761 255 2540
spec 23169 142 23170
spec 23144 127 23171
spec 23120 17 23172
mp 6279 23173 2540
mp 6410 23174 2540
mp 929 2540 23175
+ 163 0
= 23177 1
= 23177 20934
refl 23093
law 23180
subst 23179 70 832 9326 23181
subst 23178 20523 832 20529 23182
subst 23178 832 70 9329 23183
subst 23178 70 255 2540 23184
mp 23094 23176 23185
intro 23186
mp 23097 23118 23187
mp 23022 23092 23188
subst 1819 5 1 23189 6361
subst 6470 1 5 23190 2540
mp 23011 2540 23191
intro 23192
gen 23193
mp 10861 23010 23194
intro 23195
dne 23196
intro 23197
intro 23198
intro 23199
gen 23200
gen 23201
gen 23202
gen 23203
gen 23204
mp 1081 22995 23205
intro 23206
mp 925 2540 12584
spec 940 1 2540
mp 974 23209 2540
intro 23210
intro 23211
mp 943 23208 23212
intro 23213
intro 23214
gen 23215
gen 23216
gen 23217
gen 23218
mp 979 23207 23219
intro 23220
mp 929 10460 9896
mp 10265 2540 2540
intro 23223
intro 23224
mp 10267 2540 23225
intro 23226
dne 23227
= 0 127
imp 23229 89
= 2 142
imp 23231 89
all 23232
imp 23233 89
spec 8450 127 8451
spec 112 127 2540
mp 23234 23235 23236
subst 206 0 127 2540 8456
mp 799 2540 23238
intro 23239
mp 23230 23237 23240
mp 1178 23228 23241
= 127 17
imp 23243 202
+ 1515 1
= 23245 392
imp 23246 89
imp 6026 23247
imp 23248 89
= 142 127
imp 23250 914
imp 23251 89
imp 23249 23252
imp 10494 23253
spec 10524 17 10582
spec 23254 1 23255
mp 10485 23256 2540
mp 10261 23257 2540
mp 23243 2540 2540
intro 23259
intro 23260
mp 23244 23258 23261
intro 23262
dne 23263
intro 23264
mp 10258 2540 2540
intro 23266
intro 23267
mp 10260 2540 23268
intro 23269
dne 23270
mp 10258 23265 23271
intro 23272
mp 905 2540 2540
intro 23274
intro 23275
mp 10260 2540 23276
intro 23277
dne 23278
mp 905 23273 23279
intro 23280
mp 10261 23281 2540
mp 23243 2540 23282
intro 23283
gen 23284
mp 10263 23242 23285
intro 23286
dne 23287
intro 23288
mp 936 23289 10640
intro 23290
mp 933 23291 10648
intro 23292
mp 939 23293 2540
mp 37 2540 23294
intro 23295
gen 23296
mp 941 23222 23297
intro 23298
dne 23299
mp 119 2540 23300
intro 23301
mp 947 2540 2540
intro 23303
intro 23304
mp 958 2540 23305
intro 23306
dne 23307
mp 664 23308 2540
subst 5651 1 0 23309 5856
mp 945 2540 13407
intro 23311
dne 23312
mp 664 23313 2540
subst 913 0 1 23310 23314
mp 119 2540 23315
intro 23316
mp 1586 23302 23317
intro 23318
dne 23319
intro 23320
intro 23321
gen 23322
gen 23323
gen 23324
gen 23325
mp 965 23221 23326
intro 23327
= 255 208
imp 23329 89
all 23330
spec 890 142 2540
imp 17173 597
imp 17983 23333
spec 12567 183 12568
spec 23334 142 23335
spec 12571 17 12572
mp 9889 23337 9891
mp 17979 23336 23338
intro 10595
intro 23340
mp 900 2540 23341
intro 23342
dne 23343
mp 895 23339 23344
mp 6022 23332 23345
= 142 17
imp 912 89
imp 23347 23348
imp 23349 89
= 254 6
imp 23351 89
all 23352
imp 23353 89
* 208 142
+ 23355 127
= 23356 392
imp 23357 89
imp 23354 23358
imp 23359 89
* 208 17
+ 23361 5
= 23362 392
imp 23363 89
imp 188 23364
imp 23365 89
imp 16826 13683
imp 16693 23367
spec 229 142 2540
spec 23368 17 23369
+ 19978 17
= 23371 479
+ 58 142
= 23373 479
imp 23374 1182
imp 23372 23375
imp 22763 23376
= 254 276
imp 23378 89
all 23379
imp 23380 89
+ 21158 127
= 23382 531
+ 12618 255
= 23384 531
imp 23385 219
imp 23383 23386
imp 23381 23387
all 23388
= 4420 253
imp 23390 89
all 23391
imp 23392 89
+ 3399 142
= 23394 672
= 282 672
imp 23396 219
imp 23395 23397
imp 23393 23398
all 23399
all 23400
= 262 801
= 265 801
imp 23403 219
imp 23402 23404
imp 260 23405
all 23406
all 23407
all 23408
= 262 1712
= 265 1712
imp 23411 219
imp 23410 23412
imp 260 23413
all 23414
all 23415
all 23416
all 23417
spec 274 392 2540
spec 23418 1 23419
spec 23409 5 23420
spec 23401 127 23421
spec 23389 17 23422
spec 23377 142 23423
mp 188 23424 2540
mp 23363 23425 2540
mp 23357 23426 2540
mp 12945 23370 23427
= 4420 183
imp 23429 89
all 23430
imp 23431 89
+ 17819 142
= 23433 479
+ 58 17
= 23435 479
imp 23436 16826
imp 23434 23437
imp 23432 23438
= 5241 276
imp 23440 89
all 23441
imp 23442 89
+ 21158 255
= 23444 531
+ 12618 127
= 23446 531
imp 23447 219
imp 23445 23448
imp 23443 23449
all 23450
= 6042 253
imp 23452 89
all 23453
imp 23454 89
+ 3399 392
= 23456 672
imp 23457 23397
imp 23455 23458
all 23459
all 23460
spec 23409 127 23420
spec 23461 5 23462
spec 23451 142 23463
spec 23439 17 23464
mp 23354 23465 2540
mp 23357 23466 2540
mp 23363 23467 2540
mp 13132 23428 23468
mp 23347 2540 23469
+ 23355 5
= 23356 23471
= 11217 42
imp 23473 23347
= 11335 13
imp 23475 10518
all 23476
spec 46 127 2540
spec 23477 5 23478
spec 23474 23355 23479
= 23433 1
= 23371 23435
subst 6229 142 17 23469 17800
refl 23362
law 23484
subst 23482 17 142 23483 23485
= 1 23371
subst 23487 23362 392 2540 23485
subst 5648 23362 23471 23486 23488
subst 23481 392 23471 23489 2540
mp 23472 23480 23490
mp 912 23470 23491
intro 23492
intro 23493
mp 23363 2540 2540
intro 23495
intro 23496
mp 23365 2540 23497
intro 23498
dne 23499
mp 23363 23494 23500
intro 23501
mp 188 2540 2540
intro 23503
intro 23504
mp 23365 2540 23505
intro 23506
dne 23507
mp 188 23502 23508
intro 23509
+ 578 17
= 23511 479
imp 23512 89
imp 9871 23513
imp 23514 89
subst 23515 255 208 2540 2540
mp 23366 23510 23516
intro 23517
mp 23357 2540 2540
intro 23519
intro 23520
mp 23359 2540 23521
intro 23522
dne 23523
mp 23357 23518 23524
intro 23525
mp 23354 2540 2540
intro 23527
intro 23528
mp 23359 2540 23529
intro 23530
dne 23531
mp 23354 23526 23532
intro 23533
= 4420 5
imp 23535 89
all 23536
imp 23537 89
+ 3104 142
= 23539 479
imp 23540 89
imp 23538 23541
imp 23542 89
subst 23543 255 208 2540 2540
mp 23360 23534 23544
mp 23350 2540 23545
intro 23546
gen 23547
mp 23331 23346 23548
intro 23549
dne 23550
intro 23551
intro 23552
gen 23553
gen 23554
gen 23555
gen 23556
gen 23557
gen 23558
mp 924 23328 23559
intro 23560
spec 213 1 2540
mp 207 23562 10748
intro 23563
gen 23564
mp 891 23561 23565
intro 23566
imp 391 495
all 23568
all 23569
imp 23570 429
imp 23571 89
imp 23572 89
imp 387 23573
imp 23574 89
imp 23575 89
all 23576
imp 23577 89
imp 23578 89
all 23579
imp 23580 89
imp 14654 441
spec 443 17 2540
spec 23582 1 23583
imp 1294 547
all 23585
all 23586
= 254 3400
imp 23588 89
all 23589
imp 23590 89
+ 3405 142
= 17 23592
imp 23593 89
all 23594
imp 23595 89
imp 23596 89
imp 23591 23597
imp 23598 89
imp 23599 89
imp 23587 23600
imp 23601 89
imp 23602 89
imp 387 23603
imp 23604 89
imp 23605 89
all 23606
imp 23607 89
imp 23608 89
all 23609
imp 23610 89
mp 754 2540 2540
intro 23612
intro 23613
mp 756 2540 23614
intro 23615
dne 23616
mp 752 23617 2540
subst 23611 5 0 23618 2540
mp 23581 23584 23619
subst 5651 1 51 23620 5856
spec 97 127 2540
subst 983 51 1 23621 23622
mp 651 2540 23623
intro 23624
mp 751 2540 2540
intro 23626
intro 23627
mp 756 2540 23628
intro 23629
dne 23630
mp 659 23631 2540
spec 10860 1 2540
imp 1028 2263
imp 23634 89
imp 23635 89
all 23636
imp 23637 89
imp 1036 850
imp 843 23639
imp 23640 89
imp 23638 23641
imp 23642 89
imp 23643 89
imp 993 23644
imp 23645 89
imp 23646 89
imp 991 23647
imp 23648 89
imp 718 719
imp 23649 23650
imp 6251 7631
imp 23652 89
imp 23653 89
all 23654
imp 23655 89
imp 11981 89
imp 6259 23657
imp 1753 23658
imp 23659 89
imp 23656 23660
imp 23661 89
imp 23662 89
imp 6237 23663
imp 23664 89
imp 23665 89
imp 6236 23666
imp 23667 89
imp 1028 1029
imp 23668 23669
all 23670
= 832 531
imp 23672 89
imp 2300 23673
imp 23674 89
imp 23675 89
all 23676
imp 23677 89
imp 2547 2274
imp 2213 23679
imp 23680 89
imp 23678 23681
imp 23682 89
imp 23683 89
imp 6282 23684
imp 23685 89
imp 23686 89
imp 2286 23687
imp 23688 89
imp 1786 6252
imp 23689 23690
all 23691
all 23692
imp 7399 834
imp 23694 89
imp 23695 89
all 23696
imp 23697 89
imp 844 7641
imp 6519 23699
imp 23700 89
imp 23698 23701
imp 23702 89
imp 23703 89
imp 800 23704
imp 23705 89
imp 23706 89
imp 7385 23707
imp 23708 89
imp 2460 876
imp 23709 23710
all 23711
all 23712
all 23713
spec 882 127 2540
spec 23714 142 23715
spec 23693 17 23716
spec 23671 1 23717
spec 23651 5 23718
mp 747 23719 2540
mp 786 23720 2540
mp 648 23633 23721
intro 23722
mp 10862 2540 23723
intro 23724
gen 23725
mp 749 23632 23726
intro 23727
dne 23728
mp 651 2540 23729
intro 23730
mp 752 23625 23731
intro 23732
dne 23733
intro 23734
intro 23735
gen 23736
gen 23737
gen 23738
gen 23739
mp 889 23567 23740
intro 23741
imp 820 1566
imp 23743 89
imp 23744 89
imp 387 23745
imp 23746 89
imp 23747 89
all 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 1731 5732
imp 23754 89
imp 23755 89
imp 387 23756
imp 23757 89
imp 23758 89
all 23759
imp 23760 89
imp 23761 89
all 23762
imp 23763 89
imp 1742 119
imp 23764 23765
imp 12747 5331
imp 23767 89
imp 23768 89
imp 387 23769
imp 23770 89
imp 23771 89
all 23772
imp 23773 89
imp 23774 89
all 23775
imp 23776 89
imp 12758 119
imp 23777 23778
all 23779
imp 6854 775
imp 23781 89
imp 23782 89
imp 387 23783
imp 23784 89
imp 23785 89
all 23786
imp 23787 89
imp 23788 89
all 23789
imp 23790 89
imp 6865 119
imp 23791 23792
all 23793
all 23794
spec 791 255 2540
spec 23795 127 23796
spec 23780 1 23797
spec 23766 5 23798
mp 831 23799 2540
mp 23753 23800 2540
subst 1743 1 5 23801 2540
intro 23802
mp 833 2540 2540
intro 23804
intro 23805
mp 835 2540 23806
intro 23807
dne 23808
mp 833 23803 23809
intro 23810
mp 831 2540 2540
intro 23812
intro 23813
mp 835 2540 23814
intro 23815
dne 23816
mp 831 23811 23817
intro 23818
mp 836 23819 2540
mp 13652 2540 23820
intro 23821
gen 23822
mp 838 2540 23823
intro 23824
dne 23825
intro 23826
mp 852 2540 2540
intro 23828
intro 23829
mp 854 2540 23830
intro 23831
dne 23832
mp 852 23827 23833
intro 23834
mp 839 2540 2540
intro 23836
intro 23837
mp 854 2540 23838
intro 23839
dne 23840
mp 839 23835 23841
intro 23842
mp 855 2540 2540
intro 23844
intro 23845
mp 857 2540 23846
intro 23847
dne 23848
mp 855 23843 23849
intro 23850
mp 800 2540 2540
intro 23852
intro 23853
mp 857 2540 23854
intro 23855
dne 23856
mp 800 23851 23857
intro 23858
mp 858 2540 2540
intro 23860
intro 23861
mp 860 2540 23862
intro 23863
dne 23864
mp 858 23859 23865
intro 23866
mp 798 2540 2540
intro 23868
intro 23869
mp 860 2540 23870
intro 23871
dne 23872
mp 798 23867 23873
intro 23874
mp 861 23875 2540
intro 23876
intro 23877
gen 23878
gen 23879
gen 23880
gen 23881
gen 23882
mp 883 23742 23883
intro 23884
= 254 14811
imp 23886 89
all 23887
imp 23888 89
+ 14816 142
= 17 23890
imp 23891 89
all 23892
imp 23893 89
imp 23894 89
imp 23889 23895
imp 23896 89
imp 23897 89
imp 15379 23898
imp 23899 89
imp 23900 89
imp 387 23901
imp 23902 89
imp 23903 89
all 23904
imp 23905 89
imp 23906 89
all 23907
imp 23908 89
imp 15390 119
imp 23909 23910
all 23911
all 23912
imp 790 23913
all 23914
= 254 374
imp 23916 89
all 23917
imp 23918 89
+ 379 142
= 17 23920
imp 23921 89
all 23922
imp 23923 89
imp 23924 89
imp 23919 23925
imp 23926 89
imp 23927 89
imp 23570 23928
imp 23929 89
imp 23930 89
imp 387 23931
imp 23932 89
imp 23933 89
all 23934
imp 23935 89
imp 23936 89
all 23937
imp 23938 89
imp 23581 119
imp 23939 23940
all 23941
all 23942
ind 790
mp 23581 23584 2540
subst 5651 1 51 23945 5856
spec 23582 5 23583
mp 23939 23947 2540
subst 913 51 1 23946 23948
intro 23949
intro 23950
gen 23951
gen 23952
mp 23943 23944 23953
= 17 8727
imp 23955 89
imp 718 23956
imp 23957 89
imp 23958 89
all 23959
= 416 13733
imp 23961 89
all 23962
imp 23963 89
+ 13738 127
= 17 23965
imp 23966 89
all 23967
imp 23968 89
imp 23969 89
imp 23964 23970
imp 23971 89
imp 23972 89
imp 15496 23973
imp 23974 89
imp 23975 89
imp 387 23976
imp 23977 89
imp 23978 89
all 23979
imp 23980 89
imp 23981 89
all 23982
imp 23983 89
imp 1028 14797
imp 23985 89
imp 23986 89
all 23987
imp 23988 89
imp 23984 23989
imp 478 817
all 23991
all 23992
imp 23993 515
imp 23994 89
imp 23995 89
imp 387 23996
imp 23997 89
imp 23998 89
all 23999
imp 24000 89
imp 24001 89
all 24002
imp 24003 89
imp 1786 14838
imp 24005 89
imp 24006 89
all 24007
imp 24008 89
imp 24004 24009
all 24010
spec 588 127 2540
spec 24011 17 24012
spec 23990 5 24013
mp 23909 24014 2540
= 17 3104
imp 24016 89
imp 1028 24017
imp 24018 89
imp 24019 89
all 24020
= 254 13733
imp 24022 89
all 24023
imp 24024 89
+ 13738 142
= 17 24026
imp 24027 89
all 24028
imp 24029 89
imp 24030 89
imp 24025 24031
imp 24032 89
imp 24033 89
imp 15496 24034
imp 24035 89
imp 24036 89
imp 387 24037
imp 24038 89
imp 24039 89
all 24040
imp 24041 89
imp 24042 89
all 24043
imp 24044 89
imp 15559 89
imp 15601 24046
imp 24047 89
imp 24048 89
imp 387 24049
imp 24050 89
imp 24051 89
all 24052
imp 24053 89
imp 24054 89
all 24055
imp 24056 89
imp 6251 14838
imp 24058 89
imp 24059 89
all 24060
imp 24061 89
imp 24057 24062
spec 14867 127 14868
spec 24063 5 24064
mp 24045 24065 2540
= 4777 1
mp 24016 2540 2540
intro 24068
intro 24069
mp 24018 2540 24070
intro 24071
dne 24072
subst 653 17 3104 24073 12084
= 4777 4769
imp 1000 5732
imp 24076 89
imp 24077 89
imp 387 24078
imp 24079 89
imp 24080 89
all 24081
imp 24082 89
imp 24083 89
all 24084
imp 24085 89
= 4420 3438
imp 24087 89
all 24088
imp 24089 89
+ 3443 255
= 17 24091
imp 24092 89
all 24093
imp 24094 89
imp 24095 89
imp 24090 24096
imp 24097 89
imp 24098 89
imp 6240 24099
imp 24100 89
imp 24101 89
imp 387 24102
imp 24103 89
imp 24104 89
all 24105
imp 24106 89
imp 24107 89
all 24108
imp 24109 89
imp 6251 913
imp 24110 24111
imp 6415 14351
imp 24113 89
imp 24114 89
imp 387 24115
imp 24116 89
imp 24117 89
all 24118
imp 24119 89
imp 24120 89
all 24121
imp 24122 89
imp 6426 119
imp 24123 24124
all 24125
spec 24126 5 2540
spec 24112 1 24127
= 127 1082
imp 24129 89
imp 24086 24130
mp 24086 2540 2540
intro 24132
intro 24133
mp 24131 2540 24134
intro 24135
dne 24136
mp 24086 24128 24137
mp 1028 2540 2540
intro 24139
intro 24140
mp 24018 2540 24141
intro 24142
dne 24143
mp 1028 24138 24144
refl 1082
law 24146
subst 24075 5 1 24145 24147
subst 24067 3104 17 24074 24148
mp 24129 2540 2540
intro 24150
intro 24151
mp 24131 2540 24152
intro 24153
dne 24154
subst 12212 1082 17 24149 24155
mp 23243 2540 24156
intro 24157
gen 24158
mp 24021 24066 24159
intro 24160
dne 24161
mp 37 2540 24162
intro 24163
gen 24164
mp 23960 24015 24165
intro 24166
dne 24167
intro 24168
intro 24169
gen 24170
gen 24171
intro 24172
gen 24173
mp 23915 23954 24174
gen 24175
mp 792 23885 24176
intro 24177
spec 449 0 2540
subst 597 51 1 23621 24179
mp 597 2540 24180
intro 24181
imp 577 597
imp 1506 597
all 24184
spec 642 17 2540
= 445 371
imp 24187 89
all 24188
imp 24189 89
imp 8404 597
imp 24190 24191
spec 12567 371 12568
spec 24192 17 24193
spec 117 51 2540
mp 24190 24194 24195
mp 647 2540 2540
intro 24197
intro 24198
mp 658 2540 24199
intro 24200
dne 24201
mp 647 24196 24202
mp 929 24186 24203
spec 24185 5 24204
spec 24183 1 24205
mp 638 24206 2540
mp 597 2540 24207
intro 24208
mp 752 24182 24209
intro 24210
dne 24211
intro 24212
intro 24213
gen 24214
gen 24215
gen 24216
gen 24217
mp 762 24178 24218
intro 24219
imp 526 597
all 24221
imp 640 24222
all 24223
imp 440 597
all 24225
ind 640
imp 23581 441
spec 443 5 2540
spec 24228 1 24229
mp 440 24230 2540
subst 5651 1 51 24231 5856
spec 107 51 2540
subst 597 51 1 24232 24233
intro 24234
gen 24235
mp 24226 24227 24236
= 5 8727
imp 24238 89
imp 718 24239
imp 24240 89
imp 24241 89
all 24242
imp 24243 89
imp 15390 24244
imp 14801 89
imp 14599 24246
all 24247
spec 588 17 2540
spec 24248 5 24249
spec 24245 1 24250
mp 526 24251 2540
mp 579 2540 2540
intro 24253
intro 24254
mp 581 2540 24255
intro 24256
dne 24257
subst 1819 5 578 24258 6361
spec 603 127 22531
spec 6280 1 2540
mp 577 2540 2540
intro 24262
intro 24263
mp 581 2540 24264
intro 24265
dne 24266
mp 577 24261 24267
mp 597 24260 24268
mp 1178 24269 2540
subst 597 578 5 24259 24270
mp 593 2540 24271
intro 24272
gen 24273
mp 584 24252 24274
intro 24275
dne 24276
intro 24277
gen 24278
intro 24279
gen 24280
mp 24224 24237 24281
intro 24282
gen 24283
mp 643 24220 24284
intro 24285
+ 20473 1
= 24287 69
imp 24288 89
all 24289
imp 24290 89
= 445 20473
imp 24292 89
all 24293
imp 24294 89
= 24287 5
imp 24296 89
all 24297
imp 24298 89
imp 24299 597
imp 24295 24300
spec 12567 20473 12568
spec 24301 59 24302
= 51 20473
= 51 1
imp 24305 597
spec 125 51 2540
spec 24306 20473 24307
= 1 20473
refl 20473
law 24310
subst 24309 20473 51 20488 24311
mp 24304 24308 24312
mp 24295 24303 24313
= 24287 163
imp 24315 89
all 24316
imp 24317 89
imp 597 24318
imp 929 24319
= 17994 906
imp 24321 89
all 24322
imp 24323 89
imp 123 24324
imp 1178 24325
all 24326
spec 18009 5 18010
spec 24327 51 24328
spec 24320 1 24329
mp 593 24330 2540
mp 597 24331 2540
mp 24291 24314 24332
intro 24333
intro 24334
gen 24335
gen 24336
mp 605 24286 24337
intro 24338
imp 23960 89
= 127 3104
imp 24341 89
imp 1028 24342
imp 24343 89
imp 24344 89
all 24345
imp 24346 89
s 21519
= 7 24348
imp 24349 89
all 24350
imp 24351 89
* 1 24348
+ 24353 5
= 127 24354
imp 24355 89
all 24356
imp 24357 89
imp 24358 89
imp 24352 24359
imp 24360 89
imp 24361 89
all 24362
imp 15672 89
all 24364
imp 24365 89
all 24366
spec 472 5 2540
spec 24367 1 24368
spec 470 127 24369
= 142 4769
imp 24371 89
imp 6251 24372
imp 24373 89
imp 24374 89
all 24375
imp 24376 89
spec 24375 1 2540
= 142 380
imp 24379 89
all 24380
imp 24381 89
imp 24382 89
imp 378 24383
imp 24384 89
= 392 315
imp 24386 89
all 24387
imp 24388 89
imp 24389 89
imp 313 24390
imp 24391 89
= 392 680
imp 24393 89
all 24394
imp 24395 89
imp 24396 89
imp 679 24397
imp 24398 89
imp 24392 24399
imp 671 24400
all 24401
all 24402
= 184 693
imp 24404 89
all 24405
imp 24406 89
+ 698 17
= 142 24408
imp 24409 89
all 24410
imp 24411 89
imp 24412 89
imp 24407 24413
imp 24414 89
imp 24415 89
imp 24403 24416
imp 24417 89
imp 24418 89
imp 24385 24419
imp 24420 89
imp 24421 89
all 24422
imp 24423 89
spec 1026 17 2540
= 372 15741
imp 24426 89
all 24427
imp 24428 89
+ 15746 51
= 127 24430
imp 24431 89
all 24432
imp 24433 89
imp 24434 89
imp 24429 24435
imp 24436 89
* 396 142
s 24438
= 534 24439
imp 24440 89
all 24441
imp 24442 89
* 1 24439
+ 24444 532
= 255 24445
imp 24446 89
all 24447
imp 24448 89
imp 24449 89
imp 24443 24450
imp 24451 89
imp 1433 24452
imp 530 24453
all 24454
all 24455
imp 24456 24362
imp 24457 89
imp 24458 89
imp 24437 24459
imp 24460 89
spec 24422 5 2540
mp 24437 2540 2540
= 416 3436
imp 24464 89
all 24465
imp 24466 89
* 15785 255
s 24468
= 675 24469
imp 24470 89
all 24471
imp 24472 89
* 1 24469
+ 24474 673
= 392 24475
imp 24476 89
all 24477
imp 24478 89
imp 24479 89
imp 24473 24480
imp 24481 89
imp 16483 24482
imp 24467 24483
* 396 392
s 24485
= 804 24486
imp 24487 89
all 24488
imp 24489 89
* 1 24486
+ 24491 802
= 479 24492
imp 24493 89
all 24494
imp 24495 89
imp 24496 89
imp 24490 24497
imp 24498 89
imp 1309 24499
imp 13770 24500
all 24501
spec 24502 5 2540
spec 24484 1 24503
= 2225 1001
imp 24505 89
all 24506
imp 24507 89
imp 16718 9871
imp 10528 24509
spec 17176 392 17177
spec 24510 474 24511
mp 530 24512 2540
spec 117 392 2540
mp 24508 24513 24514
mp 14805 24504 24515
mp 1433 24516 2540
intro 24517
intro 24518
gen 24519
gen 24520
mp 24456 2540 24521
mp 24361 24522 2540
intro 24523
mp 24458 24463 24524
intro 24525
mp 24461 24462 24526
intro 24527
mp 24424 24425 24528
intro 24529
mp 1028 2540 24530
* 14809 17
s 24532
= 395 24533
imp 24534 89
all 24535
imp 24536 89
* 1 24533
+ 24538 393
= 127 24539
imp 24540 89
all 24541
imp 24542 89
imp 24543 89
imp 24537 24544
imp 24545 89
= 254 24533
imp 24547 89
all 24548
imp 24549 89
+ 24538 142
= 127 24551
imp 24552 89
all 24553
imp 24554 89
imp 24555 89
imp 24550 24556
imp 24557 89
* 13731 127
s 24559
= 4420 24560
imp 24561 89
all 24562
imp 24563 89
* 1 24560
+ 24565 255
= 142 24566
imp 24567 89
all 24568
imp 24569 89
imp 24570 89
imp 24564 24571
imp 24572 89
= 7 24560
imp 24574 89
all 24575
imp 24576 89
+ 24565 5
= 142 24578
imp 24579 89
all 24580
imp 24581 89
imp 24582 89
imp 24577 24583
imp 24584 89
imp 24585 12212
imp 24573 24586
* 13777 142
s 24588
= 184 24589
imp 24590 89
all 24591
imp 24592 89
* 1 24589
+ 24594 17
= 255 24595
imp 24596 89
all 24597
imp 24598 89
imp 24599 89
imp 24593 24600
imp 24601 89
= 7 24589
imp 24603 89
all 24604
imp 24605 89
+ 24594 5
= 255 24607
imp 24608 89
all 24609
imp 24610 89
imp 24611 89
imp 24606 24612
imp 24613 89
imp 24614 119
imp 24602 24615
all 24616
imp 16483 119
imp 16471 24618
all 24619
all 24620
= 479 344
imp 24622 89
all 24623
imp 24624 89
imp 24625 89
imp 342 24626
imp 24627 89
= 479 356
imp 24629 89
all 24630
imp 24631 89
imp 24632 89
imp 355 24633
imp 24634 89
imp 24635 119
imp 24628 24636
all 24637
all 24638
all 24639
spec 369 17 2540
spec 24640 5 24641
spec 24621 253 24642
spec 24617 127 24643
spec 24587 3104 24644
mp 24558 24645 2540
= 4420 256
imp 24647 89
all 24648
imp 24649 89
= 5241 474
imp 24651 89
all 24652
imp 24653 89
* 474 127
s 24655
= 7 24656
imp 24657 89
all 24658
imp 24659 89
* 1 24656
+ 24661 5
= 142 24662
imp 24663 89
all 24664
imp 24665 89
imp 24666 89
imp 24660 24667
imp 24668 89
= 482 24560
imp 24670 89
all 24671
imp 24672 89
+ 24565 480
= 142 24674
imp 24675 89
all 24676
imp 24677 89
imp 24678 89
imp 24673 24679
imp 24680 89
imp 24669 24681
imp 24654 24682
imp 14805 24453
all 24684
spec 24685 142 2540
spec 24683 1 24686
spec 107 253 2540
mp 24650 24687 24688
mp 24361 24689 2540
mp 24546 24646 24690
mp 24341 24531 24691
intro 24692
mp 24344 24378 24693
intro 24694
mp 24377 2540 24695
intro 24696
gen 24697
mp 24363 24370 24698
intro 24699
dne 24700
intro 24701
mp 514 2540 2540
intro 24703
intro 24704
mp 516 2540 24705
intro 24706
dne 24707
mp 514 24702 24708
intro 24709
mp 498 2540 2540
intro 24711
intro 24712
mp 516 2540 24713
intro 24714
dne 24715
mp 498 24710 24716
intro 24717
mp 517 2540 2540
intro 24719
intro 24720
mp 519 2540 24721
intro 24722
dne 24723
mp 517 24718 24724
intro 24725
mp 519 2540 16373
intro 24727
dne 24728
mp 387 24726 24729
intro 24730
mp 520 24731 2540
mp 24347 2540 24732
intro 24733
gen 24734
mp 522 2540 24735
intro 24736
dne 24737
mp 24340 2540 24738
intro 24739
gen 24740
mp 525 2540 24741
intro 24742
dne 24743
intro 24744
gen 24745
gen 24746
gen 24747
mp 589 24339 24748
intro 24749
imp 331 89
all 24751
+ 1261 5
= 24753 17
imp 24754 89
all 24755
imp 24756 89
imp 24757 89
imp 355 24758
imp 24759 89
imp 24760 89
all 24761
imp 24762 89
* 208 5
spec 461 24764 2540
spec 24763 17 24765
imp 363 89
all 24767
imp 24768 89
spec 24767 1 2540
= 24753 255
imp 24771 89
all 24772
imp 24773 89
imp 24774 89
imp 355 24775
imp 24776 89
imp 24777 363
* 1191 1
+ 24779 5
= 24780 392
imp 24781 89
all 24782
imp 24783 89
imp 24784 89
imp 15526 24785
imp 24786 89
imp 24787 15535
all 24788
= 324 479
imp 24790 89
all 24791
imp 24792 89
imp 24793 89
imp 313 24794
imp 24795 89
= 479 315
imp 24797 89
all 24798
imp 24799 89
imp 24800 89
imp 313 24801
imp 24802 89
imp 24796 24803
all 24804
all 24805
spec 466 127 2540
spec 24806 17 24807
spec 24789 5 24808
spec 24778 1 24809
mp 331 24810 2540
mp 322 24770 24811
intro 24812
mp 24769 2540 24813
intro 24814
gen 24815
mp 24752 24766 24816
intro 24817
dne 24818
gen 24819
gen 24820
gen 24821
mp 473 24750 24822
intro 24823
mp 313 2540 2540
intro 24825
intro 24826
mp 330 2540 24827
intro 24828
dne 24829
mp 313 2540 24830
mp 328 2540 2540
intro 24832
intro 24833
mp 330 2540 24834
intro 24835
dne 24836
spec 346 1 2540
+ 17877 17
= 24839 42
= 1261 343
spec 66 309 2540
spec 24841 1 24842
refl 324
law 24844
subst 24840 323 314 24843 24845
= 1 24839
subst 24847 324 142 2540 24845
subst 13683 324 315 24846 24848
mp 316 24838 24849
intro 24850
mp 348 2540 24851
intro 24852
gen 24853
mp 327 24837 24854
intro 24855
dne 24856
mp 319 24831 24857
intro 24858
intro 24859
gen 24860
gen 24861
gen 24862
gen 24863
mp 467 24824 24864
intro 24865
= 294 183
imp 24867 89
all 24868
imp 24869 89
imp 24870 89
imp 293 24871
imp 24872 89
imp 24873 89
all 24874
imp 24875 89
imp 460 24876
all 24877
= 12619 0
imp 24879 89
all 24880
imp 24881 89
imp 24882 89
imp 12617 24883
imp 24884 89
imp 24885 89
all 24886
imp 24887 89
ind 460
+ 58 0
= 24890 0
imp 24891 89
all 24892
imp 24893 89
imp 24894 89
imp 449 24895
imp 24896 89
spec 24886 0 2540
* 208 0
+ 24899 0
= 24900 0
spec 24892 0 2540
* 6 0
+ 24903 0
= 24904 1
mul0 208
law 24906
add0 24899
law 24908
subst 24905 24899 0 24907 24909
mp 24901 24902 24910
intro 24911
mp 24894 22467 24912
intro 24913
mp 24897 24898 24914
intro 24915
mp 24888 24889 24916
+ 264 5
= 24918 276
imp 24919 89
all 24920
imp 24921 89
imp 24922 89
imp 9855 24923
imp 24924 89
imp 24925 89
all 24926
imp 24927 89
mp 454 2540 2540
intro 24929
intro 24930
mp 456 2540 24931
intro 24932
dne 24933
+ 21076 5
= 24935 253
imp 24936 89
all 24937
imp 24938 89
imp 24939 89
imp 12645 24940
imp 24941 89
imp 24942 89
all 24943
imp 24944 89
= 6 276
imp 24946 89
= 15780 253
imp 24948 89
all 24949
imp 24950 89
+ 264 183
= 24952 276
imp 24953 89
all 24954
imp 24955 89
imp 24956 89
imp 24951 24957
imp 24958 89
spec 24943 6 2540
imp 20902 89
= 15786 5
imp 24962 89
all 24963
imp 24964 89
imp 24961 24965
imp 9871 24966
spec 225 6 2540
spec 24967 276 24968
mp 17121 24969 2540
mp 24947 24970 2540
mp 24951 2540 24971
+ 281 6
= 24973 183
spec 24954 1 2540
+ 261 183
= 24976 1
s 294
+ 261 17
s 24979
= 24980 208
refl 24978
law 24982
subst 24981 294 17 2540 24983
addS 281 5
law 24985
subst 24977 24978 183 24984 24986
mp 24974 24975 24987
intro 24988
mp 24956 24972 24989
intro 24990
mp 24959 24960 24991
intro 24992
mp 24945 2540 24993
intro 24994
+ 264 0
= 24996 276
imp 24997 89
all 24998
imp 24999 89
imp 25000 89
imp 17983 25001
imp 25002 89
spec 24943 0 2540
spec 449 127 2540
mp 17983 2540 25005
* 276 208
+ 25007 0
= 25008 183
spec 24998 208 2540
* 253 6
+ 25011 0
= 25012 1
+ 281 276
+ 261 253
= 25015 1
+ 64 1
+ 64 183
= 25017 25018
= 1 253
subst 22537 6 276 2540 22751
refl 276
law 25022
subst 25020 276 6 25021 25023
+ 58 6
refl 25025
law 25026
subst 25019 6 276 25024 25027
subst 25016 24973 183 24987 25028
mulS 276 1
law 25030
add0 25007
law 25032
subst 25013 25007 25014 25031 25033
subst 25013 25014 183 25029 25034
mp 25009 25010 25035
intro 25036
mp 25000 25006 25037
intro 25038
mp 25003 25004 25039
intro 25040
mp 24945 2540 25041
intro 25042
mp 24947 24995 25043
intro 25044
dne 25045
mp 24945 2540 25046
intro 25047
gen 25048
mp 453 24934 25049
intro 25050
dne 25051
intro 25052
mp 293 2540 2540
intro 25054
intro 25055
mp 456 2540 25056
intro 25057
dne 25058
mp 293 25053 25059
mp 24928 2540 25060
intro 25061
gen 25062
mp 459 2540 25063
intro 25064
dne 25065
intro 25066
gen 25067
mp 24878 24917 25068
gen 25069
mp 462 24866 25070
intro 25071
gen 12574
mp 450 25072 25073
intro 25074
= 5 51
= 17 51
= 254 15741
imp 25078 89
all 25079
imp 25080 89
+ 15746 142
= 127 25082
imp 25083 89
all 25084
imp 25085 89
imp 25086 89
imp 25081 25087
imp 25088 89
imp 15754 6738
imp 25089 25090
= 184 15703
imp 25092 89
all 25093
imp 25094 89
+ 15708 17
= 142 25096
imp 25097 89
all 25098
imp 25099 89
imp 25100 89
imp 25095 25101
imp 25102 89
= 7 15703
imp 25104 89
all 25105
imp 25106 89
+ 15708 5
= 142 25108
imp 25109 89
all 25110
imp 25111 89
imp 25112 89
imp 25107 25113
imp 25114 89
imp 25115 119
imp 25103 25116
all 25117
= 392 344
imp 25119 89
all 25120
imp 25121 89
imp 25122 89
imp 342 25123
imp 25124 89
= 392 356
imp 25126 89
all 25127
imp 25128 89
imp 25129 89
imp 355 25130
imp 25131 89
imp 25132 119
imp 25125 25133
all 25134
all 25135
all 25136
spec 369 5 2540
spec 25137 1 25138
spec 367 0 25139
spec 25118 17 25140
spec 25091 51 25141
mp 428 25142 2540
mp 387 25143 2540
intro 25144
mp 428 2540 2540
intro 25146
intro 25147
mp 430 2540 25148
intro 25149
dne 25150
mp 428 25145 25151
intro 25152
mp 415 2540 2540
intro 25154
intro 25155
mp 430 2540 25156
intro 25157
dne 25158
mp 415 25153 25159
intro 25160
mp 431 2540 2540
intro 25162
intro 25163
mp 433 2540 25164
intro 25165
dne 25166
mp 431 25161 25167
intro 25168
mp 433 2540 16373
intro 25170
dne 25171
mp 387 25169 25172
intro 25173
mp 434 25174 2540
mp 25077 2540 25175
intro 25176
gen 25177
mp 436 2540 25178
intro 25179
dne 25180
mp 25076 2540 25181
intro 25182
gen 25183
mp 439 2540 25184
intro 25185
dne 25186
intro 25187
gen 25188
gen 25189
mp 444 25075 25190
intro 25191
+ 1261 17
= 25193 255
imp 25194 89
all 25195
imp 25196 89
imp 25197 89
imp 342 25198
imp 25199 89
+ 18036 127
= 25201 392
imp 25202 89
all 25203
imp 25204 89
imp 25205 89
imp 17858 25206
imp 25207 89
= 7 17233
imp 25209 89
all 25210
imp 25211 89
+ 18036 5
= 25213 392
imp 25214 89
all 25215
imp 25216 89
imp 25217 89
imp 25212 25218
imp 25219 89
imp 25220 913
imp 25208 25221
+ 18048 17
= 25223 479
imp 25224 89
all 25225
imp 25226 89
imp 25227 89
imp 17264 25228
imp 25229 89
= 7 17260
imp 25231 89
all 25232
imp 25233 89
+ 18048 5
= 25235 479
imp 25236 89
all 25237
imp 25238 89
imp 25239 89
imp 25234 25240
imp 25241 89
imp 25242 119
imp 25230 25243
all 25244
= 282 531
imp 25246 89
all 25247
imp 25248 89
imp 25249 89
imp 280 25250
imp 25251 89
= 294 531
imp 25253 89
all 25254
imp 25255 89
imp 25256 89
imp 293 25257
imp 25258 89
imp 25259 119
imp 25252 25260
all 25261
all 25262
spec 306 142 2540
spec 25263 308 25264
spec 25245 5 25265
spec 25222 1 25266
+ 17238 5
= 392 25268
imp 25269 89
all 25270
imp 25271 89
imp 25272 89
imp 25212 25273
imp 25274 89
imp 25275 25220
+ 18070 5
= 25277 479
imp 25278 89
all 25279
imp 25280 89
imp 25281 89
imp 1300 25282
imp 25283 89
imp 1309 25284
all 25285
= 531 315
imp 25287 89
all 25288
imp 25289 89
imp 25290 89
imp 313 25291
imp 25292 89
= 324 531
imp 25294 89
all 25295
imp 25296 89
imp 25297 89
imp 313 25298
imp 25299 89
imp 25293 25300
all 25301
all 25302
spec 335 142 2540
spec 25303 127 25304
spec 25286 17 25305
spec 25276 5 25306
mp 351 25307 2540
mp 25200 25267 25308
spec 25276 1 25306
mp 363 25310 2540
mp 24777 25309 25311
intro 25312
intro 25313
gen 25314
gen 25315
gen 25316
gen 25317
gen 25318
mp 370 25192 25319
intro 25320
mp 321 2540 24827
intro 25322
dne 25323
mp 313 2540 25324
spec 25195 1 2540
= 24839 1
subst 25327 315 142 17801 24846
mp 325 25326 25328
intro 25329
mp 25197 2540 25330
intro 25331
gen 25332
mp 318 17792 25333
intro 25334
dne 25335
mp 328 25325 25336
intro 25337
intro 25338
gen 25339
gen 25340
gen 25341
gen 25342
mp 336 25321 25343
intro 25344
imp 266 89
all 25346
= 262 24979
= 11217 11619
imp 25349 23250
spec 23477 17 23478
spec 25350 261 25351
+ 21519 142
= 25353 1
+ 21076 127
+ 21519 127
= 25355 25356
imp 1140 913
imp 136 25358
spec 229 5 2540
spec 25359 1 25360
= 416 256
imp 25362 89
all 25363
imp 25364 89
= 254 474
imp 25366 89
all 25367
imp 25368 89
+ 551 127
= 25370 392
+ 21076 142
= 25372 392
imp 25373 219
imp 25371 25374
imp 25369 25375
= 4420 1001
imp 25377 89
all 25378
imp 25379 89
+ 692 142
= 25381 479
* 474 1
+ 25383 255
= 25384 479
imp 25385 219
imp 25382 25386
imp 25380 25387
all 25388
= 5241 3436
imp 25390 89
all 25391
imp 25392 89
+ 1002 255
= 25394 531
* 1001 1
+ 25396 17
= 25397 531
imp 25398 219
imp 25395 25399
imp 25393 25400
all 25401
all 25402
= 254 4551
imp 25404 89
all 25405
imp 25406 89
+ 3437 127
= 25408 672
* 3436 1
+ 25410 17
= 25411 672
imp 25412 219
imp 25409 25413
imp 25407 25414
all 25415
all 25416
all 25417
all 23409
spec 274 255 2540
spec 25419 142 25420
spec 25418 17 25421
spec 25403 127 25422
spec 25389 1 25423
spec 25376 5 25424
mp 25365 25425 2540
mp 266 25426 2540
mp 263 25427 2540
mp 123 25361 25428
= 4420 474
imp 25430 89
all 25431
imp 25432 89
= 25353 392
= 25355 392
imp 25435 1140
imp 25434 25436
imp 25433 25437
= 5241 1001
imp 25439 89
all 25440
imp 25441 89
+ 692 255
= 25443 479
+ 25383 142
= 25445 479
imp 25446 219
imp 25444 25447
imp 25442 25448
all 25449
= 6042 3436
imp 25451 89
all 25452
imp 25453 89
+ 1002 392
= 25455 531
imp 25456 25399
imp 25454 25457
all 25458
all 25459
spec 25418 127 25421
spec 25460 17 25461
spec 25450 5 25462
spec 25438 1 25463
mp 260 25464 2540
mp 263 25465 2540
mp 266 25466 2540
mp 219 25429 25467
subst 1819 5 1 25468 6361
subst 5651 1 5 25469 5856
refl 24979
law 25471
subst 25357 5 1 25470 25472
= 1 25370
refl 265
law 25475
subst 25474 265 255 2540 25476
subst 6381 265 24979 25473 25477
subst 25354 255 24979 25478 2540
mp 25348 25352 25479
mp 23243 2540 25480
intro 25481
gen 25482
mp 25347 2540 25483
intro 25484
dne 25485
mp 37 2540 25486
intro 25487
gen 25488
mp 285 2540 25489
intro 25490
dne 25491
intro 25492
mp 298 2540 2540
intro 25494
intro 25495
mp 300 2540 25496
intro 25497
dne 25498
mp 298 25493 25499
intro 25500
mp 300 2540 25056
intro 25502
dne 25503
mp 293 25501 25504
intro 25505
mp 301 25506 2540
intro 25507
mp 286 2540 2540
intro 25509
intro 25510
mp 288 2540 25511
intro 25512
dne 25513
mp 286 25508 25514
intro 25515
intro 12661
intro 25517
mp 288 2540 25518
intro 25519
dne 25520
mp 280 25516 25521
intro 25522
mp 289 25523 2540
intro 25524
intro 25525
gen 25526
gen 25527
gen 25528
gen 25529
mp 307 25345 25530
intro 25531
s 25353
+ 25533 1
= 25534 25353
imp 25535 89
all 25536
imp 25537 89
spec 196 262 2540
+ 25370 1
= 25540 25353
imp 25541 89
all 25542
imp 25543 89
= 25534 25370
imp 25545 89
all 25546
imp 25547 89
+ 24655 255
s 25549
+ 25550 1
* 474 17
+ 25552 142
= 25551 25553
imp 25554 89
all 25555
imp 25556 89
+ 25553 1
= 25558 5
imp 25559 89
all 25560
imp 25561 89
= 25551 5
imp 25563 89
all 25564
imp 25565 89
imp 25562 25566
imp 25557 25567
* 1001 142
+ 25569 392
s 25570
+ 25571 1
= 25572 17
imp 25573 89
all 25574
imp 25575 89
= 25572 5
imp 25577 89
all 25578
imp 25579 89
imp 123 25580
imp 25576 25581
all 25582
s 262
spec 140 25584 2540
spec 25583 265 25585
spec 25568 262 25586
+ 21519 256
+ 25588 1
= 25589 25370
imp 25590 89
all 25591
imp 25592 89
= 25534 25588
imp 25594 89
all 25595
imp 25596 89
+ 24655 474
= 25551 25598
imp 25599 89
all 25600
imp 25601 89
+ 25598 1
= 25603 5
imp 25604 89
all 25605
imp 25606 89
imp 25607 25566
imp 25602 25608
spec 25583 25015 25585
spec 25609 265 25610
+ 21519 253
+ 25612 1
= 25613 25588
imp 25614 89
all 25615
imp 25616 89
= 25534 25612
imp 25618 89
all 25619
imp 25620 89
+ 24655 256
= 25551 25622
imp 25623 89
all 25624
imp 25625 89
+ 25622 1
= 25627 5
imp 25628 89
all 25629
imp 25630 89
imp 25631 25566
imp 25626 25632
+ 261 276
spec 25583 25634 25585
spec 25633 25015 25635
= 25584 25634
= 25533 1
imp 25638 25566
spec 125 25584 2540
spec 25639 25634 25640
= 1 25612
addS 261 127
law 25643
refl 25634
law 25645
subst 25642 25634 25584 25644 25646
mp 25637 25641 25647
mp 25621 25636 25648
+ 21519 1
= 25650 21519
imp 25651 89
all 25652
imp 25653 89
+ 24655 1
= 25655 24655
imp 25656 89
all 25657
imp 25658 89
+ 24655 5
= 25627 25660
imp 25661 89
all 25662
imp 25663 89
imp 23538 25664
imp 25659 25665
+ 25569 1
= 25667 25569
imp 25668 89
all 25669
imp 25670 89
+ 25569 17
+ 25672 1
+ 25569 5
= 25673 25674
imp 25675 89
all 25676
imp 25677 89
imp 123 25678
imp 25671 25679
all 25680
+ 16235 1
= 25682 127
imp 25683 89
all 25684
imp 25685 89
+ 16235 17
+ 25687 1
= 25688 150
imp 25689 89
all 25690
imp 25691 89
imp 123 25692
imp 25686 25693
all 25694
all 25695
spec 159 261 2540
spec 25696 261 25697
spec 25681 276 25698
spec 25666 253 25699
spec 107 261 2540
mp 25654 25700 25701
mp 260 25702 2540
mp 25617 25649 25703
mp 25597 25611 25704
+ 551 1
= 25706 25370
imp 25707 89
all 25708
imp 25709 89
= 25589 551
imp 25711 89
all 25712
imp 25713 89
= 25603 25552
imp 25715 89
all 25716
imp 25717 89
+ 25552 1
= 25719 5
imp 25720 89
all 25721
imp 25722 89
imp 25723 25607
imp 25718 25724
+ 25569 1001
+ 25726 1
= 25727 17
imp 25728 89
all 25729
imp 25730 89
= 25727 5
imp 25732 89
all 25733
imp 25734 89
imp 123 25735
imp 25731 25736
all 25737
spec 140 25015 2540
spec 25738 264 25739
spec 25725 265 25740
* 256 183
+ 25742 1
= 25743 551
imp 25744 89
all 25745
imp 25746 89
= 25589 25742
imp 25748 89
all 25749
imp 25750 89
* 474 276
= 25603 25752
imp 25753 89
all 25754
imp 25755 89
+ 25752 1
= 25757 5
imp 25758 89
all 25759
imp 25760 89
imp 25761 25607
imp 25756 25762
spec 25738 25011 25739
spec 25763 264 25764
= 25015 25011
= 25588 1
imp 25767 25607
spec 125 25015 2540
spec 25768 25011 25769
= 1 25742
mulS 253 5
law 25772
refl 25011
law 25774
subst 25771 25011 25015 25773 25775
mp 25766 25770 25776
mp 25751 25765 25777
= 25757 692
imp 25779 89
all 25780
imp 25781 89
imp 9871 25782
imp 24654 25783
= 6042 1001
imp 25785 89
all 25786
imp 25787 89
* 1001 17
+ 25789 1
= 25790 1002
imp 25791 89
all 25792
imp 25793 89
imp 123 25794
imp 25788 25795
all 25796
= 4550 127
imp 25798 89
all 25799
imp 25800 89
* 3436 17
+ 25802 1
= 25803 163
imp 25804 89
all 25805
imp 25806 89
imp 123 25807
imp 25801 25808
all 25809
all 25810
spec 172 253 2540
spec 25811 253 25812
spec 25797 6 25813
spec 25784 1 25814
mp 24650 25815 24688
mp 201 25816 2540
mp 25747 25778 25817
mp 25714 25741 25818
= 265 265
spec 25708 17 2540
mp 25820 25821 25476
intro 25822
mp 25710 25819 25823
mp 25593 25705 25824
mp 25548 25587 25825
= 265 262
= 25370 1
imp 25828 25562
spec 125 265 2540
spec 25829 262 25830
= 1 25353
refl 262
law 25833
subst 25832 262 255 2540 25834
subst 25828 255 262 25835 2540
mp 25827 25831 25836
mp 25544 25826 25837
mp 25538 25539 25838
intro 25839
imp 219 89
spec 251 1 2540
spec 250 5 25842
mp 25841 25843 2540
mp 201 25840 25844
intro 25845
dne 25846
intro 25847
intro 25848
intro 25849
gen 25850
gen 25851
gen 25852
gen 25853
gen 25854
gen 25855
mp 275 25532 25856
intro 25857
imp 5651 89
spec 224 5 20201
mp 219 25860 12342
spec 22656 1 22657
subst 5651 1 5 2540 5856
mp 119 25862 25863
mp 123 2540 25864
intro 25865
mp 25859 25861 25866
intro 25867
gen 25868
gen 25869
mp 252 25858 25870
intro 25871
imp 132 89
= 236 235
= 235 6370
imp 25875 9920
imp 20877 25876
imp 1618 6372
all 25878
spec 241 5 2540
spec 25879 17 25880
spec 25877 1 25881
imp 22498 1182
spec 221 17 2540
spec 25883 5 25884
mp 25873 25885 2540
mp 1189 25882 25886
* 127 6
= 1 25888
refl 235
law 25890
subst 25889 235 236 2540 25891
mp 25874 25887 25892
subst 1819 5 17 25893 6361
mp 37 2540 25894
intro 25895
= 6370 235
imp 25897 23243
imp 147 25898
* 142 208
= 25900 236
imp 25901 10500
imp 12120 25902
all 25903
spec 241 17 2540
spec 25904 5 25905
spec 25899 1 25906
mp 132 25907 2540
mp 237 25908 2540
mp 37 2540 25909
intro 25910
mp 25873 25896 25911
intro 25912
dne 25913
intro 25914
gen 25915
gen 25916
gen 25917
mp 245 25872 25918
intro 25919
= 22109 0
= 142 143
= 1 18627
refl 10232
law 25924
subst 25923 10232 127 10234 25925
subst 25922 0 1 10746 25926
subst 12212 128 17 2540 25927
intro 25928
= 25017 0
= 19081 0
imp 25931 206
spec 233 64 2540
spec 25932 1 25933
+ 4730 5
= 25935 1
= 1 22507
mulS 1 5
law 25938
refl 22109
law 25940
subst 25937 22109 25017 25939 25941
subst 25936 22109 0 2540 25942
mp 25930 25934 25943
mp 206 25929 25944
intro 25945
+ 25888 22109
+ 25888 0
= 25947 25948
+ 1 22507
= 25950 20934
= 22507 0
imp 25951 25952
+ 1 22512
= 25954 13
= 22512 5
imp 25955 25956
all 25957
spec 46 22109 2540
spec 25958 0 25959
spec 25953 25888 25960
* 142 183
+ 25962 22507
= 25963 1
* 128 6
* 11963 183
= 25966 1
* 17 6
* 127 183
= 25969 1
+ 25962 0
= 1 25971
add0 25888
law 25973
refl 25948
law 25975
subst 25972 25948 25888 25974 25976
= 1 25962
refl 25888
law 25979
subst 25978 25888 25968 2540 25980
subst 25970 25888 25948 25977 25981
* 1 183
= 25966 25983
refl 25965
law 25985
subst 25984 128 17 2540 25986
subst 25967 25968 25948 25982 25987
+ 8671 127
+ 64 25989
+ 1 25990
= 1 25966
* 11619 18613
+ 5 142
* 25994 15015
= 25995 1
+ 1 64
+ 25997 25989
+ 21171 1
+ 5 19081
= 25999 26000
spec 22 64 18403
spec 26001 25989 26002
* 1 18613
* 127 18613
+ 26004 26005
* 5 15015
* 142 15015
+ 26007 26008
= 26009 1
+ 25997 26005
+ 21171 26008
= 26012 25999
= 26008 1
+ 127 8671
spec 11218 8671 11219
+ 19243 163
+ 9271 161
= 26018 1
+ 127 163
+ 142 161
= 26021 143
refl 26020
law 26023
subst 26022 163 8671 14204 26024
= 26018 21456
spec 53 127 2540
refl 26017
law 26028
subst 26026 19243 127 26027 26029
subst 26019 26020 26015 26025 26030
* 142 445
+ 9271 731
= 26032 26033
spec 21241 51 21242
spec 26034 5 26035
subst 26014 26017 26015 26031 26036
subst 26014 26015 25989 26016 26037
refl 26011
law 26039
subst 26013 26005 25989 26038 26040
+ 1 26008
= 26009 26042
= 26007 1
+ 52 64
+ 18453 4730
+ 1 4730
= 26046 26047
refl 26045
law 26049
subst 26048 52 1 18513 26050
spec 18520 5 18521
subst 26044 26045 25997 26051 26052
refl 26006
law 26054
subst 26043 26004 25997 26053 26055
subst 26010 26011 25998 26041 26056
* 25994 1
+ 59 731
= 26058 26059
spec 79 127 18531
spec 26060 18613 26061
subst 25996 26006 25998 26057 26062
subst 25996 25998 25991 26003 26063
* 11619 6
* 25994 183
= 26066 26058
refl 26065
law 26068
subst 26067 6 18613 20918 26069
spec 11218 1 11219
subst 25984 128 11619 26071 25986
subst 25967 26065 25993 26070 26072
subst 25967 25993 25991 26064 26073
subst 25992 25965 25991 26074 25986
+ 25989 25997
+ 2130 142
+ 26077 21171
= 26078 1
+ 64 127
+ 1 26080
+ 8671 26081
+ 4730 142
+ 5 26083
+ 2130 26084
= 26085 1
+ 8671 26080
+ 1 26087
+ 2130 26083
+ 5 26089
= 26090 8
+ 2130 19081
+ 4730 20354
= 26092 26093
spec 21348 64 21349
spec 26094 127 26095
refl 26088
law 26097
subst 26091 26087 25990 26096 26098
spec 21348 1 21349
spec 20356 26080 26100
subst 26086 26088 25991 26099 26101
+ 127 25997
+ 8671 26103
+ 142 21171
+ 2130 26105
= 26106 20354
= 26105 1
+ 127 64
+ 1 26109
+ 142 4730
+ 5 26111
= 26112 8
spec 11218 64 11219
refl 26110
law 26115
subst 26113 26109 26080 26114 26116
spec 15069 64 18860
subst 26108 26110 26081 26117 26118
refl 26104
law 26120
subst 26107 26103 26081 26119 26121
+ 26077 1
+ 2130 143
= 26123 26124
+ 1444 5
+ 26126 1
= 26127 21344
all 26128
spec 23 8671 2540
spec 26129 127 26130
spec 26125 25997 26131
subst 26079 26104 26082 26122 26132
subst 26079 26082 25991 26102 26133
+ 25989 22109
+ 26077 22507
= 26136 26123
= 22507 1
= 22507 59
subst 26139 6 18613 20918 25941
subst 26138 26004 25997 26053 26140
refl 26135
law 26142
subst 26137 22109 25997 26141 26143
= 25963 25950
= 25962 1
= 25962 731
subst 26147 6 18613 20918 25980
subst 26146 26005 25989 26038 26148
refl 25947
law 26150
subst 26145 25888 25989 26149 26151
subst 25964 26135 26076 26144 26152
subst 25964 26076 25991 26134 26153
subst 25964 25991 25965 26075 26154
subst 25964 25965 25948 25988 26155
mp 25949 25961 26156
mp 25921 25946 26157
mp 23243 2540 26158
intro 26159
gen 26160
mp 131 2540 26161
intro 26162
dne 26163
intro 26164
intro 26165
gen 26166
gen 26167
gen 26168
mp 242 25920 26169
intro 26170
+ 5 208
= 26172 0
= 208 0
imp 26173 26174
imp 232 26175
all 26176
= 20934 0
imp 26178 1674
ind 232
mp 26179 26180 10742
= 9 0
nz 8
law 26183
s 18
= 26185 1
+ 17 6
= 1 26187
addS 5 1
law 26189
refl 26172
law 26191
subst 26188 26172 9 26190 26192
subst 26186 26172 0 2540 26193
mp 26182 26184 26194
intro 26195
dne 26196
intro 26197
intro 26198
gen 26199
mp 26177 26181 26200
gen 26201
mp 234 26171 26202
intro 26203
spec 17176 1 17177
spec 9873 5 26205
spec 16058 1 16059
mp 123 26207 2540
mp 202 26208 2540
mp 201 26206 26209
mp 219 26210 2540
mp 17158 17159 26211
intro 26212
dne 26213
intro 26214
intro 26215
gen 26216
gen 26217
mp 230 26204 26218
intro 26219
mp 207 23562 2540
= 254 127
imp 26222 89
all 26223
imp 26224 89
spec 26223 1 2540
+ 253 5
= 26227 1
= 1 148
refl 150
law 26230
subst 26229 150 17 2540 26231
subst 653 17 150 26232 12084
= 26227 143
+ 51 11619
+ 127 208
+ 142 6
= 1 26237
= 26237 1
+ 142 18613
= 26240 1
+ 51 11963
= 26242 445
refl 15065
law 26244
subst 26243 128 11619 26071 26245
+ 142 445
+ 51 143
= 26247 26248
spec 18852 51 18853
spec 26249 1 26250
subst 26241 15065 26235 26246 26251
= 26237 143
refl 26236
law 26254
subst 26253 208 445 20948 26255
subst 26239 15064 26235 26252 26256
subst 26238 26236 26235 26257 26255
+ 15017 1
+ 15062 5
= 26260 1
+ 15062 1
= 26262 26248
spec 20369 127 20370
spec 26263 1 26264
subst 26261 15065 26235 26246 26265
= 26227 13
refl 416
law 26268
subst 26267 276 15017 19403 26269
subst 26228 26259 26235 26266 26270
subst 26228 26235 26236 26258 26271
subst 26234 208 5 12613 26272
subst 26228 150 17 26233 26273
mp 9864 26226 26274
intro 26275
mp 26225 2540 26276
intro 26277
gen 26278
mp 211 26221 26279
intro 26280
dne 26281
mp 9867 2540 26282
intro 26283
= 127 128
subst 26285 0 1 10746 14790
subst 6738 25 5 2540 26286
mp 37 2540 26287
intro 26288
dne 26289
mp 9867 2540 26290
intro 26291
mp 207 26284 26292
intro 26293
dne 26294
mp 9867 2540 26295
intro 26296
gen 26297
mp 122 2540 26298
intro 26299
dne 26300
intro 26301
intro 26302
gen 26303
gen 26304
mp 226 26220 26305
intro 26306
imp 201 89
= 8 183
imp 26309 89
all 26310
imp 26311 89
imp 26308 26312
all 26313
imp 221 26314
all 26315
imp 112 89
imp 26317 1829
all 26318
ind 221
mp 112 2540 10681
intro 26321
dne 26322
intro 26323
gen 26324
mp 26319 26320 26325
spec 190 1 2540
spec 189 17 26327
spec 25883 1 2540
imp 1342 23354
spec 190 17 2540
spec 26330 1 26331
mp 136 26332 2540
subst 17173 208 5 12613 26333
mp 9867 2540 26334
intro 26335
mp 1148 26329 26336
mp 1140 26328 26337
subst 22494 208 5 12613 26338
mp 9771 2540 26339
intro 26340
gen 26341
mp 211 26221 26342
intro 26343
dne 26344
mp 26312 2540 26345
intro 26346
spec 112 6 2540
subst 22427 0 1 10746 26348
mp 26312 2540 26349
intro 26350
mp 207 26347 26351
intro 26352
dne 26353
intro 26354
gen 26355
intro 26356
gen 26357
mp 26316 26326 26358
mp 222 26307 26359
intro 26360
imp 26174 89
= 6 208
imp 26363 89
all 26364
imp 26365 89
imp 26362 26366
imp 213 26367
all 26368
= 0 208
imp 26370 89
all 26371
imp 26372 89
imp 1683 26373
ind 213
dne 13439
intro 26376
mp 26374 26375 26377
= 208 208
spec 26364 1 2540
refl 208
law 26381
mp 26379 26380 26382
intro 26383
intro 26384
intro 26385
gen 26386
mp 26369 26378 26387
mp 214 26361 26388
intro 26389
mp 201 26206 2540
spec 125 1 2540
spec 124 5 26392
subst 1819 5 1 2540 6361
mp 5651 26393 26394
mp 219 26391 26395
mp 17158 17159 26396
intro 26397
intro 26398
gen 26399
gen 26400
mp 205 26390 26401
intro 26402
nz 1
law 26404
= 26172 11135
+ 1 6
= 26407 20934
= 6 0
imp 26408 26409
+ 1 183
= 26411 13
= 183 5
imp 26412 26413
all 26414
spec 46 208 2540
spec 26415 0 26416
spec 26410 5 26417
= 26187 1
= 1 14784
refl 11135
law 26421
subst 26420 11135 5 11137 26422
subst 20887 5 11135 26423 2540
+ 17 18613
= 26425 1
+ 17 445
= 26427 20896
spec 18696 51 18697
spec 26428 1 26429
subst 26426 19853 20884 20894 26430
= 26187 25
subst 26432 208 445 20948 26192
subst 26419 19852 20884 26431 26433
subst 26419 20884 7 20923 26434
subst 26419 7 11135 26424 26435
mp 26406 26418 26436
mp 26174 26405 26437
mp 89 2540 26438
intro 26439
gen 26440
mp 194 2540 26441
intro 26442
dne 26443
intro 26444
gen 26445
mp 197 26403 26446
intro 26447
spec 22761 1 2540
+ 276 5
= 26450 208
= 1 150
refl 25
law 26453
subst 26452 25 5 2540 26454
subst 1819 5 25 26455 6361
= 26450 1
+ 51 42
s 25
s 150
= 1 26460
= 26460 1
+ 42 51
+ 11584 51
= 26464 1
+ 1 15015
spec 19854 17 19856
+ 1 15035
+ 5 15037
= 26469 8
refl 26468
law 26471
subst 26470 15035 15015 15036 26472
+ 11584 1
= 26474 18694
spec 22 17 18403
spec 26475 51 26476
subst 26465 26468 26466 26473 26477
subst 26465 26466 26458 26467 26478
s 42
= 1 26464
+ 42 0
s 26482
+ 11584 0
s 26484
= 26485 208
add0 42
law 26487
refl 26483
law 26489
subst 26486 26482 42 26488 26490
addS 42 0
law 26492
subst 26465 26483 26480 26491 26493
refl 26463
law 26495
subst 26481 26463 26480 26494 26496
= 26460 208
refl 26459
law 26499
subst 26498 25 42 11622 26500
subst 26462 26480 26463 26497 26501
subst 26462 26463 26458 26479 26502
subst 26461 26459 26458 26503 26500
+ 15017 5
= 26505 1
+ 51 150
= 26507 445
refl 20896
law 26509
subst 26508 25 42 11622 26510
= 26259 15065
spec 20369 17 20370
spec 26512 1 26513
subst 26506 20896 26458 26511 26514
= 26450 13
refl 184
law 26517
subst 26516 183 15015 15052 26518
subst 26457 20895 26458 26515 26519
subst 26457 26458 26459 26504 26520
subst 26451 25 5 26456 26521
mp 185 26449 26522
intro 26523
mp 22763 2540 26524
intro 26525
gen 26526
mp 122 2540 26527
intro 26528
dne 26529
intro 26530
gen 26531
gen 26532
mp 191 26448 26533
intro 26534
spec 145 1 2540
+ 128 5
= 26537 18
= 12101 128
= 11963 127
imp 26539 26540
= 16639 8
= 16638 5
imp 26542 26543
all 26544
spec 40 128 2540
spec 26545 17 26546
spec 26541 5 26547
+ 11963 17
= 26549 1
+ 1 11584
+ 148 5
= 1 26552
= 26552 1
+ 11882 5
= 26555 1
+ 5 11619
spec 32 127 18712
+ 17 11963
= 26559 25
refl 18694
law 26561
subst 26560 128 11619 26071 26562
+ 11882 1
+ 17 143
= 26564 26565
spec 18361 127 18362
spec 26566 1 26567
subst 26556 18694 26557 26563 26568
subst 26556 26557 26551 26558 26569
= 26552 13
refl 174
law 26572
subst 26571 150 11584 11907 26573
subst 26554 26474 26551 26570 26574
subst 26553 174 26551 26575 26573
+ 11619 5
+ 25994 17
= 26578 1
+ 1 150
+ 5 148
= 26581 8
refl 26580
law 26583
subst 26582 150 11584 11907 26584
+ 25994 1
= 26586 15068
spec 22 127 18403
spec 26587 5 26588
subst 26579 26580 26551 26585 26589
= 26549 42
refl 26537
law 26592
subst 26591 128 11619 26071 26593
subst 26550 26577 26551 26590 26594
subst 26550 26551 174 26576 26595
subst 26550 174 18 2540 26596
mp 26538 26548 26597
mp 129 26536 26598
intro 26599
mp 147 2540 26600
intro 26601
gen 26602
mp 177 2540 26603
intro 26604
dne 26605
intro 26606
gen 26607
gen 26608
gen 26609
mp 182 26535 26610
intro 26611
= 23245 161
imp 26613 89
all 26614
imp 26615 89
+ 14880 1
= 26617 1515
imp 26618 89
all 26619
imp 26620 89
+ 8671 731
+ 1515 26622
= 26623 161
spec 26619 26622 2540
+ 2130 64
+ 14880 26626
= 26627 578
= 1 7913
refl 1266
law 26630
subst 26629 1266 142 2540 26631
subst 6229 142 1266 26632 17800
* 7913 5
+ 2130 26634
+ 14880 26635
* 7913 1
= 26636 26637
= 1 11963
refl 128
law 26640
subst 26639 128 17 2540 26641
subst 653 17 128 26642 12084
= 26636 1
+ 8671 1444
+ 3104 26645
+ 64 26646
* 1266 128
* 7913 11963
= 1 26649
= 26649 1
+ 5 255
* 26652 11619
+ 17 392
* 26654 25994
= 26655 1
+ 64 8671
+ 3104 1444
+ 26657 26658
+ 4730 2130
+ 393 9400
+ 26660 26661
= 26662 1
+ 8671 26658
+ 64 26664
+ 2130 26661
+ 4730 26666
= 26667 19081
+ 2130 18331
+ 393 20354
= 26669 26670
spec 21348 3104 21349
spec 26671 1444 26672
refl 26665
law 26674
subst 26668 26664 26646 26673 26675
+ 26660 1
= 26677 26093
spec 19190 8671 19191
spec 26678 26658 26679
subst 26663 26665 26647 26676 26680
* 5 11619
* 255 11619
+ 26682 26683
* 17 25994
* 392 25994
+ 26685 26686
= 26687 1
+ 26657 26683
+ 26660 26686
= 26690 26677
= 26686 1
+ 845 1515
+ 4859 14880
= 26694 1
+ 3104 1515
+ 393 14880
= 26697 18331
spec 4770 127 4771
refl 26696
law 26700
subst 26698 1515 1444 26699 26701
+ 1 14880
= 26694 26703
refl 26693
law 26705
subst 26704 845 3104 18921 26706
subst 26695 26696 26658 26702 26707
* 392 8
+ 4859 1754
= 26709 26710
spec 12393 1 12394
spec 26711 127 26712
subst 26692 26693 26658 26708 26713
refl 26689
law 26715
subst 26691 26683 26658 26714 26716
+ 1 26686
= 26687 26718
= 26685 1
+ 59 8671
+ 69 2130
= 26722 21193
refl 26721
law 26724
subst 26723 59 64 8709 26725
spec 18469 1 18470
spec 72 127 26727
subst 26720 26721 26657 26726 26728
refl 26684
law 26730
subst 26719 26682 26657 26729 26731
subst 26688 26689 26659 26717 26732
* 26654 1
+ 70 1754
= 26734 26735
* 150 1
+ 1114 59
= 26737 26738
all 26739
spec 80 5 2540
spec 26740 255 26741
spec 26736 11619 26742
subst 26656 26684 26659 26733 26743
subst 26656 26659 26647 26681 26744
* 26652 128
* 26654 11963
= 26747 26734
refl 26746
law 26749
subst 26748 128 11619 26071 26750
* 1 11963
= 26649 26752
spec 11690 5 11691
refl 26648
law 26755
subst 26753 1266 26652 26754 26756
subst 26651 26746 26653 26751 26757
subst 26651 26653 26647 26745 26758
subst 26650 26648 26647 26759 26756
+ 3104 8671
+ 64 26761
+ 1444 26762
+ 393 2130
+ 4730 26764
+ 9400 26765
= 26766 1
+ 1444 26761
+ 64 26768
+ 9400 26764
+ 4730 26770
= 26771 19081
= 26770 1
+ 1444 8671
+ 3104 26774
+ 9400 2130
+ 393 26776
= 26777 18331
+ 9400 1
+ 1 9400
= 26779 26780
spec 15 1444 2540
spec 26781 8671 26782
refl 26775
law 26784
subst 26778 26774 26645 26783 26785
+ 9400 18331
+ 393 26779
= 26787 26788
+ 9497 8
+ 9497 1
+ 5 26791
= 26790 26792
all 26793
spec 34 1444 2540
spec 26794 3104 26795
spec 26789 8671 26796
subst 26773 26775 26646 26786 26797
refl 26769
law 26799
subst 26772 26768 26646 26798 26800
+ 9400 19081
+ 4730 26779
= 26802 26803
spec 26794 64 26795
spec 26804 26761 26805
subst 26767 26769 26647 26801 26806
* 1266 1
+ 8671 26808
+ 1444 26809
+ 9400 26635
= 26811 26779
= 26635 1
+ 64 3104
+ 8671 26814
+ 4730 393
+ 2130 26816
= 26817 1
+ 8671 3104
+ 64 26819
+ 2130 393
+ 4730 26821
= 26822 19081
spec 21194 3104 21195
refl 26820
law 26825
subst 26823 26819 26761 26824 26826
spec 26094 3104 26095
subst 26818 26820 26762 26827 26828
= 26635 20354
= 26634 1
* 26652 1
* 26654 5
= 26833 1
+ 59 845
+ 69 4859
= 26836 1
+ 64 845
+ 4730 4859
= 26839 19081
refl 26838
law 26841
subst 26840 845 3104 18921 26842
= 26836 12362
refl 26835
law 26845
subst 26844 59 64 8709 26846
subst 26837 26838 26814 26843 26847
spec 26736 1 26742
subst 26834 26835 26814 26848 26849
= 26634 64
refl 26808
law 26852
subst 26851 1266 26652 26754 26853
subst 26831 26832 26814 26850 26854
refl 26809
law 26856
subst 26830 26808 26814 26855 26857
subst 26813 26815 26762 26829 26858
refl 26810
law 26860
subst 26812 26809 26762 26859 26861
+ 1 26635
= 26636 26863
+ 1515 26809
refl 26865
law 26866
subst 26864 1515 1444 26699 26867
subst 26644 26810 26763 26862 26868
subst 26644 26763 26647 26807 26869
subst 26644 26647 26648 26760 26870
subst 26638 128 17 26643 26871
subst 26628 1266 142 26633 26872
mp 26624 26625 26873
intro 26874
mp 26621 2540 26875
intro 26876
gen 26877
mp 131 2540 26878
intro 26879
dne 26880
mp 26616 2540 26881
intro 26882
gen 26883
mp 146 2540 26884
intro 26885
dne 26886
intro 26887
intro 26888
gen 26889
gen 26890
gen 26891
gen 26892
mp 173 26612 26893
intro 26894
+ 15008 1
= 26896 148
imp 26897 89
all 26898
imp 26899 89
+ 1518 1
= 26901 15008
imp 26902 89
all 26903
imp 26904 89
+ 15008 8
= 26906 148
spec 26903 8 2540
+ 1518 18
= 26909 11619
+ 7913 1
= 26909 26911
= 26909 1
+ 5 15059
+ 1 26914
+ 1266 128
+ 7913 11963
= 1 26917
= 26917 1
+ 26652 11619
+ 26654 25994
= 26921 1
+ 1 15059
+ 5 26923
spec 32 15059 18712
+ 255 11619
+ 5 26926
+ 392 25994
+ 17 26928
= 26929 25
= 26928 1
+ 1 15008
+ 5 1518
= 26933 8
spec 11690 127 11691
refl 26932
law 26936
subst 26934 15008 15059 26935 26937
+ 479 8
+ 5 2225
= 26939 26940
all 26941
spec 34 255 2540
spec 26942 1 26943
spec 11575 127 26944
subst 26931 26932 26923 26938 26945
refl 26927
law 26947
subst 26930 26926 26923 26946 26948
+ 26654 1
+ 17 1705
= 26950 26951
spec 18361 255 18362
spec 26952 11619 26953
subst 26922 26927 26924 26949 26954
subst 26922 26924 26915 26925 26955
+ 26652 128
+ 26654 11963
= 26958 26950
refl 26957
law 26960
subst 26959 128 11619 26071 26961
+ 1 11963
= 26917 26963
refl 26916
law 26965
subst 26964 1266 26652 26754 26966
subst 26919 26957 26920 26962 26967
subst 26919 26920 26915 26956 26968
subst 26918 26916 26915 26969 26966
+ 15059 13
+ 142 392
+ 26972 12035
= 26973 1
+ 1 26652
+ 127 26975
+ 5 26654
+ 142 26977
= 26978 1
+ 127 26652
+ 1 26980
+ 142 26654
+ 5 26982
= 26983 8
+ 142 25
= 26985 26565
spec 18852 5 18853
spec 26986 255 26987
refl 26981
law 26989
subst 26984 26980 26914 26988 26990
spec 15069 26652 18860
subst 26979 26981 26915 26991 26992
+ 255 13
+ 127 26994
+ 392 12035
+ 142 26996
= 26997 143
= 26996 1
+ 1 1266
+ 5 7913
= 27001 8
refl 27000
law 27003
subst 27002 1266 26652 26754 27004
spec 11575 5 26944
subst 26999 27000 26975 27005 27006
refl 26995
law 27008
subst 26998 26994 26975 27007 27009
+ 26972 1
+ 142 1705
= 27011 27012
= 12112 18849
all 27014
spec 23 127 2540
spec 27015 255 27016
spec 27013 13 27017
subst 26974 26995 26976 27010 27018
subst 26974 26976 26915 26993 27019
+ 15059 8
+ 26972 18
= 27022 27011
refl 27021
law 27024
subst 27023 8 13 12061 27025
+ 1 18
= 26909 27027
refl 26906
law 27029
subst 27028 15008 15059 26935 27030
subst 26913 27021 26971 27026 27031
subst 26913 26971 26915 27020 27032
subst 26913 26915 26916 26970 27033
subst 26912 128 17 26643 27034
subst 26910 1266 142 26633 27035
mp 26907 26908 27036
intro 27037
mp 26905 2540 27038
intro 27039
gen 27040
mp 131 2540 27041
intro 27042
dne 27043
mp 26900 2540 27044
intro 27045
gen 27046
mp 146 2540 27047
intro 27048
dne 27049
intro 27050
intro 27051
gen 27052
gen 27053
gen 27054
gen 27055
mp 160 26895 27056
intro 27057
= 15067 17
spec 12943 8 2540
+ 255 18
= 27061 1
= 27061 13
= 1 16638
subst 27064 11963 127 2540 16763
subst 984 127 11963 27065 6179
+ 1 25994
+ 16638 5
= 1 27068
= 27068 1
+ 16935 5
= 27071 1
+ 5 11217
spec 32 142 18712
+ 17 1266
= 27075 25
spec 11336 1 11337
refl 15068
law 27078
subst 27076 143 11217 27077 27079
+ 16935 1
+ 17 793
= 27081 27082
spec 18361 142 18362
spec 27083 1 27084
subst 27072 15068 27073 27080 27085
subst 27072 27073 27067 27074 27086
= 27068 13
spec 11336 5 11337
refl 12101
law 27090
subst 27088 11963 25994 27089 27091
subst 27070 26586 27067 27087 27092
subst 27069 12101 27067 27093 27091
+ 142 13
+ 255 12035
= 27096 1
+ 5 16638
= 27098 8
refl 26963
law 27100
subst 27099 11963 25994 27089 27101
spec 11576 1 11577
spec 18851 5 27103
subst 27097 26963 27067 27102 27104
= 27061 793
refl 15067
law 27107
subst 27106 8 13 12061 27108
subst 27062 27095 27067 27105 27109
subst 27062 27067 12101 27094 27110
subst 27063 11963 127 27066 27111
subst 27062 128 17 26643 27112
mp 27059 27060 27113
intro 27114
mp 12945 2540 27115
intro 27116
gen 27117
mp 131 2540 27118
intro 27119
dne 27120
mp 1618 2540 27121
intro 27122
gen 27123
mp 131 2540 27124
intro 27125
dne 27126
intro 27127
intro 27128
gen 27129
gen 27130
gen 27131
mp 141 27058 27132
intro 27133
= 11135 1
spec 121 0 2540
= 14784 1
subst 27137 5 1 2540 11137
mp 27135 27136 27138
intro 27139
intro 27140
gen 27141
gen 27142
mp 126 27134 27143
intro 27144
= 20929 208
spec 115 51 2540
= 1 6
subst 27148 208 445 20948 26382
subst 20933 445 208 27149 20931
mp 27146 27147 27150
intro 27151
gen 27152
mp 118 27145 27153
intro 27154
spec 110 1 2540
mp 3 27156 10430
intro 27157
gen 27158
mp 113 27155 27159
intro 27160
= 20934 1
spec 105 0 2540
mp 27162 27163 20938
intro 27164
gen 27165
mp 108 27161 27166
intro 27167
* 1 0
= 27169 0
spec 100 0 2540
mul0 1
law 27172
mp 27170 27171 27173
intro 27174
gen 27175
mp 103 27168 27176
intro 27177
spec 95 1 2540
mp 56 27179 18978
intro 27180
gen 27181
mp 98 27178 27182
intro 27183
spec 90 51 2540
mp 53 27185 18513
intro 27186
gen 27187
mp 93 27184 27188
intro 27189
* 69 208
* 17 236
= 27191 27192
imp 84 27193
all 27194
* 59 0
* 5 27169
= 27196 27197
ind 84
* 69 0
= 27200 1
= 10221 70
= 1 10728
refl 27169
law 27204
subst 27203 27169 0 27173 27205
refl 10728
law 27207
subst 27202 0 27169 27206 27208
= 1 10221
mul0 5
law 27211
subst 27210 10728 0 27212 27208
subst 2554 10728 27197 27209 27213
mul0 59
law 27215
subst 27201 0 27197 27214 27216
mp 27198 27199 27217
* 934 6
= 27219 1
+ 82 69
* 934 5
+ 27222 934
= 27223 1
+ 83 69
+ 21590 934
= 27226 1
+ 59 5
* 17 27228
+ 69 17
* 127 27230
= 27231 1114
= 1 25968
mulS 5 1
law 27234
refl 236
law 27236
subst 27233 236 27228 27235 27237
refl 27229
law 27239
subst 27232 27228 236 27238 27240
= 1 27231
* 127 970
+ 21590 1114
= 27243 27244
spec 19255 59 19256
spec 27245 5 27246
subst 27242 27229 27225 27247 27240
subst 27227 27229 27192 27241 27248
= 27223 20696
refl 27221
law 27251
subst 27250 82 83 2540 27252
subst 27224 27225 27192 27249 27253
mulS 69 1
law 27255
subst 27220 27221 27192 27254 27256
intro 27257
gen 27258
mp 27195 27218 27259
gen 27260
gen 27261
mp 87 27190 27262
intro 27263
* 2322 5
= 27265 1
* 1 18
* 5 2322
= 27268 1
+ 832 64
+ 8671 4730
= 27271 1
+ 70 64
+ 163 4730
= 27274 948
spec 66 1 2540
spec 65 5 27276
refl 27273
law 27278
subst 27275 64 59 27277 27279
= 27271 26047
spec 65 17 27276
refl 27270
law 27283
subst 27281 832 70 27282 27284
subst 27272 27273 77 27280 27285
* 5 128
+ 8671 59
= 27287 27288
spec 73 17 18505
spec 27289 5 27290
subst 27269 27270 77 27286 27291
* 2322 1
* 1 2322
= 27293 27294
spec 66 18 2540
spec 27295 1 27296
subst 27266 27267 77 27292 27297
gen 27298
gen 27299
gen 27300
mp 81 27264 27301
intro 27302
* 17 26172
+ 69 235
= 27304 27305
imp 72 27306
all 27307
* 5 20934
+ 59 10728
= 27309 27310
ind 72
* 17 11135
= 27313 1
= 69 1
+ 59 0
+ 69 0
= 27317 970
refl 27316
law 27319
subst 27318 0 10728 27213 27320
= 1 27317
add0 59
law 27323
subst 27322 27316 59 27324 27320
subst 27315 27316 27310 27321 27325
= 27313 70
refl 27309
law 27328
subst 27327 20934 1 20938 27329
subst 27314 59 27310 27326 27330
mp 27311 27312 27331
* 127 26187
= 27333 1
* 17 9
* 127 26185
= 27336 1
+ 68 17
* 127 18
+ 27339 127
= 27340 1
+ 71 17
+ 934 163
+ 27343 127
= 27344 1
+ 70 17
+ 69 27346
+ 163 127
+ 934 27348
= 27349 935
mulS 17 1
law 27351
subst 25889 235 27346 27352 25891
refl 27347
law 27354
subst 27350 27346 235 27353 27355
+ 27343 1
+ 934 948
= 27357 27358
+ 10481 1
+ 896 8
= 27360 27361
all 27362
spec 23 69 2540
spec 27363 70 27364
spec 27359 17 27365
subst 27345 27347 27305 27356 27366
= 27340 11619
refl 27338
law 27369
subst 27368 68 71 2540 27370
subst 27341 27342 27305 27367 27371
mulS 17 8
law 27373
subst 27337 27338 27305 27372 27374
= 27333 1114
refl 27304
law 27377
subst 27376 26172 9 26190 27378
subst 27334 27335 27305 27375 27379
intro 27380
gen 27381
mp 27308 27332 27382
gen 27383
gen 27384
mp 75 27303 27385
intro 27386
= 236 24764
imp 65 27388
all 27389
= 27169 48
ind 65
= 10728 1
= 1 10432
refl 48
law 27395
subst 27394 48 0 6181 27396
subst 27393 0 48 27397 27173
mp 27391 27392 27398
= 25968 1
= 27230 1
+ 64 5
* 6 17
= 1 27403
spec 62 1 2540
spec 61 5 27405
refl 24764
law 27407
subst 27404 24764 27402 27406 27408
= 27230 42
refl 27228
law 27411
subst 27410 59 64 2540 27412
subst 27401 27402 24764 27409 27413
subst 27400 27228 24764 27414 27235
intro 27415
gen 27416
mp 27390 27399 27417
gen 27418
mp 67 27387 27419
intro 27420
* 6 208
+ 236 208
= 27422 27423
imp 61 27424
all 27425
+ 27169 0
= 24899 27427
ind 61
= 24903 1
+ 10728 0
= 1 27431
add0 27169
law 27433
refl 27427
law 27435
subst 27432 27427 27169 27434 27436
subst 2554 27169 27427 27437 27206
subst 27430 0 27427 27438 24907
mp 27428 27429 27439
* 183 6
= 27441 1
+ 21158 183
= 27443 1
+ 60 6
+ 69 5
+ 27446 183
= 27447 1
+ 60 5
s 27449
+ 27446 17
s 27451
= 27452 1
+ 27228 1
s 27454
+ 27230 5
s 27456
= 27457 1
+ 27228 208
+ 27230 6
= 27460 26407
refl 27459
law 27462
subst 27461 27228 236 27238 27463
= 1 27460
addS 27228 1
law 27466
subst 27465 27459 27455 27467 27463
subst 27458 27459 27423 27464 27468
= 27452 208
+ 27446 1
+ 970 5
= 27471 27472
+ 1249 1
+ 935 5
= 27474 27475
all 27476
spec 29 59 2540
spec 27477 1 27478
spec 27473 5 27479
refl 27450
law 27481
subst 27470 27449 27454 27480 27482
subst 27453 27455 27423 27469 27483
addS 60 5
law 27485
subst 27448 27450 27423 27484 27486
= 27443 26411
subst 27488 58 60 2540 25027
subst 27444 27445 27423 27487 27489
mulS 6 1
law 27491
subst 27442 25025 27423 27490 27492
intro 27493
gen 27494
mp 27426 27440 27495
gen 27496
mp 63 27421 27497
intro 27498
* 51 208
= 27500 208
imp 56 27501
all 27502
* 51 0
= 27504 0
ind 56
mul0 51
law 27507
mp 27505 27506 27508
* 51 6
= 27510 1
+ 55 51
+ 373 51
= 27513 1
+ 55 0
s 27515
+ 373 0
s 27517
= 27518 1
s 55
= 374 208
refl 27520
law 27522
subst 27521 55 1 2540 27523
= 27518 208
add0 55
law 27526
refl 27516
law 27528
subst 27525 27515 55 27527 27529
subst 27519 27520 208 27524 27530
addS 55 0
law 27532
subst 27514 27516 208 27531 27533
mulS 51 1
law 27535
subst 27511 27512 208 27534 27536
intro 27537
gen 27538
mp 27503 27509 27539
mp 57 27499 27540
intro 27541
= 18453 1
+ 27169 1
+ 10728 5
= 27545 1
= 27545 13
refl 27544
law 27548
subst 27547 27169 0 27173 27549
subst 27546 2 1 10430 27550
mulS 1 0
law 27552
subst 27543 27544 1 27551 27553
gen 27554
mp 54 27542 27555
intro 27556
= 6366 0
imp 49 27558
all 27559
* 0 0
= 27561 0
ind 49
mul0 0
law 27564
mp 27562 27563 27565
* 0 6
= 27567 1
+ 48 0
+ 10432 0
= 27570 1
add0 48
law 27572
subst 27571 48 0 2540 27573
mulS 0 1
law 27575
subst 27568 27569 0 27574 27576
intro 27577
gen 27578
mp 27560 27566 27579
mp 50 27557 27580
intro 27581
= 128 25
imp 27583 23243
= 143 8
imp 27585 10500
all 27586
spec 40 17 2540
spec 27587 5 27588
spec 27584 1 27589
= 150 1
= 11584 1
spec 14 5 20930
subst 27592 13 8 27593 2540
subst 27591 42 8 27594 11622
mp 36 27590 27595
intro 27596
gen 27597
gen 27598
gen 27599
mp 47 27582 27600
intro 27601
+ 17 208
= 27603 26172
imp 27604 37
imp 38 27605
all 27606
= 11135 20934
imp 27608 119
ind 38
subst 27137 20934 1 20938 2540
subst 913 11135 1 27611 26423
intro 27612
mp 27609 27610 27613
= 26459 9
inj 25 8
law 27616
+ 127 6
= 27618 1
subst 27619 26172 9 26190 2540
= 1 27618
addS 17 1
law 27622
refl 27603
law 27624
subst 27621 27603 26459 27623 27625
subst 26462 27603 9 27620 27626
mp 27615 27617 27627
mp 36 2540 27628
intro 27629
intro 27630
gen 27631
mp 27607 27614 27632
gen 27633
gen 27634
mp 41 27602 27635
intro 27636
+ 127 18
= 27638 1
+ 2322 5
= 27640 1
+ 12035 1
+ 12165 1
= 27643 19108
spec 18361 17 18362
spec 27644 1 27645
= 27640 13
spec 11620 5 11621
refl 19
law 27649
subst 27647 18 12035 27648 27650
subst 27641 27642 31 27646 27651
= 1 27640
+ 2322 1
= 27654 19107
spec 15087 5 15088
spec 27655 1 27656
subst 27653 19 20 27657 27650
subst 27639 19 31 27652 27658
gen 27659
gen 27660
gen 27661
mp 35 27637 27662
intro 27663
+ 17 13
+ 150 17
= 1 27666
spec 15087 1 15088
spec 18360 5 27668
refl 26
law 27670
subst 27667 26 27665 27669 27671
= 27638 128
refl 20
law 27674
subst 27673 8 13 12061 27675
subst 27639 27665 26 27672 27676
subst 27641 20 26 27677 27657
gen 27678
gen 27679
gen 27680
mp 30 27664 27681
intro 27682
+ 18 208
+ 17 26172
= 27684 27685
imp 21 27686
all 27687
+ 8 0
+ 5 20934
= 27689 27690
ind 21
+ 18 0
= 27693 1
= 18 25
= 1 11135
refl 20934
law 27697
subst 27696 20934 1 20938 27698
subst 27695 1 20934 27699 6763
add0 8
law 27701
subst 27694 8 27690 27700 27702
mp 27691 27692 27703
+ 2322 6
= 27705 1
s 19
s 27640
= 27708 1
s 20
s 27638
= 27711 1
+ 17 9
+ 127 26185
= 27714 128
refl 27713
law 27716
subst 27715 9 26172 26193 27717
= 1 27714
addS 17 8
law 27720
subst 27719 27713 27710 27721 27717
subst 27712 27713 27685 27718 27722
= 27708 208
refl 27707
law 27725
subst 27724 19 20 2540 27726
subst 27709 27710 27685 27723 27727
addS 18 1
law 27729
subst 27706 27707 27685 27728 27730
intro 27731
gen 27732
mp 27688 27704 27733
gen 27734
gen 27735
mp 24 27683 27736
intro 27737
= 26172 20879
imp 14 27739
all 27740
= 20934 2
ind 14
= 1 12102
refl 2
law 27745
subst 27744 2 1 10430 27746
subst 27135 1 2 27747 20938
mp 27742 27743 27748
s 13
= 1 20882
spec 11 1 2540
spec 10 5 27752
subst 27751 20879 27750 27753 20950
= 26185 208
refl 9
law 27756
subst 27755 8 13 2540 27757
subst 26186 27750 20879 27754 27758
subst 26419 9 20879 27759 26190
intro 27760
gen 27761
mp 27741 27749 27762
gen 27763
mp 16 27738 27764
intro 27765
+ 6 208
s 26172
= 27767 27768
imp 10 27769
all 27770
+ 208 0
= 27772 20935
ind 10
+ 6 0
= 27775 1
subst 26363 1 20934 27699 26382
add0 208
law 27778
subst 27776 208 20935 27777 27779
mp 27773 27774 27780
+ 183 6
= 27782 1
s 7
s 20885
= 27785 1
s 9
s 26185
= 27788 208
refl 27787
law 27790
subst 27789 9 26172 26193 27791
= 27785 208
refl 27784
law 27794
subst 27793 7 9 2540 27795
subst 27786 27787 27768 27792 27796
addS 6 1
law 27798
subst 27783 27784 27768 27797 27799
intro 27800
gen 27801
mp 27771 27781 27802
gen 27803
mp 12 27766 27804
intro 27805
+ 0 208
= 27807 208
imp 3 27808
all 27809
+ 0 0
= 27811 0
ind 3
mp 27812 27813 6759
+ 0 6
= 27815 1
s 2
s 12102
= 27818 208
refl 27817
law 27820
subst 27819 2 1 2540 27821
addS 0 1
law 27823
subst 27816 27817 208 27822 27824
intro 27825
gen 27826
mp 27810 27814 27827
mp 4 27806 27828"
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
noncomputable def part5 := take Peanis.Theory.pa part4.rest 3
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 12
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 3 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 12 result13
    (link Peanis.Theory.pa target part13.rest 5 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n2) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n2)))) → False)) → False) → ((∀ n12 : Nat, ((((((∀ n13 : Nat, (((n2 + n13) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((n0 * n1) = 0) → (n3 = 0)) → (((((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n3) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n3) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n13 * n12) = (n0 * n1)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = n2) → False)) → False) → ((((n0 * n1) = 0) → False) → (((∀ n13 : Nat, (((n2 * n13) = n12) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n2) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n2)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n4) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n4) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n4) → False)) → False) → ((((n4 * n5) + n12) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n2) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n2)))) → False)) → False) → ((∀ n12 : Nat, ((((((∀ n13 : Nat, (((n2 + n13) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n0 = 0) → (n6 = 0)) → (((((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n6) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n6) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n13 * n12) = n0) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n13 : Nat, (((n2 * n13) = n12) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n2) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n2)))) → False)) → False) → False) → (n6 = 0)) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n2)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 = 0) → (n8 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n7) → False)) → False) → ((((n7 * n8) + n12) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n2) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n2)))) → False)) → False) → ((∀ n12 : Nat, ((((((∀ n13 : Nat, (((n2 + n13) = (Nat.succ 0)) → False)) → False) → (n9 = 0)) → (((((n1 = 0) → (n9 = 0)) → (((((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n9) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n9) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n9) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n13 * n12) = n1) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = n2) → False)) → False) → (((n1 = 0) → False) → (((∀ n13 : Nat, (((n2 * n13) = n12) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n2) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n2)))) → False)) → False) → False) → (n9 = 0)) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n9) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n2)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n10 = 0) → (n11 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n11) + n12) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n5 = (n8 * n11))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n2)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n2)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n2))))) → (∃ n12 : Nat, (((∃ n13 : Nat, ((n2 + n13) = (Nat.succ 0))) → (n3 = 0)) ∧ ((((n0 * n1) = 0) → (n3 = 0)) ∧ ((∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n3)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n3) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n13)))))))) ∧ ((n13 * n12) = (n0 * n1)))) ∧ ((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = n2)) → ((((n0 * n1) = 0) → False) → ((∃ n13 : Nat, ((n2 * n13) = n12)) → False)))))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n2)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n2)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n2))))) → False) → (n3 = 0))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n2)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n2))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n4) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n4)))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n4)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n4)) ∧ (((n4 * n5) + n12) = (n0 * n1)))))) → (((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n2)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n2)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n2))))) → (∃ n12 : Nat, (((∃ n13 : Nat, ((n2 + n13) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n0 = 0) → (n6 = 0)) ∧ ((∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n6)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n6) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n13)))))))) ∧ ((n13 * n12) = n0))) ∧ ((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = n2)) → (((n0 = 0) → False) → ((∃ n13 : Nat, ((n2 * n13) = n12)) → False)))))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n2)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n2)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n2))))) → False) → (n6 = 0))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n2)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n2))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + n7)))))))) → ((((n7 = 0) → (n8 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n7)) ∧ (((n7 * n8) + n12) = n0))))) → (((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n2)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n2)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n2))))) → (∃ n12 : Nat, (((∃ n13 : Nat, ((n2 + n13) = (Nat.succ 0))) → (n9 = 0)) ∧ (((n1 = 0) → (n9 = 0)) ∧ ((∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n9)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n9) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n9) * n15))) + n13)))))))) ∧ ((n13 * n12) = n1))) ∧ ((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = n2)) → (((n1 = 0) → False) → ((∃ n13 : Nat, ((n2 * n13) = n12)) → False)))))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n2)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n2)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n2))))) → False) → (n9 = 0))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n9)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n2)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n2))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n10)))))))) → ((((n10 = 0) → (n11 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n11) + n12) = n1))))) → (n5 = (n8 * n11))))))))))))))))))))))) :=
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
