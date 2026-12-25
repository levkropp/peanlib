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
  peanis_table% "v n2
v n0
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
* 9 1
= 10 0
imp 11 5
all 12
imp 13 5
imp 14 5
z
s 16
s 17
+ 18 1
v n6
= 19 20
imp 21 5
all 22
imp 23 5
* 3 1
v n7
= 25 26
imp 27 5
all 28
imp 29 5
= 1 17
imp 31 5
= 1 20
imp 32 33
imp 30 34
all 35
imp 36 5
imp 24 37
imp 38 5
+ 26 1
= 40 17
imp 41 5
all 42
imp 43 5
= 9 16
imp 44 45
v n4
= 47 16
imp 48 45
* 17 3
s 50
= 19 51
imp 52 5
all 53
imp 54 5
* 1 51
+ 56 17
= 0 57
imp 58 5
all 59
imp 60 5
imp 61 5
imp 55 62
imp 63 5
s 0
+ 65 1
v n9
= 66 67
imp 68 5
all 69
imp 70 5
s 3
+ 72 1
* 65 9
s 74
= 73 75
imp 76 5
all 77
imp 78 5
* 1 75
+ 80 3
= 47 81
imp 82 5
all 83
imp 84 5
imp 85 5
imp 79 86
imp 87 5
v n12
* 3 89
s 90
+ 91 1
s 65
* 93 9
s 94
= 92 95
imp 96 5
all 97
imp 98 5
* 1 95
+ 100 90
= 47 101
imp 102 5
all 103
imp 104 5
imp 105 5
imp 99 106
imp 107 5
imp 88 108
imp 71 109
all 110
all 111
s 9
+ 113 1
s 26
* 115 3
s 116
= 114 117
imp 118 5
all 119
imp 120 5
* 1 117
+ 122 9
= 0 123
imp 124 5
all 125
imp 126 5
imp 127 5
imp 121 128
imp 129 5
imp 130 5
imp 112 131
imp 132 5
imp 133 5
imp 64 134
imp 135 5
imp 136 5
all 137
imp 138 5
imp 139 5
all 140
imp 141 5
* 1 3
v n5
= 143 144
imp 145 5
imp 142 146
imp 147 5
imp 148 5
all 149
imp 150 5
= 19 26
imp 152 5
all 153
imp 154 5
imp 48 5
* 26 1
= 157 3
imp 158 5
all 159
imp 160 5
imp 161 5
imp 156 162
imp 155 163
imp 164 5
imp 151 165
imp 166 5
imp 167 5
imp 49 168
imp 169 5
imp 170 5
imp 46 171
imp 172 5
imp 173 5
all 174
imp 175 5
imp 39 176
imp 39 5
= 0 16
imp 178 179
imp 180 5
imp 177 181
imp 182 5
= 66 26
imp 184 5
all 185
imp 186 5
v n10
* 3 188
s 189
+ 190 1
= 191 95
imp 192 5
all 193
imp 194 5
+ 100 189
= 47 196
imp 197 5
all 198
imp 199 5
imp 200 5
imp 195 201
imp 202 5
imp 88 203
imp 187 204
all 205
all 206
s 47
+ 208 1
s 144
* 210 3
s 211
= 209 212
imp 213 5
all 214
imp 215 5
* 1 212
+ 217 47
= 0 218
imp 219 5
all 220
imp 221 5
imp 222 5
imp 216 223
imp 224 5
imp 225 5
imp 207 226
imp 227 5
imp 228 5
imp 64 229
imp 230 5
imp 231 5
all 232
imp 233 5
imp 234 5
all 235
imp 236 5
= 3 16
= 1 16
imp 238 239
+ 17 1
= 241 0
imp 242 5
all 243
imp 244 5
= 73 9
imp 246 5
all 247
imp 248 5
* 0 3
+ 250 1
= 251 47
imp 252 5
imp 249 253
imp 254 5
imp 255 5
all 256
imp 257 5
imp 245 258
imp 259 5
imp 240 260
imp 261 5
* 144 1
= 263 3
imp 264 5
all 265
imp 266 5
imp 262 267
imp 237 268
imp 183 269
all 270
all 271
all 272
imp 15 273
imp 8 274
all 275
all 276
all 277"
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
= 70 5
imp 1219 89
all 1220
imp 1221 89
imp 1222 1096
imp 374 1223
all 1224
all 1225
all 1226
= 769 906
imp 1228 89
all 1229
imp 1230 89
+ 911 127
= 17 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1231 1237
imp 1238 89
imp 1239 89
imp 900 1240
imp 1241 89
imp 1242 89
imp 265 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
* 1 127
= 5 1252
imp 1253 89
imp 1080 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1251 1259
all 1260
all 1261
all 1262
= 323 968
imp 1264 89
all 1265
imp 1266 89
+ 973 142
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1267 1273
imp 1274 89
imp 1275 89
imp 1069 1276
imp 1277 89
imp 1278 89
imp 265 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1080 119
imp 1287 1288
all 1289
all 1290
all 1291
all 1292
imp 787 963
all 1294
all 1295
imp 1296 881
imp 1297 89
imp 1298 89
imp 265 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
+ 794 621
= 184 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 963
all 1313
all 1314
* 285 127
s 1316
+ 1317 1
+ 621 142
s 1319
* 1320 5
s 1321
= 1318 1322
imp 1323 89
all 1324
imp 1325 89
* 1 1322
+ 1327 1316
= 17 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1326 1333
imp 1334 89
imp 1335 89
imp 1315 1336
imp 1337 89
imp 1338 89
imp 265 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1307 1347
all 1348
all 1349
imp 892 1350
all 1351
all 1352
all 1353
= 184 794
imp 1355 89
all 1356
imp 1357 89
imp 1358 963
all 1359
all 1360
* 893 5
s 1362
= 323 1363
imp 1364 89
all 1365
imp 1366 89
* 1 1363
+ 1368 142
= 17 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1367 1374
imp 1375 89
imp 1376 89
imp 1361 1377
imp 1378 89
imp 1379 89
imp 265 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 993 1222
imp 1388 1389
imp 147 1390
all 1391
all 1392
all 1393
all 1394
all 1395
* 462 1
= 1397 163
imp 1398 89
all 1399
imp 1400 89
imp 1401 1222
imp 1005 1402
all 1403
all 1404
all 1405
= 250 285
imp 1407 89
all 1408
imp 1409 89
v n10
* 5 1411
s 1412
+ 1413 1
= 1414 291
imp 1415 89
all 1416
imp 1417 89
+ 296 1412
= 142 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1418 1424
imp 1425 89
imp 284 1426
imp 947 1427
all 1428
all 1429
imp 1430 982
imp 1431 89
imp 1432 89
imp 265 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 994
all 1442
* 285 1
= 1444 5
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
= 184 827
imp 1450 89
all 1451
imp 1452 89
imp 1453 1427
all 1454
all 1455
s 628
* 1457 5
s 1458
= 769 1459
imp 1460 89
all 1461
imp 1462 89
* 1 1459
+ 1464 127
= 17 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1463 1470
imp 1471 89
imp 1472 89
imp 1456 1473
imp 1474 89
imp 1475 89
imp 265 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 606
all 1485
= 143 17
imp 1487 89
all 1488
imp 1489 89
imp 1486 1490
imp 1490 1486
imp 1492 89
imp 1491 1493
imp 1494 89
imp 1449 1495
imp 1443 1496
imp 1005 1497
imp 1410 1498
all 1499
all 1500
all 1501
all 1502
all 1503
+ 285 1
= 1505 51
imp 1506 89
all 1507
imp 1508 89
imp 1509 942
imp 1049 942
imp 1358 1427
all 1512
all 1513
= 769 1363
imp 1515 89
all 1516
imp 1517 89
+ 1368 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 1526 89
imp 1514 1527
imp 1528 89
imp 1529 89
imp 265 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 1 17
= 1539 142
imp 1540 89
imp 1538 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
= 1444 17
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1092 1551
imp 1410 1552
imp 1553 89
imp 1546 1554
imp 1555 89
imp 1556 89
imp 1511 1557
imp 1558 89
imp 1559 89
imp 1510 1560
imp 1561 89
imp 993 994
imp 1562 1563
all 1564
all 1565
all 1566
all 1567
all 1568
all 1563
imp 1022 1570
all 1571
all 1572
all 1573
all 1574
imp 1022 1013
all 1576
all 1577
all 1578
all 1579
imp 993 606
all 1581
imp 1022 1582
all 1583
all 1584
all 1585
all 1586
= 0 0
imp 1588 940
= 64 0
imp 1590 89
imp 1080 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1588 89
imp 1597 1097
imp 1091 1598
imp 1599 89
imp 1596 1600
imp 1601 89
imp 1602 89
imp 1589 1603
imp 1604 89
imp 1605 89
imp 1048 1606
imp 1607 89
imp 1608 940
all 1609
all 1610
all 1611
imp 1022 941
all 1613
all 1614
all 1615
all 1616
+ 621 1
= 1618 51
imp 1619 89
all 1620
imp 1621 89
imp 1622 1049
= 142 0
imp 1624 1049
v n11
* 5 1626
s 1627
+ 1628 1
= 1629 291
imp 1630 89
all 1631
imp 1632 89
+ 296 1627
= 142 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1633 1639
imp 1640 89
imp 284 1641
imp 1453 1642
all 1643
all 1644
imp 1645 1473
imp 1646 89
imp 1647 89
imp 265 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
= 1252 285
imp 1657 89
imp 1656 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
= 250 621
imp 1664 89
all 1665
imp 1666 89
imp 1624 89
* 621 1
= 1669 127
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1668 1674
imp 1667 1675
imp 1676 89
imp 1663 1677
imp 1678 89
imp 1679 89
imp 1625 1680
imp 1681 89
imp 1682 89
imp 1623 1683
imp 1684 89
imp 1622 940
imp 1624 940
imp 947 1642
all 1688
all 1689
imp 1690 982
imp 1691 89
imp 1692 89
imp 265 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
= 64 285
imp 1702 89
imp 1701 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
= 1669 5
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1668 1713
imp 1667 1714
imp 1715 89
imp 1708 1716
imp 1717 89
imp 1718 89
imp 1687 1719
imp 1720 89
imp 1721 89
imp 1686 1722
imp 1723 89
= 127 5
imp 1724 1725
imp 1685 1726
all 1727
all 1728
all 1729
all 1730
all 1731
all 1732
imp 1222 89
imp 1025 206
all 1735
imp 1734 1736
all 1737
all 1738
imp 397 89
imp 1117 206
all 1741
imp 1740 1742
all 1743
all 1744
= 1 127
imp 1036 1746
imp 606 1747
all 1748
imp 1749 89
imp 1091 1750
imp 1751 89
imp 939 942
imp 1624 942
imp 1361 1527
imp 1755 89
imp 1756 89
imp 265 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 1703
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1668 1011
imp 1004 1771
imp 1772 89
imp 1770 1773
imp 1774 89
imp 1775 89
imp 1754 1776
imp 1777 89
imp 1778 89
imp 1753 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1752 1784
imp 1752 89
imp 1786 940
imp 1787 89
imp 1785 1788
imp 1789 89
imp 892 606
imp 1790 1791
all 1792
all 1793
all 1794
all 1795
= 769 285
imp 1797 89
all 1798
imp 1799 89
* 142 127
+ 1801 17
= 1802 285
imp 1803 89
imp 1800 1804
imp 1805 89
= 7 285
imp 1807 89
all 1808
imp 1809 89
* 142 5
+ 1811 1
= 1812 285
imp 1813 89
imp 1810 1814
imp 1815 89
= 17 1
imp 1817 89
imp 1725 1818
imp 1819 89
imp 1816 1820
imp 1806 1821
all 1822
all 1823
all 1824
all 1825
all 1826
all 1827
imp 942 206
+ 163 1
= 1830 142
imp 1831 89
imp 1145 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 602 1837
imp 1838 89
imp 1829 1839
imp 1840 89
imp 1841 119
imp 1157 1842
all 1843
all 1844
all 1845
all 1846
imp 892 361
all 1848
all 1849
imp 361 1850
all 1851
imp 1790 1848
all 1853
all 1854
all 1855
all 1856
= 1 142
imp 1036 1858
imp 481 1859
all 1860
imp 1861 89
imp 1004 1862
imp 1863 89
imp 1509 1049
= 285 0
imp 1866 1049
= 64 621
imp 1868 89
imp 1484 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1866 89
imp 1875 1449
imp 1410 1876
imp 1877 89
imp 1874 1878
imp 1879 89
imp 1880 89
imp 1867 1881
imp 1882 89
imp 1883 89
imp 1865 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1864 1889
imp 1864 89
imp 1891 942
imp 1892 89
imp 1890 1893
imp 1894 89
= 1128 285
imp 1896 89
imp 532 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 332 1902
imp 1903 89
imp 1163 1904
imp 1905 89
imp 1906 603
imp 1287 1907
imp 1895 1908
all 1909
all 1910
all 1911
all 1912
all 1913
imp 1906 1858
imp 1287 1915
imp 1895 1916
all 1917
all 1918
all 1919
imp 1740 1920
all 1921
all 1922
imp 1724 89
all 1924
imp 1925 89
imp 1926 1037
all 1927
imp 1022 1928
all 1929
all 1930
all 1931
all 1932
imp 231 89
all 1934
imp 1935 89
imp 1936 206
all 1937
imp 397 397
imp 102 1939
all 1940
imp 1941 89
imp 92 1942
imp 1943 89
imp 1944 89
imp 102 1945
imp 1946 89
all 1947
imp 942 1746
+ 370 5
= 1950 142
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 532 1955
imp 1956 89
imp 602 1957
imp 1958 89
imp 1949 1959
imp 1960 89
imp 1132 1961
all 1962
all 1963
all 1964
all 1965
imp 940 1037
+ 70 5
= 1968 127
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 349 1973
imp 1974 89
imp 332 1975
imp 1976 89
imp 1967 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
all 1982
all 1983
imp 525 397
imp 606 1985
all 1986
imp 1987 89
imp 397 1988
imp 1989 89
imp 1990 89
imp 525 1991
imp 1992 89
imp 606 397
imp 525 1994
all 1995
imp 1996 89
imp 525 1997
imp 1998 89
imp 1999 89
imp 397 2000
imp 2001 89
imp 1993 2002
all 2003
all 2004
all 2005
= 370 18
imp 2007 89
all 2008
imp 2009 89
imp 2010 1096
imp 374 2011
all 2012
all 2013
all 2014
imp 2010 374
imp 1096 2016
all 2017
all 2018
all 2019
+ 17 163
+ 0 370
= 2021 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 1222
all 2030
all 2031
* 285 5
+ 142 2033
+ 127 1444
= 2034 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
+ 127 2033
+ 17 1444
= 2043 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
= 2034 2044
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2051 2058
imp 2042 2059
all 2060
all 2061
all 2062
all 2063
+ 127 1811
+ 17 1006
= 2065 2066
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
+ 17 1811
+ 127 1006
= 2074 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2073 2082
all 2083
all 2084
all 2085
= 1006 127
imp 2087 89
all 2088
imp 2089 89
imp 2073 2051
imp 2090 2091
all 2092
all 2093
all 2094
all 2095
imp 1222 2029
all 2097
all 2098
imp 481 397
imp 606 2100
all 2101
imp 2102 89
imp 606 2103
imp 2104 89
imp 2105 89
imp 525 2106
imp 2107 89
imp 525 2100
all 2109
imp 2110 89
imp 606 2111
imp 2112 89
imp 2113 89
imp 397 2114
imp 2115 89
imp 2108 2116
imp 2042 2117
all 2118
all 2119
all 2120
all 2121
imp 1961 1132
imp 1157 2123
imp 602 2124
all 2125
all 2126
all 2127
all 2128
imp 1961 1129
imp 1157 2130
all 2131
all 2132
all 2133
all 2134
+ 142 370
= 2021 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 1979 2143
all 2144
all 2145
all 2146
= 5 17
imp 1049 2148
= 184 142
imp 2150 89
all 2151
imp 2152 89
+ 1006 17
= 2154 127
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2153 2159
imp 2160 89
imp 473 2161
imp 2162 89
imp 2149 2163
imp 2164 89
imp 481 1994
all 2166
imp 2167 89
imp 525 2168
imp 2169 89
imp 2170 89
imp 606 2171
imp 2172 89
imp 2116 2173
imp 2165 2174
all 2175
all 2176
all 2177
all 2178
imp 1993 89
all 2180
imp 2181 89
imp 488 2182
all 2183
all 2184
all 2185
all 2182
all 2187
imp 1222 1401
all 2189
all 2190
all 2191
= 370 285
imp 2193 89
all 2194
imp 2195 89
= 370 142
imp 2197 89
all 2198
imp 2199 89
= 59 621
imp 2201 89
all 2202
imp 2203 89
imp 481 606
imp 2204 2205
all 2206
imp 2207 89
imp 2200 2208
imp 2209 89
imp 2210 89
imp 2196 2211
imp 2212 89
* 17 285
= 59 2214
imp 2215 89
all 2216
imp 2217 89
* 17 142
= 59 2219
imp 2220 89
all 2221
imp 2222 89
* 17 127
= 59 2224
imp 2225 89
all 2226
imp 2227 89
imp 2223 2228
imp 2218 2229
imp 2213 2230
all 2231
all 2232
all 2233
all 2234
all 2235
imp 119 1222
all 2237
all 2238
imp 397 1035
imp 525 2240
all 2241
= 55 17
imp 2243 89
all 2244
imp 2245 89
= 59 51
imp 2247 89
all 2248
imp 2249 89
imp 397 2250
imp 525 2251
all 2252
imp 2253 89
imp 97 2254
imp 2255 89
imp 2256 89
imp 2246 2257
imp 2258 89
imp 2242 2259
all 2260
all 2261
imp 525 1035
imp 397 2263
all 2264
= 59 462
imp 2266 89
all 2267
imp 2268 89
imp 2269 525
imp 525 2269
imp 2271 89
imp 2270 2272
imp 2273 89
imp 2265 2274
all 2275
all 2276
all 2277
imp 606 1035
imp 397 2279
all 2280
imp 2269 397
imp 397 2269
imp 2283 89
imp 2282 2284
imp 2285 89
imp 2281 2286
all 2287
all 2288
all 2289
imp 374 89
imp 378 89
imp 1097 2292
imp 2291 2293
imp 1752 2294
all 2295
all 2296
all 2297
= 250 628
imp 2299 89
all 2300
imp 2301 89
= 59 794
imp 2303 89
all 2304
imp 2305 89
= 1 628
imp 1036 2307
imp 2306 2308
all 2309
imp 2310 89
imp 2302 2311
imp 2312 89
+ 628 1
= 2314 51
imp 2315 89
all 2316
imp 2317 89
imp 2318 1049
v n12
* 5 2320
s 2321
+ 2322 1
= 2323 291
imp 2324 89
all 2325
imp 2326 89
+ 296 2321
= 142 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2327 2333
imp 2334 89
imp 284 2335
imp 1453 2336
all 2337
all 2338
imp 2339 1473
imp 2340 89
imp 2341 89
imp 265 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
= 1539 621
imp 2351 89
imp 2350 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
* 628 1
= 2358 17
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 1875 2363
imp 2302 2364
imp 2365 89
imp 2357 2366
imp 2367 89
imp 2368 89
imp 1867 2369
imp 2370 89
imp 2371 89
imp 2319 2372
imp 2373 89
imp 2318 942
imp 1358 2336
all 2376
all 2377
imp 2378 1527
imp 2379 89
imp 2380 89
imp 265 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 1703
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
= 2358 5
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 1668 2399
imp 2302 2400
imp 2401 89
imp 2394 2402
imp 2403 89
imp 2404 89
imp 1754 2405
imp 2406 89
imp 2407 89
imp 2375 2408
imp 2409 89
+ 127 17
= 2411 0
imp 2318 2412
* 285 142
= 2414 0
imp 2415 2412
+ 827 794
= 184 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 2336
all 2422
all 2423
+ 628 621
s 2425
* 2426 5
s 2427
= 769 2428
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
imp 265 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
* 1 69
* 621 285
= 2454 2455
imp 2456 89
imp 2453 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2415 89
= 2358 69
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2463 2468
imp 2302 2469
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
imp 2374 2480
imp 1668 2481
imp 1875 2482
imp 2313 2483
all 2484
all 2485
all 2486
all 2487
all 2488
all 2489
all 2490
imp 940 89
imp 2415 1049
= 64 2455
imp 2494 89
imp 2350 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2463 2399
imp 2302 2501
imp 2502 89
imp 2500 2503
imp 2504 89
imp 2505 89
imp 2493 2506
imp 2507 89
imp 2508 89
imp 2319 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 1866 942
imp 2389 1869
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 1875 2399
imp 2302 2521
imp 2522 89
imp 2520 2523
imp 2524 89
imp 2525 89
imp 2515 2526
imp 2527 89
imp 2528 89
imp 2375 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2318 940
imp 947 2336
all 2536
all 2537
imp 2538 982
imp 2539 89
imp 2540 89
imp 265 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 1703
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 2402
imp 2555 89
imp 2556 89
imp 1687 2557
imp 2558 89
imp 2559 89
imp 2535 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
= 17 8
imp 2565 2566
imp 2534 2567
imp 2514 2568
all 2569
all 2570
all 2571
imp 207 2572
imp 2492 2573
imp 1752 2574
all 2575
all 2576
all 2577
= 59 628
imp 2579 89
all 2580
imp 2581 89
= 1 621
imp 1036 2583
imp 2582 2584
all 2585
imp 2586 89
imp 1667 2587
imp 2588 89
imp 2589 2514
imp 2589 89
imp 2591 942
imp 2592 89
imp 2590 2593
imp 2594 89
imp 2589 2534
imp 2591 940
imp 2597 89
imp 2596 2598
imp 2599 89
imp 2589 2565
imp 2591 206
imp 2602 89
imp 2601 2603
imp 2604 89
imp 2605 2566
imp 2600 2606
imp 2595 2607
all 2608
all 2609
all 2610
imp 207 2611
imp 2492 2612
all 2613
all 2614
all 2615
imp 1906 206
imp 1287 2617
imp 1895 2618
imp 1624 2619
all 2620
all 2621
all 2622
all 2623
all 2624
= 250 1411
imp 2626 89
all 2627
imp 2628 89
= 59 1626
imp 2630 89
all 2631
imp 2632 89
= 1 1411
imp 1036 2634
imp 2633 2635
all 2636
imp 2637 89
imp 2629 2638
imp 2639 89
+ 1626 1
= 2641 51
imp 2642 89
all 2643
imp 2644 89
= 827 0
imp 2645 2646
* 2320 1626
= 2648 0
imp 2649 2646
v n15
= 184 2651
imp 2652 89
all 2653
imp 2654 89
v n16
* 5 2656
s 2657
+ 2658 1
= 2659 291
imp 2660 89
all 2661
imp 2662 89
+ 296 2657
= 142 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2663 2669
imp 2670 89
imp 284 2671
imp 2655 2672
all 2673
all 2674
v n13
s 2676
* 2677 5
s 2678
= 769 2679
imp 2680 89
all 2681
imp 2682 89
* 1 2679
+ 2684 127
= 17 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2683 2690
imp 2691 89
imp 2692 89
imp 2675 2693
imp 2694 89
imp 2695 89
imp 265 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
* 2676 2320
= 64 2705
imp 2706 89
imp 2704 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
= 250 1626
imp 2713 89
all 2714
imp 2715 89
imp 2649 89
* 1626 1
= 2718 5
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2717 2723
imp 2716 2724
imp 2725 89
imp 2712 2726
imp 2727 89
imp 2728 89
imp 2650 2729
imp 2730 89
imp 2731 89
imp 2647 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2640 2737
imp 2640 89
= 794 0
imp 2739 2740
imp 2741 89
imp 2738 2742
imp 2743 89
= 184 2676
imp 2745 89
all 2746
imp 2747 89
v n14
* 5 2749
s 2750
+ 2751 1
= 2752 291
imp 2753 89
all 2754
imp 2755 89
+ 296 2750
= 142 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2756 2762
imp 2763 89
imp 284 2764
imp 2748 2765
all 2766
all 2767
s 1411
+ 2769 1
s 1626
* 2771 5
s 2772
= 2770 2773
imp 2774 89
all 2775
imp 2776 89
* 1 2773
+ 2778 1411
= 17 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2777 2784
imp 2785 89
imp 2786 89
imp 2768 2787
imp 2788 89
imp 2789 89
imp 265 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
= 628 0
= 621 0
imp 2799 2800
= 328 794
imp 2802 89
all 2803
imp 2804 89
= 7 827
imp 2806 89
all 2807
imp 2808 89
* 794 628
+ 2810 1
= 2811 2648
imp 2812 89
imp 2809 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2805 2818
imp 2819 89
imp 2801 2820
imp 2821 89
imp 2645 2800
= 2320 0
imp 2824 2800
= 184 2320
imp 2826 89
all 2827
imp 2828 89
imp 2829 2672
all 2830
all 2831
* 2769 5
s 2833
= 769 2834
imp 2835 89
all 2836
imp 2837 89
* 1 2834
+ 2839 127
= 17 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2838 2845
imp 2846 89
imp 2847 89
imp 2832 2848
imp 2849 89
imp 2850 89
imp 265 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
= 64 2676
imp 2860 89
imp 2859 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2824 89
imp 2867 2723
imp 2716 2868
imp 2869 89
imp 2866 2870
imp 2871 89
imp 2872 89
imp 2825 2873
imp 2874 89
imp 2875 89
imp 2823 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2640 2881
imp 2739 1866
imp 2883 89
imp 2882 2884
imp 2885 89
= 184 1411
imp 2887 89
all 2888
imp 2889 89
imp 2890 2765
all 2891
all 2892
+ 1457 1
s 794
* 2895 5
s 2896
= 2894 2897
imp 2898 89
all 2899
imp 2900 89
* 1 2897
+ 2902 628
= 17 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2901 2908
imp 2909 89
imp 2910 89
imp 2893 2911
imp 2912 89
imp 2913 89
imp 265 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
= 328 285
imp 2923 89
all 2924
imp 2925 89
= 7 621
imp 2927 89
all 2928
imp 2929 89
+ 2414 1
= 2931 2320
imp 2932 89
imp 2930 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2926 2938
imp 2939 89
imp 1625 2940
imp 2941 89
imp 2645 1049
= 1626 0
imp 2944 1049
imp 1453 2672
all 2946
all 2947
imp 2948 1473
imp 2949 89
imp 2950 89
imp 265 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
= 64 2320
imp 2960 89
imp 2959 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2944 89
imp 2967 2723
imp 2716 2968
imp 2969 89
imp 2966 2970
imp 2971 89
imp 2972 89
imp 2945 2973
imp 2974 89
imp 2975 89
imp 2943 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2640 2981
imp 2739 942
imp 2983 89
imp 2982 2984
imp 2985 89
imp 947 2765
all 2987
all 2988
imp 2989 1276
imp 2990 89
imp 2991 89
imp 265 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
= 1128 1626
imp 3001 89
imp 532 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 332 3007
imp 3008 89
imp 1163 3009
imp 3010 89
= 621 370
imp 3011 3012
imp 3000 3013
imp 2986 3014
imp 2942 3015
imp 2922 3016
imp 2886 3017
imp 2822 3018
imp 2798 3019
imp 2744 3020
all 3021
all 3022
all 3023
all 3024
all 3025
all 3026
all 3027
all 3028
all 3029
all 3030
all 3031
all 3032
+ 794 1
= 3034 51
imp 3035 89
all 3036
imp 3037 89
imp 3038 2800
imp 2646 2800
* 5 2676
s 3041
+ 3042 1
= 3043 291
imp 3044 89
all 3045
imp 3046 89
+ 296 3041
= 142 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3047 3053
imp 3054 89
imp 284 3055
imp 2829 3056
all 3057
all 3058
imp 3059 2848
imp 3060 89
imp 3061 89
imp 265 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
= 64 1411
imp 3071 89
imp 3070 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
= 250 794
imp 3078 89
all 3079
imp 3080 89
imp 2646 89
* 794 1
= 3083 5
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3082 3088
imp 3081 3089
imp 3090 89
imp 3077 3091
imp 3092 89
imp 3093 89
imp 3040 3094
imp 3095 89
imp 3096 89
imp 3039 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 2313 3102
imp 2313 89
imp 3104 1866
imp 3105 89
imp 3103 3106
imp 3107 89
imp 2890 1642
all 3109
all 3110
imp 3111 2911
imp 3112 89
imp 3113 89
imp 265 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
= 2931 827
imp 3123 89
imp 2930 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 2926 3129
imp 3130 89
imp 1625 3131
imp 3132 89
imp 3038 1049
imp 2740 1049
imp 1453 3056
all 3136
all 3137
imp 3138 1473
imp 3139 89
imp 3140 89
imp 265 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
= 64 827
imp 3150 89
imp 3149 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 2740 89
imp 3157 3088
imp 3081 3158
imp 3159 89
imp 3156 3160
imp 3161 89
imp 3162 89
imp 3135 3163
imp 3164 89
imp 3165 89
imp 3134 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 2313 3171
imp 3104 942
imp 3173 89
imp 3172 3174
imp 3175 89
imp 1690 1276
imp 3177 89
imp 3178 89
imp 265 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
= 1128 794
imp 3188 89
imp 532 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 332 3194
imp 3195 89
imp 1163 3196
imp 3197 89
imp 3198 1010
imp 3187 3199
imp 3176 3200
imp 3133 3201
imp 3122 3202
imp 3108 3203
all 3204
all 3205
all 3206
all 3207
all 3208
all 3209
all 3210
imp 1222 3211
all 3212
all 3213
imp 3038 940
imp 2800 940
imp 947 3056
all 3217
all 3218
imp 3219 982
imp 3220 89
imp 3221 89
imp 265 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
= 64 628
imp 3231 89
imp 3230 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 2800 89
imp 3238 3088
imp 3081 3239
imp 3240 89
imp 3237 3241
imp 3242 89
imp 3243 89
imp 3216 3244
imp 3245 89
imp 3246 89
imp 3215 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 2313 3252
imp 3104 206
imp 3254 89
imp 3253 3255
imp 3256 89
imp 3257 89
all 3258
imp 2799 940
= 64 794
imp 3261 89
imp 1080 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 2799 89
imp 3268 1097
imp 1091 3269
imp 3270 89
imp 3267 3271
imp 3272 89
imp 3273 89
imp 3260 3274
imp 3275 89
imp 3276 89
imp 1048 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 1043 3282
imp 3283 1115
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
hyp
spec 1121 142 3289
spec 3288 285 3290
= 1669 17
imp 3292 89
all 3293
imp 3294 89
imp 787 2336
all 3296
all 3297
imp 3298 881
imp 3299 89
imp 3300 89
imp 265 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 787 3056
all 3312
all 3313
imp 3314 881
imp 3315 89
imp 3316 89
imp 265 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
spec 1126 621 3289
spec 3328 1 3329
= 2358 127
imp 3331 89
all 3332
imp 3333 89
imp 3198 89
all 3335
= 1128 827
imp 3337 89
imp 532 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 332 3343
imp 3344 89
imp 1163 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
spec 1171 621 3289
spec 3350 1 3351
= 3083 142
imp 3353 89
all 3354
imp 3355 89
imp 3219 1276
imp 3357 89
imp 3358 89
imp 265 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
= 250 827
imp 3368 89
all 3369
imp 3370 89
= 59 1411
imp 3372 89
all 3373
imp 3374 89
= 1 827
imp 1036 3376
imp 3375 3377
all 3378
imp 3379 89
imp 3371 3380
imp 3381 89
+ 1411 1
= 3383 51
imp 3384 89
all 3385
imp 3386 89
imp 3387 1049
* 5 2651
s 3389
+ 3390 1
= 3391 291
imp 3392 89
all 3393
imp 3394 89
+ 296 3389
= 142 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
imp 284 3403
imp 1453 3404
all 3405
all 3406
imp 3407 1473
imp 3408 89
imp 3409 89
imp 265 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 3151
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
* 1411 1
= 3424 5
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3157 3429
imp 2629 3430
imp 3431 89
imp 3423 3432
imp 3433 89
imp 3434 89
imp 3135 3435
imp 3436 89
imp 3437 89
imp 3388 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3382 3443
imp 3382 89
imp 3445 942
imp 3446 89
imp 3444 3447
imp 3448 89
imp 2645 1624
imp 2646 1624
imp 2890 2672
all 3452
all 3453
= 769 2897
imp 3455 89
all 3456
imp 3457 89
+ 2902 127
= 17 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3458 3464
imp 3465 89
imp 3466 89
imp 3454 3467
imp 3468 89
imp 3469 89
imp 265 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 3072
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3082 2723
imp 2716 3484
imp 3485 89
imp 3483 3486
imp 3487 89
imp 3488 89
imp 3451 3489
imp 3490 89
imp 3491 89
imp 3450 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 2640 3497
imp 2739 1049
imp 3499 89
imp 3498 3500
imp 3501 89
imp 1358 2765
all 3503
all 3504
+ 667 1
= 3506 1363
imp 3507 89
all 3508
imp 3509 89
+ 1368 285
= 17 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3510 3516
imp 3517 89
imp 3518 89
imp 3505 3519
imp 3520 89
imp 3521 89
imp 265 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
= 1830 827
imp 3531 89
imp 1145 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 602 3537
imp 3538 89
imp 1829 3539
imp 3540 89
= 1 794
imp 3541 3542
imp 3530 3543
imp 3502 3544
= 59 2320
imp 3546 89
all 3547
imp 3548 89
= 1 1626
imp 1036 3550
imp 3549 3551
all 3552
imp 3553 89
imp 2716 3554
imp 3555 89
+ 2320 1
= 3557 51
imp 3558 89
all 3559
imp 3560 89
imp 3561 1866
= 1411 0
imp 3563 1866
= 184 1626
imp 3565 89
all 3566
imp 3567 89
v n17
* 5 3569
s 3570
+ 3571 1
= 3572 291
imp 3573 89
all 3574
imp 3575 89
+ 296 3570
= 142 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3576 3582
imp 3583 89
imp 284 3584
imp 3568 3585
all 3586
all 3587
s 827
* 3589 5
s 3590
= 769 3591
imp 3592 89
all 3593
imp 3594 89
* 1 3591
+ 3596 127
= 17 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3595 3602
imp 3603 89
imp 3604 89
imp 3588 3605
imp 3606 89
imp 3607 89
imp 265 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
= 64 1626
imp 3617 89
imp 3616 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
= 250 2320
imp 3624 89
all 3625
imp 3626 89
imp 3563 89
* 2320 1
= 3629 5
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 3628 3634
imp 3627 3635
imp 3636 89
imp 3623 3637
imp 3638 89
imp 3639 89
imp 3564 3640
imp 3641 89
imp 3642 89
imp 3562 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3556 3648
imp 3556 89
imp 3650 1624
imp 3651 89
imp 3649 3652
imp 3653 89
= 323 1459
imp 3655 89
all 3656
imp 3657 89
+ 1464 142
= 17 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3658 3664
imp 3665 89
imp 3666 89
imp 3407 3667
imp 3668 89
imp 3669 89
imp 265 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
= 1128 1411
imp 3679 89
imp 532 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 332 3685
imp 3686 89
imp 1163 3687
imp 3688 89
imp 3689 3376
imp 3678 3690
imp 3654 3691
all 3692
= 59 2676
imp 3694 89
all 3695
imp 3696 89
= 1 2320
imp 1036 3698
imp 3697 3699
all 3700
imp 3701 89
imp 3627 3702
imp 3703 89
+ 2676 1
= 3705 51
imp 3706 89
all 3707
imp 3708 89
imp 3709 1049
v n18
* 5 3711
s 3712
+ 3713 1
= 3714 291
imp 3715 89
all 3716
imp 3717 89
+ 296 3712
= 142 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 284 3726
imp 1453 3727
all 3728
all 3729
imp 3730 1473
imp 3731 89
imp 3732 89
imp 265 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 2961
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
= 250 2676
imp 3747 89
all 3748
imp 3749 89
* 2676 1
= 3751 5
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 2967 3756
imp 3750 3757
imp 3758 89
imp 3746 3759
imp 3760 89
imp 3761 89
imp 2945 3762
imp 3763 89
imp 3764 89
imp 3710 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3704 3770
imp 3704 89
imp 3772 942
imp 3773 89
imp 3771 3774
imp 3775 89
imp 947 2672
all 3777
all 3778
imp 3779 1276
imp 3780 89
imp 3781 89
imp 265 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3011 2634
imp 3790 3791
imp 3776 3792
all 3793
all 3794
* 827 1
= 3796 794
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
= 59 827
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 2824 1049
imp 1484 2861
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 2867 1449
imp 1410 3813
imp 3814 89
imp 3812 3815
imp 3816 89
imp 3817 89
imp 3807 3818
imp 3819 89
imp 3820 89
imp 1865 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 1864 3826
imp 3827 1893
imp 3828 89
= 1128 2320
imp 3830 89
imp 532 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 332 3836
imp 3837 89
imp 1163 3838
imp 3839 89
imp 3840 3550
imp 1287 3841
imp 3829 3842
all 3843
all 3844
all 3845
imp 3806 3846
spec 1922 628 3289
spec 3847 794 3848
mp 3801 3849 3289
spec 3795 17 3850
spec 3693 5 3851
spec 3545 1 3852
mp 3449 3853 3289
mp 3367 3854 3289
mp 3198 3855 3289
= 2931 628
imp 3857 89
imp 2930 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 2926 3863
imp 3864 89
imp 1625 3865
imp 3866 89
imp 2890 3056
all 3868
all 3869
imp 3870 2911
imp 3871 89
imp 3872 89
imp 265 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3387 2800
imp 2829 3404
all 3883
all 3884
imp 3885 2848
imp 3886 89
imp 3887 89
imp 265 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 3262
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3268 3429
imp 2629 3902
imp 3903 89
imp 3901 3904
imp 3905 89
imp 3906 89
imp 2801 3907
imp 3908 89
imp 3909 89
imp 3882 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3382 3915
imp 3445 1866
imp 3917 89
imp 3916 3918
imp 3919 89
= 1146 827
imp 3921 89
imp 1145 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 602 3927
imp 3928 89
imp 943 3929
imp 3930 89
imp 2645 2799
imp 2740 2799
imp 2748 2672
all 3934
all 3935
= 769 2773
imp 3937 89
all 3938
imp 3939 89
+ 2778 127
= 17 3941
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 3940 3946
imp 3947 89
imp 3948 89
imp 3936 3949
imp 3950 89
imp 3951 89
imp 265 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 3151
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3157 2723
imp 2716 3966
imp 3967 89
imp 3965 3968
imp 3969 89
imp 3970 89
imp 3933 3971
imp 3972 89
imp 3973 89
imp 3932 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 2640 3979
imp 2739 2800
imp 3981 89
imp 3980 3982
imp 3983 89
imp 3568 2765
all 3985
all 3986
+ 2895 1
= 3988 3591
imp 3989 89
all 3990
imp 3991 89
+ 3596 794
= 17 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 3992 3998
imp 3999 89
imp 4000 89
imp 3987 4001
imp 4002 89
imp 4003 89
imp 265 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 1866 206
= 328 621
imp 4014 89
all 4015
imp 4016 89
= 7 628
imp 4018 89
all 4019
imp 4020 89
* 621 5
+ 4022 1
= 4023 794
imp 4024 89
imp 4021 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4017 4030
imp 4031 89
imp 4013 4032
imp 4033 89
imp 4034 1222
imp 4012 4035
imp 3984 4036
imp 3931 4037
imp 3530 4038
imp 3502 4039
+ 893 1
= 4041 1459
imp 4042 89
all 4043
imp 4044 89
+ 1464 621
= 17 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4045 4051
imp 4052 89
imp 4053 89
imp 3407 4054
imp 4055 89
imp 4056 89
imp 265 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
+ 1801 1
= 4066 1411
imp 4067 89
imp 1810 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 473 4073
imp 4074 89
imp 1511 4075
imp 4076 89
imp 3561 2740
imp 2646 2740
= 184 2749
imp 4080 89
all 4081
imp 4082 89
imp 4083 3585
all 4084
all 4085
s 2320
* 4087 5
s 4088
= 769 4089
imp 4090 89
all 4091
imp 4092 89
* 1 4089
+ 4094 127
= 17 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4093 4100
imp 4101 89
imp 4102 89
imp 4086 4103
imp 4104 89
imp 4105 89
imp 265 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 3072
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 3082 3634
imp 3627 4120
imp 4121 89
imp 4119 4122
imp 4123 89
imp 4124 89
imp 4079 4125
imp 4126 89
imp 4127 89
imp 4078 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 3556 4133
imp 3650 2799
imp 4135 89
imp 4134 4136
imp 4137 89
= 323 2834
imp 4139 89
all 4140
imp 4141 89
+ 2839 142
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4142 4148
imp 4149 89
imp 4150 89
imp 3885 4151
imp 4152 89
imp 4153 89
imp 265 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 3347 1096
imp 4162 4163
imp 4138 4164
imp 4077 4165
imp 4065 4166
imp 3654 4167
all 4168
imp 3709 2800
imp 2944 2800
imp 2829 3727
all 4172
all 4173
imp 4174 2848
imp 4175 89
imp 4176 89
imp 265 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 2961
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 3759
imp 4191 89
imp 4192 89
imp 4171 4193
imp 4194 89
imp 4195 89
imp 4170 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 3704 4201
imp 3772 1866
imp 4203 89
imp 4202 4204
imp 4205 89
imp 3454 2911
imp 4207 89
imp 4208 89
imp 265 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
= 2931 1626
imp 4218 89
imp 2930 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 2926 4224
imp 4225 89
imp 1625 4226
imp 4227 89
imp 3563 1049
imp 3741 3618
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 3628 3756
imp 3750 4235
imp 4236 89
imp 4234 4237
imp 4238 89
imp 4239 89
imp 4229 4240
imp 4241 89
imp 4242 89
imp 3710 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 3704 4248
imp 4249 3774
imp 4250 89
imp 3689 1010
imp 3790 4252
imp 4251 4253
imp 4228 4254
imp 4217 4255
imp 4206 4256
all 4257
all 4258
= 59 2749
imp 4260 89
all 4261
imp 4262 89
= 1 2676
imp 1036 4264
imp 4263 4265
all 4266
imp 4267 89
imp 3750 4268
imp 4269 89
+ 2749 1
= 4271 51
imp 4272 89
all 4273
imp 4274 89
imp 4275 2799
imp 2824 2799
v n19
* 5 4278
s 4279
+ 4280 1
= 4281 291
imp 4282 89
all 4283
imp 4284 89
+ 296 4279
= 142 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4285 4291
imp 4292 89
imp 284 4293
imp 2748 4294
all 4295
all 4296
imp 4297 3949
imp 4298 89
imp 4299 89
imp 265 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 2861
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
= 250 2749
imp 4314 89
all 4315
imp 4316 89
* 2749 1
= 4318 5
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 2867 4323
imp 4317 4324
imp 4325 89
imp 4313 4326
imp 4327 89
imp 4328 89
imp 4277 4329
imp 4330 89
imp 4331 89
imp 4276 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4270 4337
imp 4270 89
imp 4339 2800
imp 4340 89
imp 4338 4341
imp 4342 89
imp 3588 4001
imp 4344 89
imp 4345 89
imp 265 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
* 621 142
+ 4355 1
= 4356 2320
imp 4357 89
imp 4021 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4017 4363
imp 4364 89
imp 1867 4365
imp 4366 89
imp 4275 1049
imp 1453 4294
all 4369
all 4370
imp 4371 1473
imp 4372 89
imp 4373 89
imp 265 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 2961
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 2967 4323
imp 4317 4388
imp 4389 89
imp 4387 4390
imp 4391 89
imp 4392 89
imp 2945 4393
imp 4394 89
imp 4395 89
imp 4368 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4270 4401
imp 4339 942
imp 4403 89
imp 4402 4404
imp 4405 89
imp 947 3585
all 4407
all 4408
imp 4409 1276
imp 4410 89
imp 4411 89
imp 265 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 3011 1010
imp 4420 4421
imp 4406 4422
imp 4367 4423
imp 4354 4424
imp 4343 4425
all 4426
all 4427
all 4428
= 59 2651
imp 4430 89
all 4431
imp 4432 89
= 1 2749
imp 1036 4434
imp 4433 4435
all 4436
imp 4437 89
imp 4317 4438
imp 4439 89
+ 2651 1
= 4441 51
imp 4442 89
all 4443
imp 4444 89
imp 4445 2740
= 2676 0
imp 4447 2740
v n20
* 5 4449
s 4450
+ 4451 1
= 4452 291
imp 4453 89
all 4454
imp 4455 89
+ 296 4450
= 142 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4456 4462
imp 4463 89
imp 284 4464
imp 4083 4465
all 4466
all 4467
imp 4468 4103
imp 4469 89
imp 4470 89
imp 265 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
= 64 2749
imp 4480 89
imp 4479 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
= 250 2651
imp 4487 89
all 4488
imp 4489 89
imp 4447 89
* 2651 1
= 4492 5
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 4491 4497
imp 4490 4498
imp 4499 89
imp 4486 4500
imp 4501 89
imp 4502 89
imp 4448 4503
imp 4504 89
imp 4505 89
imp 4446 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4440 4511
imp 4440 89
imp 4513 2799
imp 4514 89
imp 4512 4515
imp 4516 89
= 2894 2834
imp 4518 89
all 4519
imp 4520 89
+ 2839 628
= 17 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4521 4527
imp 4528 89
imp 4529 89
imp 4174 4530
imp 4531 89
imp 4532 89
imp 265 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
= 2931 2676
imp 4542 89
imp 2930 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 2926 4548
imp 4549 89
imp 1625 4550
imp 4551 89
imp 4445 1049
imp 1453 4465
all 4554
all 4555
imp 4556 1473
imp 4557 89
imp 4558 89
imp 265 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 2861
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 2867 4497
imp 4490 4573
imp 4574 89
imp 4572 4575
imp 4576 89
imp 4577 89
imp 3807 4578
imp 4579 89
imp 4580 89
imp 4553 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4440 4586
imp 4513 942
imp 4588 89
imp 4587 4589
imp 4590 89
imp 947 3727
all 4592
all 4593
imp 4594 1276
imp 4595 89
imp 4596 89
imp 265 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 3840 1010
imp 4605 4606
imp 4591 4607
imp 4552 4608
imp 4541 4609
imp 4517 4610
all 4611
all 4612
all 4613
all 4614
= 59 2656
imp 4616 89
all 4617
imp 4618 89
= 1 2651
imp 1036 4620
imp 4619 4621
all 4622
imp 4623 89
imp 4490 4624
imp 4625 89
+ 2656 1
= 4627 51
imp 4628 89
all 4629
imp 4630 89
imp 4631 2800
= 2749 0
imp 4633 2800
v n21
* 5 4635
s 4636
+ 4637 1
= 4638 291
imp 4639 89
all 4640
imp 4641 89
+ 296 4636
= 142 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4642 4648
imp 4649 89
imp 284 4650
imp 2829 4651
all 4652
all 4653
imp 4654 2848
imp 4655 89
imp 4656 89
imp 265 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
= 64 2651
imp 4666 89
imp 4665 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
= 250 2656
imp 4673 89
all 4674
imp 4675 89
imp 4633 89
* 2656 1
= 4678 5
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4677 4683
imp 4676 4684
imp 4685 89
imp 4672 4686
imp 4687 89
imp 4688 89
imp 4634 4689
imp 4690 89
imp 4691 89
imp 4632 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4626 4697
imp 4626 89
imp 4699 1866
imp 4700 89
imp 4698 4701
imp 4702 89
imp 2890 4294
all 4704
all 4705
imp 4706 2911
imp 4707 89
imp 4708 89
imp 265 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
= 2931 2749
imp 4718 89
imp 2930 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 2926 4724
imp 4725 89
imp 1625 4726
imp 4727 89
imp 4631 1049
imp 4447 1049
imp 1453 4651
all 4731
all 4732
imp 4733 1473
imp 4734 89
imp 4735 89
imp 265 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 4481
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4491 4683
imp 4676 4750
imp 4751 89
imp 4749 4752
imp 4753 89
imp 4754 89
imp 4730 4755
imp 4756 89
imp 4757 89
imp 4729 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4626 4763
imp 4699 942
imp 4765 89
imp 4764 4766
imp 4767 89
imp 947 4294
all 4769
all 4770
imp 4771 1276
imp 4772 89
imp 4773 89
imp 265 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
= 1128 2676
imp 4783 89
imp 532 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 332 4789
imp 4790 89
imp 1163 4791
imp 4792 89
imp 4793 1010
imp 4782 4794
imp 4768 4795
imp 4728 4796
imp 4717 4797
imp 4703 4798
all 4799
all 4800
all 4801
all 4802
all 4803
= 2651 0
imp 4805 2800
= 64 2656
imp 4807 89
imp 3070 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4805 89
imp 4814 3088
imp 3081 4815
imp 4816 89
imp 4813 4817
imp 4818 89
imp 4819 89
imp 4806 4820
imp 4821 89
imp 4822 89
imp 3039 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 2313 4828
imp 4829 3106
imp 4830 89
= 2931 2651
imp 4832 89
imp 2930 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 2926 4838
imp 4839 89
imp 1625 4840
imp 4841 89
imp 4633 1049
imp 3149 4667
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4677 3088
imp 3081 4849
imp 4850 89
imp 4848 4851
imp 4852 89
imp 4853 89
imp 4843 4854
imp 4855 89
imp 4856 89
imp 3134 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 2313 4862
imp 4863 3174
imp 4864 89
= 1128 2749
imp 4866 89
imp 532 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 332 4872
imp 4873 89
imp 1163 4874
imp 4875 89
imp 4876 1010
imp 3187 4877
imp 4865 4878
imp 4842 4879
imp 3122 4880
imp 4831 4881
all 4882
all 4883
all 4884
all 4885
all 4886
all 4887
= 3083 628
imp 4889 89
all 4890
imp 4891 89
= 3796 5
imp 4893 89
all 4894
imp 4895 89
= 2656 0
imp 4897 2800
= 64 3569
imp 4899 89
imp 3070 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4897 89
imp 4906 3088
imp 3081 4907
imp 4908 89
imp 4905 4909
imp 4910 89
imp 4911 89
imp 4898 4912
imp 4913 89
imp 4914 89
imp 3039 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 2313 4920
imp 4921 3106
imp 4922 89
= 2931 2656
imp 4924 89
imp 2930 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 2926 4930
imp 4931 89
imp 1625 4932
imp 4933 89
imp 4934 3201
imp 3122 4935
imp 4923 4936
all 4937
all 4938
all 4939
all 4940
all 4941
all 4942
all 4943
imp 4896 4944
spec 3213 628 3289
spec 4945 621 4946
mp 4892 4947 3289
spec 4888 794 4948
spec 4804 17 4949
spec 4615 5 4950
spec 4429 1 4951
spec 4259 285 4952
spec 4169 142 4953
spec 4040 127 4954
mp 3449 4955 3289
mp 3367 4956 3289
mp 3198 4957 3289
mp 3920 4958 3289
mp 3881 4959 3289
mp 3867 4960 3289
subst 481 1 628 3856 4961
mp 3356 3289 4962
intro 4963
gen 4964
mp 3336 3352 4965
intro 4966
dne 4967
mp 3334 3289 4968
intro 4969
gen 4970
mp 3311 3330 4971
intro 4972
dne 4973
mp 3295 3289 4974
intro 4975
gen 4976
mp 3259 3291 4977
intro 4978
dne 4979
intro 4980
intro 4981
intro 4982
gen 4983
gen 4984
gen 4985
intro 4986
intro 4987
gen 4988
gen 4989
gen 4990
intro 4991
imp 3387 940
imp 947 3404
all 4994
all 4995
imp 4996 982
imp 4997 89
imp 4998 89
imp 265 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 995
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 1005 3429
imp 2629 5013
imp 5014 89
imp 5012 5015
imp 5016 89
imp 5017 89
imp 943 5018
imp 5019 89
imp 5020 89
imp 4993 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 3382 5026
imp 3445 206
imp 5028 89
imp 5027 5029
imp 5030 89
imp 5031 89
all 5032
spec 1121 1 3289
spec 1120 628 5034
imp 787 2765
all 5036
all 5037
imp 5038 881
imp 5039 89
imp 5040 89
imp 265 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 787 3404
all 5052
all 5053
imp 5054 881
imp 5055 89
imp 5056 89
imp 265 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
spec 1126 794 3289
spec 5068 1 5069
= 2358 142
imp 5071 89
all 5072
imp 5073 89
= 1128 142
imp 5075 89
imp 532 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 332 5081
imp 5082 89
imp 1163 5083
imp 5084 89
imp 5085 89
all 5086
imp 1906 89
all 5088
imp 5089 89
spec 1171 17 3289
spec 5090 1 5091
= 3083 285
imp 5093 89
all 5094
imp 5095 89
spec 5094 1 3289
= 1 285
imp 4996 1276
imp 5099 89
imp 5100 89
imp 265 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 3561 1049
imp 1453 3585
all 5111
all 5112
imp 5113 1473
imp 5114 89
imp 5115 89
imp 265 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 1703
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 1668 3634
imp 3627 5130
imp 5131 89
imp 5129 5132
imp 5133 89
imp 5134 89
imp 1625 5135
imp 5136 89
imp 5137 89
imp 5110 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 3556 5143
imp 3650 942
imp 5145 89
imp 5144 5146
imp 5147 89
= 328 827
imp 5149 89
all 5150
imp 5151 89
= 7 1411
imp 5153 89
all 5154
imp 5155 89
* 827 794
+ 5157 1
= 5158 2676
imp 5159 89
imp 5156 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5152 5165
imp 5166 89
imp 3933 5167
imp 5168 89
imp 4083 3404
all 5170
all 5171
+ 2771 1
= 5173 4089
imp 5174 89
all 5175
imp 5176 89
+ 4094 1626
= 17 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5177 5183
imp 5184 89
imp 5185 89
imp 5172 5186
imp 5187 89
imp 5188 89
imp 265 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 3561 3563
imp 4447 3563
= 184 2656
imp 5200 89
all 5201
imp 5202 89
imp 5203 3585
all 5204
all 5205
s 2749
* 5207 5
s 5208
= 769 5209
imp 5210 89
all 5211
imp 5212 89
* 1 5209
+ 5214 127
= 17 5215
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 5213 5220
imp 5221 89
imp 5222 89
imp 5206 5223
imp 5224 89
imp 5225 89
imp 265 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 4481
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 4491 3634
imp 3627 5240
imp 5241 89
imp 5239 5242
imp 5243 89
imp 5244 89
imp 5199 5245
imp 5246 89
imp 5247 89
imp 5198 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 3556 5253
imp 3650 2646
imp 5255 89
imp 5254 5256
imp 5257 89
imp 1866 1624
+ 2455 1
* 2676 142
= 5260 5261
imp 5262 89
imp 4021 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 4017 5268
imp 5269 89
imp 5259 5270
imp 5271 89
imp 3568 3404
all 5273
all 5274
imp 5275 4001
imp 5276 89
imp 5277 89
imp 265 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 3561 2799
= 5261 0
imp 5288 2799
imp 2748 3585
all 5290
all 5291
imp 5292 3949
imp 5293 89
imp 5294 89
imp 265 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
* 2749 285
= 64 5304
imp 5305 89
imp 5303 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5288 89
imp 5312 3634
imp 3627 5313
imp 5314 89
imp 5311 5315
imp 5316 89
imp 5317 89
imp 5289 5318
imp 5319 89
imp 5320 89
imp 5287 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 3556 5326
imp 3650 2800
imp 5328 89
imp 5327 5329
imp 5330 89
imp 3709 2740
= 5304 0
imp 5333 2740
imp 4083 3727
all 5335
all 5336
imp 5337 4103
imp 5338 89
imp 5339 89
imp 265 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
* 2651 621
= 64 5349
imp 5350 89
imp 5348 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5333 89
imp 5357 3756
imp 3750 5358
imp 5359 89
imp 5356 5360
imp 5361 89
imp 5362 89
imp 5334 5363
imp 5364 89
imp 5365 89
imp 5332 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 3704 5371
imp 3772 2799
imp 5373 89
imp 5372 5374
imp 5375 89
+ 3589 1
= 5377 2834
imp 5378 89
all 5379
imp 5380 89
+ 2839 827
= 17 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5381 5387
imp 5388 89
imp 5389 89
imp 2832 5390
imp 5391 89
imp 5392 89
imp 265 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 2800 1866
= 328 628
imp 5403 89
all 5404
imp 5405 89
= 7 794
imp 5407 89
all 5408
imp 5409 89
* 628 621
+ 5411 1
= 5412 5304
imp 5413 89
imp 5410 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5406 5419
imp 5420 89
imp 5402 5421
imp 5422 89
imp 3709 2944
imp 4633 2944
= 184 3569
imp 5426 89
all 5427
imp 5428 89
imp 5429 3727
all 5430
all 5431
s 2651
* 5433 5
s 5434
= 769 5435
imp 5436 89
all 5437
imp 5438 89
* 1 5435
+ 5440 127
= 17 5441
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 5439 5446
imp 5447 89
imp 5448 89
imp 5432 5449
imp 5450 89
imp 5451 89
imp 265 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 4667
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 4677 3756
imp 3750 5466
imp 5467 89
imp 5465 5468
imp 5469 89
imp 5470 89
imp 5425 5471
imp 5472 89
imp 5473 89
imp 5424 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 3704 5479
imp 3772 3563
imp 5481 89
imp 5480 5482
imp 5483 89
+ 4087 1
= 5485 2679
imp 5486 89
all 5487
imp 5488 89
+ 2684 2320
= 17 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5489 5495
imp 5496 89
imp 5497 89
imp 2675 5498
imp 5499 89
imp 5500 89
imp 265 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
= 328 1411
imp 5510 89
all 5511
imp 5512 89
= 7 1626
imp 5514 89
all 5515
imp 5516 89
* 1411 827
+ 5518 1
= 5519 2749
imp 5520 89
imp 5517 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5513 5526
imp 5527 89
imp 4079 5528
imp 5529 89
imp 3709 1624
imp 2890 3727
all 5532
all 5533
imp 5534 3467
imp 5535 89
imp 5536 89
imp 265 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 1869
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 1875 3756
imp 3750 5551
imp 5552 89
imp 5550 5553
imp 5554 89
imp 5555 89
imp 5259 5556
imp 5557 89
imp 5558 89
imp 5531 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 3704 5564
imp 3772 1049
imp 5566 89
imp 5565 5567
imp 5568 89
imp 1358 2672
all 5570
all 5571
imp 5572 3519
imp 5573 89
imp 5574 89
imp 265 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
= 1830 285
imp 5584 89
imp 1145 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 602 5590
imp 5591 89
imp 1829 5592
imp 5593 89
= 285 3083
imp 5594 5595
imp 5583 5596
imp 5569 5597
imp 5530 5598
imp 5509 5599
imp 5484 5600
imp 5423 5601
imp 5401 5602
imp 5376 5603
imp 4275 2646
= 5349 0
imp 5606 2646
imp 2655 4294
all 5608
all 5609
imp 5610 2693
imp 5611 89
imp 5612 89
imp 265 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
* 2656 628
= 64 5622
imp 5623 89
imp 5621 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5606 89
imp 5630 4323
imp 4317 5631
imp 5632 89
imp 5629 5633
imp 5634 89
imp 5635 89
imp 5607 5636
imp 5637 89
imp 5638 89
imp 5605 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 4270 5644
imp 4339 2740
imp 5646 89
imp 5645 5647
imp 5648 89
imp 5292 2787
imp 5650 89
imp 5651 89
imp 265 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
= 2811 5349
imp 5661 89
imp 2809 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 2805 5667
imp 5668 89
imp 2801 5669
imp 5670 89
imp 4275 2824
imp 4805 2824
= 184 3711
imp 5674 89
all 5675
imp 5676 89
imp 5677 4294
all 5678
all 5679
s 2656
* 5681 5
s 5682
= 769 5683
imp 5684 89
all 5685
imp 5686 89
* 1 5683
+ 5688 127
= 17 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5687 5694
imp 5695 89
imp 5696 89
imp 5680 5697
imp 5698 89
imp 5699 89
imp 265 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 4808
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 4814 4323
imp 4317 5714
imp 5715 89
imp 5713 5716
imp 5717 89
imp 5718 89
imp 5673 5719
imp 5720 89
imp 5721 89
imp 5672 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 4270 5727
imp 4339 2944
imp 5729 89
imp 5728 5730
imp 5731 89
+ 2677 1
= 5733 5209
imp 5734 89
all 5735
imp 5736 89
+ 5214 2676
= 17 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5737 5743
imp 5744 89
imp 5745 89
imp 5206 5746
imp 5747 89
imp 5748 89
imp 265 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 3563 2646
= 328 1626
imp 5759 89
all 5760
imp 5761 89
= 7 2320
imp 5763 89
all 5764
imp 5765 89
* 1626 1411
+ 5767 1
= 5768 2651
imp 5769 89
imp 5766 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5762 5775
imp 5776 89
imp 5758 5777
imp 5778 89
imp 4275 1866
imp 3568 4294
all 5781
all 5782
imp 5783 3605
imp 5784 89
imp 5785 89
imp 265 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 3232
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 3238 4323
imp 4317 5800
imp 5801 89
imp 5799 5802
imp 5803 89
imp 5804 89
imp 5402 5805
imp 5806 89
imp 5807 89
imp 5780 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 4270 5813
imp 4339 1624
imp 5815 89
imp 5814 5816
imp 5817 89
imp 5113 3667
imp 5819 89
imp 5820 89
imp 265 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
= 1128 621
imp 5830 89
imp 532 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 332 5836
imp 5837 89
imp 1163 5838
imp 5839 89
= 621 3796
imp 5840 5841
imp 5829 5842
imp 5818 5843
imp 5779 5844
imp 5757 5845
imp 5732 5846
imp 5671 5847
imp 5660 5848
imp 5649 5849
all 5850
imp 4445 3563
= 5622 0
imp 5853 3563
imp 5203 4465
all 5855
all 5856
imp 5857 5223
imp 5858 89
imp 5859 89
imp 265 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
* 3569 794
= 64 5869
imp 5870 89
imp 5868 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5853 89
imp 5877 4497
imp 4490 5878
imp 5879 89
imp 5876 5880
imp 5881 89
imp 5882 89
imp 5854 5883
imp 5884 89
imp 5885 89
imp 5852 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 4440 5891
imp 4513 2646
imp 5893 89
imp 5892 5894
imp 5895 89
imp 5337 5186
imp 5897 89
imp 5898 89
imp 265 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
= 5158 5622
imp 5908 89
imp 5156 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5152 5914
imp 5915 89
imp 3933 5916
imp 5917 89
imp 4445 4447
imp 4897 4447
= 184 4278
imp 5921 89
all 5922
imp 5923 89
imp 5924 4465
all 5925
all 5926
s 3569
* 5928 5
s 5929
= 769 5930
imp 5931 89
all 5932
imp 5933 89
* 1 5930
+ 5935 127
= 17 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5934 5941
imp 5942 89
imp 5943 89
imp 5927 5944
imp 5945 89
imp 5946 89
imp 265 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 4900
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 4906 4497
imp 4490 5961
imp 5962 89
imp 5960 5963
imp 5964 89
imp 5965 89
imp 5920 5966
imp 5967 89
imp 5968 89
imp 5919 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 4440 5974
imp 4513 2824
imp 5976 89
imp 5975 5977
imp 5978 89
+ 5207 1
= 5980 5435
imp 5981 89
all 5982
imp 5983 89
+ 5440 2749
= 17 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 5984 5990
imp 5991 89
imp 5992 89
imp 5432 5993
imp 5994 89
imp 5995 89
imp 265 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 2944 3563
= 328 2320
imp 6006 89
all 6007
imp 6008 89
= 7 2676
imp 6010 89
all 6011
imp 6012 89
+ 2648 1
= 6014 2656
imp 6015 89
imp 6013 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6009 6021
imp 6022 89
imp 6005 6023
imp 6024 89
imp 2799 1049
imp 4567 3262
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 3268 4497
imp 4490 6032
imp 6033 89
imp 6031 6034
imp 6035 89
imp 6036 89
imp 6026 6037
imp 6038 89
imp 6039 89
imp 4553 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 4440 6045
imp 6046 4589
imp 6047 89
= 1128 628
imp 6049 89
imp 532 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 332 6055
imp 6056 89
imp 1163 6057
imp 6058 89
= 628 3424
imp 6059 6060
imp 4605 6061
imp 6048 6062
imp 6025 6063
imp 6004 6064
imp 5979 6065
imp 5918 6066
imp 5907 6067
imp 5896 6068
all 6069
all 6070
imp 4631 2944
= 5869 0
imp 6073 2944
imp 5429 4651
all 6075
all 6076
imp 6077 5449
imp 6078 89
imp 6079 89
imp 265 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
* 3711 827
= 64 6089
imp 6090 89
imp 6088 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6073 89
imp 6097 4683
imp 4676 6098
imp 6099 89
imp 6096 6100
imp 6101 89
imp 6102 89
imp 6074 6103
imp 6104 89
imp 6105 89
imp 6072 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 4626 6111
imp 4699 3563
imp 6113 89
imp 6112 6114
imp 6115 89
imp 5610 5498
imp 6117 89
imp 6118 89
imp 265 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
= 5519 5869
imp 6128 89
imp 5517 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 5513 6134
imp 6135 89
imp 4079 6136
imp 6137 89
imp 4631 4633
= 3569 0
imp 6140 4633
= 184 4449
imp 6142 89
all 6143
imp 6144 89
imp 6145 4651
all 6146
all 6147
s 3711
* 6149 5
s 6150
= 769 6151
imp 6152 89
all 6153
imp 6154 89
* 1 6151
+ 6156 127
= 17 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 6155 6162
imp 6163 89
imp 6164 89
imp 6148 6165
imp 6166 89
imp 6167 89
imp 265 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
= 64 3711
imp 6177 89
imp 6176 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6140 89
imp 6184 4683
imp 4676 6185
imp 6186 89
imp 6183 6187
imp 6188 89
imp 6189 89
imp 6141 6190
imp 6191 89
imp 6192 89
imp 6139 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 4626 6198
imp 4699 4447
imp 6200 89
imp 6199 6201
imp 6202 89
+ 5433 1
= 6204 5683
imp 6205 89
all 6206
imp 6207 89
+ 5688 2651
= 17 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6208 6214
imp 6215 89
imp 6216 89
imp 5680 6217
imp 6218 89
imp 6219 89
imp 265 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
= 328 2676
imp 6229 89
all 6230
imp 6231 89
= 7 2749
imp 6233 89
all 6234
imp 6235 89
+ 5261 1
= 6237 3569
imp 6238 89
imp 6236 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6232 6244
imp 6245 89
imp 3807 6246
imp 6247 89
imp 4744 3151
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 3157 4683
imp 4676 6254
imp 6255 89
imp 6253 6256
imp 6257 89
imp 6258 89
imp 3135 6259
imp 6260 89
imp 6261 89
imp 4729 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 4626 6267
imp 6268 4766
imp 6269 89
= 794 370
imp 3198 6271
imp 4782 6272
imp 6270 6273
imp 6248 6274
imp 6228 6275
imp 6203 6276
imp 6138 6277
imp 6127 6278
imp 6116 6279
all 6280
all 6281
all 6282
= 59 3569
imp 6284 89
all 6285
imp 6286 89
= 1 2656
imp 1036 6288
imp 6287 6289
all 6290
imp 6291 89
imp 4676 6292
imp 6293 89
+ 3569 1
= 6295 51
imp 6296 89
all 6297
imp 6298 89
imp 6299 2824
= 6089 0
imp 6301 2824
v n22
* 5 6303
s 6304
+ 6305 1
= 6306 291
imp 6307 89
all 6308
imp 6309 89
+ 296 6304
= 142 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6310 6316
imp 6317 89
imp 284 6318
imp 5677 6319
all 6320
all 6321
imp 6322 5697
imp 6323 89
imp 6324 89
imp 265 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
* 4278 1411
= 64 6334
imp 6335 89
imp 6333 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
= 250 3569
imp 6342 89
all 6343
imp 6344 89
imp 6301 89
* 3569 1
= 6347 5
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6346 6352
imp 6345 6353
imp 6354 89
imp 6341 6355
imp 6356 89
imp 6357 89
imp 6302 6358
imp 6359 89
imp 6360 89
imp 6300 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6294 6366
imp 6294 89
imp 6368 2944
imp 6369 89
imp 6367 6370
imp 6371 89
imp 5857 5746
imp 6373 89
imp 6374 89
imp 265 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
= 5768 6089
imp 6384 89
imp 5766 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 5762 6390
imp 6391 89
imp 5758 6392
imp 6393 89
imp 6299 4805
= 3711 0
imp 6396 4805
= 184 4635
imp 6398 89
all 6399
imp 6400 89
imp 6401 6319
all 6402
all 6403
s 4278
* 6405 5
s 6406
= 769 6407
imp 6408 89
all 6409
imp 6410 89
* 1 6407
+ 6412 127
= 17 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6411 6418
imp 6419 89
imp 6420 89
imp 6404 6421
imp 6422 89
imp 6423 89
imp 265 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
= 64 4278
imp 6433 89
imp 6432 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6396 89
imp 6440 6352
imp 6345 6441
imp 6442 89
imp 6439 6443
imp 6444 89
imp 6445 89
imp 6397 6446
imp 6447 89
imp 6448 89
imp 6395 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6294 6454
imp 6368 4633
imp 6456 89
imp 6455 6457
imp 6458 89
= 2894 5930
imp 6460 89
all 6461
imp 6462 89
+ 5935 628
= 17 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6463 6469
imp 6470 89
imp 6471 89
imp 5927 6472
imp 6473 89
imp 6474 89
imp 265 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
= 2931 3711
imp 6484 89
imp 2930 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 2926 6490
imp 6491 89
imp 1625 6492
imp 6493 89
imp 6299 1049
imp 2646 1049
imp 1453 6319
all 6497
all 6498
imp 6499 1473
imp 6500 89
imp 6501 89
imp 265 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 3072
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 3082 6352
imp 6345 6516
imp 6517 89
imp 6515 6518
imp 6519 89
imp 6520 89
imp 6496 6521
imp 6522 89
imp 6523 89
imp 6495 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6294 6529
imp 6368 942
imp 6531 89
imp 6530 6532
imp 6533 89
imp 947 4465
all 6535
all 6536
imp 6537 1276
imp 6538 89
imp 6539 89
imp 265 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
= 827 370
imp 3347 6549
imp 6548 6550
imp 6534 6551
imp 6494 6552
imp 6483 6553
imp 6459 6554
imp 6394 6555
imp 6383 6556
imp 6372 6557
all 6558
all 6559
all 6560
all 6561
= 59 3711
imp 6563 89
all 6564
imp 6565 89
= 1 3569
imp 1036 6567
imp 6566 6568
all 6569
imp 6570 89
imp 6345 6571
imp 6572 89
+ 3711 1
= 6574 51
imp 6575 89
all 6576
imp 6577 89
imp 6578 4447
= 6334 0
imp 6580 4447
v n23
* 5 6582
s 6583
+ 6584 1
= 6585 291
imp 6586 89
all 6587
imp 6588 89
+ 296 6583
= 142 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
imp 6589 6595
imp 6596 89
imp 284 6597
imp 5924 6598
all 6599
all 6600
imp 6601 5944
imp 6602 89
imp 6603 89
imp 265 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
* 4449 1626
= 64 6613
imp 6614 89
imp 6612 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
= 250 3711
imp 6621 89
all 6622
imp 6623 89
imp 6580 89
* 3711 1
= 6626 5
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6625 6631
imp 6624 6632
imp 6633 89
imp 6620 6634
imp 6635 89
imp 6636 89
imp 6581 6637
imp 6638 89
imp 6639 89
imp 6579 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6573 6645
imp 6573 89
imp 6647 2824
imp 6648 89
imp 6646 6649
imp 6650 89
imp 6077 5993
imp 6652 89
imp 6653 89
imp 265 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
= 6014 6334
imp 6663 89
imp 6013 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6009 6669
imp 6670 89
imp 6005 6671
imp 6672 89
imp 6578 2800
= 4278 0
imp 6675 2800
imp 2829 6598
all 6677
all 6678
imp 6679 2848
imp 6680 89
imp 6681 89
imp 265 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
= 64 4449
imp 6691 89
imp 6690 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6675 89
imp 6698 6631
imp 6624 6699
imp 6700 89
imp 6697 6701
imp 6702 89
imp 6703 89
imp 6676 6704
imp 6705 89
imp 6706 89
imp 6674 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6573 6712
imp 6647 1866
imp 6714 89
imp 6713 6715
imp 6716 89
imp 2890 4651
all 6718
all 6719
imp 6720 2911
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
= 2931 4278
imp 6732 89
imp 2930 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 2926 6738
imp 6739 89
imp 1625 6740
imp 6741 89
imp 6578 1049
imp 1453 6598
all 6744
all 6745
imp 6746 1473
imp 6747 89
imp 6748 89
imp 265 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 3618
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 3628 6631
imp 6624 6763
imp 6764 89
imp 6762 6765
imp 6766 89
imp 6767 89
imp 4229 6768
imp 6769 89
imp 6770 89
imp 6743 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6573 6776
imp 6647 942
imp 6778 89
imp 6777 6779
imp 6780 89
imp 947 4651
all 6782
all 6783
imp 6784 1276
imp 6785 89
imp 6786 89
imp 265 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
= 1411 370
imp 3689 6796
imp 6795 6797
imp 6781 6798
imp 6742 6799
imp 6731 6800
imp 6717 6801
imp 6673 6802
imp 6662 6803
imp 6651 6804
all 6805
all 6806
all 6807
all 6808
all 6809
= 59 4278
imp 6811 89
all 6812
imp 6813 89
= 1 3711
imp 1036 6815
imp 6814 6816
all 6817
imp 6818 89
imp 6624 6819
imp 6820 89
+ 4278 1
= 6822 51
imp 6823 89
all 6824
imp 6825 89
imp 6826 4633
= 6613 0
imp 6828 4633
v n24
* 5 6830
s 6831
+ 6832 1
= 6833 291
imp 6834 89
all 6835
imp 6836 89
+ 296 6831
= 142 6838
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 6837 6843
imp 6844 89
imp 284 6845
imp 6145 6846
all 6847
all 6848
imp 6849 6165
imp 6850 89
imp 6851 89
imp 265 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
* 4635 2320
= 64 6861
imp 6862 89
imp 6860 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
= 250 4278
imp 6869 89
all 6870
imp 6871 89
imp 6828 89
* 4278 1
= 6874 5
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6873 6879
imp 6872 6880
imp 6881 89
imp 6868 6882
imp 6883 89
imp 6884 89
imp 6829 6885
imp 6886 89
imp 6887 89
imp 6827 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6821 6893
imp 6821 89
imp 6895 4447
imp 6896 89
imp 6894 6897
imp 6898 89
imp 6322 6217
imp 6900 89
imp 6901 89
imp 265 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
* 2676 628
+ 6911 1
= 6912 6613
imp 6913 89
imp 6236 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6232 6919
imp 6920 89
imp 2825 6921
imp 6922 89
imp 6826 2800
= 4449 0
imp 6925 2800
imp 2829 6846
all 6927
all 6928
imp 6929 2848
imp 6930 89
imp 6931 89
imp 265 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
= 64 4635
imp 6941 89
imp 6940 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6925 89
imp 6948 6879
imp 6872 6949
imp 6950 89
imp 6947 6951
imp 6952 89
imp 6953 89
imp 6926 6954
imp 6955 89
imp 6956 89
imp 6924 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6821 6962
imp 6895 1866
imp 6964 89
imp 6963 6965
imp 6966 89
imp 2890 6319
all 6968
all 6969
imp 6970 2911
imp 6971 89
imp 6972 89
imp 265 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
= 2931 4449
imp 6982 89
imp 2930 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 2926 6988
imp 6989 89
imp 1625 6990
imp 6991 89
imp 6826 1049
imp 1453 6846
all 6994
all 6995
imp 6996 1473
imp 6997 89
imp 6998 89
imp 265 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 2961
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 2967 6879
imp 6872 7013
imp 7014 89
imp 7012 7015
imp 7016 89
imp 7017 89
imp 2945 7018
imp 7019 89
imp 7020 89
imp 6993 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 6821 7026
imp 6895 942
imp 7028 89
imp 7027 7029
imp 7030 89
imp 947 6319
all 7032
all 7033
imp 7034 1276
imp 7035 89
imp 7036 89
imp 265 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 3013
imp 7031 7046
imp 6992 7047
imp 6981 7048
imp 6967 7049
imp 6923 7050
imp 6910 7051
imp 6899 7052
all 7053
all 7054
all 7055
all 7056
all 7057
all 7058
= 59 4449
imp 7060 89
all 7061
imp 7062 89
= 1 4278
imp 1036 7064
imp 7063 7065
all 7066
imp 7067 89
imp 6872 7068
imp 7069 89
+ 4449 1
= 7071 51
imp 7072 89
all 7073
imp 7074 89
imp 7075 4805
= 6861 0
imp 7077 4805
v n25
* 5 7079
s 7080
+ 7081 1
= 7082 291
imp 7083 89
all 7084
imp 7085 89
+ 296 7080
= 142 7087
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 7086 7092
imp 7093 89
imp 284 7094
imp 6401 7095
all 7096
all 7097
imp 7098 6421
imp 7099 89
imp 7100 89
imp 265 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
* 6303 2676
= 64 7110
imp 7111 89
imp 7109 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
= 250 4449
imp 7118 89
all 7119
imp 7120 89
imp 7077 89
* 4449 1
= 7123 5
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 7122 7128
imp 7121 7129
imp 7130 89
imp 7117 7131
imp 7132 89
imp 7133 89
imp 7078 7134
imp 7135 89
imp 7136 89
imp 7076 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7070 7142
imp 7070 89
imp 7144 4633
imp 7145 89
imp 7143 7146
imp 7147 89
= 2770 5930
imp 7149 89
all 7150
imp 7151 89
+ 5935 1411
= 17 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7152 7158
imp 7159 89
imp 7160 89
imp 6601 7161
imp 7162 89
imp 7163 89
imp 265 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
= 2811 6861
imp 7173 89
imp 2809 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 2805 7179
imp 7180 89
imp 2801 7181
imp 7182 89
imp 7075 2800
= 4635 0
imp 7185 2800
imp 2829 7095
all 7187
all 7188
imp 7189 2848
imp 7190 89
imp 7191 89
imp 265 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
= 64 6303
imp 7201 89
imp 7200 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7185 89
imp 7208 7128
imp 7121 7209
imp 7210 89
imp 7207 7211
imp 7212 89
imp 7213 89
imp 7186 7214
imp 7215 89
imp 7216 89
imp 7184 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7070 7222
imp 7144 1866
imp 7224 89
imp 7223 7225
imp 7226 89
imp 2890 6598
all 7228
all 7229
imp 7230 2911
imp 7231 89
imp 7232 89
imp 265 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
= 2931 4635
imp 7242 89
imp 2930 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 2926 7248
imp 7249 89
imp 1625 7250
imp 7251 89
imp 7075 1049
imp 1453 7095
all 7254
all 7255
imp 7256 1473
imp 7257 89
imp 7258 89
imp 265 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 2861
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 2867 7128
imp 7121 7273
imp 7274 89
imp 7272 7275
imp 7276 89
imp 7277 89
imp 3807 7278
imp 7279 89
imp 7280 89
imp 7253 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7070 7286
imp 7144 942
imp 7288 89
imp 7287 7289
imp 7290 89
imp 947 6598
all 7292
all 7293
imp 7294 1276
imp 7295 89
imp 7296 89
imp 265 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 3840 3012
imp 7305 7306
imp 7291 7307
imp 7252 7308
imp 7241 7309
imp 7227 7310
imp 7183 7311
imp 7172 7312
imp 7148 7313
all 7314
all 7315
all 7316
all 7317
all 7318
all 7319
all 7320
= 59 4635
imp 7322 89
all 7323
imp 7324 89
= 1 4449
imp 1036 7326
imp 7325 7327
all 7328
imp 7329 89
imp 7121 7330
imp 7331 89
+ 4635 1
= 7333 51
imp 7334 89
all 7335
imp 7336 89
imp 7337 2646
= 7110 0
imp 7339 2646
v n26
* 5 7341
s 7342
+ 7343 1
= 7344 291
imp 7345 89
all 7346
imp 7347 89
+ 296 7342
= 142 7349
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 7348 7354
imp 7355 89
imp 284 7356
imp 2655 7357
all 7358
all 7359
imp 7360 2693
imp 7361 89
imp 7362 89
imp 265 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
* 6582 2749
= 64 7372
imp 7373 89
imp 7371 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
= 250 4635
imp 7380 89
all 7381
imp 7382 89
imp 7339 89
* 4635 1
= 7385 5
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 7384 7390
imp 7383 7391
imp 7392 89
imp 7379 7393
imp 7394 89
imp 7395 89
imp 7340 7396
imp 7397 89
imp 7398 89
imp 7338 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7332 7404
imp 7332 89
imp 7406 2740
imp 7407 89
imp 7405 7408
imp 7409 89
imp 2748 6846
all 7411
all 7412
imp 7413 2787
imp 7414 89
imp 7415 89
imp 265 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
= 2811 7110
imp 7425 89
imp 2809 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 2805 7431
imp 7432 89
imp 2801 7433
imp 7434 89
imp 7337 2800
= 6303 0
imp 7437 2800
imp 2829 7357
all 7439
all 7440
imp 7441 2848
imp 7442 89
imp 7443 89
imp 265 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
= 64 6582
imp 7453 89
imp 7452 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7437 89
imp 7460 7390
imp 7383 7461
imp 7462 89
imp 7459 7463
imp 7464 89
imp 7465 89
imp 7438 7466
imp 7467 89
imp 7468 89
imp 7436 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7332 7474
imp 7406 1866
imp 7476 89
imp 7475 7477
imp 7478 89
imp 2890 6846
all 7480
all 7481
imp 7482 2911
imp 7483 89
imp 7484 89
imp 265 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
= 2931 6303
imp 7494 89
imp 2930 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 2926 7500
imp 7501 89
imp 1625 7502
imp 7503 89
imp 7337 1049
imp 1453 7357
all 7506
all 7507
imp 7508 1473
imp 7509 89
imp 7510 89
imp 265 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 4481
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 4491 7390
imp 7383 7525
imp 7526 89
imp 7524 7527
imp 7528 89
imp 7529 89
imp 4730 7530
imp 7531 89
imp 7532 89
imp 7505 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7332 7538
imp 7406 942
imp 7540 89
imp 7539 7541
imp 7542 89
imp 947 6846
all 7544
all 7545
imp 7546 1276
imp 7547 89
imp 7548 89
imp 265 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 4793 3012
imp 7557 7558
imp 7543 7559
imp 7504 7560
imp 7493 7561
imp 7479 7562
imp 7435 7563
imp 7424 7564
imp 7410 7565
all 7566
all 7567
all 7568
all 7569
all 7570
all 7571
all 7572
all 7573
= 7372 0
imp 7575 2646
* 6830 2651
= 64 7577
imp 7578 89
imp 2704 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7575 89
imp 7585 2723
imp 2716 7586
imp 7587 89
imp 7584 7588
imp 7589 89
imp 7590 89
imp 7576 7591
imp 7592 89
imp 7593 89
imp 2647 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 2640 7599
imp 7600 2742
imp 7601 89
= 2811 7372
imp 7603 89
imp 2809 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 2805 7609
imp 7610 89
imp 2801 7611
imp 7612 89
= 6582 0
imp 7614 2800
= 64 6830
imp 7616 89
imp 2859 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7614 89
imp 7623 2723
imp 2716 7624
imp 7625 89
imp 7622 7626
imp 7627 89
imp 7628 89
imp 7615 7629
imp 7630 89
imp 7631 89
imp 2823 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 2640 7637
imp 7638 2884
imp 7639 89
= 2931 6582
imp 7641 89
imp 2930 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 2926 7647
imp 7648 89
imp 1625 7649
imp 7650 89
imp 2959 4667
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 4677 2723
imp 2716 7657
imp 7658 89
imp 7656 7659
imp 7660 89
imp 7661 89
imp 4843 7662
imp 7663 89
imp 7664 89
imp 2943 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 2640 7670
imp 7671 2984
imp 7672 89
imp 4876 3012
imp 3000 7674
imp 7673 7675
imp 7651 7676
imp 2922 7677
imp 7640 7678
imp 7613 7679
imp 2798 7680
imp 7602 7681
all 7682
all 7683
all 7684
all 7685
all 7686
all 7687
all 7688
all 7689
all 7690
* 6830 1626
= 7692 0
imp 7693 2646
* 7079 2320
= 64 7695
imp 7696 89
imp 2704 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7693 89
imp 7703 2723
imp 2716 7704
imp 7705 89
imp 7702 7706
imp 7707 89
imp 7708 89
imp 7694 7709
imp 7710 89
imp 7711 89
imp 2647 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 2640 7717
imp 7718 2742
imp 7719 89
= 2811 7692
imp 7721 89
imp 2809 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 2805 7727
imp 7728 89
imp 2801 7729
imp 7730 89
= 6830 0
imp 7732 2800
= 64 7079
imp 7734 89
imp 2859 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7732 89
imp 7741 2723
imp 2716 7742
imp 7743 89
imp 7740 7744
imp 7745 89
imp 7746 89
imp 7733 7747
imp 7748 89
imp 7749 89
imp 2823 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 2640 7755
imp 7756 2884
imp 7757 89
= 2931 6830
imp 7759 89
imp 2930 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 2926 7765
imp 7766 89
imp 1625 7767
imp 7768 89
imp 7769 3015
imp 2922 7770
imp 7758 7771
imp 7731 7772
imp 2798 7773
imp 7720 7774
all 7775
all 7776
all 7777
all 7778
all 7779
all 7780
all 7781
all 7782
all 7783
all 7784
spec 3032 2320 3289
spec 7785 127 7786
spec 7691 1411 7787
spec 7574 621 7788
spec 7321 285 7789
spec 7059 142 7790
spec 6810 827 7791
spec 6562 794 7792
spec 6283 628 7793
spec 6071 17 7794
spec 5851 5 7795
spec 5604 1 7796
imp 940 2740
= 64 17
imp 7799 89
imp 5348 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 2492 3756
imp 3750 7806
imp 7807 89
imp 7805 7808
imp 7809 89
imp 7810 89
imp 7798 7811
imp 7812 89
imp 7813 89
imp 5332 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 3704 7819
imp 7820 5374
imp 7821 89
* 2320 127
= 1 5261
refl 7823
law 7825
subst 7824 7823 1626 3289 7826
subst 7822 1626 7823 7827 3289
mp 5331 7797 7828
mp 5286 7829 3289
= 5412 5
imp 7831 89
imp 5410 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 5406 7837
imp 7838 89
imp 5402 7839
imp 7840 89
subst 7841 1626 7823 7827 3289
mp 5272 7830 7842
mp 5258 7843 3289
mp 5197 7844 3289
mp 5169 7845 3289
mp 5148 7846 3289
mp 5109 7847 3289
mp 5085 7848 3289
refl 142
law 7850
subst 5098 142 2358 7849 7851
mp 5071 5097 7852
intro 7853
mp 5096 3289 7854
intro 7855
gen 7856
mp 5087 5092 7857
intro 7858
dne 7859
mp 5074 3289 7860
intro 7861
gen 7862
mp 5051 5070 7863
intro 7864
dne 7865
mp 1673 3289 7866
intro 7867
gen 7868
mp 5033 5035 7869
intro 7870
dne 7871
mp 1550 3289 7872
intro 7873
gen 7874
mp 3799 3289 7875
intro 7876
dne 7877
intro 7878
intro 7879
intro 7880
intro 7881
intro 7882
intro 7883
gen 7884
gen 7885
gen 7886
gen 7887
gen 7888
gen 7889
gen 7890
intro 7891
gen 7892
gen 7893
mp 3214 4992 7894
intro 7895
= 794 208
imp 7897 89
all 7898
spec 213 628 3289
= 0 628
= 0 1
imp 7902 89
imp 361 7903
spec 204 0 3289
spec 7904 628 7905
= 2705 0
imp 7907 3563
* 2749 2676
= 64 7909
imp 7910 89
imp 5234 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7907 89
imp 7917 3634
imp 3627 7918
imp 7919 89
imp 7916 7920
imp 7921 89
imp 7922 89
imp 7908 7923
imp 7924 89
imp 7925 89
imp 5198 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 3556 7931
imp 7932 5256
imp 7933 89
imp 5172 4103
imp 7935 89
imp 7936 89
imp 265 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 361
imp 7934 7946
imp 3709 942
= 7909 0
imp 7949 942
imp 1358 3727
all 7951
all 7952
imp 7953 1527
imp 7954 89
imp 7955 89
imp 265 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
* 2651 2749
= 64 7965
imp 7966 89
imp 7964 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7949 89
imp 7973 3756
imp 3750 7974
imp 7975 89
imp 7972 7976
imp 7977 89
imp 7978 89
imp 7950 7979
imp 7980 89
imp 7981 89
imp 7948 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 3704 7987
imp 3772 940
imp 7989 89
imp 7988 7990
imp 7991 89
imp 787 2672
all 7993
all 7994
imp 7995 881
imp 7996 89
imp 7997 89
imp 265 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 361
imp 7992 8007
all 8008
= 7965 0
imp 8010 942
* 2656 2651
= 64 8012
imp 8013 89
imp 1765 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8010 89
imp 8020 1011
imp 1004 8021
imp 8022 89
imp 8019 8023
imp 8024 89
imp 8025 89
imp 8011 8026
imp 8027 89
imp 8028 89
imp 1753 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 1752 8034
imp 8035 1788
imp 8036 89
imp 8037 1848
all 8038
all 8039
spec 1856 5767 3289
spec 8040 827 8041
spec 8009 794 8042
spec 7947 628 8043
mp 2744 8044 3289
mp 2798 8045 3289
mp 2805 7906 8046
refl 628
law 8048
subst 3542 628 0 3289 8049
mp 7901 8047 8050
intro 8051
mp 3268 7900 8052
= 628 1811
* 628 208
* 1811 208
= 8055 8056
* 794 208
* 285 17
* 8059 208
= 8058 8060
= 794 8059
imp 8061 8062
* 827 208
= 8064 236
= 827 5
imp 8065 8066
all 8067
spec 244 628 3289
spec 8068 1811 8069
spec 8063 1 8070
* 8059 1
= 3083 8072
* 794 827
= 8074 1
* 1811 794
= 5157 1
= 2705 1
* 2414 69
* 2455 462
= 8080 1
* 8059 1811
* 621 127
* 8083 8059
= 8084 1
* 794 1811
* 827 8059
= 8087 1
* 142 794
* 5 8089
* 8059 827
= 1 8091
= 8091 1
* 5 142
* 8094 794
* 2214 1
* 17 1444
= 8096 8097
* 163 1
* 127 59
= 8099 8100
all 8101
spec 86 5 3289
spec 8102 142 8103
spec 8098 794 8104
* 1 827
= 8091 8106
* 1 285
= 1444 8108
spec 66 142 3289
spec 8109 5 8110
refl 8076
law 8112
subst 8107 1811 8094 8111 8113
subst 8093 8095 8090 8105 8114
subst 8092 8076 8090 8115 8113
* 794 8094
* 827 2214
= 8118 1
* 794 142
* 5 8120
* 827 285
* 17 8122
= 8123 70
= 3796 8106
spec 66 794 3289
spec 8125 142 8126
refl 8121
law 8128
subst 8124 8120 8089 8127 8129
* 1051 142
* 17 827
* 8132 1
* 17 3796
= 8133 8134
spec 8102 794 8103
spec 8135 142 8136
* 794 5
* 8138 142
* 827 17
* 8140 285
= 8141 8108
spec 8125 5 8126
refl 8139
law 8144
subst 8142 8138 1051 8143 8145
= 1 8141
* 8140 1
* 827 70
= 8148 8149
* 1411 5
* 8151 1
* 1411 59
= 8152 8153
all 8154
spec 86 794 3289
spec 8155 5 8156
spec 8150 142 8157
subst 8147 8139 8117 8158 8145
subst 8119 8139 8131 8146 8159
subst 8119 8131 8121 8137 8160
subst 8119 8121 8090 8130 8161
= 8087 3796
refl 8086
law 8164
subst 8163 1811 8094 8111 8165
subst 8088 8117 8090 8162 8166
subst 8088 8090 8076 8116 8167
* 1 8059
= 8084 8169
+ 1626 794
= 184 8171
imp 8172 89
all 8173
imp 8174 89
imp 8175 3404
all 8176
all 8177
* 794 285
s 8179
+ 8180 1
+ 827 621
s 8182
* 8183 5
s 8184
= 8181 8185
imp 8186 89
all 8187
imp 8188 89
* 1 8185
+ 8190 8179
= 17 8191
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8189 8196
imp 8197 89
imp 8198 89
imp 8178 8199
imp 8200 89
imp 8201 89
imp 265 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
= 5173 8185
imp 8211 89
all 8212
imp 8213 89
+ 8190 1626
= 17 8215
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
imp 8214 8220
imp 8221 89
imp 8222 89
imp 8178 8223
imp 8224 89
imp 8225 89
imp 265 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
+ 2320 827
= 184 8235
imp 8236 89
all 8237
imp 8238 89
imp 8239 2672
all 8240
all 8241
+ 1411 628
s 8243
* 8244 5
s 8245
= 5485 8246
imp 8247 89
all 8248
imp 8249 89
* 1 8246
+ 8251 2320
= 17 8252
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
imp 8250 8257
imp 8258 89
imp 8259 89
imp 8242 8260
imp 8261 89
imp 8262 89
imp 265 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
= 769 8246
imp 8272 89
all 8273
imp 8274 89
+ 8251 127
= 17 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8275 8281
imp 8282 89
imp 8283 89
imp 8242 8284
imp 8285 89
imp 8286 89
imp 265 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
= 827 1
imp 8295 8296
imp 8271 8297
+ 2676 1411
= 184 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 3585
all 8304
all 8305
s 8171
* 8307 5
s 8308
= 323 8309
imp 8310 89
all 8311
imp 8312 89
* 1 8309
+ 8314 142
= 17 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 8313 8320
imp 8321 89
imp 8322 89
imp 8306 8323
imp 8324 89
imp 8325 89
imp 265 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
= 769 8309
imp 8335 89
all 8336
imp 8337 89
+ 8314 127
= 17 8339
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8338 8344
imp 8345 89
imp 8346 89
imp 8306 8347
imp 8348 89
imp 8349 89
imp 265 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8358 119
imp 8334 8359
all 8360
imp 4594 982
imp 8362 89
imp 8363 89
imp 265 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8372 119
imp 4605 8373
all 8374
all 8375
+ 621 127
spec 1292 1411 3289
spec 8376 8377 8378
spec 8361 794 8379
spec 8298 8059 8380
imp 620 2672
all 8382
all 8383
* 412 5
s 8385
= 5485 8386
imp 8387 89
all 8388
imp 8389 89
* 1 8386
+ 8391 2320
= 17 8392
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 8390 8397
imp 8398 89
imp 8399 89
imp 8384 8400
imp 8401 89
imp 8402 89
imp 265 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 3561 1624
imp 2824 1624
imp 2890 3585
all 8414
all 8415
imp 8416 3467
imp 8417 89
imp 8418 89
imp 265 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 8427 2861
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 2867 3634
imp 3627 8433
imp 8434 89
imp 8432 8435
imp 8436 89
imp 8437 89
imp 8413 8438
imp 8439 89
imp 8440 89
imp 8412 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 3556 8446
imp 3650 1049
imp 8448 89
imp 8447 8449
imp 8450 89
imp 4447 2799
imp 5303 4481
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 5242
imp 8458 89
imp 8459 89
imp 8452 8460
imp 8461 89
imp 8462 89
imp 5287 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 3556 8468
imp 8469 5329
imp 8470 89
imp 7949 2944
imp 5460 7967
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 7976
imp 8478 89
imp 8479 89
imp 8472 8480
imp 8481 89
imp 8482 89
imp 5424 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 3704 8488
imp 8489 5482
imp 8490 89
imp 4633 2740
imp 5348 4667
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 8497 5468
imp 8498 89
imp 8499 89
imp 8492 8500
imp 8501 89
imp 8502 89
imp 5332 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 3704 8508
imp 8509 5374
imp 8510 89
imp 3709 940
imp 4447 940
imp 8372 4481
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 4491 3756
imp 3750 8519
imp 8520 89
imp 8518 8521
imp 8522 89
imp 8523 89
imp 8513 8524
imp 8525 89
imp 8526 89
imp 8512 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 3704 8532
imp 3772 206
imp 8534 89
imp 8533 8535
imp 8536 89
= 1411 2314
imp 8537 8538
imp 8511 8539
imp 8491 8540
imp 8010 2824
imp 5708 8014
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8020 4323
imp 4317 8548
imp 8549 89
imp 8547 8550
imp 8551 89
imp 8552 89
imp 8542 8553
imp 8554 89
imp 8555 89
imp 5672 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 4270 8561
imp 8562 5730
imp 8563 89
imp 4275 942
imp 4805 942
imp 1358 4294
all 8567
all 8568
imp 8569 1527
imp 8570 89
imp 8571 89
imp 265 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 4808
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 5716
imp 8586 89
imp 8587 89
imp 8566 8588
imp 8589 89
imp 8590 89
imp 8565 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 4270 8596
imp 4339 940
imp 8598 89
imp 8597 8599
imp 8600 89
imp 4275 940
imp 4633 940
imp 4771 982
imp 8604 89
imp 8605 89
imp 265 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8614 4667
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 4677 4323
imp 4317 8620
imp 8621 89
imp 8619 8622
imp 8623 89
imp 8624 89
imp 8603 8625
imp 8626 89
imp 8627 89
imp 8602 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 4270 8633
imp 4339 206
imp 8635 89
imp 8634 8636
imp 8637 89
= 1626 8
imp 8638 8639
imp 8601 8640
imp 8564 8641
all 8642
= 8012 0
imp 8644 1049
* 3569 2656
= 64 8646
imp 8647 89
imp 4567 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8644 89
imp 8654 4497
imp 4490 8655
imp 8656 89
imp 8653 8657
imp 8658 89
imp 8659 89
imp 8645 8660
imp 8661 89
imp 8662 89
imp 4553 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 4440 8668
imp 8669 4589
imp 8670 89
imp 4445 942
imp 4897 942
imp 1358 4465
all 8674
all 8675
imp 8676 1527
imp 8677 89
imp 8678 89
imp 265 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 4900
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 5963
imp 8693 89
imp 8694 89
imp 8673 8695
imp 8696 89
imp 8697 89
imp 8672 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 4440 8703
imp 4513 940
imp 8705 89
imp 8704 8706
imp 8707 89
imp 4445 940
imp 4805 940
imp 6537 982
imp 8711 89
imp 8712 89
imp 265 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
imp 8721 4808
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 4814 4497
imp 4490 8727
imp 8728 89
imp 8726 8729
imp 8730 89
imp 8731 89
imp 8710 8732
imp 8733 89
imp 8734 89
imp 8709 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 4440 8740
imp 4513 206
imp 8742 89
imp 8741 8743
imp 8744 89
imp 8745 2566
imp 8708 8746
imp 8671 8747
all 8748
all 8749
* 3569 142
= 8751 0
imp 8752 1049
* 3711 285
= 64 8754
imp 8755 89
imp 4744 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8752 89
imp 8762 4683
imp 4676 8763
imp 8764 89
imp 8761 8765
imp 8766 89
imp 8767 89
imp 8753 8768
imp 8769 89
imp 8770 89
imp 4729 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 4626 8776
imp 8777 4766
imp 8778 89
imp 4631 942
imp 6140 942
imp 1358 4651
all 8782
all 8783
imp 8784 1527
imp 8785 89
imp 8786 89
imp 265 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8795 6178
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 6187
imp 8801 89
imp 8802 89
imp 8781 8803
imp 8804 89
imp 8805 89
imp 8780 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 4626 8811
imp 4699 940
imp 8813 89
imp 8812 8814
imp 8815 89
imp 4631 940
imp 6784 982
imp 8818 89
imp 8819 89
imp 265 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 1703
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 1668 4683
imp 4676 8834
imp 8835 89
imp 8833 8836
imp 8837 89
imp 8838 89
imp 1687 8839
imp 8840 89
imp 8841 89
imp 8817 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 4626 8847
imp 4699 206
imp 8849 89
imp 8848 8850
imp 8851 89
imp 8852 2566
imp 8816 8853
imp 8779 8854
all 8855
all 8856
all 8857
imp 207 8858
imp 4491 8859
imp 6510 2495
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 2463 6352
imp 6345 8866
imp 8867 89
imp 8865 8868
imp 8869 89
imp 8870 89
imp 2493 8871
imp 8872 89
imp 8873 89
imp 6495 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 6294 8879
imp 8880 6532
imp 8881 89
imp 6299 942
imp 1358 6319
all 8884
all 8885
imp 8886 1527
imp 8887 89
imp 8888 89
imp 265 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 1869
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 1875 6352
imp 6345 8903
imp 8904 89
imp 8902 8905
imp 8906 89
imp 8907 89
imp 2515 8908
imp 8909 89
imp 8910 89
imp 8883 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 6294 8916
imp 6368 940
imp 8918 89
imp 8917 8919
imp 8920 89
imp 6299 940
imp 7034 982
imp 8923 89
imp 8924 89
imp 265 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 8933 1703
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 1668 6352
imp 6345 8939
imp 8940 89
imp 8938 8941
imp 8942 89
imp 8943 89
imp 1687 8944
imp 8945 89
imp 8946 89
imp 8922 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 6294 8952
imp 6368 206
imp 8954 89
imp 8953 8955
imp 8956 89
imp 8957 2566
imp 8921 8958
imp 8882 8959
all 8960
all 8961
all 8962
imp 207 8963
imp 2492 8964
all 8965
spec 2615 1411 3289
spec 8966 2320 8967
spec 8860 1626 8968
mp 2867 8969 3289
mp 2967 8970 3289
spec 8750 827 8971
spec 8643 621 8972
spec 8541 127 8973
mp 7934 8974 3289
mp 8471 8975 3289
mp 8451 8976 3289
subst 8411 827 8377 8977 3289
mp 8234 8381 8978
imp 1358 3404
all 8980
all 8981
imp 8982 3519
imp 8983 89
imp 8984 89
imp 265 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
* 827 127
s 8994
+ 8995 1
= 8996 8246
imp 8997 89
all 8998
imp 8999 89
+ 8251 8994
= 17 9001
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 9000 9006
imp 9007 89
imp 9008 89
imp 8242 9009
imp 9010 89
imp 9011 89
imp 265 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 2959 9020
imp 787 3585
all 9022
all 9023
imp 9024 881
imp 9025 89
imp 9026 89
imp 265 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
+ 2676 621
= 184 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 3585
all 9041
all 9042
* 1411 127
s 9044
+ 9045 1
+ 1626 142
s 9047
* 9048 5
s 9049
= 9046 9050
imp 9051 89
all 9052
imp 9053 89
* 1 9050
+ 9055 9044
= 17 9056
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 9054 9061
imp 9062 89
imp 9063 89
imp 9043 9064
imp 9065 89
imp 9066 89
imp 265 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 9035 9075
all 9076
imp 787 3727
all 9078
all 9079
imp 9080 881
imp 9081 89
imp 9082 89
imp 265 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
+ 2749 621
= 184 9092
imp 9093 89
all 9094
imp 9095 89
imp 9096 3727
all 9097
all 9098
+ 2320 142
s 9100
* 9101 5
s 9102
= 1318 9103
imp 9104 89
all 9105
imp 9106 89
* 1 9103
+ 9108 1316
= 17 9109
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 9107 9114
imp 9115 89
imp 9116 89
imp 9099 9117
imp 9118 89
imp 9119 89
imp 265 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 9091 9128
all 9129
all 9130
imp 2859 9131
imp 787 4294
all 9133
all 9134
imp 9135 881
imp 9136 89
imp 9137 89
imp 265 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 1312 4294
all 9147
all 9148
imp 9149 1336
imp 9150 89
imp 9151 89
imp 265 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9146 9160
all 9161
all 9162
imp 9035 9163
all 9164
spec 1353 1411 3289
spec 9165 621 9166
spec 9132 285 9167
mp 5286 9168 3289
spec 9077 127 9169
spec 9021 17 9170
mp 8993 9171 3289
mp 8210 8979 9172
refl 794
law 9174
subst 3376 794 8059 9173 9175
refl 8082
law 9177
subst 8170 8059 794 9176 9178
subst 8085 8086 8076 8168 9179
* 142 285
* 17 9181
* 5 9182
= 1 8084
* 2214 8094
* 127 621
* 9186 2214
= 9187 1
* 5 9181
* 17 9189
* 285 621
* 17 9191
* 127 9192
= 9193 1
* 5 17
* 9195 9181
* 2224 1
* 17 370
= 9197 9198
spec 8102 17 8103
spec 9199 9181 9200
* 69 9181
* 462 9191
* 1 9191
= 9203 9204
= 370 1252
spec 66 17 3289
spec 9206 5 9207
refl 9202
law 9209
subst 9205 69 9195 9208 9210
= 1 9203
* 127 70
= 1397 9213
* 1811 1
* 142 59
= 9215 9216
all 9217
spec 86 17 3289
spec 9218 5 9219
spec 9214 9181 9220
subst 9212 9202 9190 9221 9210
subst 9194 9202 9196 9211 9222
subst 9194 9196 9183 9201 9223
* 285 8094
* 17 9225
* 621 2214
* 127 9227
= 9228 370
= 9227 1
* 5 2414
* 17 2455
= 9232 70
* 1 621
= 1669 9234
spec 66 285 3289
spec 9235 142 9236
refl 9231
law 9238
subst 9233 2414 9181 9237 9239
* 286 142
* 17 621
* 9242 1
* 17 1669
= 9243 9244
spec 8102 285 8103
spec 9245 142 9246
* 2033 142
* 621 17
* 9249 285
= 9250 8108
spec 9235 5 9236
refl 9248
law 9253
subst 9251 2033 286 9252 9254
= 1 9250
* 9249 1
* 621 70
= 9257 9258
* 628 5
* 9260 1
* 628 59
= 9261 9262
all 9263
spec 86 285 3289
spec 9264 5 9265
spec 9259 142 9266
subst 9256 9248 9225 9267 9254
subst 9230 9248 9241 9255 9268
subst 9230 9241 9231 9247 9269
subst 9230 9231 9189 9240 9270
refl 9226
law 9272
subst 9229 9225 9189 9271 9273
* 9186 1
* 127 1669
= 9275 9276
spec 9218 285 9219
spec 9277 8094 9278
subst 9188 9226 9190 9274 9279
subst 9188 9190 9183 9224 9280
* 2214 1811
* 9186 8059
= 9283 9275
refl 9282
law 9285
subst 9284 1811 8094 8111 9286
spec 9235 17 9236
subst 8170 8059 2214 9288 9178
subst 8085 9282 9185 9287 9289
subst 8085 9185 9183 9281 9290
subst 9184 8082 9183 9291 9178
* 9181 9195
* 9191 2224
= 9294 1
* 5 2214
* 142 9296
* 17 9186
* 285 9298
= 9299 1
* 142 2214
* 5 9301
* 285 9186
* 17 9303
= 9304 70
= 9303 1
* 2219 285
* 901 1
* 127 1444
= 9308 9309
spec 9218 142 9219
spec 9310 285 9311
* 161 285
* 1316 621
= 9314 9234
spec 8109 17 8110
refl 9313
law 9317
subst 9315 161 2219 9316 9318
= 1 9314
* 1316 1
* 285 370
= 9321 9322
* 4022 1
* 621 59
= 9324 9325
all 9326
spec 86 142 3289
spec 9327 17 9328
spec 9323 285 9329
subst 9320 9313 9301 9330 9318
subst 9306 9313 9307 9319 9331
subst 9306 9307 9182 9312 9332
refl 9302
law 9334
subst 9305 9301 9182 9333 9335
* 8094 2214
spec 8098 2214 8104
* 1811 2214
* 8059 9186
* 1 9186
= 9340 9341
refl 9339
law 9343
subst 9342 1811 8094 8111 9344
= 1 9340
* 285 70
= 8072 9347
spec 9327 5 9328
spec 9348 2214 9349
subst 9346 9339 9297 9350 9344
subst 9300 9339 9337 9345 9351
subst 9300 9337 9302 9338 9352
subst 9300 9302 9183 9336 9353
* 285 9195
* 142 9355
* 621 2224
* 285 9357
= 9358 1444
= 9357 1
* 5 8059
* 17 8083
= 9362 70
refl 9361
law 9364
subst 9363 8059 2214 9288 9365
* 286 17
spec 9245 17 9246
* 2033 17
* 9249 127
= 9370 1252
refl 9369
law 9372
subst 9371 2033 286 9252 9373
= 1 9370
spec 9259 17 9266
subst 9375 9369 9355 9376 9373
subst 9360 9369 9367 9374 9377
subst 9360 9367 9361 9368 9378
subst 9360 9361 9296 9366 9379
refl 9356
law 9381
subst 9359 9355 9296 9380 9382
* 9191 1
* 285 1669
= 9384 9385
spec 9327 285 9328
spec 9386 9195 9387
subst 9295 9356 9297 9383 9388
subst 9295 9297 9183 9354 9389
* 9181 69
* 9191 462
= 9392 9384
refl 9391
law 9394
subst 9393 69 9195 9208 9395
* 1 462
= 8080 9397
refl 8079
law 9399
subst 9398 2414 9181 9237 9400
subst 8081 9391 9293 9396 9401
subst 8081 9293 9183 9390 9402
subst 8081 9183 8082 9292 9403
subst 8081 8082 8076 9180 9404
= 2705 9397
= 1 2455
= 5260 2676
imp 9408 89
imp 4021 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 4017 9414
imp 9415 89
imp 5259 9416
imp 9417 89
imp 2800 206
+ 9260 1
= 9420 2749
imp 9421 89
imp 5410 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 5406 9427
imp 9428 89
imp 9419 9429
imp 9430 89
= 1669 2676
imp 9431 9432
imp 5401 9433
imp 8511 9434
imp 4805 2646
imp 5621 4808
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9441 5716
imp 9442 89
imp 9443 89
imp 9436 9444
imp 9445 89
imp 9446 89
imp 5605 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 4270 9452
imp 9453 5647
imp 9454 89
= 323 2773
imp 9456 89
all 9457
imp 9458 89
+ 2778 142
= 17 9460
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 9459 9465
imp 9466 89
imp 9467 89
imp 5292 9468
imp 9469 89
imp 9470 89
imp 265 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
= 1128 2651
imp 9480 89
imp 532 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 332 9486
imp 9487 89
imp 1163 9488
imp 9489 89
imp 9490 4260
imp 9479 9491
imp 9455 9492
all 9493
imp 4897 1049
imp 4567 4900
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 5963
imp 9501 89
imp 9502 89
imp 9495 9503
imp 9504 89
imp 9505 89
imp 4553 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 4440 9511
imp 9512 4589
imp 9513 89
= 1128 2656
imp 9515 89
imp 532 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 332 9521
imp 9522 89
imp 1163 9523
imp 9524 89
imp 9525 4430
imp 4605 9526
imp 9514 9527
all 9528
all 9529
imp 6140 1049
imp 1484 6178
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 6184 1449
imp 1410 9537
imp 9538 89
imp 9536 9539
imp 9540 89
imp 9541 89
imp 9531 9542
imp 9543 89
imp 9544 89
imp 1865 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 1864 9550
imp 9551 1893
imp 9552 89
= 1128 3569
imp 9554 89
imp 532 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 332 9560
imp 9561 89
imp 1163 9562
imp 9563 89
imp 9564 4616
imp 1287 9565
imp 9553 9566
all 9567
all 9568
all 9569
spec 1913 2320 3289
spec 9570 1411 9571
spec 9530 621 9572
spec 9494 285 9573
spec 9435 142 9574
mp 8471 9575 3289
mp 5286 9576 3289
mp 9418 9577 3289
refl 2414
law 9579
subst 9407 2414 2320 9578 9580
= 2705 3751
= 1 462
= 1146 2320
imp 9584 89
imp 1145 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 602 9590
imp 9591 89
imp 943 9592
imp 9593 89
imp 3709 1866
imp 4447 1866
imp 3568 3727
all 9597
all 9598
imp 9599 3605
imp 9600 89
imp 9601 89
imp 265 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 4481
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 9615 8521
imp 9616 89
imp 9617 89
imp 9596 9618
imp 9619 89
imp 9620 89
imp 9595 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 3704 9626
imp 3772 1624
imp 9628 89
imp 9627 9629
imp 9630 89
imp 2948 4054
imp 9632 89
imp 9633 89
imp 265 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 1049 206
= 1812 2676
imp 9644 89
imp 1810 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 473 9650
imp 9651 89
imp 9643 9652
imp 9653 89
= 370 2320
imp 9654 9655
imp 9642 9656
imp 9631 9657
imp 4275 2800
imp 2829 4294
all 9660
all 9661
imp 9662 2848
imp 9663 89
imp 9664 89
imp 265 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 4667
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9678 8622
imp 9679 89
imp 9680 89
imp 4634 9681
imp 9682 89
imp 9683 89
imp 9659 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 4270 9689
imp 4339 1866
imp 9691 89
imp 9690 9692
imp 9693 89
= 323 2897
imp 9695 89
all 9696
imp 9697 89
+ 2902 142
= 17 9699
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 9698 9704
imp 9705 89
imp 9706 89
imp 8416 9707
imp 9708 89
imp 9709 89
imp 265 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 4876 3694
imp 9718 9719
imp 9694 9720
all 9721
imp 4805 1049
imp 4567 4808
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 8729
imp 9729 89
imp 9730 89
imp 9723 9731
imp 9732 89
imp 9733 89
imp 4553 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
imp 4440 9739
imp 9740 4589
imp 9741 89
imp 4605 9491
imp 9742 9743
all 9744
all 9745
imp 1484 4900
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 4906 1449
imp 1410 9752
imp 9753 89
imp 9751 9754
imp 9755 89
imp 9756 89
imp 9495 9757
imp 9758 89
imp 9759 89
imp 1865 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 1864 9765
imp 9766 1893
imp 9767 89
imp 1287 9526
imp 9768 9769
all 9770
all 9771
all 9772
spec 1913 1626 3289
spec 9773 1411 9774
spec 9746 127 9775
spec 9722 17 9776
spec 9658 5 9777
mp 8451 9778 3289
mp 8993 9779 3289
mp 9594 9780 3289
refl 69
law 9782
subst 9583 69 1626 9781 9783
refl 2648
law 9785
subst 9582 1626 69 9784 9786
subst 9406 2320 2414 9581 9787
subst 8078 8079 8076 9405 9788
= 5158 2705
imp 9790 89
imp 5156 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 5152 9796
imp 9797 89
imp 3933 9798
imp 9799 89
imp 2646 206
+ 8151 1
= 9802 7909
imp 9803 89
imp 5517 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 5513 9809
imp 9810 89
imp 9801 9811
imp 9812 89
= 3796 2705
imp 9813 9814
imp 5509 9815
imp 8491 9816
= 323 5209
imp 9818 89
all 9819
imp 9820 89
+ 5214 142
= 17 9822
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9821 9827
imp 9828 89
imp 9829 89
imp 5206 9830
imp 9831 89
imp 9832 89
imp 265 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
= 1128 7965
imp 9842 89
imp 532 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 332 9848
imp 9849 89
imp 1163 9850
imp 9851 89
= 59 7909
imp 9852 9853
imp 9841 9854
imp 8564 9855
all 9856
= 1128 8012
imp 9858 89
imp 532 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 332 9864
imp 9865 89
imp 1163 9866
imp 9867 89
= 59 7965
imp 9868 9869
imp 4605 9870
imp 8671 9871
all 9872
all 9873
= 8646 0
imp 9875 1049
* 3711 3569
= 64 9877
imp 9878 89
imp 1484 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9875 89
imp 9885 1449
imp 1410 9886
imp 9887 89
imp 9884 9888
imp 9889 89
imp 9890 89
imp 9876 9891
imp 9892 89
imp 9893 89
imp 1865 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 1864 9899
imp 9900 1893
imp 9901 89
= 1128 8646
imp 9903 89
imp 532 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 332 9909
imp 9910 89
imp 1163 9911
imp 9912 89
= 59 8012
imp 9913 9914
imp 1287 9915
imp 9902 9916
all 9917
all 9918
all 9919
spec 1913 2648 3289
spec 9920 1411 9921
spec 9874 827 9922
spec 9857 794 9923
spec 9817 628 9924
mp 7934 9925 3289
mp 5197 9926 3289
mp 9800 9927 3289
subst 8077 2648 8076 9789 9928
= 1 5157
* 628 794
spec 8125 628 8126
refl 2810
law 9933
subst 9930 2810 9931 9932 9934
subst 8075 2810 8076 9929 9935
subst 8073 794 208 3289 9936
mp 8057 8071 9937
mp 8054 3289 9938
intro 9939
gen 9940
mp 7899 8053 9941
intro 9942
dne 9943
mp 3012 3289 9944
intro 9945
= 628 1
= 1 1811
= 1006 0
= 1 5
= 1830 2320
imp 9951 89
imp 1145 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 602 9957
imp 9958 89
imp 1829 9959
imp 9960 89
imp 9961 206
imp 8993 9962
imp 8451 9963
imp 2944 9964
imp 2948 3667
imp 9966 89
imp 9967 89
imp 265 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
imp 4793 206
imp 9976 9977
imp 9631 9978
imp 2824 9979
all 9980
imp 4382 4667
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 8622
imp 9987 89
imp 9988 89
imp 4843 9989
imp 9990 89
imp 9991 89
imp 4368 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
imp 4270 9997
imp 9998 4404
imp 9999 89
imp 4876 206
imp 4420 10001
imp 10000 10002
imp 4447 10003
all 10004
all 10005
imp 1484 4808
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 4814 1449
imp 1410 10012
imp 10013 89
imp 10011 10014
imp 10015 89
imp 10016 89
imp 9723 10017
imp 10018 89
imp 10019 89
imp 1865 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 1864 10025
imp 10026 1893
imp 10027 89
imp 9490 206
imp 1287 10029
imp 10028 10030
imp 4633 10031
all 10032
all 10033
all 10034
spec 2624 1411 3289
spec 10035 827 10036
spec 10006 17 10037
spec 9981 5 10038
spec 9965 1 10039
mp 3563 10040 3289
mp 2986 10041 3289
mp 3000 10042 3289
mp 3011 10043 3289
refl 1
law 10045
subst 9950 1 0 10044 10046
mul0 127
law 10048
subst 9949 0 1 10047 10049
refl 370
law 10051
subst 9948 370 0 10050 10052
= 5767 0
imp 2740 206
* 827 5
+ 10056 1
= 10057 2705
imp 10058 89
imp 5156 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 5152 10064
imp 10065 89
imp 10055 10066
imp 10067 89
imp 10068 206
imp 5197 10069
imp 7934 10070
imp 2649 10071
= 323 2679
imp 10073 89
all 10074
imp 10075 89
+ 2684 142
= 17 10077
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
imp 10076 10082
imp 10083 89
imp 10084 89
imp 2675 10085
imp 10086 89
imp 10087 89
imp 265 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
= 1128 7909
imp 10097 89
imp 532 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 332 10103
imp 10104 89
imp 1163 10105
imp 10106 89
imp 10107 206
imp 10096 10108
imp 8491 10109
imp 7907 10110
all 10111
imp 8010 1049
imp 4382 8014
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 10118 8550
imp 10119 89
imp 10120 89
imp 10113 10121
imp 10122 89
imp 10123 89
imp 4368 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 4270 10129
imp 10130 4404
imp 10131 89
imp 9852 206
imp 4420 10133
imp 10132 10134
imp 7949 10135
all 10136
all 10137
imp 1484 8648
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 8654 1449
imp 1410 10144
imp 10145 89
imp 10143 10146
imp 10147 89
imp 10148 89
imp 8645 10149
imp 10150 89
imp 10151 89
imp 1865 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 1864 10157
imp 10158 1893
imp 10159 89
imp 9868 206
imp 1287 10161
imp 10160 10162
imp 8010 10163
all 10164
all 10165
all 10166
spec 2624 5767 3289
spec 10167 827 10168
spec 10138 794 10169
spec 10112 628 10170
spec 10072 621 10171
= 3629 0
refl 1411
law 10174
subst 3550 1411 0 3289 10175
mul0 1626
law 10177
subst 10173 0 1411 10176 10178
mp 10054 10172 10179
mp 2744 10180 3289
mp 2798 10181 3289
mp 2822 10182 3289
subst 9947 0 370 10053 10183
mp 3012 3289 10184
intro 10185
mp 3628 9946 10186
intro 10187
dne 10188
mp 3012 3289 10189
intro 10190
= 4023 2676
imp 10192 89
imp 4021 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 4017 10198
imp 10199 89
imp 4013 10200
imp 10201 89
imp 10202 206
imp 5286 10203
imp 8471 10204
imp 2824 10205
imp 2832 4151
imp 10207 89
imp 10208 89
imp 265 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 10217 10001
imp 8511 10218
imp 4447 10219
all 10220
imp 4382 4808
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10226 5716
imp 10227 89
imp 10228 89
imp 9723 10229
imp 10230 89
imp 10231 89
imp 4368 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 4270 10237
imp 10238 4404
imp 10239 89
imp 4420 10029
imp 10240 10241
imp 4633 10242
all 10243
all 10244
imp 9525 206
imp 1287 10246
imp 9768 10247
imp 4805 10248
all 10249
all 10250
all 10251
spec 2624 1626 3289
spec 10252 827 10253
spec 10245 285 10254
spec 10221 142 10255
spec 10206 127 10256
mp 2944 10257 3289
mp 2886 10258 3289
mp 2922 10259 3289
mp 2942 10260 3289
refl 127
law 10262
subst 1858 127 0 10261 10263
spec 49 1 3289
subst 1590 0 127 10264 10265
subst 9948 370 0 10266 10052
* 1 1626
= 10268 0
refl 1626
law 10270
subst 3698 1626 0 3289 10271
spec 49 1411 3289
subst 10269 0 1626 10272 10273
mp 10054 10172 10274
mp 2744 10275 3289
mp 2798 10276 3289
mp 2822 10277 3289
subst 9947 0 370 10267 10278
mp 3012 3289 10279
intro 10280
mp 2967 10191 10281
intro 10282
dne 10283
intro 10284
intro 10285
intro 10286
intro 10287
intro 10288
intro 10289
intro 10290
intro 10291
intro 10292
gen 10293
gen 10294
gen 10295
gen 10296
gen 10297
gen 10298
gen 10299
gen 10300
gen 10301
gen 10302
gen 10303
gen 10304
mp 3033 7896 10305
intro 10306
= 17 208
imp 10308 89
all 10309
spec 213 5 3289
= 0 5
spec 7904 5 7905
imp 1036 5098
imp 2204 10314
all 10315
imp 10316 89
imp 1410 10317
imp 10318 89
imp 1622 1624
imp 2800 1624
imp 3111 3467
imp 10322 89
imp 10323 89
imp 265 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10332 3232
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 3238 1713
imp 1667 10338
imp 10339 89
imp 10337 10340
imp 10341 89
imp 10342 89
imp 10321 10343
imp 10344 89
imp 10345 89
imp 10320 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10319 10351
imp 10319 89
imp 10353 1049
imp 10354 89
imp 10352 10355
imp 10356 89
imp 1765 361
imp 10357 10358
imp 2799 942
imp 2389 3262
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 3268 2399
imp 2302 10366
imp 10367 89
imp 10365 10368
imp 10369 89
imp 10370 89
imp 10360 10371
imp 10372 89
imp 10373 89
imp 2375 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 2589 10379
imp 10380 2598
imp 10381 89
imp 787 1427
all 10383
all 10384
imp 10385 881
imp 10386 89
imp 10387 89
imp 265 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10396 361
imp 10382 10397
all 10398
imp 2740 942
imp 1765 3151
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 3157 1011
imp 1004 10406
imp 10407 89
imp 10405 10408
imp 10409 89
imp 10410 89
imp 10400 10411
imp 10412 89
imp 10413 89
imp 1753 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 1752 10419
imp 10420 1788
imp 10421 89
imp 10422 1848
all 10423
all 10424
spec 1856 142 3289
spec 10425 127 10426
spec 10399 17 10427
spec 10359 5 10428
mp 1895 10429 3289
mp 1287 10430 3289
mp 332 10313 10431
refl 5
law 10433
subst 1037 5 0 3289 10434
mp 10312 10432 10435
intro 10436
mp 2492 10311 10437
* 0 208
= 236 10439
= 235 10439
imp 10441 942
* 127 208
= 10443 236
imp 10444 1725
all 10445
spec 244 5 3289
spec 10446 0 10447
spec 10442 1 10448
= 70 48
= 2224 1
* 0 17
= 462 1
= 621 1
* 0 127
= 1 10455
spec 49 17 3289
refl 10452
law 10458
subst 10456 10452 0 10457 10459
subst 10454 0 10452 10460 3289
= 1146 621
imp 10462 89
imp 1145 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 602 10468
imp 10469 89
imp 943 10470
imp 10471 89
imp 1361 3519
imp 10473 89
imp 10474 89
imp 265 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 2318 1866
imp 2799 1866
imp 3568 2336
all 10486
all 10487
imp 10488 3605
imp 10489 89
imp 10490 89
imp 265 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10499 3262
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10504 10368
imp 10505 89
imp 10506 89
imp 10485 10507
imp 10508 89
imp 10509 89
imp 10484 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 2589 10515
imp 2591 1624
imp 10517 89
imp 10516 10518
imp 10519 89
imp 1456 4054
imp 10521 89
imp 10522 89
imp 265 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
= 1812 628
imp 10532 89
imp 1810 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 473 10538
imp 10539 89
imp 9643 10540
imp 10541 89
= 370 621
imp 10542 10543
imp 10531 10544
imp 10520 10545
imp 2740 2800
imp 3070 3151
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10552 3160
imp 10553 89
imp 10554 89
imp 10547 10555
imp 10556 89
imp 10557 89
imp 3039 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 2313 10563
imp 10564 3106
imp 10565 89
imp 3111 9707
imp 10567 89
imp 10568 89
imp 265 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 3198 2579
imp 10577 10578
imp 10566 10579
all 10580
imp 1036 3542
imp 3805 10582
all 10583
imp 10584 89
imp 3081 10585
imp 10586 89
+ 827 1
= 10588 51
imp 10589 89
all 10590
imp 10591 89
imp 10592 1049
imp 1453 2765
all 10594
all 10595
imp 10596 1473
imp 10597 89
imp 10598 89
imp 265 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10607 3072
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 4896 89
imp 3082 10613
imp 3371 10614
imp 10615 89
imp 10612 10616
imp 10617 89
imp 10618 89
imp 6496 10619
imp 10620 89
imp 10621 89
imp 10593 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10587 10627
imp 10587 89
imp 10629 942
imp 10630 89
imp 10628 10631
imp 10632 89
imp 2538 1276
imp 10634 89
imp 10635 89
imp 265 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 3347 2303
imp 10644 10645
imp 10633 10646
all 10647
all 10648
imp 1484 3618
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 3628 1449
imp 1410 10655
imp 10656 89
imp 10654 10657
imp 10658 89
imp 10659 89
imp 4229 10660
imp 10661 89
imp 10662 89
imp 1865 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 1864 10668
imp 10669 1893
imp 10670 89
imp 3689 3802
imp 1287 10672
imp 10671 10673
all 10674
all 10675
all 10676
spec 1913 285 3289
spec 10677 142 10678
spec 10649 127 10679
spec 10581 17 10680
spec 10546 5 10681
mp 10357 10682 3289
mp 10483 10683 3289
mp 10472 10684 3289
subst 10453 285 10452 10461 10685
subst 9583 69 9195 9208 9783
subst 10451 69 10452 10686 10687
subst 10450 17 208 3289 10688
mp 10440 10449 10689
mp 940 3289 10690
intro 10691
gen 10692
mp 10310 10438 10693
intro 10694
dne 10695
intro 10696
intro 10697
intro 10698
intro 10699
gen 10700
gen 10701
gen 10702
gen 10703
gen 10704
mp 2625 10307 10705
intro 10706
= 127 1
= 1 18
= 13 0
mp 2597 3289 3289
intro 10711
intro 10712
mp 2599 3289 10713
intro 10714
dne 10715
mp 2591 10716 3289
subst 1037 5 0 10717 10434
= 2 0
mp 2602 3289 3289
intro 10720
intro 10721
mp 2604 3289 10722
intro 10723
dne 10724
mp 2591 10725 3289
subst 9950 1 0 10726 10046
add0 0
law 10728
subst 10719 0 1 10727 10729
subst 10710 0 5 10718 10730
refl 8
law 10732
subst 10709 8 0 10731 10733
mp 2592 3289 3289
intro 10735
intro 10736
mp 2594 3289 10737
intro 10738
dne 10739
mp 2591 10740 3289
subst 10708 0 8 10734 10741
mp 2566 3289 10742
intro 10743
imp 3038 1624
= 2455 0
imp 10746 1624
imp 3870 3467
imp 10748 89
imp 10749 89
imp 265 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
= 64 5411
imp 10759 89
imp 10758 10760
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 10746 89
imp 10766 3088
imp 3081 10767
imp 10768 89
imp 10765 10769
imp 10770 89
imp 10771 89
imp 10747 10772
imp 10773 89
imp 10774 89
imp 10745 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 2800 1049
imp 3149 3232
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 10786 3241
imp 10787 89
imp 10788 89
imp 10781 10789
imp 10790 89
imp 10791 89
imp 3134 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 1866 940
imp 3230 1869
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 1875 3088
imp 3081 10804
imp 10805 89
imp 10803 10806
imp 10807 89
imp 10808 89
imp 10798 10809
imp 10810 89
imp 10811 89
imp 3215 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
= 127 25
imp 10817 10818
imp 10797 10819
imp 10780 10820
imp 10592 1866
= 5411 0
imp 10823 1866
imp 3987 3605
imp 10825 89
imp 10826 89
imp 265 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
= 64 2810
imp 10836 89
imp 10835 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 10823 89
imp 10843 10613
imp 3371 10844
imp 10845 89
imp 10842 10846
imp 10847 89
imp 10848 89
imp 10824 10849
imp 10850 89
imp 10851 89
imp 10822 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10592 942
imp 3505 1527
imp 10859 89
imp 10860 89
imp 265 10861
imp 10862 89
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 10869 3262
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 3268 10613
imp 3371 10875
imp 10876 89
imp 10874 10877
imp 10878 89
imp 10879 89
imp 10360 10880
imp 10881 89
imp 10882 89
imp 10858 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10592 940
imp 2989 982
imp 10890 89
imp 10891 89
imp 265 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10900 3232
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 3238 10613
imp 3371 10906
imp 10907 89
imp 10905 10908
imp 10909 89
imp 10910 89
imp 3216 10911
imp 10912 89
imp 10913 89
imp 10889 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
= 142 8
imp 10919 10920
imp 10888 10921
imp 10857 10922
all 10923
= 2810 0
imp 10925 1049
= 64 5157
imp 10927 89
imp 3418 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10925 89
imp 10934 3429
imp 2629 10935
imp 10936 89
imp 10933 10937
imp 10938 89
imp 10939 89
imp 10926 10940
imp 10941 89
imp 10942 89
imp 3388 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 3387 942
imp 8982 1527
imp 10950 89
imp 10951 89
imp 265 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 3151
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 3432
imp 10966 89
imp 10967 89
imp 10400 10968
imp 10969 89
imp 10970 89
imp 10949 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
imp 5007 3262
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 10981 3904
imp 10982 89
imp 10983 89
imp 3260 10984
imp 10985 89
imp 10986 89
imp 4993 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 2566
imp 10976 10993
imp 10948 10994
all 10995
all 10996
* 827 142
= 10998 0
imp 10999 1049
* 1411 285
= 64 11001
imp 11002 89
imp 2959 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
imp 10999 89
imp 11009 2723
imp 2716 11010
imp 11011 89
imp 11008 11012
imp 11013 89
imp 11014 89
imp 11000 11015
imp 11016 89
imp 11017 89
imp 2943 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 2645 942
imp 2646 942
imp 5572 1527
imp 11026 89
imp 11027 89
imp 265 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 3072
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 11041 3486
imp 11042 89
imp 11043 89
imp 11025 11044
imp 11045 89
imp 11046 89
imp 11024 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 2645 940
imp 3779 982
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
imp 11064 1703
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 1668 2723
imp 2716 11070
imp 11071 89
imp 11069 11072
imp 11073 89
imp 11074 89
imp 1687 11075
imp 11076 89
imp 11077 89
imp 11053 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11083 2566
imp 11052 11084
imp 11023 11085
all 11086
all 11087
all 11088
imp 207 11089
imp 1875 11090
imp 2313 11091
imp 5124 2495
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
imp 2463 3634
imp 3627 11098
imp 11099 89
imp 11097 11100
imp 11101 89
imp 11102 89
imp 2493 11103
imp 11104 89
imp 11105 89
imp 5110 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 3561 942
imp 1358 3585
all 11113
all 11114
imp 11115 1527
imp 11116 89
imp 11117 89
imp 265 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11126 1869
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 1875 3634
imp 3627 11132
imp 11133 89
imp 11131 11134
imp 11135 89
imp 11136 89
imp 2515 11137
imp 11138 89
imp 11139 89
imp 11112 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 3561 940
imp 4409 982
imp 11147 89
imp 11148 89
imp 265 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11157 1703
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 5132
imp 11163 89
imp 11164 89
imp 1687 11165
imp 11166 89
imp 11167 89
imp 11146 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 2566
imp 11145 11174
imp 11111 11175
all 11176
all 11177
all 11178
imp 207 11179
imp 2492 11180
imp 10587 11181
all 11182
spec 2577 285 3289
spec 11183 142 11184
spec 11092 127 11185
mp 2589 11186 3289
mp 1668 11187 3289
mp 1092 11188 3289
spec 10997 17 11189
spec 10924 5 11190
spec 10821 1 11191
mp 2590 3289 3289
intro 11193
intro 11194
mp 2594 3289 11195
intro 11196
dne 11197
mp 2589 11198 3289
mp 2514 11192 11199
mp 2596 3289 3289
intro 11201
intro 11202
mp 2599 3289 11203
intro 11204
dne 11205
mp 2589 11206 3289
mp 2534 11200 11207
mp 2601 3289 3289
intro 11209
intro 11210
mp 2604 3289 11211
intro 11212
dne 11213
mp 2589 11214 3289
mp 2565 11208 11215
mp 2566 3289 11216
intro 11217
mp 2591 10744 11218
intro 11219
dne 11220
intro 11221
intro 11222
intro 11223
gen 11224
gen 11225
gen 11226
intro 11227
intro 11228
gen 11229
gen 11230
gen 11231
mp 2616 10707 11232
intro 11233
= 127 18
imp 3038 942
imp 1358 3056
all 11237
all 11238
imp 11239 1527
imp 11240 89
imp 11241 89
imp 265 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11250 1869
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 11255 10806
imp 11256 89
imp 11257 89
imp 2515 11258
imp 11259 89
imp 11260 89
imp 11236 11261
imp 11262 89
imp 11263 89
all 11264
= 142 2411
imp 10925 940
imp 5007 10928
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11272 10937
imp 11273 89
imp 11274 89
imp 11267 11275
imp 11276 89
imp 11277 89
imp 4993 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
+ 142 127
= 1 11284
imp 11283 11285
imp 3038 2412
imp 10746 2412
imp 2421 3056
all 11289
all 11290
imp 11291 2442
imp 11292 89
imp 11293 89
imp 265 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
= 2454 5411
imp 11303 89
imp 11302 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
= 3083 69
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
imp 10766 11314
imp 3081 11315
imp 11316 89
imp 11309 11317
imp 11318 89
imp 11319 89
imp 11288 11320
imp 11321 89
imp 11322 89
imp 11287 11323
imp 11324 89
= 11284 0
imp 10592 11326
imp 10823 11326
+ 1411 827
= 184 11329
imp 11330 89
all 11331
imp 11332 89
imp 11333 2765
all 11334
all 11335
+ 794 628
s 11337
* 11338 5
s 11339
= 769 11340
imp 11341 89
all 11342
imp 11343 89
* 1 11340
+ 11345 127
= 17 11346
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
imp 11344 11351
imp 11352 89
imp 11353 89
imp 11336 11354
imp 11355 89
imp 11356 89
imp 265 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 10837
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 11370 10846
imp 11371 89
imp 11372 89
imp 11328 11373
imp 11374 89
imp 11375 89
imp 11327 11376
imp 11377 89
= 5157 0
imp 11379 940
= 64 5518
imp 11381 89
imp 11064 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11379 89
imp 11388 2723
imp 2716 11389
imp 11390 89
imp 11387 11391
imp 11392 89
imp 11393 89
imp 11380 11394
imp 11395 89
imp 11396 89
imp 11053 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
+ 285 142
= 1 11403
imp 11402 11404
all 11405
imp 11378 11406
= 5518 0
imp 11408 940
= 64 5767
imp 11410 89
imp 11157 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11408 89
imp 11417 3634
imp 3627 11418
imp 11419 89
imp 11416 11420
imp 11421 89
imp 11422 89
imp 11409 11423
imp 11424 89
imp 11425 89
imp 11146 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 1037
all 11432
imp 11280 11433
all 11434
imp 11064 995
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 1005 2723
imp 2716 11441
imp 11442 89
imp 11440 11443
imp 11444 89
imp 11445 89
imp 943 11446
imp 11447 89
imp 11448 89
imp 11053 11449
imp 11450 89
imp 8372 1703
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 1668 3756
imp 3750 11457
imp 11458 89
imp 11456 11459
imp 11460 89
imp 11461 89
imp 1687 11462
imp 11463 89
imp 11464 89
imp 8512 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 1037
all 11471
imp 11451 11472
all 11473
all 11474
spec 1932 628 3289
spec 11475 2455 11476
spec 11435 2411 11477
spec 11407 59 11478
= 1539 628
imp 11480 89
imp 3149 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
= 3083 17
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
imp 3238 11491
imp 3081 11492
imp 11493 89
imp 11486 11494
imp 11495 89
imp 11496 89
imp 10781 11497
imp 11498 89
imp 11499 89
imp 3134 11500
imp 11501 89
imp 10592 1624
imp 2799 1624
imp 2893 3467
imp 11505 89
imp 11506 89
imp 265 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
= 1252 794
imp 11516 89
imp 11515 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
= 3796 127
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 3268 11527
imp 3371 11528
imp 11529 89
imp 11522 11530
imp 11531 89
imp 11532 89
imp 11504 11533
imp 11534 89
imp 11535 89
imp 11503 11536
imp 11537 89
imp 10607 3232
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
imp 11543 10908
imp 11544 89
imp 11545 89
imp 10781 11546
imp 11547 89
imp 11548 89
imp 10593 11549
imp 11550 89
* 1 163
= 11552 2810
imp 11553 89
imp 11365 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
= 3796 163
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
imp 10843 11564
imp 3371 11565
imp 11566 89
imp 11559 11567
imp 11568 89
imp 11569 89
imp 11328 11570
imp 11571 89
imp 11572 89
imp 11327 11573
imp 11574 89
imp 11551 11575
imp 11538 11576
imp 3238 11577
imp 3268 11578
imp 3382 11579
imp 3387 1866
imp 2740 1866
imp 5275 3605
imp 11583 89
imp 11584 89
imp 265 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
= 1539 827
imp 11594 89
imp 11593 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
= 3424 17
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
imp 3157 11605
imp 2629 11606
imp 11607 89
imp 11600 11608
imp 11609 89
imp 11610 89
imp 11582 11611
imp 11612 89
imp 11613 89
imp 11581 11614
imp 11615 89
imp 3387 1624
imp 2890 3404
all 11618
all 11619
imp 11620 3467
imp 11621 89
imp 11622 89
imp 265 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11631 3262
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 11636 3904
imp 11637 89
imp 11638 89
imp 11504 11639
imp 11640 89
imp 11641 89
imp 11617 11642
imp 11643 89
= 11403 0
imp 3387 11645
imp 10925 11645
+ 1626 1411
= 184 11648
imp 11649 89
all 11650
imp 11651 89
imp 11652 3404
all 11653
all 11654
s 2417
* 11656 5
s 11657
= 769 11658
imp 11659 89
all 11660
imp 11661 89
* 1 11658
+ 11663 127
= 17 11664
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
imp 11662 11669
imp 11670 89
imp 11671 89
imp 11655 11672
imp 11673 89
imp 11674 89
imp 265 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
= 2454 5157
imp 11684 89
imp 11683 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
= 3424 69
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
imp 10934 11695
imp 2629 11696
imp 11697 89
imp 11690 11698
imp 11699 89
imp 11700 89
imp 11647 11701
imp 11702 89
imp 11703 89
imp 11646 11704
imp 11705 89
imp 11644 11706
imp 11616 11707
imp 3268 11708
imp 3157 11709
imp 2640 11710
all 11711
= 1539 1411
imp 11713 89
imp 2859 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
= 2718 17
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
imp 3082 11724
imp 2716 11725
imp 11726 89
imp 11719 11727
imp 11728 89
imp 11729 89
imp 3040 11730
imp 11731 89
imp 11732 89
imp 2823 11733
imp 11734 89
imp 11036 3151
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 3968
imp 11741 89
imp 11742 89
imp 10400 11743
imp 11744 89
imp 11745 89
imp 11024 11746
imp 11747 89
+ 621 17
= 11749 0
imp 2645 11750
imp 11379 11750
+ 2320 794
= 184 11753
imp 11754 89
all 11755
imp 11756 89
imp 11757 2672
all 11758
all 11759
+ 1411 621
s 11761
* 11762 5
s 11763
= 769 11764
imp 11765 89
all 11766
imp 11767 89
* 1 11764
+ 11769 127
= 17 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
imp 11768 11775
imp 11776 89
imp 11777 89
imp 11760 11778
imp 11779 89
imp 11780 89
imp 265 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
= 2454 5518
imp 11790 89
imp 11789 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
= 2718 69
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
imp 11388 11801
imp 2716 11802
imp 11803 89
imp 11796 11804
imp 11805 89
imp 11806 89
imp 11752 11807
imp 11808 89
imp 11809 89
imp 11751 11810
imp 11811 89
imp 11748 11812
imp 11735 11813
imp 3157 11814
imp 3082 11815
imp 3556 11816
all 11817
all 11818
= 1539 1626
imp 11820 89
imp 5124 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
= 3629 17
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 3628 11831
imp 3627 11832
imp 11833 89
imp 11826 11834
imp 11835 89
imp 11836 89
imp 4229 11837
imp 11838 89
imp 11839 89
imp 5110 11840
imp 11841 89
imp 11126 3072
imp 11843 89
imp 11844 89
all 11845
imp 11846 89
imp 11847 4122
imp 11848 89
imp 11849 89
imp 11025 11850
imp 11851 89
imp 11852 89
imp 11112 11853
imp 11854 89
imp 3561 2412
imp 11408 2412
imp 2421 3585
all 11858
all 11859
imp 11860 2442
imp 11861 89
imp 11862 89
imp 265 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
= 2454 5767
imp 11872 89
imp 11871 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
= 3629 69
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 11417 11883
imp 3627 11884
imp 11885 89
imp 11878 11886
imp 11887 89
imp 11888 89
imp 11857 11889
imp 11890 89
imp 11891 89
imp 11856 11892
imp 11893 89
imp 11855 11894
imp 11842 11895
imp 3082 11896
imp 3628 11897
imp 3704 11898
all 11899
all 11900
all 11901
= 1539 2320
imp 11903 89
imp 3741 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
= 3751 17
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
imp 2967 11914
imp 3750 11915
imp 11916 89
imp 11909 11917
imp 11918 89
imp 11919 89
imp 2945 11920
imp 11921 89
imp 11922 89
imp 3710 11923
imp 11924 89
imp 7964 1703
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 11930 11459
imp 11931 89
imp 11932 89
imp 1754 11933
imp 11934 89
imp 11935 89
imp 7948 11936
imp 11937 89
imp 3709 2412
* 1626 142
= 11940 0
imp 11941 2412
imp 2421 3727
all 11943
all 11944
imp 11945 2442
imp 11946 89
imp 11947 89
imp 265 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
* 2320 285
= 2454 11957
imp 11958 89
imp 11956 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
imp 11941 89
= 3751 69
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 11965 11970
imp 3750 11971
imp 11972 89
imp 11964 11973
imp 11974 89
imp 11975 89
imp 11942 11976
imp 11977 89
imp 11978 89
imp 11939 11979
imp 11980 89
imp 11938 11981
imp 11925 11982
imp 1668 11983
imp 2967 11984
imp 4270 11985
all 11986
all 11987
all 11988
all 11989
imp 4382 2352
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
= 4318 17
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
imp 1875 12000
imp 4317 12001
imp 12002 89
imp 11995 12003
imp 12004 89
imp 12005 89
imp 1867 12006
imp 12007 89
imp 12008 89
imp 4368 12009
imp 12010 89
imp 8580 1703
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 1668 4323
imp 4317 12017
imp 12018 89
imp 12016 12019
imp 12020 89
imp 12021 89
imp 1754 12022
imp 12023 89
imp 12024 89
imp 8565 12025
imp 12026 89
imp 4275 2412
imp 2421 4294
all 12029
all 12030
imp 12031 2442
imp 12032 89
imp 12033 89
imp 265 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 12042 2457
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
= 4318 69
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
imp 2463 12052
imp 4317 12053
imp 12054 89
imp 12047 12055
imp 12056 89
imp 12057 89
imp 2416 12058
imp 12059 89
imp 12060 89
imp 12028 12061
imp 12062 89
imp 12027 12063
imp 12011 12064
imp 1668 12065
imp 1875 12066
imp 4440 12067
all 12068
all 12069
all 12070
all 12071
all 12072
spec 2490 628 3289
spec 12073 621 12074
spec 11990 285 12075
spec 11902 127 12076
spec 11819 17 12077
spec 11712 5 12078
spec 11580 1 12079
mp 10587 12080 3289
mp 3238 12081 3289
mp 1875 12082 3289
mp 11502 12083 3289
mp 11263 12084 3289
mp 11325 11479 12085
spec 11286 142 12086
mp 10857 12087 3289
mp 11266 3289 12088
intro 12089
gen 12090
mp 11265 3289 12091
intro 12092
dne 12093
mp 11235 3289 12094
intro 12095
gen 12096
mp 2533 3289 12097
intro 12098
dne 12099
intro 12100
intro 12101
intro 12102
gen 12103
gen 12104
gen 12105
intro 12106
intro 12107
intro 12108
gen 12109
gen 12110
gen 12111
mp 2578 11234 12112
intro 12113
imp 3038 11326
imp 10746 11326
imp 11333 3056
all 12117
all 12118
imp 12119 11354
imp 12120 89
imp 12121 89
imp 265 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
= 9397 5411
imp 12131 89
imp 12130 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
= 3083 462
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
imp 10766 12142
imp 3081 12143
imp 12144 89
imp 12137 12145
imp 12146 89
imp 12147 89
imp 12116 12148
imp 12149 89
imp 12150 89
imp 12115 12151
imp 12152 89
imp 3149 2352
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 1875 11491
imp 3081 12159
imp 12160 89
imp 12158 12161
imp 12162 89
imp 12163 89
imp 1867 12164
imp 12165 89
imp 12166 89
imp 3134 12167
imp 12168 89
imp 10592 11645
imp 10823 11645
imp 11652 2765
all 12172
all 12173
imp 12174 11672
imp 12175 89
imp 12176 89
imp 265 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
* 1 1801
= 12186 2810
imp 12187 89
imp 12185 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
= 3796 1801
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 10843 12198
imp 3371 12199
imp 12200 89
imp 12193 12201
imp 12202 89
imp 12203 89
imp 12171 12204
imp 12205 89
imp 12206 89
imp 12170 12207
imp 12208 89
= 250 51
imp 12210 89
all 12211
imp 12212 89
spec 196 51 3289
= 3383 5
imp 12215 89
all 12216
imp 12217 89
= 250 5
imp 12219 89
all 12220
imp 12221 89
imp 12218 12222
imp 2629 12223
imp 123 12222
imp 1034 12225
all 12226
spec 140 249 3289
spec 12227 794 12228
spec 12224 51 12229
mp 3371 3289 3289
intro 12231
intro 12232
mp 3381 3289 12233
intro 12234
dne 12235
mp 3371 12230 12236
mp 10592 12237 3289
mp 12213 12214 12238
intro 12239
dne 12240
intro 12241
mp 12170 3289 12242
= 0 5411
= 328 2810
imp 12245 89
all 12246
imp 12247 89
spec 7904 5411 7905
= 328 10056
imp 12250 89
all 12251
imp 12252 89
imp 361 12253
imp 5152 12254
spec 368 628 3289
spec 12255 621 12256
imp 7901 89
= 2 794
imp 12259 89
all 12260
imp 12261 89
imp 7903 361
imp 112 12263
spec 225 0 3289
spec 12264 628 12265
spec 112 628 3289
mp 12262 12266 12267
refl 0
law 12269
subst 206 0 628 3289 12270
mp 2799 3289 12271
intro 12272
mp 12258 12268 12273
mp 2805 12257 12274
= 0 621
imp 12276 89
= 2 628
imp 12278 89
all 12279
imp 12280 89
spec 12264 621 12265
spec 112 621 3289
mp 12281 12282 12283
subst 206 0 621 3289 12270
mp 2800 3289 12285
intro 12286
mp 12277 12284 12287
mp 5406 12275 12288
mp 12248 12249 12289
= 1 2810
refl 5411
law 12292
subst 12291 5411 0 3289 12293
mp 12244 12290 12294
intro 12295
mp 10823 12296 3289
intro 12297
dne 12298
intro 12299
mp 12171 3289 12300
s 1801
+ 12302 1
= 12303 11340
imp 12304 89
all 12305
imp 12306 89
+ 11345 1801
= 17 12308
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 12307 12313
imp 12314 89
imp 12315 89
imp 12119 12316
imp 12317 89
imp 12318 89
imp 265 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
* 59 462
= 12328 5411
imp 12329 89
imp 12327 12330
imp 12331 89
spec 12191 59 3289
= 1318 11658
imp 12334 89
all 12335
imp 12336 89
+ 11663 1316
= 17 12338
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 12337 12343
imp 12344 89
imp 12345 89
imp 12174 12346
imp 12347 89
imp 12348 89
imp 265 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 11515 12357
+ 2320 621
= 184 12359
imp 12360 89
all 12361
imp 12362 89
imp 12363 3404
all 12364
all 12365
s 8083
+ 12367 1
+ 1411 142
s 12369
* 12370 5
s 12371
= 12368 12372
imp 12373 89
all 12374
imp 12375 89
* 1 12372
+ 12377 8083
= 17 12378
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
imp 12376 12383
imp 12384 89
imp 12385 89
imp 12366 12386
imp 12387 89
imp 12388 89
imp 265 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 5065 12397
all 12398
imp 3870 9707
imp 12400 89
imp 12401 89
imp 265 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 9040 2672
all 12411
all 12412
= 1318 9050
imp 12414 89
all 12415
imp 12416 89
+ 9055 1316
= 17 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 12417 12423
imp 12424 89
imp 12425 89
imp 12413 12426
imp 12427 89
imp 12428 89
imp 265 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
imp 8006 12437
all 12438
all 12439
imp 10835 12440
imp 1312 3585
all 12442
all 12443
imp 12444 1336
imp 12445 89
imp 12446 89
imp 265 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 9035 12455
all 12456
all 12457
imp 5065 12458
all 12459
spec 1353 794 3289
spec 12460 285 12461
spec 12441 5 12462
mp 12410 12463 3289
spec 12399 142 12464
spec 12358 1 12465
mp 3149 12466 3289
mp 12327 3289 12467
* 69 1801
= 12469 1
* 5 127
* 12471 1539
* 2219 12471
= 12473 1
* 628 1539
* 794 12471
= 12476 3083
refl 12475
law 12478
subst 12477 1539 621 3289 12479
* 1 12471
= 12473 12481
refl 12472
law 12483
subst 12482 12471 628 3289 12484
subst 12474 12475 5411 12480 12485
* 5 2224
* 1 12487
= 1 12473
* 1 2224
* 5 12490
* 127 142
* 5 12492
* 17 12493
= 12494 1
* 64 2224
* 9195 1
* 5 70
= 12497 12498
spec 86 1 3289
spec 85 5 12500
spec 12499 2224 12501
* 59 2224
* 69 12492
* 1 12492
= 12504 12505
= 70 1539
spec 66 5 3289
spec 12507 1 12508
refl 12503
law 12510
subst 12506 59 64 12509 12511
= 1 12504
spec 8102 1 8103
spec 84 2224 12514
subst 12513 12503 12491 12515 12511
subst 12495 12503 12496 12512 12516
subst 12495 12496 12488 12502 12517
* 127 1539
* 5 12519
* 142 12471
* 17 12521
= 12522 70
= 12521 1
* 5 1801
= 12525 59
* 1 142
= 1006 12527
spec 66 127 3289
spec 12528 17 12529
refl 9397
law 12531
subst 12526 462 2224 12530 12532
* 1252 17
* 8094 1
* 5 1006
= 12535 12536
spec 85 127 12500
spec 12537 17 12538
* 370 17
* 1811 127
= 12541 1252
spec 12528 1 12529
refl 12540
law 12544
subst 12542 370 1252 12543 12545
= 1 12541
* 2033 1
* 285 59
= 12548 12549
all 12550
spec 86 127 3289
spec 12551 1 12552
spec 9217 17 12553
subst 12547 12540 12519 12554 12545
subst 12524 12540 12534 12546 12555
subst 12524 12534 9397 12539 12556
subst 12524 9397 12490 12533 12557
refl 12520
law 12559
subst 12523 12519 12490 12558 12560
* 2219 1
* 17 1006
= 12562 12563
spec 8102 127 8103
spec 12564 1539 12565
subst 12474 12520 12491 12561 12566
subst 12474 12491 12488 12518 12567
subst 12489 12472 12488 12568 12484
* 64 462
* 9195 1801
= 12571 12497
refl 12570
law 12573
subst 12572 462 2224 12530 12574
= 12469 12186
refl 12328
law 12577
subst 12576 59 64 12509 12578
subst 12470 12570 12496 12575 12579
subst 12470 12496 12488 12502 12580
subst 12470 12488 12472 12569 12581
subst 12470 12472 5411 12486 12582
mp 12329 12468 12583
intro 12584
mp 12332 12333 12585
intro 12586
mp 12193 3289 12587
= 3796 142
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
= 3424 285
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
= 3424 2033
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
imp 3429 12603
imp 12598 12604
imp 2640 12605
imp 2723 11801
imp 11724 12607
imp 3556 12608
all 12609
spec 2297 794 3289
spec 12610 127 12611
spec 12606 17 12612
mp 3382 12613 3289
= 12527 794
imp 12615 89
imp 10835 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 3268 12593
imp 3371 12622
imp 12623 89
imp 12621 12624
imp 12625 89
imp 12626 89
imp 10485 12627
imp 12628 89
imp 12629 89
imp 10822 12630
imp 12631 89
imp 3896 3151
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12637 3432
imp 12638 89
imp 12639 89
imp 10547 12640
imp 12641 89
imp 12642 89
imp 3882 12643
imp 12644 89
imp 12645 3431
imp 2646 940
imp 11064 3072
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 3486
imp 12653 89
imp 12654 89
imp 12647 12655
imp 12656 89
imp 12657 89
imp 11053 12658
imp 12659 89
imp 12660 3485
all 12661
imp 11157 995
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 1005 3634
imp 3627 12668
imp 12669 89
imp 12667 12670
imp 12671 89
imp 12672 89
imp 943 12673
imp 12674 89
imp 12675 89
imp 11146 12676
imp 12677 89
imp 12678 12669
all 12679
all 12680
spec 1579 794 3289
spec 12681 628 12682
spec 12662 285 12683
spec 12646 127 12684
mp 12632 12685 3289
mp 3371 12686 12236
mp 3268 12687 3289
mp 12593 12614 12688
= 1252 628
imp 12690 89
imp 11515 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 3238 11527
imp 3371 12697
imp 12698 89
imp 12696 12699
imp 12700 89
imp 12701 89
imp 10321 12702
imp 12703 89
imp 12704 89
imp 11503 12705
imp 12706 89
imp 11593 3262
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12712 3904
imp 12713 89
imp 12714 89
imp 10485 12715
imp 12716 89
imp 12717 89
imp 11581 12718
imp 12719 89
imp 12720 3903
imp 2740 940
imp 11064 3151
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 12727 3968
imp 12728 89
imp 12729 89
imp 12722 12730
imp 12731 89
imp 12732 89
imp 11053 12733
imp 12734 89
imp 12735 3967
all 12736
spec 12681 621 12682
spec 12737 142 12738
spec 12721 17 12739
mp 12707 12740 3289
mp 3371 12741 12236
mp 3238 12742 3289
mp 11527 12689 12743
intro 12744
intro 12745
mp 12200 12588 12746
intro 12747
mp 12203 12301 12748
intro 12749
mp 12206 12243 12750
intro 12751
intro 12752
mp 2351 3289 3289
intro 12754
intro 12755
mp 12154 3289 12756
intro 12757
dne 12758
mp 2351 12753 12759
intro 12760
mp 3149 3289 3289
intro 12762
intro 12763
mp 12154 3289 12764
intro 12765
dne 12766
mp 3149 12761 12767
intro 12768
mp 12155 12769 3289
mp 12209 3289 12770
intro 12771
gen 12772
mp 12157 3289 12773
intro 12774
dne 12775
intro 12776
mp 12160 3289 3289
intro 12778
intro 12779
mp 12162 3289 12780
intro 12781
dne 12782
mp 12160 12777 12783
intro 12784
mp 12158 3289 3289
intro 12786
intro 12787
mp 12162 3289 12788
intro 12789
dne 12790
mp 12158 12785 12791
intro 12792
mp 12163 3289 3289
intro 12794
intro 12795
mp 12165 3289 12796
intro 12797
dne 12798
mp 12163 12793 12799
intro 12800
mp 1867 3289 3289
intro 12802
intro 12803
mp 12165 3289 12804
intro 12805
dne 12806
mp 1867 12801 12807
intro 12808
mp 12166 3289 3289
intro 12810
intro 12811
mp 12168 3289 12812
intro 12813
dne 12814
mp 12166 12809 12815
intro 12816
mp 3134 3289 3289
intro 12818
intro 12819
mp 12168 3289 12820
intro 12821
dne 12822
mp 3134 12817 12823
intro 12824
mp 12169 12825 3289
intro 12826
mp 2353 3289 12756
intro 12828
dne 12829
mp 2351 12827 12830
intro 12831
mp 2350 3289 3289
intro 12833
intro 12834
mp 2353 3289 12835
intro 12836
dne 12837
mp 2350 12832 12838
intro 12839
mp 2354 12840 3289
mp 12153 3289 12841
intro 12842
gen 12843
mp 2356 3289 12844
intro 12845
dne 12846
intro 12847
mp 2365 3289 3289
intro 12849
intro 12850
mp 2367 3289 12851
intro 12852
dne 12853
mp 2365 12848 12854
intro 12855
mp 2357 3289 3289
intro 12857
intro 12858
mp 2367 3289 12859
intro 12860
dne 12861
mp 2357 12856 12862
intro 12863
mp 2368 3289 3289
intro 12865
intro 12866
mp 2370 3289 12867
intro 12868
dne 12869
mp 2368 12864 12870
intro 12871
mp 2370 3289 12804
intro 12873
dne 12874
mp 1867 12872 12875
intro 12876
mp 2371 3289 3289
intro 12878
intro 12879
mp 2373 3289 12880
intro 12881
dne 12882
mp 2371 12877 12883
intro 12884
mp 2319 3289 3289
intro 12886
intro 12887
mp 2373 3289 12888
intro 12889
dne 12890
mp 2319 12885 12891
intro 12892
mp 2374 12893 3289
intro 12894
intro 12895
intro 12896
intro 12897
intro 12898
gen 12899
gen 12900
gen 12901
gen 12902
gen 12903
gen 12904
gen 12905
mp 2491 12114 12906
intro 12907
imp 378 1096
imp 1096 378
imp 12910 89
imp 12909 12911
imp 606 2263
all 12913
imp 481 1035
imp 397 12915
all 12916
= 59 161
imp 12918 89
all 12919
imp 12920 89
imp 12921 397
imp 397 12921
imp 12923 89
imp 12922 12924
imp 12925 89
imp 12917 12926
all 12927
spec 2289 5 3289
spec 12928 1 12929
spec 2287 17 12930
mp 1861 3289 3289
intro 12932
intro 12933
mp 1863 3289 12934
intro 12935
dne 12936
spec 1860 1 12937
mp 606 12938 3289
mp 1036 12939 3289
subst 606 1 127 12940 3289
mp 2090 3289 12941
intro 12942
dne 12943
intro 12944
intro 12945
gen 12946
mp 12914 12931 12947
mp 12909 3289 3289
intro 12949
intro 12950
mp 12912 12948 12951
intro 12952
dne 12953
mp 378 12954 3289
mp 1096 3289 12955
intro 12956
intro 12957
intro 12958
intro 12959
gen 12960
gen 12961
gen 12962
mp 2298 12908 12963
intro 12964
imp 2228 397
imp 397 2228
imp 12967 89
imp 12966 12968
= 59 12492
imp 12970 89
all 12971
imp 12972 89
imp 12973 525
imp 525 12973
imp 12975 89
imp 12974 12976
imp 12977 89
imp 12917 12978
imp 12921 606
imp 606 12921
imp 12981 89
imp 12980 12982
imp 12983 89
imp 2265 12984
all 12985
spec 2277 5 3289
spec 12986 17 12987
spec 12979 1 12988
mp 2281 12989 3289
mp 12966 3289 3289
intro 12991
intro 12992
mp 12969 12990 12993
intro 12994
dne 12995
subst 1222 69 9195 9208 3289
mp 2228 12996 12997
intro 12998
mp 2282 3289 12999
= 70 127
imp 13001 89
all 13002
imp 13003 89
= 70 163
imp 13005 89
all 13006
imp 13007 89
imp 13004 13008
spec 381 1 3289
spec 380 5 13010
spec 13009 17 13011
mp 397 13012 3289
subst 1222 9195 69 10687 13013
intro 13014
mp 2283 13000 13015
intro 13016
intro 13017
gen 13018
gen 13019
gen 13020
mp 2290 12965 13021
intro 13022
* 17 51
spec 53 17 3289
= 59 163
imp 13026 89
all 13027
imp 13028 89
imp 525 2250
imp 397 13030
all 13031
imp 13032 89
imp 2246 13033
imp 13034 89
imp 13035 89
imp 97 13036
imp 13037 89
= 55 127
imp 13039 89
all 13040
imp 13041 89
imp 606 2250
imp 525 13043
all 13044
imp 13045 89
imp 13042 13046
imp 13047 89
imp 13048 89
imp 2246 13049
imp 13050 89
= 59 1801
imp 13052 89
all 13053
imp 13054 89
* 142 51
= 59 13056
imp 13057 89
all 13058
imp 13059 89
imp 13055 13060
imp 12921 13061
imp 13051 13062
= 55 142
imp 13064 89
all 13065
imp 13066 89
imp 481 2250
imp 606 13068
all 13069
imp 13070 89
imp 13067 13071
imp 13072 89
imp 13073 89
imp 13042 13074
imp 13075 89
= 59 13024
imp 13077 89
all 13078
imp 13079 89
imp 2223 13080
imp 2228 13081
imp 13076 13082
all 13083
imp 2204 606
imp 481 13085
all 13086
imp 13087 89
imp 2196 13088
imp 13089 89
imp 13090 89
imp 2200 13091
imp 13092 89
imp 2218 2228
imp 2223 13094
imp 13093 13095
all 13096
all 13097
spec 2235 1 3289
spec 2234 5 13099
spec 13098 51 13100
spec 13084 17 13101
spec 13063 1 13102
spec 2261 1 3289
spec 2260 5 13104
mp 2265 13105 3289
mp 13038 13103 13106
= 1539 70
spec 13027 17 3289
= 1 163
spec 9206 1 9207
refl 70
law 13112
subst 13110 70 1539 13111 13113
mp 13108 13109 13114
intro 13115
mp 13029 13107 13116
mp 2269 13117 3289
subst 1222 13024 17 13025 13118
intro 13119
mp 2270 3289 13120
= 70 142
imp 13122 89
all 13123
imp 13124 89
= 70 1811
imp 13126 89
all 13127
imp 13128 89
imp 13125 13129
spec 380 17 13010
spec 13130 5 13131
mp 525 13132 3289
intro 13133
mp 2271 13121 13134
intro 13135
intro 13136
gen 13137
gen 13138
gen 13139
mp 2278 13023 13140
intro 13141
spec 97 5 3289
mp 2246 3289 13143
spec 97 1 3289
mp 97 3289 13145
spec 2238 1 3289
spec 2237 51 13147
spec 12913 1 3289
mp 525 13149 3289
mp 397 13150 3289
mp 1035 13148 13151
intro 13152
intro 13153
gen 13154
mp 2253 13146 13155
intro 13156
mp 2256 13144 13157
intro 13158
intro 13159
gen 13160
gen 13161
mp 2262 13142 13162
intro 13163
spec 92 5 3289
subst 1096 5 1 3289 13165
intro 13166
gen 13167
gen 13168
mp 2239 13164 13169
intro 13170
= 59 9186
imp 13172 89
all 13173
imp 13174 89
= 59 901
imp 13176 89
all 13177
imp 13178 89
* 142 628
= 59 13180
imp 13181 89
all 13182
imp 13183 89
* 142 621
= 59 13185
imp 13186 89
all 13187
imp 13188 89
imp 13189 397
imp 13184 13190
all 13191
imp 13192 89
imp 13179 13193
imp 13194 89
imp 13195 89
imp 13175 13196
imp 13197 89
imp 13198 89
all 13199
* 285 794
= 59 13201
imp 13202 89
all 13203
imp 13204 89
imp 13205 1985
all 13206
imp 13207 89
imp 397 13208
imp 13209 89
imp 13210 89
imp 13184 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
spec 2187 8094 3289
spec 13216 12471 13217
= 70 12492
imp 13219 89
all 13220
imp 13221 89
= 370 901
imp 13223 89
all 13224
imp 13225 89
= 370 9186
imp 13227 89
all 13228
imp 13229 89
mp 13195 3289 3289
intro 13231
intro 13232
mp 13197 3289 13233
intro 13234
dne 13235
mp 13192 3289 3289
intro 13237
intro 13238
mp 13194 13236 13239
intro 13240
dne 13241
spec 13191 17 13242
= 2214 2214
spec 13228 285 3289
refl 2214
law 13246
mp 13244 13245 13247
intro 13248
mp 13230 13243 13249
= 2219 2219
spec 13224 142 3289
refl 2219
law 13253
mp 13251 13252 13254
intro 13255
mp 13226 13250 13256
= 370 9181
imp 13258 89
all 13259
imp 13260 89
= 70 9181
imp 13262 89
all 13263
imp 13264 89
imp 1096 1010
imp 2090 13266
imp 1222 1448
imp 1550 13268
all 13269
spec 1226 17 3289
spec 13270 5 13271
spec 13267 12492 13272
= 370 13185
imp 13274 89
all 13275
imp 13276 89
= 370 13180
imp 13278 89
all 13279
imp 13280 89
* 285 628
= 59 13282
imp 13283 89
all 13284
imp 13285 89
imp 13286 525
imp 13205 13287
= 70 13185
imp 13289 89
all 13290
imp 13291 89
all 13288
imp 13293 89
imp 13292 13294
= 70 13180
imp 13296 89
all 13297
imp 13298 89
imp 13295 89
imp 13300 89
imp 13299 13301
mp 13300 3289 3289
intro 13303
intro 13304
mp 13302 3289 13305
intro 13306
dne 13307
mp 13293 3289 3289
intro 13309
intro 13310
mp 13295 13308 13311
intro 13312
dne 13313
spec 13288 17 13314
mp 13281 13315 3289
mp 13277 13316 3289
mp 374 13273 13317
= 59 9191
imp 13319 89
all 13320
imp 13321 89
= 8072 2033
imp 13323 89
all 13324
imp 13325 89
imp 1222 13326
= 9257 4022
imp 13328 89
all 13329
imp 13330 89
imp 1222 13331
all 13332
spec 2191 127 3289
spec 13333 1 13334
spec 13327 142 13335
imp 2582 2204
imp 2306 13337
= 1444 621
imp 13339 89
all 13340
imp 13341 89
all 13338
imp 13343 89
imp 13342 13344
= 1444 628
imp 13346 89
all 13347
imp 13348 89
imp 13345 89
imp 13350 89
imp 13349 13351
mp 13350 3289 3289
intro 13353
intro 13354
mp 13352 3289 13355
intro 13356
dne 13357
mp 13343 3289 3289
intro 13359
intro 13360
mp 13345 13358 13361
intro 13362
dne 13363
spec 13338 1 13364
= 9215 13180
imp 13366 89
all 13367
imp 13368 89
imp 13326 1222
imp 1668 13370
imp 13331 1222
imp 1875 13372
all 13373
spec 1405 127 3289
spec 13374 1 13375
spec 13371 621 13376
mp 1092 13377 3289
subst 9948 370 5 3289 10052
mp 13299 3289 3289
intro 13380
intro 13381
mp 13302 3289 13382
intro 13383
dne 13384
subst 13205 5 370 13379 13385
mp 13369 13378 13386
mp 2582 13365 13387
= 9215 13185
imp 13389 89
all 13390
imp 13391 89
spec 13371 285 13376
mp 1092 13393 3289
mp 13292 3289 3289
intro 13395
intro 13396
mp 13295 13308 13397
intro 13398
dne 13399
subst 13286 5 370 13379 13400
mp 13392 13394 13401
mp 2204 13388 13402
mp 481 13336 13403
subst 13322 370 5 3289 13404
mp 13265 13318 13405
mp 13261 3289 13406
intro 13407
gen 13408
mp 1095 13257 13409
intro 13410
dne 13411
mp 13222 3289 13412
intro 13413
gen 13414
mp 13200 13218 13415
intro 13416
dne 13417
mp 2228 3289 13418
intro 13419
= 1 2224
= 1252 0
subst 13422 0 5 10435 10457
refl 9195
law 13424
subst 13421 9195 0 13423 13425
spec 102 1 3289
subst 1222 0 9195 13426 13427
mp 2228 3289 13428
intro 13429
mp 2492 13420 13430
intro 13431
dne 13432
intro 13433
intro 13434
intro 13435
gen 13436
gen 13437
gen 13438
gen 13439
gen 13440
mp 2236 13171 13441
intro 13442
* 1801 1
= 13444 161
imp 13445 89
all 13446
imp 13447 89
spec 13446 1 3289
* 1801 5
= 13450 1
* 142 163
= 13452 1006
refl 9213
law 13454
subst 13453 70 5 3289 13455
= 1 13452
= 13452 1
subst 13453 70 1539 13111 13455
subst 13458 12519 12490 12558 13459
subst 13457 9213 12490 13460 13455
* 12492 5
= 13462 1
* 17 1252
* 127 8094
= 13465 1
* 1539 127
* 12471 1
* 5 370
= 13468 13469
spec 85 17 12500
spec 13470 127 13471
* 70 127
* 163 142
= 13474 12527
refl 13473
law 13476
subst 13475 70 1539 13111 13477
= 1 13474
spec 9218 1 9219
spec 8101 127 13480
subst 13479 13473 13464 13481 13477
subst 13466 13473 13467 13478 13482
subst 13466 13467 12490 13472 13483
* 127 1811
= 13485 370
refl 9198
law 13487
subst 13486 370 1252 12543 13488
* 12492 1
* 127 1006
= 13490 13491
spec 9218 127 9219
spec 13492 1 13493
subst 13463 9198 13464 13489 13494
subst 13463 13464 12490 13484 13495
= 13450 64
refl 1397
law 13498
subst 13497 462 2224 12530 13499
subst 13451 9197 12490 13496 13500
subst 13451 12490 9213 13461 13501
subst 13451 9213 163 13456 13502
mp 1398 13449 13503
intro 13504
mp 13448 3289 13505
intro 13506
gen 13507
mp 1221 3289 13508
intro 13509
dne 13510
intro 13511
gen 13512
gen 13513
gen 13514
mp 2192 13443 13515
intro 13516
= 25 17
imp 13518 89
all 13519
imp 13520 89
= 128 127
imp 13522 89
all 13523
imp 13524 89
imp 481 1985
all 13526
imp 13527 89
imp 397 13528
imp 13529 89
imp 13530 89
imp 606 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 13525 13536
= 25 142
imp 13538 89
all 13539
imp 13540 89
imp 13541 2182
all 13542
spec 2185 5 3289
spec 13543 5 13544
spec 13537 1 13545
spec 107 5 3289
mp 13521 13546 13547
gen 13548
gen 13549
mp 2188 13517 13550
intro 13551
= 25 412
imp 13553 89
all 13554
imp 13555 89
imp 13556 2182
all 13557
all 13558
imp 2185 13559
all 13560
= 25 0
imp 13562 89
all 13563
imp 13564 89
imp 13565 2182
all 13566
all 13567
ind 2185
imp 525 1939
all 13570
imp 13571 89
imp 92 13572
imp 13573 89
imp 13574 89
imp 397 13575
imp 13576 89
spec 2180 1 3289
= 70 17
imp 13579 89
all 13580
imp 13581 89
imp 525 525
imp 397 13583
all 13584
imp 13585 89
imp 13582 13586
imp 13587 89
imp 13588 89
imp 1222 13589
imp 13590 89
spec 1937 5 3289
mp 13565 13592 3289
subst 1037 5 0 13593 10434
spec 1947 1 3289
subst 13591 0 5 13594 13595
mp 13577 13578 13596
intro 13597
intro 13598
gen 13599
gen 13600
mp 13568 13569 13601
imp 942 9950
= 1950 17
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
imp 532 13608
imp 13609 89
imp 602 13610
imp 13611 89
imp 13603 13612
imp 13613 89
imp 13614 89
all 13615
spec 1983 1 3289
spec 1982 5 13617
imp 2173 89
all 13619
imp 13620 89
imp 2116 89
all 13622
= 25 285
imp 13624 89
all 13625
imp 13626 89
imp 13627 2182
= 25 621
imp 13629 89
all 13630
imp 13631 89
imp 13632 2182
all 13633
spec 13634 1 3289
spec 13628 17 13635
= 7 322
imp 13637 89
all 13638
imp 13639 89
spec 247 1 3289
spec 246 127 13641
= 128 322
imp 13643 89
all 13644
imp 13645 89
imp 739 201
imp 2153 13647
= 769 17
imp 13649 89
all 13650
imp 13651 89
= 769 5
imp 13653 89
all 13654
imp 13655 89
imp 123 13656
imp 13652 13657
all 13658
spec 140 208 3289
spec 13659 17 13660
spec 13648 412 13661
mp 13611 3289 3289
intro 13663
intro 13664
mp 13613 3289 13665
intro 13666
dne 13667
= 0 17
imp 13669 89
= 2 127
imp 13671 89
all 13672
imp 13673 89
spec 12264 17 12265
spec 112 17 3289
mp 13674 13675 13676
subst 206 0 17 3289 12270
mp 942 3289 13678
intro 13679
mp 13670 13677 13680
mp 602 13668 13681
mp 532 3289 3289
intro 13683
intro 13684
mp 13609 13682 13685
intro 13686
dne 13687
mp 532 13662 13688
mp 13646 13689 3289
mp 13640 13642 13690
mp 477 13636 13691
imp 2204 2100
all 13693
imp 13694 89
imp 606 13695
imp 13696 89
imp 13697 89
imp 481 13698
imp 13699 89
imp 13700 89
all 13701
imp 13702 89
spec 13701 1 3289
= 17 127
imp 1624 13705
+ 1444 127
= 13707 142
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
imp 1800 13712
imp 13713 89
imp 2926 13714
imp 13715 89
imp 13706 13716
imp 13717 89
imp 2204 397
imp 606 13719
all 13720
imp 13721 89
imp 481 13722
imp 13723 89
imp 13724 89
imp 525 13725
imp 13726 89
imp 13727 13700
imp 13718 13728
= 5 142
imp 1866 13730
+ 1669 17
= 13732 285
imp 13733 89
all 13734
imp 13735 89
imp 13736 89
imp 787 13737
imp 13738 89
imp 4017 13739
imp 13740 89
imp 13731 13741
imp 13742 89
imp 2582 397
imp 525 13744
all 13745
imp 13746 89
imp 2204 13747
imp 13748 89
imp 13749 89
imp 397 13750
imp 13751 89
imp 2582 13719
all 13753
imp 13754 89
imp 481 13755
imp 13756 89
imp 13757 89
imp 2204 13758
imp 13759 89
imp 13752 13760
imp 13743 13761
all 13762
imp 2800 2148
+ 2358 17
= 13765 127
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 947 13770
imp 13771 89
imp 5406 13772
imp 13773 89
imp 13764 13774
imp 13775 89
imp 2306 397
imp 525 13777
all 13778
imp 13779 89
imp 2582 13780
imp 13781 89
imp 13782 89
imp 397 13783
imp 13784 89
imp 2306 1994
all 13786
imp 13787 89
imp 525 13788
imp 13789 89
imp 13790 89
imp 2582 13791
imp 13792 89
imp 13785 13793
imp 13776 13794
all 13795
all 13796
spec 2178 127 3289
spec 13797 17 13798
spec 13763 5 13799
spec 13729 1 13800
mp 2165 13801 3289
mp 2116 13802 3289
mp 2173 13704 13803
intro 13804
mp 13703 3289 13805
intro 13806
gen 13807
mp 13623 13692 13808
intro 13809
dne 13810
mp 13621 3289 13811
intro 13812
gen 13813
mp 13616 13618 13814
intro 13815
dne 13816
mp 2182 3289 13817
intro 13818
subst 13591 0 5 10435 13595
mp 13577 13578 13820
intro 13821
mp 2182 3289 13822
intro 13823
mp 2492 13819 13824
intro 13825
dne 13826
intro 13827
gen 13828
gen 13829
intro 13830
gen 13831
mp 13561 13602 13832
mp 2186 13552 13833
intro 13834
imp 481 13719
all 13836
imp 13837 89
imp 481 13838
imp 13839 89
imp 13840 89
imp 606 13841
imp 13842 89
imp 13843 13700
imp 2204 1985
all 13845
imp 13846 89
imp 397 13847
imp 13848 89
imp 13849 89
imp 481 13850
imp 13851 89
imp 525 13719
all 13853
imp 13854 89
imp 481 13855
imp 13856 89
imp 13857 89
imp 397 13858
imp 13859 89
imp 13852 13860
all 13861
spec 2005 17 3289
spec 13862 127 13863
spec 13844 1 13864
+ 142 1444
= 2043 13866
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
all 13871
imp 13872 89
+ 142 4022
+ 285 1669
= 13874 13875
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 13727 13843
imp 13882 13883
+ 285 9260
+ 127 2358
= 13885 13886
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 481 13744
all 13894
imp 13895 89
imp 2204 13896
imp 13897 89
imp 13898 89
imp 606 13899
imp 13900 89
imp 13901 13752
imp 13893 13902
all 13903
+ 142 8138
+ 127 3083
= 13905 13906
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 606 13777
all 13914
imp 13915 89
imp 2582 13916
imp 13917 89
imp 13918 89
imp 525 13919
imp 13920 89
imp 13921 13785
imp 13913 13922
all 13923
all 13924
spec 2121 127 3289
spec 13925 5 13926
spec 13904 17 13927
spec 13884 1 13928
imp 1624 1746
+ 1444 5
= 13931 142
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
imp 1810 13936
imp 13937 89
imp 2926 13938
imp 13939 89
imp 13930 13940
imp 13941 89
+ 17 4022
= 13943 13875
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 13942 13950
imp 940 1858
= 1968 285
imp 13953 89
all 13954
imp 13955 89
imp 13956 89
imp 349 13957
imp 13958 89
imp 332 13959
imp 13960 89
imp 13952 13961
imp 13962 89
+ 621 370
= 2021 13964
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13963 13971
all 13972
spec 2146 17 3289
spec 13973 127 13974
spec 13951 5 13975
mp 2165 13976 3289
mp 13873 13929 13977
mp 2116 13978 3289
mp 2108 13865 13979
intro 13980
intro 13981
gen 13982
gen 13983
gen 13984
gen 13985
mp 2179 13835 13986
intro 13987
imp 1841 89
all 13989
spec 5090 5 5091
+ 285 1006
= 2065 13992
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
spec 13997 1 3289
+ 5 70
* 17 0
+ 127 14002
= 14001 14003
spec 2138 0 3289
= 2021 1
+ 163 17
= 14007 1
* 127 0
+ 142 14009
= 1 14010
= 14010 1
+ 127 0
add0 127
law 14014
= 14010 143
mul0 17
law 14017
refl 14003
law 14019
subst 14016 14002 0 14018 14020
subst 14012 14013 127 14015 14021
subst 14011 14003 127 14022 14020
= 5 127
imp 942 14024
+ 370 17
= 14026 142
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
imp 844 14031
imp 14032 89
imp 602 14033
imp 14034 89
imp 14025 14035
imp 14036 89
= 162 285
imp 14038 89
imp 1810 14039
imp 14040 89
imp 14041 89
all 14042
imp 14043 89
imp 473 14044
imp 14045 89
imp 1050 14046
imp 14047 89
imp 1049 1858
+ 1006 5
= 14050 285
imp 14051 89
all 14052
imp 14053 89
imp 14054 89
imp 1145 14055
imp 14056 89
imp 473 14057
imp 14058 89
imp 14049 14059
imp 14060 89
imp 14061 1831
imp 14048 14062
+ 8059 1
= 14064 621
imp 14065 89
imp 2930 14066
imp 14067 89
imp 14068 89
all 14069
imp 14070 89
imp 2926 14071
imp 14072 89
imp 1687 14073
imp 14074 89
imp 1624 5098
= 13931 621
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 1810 14081
imp 14082 89
imp 2926 14083
imp 14084 89
imp 14076 14085
imp 14086 89
imp 14087 1813
imp 14075 14088
all 14089
= 1146 628
imp 14091 89
imp 1145 14092
imp 14093 89
imp 14094 89
all 14095
imp 14096 89
imp 602 14097
imp 14098 89
imp 943 14099
imp 14100 89
imp 942 2583
= 1950 628
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
imp 532 14107
imp 14108 89
imp 602 14109
imp 14110 89
imp 14102 14111
imp 14112 89
imp 14113 5830
imp 14101 14114
all 14115
all 14116
spec 2134 127 3289
spec 14117 17 14118
spec 14090 1 14119
spec 14063 5 14120
mp 1841 14121 3289
mp 14037 14122 3289
subst 14008 127 14003 14023 14123
+ 1539 5
= 1 14007
= 14007 42
refl 1968
law 14128
subst 14127 70 1539 13111 14129
subst 14126 1968 14125 14130 14129
+ 5 1539
= 25 42
spec 15 5 3289
spec 14133 1539 14134
= 2021 25
refl 14001
law 14137
subst 14136 70 1539 13111 14138
subst 14006 14132 14125 14135 14139
subst 14006 14125 1968 14131 14140
subst 14006 1968 14003 14124 14141
mp 14004 14005 14142
intro 14143
mp 2140 14000 14144
intro 14145
mp 13999 3289 14146
intro 14147
gen 14148
mp 13990 13991 14149
intro 14150
dne 14151
intro 14152
gen 14153
gen 14154
gen 14155
mp 2147 13988 14156
intro 14157
= 4066 285
imp 14159 89
imp 1810 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
imp 473 14165
imp 14166 89
imp 1511 14167
imp 14168 89
imp 14061 1150
imp 14169 14170
imp 473 14171
imp 14087 1816
imp 14075 14173
imp 2926 14174
all 14175
imp 14113 5833
imp 14101 14177
imp 602 14178
all 14179
all 14180
spec 2128 127 3289
spec 14181 17 14182
spec 14176 5 14183
spec 14172 1 14184
mp 602 14185 13681
mp 1157 14186 3289
mp 1961 14187 3289
mp 1129 3289 3289
intro 14189
intro 14190
mp 1131 14188 14191
intro 14192
dne 14193
mp 1129 3289 14194
intro 14195
= 554 1
mp 1949 3289 3289
intro 14198
intro 14199
mp 1960 3289 14200
intro 14201
dne 14202
mp 942 14203 3289
spec 3 1 3289
= 554 13
* 0 5
spec 49 5 3289
= 462 1539
subst 14209 17 0 3289 9783
subst 10453 14207 0 14208 14210
refl 1128
law 14212
subst 14206 69 0 14211 14213
subst 14197 2 1 14205 14214
subst 14197 1 127 14204 14215
mp 1129 3289 14216
intro 14217
mp 1005 14196 14218
intro 14219
dne 14220
intro 14221
intro 14222
gen 14223
gen 14224
gen 14225
gen 14226
mp 2135 14158 14227
intro 14228
mp 1154 3289 3289
intro 14230
intro 14231
mp 1156 3289 14232
intro 14233
dne 14234
mp 602 14235 3289
= 554 142
imp 14237 89
imp 2153 14238
imp 14239 89
= 2154 285
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
imp 2153 14245
imp 14246 89
imp 1800 14242
imp 14248 89
= 2931 621
imp 14250 89
imp 2930 14251
imp 14252 89
imp 2148 89
imp 10708 14254
+ 1801 5
= 14256 285
imp 14257 89
imp 620 14258
imp 14259 89
= 769 621
imp 14261 89
all 14262
imp 14263 89
+ 2414 17
= 14265 621
imp 14266 89
imp 14264 14267
imp 14268 89
+ 2033 1
= 14270 621
imp 14271 89
imp 2930 14272
imp 14273 89
= 142 5
imp 14275 1818
imp 14276 89
imp 14274 14277
imp 14269 14278
= 323 628
imp 14280 89
all 14281
imp 14282 89
+ 2455 127
= 14284 628
imp 14285 89
imp 14283 14286
imp 14287 89
= 4023 628
imp 14289 89
imp 4021 14290
imp 14291 89
= 285 5
imp 10708 89
imp 14293 14294
imp 14295 89
imp 14292 14296
imp 14288 14297
all 14298
= 769 794
imp 14300 89
all 14301
imp 14302 89
+ 5411 17
= 14304 794
imp 14305 89
imp 14303 14306
imp 14307 89
= 9420 794
imp 14309 89
imp 5410 14310
imp 14311 89
= 621 5
imp 14313 1818
imp 14314 89
imp 14312 14315
imp 14308 14316
all 14317
all 14318
= 769 827
imp 14320 89
all 14321
imp 14322 89
* 794 127
+ 14324 17
= 14325 827
imp 14326 89
imp 14323 14327
imp 14328 89
+ 8138 1
= 14330 827
imp 14331 89
imp 2809 14332
imp 14333 89
imp 14334 1820
imp 14329 14335
all 14336
all 14337
all 14338
= 1802 1411
imp 14340 89
imp 1800 14341
imp 14342 89
= 1812 1411
imp 14344 89
imp 1810 14345
imp 14346 89
imp 14347 1820
imp 14343 14348
all 14349
all 14350
all 14351
all 14352
spec 1827 285 3289
spec 14353 142 14354
spec 14339 127 14355
spec 14319 5 14356
spec 14299 1 14357
spec 14279 17 14358
mp 14260 14359 3289
mp 14249 14360 3289
mp 2148 3289 3289
intro 14362
intro 14363
mp 14255 14361 14364
intro 14365
dne 14366
subst 14253 5 17 14367 3289
intro 14368
mp 1800 3289 3289
mp 14241 14370 3289
intro 14371
mp 14249 14369 14372
mp 1806 3289 14373
intro 14374
gen 14375
mp 14243 3289 14376
intro 14377
dne 14378
intro 14379
mp 14244 3289 3289
intro 14381
intro 14382
mp 14246 3289 14383
intro 14384
dne 14385
mp 14244 14380 14386
intro 14387
mp 2153 3289 3289
intro 14389
intro 14390
mp 14246 3289 14391
intro 14392
dne 14393
mp 2153 14388 14394
intro 14395
imp 1049 13730
imp 473 14247
imp 14398 89
imp 14397 14399
mp 14398 3289 3289
intro 14401
intro 14402
mp 14400 3289 14403
intro 14404
dne 14405
mp 473 14406 3289
mp 14247 14396 14407
intro 14408
mp 1147 3289 3289
intro 14410
intro 14411
mp 1149 3289 14412
intro 14413
dne 14414
mp 1147 14409 14415
intro 14416
mp 1145 3289 3289
intro 14418
intro 14419
mp 1149 3289 14420
intro 14421
dne 14422
mp 1145 14417 14423
intro 14424
mp 1150 14425 3289
mp 14240 3289 14426
intro 14427
gen 14428
mp 1152 14236 14429
intro 14430
dne 14431
intro 14432
intro 14433
intro 14434
gen 14435
gen 14436
gen 14437
gen 14438
mp 2129 14229 14439
intro 14440
+ 127 69
+ 0 70
= 14442 14443
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
spec 2031 1 3289
spec 2030 5 14451
+ 142 69
= 14453 14443
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
all 14458
imp 14459 89
+ 142 70
= 14442 14461
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
+ 142 163
+ 285 370
= 14469 14470
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
+ 285 163
+ 17 370
= 14478 14479
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
= 14469 14479
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
all 14491
imp 14492 89
imp 14486 14493
imp 14477 14494
+ 285 1811
= 14496 2075
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
= 14496 2066
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 2073 14510
imp 14503 14511
all 14512
spec 2063 1 3289
spec 2062 5 14514
spec 14513 17 14515
spec 14495 0 14516
+ 127 70
= 14453 14518
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
= 2021 14470
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 14486 14532
spec 2085 1 3289
spec 2084 17 14534
spec 14533 5 14535
= 70 285
imp 14537 89
all 14538
imp 14539 89
+ 285 4022
+ 17 1669
= 14541 14542
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
all 14547
imp 14548 89
imp 14549 14486
imp 14540 14550
imp 10543 89
all 14552
imp 14553 89
+ 127 9260
+ 17 2358
= 14555 14556
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 14563 2073
imp 14554 14564
all 14565
spec 2095 1 3289
spec 2094 127 14567
spec 14566 17 14568
spec 14551 5 14569
mp 2105 3289 3289
intro 14571
intro 14572
mp 2107 3289 14573
intro 14574
dne 14575
mp 606 3289 3289
intro 14577
intro 14578
mp 2104 14576 14579
intro 14580
dne 14581
mp 606 14570 14582
mp 2042 14583 3289
mp 14525 14536 14584
mp 14468 14517 14585
spec 2098 1 3289
spec 2097 17 14587
mp 525 3289 3289
intro 14589
intro 14590
mp 2107 3289 14591
intro 14592
dne 14593
mp 525 14588 14594
mp 14460 14586 14595
mp 14450 14452 14596
mp 397 3289 14597
mp 606 3289 14582
imp 2204 525
imp 481 14600
all 14601
imp 14602 89
imp 14540 14603
imp 14604 89
imp 14605 89
imp 13125 14606
mp 14605 3289 3289
intro 14608
intro 14609
mp 14607 3289 14610
intro 14611
dne 14612
mp 14602 3289 3289
intro 14614
intro 14615
mp 14604 14613 14616
intro 14617
dne 14618
spec 14601 1 14619
+ 285 69
= 14621 14443
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
spec 2030 127 14451
= 14621 14461
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
+ 621 163
= 14637 14470
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
= 14637 14479
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
imp 14486 14651
imp 14644 14652
+ 628 1811
= 14654 2075
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
= 14654 2066
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 2073 14668
imp 14661 14669
all 14670
spec 2062 127 14514
spec 14671 17 14672
spec 14653 0 14673
+ 285 70
= 14453 14675
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
spec 14533 127 14535
= 70 621
imp 14684 89
all 14685
imp 14686 89
= 13885 14556
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
all 14692
imp 14693 89
imp 14694 14486
imp 14687 14695
= 370 628
imp 14697 89
all 14698
imp 14699 89
+ 127 8138
+ 17 3083
= 14701 14702
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
imp 14709 2073
imp 14700 14710
all 14711
spec 2094 142 14567
spec 14712 17 14713
spec 14696 127 14714
mp 481 14715 3289
+ 142 1669
= 14541 14717
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
+ 621 9260
= 14725 14556
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
+ 17 9260
+ 621 2358
= 14733 14734
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
imp 14732 14741
+ 17 8138
= 14743 13906
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
imp 14709 14750
all 14751
spec 2085 142 3289
spec 14752 127 14753
spec 14742 17 14754
mp 14724 14755 3289
mp 13882 14716 14756
mp 14682 14683 14757
mp 14636 14674 14758
mp 525 14588 3289
mp 14460 14759 14760
mp 14628 14629 14761
mp 606 14620 14762
mp 481 14763 3289
intro 14764
intro 14765
gen 14766
mp 2110 14599 14767
intro 14768
mp 2113 14598 14769
intro 14770
intro 14771
intro 14772
gen 14773
gen 14774
gen 14775
gen 14776
mp 2122 14441 14777
intro 14778
+ 0 1006
= 2065 14780
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
+ 17 14009
= 14788 2022
imp 14789 89
all 14790
imp 14791 89
spec 14785 0 3289
+ 5 14002
= 14794 14443
spec 14790 1 3289
= 14788 1
= 163 1
+ 0 163
= 1 14799
= 14799 1
+ 0 1539
spec 3 1539 3289
= 14799 2
refl 14443
law 14805
subst 14804 70 1539 13111 14806
subst 14801 14802 1539 14803 14807
subst 14800 14443 1539 14808 14806
subst 14798 1539 14443 14809 13111
subst 13110 70 5 3289 13113
subst 1817 70 14443 14810 14811
+ 5 0
add0 5
law 14814
= 14788 25
refl 14794
law 14817
subst 14816 14002 0 14018 14818
subst 14797 14813 5 14815 14819
subst 14797 5 14443 14812 14820
mp 14795 14796 14821
intro 14822
mp 14792 14793 14823
intro 14824
mp 14787 3289 14825
intro 14826
gen 14827
mp 1221 3289 14828
intro 14829
dne 14830
intro 14831
gen 14832
gen 14833
mp 2099 14779 14834
intro 14835
+ 127 1669
= 13874 14837
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
+ 142 2358
= 13885 14845
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
+ 621 8138
+ 285 3083
= 14853 14854
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
* 628 462
+ 285 14862
= 14863 14845
imp 14864 89
all 14865
imp 14866 89
spec 14859 69 3289
* 621 69
+ 142 14869
+ 127 9258
= 14870 14871
spec 14865 70 3289
= 14863 1
* 9249 5
+ 142 14875
* 628 127
* 14877 17
+ 285 14878
= 14879 1
+ 285 9249
= 14881 1
= 13874 1
+ 127 9257
* 14877 5
+ 142 14885
= 14886 1
* 1 9242
+ 14888 127
* 628 163
+ 142 14890
= 1 14891
= 14891 1
+ 127 14888
+ 1 142
= 143 14895
spec 15 127 3289
spec 14896 14888 14897
= 14891 143
= 14890 1
* 621 1539
* 628 12471
= 14902 1
* 1 9249
* 5 14877
= 14905 59
* 1 628
= 2358 14907
spec 66 621 3289
spec 14908 17 14909
refl 14904
law 14911
subst 14906 9249 9242 14910 14912
* 9234 17
* 862 1
* 5 2358
= 14915 14916
spec 85 621 12500
spec 14917 17 14918
* 1669 17
* 9260 127
= 14921 1252
spec 14908 1 14909
refl 14920
law 14924
subst 14922 1669 9234 14923 14925
= 1 14921
* 8138 1
* 794 59
= 14928 14929
all 14930
spec 86 621 3289
spec 14931 1 14932
spec 9263 17 14933
subst 14927 14920 14901 14934 14925
subst 14903 14920 14914 14926 14935
subst 14903 14914 14904 14919 14936
subst 14903 14904 14888 14913 14937
= 14890 2358
refl 9258
law 14940
subst 14939 70 1539 13111 14941
subst 14900 14901 14888 14938 14942
refl 14871
law 14944
subst 14899 9258 14888 14943 14945
subst 14893 14894 14889 14898 14946
subst 14892 14871 14889 14947 14945
= 14886 143
= 14885 1
* 127 628
* 14951 5
= 14952 1
* 17 9234
* 127 862
= 14955 1
* 1539 621
spec 13470 621 13471
* 70 621
* 163 628
= 14960 14907
refl 14959
law 14962
subst 14961 70 1539 13111 14963
= 1 14960
spec 8101 621 13480
subst 14965 14959 14954 14966 14963
subst 14956 14959 14957 14964 14967
subst 14956 14957 14888 14958 14968
* 127 9260
= 14970 370
refl 9244
law 14972
subst 14971 1669 9234 14923 14973
* 14951 1
* 127 2358
= 14975 14976
spec 9218 621 9219
spec 14977 1 14978
subst 14953 9244 14954 14974 14979
subst 14953 14954 14888 14969 14980
= 14885 64
refl 9257
law 14983
subst 14982 9249 9242 14910 14984
subst 14950 9243 14888 14981 14985
refl 14884
law 14987
subst 14949 9257 14888 14986 14988
subst 14887 14894 14889 14898 14989
subst 14887 14889 14871 14948 14990
+ 142 64
= 13874 14992
= 1 14877
refl 9249
law 14995
subst 14994 9249 285 3289 14996
refl 2035
law 14998
subst 14993 285 9249 14997 14999
subst 14883 14884 14871 14991 15000
subst 14882 2035 14871 15001 3289
+ 285 1539
= 14879 15003
refl 14876
law 15005
subst 15004 9249 285 3289 15006
subst 14880 2034 14871 15002 15007
* 5 9242
+ 15009 142
= 1 14879
+ 142 15009
+ 1 285
= 1505 15013
spec 15 142 3289
spec 15014 15009 15015
= 14879 1505
= 14878 1
* 9242 5
* 14951 17
= 15020 1
* 17 1173
* 17 628
* 127 15023
= 15024 1
* 9195 621
spec 9199 621 9200
* 69 621
* 462 628
= 15029 14907
refl 15028
law 15031
subst 15030 69 9195 9208 15032
= 1 15029
spec 9214 621 9220
subst 15034 15028 15022 15035 15032
subst 15025 15028 15026 15033 15036
subst 15025 15026 15009 15027 15037
* 17 4022
* 628 17
* 127 15040
= 15041 370
spec 14908 5 14909
refl 15039
law 15044
subst 15042 4022 1173 15043 15045
spec 14977 5 14978
subst 15021 15039 15022 15046 15047
subst 15021 15022 15009 15038 15048
= 14878 1539
refl 14875
law 15051
subst 15050 9249 9242 14910 15052
subst 15018 15019 15009 15049 15053
subst 15017 14875 15009 15054 15006
subst 14880 15012 15010 15016 15055
subst 15011 14876 15010 15056 15006
= 14863 1505
= 14862 1
* 621 9195
* 628 2224
= 15061 1
* 5 9249
* 17 14877
= 15064 70
refl 15063
law 15066
subst 15065 9249 9242 14910 15067
* 1173 17
* 15023 1
* 17 2358
= 15070 15071
spec 8102 621 8103
spec 15072 17 15073
* 4022 17
* 15040 127
= 15076 1252
refl 15075
law 15078
subst 15077 4022 1173 15043 15079
= 1 15076
* 15040 1
* 628 70
= 15082 15083
spec 14931 5 14932
spec 15084 17 15085
subst 15081 15075 15060 15086 15079
subst 15062 15075 15069 15080 15087
subst 15062 15069 15063 15074 15088
subst 15062 15063 15009 15068 15089
= 14862 2358
refl 14869
law 15092
subst 15091 69 9195 9208 15093
subst 15059 15060 15009 15090 15094
refl 14870
law 15096
subst 15058 14869 15009 15095 15097
subst 14874 15012 15010 15016 15098
subst 14874 15010 14876 15057 15099
subst 14874 14876 14871 15008 15100
mp 14872 14873 15101
intro 15102
mp 14867 14868 15103
intro 15104
mp 14861 3289 15105
intro 15106
gen 15107
mp 2038 3289 15108
intro 15109
dne 15110
mp 14852 3289 15111
intro 15112
gen 15113
mp 2041 3289 15114
intro 15115
dne 15116
mp 14844 3289 15117
intro 15118
gen 15119
mp 2089 3289 15120
intro 15121
dne 15122
intro 15123
intro 15124
gen 15125
gen 15126
gen 15127
gen 15128
mp 2096 14836 15129
intro 15130
spec 13880 1 3289
= 2066 2065
spec 13868 5 3289
+ 142 8059
= 1 15135
refl 2065
law 15137
subst 15136 2065 2066 3289 15138
mp 15133 15134 15139
intro 15140
mp 13870 15132 15141
intro 15142
mp 13882 3289 15143
intro 15144
gen 15145
mp 2069 3289 15146
intro 15147
dne 15148
mp 13873 3289 15149
intro 15150
gen 15151
mp 2072 3289 15152
intro 15153
dne 15154
intro 15155
gen 15156
gen 15157
gen 15158
mp 2086 15131 15159
intro 15160
= 14541 14837
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
= 14725 14845
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
+ 628 8138
= 15176 14854
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
+ 794 10056
+ 621 3796
= 15184 15185
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
* 794 148
+ 628 15193
= 15194 14854
imp 15195 89
all 15196
imp 15197 89
spec 15190 150 3289
* 628 150
+ 621 15200
* 628 25
+ 142 15202
= 15201 15203
spec 15196 25 3289
= 15194 1
+ 621 14877
+ 15207 9260
+ 628 8120
* 794 17
+ 15209 15210
= 15211 1
+ 285 15040
+ 15213 9260
+ 621 14324
+ 15215 15210
= 15216 1
+ 13885 15040
+ 621 15210
+ 15219 14324
= 15220 1
+ 14845 15040
+ 285 8138
+ 15223 14324
= 15224 1
+ 15023 142
+ 14907 15226
* 794 150
+ 285 15228
= 1 15229
= 15229 1
+ 14907 15023
+ 142 15232
* 127 794
+ 1051 15234
+ 285 15235
= 15236 1
+ 142 15023
+ 14907 15238
+ 285 15234
+ 1051 15240
+ 1051 1
= 15241 15242
spec 15014 15023 15015
refl 15239
law 15245
subst 15243 15238 15226 15244 15246
+ 285 15242
+ 1051 1505
= 15248 15249
+ 621 8
+ 5 1618
= 15251 15252
all 15253
spec 34 142 3289
spec 15254 14907 15255
spec 15250 15023 15256
subst 15237 15239 15227 15247 15257
= 15229 1505
= 15228 1
* 628 42
+ 5 127
* 794 15262
= 15263 1
+ 2358 15040
+ 8138 14324
= 15266 1
+ 14907 15040
+ 1051 14324
= 15269 15242
* 1 794
= 3083 15271
spec 66 628 3289
spec 15272 17 15273
refl 15268
law 15275
subst 15270 15040 15023 15274 15276
+ 1 14324
= 15266 15278
spec 15272 1 15273
refl 15265
law 15281
subst 15279 2358 14907 15280 15282
subst 15267 15268 15232 15277 15283
* 794 8
+ 8138 3083
= 15285 15286
* 827 8
+ 10056 3796
= 15288 15289
all 15290
spec 74 628 3289
spec 15291 1 15292
spec 15287 17 15293
subst 15264 15265 15232 15284 15294
= 15228 3083
+ 1 127
= 128 15297
spec 15 17 3289
spec 15298 1 15299
refl 15202
law 15301
subst 15296 25 42 15300 15302
subst 15260 15261 15232 15295 15303
refl 15203
law 15305
subst 15259 15202 15232 15304 15306
subst 15231 15233 15227 15258 15307
subst 15230 15203 15227 15308 15306
+ 14907 142
+ 15310 15023
+ 1051 285
+ 15312 15234
= 15313 1
+ 15312 1
= 15315 15249
+ 8132 5
+ 15317 1
+ 8132 8
= 15318 15319
all 15320
spec 23 14907 3289
spec 15321 142 15322
spec 15316 15023 15323
subst 15314 15239 15227 15247 15324
+ 15310 15040
+ 15312 14324
= 15327 15315
refl 15326
law 15329
subst 15328 15040 15023 15274 15330
= 15224 15278
= 15223 1
+ 142 14907
spec 15014 14907 15015
= 15223 1505
refl 14845
law 15337
subst 15336 2358 14907 15280 15338
subst 15333 15334 15310 15335 15339
refl 15222
law 15341
subst 15332 14845 15310 15340 15342
subst 15225 15326 15311 15331 15343
subst 15225 15311 15227 15325 15344
subst 15225 15227 15203 15309 15345
= 15220 15278
refl 15218
law 15348
subst 15347 13885 14845 3289 15349
subst 15221 15222 15203 15346 15350
+ 15023 285
+ 862 15352
= 1 15220
+ 862 285
+ 15355 15023
* 17 794
+ 15357 621
+ 15358 15234
= 15359 1
+ 285 15023
+ 862 15361
+ 621 15234
+ 15357 15363
+ 15357 1
= 15364 15365
+ 1 621
= 1618 15367
spec 15 285 3289
spec 15368 15023 15369
refl 15362
law 15371
subst 15366 15361 15352 15370 15372
+ 15358 1
+ 15357 1618
= 15374 15375
* 127 827
+ 15377 5
+ 15378 1
+ 15377 8
= 15379 15380
all 15381
spec 23 862 3289
spec 15382 285 15383
spec 15376 15023 15384
subst 15360 15362 15353 15373 15385
+ 15355 15040
+ 15358 14324
= 15388 15374
refl 15387
law 15390
subst 15389 15040 15023 15274 15391
= 15219 1
+ 285 862
spec 15368 862 15369
= 15219 1618
spec 15272 5 15273
refl 13885
law 15398
subst 15396 9260 862 15397 15399
subst 15393 15394 15355 15395 15400
subst 15347 13885 15355 15401 15349
subst 15221 15387 15356 15392 15402
subst 15221 15356 15353 15386 15403
subst 15354 15218 15353 15404 15349
+ 15352 862
+ 15234 621
+ 15407 15357
= 15408 1
+ 15023 15355
+ 15234 15365
+ 15234 1
+ 15357 15412
= 15411 15413
* 142 827
+ 15415 8
+ 15415 1
+ 5 15417
= 15416 15418
all 15419
spec 34 15023 3289
spec 15420 862 15421
spec 15414 285 15422
+ 15023 15394
+ 621 15357
+ 15234 15425
= 15426 15412
refl 15424
law 15428
subst 15427 15394 15355 15395 15429
+ 15407 1
+ 15234 1618
= 15431 15432
+ 15415 5
+ 15434 1
= 15435 15416
all 15436
spec 23 15023 3289
spec 15437 285 15438
spec 15433 862 15439
subst 15409 15424 15410 15430 15440
subst 15409 15410 15353 15423 15441
+ 15352 9260
+ 15407 15210
= 15444 15431
refl 15443
law 15446
subst 15445 9260 862 15397 15447
+ 1 15210
= 15216 15449
= 15215 1
= 15215 1618
refl 15213
law 15453
subst 15452 15040 15023 15274 15454
subst 15451 15361 15352 15370 15455
refl 15214
law 15457
subst 15450 15213 15352 15456 15458
subst 15217 15443 15406 15448 15459
subst 15217 15406 15353 15442 15460
subst 15217 15353 15218 15405 15461
subst 15217 15218 15203 15351 15462
= 15211 15449
refl 15208
law 15465
subst 15464 15207 15213 3289 15466
subst 15212 15214 15203 15463 15467
+ 14951 621
+ 862 15469
= 1 15211
+ 15469 862
+ 8089 628
+ 15473 15357
= 15474 1
+ 862 621
+ 14951 15476
+ 8089 15365
+ 8089 1
+ 15357 15479
= 15478 15480
* 285 827
+ 15482 8
+ 15482 1
+ 5 15484
= 15483 15485
all 15486
spec 34 14951 3289
spec 15487 862 15488
spec 15481 621 15489
+ 621 862
+ 14951 15491
+ 628 15357
+ 8089 15493
= 15494 15479
+ 1 628
= 2314 15496
spec 15 621 3289
spec 15497 862 15498
refl 15492
law 15500
subst 15495 15491 15476 15499 15501
+ 15473 1
+ 8089 2314
= 15503 15504
+ 15482 5
+ 15506 1
= 15507 15483
all 15508
spec 23 14951 3289
spec 15509 621 15510
spec 15505 862 15511
subst 15475 15492 15477 15502 15512
subst 15475 15477 15470 15490 15513
+ 15469 9260
+ 15473 15210
= 15516 15503
refl 15515
law 15518
subst 15517 9260 862 15397 15519
= 15209 1
+ 621 14951
spec 15497 14951 15498
= 15209 2314
spec 15272 127 15273
refl 15207
law 15526
subst 15524 14877 14951 15525 15527
subst 15521 15522 15469 15523 15528
subst 15464 15207 15469 15529 15466
subst 15212 15515 15472 15520 15530
subst 15212 15472 15470 15514 15531
subst 15471 15208 15470 15532 15466
+ 862 14951
+ 621 15534
+ 15357 8089
+ 628 15536
= 15537 1
+ 862 15522
+ 628 8089
+ 15357 15540
= 15541 15365
refl 15539
law 15543
subst 15542 15522 15469 15523 15544
+ 628 15365
+ 15357 2314
= 15546 15547
+ 794 8
+ 5 3034
= 15549 15550
all 15551
spec 34 621 3289
spec 15552 862 15553
spec 15548 14951 15554
subst 15538 15539 15470 15545 15555
= 15194 2314
= 15193 1
* 628 15262
+ 17 142
* 794 15560
= 15561 1
+ 9260 14877
+ 15210 8120
= 15564 1
+ 862 14877
+ 15357 8120
= 15567 15365
refl 15566
law 15569
subst 15568 14877 14951 15525 15570
+ 1 8120
= 15564 15572
refl 15563
law 15574
subst 15573 9260 862 15397 15575
subst 15565 15566 15534 15571 15576
* 794 25
+ 15210 3083
= 15578 15579
spec 15291 5 15292
spec 15580 127 15581
subst 15562 15563 15534 15577 15582
= 15193 3083
spec 14896 5 14897
refl 15200
law 15586
subst 15584 150 15262 15585 15587
subst 15558 15559 15534 15583 15588
refl 15201
law 15590
subst 15557 15200 15534 15589 15591
subst 15206 15535 15470 15556 15592
subst 15206 15470 15208 15533 15593
subst 15206 15208 15203 15468 15594
mp 15204 15205 15595
intro 15596
mp 15198 15199 15597
intro 15598
mp 15192 3289 15599
intro 15600
gen 15601
mp 14848 3289 15602
intro 15603
dne 15604
mp 15183 3289 15605
intro 15606
gen 15607
mp 14851 3289 15608
intro 15609
dne 15610
mp 15175 3289 15611
intro 15612
gen 15613
mp 2038 3289 15614
intro 15615
dne 15616
mp 15168 3289 15617
intro 15618
gen 15619
mp 2041 3289 15620
intro 15621
dne 15622
intro 15623
intro 15624
gen 15625
gen 15626
gen 15627
gen 15628
mp 2064 15161 15629
intro 15630
+ 127 161
= 1006 15632
imp 15633 89
all 15634
imp 15635 89
= 1006 161
imp 15637 89
all 15638
imp 15639 89
+ 142 5
= 1444 15641
imp 15642 89
all 15643
imp 15644 89
= 1444 142
imp 15646 89
all 15647
imp 15648 89
imp 15645 15649
imp 1448 15650
= 1669 18
imp 15652 89
all 15653
imp 15654 89
imp 15655 3295
imp 1712 15656
all 15657
spec 2019 127 3289
spec 15658 17 15659
spec 15651 163 15660
= 163 163
spec 15638 5 3289
refl 163
law 15664
mp 15662 15663 15665
intro 15666
mp 15640 15661 15667
= 370 2021
spec 15634 1 3289
= 1811 1
= 1 15632
refl 2021
law 15673
subst 15672 2021 2022 3289 15674
+ 0 1811
= 1 15676
= 15676 1
+ 0 1252
spec 3 1252 3289
= 15676 2
refl 2022
law 15682
subst 15681 370 1252 12543 15683
subst 15678 15679 1252 15680 15684
subst 15677 2022 1252 15685 15683
subst 15671 1252 2022 15686 12543
subst 15671 2022 2021 15675 15687
mp 15669 15670 15688
intro 15689
mp 15636 15668 15690
mp 2090 3289 15691
intro 15692
gen 15693
mp 2025 3289 15694
intro 15695
dne 15696
mp 374 3289 15697
intro 15698
gen 15699
mp 2028 3289 15700
intro 15701
dne 15702
intro 15703
gen 15704
gen 15705
mp 2032 15631 15706
intro 15707
+ 5 17
= 370 15709
imp 15710 89
all 15711
imp 15712 89
= 1006 17
imp 15714 89
all 15715
imp 15716 89
= 1006 18
imp 15718 89
all 15719
imp 15720 89
imp 15721 1010
imp 15717 15722
= 1444 18
imp 15724 89
all 15725
imp 15726 89
imp 15727 1448
imp 1550 15728
all 15729
spec 2014 17 3289
spec 15730 1 15731
spec 15723 5 15732
mp 1096 15733 3289
spec 14133 1 14134
subst 1010 8 13 15735 3289
mp 15713 15734 15736
intro 15737
intro 15738
gen 15739
gen 15740
gen 15741
mp 2020 15708 15742
intro 15743
= 1006 2411
imp 15745 89
all 15746
= 1444 127
imp 15748 89
all 15749
imp 15750 89
+ 11284 1
= 15752 142
imp 15753 89
all 15754
imp 15755 89
refl 17
law 15757
subst 1746 17 0 3289 15758
spec 102 142 3289
subst 1712 0 17 15759 15760
intro 15761
= 128 0
imp 15763 89
all 15764
imp 15765 89
spec 1937 17 3289
+ 127 142
+ 15768 1
+ 0 142
= 15769 15770
imp 15771 89
all 15772
imp 15773 89
+ 15641 1
+ 0 5
= 15775 15776
imp 15777 89
all 15778
imp 15779 89
= 143 0
imp 15781 89
all 15782
imp 15783 89
imp 15780 15784
+ 584 1
= 15786 18
imp 15787 89
all 15788
imp 15789 89
= 1505 17
imp 15791 89
all 15792
imp 15793 89
imp 15790 15794
all 15795
spec 181 17 3289
spec 15796 0 15797
spec 15785 127 15798
= 15752 15770
imp 15800 89
all 15801
imp 15802 89
= 15769 11284
imp 15804 89
all 15805
imp 15806 89
+ 142 285
+ 15808 1
= 15809 11403
imp 15810 89
all 15811
imp 15812 89
+ 11403 1
= 15814 5
imp 15815 89
all 15816
imp 15817 89
= 15809 5
imp 15819 89
all 15820
imp 15821 89
imp 15818 15822
imp 15813 15823
+ 0 127
+ 285 621
+ 15826 1
= 15827 17
imp 15828 89
all 15829
imp 15830 89
= 15827 5
imp 15832 89
all 15833
imp 15834 89
imp 123 15835
imp 15831 15836
all 15837
+ 17 127
spec 140 15839 3289
spec 15838 2411 15840
spec 15824 15825 15841
= 15839 2411
= 15768 1
imp 15844 15822
spec 125 15839 3289
spec 15845 2411 15846
spec 14896 17 14897
refl 2411
law 15849
subst 11285 2411 15839 15848 15850
mp 15843 15847 15851
mp 15807 15842 15852
= 143 15770
imp 15854 89
all 15855
imp 15856 89
= 15814 285
imp 15858 89
all 15859
imp 15860 89
= 1505 5
imp 15862 89
all 15863
imp 15864 89
imp 15865 15818
imp 15861 15866
+ 621 285
+ 15868 1
= 15869 17
imp 15870 89
all 15871
imp 15872 89
= 15869 5
imp 15874 89
all 15875
imp 15876 89
imp 123 15877
imp 15873 15878
all 15879
spec 140 2411 3289
spec 15880 127 15881
spec 15867 15825 15882
mp 15756 15883 3289
= 127 15825
= 142 1
imp 15886 15865
spec 125 127 3289
spec 15887 15825 15888
= 1 15770
spec 3 127 3289
refl 15825
law 15892
subst 15890 15825 127 15891 15893
mp 15885 15889 15894
mp 15857 15884 15895
mp 15803 15853 15896
mp 15774 15799 15897
mp 15766 15767 15898
mp 942 15762 15899
intro 15900
= 14270 142
imp 15902 89
all 15903
imp 15904 89
= 15752 2033
imp 15906 89
all 15907
imp 15908 89
= 15814 9249
imp 15910 89
all 15911
imp 15912 89
+ 9249 1
= 15914 5
imp 15915 89
all 15916
imp 15917 89
imp 15918 15818
imp 15913 15919
spec 15880 1006 15881
spec 15920 127 15921
= 2411 1006
= 11284 1
imp 15924 15818
spec 125 2411 3289
spec 15925 1006 15926
= 1 2033
refl 1006
law 15929
subst 15928 1006 2411 3289 15930
mp 15923 15927 15931
mp 15909 15922 15932
= 14064 142
imp 15934 89
all 15935
imp 15936 89
= 14270 8059
imp 15938 89
all 15939
imp 15940 89
= 15914 8083
imp 15942 89
all 15943
imp 15944 89
+ 8083 1
= 15946 5
imp 15947 89
all 15948
imp 15949 89
imp 15950 15918
imp 15945 15951
+ 14877 1
= 15953 17
imp 15954 89
all 15955
imp 15956 89
= 15953 5
imp 15958 89
all 15959
imp 15960 89
imp 123 15961
imp 15957 15962
all 15963
spec 140 1006 3289
spec 15964 1811 15965
spec 15952 127 15966
= 1505 285
imp 15968 89
all 15969
imp 15970 89
= 1618 621
imp 15972 89
all 15973
imp 15974 89
= 15914 4022
imp 15976 89
all 15977
imp 15978 89
imp 123 15979
imp 15975 15980
= 2314 628
imp 15982 89
all 15983
imp 15984 89
+ 15040 1
= 15986 9260
imp 15987 89
all 15988
imp 15989 89
imp 123 15990
imp 15985 15991
all 15992
= 3034 127
imp 15994 89
all 15995
imp 15996 89
+ 15210 1
= 15998 163
imp 15999 89
all 16000
imp 16001 89
imp 123 16002
imp 15997 16003
all 16004
all 16005
spec 172 142 3289
spec 16006 142 16007
spec 15993 1 16008
spec 15981 5 16009
spec 107 142 3289
mp 15971 16010 16011
imp 401 393
spec 221 5 3289
spec 16013 1 16014
mp 215 16015 3289
mp 219 16012 16016
mp 15941 15967 16017
= 1811 127
= 8059 1
imp 16020 15950
spec 125 1811 3289
spec 16021 127 16022
mp 16019 16023 3289
mp 15937 16018 16024
mp 15905 15933 16025
mp 15756 15901 16026
mp 15751 3289 16027
intro 16028
= 1669 142
imp 16030 89
all 16031
imp 16032 89
spec 16031 1 3289
= 13866 11284
+ 1 4022
= 16036 14895
= 4022 142
imp 16037 16038
+ 1 15040
= 16040 13
= 15040 5
imp 16041 16042
all 16043
spec 46 1444 3289
spec 16044 127 16045
spec 16039 142 16046
= 14541 1
+ 8059 1444
+ 8083 4022
= 16050 1
* 285 25
* 621 150
= 16053 1
= 16053 1669
refl 16052
law 16056
subst 16055 25 5 3289 16057
subst 16054 2033 11284 3289 16058
= 1 16053
* 621 128
+ 8083 1669
= 16061 16062
* 628 8
+ 9260 2358
= 16064 16065
all 16066
spec 74 285 3289
spec 16067 17 16068
spec 16063 1 16069
subst 16060 16052 16049 16070 16057
subst 16051 16052 11284 16059 16071
= 14541 16036
= 1 8083
refl 8059
law 16075
subst 16074 8059 142 3289 16076
refl 13866
law 16078
subst 16073 142 8059 16077 16079
subst 16048 16049 11284 16072 16080
mp 16035 16047 16081
mp 15748 16034 16082
intro 16083
mp 16033 3289 16084
intro 16085
gen 16086
mp 122 3289 16087
intro 16088
dne 16089
mp 15751 3289 16090
intro 16091
mp 215 16029 16092
intro 16093
dne 16094
mp 15751 3289 16095
intro 16096
gen 16097
mp 15747 3289 16098
intro 16099
dne 16100
mp 15717 3289 16101
intro 16102
gen 16103
mp 373 3289 16104
intro 16105
dne 16106
intro 16107
intro 16108
gen 16109
gen 16110
gen 16111
mp 2015 15744 16112
intro 16113
mp 1990 3289 3289
intro 16115
intro 16116
mp 1992 3289 16117
intro 16118
dne 16119
mp 397 3289 3289
intro 16121
intro 16122
mp 1989 16120 16123
intro 16124
dne 16125
mp 397 3289 16126
mp 1992 3289 14591
intro 16128
dne 16129
mp 525 3289 16130
imp 606 525
imp 481 16132
all 16133
imp 16134 89
imp 13004 16135
imp 16136 89
imp 16137 89
imp 13125 16138
mp 16137 3289 3289
intro 16140
intro 16141
mp 16139 3289 16142
intro 16143
dne 16144
mp 16134 3289 3289
intro 16146
intro 16147
mp 16136 16145 16148
intro 16149
dne 16150
spec 16133 1 16151
mp 606 16152 3289
mp 525 16153 3289
intro 16154
intro 16155
gen 16156
mp 1996 16131 16157
intro 16158
mp 1999 16127 16159
intro 16160
intro 16161
gen 16162
gen 16163
gen 16164
mp 2006 16114 16165
intro 16166
imp 5081 89
all 16168
imp 16169 89
imp 361 16170
spec 1140 5 3289
spec 16171 1 16172
spec 12264 1 12265
spec 112 1 3289
mp 112 16174 16175
subst 206 0 1 3289 12270
mp 206 3289 16177
intro 16178
mp 7903 16176 16179
mp 361 16173 16180
imp 1961 89
all 16182
imp 16183 89
imp 14061 89
all 16185
imp 16186 89
spec 16185 1 3289
imp 1150 14061
imp 1816 14087
all 16190
imp 5833 14113
all 16192
all 16193
spec 1965 127 3289
spec 16194 17 16195
spec 16191 5 16196
spec 16189 1 16197
mp 1132 16198 3289
mp 1961 16188 16199
intro 16200
mp 16187 3289 16201
intro 16202
gen 16203
mp 1134 3289 16204
intro 16205
dne 16206
mp 16184 3289 16207
intro 16208
gen 16209
mp 1137 16181 16210
intro 16211
dne 16212
mp 1982 3289 16213
intro 16214
= 5 5
imp 206 16216
+ 59 17
= 16218 17
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
imp 201 16223
imp 16224 89
imp 361 16225
imp 16226 89
imp 16217 16227
imp 16228 89
spec 1980 5 3289
intro 10434
mp 16217 3289 16231
spec 7904 1 7905
mp 361 16233 3289
subst 9950 1 0 3289 10046
mp 7902 16234 16235
intro 16236
dne 16237
intro 16238
mp 16226 16232 16239
intro 16240
mp 16229 16230 16241
intro 16242
mp 1982 3289 16243
intro 16244
mp 207 16215 16245
intro 16246
dne 16247
gen 16248
gen 16249
mp 1984 16167 16250
intro 16251
spec 7904 17 7905
= 328 183
imp 16254 89
all 16255
imp 16256 89
imp 201 361
imp 16257 16258
imp 123 361
imp 332 16260
all 16261
spec 140 51 3289
spec 16262 208 16263
spec 16259 17 16264
imp 112 356
spec 190 0 3289
spec 16266 1 16267
mp 112 16268 16175
mp 356 16265 16269
mp 1131 3289 13685
intro 16271
dne 16272
mp 532 16270 16273
mp 602 16253 16274
mp 13669 16275 15759
intro 16276
dne 16277
intro 16278
mp 1949 3289 16279
mp 532 3289 16273
spec 1952 5 3289
mp 1131 3289 14191
intro 16283
dne 16284
mp 1129 16282 16285
intro 16286
mp 1954 16281 16287
intro 16288
intro 16289
mp 1958 16280 16290
intro 16291
intro 16292
gen 16293
gen 16294
gen 16295
gen 16296
mp 1966 16252 16297
intro 16298
mp 102 3289 13427
spec 92 1 3289
mp 92 3289 16301
intro 3289
intro 16303
gen 16304
mp 1941 16302 16305
intro 16306
mp 1944 16300 16307
intro 16308
gen 16309
mp 1948 16299 16310
intro 16311
spec 229 1 3289
spec 228 0 16313
mp 1936 16314 3289
mp 112 16315 16175
intro 16316
gen 16317
mp 1938 16312 16318
intro 16319
imp 2389 2352
imp 16321 89
imp 16322 89
all 16323
imp 16324 89
imp 16325 2366
imp 16326 89
imp 16327 89
imp 2515 16328
imp 16329 89
imp 16330 89
imp 2375 16331
imp 16332 89
imp 2318 1624
imp 2890 2336
all 16335
all 16336
imp 16337 3467
imp 16338 89
imp 16339 89
imp 265 16340
imp 16341 89
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
imp 16348 1869
imp 16349 89
imp 16350 89
all 16351
imp 16352 89
imp 16353 2523
imp 16354 89
imp 16355 89
imp 5259 16356
imp 16357 89
imp 16358 89
imp 16334 16359
imp 16360 89
= 17 142
imp 16361 16362
imp 16333 16363
imp 3149 12691
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
= 3083 127
imp 16370 89
all 16371
imp 16372 89
imp 16373 89
imp 3238 16374
imp 3081 16375
imp 16376 89
imp 16369 16377
imp 16378 89
imp 16379 89
imp 10781 16380
imp 16381 89
imp 16382 89
imp 3134 16383
imp 16384 89
imp 3249 1725
imp 16385 16386
all 16387
imp 10900 3262
imp 16389 89
imp 16390 89
all 16391
imp 16392 89
imp 16393 10877
imp 16394 89
imp 16395 89
imp 3260 16396
imp 16397 89
imp 16398 89
imp 10889 16399
imp 16400 89
imp 16401 14275
imp 11538 16402
all 16403
all 16404
= 1252 827
imp 16406 89
imp 3418 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
= 3424 127
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
imp 3157 16417
imp 2629 16418
imp 16419 89
imp 16412 16420
imp 16421 89
imp 16422 89
imp 3135 16423
imp 16424 89
imp 16425 89
imp 3388 16426
imp 16427 89
imp 5007 3151
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
imp 16433 3432
imp 16434 89
imp 16435 89
imp 12722 16436
imp 16437 89
imp 16438 89
imp 4993 16439
imp 16440 89
imp 16441 1725
imp 16428 16442
all 16443
all 16444
all 16445
imp 2959 1658
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
= 2718 127
imp 16452 89
all 16453
imp 16454 89
imp 16455 89
imp 1668 16456
imp 2716 16457
imp 16458 89
imp 16451 16459
imp 16460 89
imp 16461 89
imp 1625 16462
imp 16463 89
imp 16464 89
imp 2943 16465
imp 16466 89
imp 11080 1725
imp 16467 16468
all 16469
all 16470
all 16471
all 16472
spec 1732 285 3289
spec 16473 142 16474
spec 16446 5 16475
spec 16405 1 16476
spec 16388 127 16477
spec 16364 17 16478
mp 1724 16479 3289
mp 1685 16480 3289
mp 14024 3289 16481
intro 16482
gen 16483
mp 1925 3289 16484
intro 16485
dne 16486
intro 16487
gen 16488
intro 16489
gen 16490
gen 16491
gen 16492
gen 16493
mp 1933 16320 16494
intro 16495
= 251 1
= 1830 621
imp 16498 89
imp 1145 16499
imp 16500 89
imp 16501 89
all 16502
imp 16503 89
imp 602 16504
imp 16505 89
imp 1829 16506
imp 16507 89
imp 16508 14537
imp 10483 16509
imp 10357 16510
imp 1456 3667
imp 16512 89
imp 16513 89
imp 265 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
imp 6059 2201
imp 16522 16523
imp 10520 16524
all 16525
imp 3187 10578
imp 3176 16527
all 16528
all 16529
imp 1484 3072
imp 16531 89
imp 16532 89
all 16533
imp 16534 89
imp 3082 1449
imp 1410 16536
imp 16537 89
imp 16535 16538
imp 16539 89
imp 16540 89
imp 6496 16541
imp 16542 89
imp 16543 89
imp 1865 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
imp 1864 16549
imp 16550 1893
imp 16551 89
imp 1287 10645
imp 16552 16553
all 16554
all 16555
all 16556
spec 1913 142 3289
spec 16557 127 16558
spec 16530 17 16559
spec 16526 5 16560
spec 16511 1 16561
mp 1895 16562 3289
mp 1287 16563 3289
mp 1906 16564 3289
= 251 64
imp 269 1066
all 16567
all 16568
= 323 252
imp 16570 89
all 16571
imp 16572 89
+ 257 142
= 17 16574
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
imp 16573 16579
imp 16580 89
imp 16581 89
imp 16569 16582
imp 16583 89
imp 16584 89
imp 265 16585
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
imp 269 963
all 16594
all 16595
imp 16596 1204
imp 16597 89
imp 16598 89
imp 265 16599
imp 16600 89
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
all 16605
imp 16606 89
imp 16607 1035
spec 1217 127 3289
spec 16608 5 16609
imp 620 963
all 16611
all 16612
= 3506 8386
imp 16614 89
all 16615
imp 16616 89
+ 8391 285
= 17 16618
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
imp 16617 16623
imp 16624 89
imp 16625 89
imp 16613 16626
imp 16627 89
imp 16628 89
imp 265 16629
imp 16630 89
imp 16631 89
all 16632
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
imp 1701 3232
imp 16638 89
imp 16639 89
all 16640
imp 16641 89
imp 16642 10340
imp 16643 89
imp 16644 89
imp 3216 16645
imp 16646 89
imp 16647 89
imp 1686 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
imp 10319 16653
imp 10353 206
imp 16655 89
imp 16654 16656
imp 16657 89
imp 16658 206
= 1006 285
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
imp 2204 89
imp 3285 206
all 16666
imp 16665 16667
spec 1744 142 3289
spec 16668 127 16669
mp 16664 16670 3289
spec 16659 17 16671
mp 1895 16672 3289
subst 16637 17 0 16673 3289
mp 16593 16610 16674
subst 1037 5 51 16675 10434
refl 55
law 16677
subst 16566 51 5 16676 16678
subst 16497 59 142 16565 16679
= 1 251
spec 56 1 3289
subst 16681 55 1 16682 16678
subst 119 55 142 16680 16683
intro 16684
intro 16685
intro 16686
gen 16687
gen 16688
gen 16689
intro 16690
gen 16691
gen 16692
mp 1923 16496 16693
intro 16694
imp 1765 2204
imp 10357 16696
imp 10396 2582
imp 10382 16698
all 16699
imp 892 2306
imp 10422 16701
all 16702
all 16703
spec 1795 142 3289
spec 16704 127 16705
spec 16700 17 16706
spec 16697 5 16707
mp 1895 16708 3289
mp 1287 16709 3289
= 69 285
= 4066 628
imp 16712 89
imp 1810 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
imp 473 16718
imp 16719 89
imp 1511 16720
imp 16721 89
imp 10542 1817
imp 16722 16723
= 14064 794
imp 16725 89
imp 2930 16726
imp 16727 89
imp 16728 89
all 16729
imp 16730 89
imp 2926 16731
imp 16732 89
imp 1687 16733
imp 16734 89
imp 1624 206
= 14270 794
imp 16737 89
imp 2930 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
imp 2926 16743
imp 16744 89
imp 16736 16745
imp 16746 89
imp 16747 119
imp 16735 16748
all 16749
imp 3541 119
imp 3931 16751
all 16752
all 16753
spec 1846 285 3289
spec 16754 17 16755
spec 16750 5 16756
spec 16724 1 16757
mp 10472 16758 3289
+ 70 0
= 16760 285
imp 16761 89
imp 602 16762
imp 16763 89
= 162 628
imp 16765 89
imp 1810 16766
imp 16767 89
imp 16768 89
all 16769
imp 16770 89
imp 473 16771
imp 16772 89
imp 1050 16773
imp 16774 89
imp 16501 16775
imp 10535 16735
all 16777
imp 3191 3931
all 16779
all 16780
spec 1161 285 3289
spec 16781 17 16782
spec 16778 1 16783
spec 16776 0 16784
imp 1484 361
imp 10520 16786
imp 11250 3151
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
imp 16792 3160
imp 16793 89
imp 16794 89
imp 10400 16795
imp 16796 89
imp 16797 89
imp 11236 16798
imp 16799 89
imp 16800 89
all 16801
imp 16802 89
imp 2313 16803
imp 3104 940
imp 16805 89
imp 16804 16806
imp 16807 89
imp 787 1642
all 16809
all 16810
imp 16811 881
imp 16812 89
imp 16813 89
imp 265 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
all 16820
imp 16821 89
imp 16822 361
imp 16808 16823
all 16824
imp 1765 3072
imp 16826 89
imp 16827 89
all 16828
imp 16829 89
imp 3082 1011
imp 1004 16831
imp 16832 89
imp 16830 16833
imp 16834 89
imp 16835 89
imp 11025 16836
imp 16837 89
imp 16838 89
imp 1753 16839
imp 16840 89
imp 16841 89
all 16842
imp 16843 89
imp 1752 16844
imp 16845 1788
imp 16846 89
imp 16847 1848
all 16848
all 16849
spec 1856 285 3289
spec 16850 142 16851
spec 16825 127 16852
spec 16787 17 16853
mp 10357 16854 3289
mp 10483 16855 3289
mp 602 3289 16856
+ 163 0
= 16858 1
+ 1539 0
add0 1539
law 16861
+ 1 0
= 16858 16863
refl 16760
law 16865
subst 16864 70 1539 13111 16866
subst 16859 16860 1539 16862 16867
subst 16859 1539 70 13114 16868
subst 16859 70 285 3289 16869
mp 16761 16857 16870
intro 16871
mp 16764 16785 16872
mp 16508 16759 16873
subst 1037 5 1 16874 10434
subst 10543 1 5 16875 3289
mp 16711 3289 16876
intro 16877
gen 16878
mp 14539 16710 16879
intro 16880
dne 16881
intro 16882
intro 16883
intro 16884
gen 16885
gen 16886
gen 16887
gen 16888
gen 16889
mp 1914 16695 16890
intro 16891
imp 269 877
all 16893
all 16894
imp 16895 1204
imp 16896 89
imp 16897 89
imp 265 16898
imp 16899 89
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
all 16904
imp 16905 89
imp 16569 1204
imp 16907 89
imp 16908 89
imp 265 16909
imp 16910 89
imp 16911 89
all 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 1035
spec 1217 17 3289
spec 16918 1 16919
imp 620 1066
all 16921
all 16922
= 323 8386
imp 16924 89
all 16925
imp 16926 89
+ 8391 142
= 17 16928
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
imp 16927 16933
imp 16934 89
imp 16935 89
imp 16923 16936
imp 16937 89
imp 16938 89
imp 265 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 16944 89
all 16945
imp 16946 89
mp 1787 3289 3289
intro 16948
intro 16949
mp 1789 3289 16950
intro 16951
dne 16952
mp 1786 16953 3289
subst 16947 5 0 16954 3289
mp 16906 16920 16955
subst 9950 1 51 16956 10046
spec 356 0 3289
subst 361 51 1 16957 16958
mp 361 3289 16959
intro 16960
imp 1080 361
imp 1307 361
all 16963
spec 1851 17 3289
= 328 249
imp 16966 89
all 16967
imp 16968 89
imp 12222 361
imp 16969 16970
spec 16262 249 16263
spec 16971 17 16972
spec 117 51 3289
mp 16969 16973 16974
mp 1091 3289 3289
intro 16976
intro 16977
mp 1751 3289 16978
intro 16979
dne 16980
mp 1091 16975 16981
mp 602 16965 16982
spec 16964 5 16983
spec 16962 1 16984
mp 892 16985 3289
mp 361 3289 16986
intro 16987
mp 1786 16961 16988
intro 16989
dne 16990
intro 16991
intro 16992
gen 16993
gen 16994
gen 16995
gen 16996
mp 1857 16892 16997
intro 16998
imp 1251 361
all 17000
imp 1849 17001
all 17002
imp 1215 361
all 17004
ind 1849
imp 16906 1035
spec 1217 5 3289
spec 17007 1 17008
mp 1215 17009 3289
subst 9950 1 51 17010 10046
spec 107 51 3289
subst 361 51 1 17011 17012
intro 17013
gen 17014
mp 17005 17006 17015
= 184 1457
imp 17017 89
all 17018
imp 17019 89
imp 17020 1066
all 17021
all 17022
s 667
* 17024 5
s 17025
= 769 17026
imp 17027 89
all 17028
imp 17029 89
* 1 17026
+ 17031 127
= 17 17032
imp 17033 89
all 17034
imp 17035 89
imp 17036 89
imp 17030 17037
imp 17038 89
imp 17039 89
imp 17023 17040
imp 17041 89
imp 17042 89
imp 265 17043
imp 17044 89
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
= 5 12527
imp 17052 89
imp 1765 17053
imp 17054 89
imp 17055 89
all 17056
imp 17057 89
imp 17051 17058
imp 897 963
all 17060
all 17061
imp 17062 1240
imp 17063 89
imp 17064 89
imp 265 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
= 5 8108
imp 17074 89
imp 1441 17075
imp 17076 89
imp 17077 89
all 17078
imp 17079 89
imp 17073 17080
all 17081
spec 1262 17 3289
spec 17082 5 17083
spec 17059 1 17084
mp 1251 17085 3289
mp 1253 3289 3289
intro 17087
intro 17088
mp 1255 3289 17089
intro 17090
dne 17091
subst 1037 5 1252 17092 10434
spec 368 1 3289
spec 367 127 17094
spec 10358 1 3289
mp 1080 3289 3289
intro 17097
intro 17098
mp 1255 3289 17099
intro 17100
dne 17101
mp 1080 17096 17102
mp 361 17095 17103
mp 473 17104 3289
subst 361 1252 5 17093 17105
mp 332 3289 17106
intro 17107
gen 17108
mp 1258 17086 17109
intro 17110
dne 17111
intro 17112
gen 17113
intro 17114
gen 17115
mp 17003 17016 17116
intro 17117
gen 17118
mp 1852 16999 17119
intro 17120
mp 602 14235 13681
mp 14045 3289 3289
intro 17123
intro 17124
mp 14047 3289 17125
intro 17126
dne 17127
= 0 127
imp 17129 89
= 2 142
imp 17131 89
all 17132
imp 17133 89
spec 12264 127 12265
spec 112 127 3289
mp 17134 17135 17136
subst 206 0 127 3289 12270
mp 1049 3289 17138
intro 17139
mp 17130 17137 17140
mp 473 17128 17141
= 127 17
imp 17143 202
+ 1316 1
= 17145 621
imp 17146 89
imp 2930 17147
imp 17148 89
= 142 127
imp 17150 1818
imp 17151 89
imp 17149 17152
imp 14269 17153
spec 14299 17 14357
spec 17154 1 17155
mp 14260 17156 3289
mp 14041 17157 3289
mp 17143 3289 3289
intro 17159
intro 17160
mp 17144 17158 17161
intro 17162
dne 17163
intro 17164
mp 14038 3289 3289
intro 17166
intro 17167
mp 14040 3289 17168
intro 17169
dne 17170
mp 14038 17165 17171
intro 17172
mp 1810 3289 3289
intro 17174
intro 17175
mp 14040 3289 17176
intro 17177
dne 17178
mp 1810 17173 17179
intro 17180
mp 14041 17181 3289
mp 17143 3289 17182
intro 17183
gen 17184
mp 14043 17142 17185
intro 17186
dne 17187
intro 17188
mp 1147 17189 14415
intro 17190
mp 1145 17191 14423
intro 17192
mp 1150 17193 3289
mp 37 3289 17194
intro 17195
gen 17196
mp 1152 17122 17197
intro 17198
dne 17199
mp 119 3289 17200
intro 17201
mp 1829 3289 3289
intro 17203
intro 17204
mp 1840 3289 17205
intro 17206
dne 17207
mp 942 17208 3289
subst 9950 1 0 17209 10046
mp 943 3289 3289
intro 17211
intro 17212
mp 1156 3289 17213
intro 17214
dne 17215
mp 942 17216 3289
subst 1817 0 1 17210 17217
mp 119 3289 17218
intro 17219
mp 1005 17202 17220
intro 17221
dne 17222
intro 17223
intro 17224
gen 17225
gen 17226
gen 17227
gen 17228
mp 1847 17121 17229
intro 17230
= 285 208
imp 17232 89
all 17233
spec 451 142 3289
= 328 412
imp 17236 89
all 17237
imp 17238 89
= 328 322
imp 17240 89
all 17241
imp 17242 89
= 323 5
imp 17244 89
all 17245
imp 17246 89
imp 17247 361
imp 17243 17248
spec 16262 183 16263
spec 17249 142 17250
spec 16266 17 16267
mp 13674 17252 13676
mp 17239 17251 17253
intro 14370
intro 17255
mp 1805 3289 17256
intro 17257
dne 17258
mp 1800 17254 17259
mp 2926 17235 17260
= 142 17
imp 1725 89
imp 17262 17263
imp 17264 89
= 323 6
imp 17266 89
all 17267
imp 17268 89
* 208 142
+ 17270 127
= 17271 621
imp 17272 89
imp 17269 17273
imp 17274 89
* 208 17
+ 17276 5
= 17277 621
imp 17278 89
imp 188 17279
imp 17280 89
= 128 285
imp 17282 89
all 17283
imp 17284 89
= 1505 127
imp 17286 89
all 17287
imp 17288 89
= 1618 5
imp 17290 89
all 17291
imp 17292 89
= 8 621
imp 17294 89
all 17295
imp 17296 89
= 285 1
imp 17297 17298
imp 17293 17299
spec 229 142 3289
spec 17300 17 17301
= 769 183
imp 17303 89
all 17304
imp 17305 89
* 6 127
+ 17307 17
= 17308 628
+ 58 142
= 17310 628
imp 17311 477
imp 17309 17312
imp 17306 17313
= 323 412
imp 17315 89
all 17316
imp 17317 89
* 183 5
+ 17319 127
= 17320 794
* 183 1
+ 17322 285
= 17323 794
imp 17324 219
imp 17321 17325
imp 17318 17326
all 17327
= 3506 322
imp 17329 89
all 17330
imp 17331 89
+ 8385 142
= 17333 827
= 691 827
imp 17335 219
imp 17334 17336
imp 17332 17337
all 17338
all 17339
= 673 1411
= 676 1411
imp 17342 219
imp 17341 17343
imp 671 17344
all 17345
all 17346
all 17347
= 673 1626
= 676 1626
imp 17350 219
imp 17349 17351
imp 671 17352
all 17353
all 17354
all 17355
all 17356
spec 685 621 3289
spec 17357 1 17358
spec 17348 5 17359
spec 17340 127 17360
spec 17328 17 17361
spec 17314 142 17362
mp 188 17363 3289
mp 17278 17364 3289
mp 17272 17365 3289
mp 17289 17302 17366
= 3506 183
imp 17368 89
all 17369
imp 17370 89
* 6 285
+ 17372 142
= 17373 628
+ 58 17
= 17375 628
imp 17376 17297
imp 17374 17377
imp 17371 17378
= 4041 412
imp 17380 89
all 17381
imp 17382 89
+ 17319 285
= 17384 794
+ 17322 127
= 17386 794
imp 17387 219
imp 17385 17388
imp 17383 17389
all 17390
= 2894 322
imp 17392 89
all 17393
imp 17394 89
+ 8385 621
= 17396 827
imp 17397 17336
imp 17395 17398
all 17399
all 17400
spec 17348 127 17359
spec 17401 5 17402
spec 17391 142 17403
spec 17379 17 17404
mp 17269 17405 3289
mp 17272 17406 3289
mp 17278 17407 3289
mp 17285 17367 17408
mp 17262 3289 17409
+ 17270 5
= 17271 17411
= 14895 42
imp 17413 17262
= 15013 13
imp 17415 14293
all 17416
spec 46 127 3289
spec 17417 5 17418
spec 17414 17270 17419
= 17373 1
= 17308 17375
subst 5098 142 17 17409 7851
refl 17277
law 17424
subst 17422 17 142 17423 17425
= 1 17308
subst 17427 17277 621 3289 17425
subst 9947 17277 17411 17426 17428
subst 17421 621 17411 17429 3289
mp 17412 17420 17430
mp 1725 17410 17431
intro 17432
intro 17433
mp 17278 3289 3289
intro 17435
intro 17436
mp 17280 3289 17437
intro 17438
dne 17439
mp 17278 17434 17440
intro 17441
mp 188 3289 3289
intro 17443
intro 17444
mp 17280 3289 17445
intro 17446
dne 17447
mp 188 17442 17448
intro 17449
+ 1252 17
= 17451 628
imp 17452 89
imp 13656 17453
imp 17454 89
subst 17455 285 208 3289 3289
mp 17281 17450 17456
intro 17457
mp 17272 3289 3289
intro 17459
intro 17460
mp 17274 3289 17461
intro 17462
dne 17463
mp 17272 17458 17464
intro 17465
mp 17269 3289 3289
intro 17467
intro 17468
mp 17274 3289 17469
intro 17470
dne 17471
mp 17269 17466 17472
intro 17473
= 3506 5
imp 17475 89
all 17476
imp 17477 89
+ 8108 142
= 17479 628
imp 17480 89
imp 17478 17481
imp 17482 89
subst 17483 285 208 3289 3289
mp 17275 17474 17484
mp 17265 3289 17485
intro 17486
gen 17487
mp 17234 17261 17488
intro 17489
dne 17490
intro 17491
intro 17492
gen 17493
gen 17494
gen 17495
gen 17496
gen 17497
gen 17498
mp 1828 17231 17499
intro 17500
spec 97 127 3289
subst 481 51 1 16957 17502
mp 606 3289 17503
intro 17504
mp 1785 3289 3289
intro 17506
intro 17507
mp 1789 3289 17508
intro 17509
dne 17510
mp 1752 17511 3289
spec 14538 1 3289
imp 1484 2352
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
imp 1875 1551
imp 1410 17519
imp 17520 89
imp 17518 17521
imp 17522 89
imp 17523 89
imp 1867 17524
imp 17525 89
imp 17526 89
imp 1865 17527
imp 17528 89
imp 1765 1702
imp 17529 17530
imp 10332 11481
imp 17532 89
imp 17533 89
all 17534
imp 17535 89
imp 3295 89
imp 3238 17537
imp 1667 17538
imp 17539 89
imp 17536 17540
imp 17541 89
imp 17542 89
imp 10321 17543
imp 17544 89
imp 17545 89
imp 10320 17546
imp 17547 89
imp 1484 1868
imp 17548 17549
all 17550
= 1539 794
imp 17552 89
imp 2389 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
imp 3268 2363
imp 2302 17559
imp 17560 89
imp 17558 17561
imp 17562 89
imp 17563 89
imp 10360 17564
imp 17565 89
imp 17566 89
imp 2375 17567
imp 17568 89
imp 1701 3231
imp 17569 17570
all 17571
all 17572
imp 11250 1541
imp 17574 89
imp 17575 89
all 17576
imp 17577 89
imp 1092 11491
imp 3081 17579
imp 17580 89
imp 17578 17581
imp 17582 89
imp 17583 89
imp 1511 17584
imp 17585 89
imp 17586 89
imp 11236 17587
imp 17588 89
imp 2549 994
imp 17589 17590
all 17591
all 17592
all 17593
spec 1568 127 3289
spec 17594 142 17595
spec 17573 17 17596
spec 17551 1 17597
spec 17531 5 17598
mp 1781 17599 3289
mp 1287 17600 3289
mp 603 17513 17601
intro 17602
mp 14540 3289 17603
intro 17604
gen 17605
mp 1783 17512 17606
intro 17607
dne 17608
mp 606 3289 17609
intro 17610
mp 1786 17505 17611
intro 17612
dne 17613
intro 17614
intro 17615
gen 17616
gen 17617
gen 17618
gen 17619
mp 1796 17501 17620
intro 17621
mp 1114 3289 3289
intro 17623
intro 17624
mp 1116 3289 17625
intro 17626
dne 17627
mp 1113 17628 3289
mp 206 3289 17629
intro 17630
imp 993 1703
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 17636 1773
imp 17637 89
imp 17638 89
imp 1687 17639
imp 17640 89
imp 17641 89
imp 941 17642
imp 17643 89
imp 17644 89
all 17645
imp 17646 89
imp 17647 206
imp 13004 89
imp 1509 940
imp 1441 995
imp 17651 89
imp 17652 89
all 17653
imp 17654 89
imp 1005 1449
imp 1410 17656
imp 17657 89
imp 17655 17658
imp 17659 89
imp 17660 89
imp 943 17661
imp 17662 89
imp 17663 89
imp 17650 17664
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
imp 17669 206
all 17670
imp 1097 17671
spec 1738 5 3289
spec 17672 17 17673
mp 17649 17674 3289
spec 17648 1 17675
mp 1112 3289 3289
intro 17677
intro 17678
mp 1116 3289 17679
intro 17680
dne 17681
mp 1043 17682 3289
mp 1111 17676 17683
mp 206 3289 17684
intro 17685
mp 1113 17631 17686
intro 17687
dne 17688
intro 17689
gen 17690
intro 17691
gen 17692
gen 17693
mp 1745 17622 17694
intro 17695
imp 939 1588
imp 942 1588
= 1252 127
imp 17699 89
imp 16607 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 2090 89
imp 1005 17706
imp 1004 17707
imp 17708 89
imp 17705 17709
imp 17710 89
imp 17711 89
imp 17698 17712
imp 17713 89
imp 17714 89
imp 17697 17715
imp 17716 89
imp 1509 1588
imp 1049 1588
imp 269 1427
all 17720
all 17721
imp 17722 1204
imp 17723 89
imp 17724 89
imp 265 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 17733 1082
imp 17734 89
imp 17735 89
all 17736
imp 17737 89
imp 1092 1449
imp 1410 17739
imp 17740 89
imp 17738 17741
imp 17742 89
imp 17743 89
imp 17719 17744
imp 17745 89
imp 17746 89
imp 17718 17747
imp 17748 89
imp 17749 942
imp 1562 17750
= 1252 621
imp 17752 89
imp 16348 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
imp 3334 89
imp 1875 17759
imp 2302 17760
imp 17761 89
imp 17758 17762
imp 17763 89
imp 17764 89
imp 5259 17765
imp 17766 89
imp 17767 89
imp 16334 17768
imp 17769 89
imp 2549 1869
imp 17771 89
imp 17772 89
all 17773
imp 17774 89
imp 17775 2523
imp 17776 89
imp 17777 89
imp 10798 17778
imp 17779 89
imp 17780 89
imp 2535 17781
imp 17782 89
imp 17783 14275
imp 17770 17784
all 17785
all 17786
all 16388
all 17788
imp 10607 1658
imp 17790 89
imp 17791 89
all 17792
imp 17793 89
imp 1668 11527
imp 3371 17795
imp 17796 89
imp 17794 17797
imp 17798 89
imp 17799 89
imp 1625 17800
imp 17801 89
imp 17802 89
imp 10593 17803
imp 17804 89
imp 10900 1703
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 1668 10613
imp 3371 17811
imp 17812 89
imp 17810 17813
imp 17814 89
imp 17815 89
imp 1687 17816
imp 17817 89
imp 17818 89
imp 10889 17819
imp 17820 89
imp 17821 1725
imp 17805 17822
all 17823
all 17824
all 17825
all 17826
spec 1732 127 3289
spec 17827 17 17828
spec 17789 5 17829
spec 17787 1 17830
spec 1728 0 17831
spec 17751 17 17832
mp 1022 17833 3289
intro 12270
mp 17697 3289 17835
mp 17698 3289 17835
imp 16569 309
imp 17838 89
imp 17839 89
imp 265 17840
imp 17841 89
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
all 17846
imp 17847 89
* 51 17
= 17849 17
imp 17850 89
imp 17848 17851
imp 17852 89
spec 17703 51 3289
spec 320 127 3289
mp 17848 3289 17855
spec 56 17 3289
mp 17850 17856 17857
intro 17858
mp 17853 17854 17859
intro 17860
mp 17705 3289 17861
mp 17708 17862 16304
intro 17863
mp 17711 17837 17864
intro 17865
mp 17714 17836 17866
intro 17867
mp 17717 17834 17868
mp 940 3289 17869
intro 17870
gen 17871
mp 1024 3289 17872
intro 17873
dne 17874
intro 17875
gen 17876
intro 17877
gen 17878
gen 17879
mp 1739 17696 17880
intro 17881
imp 1622 89
= 8 285
imp 17884 89
all 17885
imp 17886 89
imp 17887 15886
imp 15865 17888
spec 229 127 3289
spec 17889 5 17890
imp 1656 2204
all 17892
imp 17893 1490
imp 1490 17893
imp 17895 89
imp 17894 17896
imp 1701 1702
all 17898
imp 2389 1868
all 17900
imp 16348 2582
all 17902
imp 17903 17289
imp 17289 17903
imp 17905 89
imp 17904 17906
imp 17907 89
imp 2399 17908
imp 17901 17909
imp 1875 17910
imp 2302 17911
imp 3230 3231
all 17913
imp 3568 3056
all 17915
all 17916
imp 17917 3605
imp 17918 89
imp 17919 89
imp 265 17920
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
imp 17925 89
all 17926
imp 17927 89
imp 17928 2306
all 17929
= 1618 17
imp 17931 89
all 17932
imp 17933 89
imp 17930 17934
imp 17934 17930
imp 17936 89
imp 17935 17937
imp 17938 89
imp 3088 17939
imp 17914 17940
imp 3238 17941
imp 3081 17942
all 17943
imp 10900 994
all 17945
imp 2829 2765
all 17947
all 17948
imp 17949 2848
imp 17950 89
imp 17951 89
imp 265 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
imp 17960 606
all 17961
= 2314 17
imp 17963 89
all 17964
imp 17965 89
imp 17962 17966
imp 17966 17962
imp 17968 89
imp 17967 17969
imp 17970 89
imp 10613 17971
imp 17946 17972
imp 1005 17973
imp 3371 17974
all 17975
all 17976
imp 5007 994
all 17978
imp 3418 606
all 17980
imp 17981 1490
imp 1490 17981
imp 17983 89
imp 17982 17984
imp 17985 89
imp 3429 17986
imp 17979 17987
imp 1005 17988
imp 2629 17989
all 17990
all 17991
all 17992
spec 1503 285 3289
spec 17993 127 17994
spec 17977 142 17995
spec 17944 5 17996
spec 17912 1 17997
= 2314 5
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
imp 18003 4021
spec 351 285 3289
spec 18004 51 18005
mp 17883 18006 3289
mp 1667 17998 18007
mp 1668 18008 3289
imp 2531 17901
imp 3249 17914
all 18011
imp 10900 995
imp 18013 89
imp 18014 89
all 18015
imp 18016 89
imp 1005 10613
imp 3371 18018
imp 18019 89
imp 18017 18020
imp 18021 89
imp 18022 89
imp 943 18023
imp 18024 89
imp 18025 89
imp 10889 18026
imp 18027 89
imp 18028 17946
all 18029
all 18030
spec 1574 285 3289
spec 18031 142 18032
spec 18012 5 18033
spec 18010 1 18034
mp 1724 18035 3289
mp 17899 18009 18036
imp 2531 2522
imp 3249 3240
all 18039
imp 18028 18019
all 18041
all 18042
spec 1579 285 3289
spec 18043 142 18044
spec 18040 5 18045
spec 18038 1 18046
mp 1724 18047 3289
mp 1667 18048 18007
mp 1668 18049 3289
mp 1713 18037 18050
mp 17894 3289 3289
intro 18052
intro 18053
mp 17897 18051 18054
intro 18055
dne 18056
imp 16361 17903
imp 3230 2306
all 18059
imp 3249 18060
all 18061
imp 10900 606
all 18063
imp 18028 18064
all 18065
all 18066
spec 1586 285 3289
spec 18067 142 18068
spec 18062 127 18069
spec 18058 17 18070
mp 1685 18071 3289
mp 17893 18057 18072
mp 1490 17891 18073
imp 1701 2204
all 18075
imp 18076 13541
imp 13541 18076
imp 18078 89
imp 18077 18079
imp 1656 1657
all 18081
imp 16348 1868
all 18083
imp 2389 2582
all 18085
imp 18086 17285
imp 17285 18086
imp 18088 89
imp 18087 18089
imp 18090 89
imp 2399 18091
imp 18084 18092
imp 1875 18093
imp 2302 18094
imp 3149 2306
all 18096
imp 18097 1490
imp 1490 18097
imp 18099 89
imp 18098 18100
imp 18101 89
imp 3088 18102
imp 17914 18103
imp 3238 18104
imp 3081 18105
all 18106
imp 11515 606
all 18108
imp 18109 15794
imp 15794 18109
imp 18111 89
imp 18110 18112
imp 18113 89
imp 10613 18114
imp 17946 18115
imp 1005 18116
imp 3371 18117
all 18118
all 18119
spec 17993 5 17994
spec 18120 142 18121
spec 18107 127 18122
spec 18095 17 18123
mp 1667 18124 18007
mp 1668 18125 3289
imp 16361 18084
spec 18012 127 18033
spec 18127 17 18128
mp 1685 18129 3289
mp 18082 18126 18130
imp 16361 2522
spec 18040 127 18045
spec 18132 17 18133
mp 1685 18134 3289
mp 1667 18135 18007
mp 1668 18136 3289
mp 1674 18131 18137
mp 18077 3289 3289
intro 18139
intro 18140
mp 18080 18138 18141
intro 18142
dne 18143
imp 2531 18086
spec 18062 5 18069
spec 18145 1 18146
mp 1724 18147 3289
mp 18076 18144 18148
mp 13541 18074 18149
mp 1725 3289 18150
intro 18151
imp 1701 1591
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
imp 1597 1713
imp 1667 18158
imp 18159 89
imp 18157 18160
imp 18161 89
imp 18162 89
imp 1589 18163
imp 18164 89
imp 18165 89
imp 1686 18166
imp 18167 89
imp 1588 942
imp 2389 1591
imp 18170 89
imp 18171 89
all 18172
imp 18173 89
imp 1597 2399
imp 2302 18175
imp 18176 89
imp 18174 18177
imp 18178 89
imp 18179 89
imp 18169 18180
imp 18181 89
imp 18182 89
imp 2375 18183
imp 18184 89
imp 18185 942
imp 3230 1591
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 1597 3088
imp 3081 18192
imp 18193 89
imp 18191 18194
imp 18195 89
imp 18196 89
imp 1589 18197
imp 18198 89
imp 18199 89
imp 3215 18200
imp 18201 89
imp 18202 940
all 18203
spec 1611 285 3289
spec 18204 5 18205
spec 18186 1 18206
imp 206 942
= 1539 5
imp 18209 89
imp 2389 18210
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
imp 207 2363
imp 2302 18216
imp 18217 89
imp 18215 18218
imp 18219 89
imp 18220 89
imp 18208 18221
imp 18222 89
imp 18223 89
imp 2375 18224
imp 18225 89
subst 18226 142 0 3289 3289
mp 18168 18207 18227
subst 1037 5 0 18228 10434
imp 1588 1049
imp 13422 89
imp 1656 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 1597 1674
imp 1667 18237
imp 18238 89
imp 18236 18239
imp 18240 89
imp 18241 89
imp 18230 18242
imp 18243 89
imp 18244 89
imp 1623 18245
imp 18246 89
imp 1588 1624
imp 16348 1591
imp 18249 89
imp 18250 89
all 18251
imp 18252 89
imp 18253 18177
imp 18254 89
imp 18255 89
imp 18248 18256
imp 18257 89
imp 18258 89
imp 16334 18259
imp 18260 89
imp 18261 1624
spec 18204 127 18205
spec 18262 17 18263
imp 206 1624
= 12527 5
imp 18266 89
imp 16348 18267
imp 18268 89
imp 18269 89
all 18270
imp 18271 89
imp 5074 89
imp 207 18273
imp 2302 18274
imp 18275 89
imp 18272 18276
imp 18277 89
imp 18278 89
imp 18265 18279
imp 18280 89
imp 18281 89
imp 16334 18282
imp 18283 89
subst 18284 142 0 3289 3289
mp 18247 18264 18285
subst 15886 0 5 18229 18286
mp 1725 3289 18287
intro 18288
mp 1668 18152 18289
intro 18290
dne 18291
mp 1725 3289 18292
intro 18293
imp 2531 2375
imp 3249 3215
all 18296
imp 18028 10889
all 18298
all 18299
spec 1616 285 3289
spec 18300 142 18301
spec 18297 5 18302
spec 18295 1 18303
mp 1724 18304 3289
mp 1622 18305 3289
subst 1037 5 0 18306 10434
imp 16361 16334
spec 18297 127 18302
spec 18308 17 18309
mp 1685 18310 3289
mp 1622 18311 3289
subst 15886 0 5 18307 18312
mp 1725 3289 18313
intro 18314
mp 17883 18294 18315
intro 18316
dne 18317
intro 18318
intro 18319
gen 18320
gen 18321
gen 18322
gen 18323
gen 18324
gen 18325
mp 1733 17882 18326
intro 18327
mp 939 3289 3289
intro 18329
mp 1013 3289 3289
intro 18331
intro 18332
mp 1015 3289 18333
intro 18334
dne 18335
mp 1013 18330 18336
intro 18337
mp 1000 3289 3289
intro 18339
intro 18340
mp 1015 3289 18341
intro 18342
dne 18343
mp 1000 18338 18344
intro 18345
mp 1016 3289 3289
intro 18347
intro 18348
mp 1018 3289 18349
intro 18350
dne 18351
mp 1016 18346 18352
intro 18353
mp 1018 3289 17213
intro 18355
dne 18356
mp 943 18354 18357
intro 18358
mp 1019 3289 3289
intro 18360
intro 18361
mp 1021 3289 18362
intro 18363
dne 18364
mp 1019 18359 18365
intro 18366
mp 941 3289 3289
intro 18368
intro 18369
mp 1021 3289 18370
intro 18371
dne 18372
mp 941 18367 18373
intro 18374
mp 1022 18375 3289
intro 18376
intro 18377
gen 18378
gen 18379
gen 18380
gen 18381
mp 1617 18328 18382
intro 18383
mp 1588 3289 12270
intro 18385
mp 1599 3289 3289
intro 18387
intro 18388
mp 1601 3289 18389
intro 18390
dne 18391
mp 1599 18386 18392
intro 18393
mp 1596 3289 3289
intro 18395
intro 18396
mp 1601 3289 18397
intro 18398
dne 18399
mp 1596 18394 18400
intro 18401
mp 1602 3289 3289
intro 18403
intro 18404
mp 1604 3289 18405
intro 18406
dne 18407
mp 1602 18402 18408
intro 18409
mp 1589 3289 3289
intro 18411
intro 18412
mp 1604 3289 18413
intro 18414
dne 18415
mp 1589 18410 18416
intro 18417
mp 1605 3289 3289
intro 18419
intro 18420
mp 1607 3289 18421
intro 18422
dne 18423
mp 1605 18418 18424
intro 18425
mp 1048 3289 3289
intro 18427
intro 18428
mp 1607 3289 18429
intro 18430
dne 18431
mp 1048 18426 18432
intro 18433
mp 1608 18434 3289
intro 18435
gen 18436
gen 18437
gen 18438
mp 1612 18384 18439
intro 18440
spec 604 5 3289
imp 1538 1540
imp 1685 18443
imp 16348 2352
imp 18445 89
imp 18446 89
all 18447
imp 18448 89
imp 18449 2366
imp 18450 89
imp 18451 89
imp 5259 18452
imp 18453 89
imp 18454 89
imp 16334 18455
imp 18456 89
imp 1656 1702
imp 18457 18458
all 18459
imp 2800 942
imp 11250 11481
imp 18462 89
imp 18463 89
all 18464
imp 18465 89
imp 18466 11494
imp 18467 89
imp 18468 89
imp 18461 18469
imp 18470 89
imp 18471 89
imp 11236 18472
imp 18473 89
imp 2549 1868
imp 18474 18475
all 18476
all 18477
imp 10869 1541
imp 18479 89
imp 18480 89
all 18481
imp 18482 89
= 3796 17
imp 18484 89
all 18485
imp 18486 89
imp 18487 89
imp 1092 18488
imp 3371 18489
imp 18490 89
imp 18483 18491
imp 18492 89
imp 18493 89
imp 1511 18494
imp 18495 89
imp 18496 89
imp 10858 18497
imp 18498 89
imp 3230 994
imp 18499 18500
all 18501
all 18502
all 18503
spec 1568 142 3289
spec 18504 127 18505
spec 18478 17 18506
spec 18460 5 18507
spec 18444 1 18508
mp 1562 18509 3289
mp 993 18510 3289
mp 994 18442 18511
intro 18512
intro 18513
gen 18514
intro 18515
gen 18516
gen 18517
gen 18518
gen 18519
mp 1587 18441 18520
intro 18521
mp 1004 3289 3289
mp 1005 18523 3289
intro 18524
mp 1013 18525 18336
intro 18526
mp 1000 18527 18344
intro 18528
mp 1016 18529 18352
intro 18530
mp 943 18531 18357
intro 18532
mp 1019 18533 18365
intro 18534
mp 941 18535 18373
intro 18536
mp 1022 18537 3289
intro 18538
intro 18539
intro 18540
gen 18541
gen 18542
gen 18543
gen 18544
mp 1580 18522 18545
intro 18546
intro 18511
gen 18548
intro 18549
gen 18550
gen 18551
gen 18552
gen 18553
mp 1575 18547 18554
intro 18555
= 9195 142
imp 1514 1377
imp 18558 89
imp 18559 89
imp 265 18560
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
imp 1645 3667
imp 18569 89
imp 18570 89
imp 265 18571
imp 18572 89
imp 18573 89
all 18574
imp 18575 89
imp 18576 89
all 18577
imp 18578 89
imp 1656 119
imp 18579 18580
imp 16337 9707
imp 18582 89
imp 18583 89
imp 265 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 16348 119
imp 18592 18593
all 18594
imp 3230 119
imp 3367 18596
all 18597
all 18598
spec 1292 285 3289
spec 18599 127 18600
spec 18595 1 18601
spec 18581 5 18602
mp 1538 18603 3289
mp 18568 18604 3289
subst 1657 1 5 18605 3289
intro 18606
mp 1540 3289 3289
intro 18608
intro 18609
mp 1542 3289 18610
intro 18611
dne 18612
mp 1540 18607 18613
intro 18614
mp 1538 3289 3289
intro 18616
intro 18617
mp 1542 3289 18618
intro 18619
dne 18620
mp 1538 18615 18621
intro 18622
mp 1543 18623 3289
mp 18557 3289 18624
intro 18625
gen 18626
mp 1545 3289 18627
intro 18628
dne 18629
intro 18630
mp 1553 3289 3289
intro 18632
intro 18633
mp 1555 3289 18634
intro 18635
dne 18636
mp 1553 18631 18637
intro 18638
mp 1546 3289 3289
intro 18640
intro 18641
mp 1555 3289 18642
intro 18643
dne 18644
mp 1546 18639 18645
intro 18646
mp 1556 3289 3289
intro 18648
intro 18649
mp 1558 3289 18650
intro 18651
dne 18652
mp 1556 18647 18653
intro 18654
mp 1511 3289 3289
intro 18656
intro 18657
mp 1558 3289 18658
intro 18659
dne 18660
mp 1511 18655 18661
intro 18662
mp 1559 3289 3289
intro 18664
intro 18665
mp 1561 3289 18666
intro 18667
dne 18668
mp 1559 18663 18669
intro 18670
mp 1510 3289 3289
intro 18672
intro 18673
mp 1561 3289 18674
intro 18675
dne 18676
mp 1510 18671 18677
intro 18678
mp 1562 18679 3289
intro 18680
intro 18681
gen 18682
gen 18683
gen 18684
gen 18685
gen 18686
mp 1569 18556 18687
intro 18688
imp 1441 89
all 18690
imp 16822 89
all 18692
imp 18693 89
spec 1126 142 3289
spec 18694 5 18695
imp 10332 89
all 18697
imp 3311 89
spec 1126 285 3289
spec 18699 142 18700
= 15070 285
imp 18702 89
all 18703
imp 18704 89
= 15070 2224
imp 18706 89
all 18707
imp 18708 89
* 15234 1
= 18710 163
imp 18711 89
all 18712
imp 18713 89
imp 18714 3087
imp 1005 18715
* 161 1
= 18717 1811
imp 18718 89
all 18719
imp 18720 89
imp 18721 1222
imp 1092 18722
all 18723
spec 1405 5 3289
spec 18724 621 18725
spec 18716 17 18726
subst 13421 9195 142 3289 13425
subst 17298 9195 0 13423 18728
mp 1624 3289 18729
intro 18730
mp 2492 18727 18731
= 18710 5
imp 18733 89
all 18734
imp 18735 89
subst 18736 142 9195 18728 3289
mp 18709 18732 18737
mp 3334 3289 18738
intro 18739
= 15070 5
imp 18741 89
all 18742
imp 18743 89
= 18710 17
imp 18745 89
all 18746
imp 18747 89
imp 1222 18736
imp 18748 18749
* 15415 1
= 18751 17
imp 18752 89
all 18753
imp 18754 89
= 18751 5
imp 18756 89
all 18757
imp 18758 89
imp 1222 18759
imp 18755 18760
all 18761
spec 1226 1173 3289
spec 18762 1 18763
spec 18750 142 18764
= 184 2895
imp 18766 89
all 18767
imp 18768 89
imp 18769 1642
all 18770
all 18771
s 15415
+ 18773 1
s 893
* 18775 5
s 18776
= 18774 18777
imp 18778 89
all 18779
imp 18780 89
* 1 18777
+ 18782 15415
= 17 18783
imp 18784 89
all 18785
imp 18786 89
imp 18787 89
imp 18781 18788
imp 18789 89
imp 18790 89
imp 18772 18791
imp 18792 89
imp 18793 89
imp 265 18794
imp 18795 89
imp 18796 89
all 18797
imp 18798 89
imp 18799 89
all 18800
imp 18801 89
= 323 621
imp 18803 89
all 18804
imp 18805 89
= 3506 628
imp 18807 89
all 18808
imp 18809 89
= 184 3589
imp 18811 89
all 18812
imp 18813 89
imp 18814 2336
all 18815
all 18816
* 285 1411
s 18818
+ 18819 1
s 1457
* 18821 5
s 18822
= 18820 18823
imp 18824 89
all 18825
imp 18826 89
* 1 18823
+ 18828 18818
= 17 18829
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
imp 18827 18834
imp 18835 89
imp 18836 89
imp 18817 18837
imp 18838 89
imp 18839 89
imp 265 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
imp 10499 18736
imp 18848 18849
imp 18810 18850
= 4041 794
imp 18852 89
all 18853
imp 18854 89
= 184 2769
imp 18856 89
all 18857
imp 18858 89
imp 18859 3056
all 18860
all 18861
s 2895
* 18863 5
s 18864
= 323 18865
imp 18866 89
all 18867
imp 18868 89
* 1 18865
+ 18870 142
= 17 18871
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
imp 18869 18876
imp 18877 89
imp 18878 89
imp 18862 18879
imp 18880 89
imp 18881 89
imp 265 18882
imp 18883 89
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 3070 1222
imp 18890 18891
imp 18855 18892
all 18893
= 2894 127
imp 18895 89
all 18896
imp 18897 89
= 184 2771
imp 18899 89
all 18900
imp 18901 89
imp 18902 2765
all 18903
all 18904
s 3589
* 18906 5
s 18907
= 323 18908
imp 18909 89
all 18910
imp 18911 89
* 1 18908
+ 18913 142
= 17 18914
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
imp 18912 18919
imp 18920 89
imp 18921 89
imp 18905 18922
imp 18923 89
imp 18924 89
imp 265 18925
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
all 18931
imp 18932 89
imp 10900 1222
imp 18933 18934
imp 18898 18935
all 18936
all 18937
imp 8982 1377
imp 18939 89
imp 18940 89
imp 265 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 18946 89
all 18947
imp 18948 89
imp 5007 1222
imp 18949 18950
imp 147 18951
all 18952
all 18953
all 18954
spec 1395 621 3289
spec 18955 412 18956
spec 18938 285 18957
spec 18894 1173 18958
spec 18851 1 18959
= 1618 142
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
spec 18004 127 18005
mp 18965 18966 3289
mp 18806 18960 18967
imp 1358 1642
all 18969
all 18970
imp 18971 1377
imp 18972 89
imp 18973 89
imp 265 18974
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
imp 18979 89
all 18980
imp 18981 89
* 127 1411
s 18983
+ 18984 1
= 18985 18823
imp 18986 89
all 18987
imp 18988 89
+ 18828 18983
= 17 18990
imp 18991 89
all 18992
imp 18993 89
imp 18994 89
imp 18989 18995
imp 18996 89
imp 18997 89
imp 18817 18998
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
imp 2350 19009
imp 897 3056
all 19011
all 19012
* 127 1626
s 19014
+ 19015 1
= 19016 906
imp 19017 89
all 19018
imp 19019 89
+ 911 19014
= 17 19021
imp 19022 89
all 19023
imp 19024 89
imp 19025 89
imp 19020 19026
imp 19027 89
imp 19028 89
imp 19013 19029
imp 19030 89
imp 19031 89
imp 265 19032
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 3325 19040
all 19041
spec 934 621 3289
spec 19042 127 19043
spec 19010 5 19044
mp 18982 19045 3289
mp 18802 18968 19046
mp 10332 19047 3289
mp 18744 18765 19048
imp 10499 2204
spec 19050 1 3289
mp 10332 19051 3289
mp 481 19049 19052
mp 18705 18740 19053
intro 19054
imp 2350 1657
spec 19056 5 3289
mp 18982 19057 3289
mp 18557 19055 19058
mp 89 3289 19059
intro 19060
gen 19061
mp 18698 18701 19062
intro 19063
dne 19064
mp 89 3289 19065
intro 19066
gen 19067
mp 18691 18696 19068
intro 19069
dne 19070
intro 19071
dne 19072
intro 19073
mp 1491 3289 19074
imp 18971 1527
imp 19076 89
imp 19077 89
imp 265 19078
imp 19079 89
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
all 19084
imp 19085 89
imp 19086 89
all 19087
spec 18699 17 18700
imp 1222 1010
imp 15717 19090
all 19091
spec 1226 5 3289
spec 19092 1 19093
spec 1224 142 19094
= 2314 285
imp 19096 89
all 19097
imp 19098 89
= 3506 3591
imp 19100 89
all 19101
imp 19102 89
+ 3596 285
= 17 19104
imp 19105 89
all 19106
imp 19107 89
imp 19108 89
imp 19103 19109
imp 19110 89
imp 19111 89
imp 10488 19112
imp 19113 89
imp 19114 89
imp 265 19115
imp 19116 89
imp 19117 89
all 19118
imp 19119 89
imp 19120 89
all 19121
imp 19122 89
imp 2350 1096
imp 19123 19124
imp 19099 19125
= 3034 621
imp 19127 89
all 19128
imp 19129 89
imp 3059 4151
imp 19131 89
imp 19132 89
imp 265 19133
imp 19134 89
imp 19135 89
all 19136
imp 19137 89
imp 19138 89
all 19139
imp 19140 89
imp 10758 1222
imp 19141 19142
imp 19130 19143
all 19144
= 10588 127
imp 19146 89
all 19147
imp 19148 89
imp 2768 9468
imp 19150 89
imp 19151 89
imp 265 19152
imp 19153 89
imp 19154 89
all 19155
imp 19156 89
imp 19157 89
all 19158
imp 19159 89
imp 19160 18934
imp 19149 19161
all 19162
all 19163
spec 18955 285 18956
spec 19164 127 19165
spec 19145 5 19166
spec 19126 1 19167
mp 18964 19168 3289
mp 10577 19169 3289
mp 19086 19170 3289
mp 1222 19095 19171
spec 479 17 3289
spec 19056 1 3289
mp 19086 19174 3289
mp 1540 19173 19175
intro 19176
mp 481 19172 19177
mp 14540 3289 19178
intro 19179
gen 19180
mp 19088 19089 19181
intro 19182
dne 19183
intro 19184
gen 19185
intro 19186
mp 1492 19075 19187
intro 19188
intro 19189
intro 19190
intro 19191
intro 19192
gen 19193
gen 19194
gen 19195
gen 19196
gen 19197
mp 1504 18689 19198
intro 19199
spec 372 1 3289
= 142 208
imp 19202 89
all 19203
spec 213 127 3289
mp 1092 19205 3289
= 163 17
* 163 208
= 19208 235
* 161 208
= 19210 10443
= 161 127
imp 19211 19212
* 1316 208
= 19214 236
= 1316 5
imp 19215 19216
all 19217
spec 244 163 3289
spec 19218 17 19219
spec 19213 1 19220
= 18717 370
= 9313 1
* 2414 17
= 19224 1
subst 19225 161 2219 9316 3289
= 1 19224
* 9181 17
= 19228 1
= 9301 1
* 12471 142
spec 12564 142 12565
= 9313 8108
spec 12528 5 12529
refl 13474
law 19235
subst 19233 163 12471 19234 19236
= 1 9313
* 142 70
= 18717 19239
spec 12551 5 12552
spec 19240 142 19241
subst 19238 13474 13465 19242 19236
subst 19230 13474 19231 19237 19243
subst 19230 19231 12493 19232 19244
* 142 8059
= 19246 1006
refl 13485
law 19248
subst 19247 1811 8094 8111 19249
* 9181 1
* 142 1444
= 19251 19252
spec 12551 142 12552
spec 19253 5 19254
subst 19229 13485 13465 19250 19255
subst 19229 13465 12493 19245 19256
= 19224 1539
spec 8109 127 8110
refl 13450
law 19260
subst 19258 1801 12492 19259 19261
subst 19225 13462 12493 19257 19262
subst 19227 13450 12493 19263 19261
subst 19223 19231 12493 19232 19237
subst 19223 12493 13450 19264 19265
subst 19223 13450 2219 19226 19266
subst 19222 142 208 3289 19267
mp 19209 19221 19268
mp 19207 3289 19269
intro 19270
gen 19271
mp 19204 19206 19272
intro 19273
dne 19274
mp 1219 19201 19275
intro 19276
mp 374 3289 19277
intro 19278
gen 19279
mp 1400 3289 19280
intro 19281
dne 19282
intro 19283
intro 19284
gen 19285
gen 19286
gen 19287
mp 1406 19200 19288
intro 19289
spec 18699 1 18700
= 3506 1459
imp 19292 89
all 19293
imp 19294 89
+ 1464 285
= 17 19296
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
imp 19295 19301
imp 19302 89
imp 19303 89
imp 1645 19304
imp 19305 89
imp 19306 89
imp 265 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
imp 19312 89
all 19313
imp 19314 89
= 12368 1459
imp 19316 89
all 19317
imp 19318 89
+ 1464 8083
= 17 19320
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
imp 19319 19325
imp 19326 89
imp 19327 89
imp 1645 19328
imp 19329 89
imp 19330 89
imp 265 19331
imp 19332 89
imp 19333 89
all 19334
imp 19335 89
imp 19336 89
all 19337
imp 19338 89
* 628 142
s 19340
+ 19341 1
= 19342 2897
imp 19343 89
all 19344
imp 19345 89
+ 2902 19340
= 17 19347
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
imp 19346 19352
imp 19353 89
imp 19354 89
imp 16337 19355
imp 19356 89
imp 19357 89
imp 265 19358
imp 19359 89
imp 19360 89
all 19361
imp 19362 89
imp 19363 89
all 19364
imp 19365 89
imp 16348 15671
imp 19366 19367
= 323 3591
imp 19369 89
all 19370
imp 19371 89
+ 3596 142
= 17 19373
imp 19374 89
all 19375
imp 19376 89
imp 19377 89
imp 19372 19378
imp 19379 89
imp 19380 89
imp 17917 19381
imp 19382 89
imp 19383 89
imp 265 19384
imp 19385 89
imp 19386 89
all 19387
imp 19388 89
imp 19389 89
all 19390
imp 19391 89
imp 17928 119
imp 19392 19393
all 19394
imp 10900 119
imp 3000 19396
all 19397
all 19398
spec 1292 621 3289
spec 19399 142 19400
spec 19395 370 19401
spec 19368 17 19402
imp 620 2336
all 19404
all 19405
= 19342 8386
imp 19407 89
all 19408
imp 19409 89
+ 8391 19340
= 17 19411
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
imp 19410 19416
imp 19417 89
imp 19418 89
imp 19406 19419
imp 19420 89
imp 19421 89
imp 265 19422
imp 19423 89
imp 19424 89
all 19425
imp 19426 89
imp 19427 89
all 19428
imp 19429 89
+ 1626 628
= 184 19431
imp 19432 89
all 19433
imp 19434 89
imp 19435 2336
all 19436
all 19437
s 14877
+ 19439 1
+ 827 285
s 19441
* 19442 5
s 19443
= 19440 19444
imp 19445 89
all 19446
imp 19447 89
* 1 19444
+ 19449 14877
= 17 19450
imp 19451 89
all 19452
imp 19453 89
imp 19454 89
imp 19448 19455
imp 19456 89
imp 19457 89
imp 19438 19458
imp 19459 89
imp 19460 89
imp 265 19461
imp 19462 89
imp 19463 89
all 19464
imp 19465 89
imp 19466 89
all 19467
imp 19468 89
imp 2549 19469
imp 12363 3056
all 19471
all 19472
s 14324
+ 19474 1
= 19475 12372
imp 19476 89
all 19477
imp 19478 89
+ 12377 14324
= 17 19480
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
imp 19479 19485
imp 19486 89
imp 19487 89
imp 19473 19488
imp 19489 89
imp 19490 89
imp 265 19491
imp 19492 89
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
all 19497
imp 19498 89
imp 3325 19499
all 19500
= 4041 2897
imp 19502 89
all 19503
imp 19504 89
+ 2902 621
= 17 19506
imp 19507 89
all 19508
imp 19509 89
imp 19510 89
imp 19505 19511
imp 19512 89
imp 19513 89
imp 3111 19514
imp 19515 89
imp 19516 89
imp 265 19517
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
all 19523
imp 19524 89
imp 9040 2765
all 19526
all 19527
imp 19528 12426
imp 19529 89
imp 19530 89
imp 265 19531
imp 19532 89
imp 19533 89
all 19534
imp 19535 89
imp 19536 89
all 19537
imp 19538 89
imp 5049 19539
all 19540
all 19541
imp 10499 19542
imp 1312 3404
all 19544
all 19545
imp 19546 1336
imp 19547 89
imp 19548 89
imp 265 19549
imp 19550 89
imp 19551 89
all 19552
imp 19553 89
imp 19554 89
all 19555
imp 19556 89
imp 5065 19557
all 19558
all 19559
imp 3325 19560
all 19561
spec 1353 621 3289
spec 19562 285 19563
spec 19543 127 19564
mp 19525 19565 3289
spec 19501 5 19566
spec 19470 1 19567
mp 16822 19568 3289
subst 19430 584 142 3289 19569
mp 19339 19403 19570
mp 19315 19571 3289
= 370 370
= 1006 1811
imp 19574 89
spec 19575 1 3289
mp 19573 19576 10052
intro 19577
subst 1448 370 17 19572 19578
mp 2090 3289 19579
intro 19580
gen 19581
mp 18693 19291 19582
intro 19583
dne 19584
mp 374 3289 19585
intro 19586
gen 19587
mp 146 3289 19588
intro 19589
dne 19590
intro 19591
intro 19592
intro 19593
gen 19594
gen 19595
gen 19596
gen 19597
gen 19598
mp 1396 19290 19599
intro 19600
+ 794 893
= 184 19602
imp 19603 89
all 19604
imp 19605 89
imp 19606 963
all 19607
all 19608
+ 621 322
s 19610
* 19611 5
s 19612
= 1318 19613
imp 19614 89
all 19615
imp 19616 89
* 1 19613
+ 19618 1316
= 17 19619
imp 19620 89
all 19621
imp 19622 89
imp 19623 89
imp 19617 19624
imp 19625 89
imp 19626 89
imp 19609 19627
imp 19628 89
imp 19629 89
imp 265 19630
imp 19631 89
imp 19632 89
all 19633
imp 19634 89
imp 19635 89
all 19636
imp 19637 89
imp 17073 19638
all 19639
imp 1349 19640
all 19641
+ 628 0
= 184 19643
imp 19644 89
all 19645
imp 19646 89
imp 19647 1066
all 19648
all 19649
+ 285 0
s 19651
* 19652 5
s 19653
= 12303 19654
imp 19655 89
all 19656
imp 19657 89
* 1 19654
+ 19659 1801
= 17 19660
imp 19661 89
all 19662
imp 19663 89
imp 19664 89
imp 19658 19665
imp 19666 89
imp 19667 89
imp 19650 19668
imp 19669 89
imp 19670 89
imp 265 19671
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
imp 19676 89
all 19677
imp 19678 89
imp 16917 19679
all 19680
ind 1349
+ 794 0
= 184 19683
imp 19684 89
all 19685
imp 19686 89
imp 19687 963
all 19688
all 19689
+ 621 0
s 19691
* 19692 5
s 19693
= 769 19694
imp 19695 89
all 19696
imp 19697 89
* 1 19694
+ 19699 127
= 17 19700
imp 19701 89
all 19702
imp 19703 89
imp 19704 89
imp 19698 19705
imp 19706 89
imp 19707 89
imp 19690 19708
imp 19709 89
imp 19710 89
imp 265 19711
imp 19712 89
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
= 1 69
spec 16608 1 16609
mp 16917 19721 3289
subst 9950 1 51 19722 10046
spec 53 5 3289
subst 13579 51 1 19723 19724
refl 59
law 19726
subst 19720 59 5 19725 19727
+ 17 0
= 1 14013
add0 17
law 19731
refl 19729
law 19733
subst 19730 19729 17 19732 19734
subst 16637 17 19729 19735 3289
subst 19719 5 59 19728 19736
intro 19737
gen 19738
mp 19681 19682 19739
imp 17020 1427
all 19741
all 19742
imp 19743 17040
imp 19744 89
imp 19745 89
imp 265 19746
imp 19747 89
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
all 19752
imp 19753 89
= 5 9234
imp 19755 89
imp 19086 19756
imp 19757 89
imp 19758 89
all 19759
imp 19760 89
imp 19754 19761
imp 897 1642
all 19763
all 19764
imp 19765 1240
imp 19766 89
imp 19767 89
imp 265 19768
imp 19769 89
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
= 5 14907
imp 19777 89
imp 2549 19778
imp 19779 89
imp 19780 89
all 19781
imp 19782 89
imp 19776 19783
all 19784
spec 1262 142 3289
spec 19785 5 19786
spec 19762 1 19787
mp 17073 19788 3289
+ 827 1457
= 184 19790
imp 19791 89
all 19792
imp 19793 89
imp 19794 1427
all 19795
all 19796
s 4355
+ 19798 1
+ 628 667
s 19800
* 19801 5
s 19802
= 19799 19803
imp 19804 89
all 19805
imp 19806 89
* 1 19803
+ 19808 4355
= 17 19809
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
imp 19807 19814
imp 19815 89
imp 19816 89
imp 19797 19817
imp 19818 89
imp 19819 89
imp 265 19820
imp 19821 89
imp 19822 89
all 19823
imp 19824 89
imp 19825 89
all 19826
imp 19827 89
+ 1411 2895
= 184 19829
imp 19830 89
all 19831
imp 19832 89
imp 19833 1642
all 19834
all 19835
s 19602
* 19837 5
s 19838
= 769 19839
imp 19840 89
all 19841
imp 19842 89
* 1 19839
+ 19844 127
= 17 19845
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
imp 19843 19850
imp 19851 89
imp 19852 89
imp 19836 19853
imp 19854 89
imp 19855 89
imp 265 19856
imp 19857 89
imp 19858 89
all 19859
imp 19860 89
imp 19861 89
all 19862
imp 19863 89
* 370 285
* 1811 621
= 19866 1
* 127 8108
* 142 1173
= 19869 1006
subst 1037 5 8108 3289 10434
refl 19868
law 19872
subst 19870 8108 5 19871 19873
* 1 901
= 1 19869
= 19869 1
* 1252 285
spec 12537 285 12538
= 19866 9234
refl 19865
law 19881
subst 19880 370 1252 12543 19882
= 1 19866
spec 9217 285 12553
subst 19884 19865 19868 19885 19882
subst 19877 19865 19878 19883 19886
subst 19877 19878 19875 19879 19887
subst 19876 19868 19875 19888 19873
subst 19867 19878 19875 19879 19883
subst 19867 19875 19868 19889 19890
subst 19867 19868 163 19874 19891
imp 620 1642
all 19893
all 19894
* 19340 827
s 19896
+ 19897 1
= 19898 8386
imp 19899 89
all 19900
imp 19901 89
+ 8391 19896
= 17 19903
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
imp 19902 19908
imp 19909 89
imp 19910 89
imp 19895 19911
imp 19912 89
imp 19913 89
imp 265 19914
imp 19915 89
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
all 19920
imp 19921 89
s 148
+ 142 183
+ 285 127
s 19925
= 19926 1
+ 51 15560
+ 285 412
= 1 19929
= 19929 1
+ 51 17
+ 142 19932
+ 51 127
+ 285 19934
= 19935 1
+ 51 148
+ 51 19925
= 19938 328
spec 15014 17 15015
refl 19937
law 19941
subst 19939 148 15560 19940 19942
+ 285 328
+ 51 1505
= 19944 19945
spec 15254 51 15255
spec 19946 17 19947
subst 19936 19937 19928 19943 19948
= 19929 1505
= 412 1
+ 17 51
spec 15298 51 15299
+ 127 51
= 1 19954
= 19954 1
s 19729
s 14013
= 19958 208
refl 19957
law 19960
subst 19959 19729 17 19732 19961
addS 17 0
law 19963
subst 19956 19957 183 19962 19964
refl 19952
law 19966
subst 19955 19952 183 19965 19967
subst 19951 19952 19932 19953 19968
refl 19924
law 19970
subst 19950 183 19932 19969 19971
subst 19931 19933 19928 19949 19972
subst 19930 19924 19928 19973 19971
+ 15560 51
+ 127 285
+ 19976 51
= 19977 1
+ 51 142
+ 17 19979
+ 127 328
+ 51 128
= 19981 19982
+ 142 8
+ 5 143
= 19984 19985
all 19986
spec 34 17 3289
spec 19987 51 19988
spec 19983 142 19989
+ 142 51
+ 17 19991
+ 285 51
+ 127 19993
= 19994 128
spec 15014 51 15015
refl 19992
law 19997
subst 19995 19991 19979 19996 19998
+ 19976 1
+ 127 1505
= 20000 20001
= 15775 19984
all 20003
spec 23 17 3289
spec 20004 142 20005
spec 20002 51 20006
subst 19978 19992 19980 19999 20007
subst 19978 19980 19928 19990 20008
s 15560
= 1 19977
+ 15560 0
s 20012
+ 19976 0
s 20014
= 20015 208
add0 15560
law 20017
refl 20013
law 20019
subst 20016 20012 15560 20018 20020
addS 15560 0
law 20022
subst 19978 20013 20010 20021 20023
refl 19975
law 20025
subst 20011 19975 20010 20024 20026
= 19926 208
refl 19923
law 20029
subst 20028 148 15560 19940 20030
subst 19927 20010 19975 20027 20031
subst 19927 19975 19928 20009 20032
subst 19927 19928 19924 19974 20033
+ 827 628
= 184 20035
imp 20036 89
all 20037
imp 20038 89
imp 20039 1427
all 20040
all 20041
+ 628 285
s 20043
* 20044 5
s 20045
= 12368 20046
imp 20047 89
all 20048
imp 20049 89
* 1 20046
+ 20051 8083
= 17 20052
imp 20053 89
all 20054
imp 20055 89
imp 20056 89
imp 20050 20057
imp 20058 89
imp 20059 89
imp 20042 20060
imp 20061 89
imp 20062 89
imp 265 20063
imp 20064 89
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
all 20069
imp 20070 89
+ 1411 794
= 184 20072
imp 20073 89
all 20074
imp 20075 89
imp 20076 1642
all 20077
all 20078
s 1308
* 20080 5
s 20081
= 769 20082
imp 20083 89
all 20084
imp 20085 89
* 1 20082
+ 20087 127
= 17 20088
imp 20089 89
all 20090
imp 20091 89
imp 20092 89
imp 20086 20093
imp 20094 89
imp 20095 89
imp 20079 20096
imp 20097 89
imp 20098 89
imp 265 20099
imp 20100 89
imp 20101 89
all 20102
imp 20103 89
imp 20104 89
all 20105
imp 20106 89
s 20072
= 184 20108
imp 20109 89
all 20110
imp 20111 89
imp 20112 1642
all 20113
all 20114
s 15377
+ 20116 1
s 20080
* 20118 5
s 20119
= 20117 20120
imp 20121 89
all 20122
imp 20123 89
* 1 20120
+ 20125 15377
= 17 20126
imp 20127 89
all 20128
imp 20129 89
imp 20130 89
imp 20124 20131
imp 20132 89
imp 20133 89
imp 20115 20134
imp 20135 89
imp 20136 89
imp 265 20137
imp 20138 89
imp 20139 89
all 20140
imp 20141 89
imp 20142 89
all 20143
imp 20144 89
imp 20107 20145
imp 897 2336
all 20147
all 20148
= 18985 906
imp 20150 89
all 20151
imp 20152 89
+ 911 18983
= 17 20154
imp 20155 89
all 20156
imp 20157 89
imp 20158 89
imp 20153 20159
imp 20160 89
imp 20161 89
imp 20149 20162
imp 20163 89
imp 20164 89
imp 265 20165
imp 20166 89
imp 20167 89
all 20168
imp 20169 89
imp 20170 89
all 20171
imp 20172 89
imp 3309 20173
all 20174
spec 934 285 3289
spec 20175 148 20176
spec 20146 370 20177
= 19440 20082
imp 20179 89
all 20180
imp 20181 89
+ 20087 14877
= 17 20183
imp 20184 89
all 20185
imp 20186 89
imp 20187 89
imp 20182 20188
imp 20189 89
imp 20190 89
imp 20079 20191
imp 20192 89
imp 20193 89
imp 265 20194
imp 20195 89
imp 20196 89
all 20197
imp 20198 89
imp 20199 89
all 20200
imp 20201 89
imp 19086 20202
spec 20203 1 3289
mp 1441 20204 3289
mp 20071 20178 20205
subst 19922 19923 19924 20034 20206
subst 19864 19865 163 19892 20207
intro 20208
mp 17074 3289 3289
intro 20210
intro 20211
mp 17076 3289 20212
intro 20213
dne 20214
mp 17074 20209 20215
intro 20216
mp 1441 3289 3289
intro 20218
intro 20219
mp 17076 3289 20220
intro 20221
dne 20222
mp 1441 20217 20223
intro 20224
mp 17077 20225 3289
mp 19828 3289 20226
intro 20227
gen 20228
mp 17079 19789 20229
intro 20230
dne 20231
intro 20232
gen 20233
intro 20234
gen 20235
mp 19642 19740 20236
intro 20237
gen 20238
gen 20239
gen 20240
mp 1354 19601 20241
intro 20242
= 323 17026
imp 20244 89
all 20245
imp 20246 89
+ 17031 142
= 17 20248
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
imp 20247 20253
imp 20254 89
imp 20255 89
imp 17023 20256
imp 20257 89
imp 20258 89
imp 265 20259
imp 20260 89
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
all 20265
imp 20266 89
imp 17051 119
imp 20267 20268
all 20269
all 20270
imp 1291 20271
all 20272
imp 16895 16582
imp 20274 89
imp 20275 89
imp 265 20276
imp 20277 89
imp 20278 89
all 20279
imp 20280 89
imp 20281 89
all 20282
imp 20283 89
imp 16906 119
imp 20284 20285
all 20286
all 20287
ind 1291
mp 16906 16920 3289
subst 9950 1 51 20290 10046
spec 16918 5 16919
mp 20284 20292 3289
subst 1817 51 1 20291 20293
intro 20294
intro 20295
gen 20296
gen 20297
mp 20288 20289 20298
= 17 12527
imp 20300 89
imp 1765 20301
imp 20302 89
imp 20303 89
all 20304
imp 18769 963
all 20306
all 20307
= 769 18777
imp 20309 89
all 20310
imp 20311 89
+ 18782 127
= 17 20313
imp 20314 89
all 20315
imp 20316 89
imp 20317 89
imp 20312 20318
imp 20319 89
imp 20320 89
imp 20308 20321
imp 20322 89
imp 20323 89
imp 265 20324
imp 20325 89
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
imp 1484 17075
imp 20333 89
imp 20334 89
all 20335
imp 20336 89
imp 20332 20337
imp 897 1427
all 20339
all 20340
imp 20341 1240
imp 20342 89
imp 20343 89
imp 265 20344
imp 20345 89
imp 20346 89
all 20347
imp 20348 89
imp 20349 89
all 20350
imp 20351 89
imp 1701 19756
imp 20353 89
imp 20354 89
all 20355
imp 20356 89
imp 20352 20357
all 20358
spec 1262 127 3289
spec 20359 17 20360
spec 20338 5 20361
mp 20267 20362 3289
= 17 8108
imp 20364 89
imp 1484 20365
imp 20366 89
imp 20367 89
all 20368
= 323 18777
imp 20370 89
all 20371
imp 20372 89
+ 18782 142
= 17 20374
imp 20375 89
all 20376
imp 20377 89
imp 20378 89
imp 20373 20379
imp 20380 89
imp 20381 89
imp 20308 20382
imp 20383 89
imp 20384 89
imp 265 20385
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
all 20391
imp 20392 89
imp 18814 1427
all 20394
all 20395
= 769 18823
imp 20397 89
all 20398
imp 20399 89
+ 18828 127
= 17 20401
imp 20402 89
all 20403
imp 20404 89
imp 20405 89
imp 20400 20406
imp 20407 89
imp 20408 89
imp 20396 20409
imp 20410 89
imp 20411 89
imp 265 20412
imp 20413 89
imp 20414 89
all 20415
imp 20416 89
imp 20417 89
all 20418
imp 20419 89
imp 10332 19756
imp 20421 89
imp 20422 89
all 20423
imp 20424 89
imp 20420 20425
spec 19785 127 19786
spec 20426 5 20427
mp 20393 20428 3289
= 9242 1
mp 20364 3289 3289
intro 20431
intro 20432
mp 20366 3289 20433
intro 20434
dne 20435
subst 1746 17 8108 20436 15758
= 9242 9234
= 3506 2897
imp 20439 89
all 20440
imp 20441 89
+ 2902 285
= 17 20443
imp 20444 89
all 20445
imp 20446 89
imp 20447 89
imp 20442 20448
imp 20449 89
imp 20450 89
imp 3111 20451
imp 20452 89
imp 20453 89
imp 265 20454
imp 20455 89
imp 20456 89
all 20457
imp 20458 89
imp 20459 89
all 20460
imp 20461 89
imp 10332 1817
imp 20462 20463
imp 10488 19381
imp 20465 89
imp 20466 89
imp 265 20467
imp 20468 89
imp 20469 89
all 20470
imp 20471 89
imp 20472 89
all 20473
imp 20474 89
imp 10499 119
imp 20475 20476
all 20477
spec 20478 5 3289
spec 20464 1 20479
= 127 286
imp 20481 89
imp 16522 20482
mp 16522 3289 3289
intro 20484
intro 20485
mp 20483 3289 20486
intro 20487
dne 20488
mp 16522 20480 20489
mp 1484 3289 3289
intro 20491
intro 20492
mp 20366 3289 20493
intro 20494
dne 20495
mp 1484 20490 20496
refl 286
law 20498
subst 20438 5 1 20497 20499
subst 20430 8108 17 20437 20500
mp 20481 3289 3289
intro 20502
intro 20503
mp 20483 3289 20504
intro 20505
dne 20506
subst 15886 286 17 20501 20507
mp 17143 3289 20508
intro 20509
gen 20510
mp 20369 20429 20511
intro 20512
dne 20513
mp 37 3289 20514
intro 20515
gen 20516
mp 20305 20363 20517
intro 20518
dne 20519
intro 20520
intro 20521
gen 20522
gen 20523
intro 20524
gen 20525
mp 20273 20299 20526
gen 20527
mp 1293 20243 20528
intro 20529
imp 20305 89
= 127 8108
imp 20532 89
imp 1484 20533
imp 20534 89
imp 20535 89
all 20536
imp 20537 89
* 667 17
s 20539
= 7 20540
imp 20541 89
all 20542
imp 20543 89
* 1 20540
+ 20545 5
= 127 20546
imp 20547 89
all 20548
imp 20549 89
imp 20550 89
imp 20544 20551
imp 20552 89
imp 20553 89
all 20554
= 285 277
imp 20556 89
all 20557
imp 20558 89
imp 20559 89
imp 275 20560
imp 20561 89
imp 20562 89
all 20563
imp 20564 89
all 20565
spec 449 5 3289
spec 20566 1 20567
spec 447 127 20568
= 142 9234
imp 20570 89
imp 10332 20571
imp 20572 89
imp 20573 89
all 20574
imp 20575 89
spec 20574 1 3289
= 142 258
imp 20578 89
all 20579
imp 20580 89
imp 20581 89
imp 256 20582
imp 20583 89
= 621 277
imp 20585 89
all 20586
imp 20587 89
imp 20588 89
imp 275 20589
imp 20590 89
= 621 955
imp 20592 89
all 20593
imp 20594 89
imp 20595 89
imp 954 20596
imp 20597 89
imp 20591 20598
imp 1358 20599
all 20600
all 20601
= 184 1363
imp 20603 89
all 20604
imp 20605 89
+ 1368 17
= 142 20607
imp 20608 89
all 20609
imp 20610 89
imp 20611 89
imp 20606 20612
imp 20613 89
imp 20614 89
imp 20602 20615
imp 20616 89
imp 20617 89
imp 20584 20618
imp 20619 89
imp 20620 89
all 20621
imp 20622 89
spec 1482 17 3289
s 17849
= 250 20625
imp 20626 89
all 20627
imp 20628 89
* 1 20625
+ 20630 51
= 127 20631
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
imp 20629 20636
imp 20637 89
* 289 142
s 20639
= 1053 20640
imp 20641 89
all 20642
imp 20643 89
* 1 20640
+ 20645 1051
= 285 20646
imp 20647 89
all 20648
imp 20649 89
imp 20650 89
imp 20644 20651
imp 20652 89
imp 851 20653
imp 947 20654
all 20655
all 20656
imp 20657 20554
imp 20658 89
imp 20659 89
imp 20638 20660
imp 20661 89
spec 20621 5 3289
mp 20638 3289 3289
= 769 2895
imp 20665 89
all 20666
imp 20667 89
= 7 493
imp 20669 89
all 20670
imp 20671 89
* 1 493
+ 20673 5
= 621 20674
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
imp 20672 20679
imp 20680 89
s 412
* 20682 285
s 20683
= 950 20684
imp 20685 89
all 20686
imp 20687 89
* 1 20684
+ 20689 948
= 621 20690
imp 20691 89
all 20692
imp 20693 89
imp 20694 89
imp 20688 20695
imp 20696 89
imp 20681 20697
imp 20668 20698
* 289 621
s 20700
= 1414 20701
imp 20702 89
all 20703
imp 20704 89
* 1 20701
+ 20706 1412
= 628 20707
imp 20708 89
all 20709
imp 20710 89
imp 20711 89
imp 20705 20712
imp 20713 89
imp 637 20714
imp 18814 20715
all 20716
spec 20717 5 3289
spec 20699 1 20718
= 2314 1457
imp 20720 89
all 20721
imp 20722 89
= 3034 5
imp 20724 89
all 20725
imp 20726 89
imp 20727 13656
imp 14303 20728
= 323 17
imp 20730 89
all 20731
imp 20732 89
imp 123 17247
imp 20733 20734
all 20735
spec 140 6 3289
spec 20736 621 20737
spec 20729 893 20738
mp 947 20739 3289
spec 117 621 3289
mp 20723 20740 20741
mp 17020 20719 20742
mp 851 20743 3289
intro 20744
intro 20745
gen 20746
gen 20747
mp 20657 3289 20748
mp 20553 20749 3289
intro 20750
mp 20659 20664 20751
intro 20752
mp 20662 20663 20753
intro 20754
mp 20623 20624 20755
intro 20756
mp 1484 3289 20757
* 17024 17
s 20759
= 1175 20760
imp 20761 89
all 20762
imp 20763 89
* 1 20760
+ 20765 1173
= 127 20766
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
imp 20764 20771
imp 20772 89
= 323 20760
imp 20774 89
all 20775
imp 20776 89
+ 20765 142
= 127 20778
imp 20779 89
all 20780
imp 20781 89
imp 20782 89
imp 20777 20783
imp 20784 89
* 18775 127
s 20786
= 3506 20787
imp 20788 89
all 20789
imp 20790 89
* 1 20787
+ 20792 285
= 142 20793
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
imp 20791 20798
imp 20799 89
= 7 20787
imp 20801 89
all 20802
imp 20803 89
+ 20792 5
= 142 20805
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
imp 20804 20810
imp 20811 89
imp 20812 15886
imp 20800 20813
* 18821 142
s 20815
= 184 20816
imp 20817 89
all 20818
imp 20819 89
* 1 20816
+ 20821 17
= 285 20822
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
imp 20820 20827
imp 20828 89
= 7 20816
imp 20830 89
all 20831
imp 20832 89
+ 20821 5
= 285 20834
imp 20835 89
all 20836
imp 20837 89
imp 20838 89
imp 20833 20839
imp 20840 89
imp 20841 119
imp 20829 20842
all 20843
= 184 493
imp 20845 89
all 20846
imp 20847 89
+ 20673 17
= 621 20849
imp 20850 89
all 20851
imp 20852 89
imp 20853 89
imp 20848 20854
imp 20855 89
imp 20681 119
imp 20856 20857
all 20858
all 20859
= 628 571
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
imp 569 20865
imp 20866 89
= 628 721
imp 20868 89
all 20869
imp 20870 89
imp 20871 89
imp 720 20872
imp 20873 89
imp 20874 119
imp 20867 20875
all 20876
all 20877
all 20878
spec 734 17 3289
spec 20879 5 20880
spec 20860 322 20881
spec 20844 127 20882
spec 20814 8108 20883
mp 20785 20884 3289
= 3506 667
imp 20886 89
all 20887
imp 20888 89
= 4041 893
imp 20890 89
all 20891
imp 20892 89
* 893 127
s 20894
= 7 20895
imp 20896 89
all 20897
imp 20898 89
* 1 20895
+ 20900 5
= 142 20901
imp 20902 89
all 20903
imp 20904 89
imp 20905 89
imp 20899 20906
imp 20907 89
= 864 20787
imp 20909 89
all 20910
imp 20911 89
+ 20792 862
= 142 20913
imp 20914 89
all 20915
imp 20916 89
imp 20917 89
imp 20912 20918
imp 20919 89
imp 20908 20920
imp 20893 20921
imp 17020 20654
all 20923
spec 20924 142 3289
spec 20922 1 20925
spec 107 322 3289
mp 20889 20926 20927
mp 20553 20928 3289
mp 20773 20885 20929
mp 20532 20758 20930
intro 20931
mp 20535 20577 20932
intro 20933
mp 20576 3289 20934
intro 20935
gen 20936
mp 20555 20569 20937
intro 20938
dne 20939
intro 20940
mp 1239 3289 3289
intro 20942
intro 20943
mp 1241 3289 20944
intro 20945
dne 20946
mp 1239 20941 20947
intro 20948
mp 900 3289 3289
intro 20950
intro 20951
mp 1241 3289 20952
intro 20953
dne 20954
mp 900 20949 20955
intro 20956
mp 1242 3289 3289
intro 20958
intro 20959
mp 1244 3289 20960
intro 20961
dne 20962
mp 1242 20957 20963
intro 20964
mp 265 3289 3289
intro 20966
intro 20967
mp 1244 3289 20968
intro 20969
dne 20970
mp 265 20965 20971
intro 20972
mp 1245 20973 3289
mp 20538 3289 20974
intro 20975
gen 20976
mp 1247 3289 20977
intro 20978
dne 20979
mp 20531 3289 20980
intro 20981
gen 20982
mp 1250 3289 20983
intro 20984
dne 20985
intro 20986
gen 20987
gen 20988
gen 20989
mp 1263 20530 20990
intro 20991
= 9216 17
spec 15749 59 3289
* 285 69
= 20995 1
* 8059 5
= 20997 1
= 20997 64
refl 9215
law 21000
subst 20999 1811 127 3289 21001
subst 20998 370 17 3289 21002
= 1 20997
spec 9348 1 9349
subst 21004 9215 9216 21005 21001
subst 20996 9215 17 21003 21006
mp 20993 20994 21007
intro 21008
mp 15751 3289 21009
intro 21010
gen 21011
mp 373 3289 21012
intro 21013
dne 21014
mp 15717 3289 21015
intro 21016
gen 21017
mp 373 3289 21018
intro 21019
dne 21020
intro 21021
intro 21022
gen 21023
gen 21024
gen 21025
mp 1227 20992 21026
intro 21027
= 5 51
= 17 51
= 323 20625
imp 21031 89
all 21032
imp 21033 89
+ 20630 142
= 127 21035
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
imp 21034 21040
imp 21041 89
= 7 20625
imp 21043 89
all 21044
imp 21045 89
+ 20630 5
= 127 21047
imp 21048 89
all 21049
imp 21050 89
imp 21051 89
imp 21046 21052
imp 21053 89
imp 21054 10708
imp 21042 21055
* 51 127
s 21057
= 184 21058
imp 21059 89
all 21060
imp 21061 89
* 1 21058
+ 21063 17
= 142 21064
imp 21065 89
all 21066
imp 21067 89
imp 21068 89
imp 21062 21069
imp 21070 89
= 7 21058
imp 21072 89
all 21073
imp 21074 89
+ 21063 5
= 142 21076
imp 21077 89
all 21078
imp 21079 89
imp 21080 89
imp 21075 21081
imp 21082 89
imp 21083 119
imp 21071 21084
all 21085
= 621 571
imp 21087 89
all 21088
imp 21089 89
imp 21090 89
imp 569 21091
imp 21092 89
= 621 721
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
imp 720 21098
imp 21099 89
imp 21100 119
imp 21093 21101
all 21102
all 21103
all 21104
spec 734 5 3289
spec 21105 1 21106
spec 732 0 21107
spec 21086 17 21108
spec 21056 51 21109
mp 1203 21110 3289
mp 265 21111 3289
intro 21112
mp 1203 3289 3289
intro 21114
intro 21115
mp 1205 3289 21116
intro 21117
dne 21118
mp 1203 21113 21119
intro 21120
mp 1191 3289 3289
intro 21122
intro 21123
mp 1205 3289 21124
intro 21125
dne 21126
mp 1191 21121 21127
intro 21128
mp 1206 3289 3289
intro 21130
intro 21131
mp 1208 3289 21132
intro 21133
dne 21134
mp 1206 21129 21135
intro 21136
mp 1208 3289 20968
intro 21138
dne 21139
mp 265 21137 21140
intro 21141
mp 1209 21142 3289
mp 21030 3289 21143
intro 21144
gen 21145
mp 1211 3289 21146
intro 21147
dne 21148
mp 21029 3289 21149
intro 21150
gen 21151
mp 1214 3289 21152
intro 21153
dne 21154
intro 21155
gen 21156
gen 21157
mp 1218 21028 21158
intro 21159
imp 13990 89
imp 1816 89
all 21162
imp 21163 89
imp 473 21164
imp 21165 89
imp 9643 21166
imp 21167 89
imp 21168 89
all 21169
imp 21170 89
spec 21169 5 3289
imp 1150 14169
imp 1816 14075
all 21174
imp 5833 14101
all 21176
all 21177
spec 1161 127 3289
spec 21178 17 21179
spec 21175 5 21180
spec 21173 1 21181
mp 1132 21182 3289
mp 1157 21172 21183
intro 21184
mp 21171 3289 21185
intro 21186
gen 21187
mp 1134 3289 21188
intro 21189
dne 21190
mp 21161 3289 21191
intro 21192
gen 21193
mp 1137 16181 21194
intro 21195
dne 21196
mp 1170 3289 21197
intro 21198
imp 206 1588
* 5 0
+ 21201 1
= 21202 17
imp 21203 89
imp 349 21204
imp 21205 89
imp 21206 89
all 21207
imp 21208 89
imp 361 21209
imp 21210 89
imp 21200 21211
imp 21212 89
spec 1168 0 3289
mp 21200 3289 17835
mp 21210 21215 16239
intro 21216
mp 21213 21214 21217
intro 21218
mp 1170 3289 21219
intro 21220
mp 207 21199 21221
intro 21222
dne 21223
gen 21224
gen 21225
mp 1172 21160 21226
intro 21227
mp 943 3289 16279
spec 1151 1 3289
mp 1132 21230 3289
intro 21231
intro 21232
mp 1154 21229 21233
intro 21234
intro 21235
gen 21236
gen 21237
gen 21238
gen 21239
mp 1162 21228 21240
intro 21241
spec 451 1 3289
mp 361 21243 3289
imp 1837 89
all 21245
imp 21246 89
imp 1902 89
all 21248
imp 21249 89
subst 1037 5 208 3289 10434
= 7 183
imp 21252 89
all 21253
imp 21254 89
+ 17322 5
= 21256 142
imp 21257 89
all 21258
imp 21259 89
imp 21260 89
imp 21255 21261
imp 21262 89
imp 21263 89
all 21264
spec 429 1 3289
spec 428 17 21266
+ 8385 1
= 21268 285
imp 21269 89
imp 13640 21270
imp 21271 89
imp 21272 89
all 21273
imp 21274 89
imp 21275 89
all 21276
imp 21277 89
= 7 667
imp 21279 89
all 21280
imp 21281 89
+ 672 1
= 21283 621
imp 21284 89
imp 21282 21285
imp 21286 89
imp 21287 89
all 21288
imp 21289 89
imp 21290 89
all 21291
imp 21292 89
spec 21291 1 3289
imp 690 21258
imp 21295 89
spec 21273 5 3289
mp 690 3289 3289
mp 21257 21298 3289
intro 21299
mp 21296 21297 21300
intro 21301
mp 21275 21294 21302
intro 21303
mp 21293 3289 21304
intro 21305
gen 21306
mp 21259 3289 21307
intro 21308
dne 21309
intro 21310
mp 21260 3289 3289
intro 21312
intro 21313
mp 21262 3289 21314
intro 21315
dne 21316
mp 21260 21311 21317
intro 21318
mp 21255 3289 3289
intro 21320
intro 21321
mp 21262 3289 21322
intro 21323
dne 21324
mp 21255 21319 21325
intro 21326
mp 21263 21327 3289
mp 21278 3289 21328
intro 21329
gen 21330
mp 21265 21267 21331
intro 21332
dne 21333
subst 21250 208 5 21251 21334
mp 21247 3289 21335
intro 21336
gen 21337
mp 211 21244 21338
intro 21339
dne 21340
intro 21341
gen 21342
gen 21343
mp 1141 21242 21344
intro 21345
imp 1251 89
all 21347
imp 21348 89
imp 1125 21349
all 21350
imp 1215 89
all 21352
imp 21353 89
ind 1125
spec 21352 51 3289
spec 320 1 3289
mp 320 21356 21357
intro 21358
mp 21354 21355 21359
imp 17051 89
all 21361
imp 21362 89
spec 21361 1539 3289
s 9186
+ 21365 1
= 21366 17026
imp 21367 89
all 21368
imp 21369 89
+ 17031 9186
= 17 21371
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
imp 21370 21376
imp 21377 89
imp 21378 89
imp 17023 21379
imp 21380 89
imp 21381 89
imp 265 21382
imp 21383 89
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
all 21388
imp 21389 89
imp 1080 21390
s 14951
+ 21392 1
= 21393 906
imp 21394 89
all 21395
imp 21396 89
+ 911 14951
= 17 21398
imp 21399 89
all 21400
imp 21401 89
imp 21402 89
imp 21397 21403
imp 21404 89
imp 21405 89
imp 17062 21406
imp 21407 89
imp 21408 89
imp 265 21409
imp 21410 89
imp 21411 89
all 21412
imp 21413 89
imp 21414 89
all 21415
imp 21416 89
imp 1307 21417
all 21418
spec 934 17 3289
spec 21419 5 21420
spec 21391 1 21421
mp 892 21422 3289
mp 931 21364 21423
intro 21424
mp 21363 3289 21425
intro 21426
gen 21427
mp 1124 3289 21428
intro 21429
dne 21430
intro 21431
gen 21432
mp 21351 21360 21433
gen 21434
mp 1127 21346 21435
intro 21436
imp 1036 9950
imp 397 21438
all 21439
imp 21440 89
imp 12222 21441
imp 21442 89
imp 21443 89
= 25 51
imp 21445 89
all 21446
imp 21447 89
imp 21448 1588
imp 16906 995
imp 21450 89
imp 21451 89
all 21452
imp 21453 89
imp 1005 1734
imp 1034 21455
imp 21456 89
imp 21454 21457
imp 21458 89
imp 21459 89
imp 17698 21460
imp 21461 89
imp 21462 89
imp 21449 21463
imp 21464 89
imp 21465 89
all 21466
imp 21467 89
imp 21443 21468
imp 21444 1588
imp 21470 89
imp 21469 21471
imp 21472 89
spec 1118 0 3289
mp 21443 3289 3289
intro 21475
dne 21476
intro 21477
mp 21469 3289 21478
mp 21470 21479 17835
intro 21480
mp 21473 21474 21481
intro 21482
mp 1120 3289 21483
intro 21484
imp 1111 89
all 21486
spec 1029 1 3289
spec 1028 5 21488
imp 1752 17647
imp 1786 206
imp 21491 89
imp 21490 21492
imp 21493 89
imp 21494 89
all 21495
imp 21496 89
spec 21495 1 3289
mp 1112 3289 16303
mp 1043 3289 3289
intro 21500
dne 21501
intro 21502
mp 1114 21499 21503
intro 21504
mp 1117 21498 21505
intro 21506
mp 21497 3289 21507
intro 21508
gen 21509
mp 21487 21489 21510
intro 21511
dne 21512
mp 1120 3289 21513
intro 21514
mp 21444 21485 21515
intro 21516
dne 21517
gen 21518
gen 21519
mp 1122 21437 21520
intro 21521
imp 17669 89
all 21523
imp 21524 89
spec 1029 5 3289
spec 21525 1 21526
imp 1441 1082
imp 21528 89
imp 21529 89
all 21530
imp 21531 89
imp 21532 17741
imp 21533 89
imp 21534 89
imp 1050 21535
imp 21536 89
imp 21537 89
imp 17650 21538
imp 21539 89
imp 21540 89
all 21541
imp 21542 89
imp 21543 89
all 21544
imp 21545 89
imp 1926 89
all 21547
imp 21548 89
imp 1538 1082
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
imp 21554 17741
imp 21555 89
imp 21556 89
imp 1511 21557
imp 21558 89
imp 21559 89
imp 1510 21560
imp 21561 89
imp 21562 89
all 21563
imp 21564 89
spec 21547 5 3289
spec 21563 1 3289
mp 1022 21567 3289
intro 21568
mp 21565 21566 21569
intro 21570
mp 21549 3289 21571
intro 21572
gen 21573
mp 1024 3289 21574
intro 21575
dne 21576
mp 21546 3289 21577
intro 21578
gen 21579
mp 1027 21527 21580
intro 21581
dne 21582
gen 21583
gen 21584
mp 1030 21522 21585
intro 21586
imp 349 21525
all 21588
all 21589
= 7 6
imp 21591 89
all 21592
imp 21593 89
imp 21255 21525
imp 1701 995
imp 21596 89
imp 21597 89
all 21598
imp 21599 89
imp 1005 1713
imp 1667 21601
imp 21602 89
imp 21600 21603
imp 21604 89
imp 21605 89
imp 943 21606
imp 21607 89
imp 21608 89
imp 1686 21609
imp 21610 89
imp 21611 89
all 21612
imp 21613 89
imp 21614 89
all 21615
imp 21616 89
imp 349 21617
all 21618
spec 21619 208 3289
spec 21595 1 21620
spec 107 208 3289
mp 21594 21621 21622
gen 21623
intro 21624
all 21595
imp 21589 21626
all 21627
= 7 0
imp 21629 89
all 21630
imp 21631 89
imp 21632 1028
all 21633
ind 21589
spec 196 1 3289
imp 112 201
imp 269 21637
spec 13659 0 13660
spec 21638 1 21639
mp 21632 21640 3289
mp 112 21641 16175
mp 195 21636 21642
intro 21643
dne 21644
intro 21645
gen 21646
mp 21634 21635 21647
imp 1047 89
imp 940 1588
imp 16607 7800
imp 21651 89
imp 21652 89
all 21653
imp 21654 89
imp 2492 1011
imp 1004 21656
imp 21657 89
imp 21655 21658
imp 21659 89
imp 21660 89
imp 21650 21661
imp 21662 89
imp 21663 89
imp 17697 21664
imp 21665 89
imp 21666 89
all 21667
imp 21668 89
spec 21523 0 3289
imp 1047 1588
= 64 5
imp 21672 89
imp 16917 21673
imp 21674 89
imp 21675 89
all 21676
imp 21677 89
imp 207 1097
imp 1091 21679
imp 21680 89
imp 21678 21681
imp 21682 89
imp 21683 89
imp 21200 21684
imp 21685 89
imp 21686 89
imp 21671 21687
imp 21688 89
spec 21667 1 3289
mp 21671 3289 17835
imp 16895 309
imp 21692 89
imp 21693 89
imp 265 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
all 21700
imp 21701 89
imp 56 89
imp 21702 21703
imp 21704 89
spec 21676 51 3289
spec 320 17 3289
mp 21702 3289 21707
mp 56 21708 16682
intro 21709
mp 21705 21706 21710
intro 21711
mp 21678 3289 21712
mp 21680 21713 16304
intro 21714
mp 21683 21215 21715
intro 21716
mp 21686 21691 21717
intro 21718
mp 21689 21690 21719
intro 21720
mp 21669 21670 21721
intro 21722
mp 21525 3289 21723
intro 21724
imp 1701 1082
imp 21726 89
imp 21727 89
all 21728
imp 21729 89
imp 1092 1713
imp 1667 21731
imp 21732 89
imp 21730 21733
imp 21734 89
imp 21735 89
imp 1050 21736
imp 21737 89
imp 21738 89
imp 1686 21739
imp 21740 89
imp 21741 89
all 21742
imp 21743 89
imp 21744 89
all 21745
imp 21746 89
imp 2549 995
imp 21748 89
imp 21749 89
all 21750
imp 21751 89
imp 1005 2399
imp 2302 21753
imp 21754 89
imp 21752 21755
imp 21756 89
imp 21757 89
imp 943 21758
imp 21759 89
imp 21760 89
imp 2535 21761
imp 21762 89
imp 21763 89
all 21764
imp 21765 89
imp 21766 89
all 21767
imp 21768 89
imp 532 21769
spec 21770 1 3289
+ 252 1
= 21772 17
imp 21773 89
all 21774
imp 21775 89
= 7 252
imp 21777 89
all 21778
imp 21779 89
= 184 20625
imp 21781 89
all 21782
imp 21783 89
+ 20625 1
= 21785 5
imp 21786 89
all 21787
imp 21788 89
imp 21789 201
imp 21784 21790
s 55
spec 13659 21792 13660
spec 21791 5 21793
= 208 21792
= 6 1
imp 21796 201
spec 125 208 3289
spec 21797 21792 21798
= 1 252
= 252 1
+ 1 51
spec 15 1 3289
spec 14 51 21803
+ 5 51
= 1 21805
= 21805 1
s 16863
s 14813
= 21809 208
add0 1
law 21811
refl 21808
law 21813
subst 21810 16863 1 21812 21814
addS 1 0
law 21816
subst 21807 21808 208 21815 21817
refl 21802
law 21819
subst 21806 21802 208 21818 21820
= 252 208
refl 21792
law 21823
subst 21822 55 1 16682 21824
subst 21801 208 21802 21821 21825
subst 21801 21802 328 21804 21826
subst 21800 21792 328 21827 21824
subst 21796 21802 328 21804 21821
subst 21796 328 21792 21828 21829
mp 21795 21799 21830
mp 21780 21794 21831
= 1812 17
imp 21833 89
all 21834
imp 21835 89
= 21772 1811
imp 21837 89
all 21838
imp 21839 89
= 21785 8059
imp 21841 89
all 21842
imp 21843 89
= 14064 5
imp 21845 89
all 21846
imp 21847 89
imp 21848 21789
imp 21844 21849
+ 21058 1
= 21851 17
imp 21852 89
all 21853
imp 21854 89
= 21851 5
imp 21856 89
all 21857
imp 21858 89
imp 123 21859
imp 21855 21860
all 21861
spec 140 21792 3289
spec 21862 370 21863
spec 21850 5 21864
= 21785 2033
imp 21866 89
all 21867
imp 21868 89
imp 123 21869
imp 332 21870
imp 1410 21871
= 21785 4022
imp 21873 89
all 21874
imp 21875 89
imp 123 21876
imp 332 21877
imp 1667 21878
all 21879
= 21785 163
imp 21881 89
all 21882
imp 21883 89
imp 123 21884
imp 332 21885
imp 1091 21886
all 21887
all 21888
spec 344 51 3289
spec 21889 127 21890
spec 21880 1 21891
spec 21872 1 21892
imp 939 89
imp 15865 89
imp 21895 1810
spec 351 127 3289
spec 21896 51 21897
mp 21894 21898 3289
mp 1004 21893 21899
subst 9949 0 1 16235 10049
subst 1817 370 0 21901 13379
mp 940 3289 21902
intro 21903
mp 206 21904 16177
intro 21905
mp 7903 16176 21906
mp 361 21900 21907
spec 107 1 3289
mp 107 21908 21909
mp 21840 21865 21910
imp 15671 21848
spec 125 370 3289
spec 21912 5 21913
mp 1093 21914 3289
mp 21836 21911 21915
mp 21776 21832 21916
mp 349 21771 21917
imp 2565 89
all 21919
imp 21920 89
imp 10817 89
all 21922
imp 21923 89
imp 10919 89
all 21925
imp 21926 89
= 412 0
imp 3038 21928
imp 1866 21928
imp 18814 3056
all 21931
all 21932
imp 21933 20409
imp 21934 89
imp 21935 89
imp 265 21936
imp 21937 89
imp 21938 89
all 21939
imp 21940 89
imp 21941 89
all 21942
imp 21943 89
imp 21944 1869
imp 21945 89
imp 21946 89
all 21947
imp 21948 89
imp 21949 10806
imp 21950 89
imp 21951 89
imp 21930 21952
imp 21953 89
imp 21954 89
imp 21929 21955
imp 21956 89
imp 21957 89
all 21958
imp 21959 89
spec 21925 183 3289
= 183 0
imp 2318 21962
imp 1624 21962
imp 18769 2336
all 21965
all 21966
imp 21967 20321
imp 21968 89
imp 21969 89
imp 265 21970
imp 21971 89
imp 21972 89
all 21973
imp 21974 89
imp 21975 89
all 21976
imp 21977 89
= 1539 285
imp 21979 89
imp 21978 21980
imp 21981 89
imp 21982 89
all 21983
imp 21984 89
imp 1668 2363
imp 2302 21986
imp 21987 89
imp 21985 21988
imp 21989 89
imp 21990 89
imp 21964 21991
imp 21992 89
imp 21993 89
imp 21963 21994
imp 21995 89
spec 21958 5 3289
mp 2318 3289 3289
intro 21998
dne 21999
intro 22000
mp 21963 3289 22001
mp 1624 3289 3289
intro 22003
dne 22004
intro 22005
mp 21964 3289 22006
imp 17020 1642
all 22008
all 22009
= 20117 17026
imp 22011 89
all 22012
imp 22013 89
+ 17031 15377
= 17 22015
imp 22016 89
all 22017
imp 22018 89
imp 22019 89
imp 22014 22020
imp 22021 89
imp 22022 89
imp 22010 22023
imp 22024 89
imp 22025 89
imp 265 22026
imp 22027 89
imp 22028 89
all 22029
imp 22030 89
imp 22031 89
all 22032
imp 22033 89
* 9234 5
= 22035 142
imp 22036 89
imp 22034 22037
imp 22038 89
spec 21983 9234 3289
= 18985 18777
imp 22041 89
all 22042
imp 22043 89
+ 18782 18983
= 17 22045
imp 22046 89
all 22047
imp 22048 89
imp 22049 89
imp 22044 22050
imp 22051 89
imp 22052 89
imp 21967 22053
imp 22054 89
imp 22055 89
imp 265 22056
imp 22057 89
imp 22058 89
all 22059
imp 22060 89
imp 22061 89
all 22062
imp 22063 89
imp 2389 22064
spec 19042 17 19043
spec 22065 1 22066
mp 1701 22067 3289
mp 22034 3289 22068
* 862 17
= 22070 1
* 621 64
* 628 9195
= 22073 1
= 22073 2358
refl 22072
law 22076
subst 22075 64 127 3289 22077
subst 22074 8083 142 3289 22078
* 1 1173
= 1 22073
* 1 4022
* 5 15040
= 22083 59
refl 22082
law 22085
subst 22084 4022 1173 15043 22086
spec 14917 5 14918
* 1669 5
* 9260 17
= 22090 1539
refl 22089
law 22092
subst 22091 1669 9234 14923 22093
= 1 22090
spec 9263 5 14933
subst 22095 22089 22072 22096 22093
subst 22074 22089 22035 22094 22097
subst 22074 22035 22082 22088 22098
subst 22074 22082 22080 22087 22099
subst 22081 22072 22080 22100 22077
subst 22071 22082 22080 22087 22088
subst 22071 22080 22072 22101 22102
subst 22071 22072 142 22079 22103
mp 22036 22069 22104
intro 22105
mp 22039 22040 22106
intro 22107
mp 21985 3289 22108
mp 2302 3289 3289
= 2358 0
subst 1858 127 0 3289 10263
mul0 621
law 22113
subst 22111 0 127 22112 22114
= 1 19340
refl 8083
law 22117
subst 22116 8083 142 3289 22118
subst 17298 8083 0 22115 22119
mp 1624 3289 22120
intro 22121
mp 1092 22110 22122
intro 22123
intro 22124
mp 21987 22109 22125
intro 22126
mp 21990 22007 22127
intro 22128
mp 21993 22002 22129
intro 22130
mp 21996 21997 22131
intro 22132
mp 21960 21961 22133
intro 22134
intro 22135
mp 994 3289 3289
intro 22137
intro 22138
mp 21596 3289 22139
intro 22140
dne 22141
mp 994 22136 22142
intro 22143
mp 1701 3289 3289
intro 22145
intro 22146
mp 21596 3289 22147
intro 22148
dne 22149
mp 1701 22144 22150
intro 22151
mp 21597 22152 3289
mp 21927 3289 22153
intro 22154
gen 22155
mp 21599 3289 22156
intro 22157
dne 22158
intro 22159
mp 21602 3289 3289
intro 22161
intro 22162
mp 21604 3289 22163
intro 22164
dne 22165
mp 21602 22160 22166
intro 22167
mp 21600 3289 3289
intro 22169
intro 22170
mp 21604 3289 22171
intro 22172
dne 22173
mp 21600 22168 22174
intro 22175
mp 21605 3289 3289
intro 22177
intro 22178
mp 21607 3289 22179
intro 22180
dne 22181
mp 21605 22176 22182
intro 22183
mp 21607 3289 17213
intro 22185
dne 22186
mp 943 22184 22187
intro 22188
mp 21608 3289 3289
intro 22190
intro 22191
mp 21610 3289 22192
intro 22193
dne 22194
mp 21608 22189 22195
intro 22196
mp 1686 3289 3289
intro 22198
intro 22199
mp 21610 3289 22200
intro 22201
dne 22202
mp 1686 22197 22203
intro 22204
mp 21611 22205 3289
mp 21924 3289 22206
intro 22207
gen 22208
mp 21613 3289 22209
intro 22210
dne 22211
mp 21921 3289 22212
intro 22213
gen 22214
mp 21616 21918 22215
intro 22216
dne 22217
mp 21747 3289 22218
intro 22219
gen 22220
mp 1095 3289 22221
intro 22222
dne 22223
mp 21525 3289 22224
intro 22225
mp 1097 21725 22226
intro 22227
dne 22228
mp 21525 3289 22229
intro 22230
mp 206 3289 3289
intro 22232
dne 22233
intro 22234
intro 22235
mp 21680 21713 22236
intro 22237
mp 21683 21215 22238
intro 22239
mp 21686 21691 22240
intro 22241
mp 21689 21690 22242
intro 22243
mp 21669 21670 22244
intro 22245
mp 21525 3289 22246
intro 22247
mp 207 22231 22248
intro 22249
dne 22250
mp 21525 3289 22251
intro 22252
imp 739 12222
imp 1004 22254
spec 12227 17 12228
spec 22255 51 22256
mp 1091 22257 3289
mp 1047 22258 3289
mp 12213 12214 22259
intro 22260
dne 22261
intro 22262
intro 22263
mp 21680 21713 22264
intro 22265
mp 21683 21215 22266
intro 22267
mp 21686 21691 22268
intro 22269
mp 21689 21690 22270
intro 22271
mp 21669 21670 22272
intro 22273
mp 21525 3289 22274
intro 22275
mp 21649 22253 22276
intro 22277
dne 22278
intro 22279
imp 1145 21769
spec 22281 1 3289
imp 136 201
imp 844 22283
spec 13659 5 13660
spec 22284 17 22285
mp 349 22286 3289
= 769 6
imp 22288 89
all 22289
imp 22290 89
imp 22291 136
spec 247 5 3289
spec 22292 17 22293
mp 690 22294 3289
mp 488 22287 22295
mp 532 22282 22296
intro 22297
gen 22298
mp 21619 22280 22299
intro 22300
gen 22301
intro 22302
gen 22303
mp 21628 21648 22304
mp 21590 21625 22305
gen 22306
mp 1030 21587 22307
intro 22308
s 13185
+ 22310 1
= 22311 17026
imp 22312 89
all 22313
imp 22314 89
+ 17031 13185
= 17 22316
imp 22317 89
all 22318
imp 22319 89
imp 22320 89
imp 22315 22321
imp 22322 89
imp 22323 89
imp 17023 22324
imp 22325 89
imp 22326 89
imp 265 22327
imp 22328 89
imp 22329 89
all 22330
imp 22331 89
imp 22332 89
all 22333
imp 22334 89
s 13282
+ 22336 1
= 22337 18777
imp 22338 89
all 22339
imp 22340 89
+ 18782 13282
= 17 22342
imp 22343 89
all 22344
imp 22345 89
imp 22346 89
imp 22341 22347
imp 22348 89
imp 22349 89
imp 20308 22350
imp 22351 89
imp 22352 89
imp 265 22353
imp 22354 89
imp 22355 89
all 22356
imp 22357 89
imp 22358 89
all 22359
imp 22360 89
= 7 490
imp 22362 89
all 22363
imp 22364 89
* 1 490
+ 22366 5
= 621 22367
imp 22368 89
all 22369
imp 22370 89
imp 22371 89
imp 22365 22372
imp 22373 89
imp 22374 284
imp 18769 22375
all 22376
all 22377
imp 22378 89
imp 22349 22379
imp 22380 89
imp 22381 89
all 22382
imp 22383 89
imp 22384 89
all 22385
imp 637 284
imp 18814 22387
all 22388
all 22389
imp 22390 89
imp 20408 22391
imp 22392 89
imp 22393 89
all 22394
imp 22395 89
imp 22396 89
all 22397
imp 22398 89
= 827 796
imp 22400 89
all 22401
imp 22402 89
imp 22403 89
imp 793 22404
imp 22405 89
imp 22406 284
imp 787 22407
all 22408
all 22409
imp 22410 89
imp 783 22411
imp 22412 89
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
all 22419
all 22420
spec 819 5 3289
spec 22421 1 22422
spec 817 412 22423
spec 22399 2219 22424
* 621 794
s 22426
+ 22427 1
= 22428 18823
imp 22429 89
all 22430
imp 22431 89
+ 18828 22426
= 17 22433
imp 22434 89
all 22435
imp 22436 89
imp 22437 89
imp 22432 22438
imp 22439 89
imp 22440 89
imp 20396 22441
imp 22442 89
imp 22443 89
imp 265 22444
imp 22445 89
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
all 22450
imp 22451 89
imp 18859 1642
all 22453
all 22454
* 628 827
s 22456
+ 22457 1
= 22458 18865
imp 22459 89
all 22460
imp 22461 89
+ 18870 22456
= 17 22463
imp 22464 89
all 22465
imp 22466 89
imp 22467 89
imp 22462 22468
imp 22469 89
imp 22470 89
imp 22455 22471
imp 22472 89
imp 22473 89
imp 265 22474
imp 22475 89
imp 22476 89
all 22477
imp 22478 89
imp 22479 89
all 22480
imp 22481 89
= 127 258
imp 22483 89
all 22484
imp 22485 89
imp 22486 89
imp 256 22487
imp 22488 89
= 285 1419
imp 22490 89
all 22491
imp 22492 89
imp 22493 89
imp 1418 22494
imp 22495 89
imp 20562 22496
imp 18814 22497
all 22498
all 22499
= 127 22433
imp 22501 89
all 22502
imp 22503 89
imp 22504 89
imp 22432 22505
imp 22506 89
imp 22507 89
imp 22500 22508
imp 22509 89
imp 22510 89
imp 22489 22511
imp 22512 89
imp 22513 89
all 22514
imp 22515 89
spec 22480 5 3289
spec 22514 1 3289
= 250 21058
imp 22519 89
all 22520
imp 22521 89
+ 21063 51
= 142 22523
imp 22524 89
all 22525
imp 22526 89
imp 22527 89
imp 22522 22528
imp 22529 89
= 328 893
imp 22531 89
all 22532
imp 22533 89
= 328 1457
imp 22535 89
all 22536
imp 22537 89
* 51 142
s 22539
= 7 22540
imp 22541 89
all 22542
imp 22543 89
* 1 22540
+ 22545 5
= 285 22546
imp 22547 89
all 22548
imp 22549 89
imp 22550 89
imp 22544 22551
imp 22552 89
imp 22553 21054
imp 22538 22554
spec 22377 0 3289
spec 22555 51 22556
spec 356 285 3289
mp 22534 22557 22558
mp 22530 22559 3289
mp 265 3289 22560
= 5 628
imp 22562 89
* 289 285
s 22564
= 950 22565
imp 22566 89
all 22567
imp 22568 89
* 1 22565
+ 22570 948
= 621 22571
imp 22572 89
all 22573
imp 22574 89
imp 22575 89
imp 22569 22576
imp 22577 89
+ 289 1
= 22579 2895
imp 22580 89
all 22581
imp 22582 89
+ 20682 1
= 22584 3589
imp 22585 89
all 22586
imp 22587 89
* 20682 621
s 22589
= 7 22590
imp 22591 89
all 22592
imp 22593 89
* 1 22590
+ 22595 5
= 628 22596
imp 22597 89
all 22598
imp 22599 89
imp 22600 89
imp 22594 22601
imp 22602 89
* 20682 142
s 22604
= 7 22605
imp 22606 89
all 22607
imp 22608 89
* 1 22605
+ 22610 5
= 285 22611
imp 22612 89
all 22613
imp 22614 89
imp 22615 89
imp 22609 22616
imp 22617 89
imp 22603 22618
imp 22588 22619
imp 803 22374
imp 18859 22621
all 22622
spec 22623 6 3289
spec 22620 15271 22624
= 22584 6
imp 22626 89
all 22627
imp 22628 89
imp 13656 22629
spec 190 6 3289
spec 22630 628 22631
mp 1358 22632 3289
mp 22583 22625 22633
* 412 621
s 22635
= 7 22636
imp 22637 89
all 22638
imp 22639 89
* 1 22636
+ 22641 5
= 628 22642
imp 22643 89
all 22644
imp 22645 89
imp 22646 89
imp 22640 22647
imp 22648 89
= 1414 22590
imp 22650 89
all 22651
imp 22652 89
+ 22595 1412
= 628 22654
imp 22655 89
all 22656
imp 22657 89
imp 22658 89
imp 22653 22659
imp 22660 89
imp 22649 22661
imp 14323 22662
* 289 628
s 22664
= 1629 22665
imp 22666 89
all 22667
imp 22668 89
* 1 22665
+ 22670 1627
= 794 22671
imp 22672 89
all 22673
imp 22674 89
imp 22675 89
imp 22669 22676
imp 22677 89
imp 803 22678
imp 2890 22679
all 22680
spec 22681 5 3289
spec 22663 1 22682
mp 1358 22683 3289
all 22623
imp 18902 837
all 22686
all 22687
= 769 3589
imp 22689 89
all 22690
imp 22691 89
imp 728 22649
imp 22692 22693
imp 22688 22694
= 184 4087
imp 22696 89
all 22697
imp 22698 89
* 183 827
s 22700
= 7 22701
imp 22702 89
all 22703
imp 22704 89
* 1 22701
+ 22706 5
= 1411 22707
imp 22708 89
all 22709
imp 22710 89
imp 22711 89
imp 22705 22712
imp 22713 89
imp 22714 803
imp 22699 22715
all 22716
all 22717
imp 22374 803
imp 18859 22719
imp 22718 22720
all 22721
* 183 1411
s 22723
= 7 22724
imp 22725 89
all 22726
imp 22727 89
* 1 22724
+ 22729 5
= 1626 22730
imp 22731 89
all 22732
imp 22733 89
imp 22734 89
imp 22728 22735
imp 22736 89
imp 22737 836
imp 620 22738
all 22739
all 22740
imp 637 836
imp 844 22742
imp 22741 22743
all 22744
all 22745
* 183 1626
s 22747
= 7 22748
imp 22749 89
all 22750
imp 22751 89
* 1 22748
+ 22753 5
= 2320 22754
imp 22755 89
all 22756
imp 22757 89
imp 22758 89
imp 22752 22759
imp 22760 89
= 1411 630
imp 22762 89
all 22763
imp 22764 89
imp 22765 89
imp 627 22766
imp 22767 89
imp 22761 22768
imp 620 22769
all 22770
all 22771
= 794 747
imp 22773 89
all 22774
imp 22775 89
imp 22776 89
imp 745 22777
imp 22778 89
imp 22779 22714
imp 844 22780
imp 22772 22781
all 22782
all 22783
all 22784
* 183 2320
s 22786
= 7 22787
imp 22788 89
all 22789
imp 22790 89
* 1 22787
+ 22792 5
= 2676 22793
imp 22794 89
all 22795
imp 22796 89
imp 22797 89
imp 22791 22798
imp 22799 89
imp 22800 637
imp 620 22801
all 22802
all 22803
imp 851 22737
imp 844 22805
imp 22804 22806
all 22807
all 22808
all 22809
all 22810
= 2749 829
imp 22812 89
all 22813
imp 22814 89
imp 22815 89
imp 826 22816
imp 22817 89
imp 22818 637
imp 620 22819
all 22820
all 22821
= 2320 630
imp 22823 89
all 22824
imp 22825 89
imp 22826 89
imp 627 22827
imp 22828 89
imp 851 22829
imp 844 22830
imp 22822 22831
all 22832
all 22833
all 22834
all 22835
all 22836
spec 860 285 3289
spec 22837 142 22838
spec 22811 127 22839
spec 22785 17 22840
spec 22746 1457 22841
spec 22722 5 22842
spec 22695 1 22843
mp 22685 22844 3289
mp 18769 22845 3289
mp 284 22846 3289
mp 22374 22684 22847
mp 22578 22634 22848
intro 22849
= 25 794
imp 22851 89
all 22852
imp 22853 89
imp 1818 13656
imp 136 22855
spec 225 5 3289
spec 22856 628 22857
spec 22292 628 22293
mp 18769 22859 3289
mp 22854 22858 22860
mp 22563 22861 3289
mp 1358 22850 22862
mp 962 3289 22863
intro 22864
* 17 1411
s 22866
+ 22867 1
s 6
* 22869 142
s 22870
= 22868 22871
imp 22872 89
all 22873
imp 22874 89
* 1 22871
+ 22876 22866
= 285 22877
imp 22878 89
all 22879
imp 22880 89
imp 22881 89
imp 22875 22882
imp 22883 89
subst 1037 5 628 3289 10434
* 18906 142
s 22886
= 1414 22887
imp 22888 89
all 22889
imp 22890 89
* 1 22887
+ 22892 1412
= 285 22893
imp 22894 89
all 22895
imp 22896 89
imp 22897 89
imp 22891 22898
imp 22899 89
* 2895 127
s 22901
= 7 22902
imp 22903 89
all 22904
imp 22905 89
* 1 22902
+ 22907 5
= 142 22908
imp 22909 89
all 22910
imp 22911 89
imp 22912 89
imp 22906 22913
imp 22914 89
= 2894 22902
imp 22916 89
all 22917
imp 22918 89
+ 22907 628
= 142 22920
imp 22921 89
all 22922
imp 22923 89
imp 22924 89
imp 22919 22925
imp 22926 89
* 3589 142
s 22928
= 3988 22929
imp 22930 89
all 22931
imp 22932 89
* 1 22929
+ 22934 794
= 285 22935
imp 22936 89
all 22937
imp 22938 89
imp 22939 89
imp 22933 22940
imp 22941 89
= 7 22929
imp 22943 89
all 22944
imp 22945 89
+ 22934 5
= 285 22947
imp 22948 89
all 22949
imp 22950 89
imp 22951 89
imp 22946 22952
imp 22953 89
imp 22954 9947
imp 22942 22955
* 2769 285
s 22957
= 184 22958
imp 22959 89
all 22960
imp 22961 89
* 1 22958
+ 22963 17
= 621 22964
imp 22965 89
all 22966
imp 22967 89
imp 22968 89
imp 22962 22969
imp 22970 89
= 7 22958
imp 22972 89
all 22973
imp 22974 89
+ 22963 5
= 621 22976
imp 22977 89
all 22978
imp 22979 89
imp 22980 89
imp 22975 22981
imp 22982 89
imp 22983 119
imp 22971 22984
all 22985
= 184 22636
imp 22987 89
all 22988
imp 22989 89
+ 22641 17
= 628 22991
imp 22992 89
all 22993
imp 22994 89
imp 22995 89
imp 22990 22996
imp 22997 89
imp 22649 119
imp 22998 22999
all 23000
all 23001
= 794 571
imp 23003 89
all 23004
imp 23005 89
imp 23006 89
imp 569 23007
imp 23008 89
= 794 721
imp 23010 89
all 23011
imp 23012 89
imp 23013 89
imp 720 23014
imp 23015 89
imp 23016 119
imp 23009 23017
all 23018
all 23019
all 23020
spec 734 127 3289
spec 23021 17 23022
spec 23002 628 23023
spec 22986 621 23024
spec 22956 1 23025
* 2895 285
s 23027
= 2894 23028
imp 23029 89
all 23030
imp 23031 89
* 1 23028
+ 23033 628
= 621 23034
imp 23035 89
all 23036
imp 23037 89
imp 23038 89
imp 23032 23039
imp 23040 89
= 3988 2895
imp 23042 89
all 23043
imp 23044 89
= 5377 3589
imp 23046 89
all 23047
imp 23048 89
* 3589 621
s 23050
= 7 23051
imp 23052 89
all 23053
imp 23054 89
* 1 23051
+ 23056 5
= 628 23057
imp 23058 89
all 23059
imp 23060 89
imp 23061 89
imp 23055 23062
imp 23063 89
imp 23064 22954
imp 23049 23065
spec 22623 628 3289
spec 23066 621 23067
spec 107 1457 3289
mp 23045 23068 23069
mp 23041 23070 3289
mp 22927 23026 23071
= 184 534
imp 23073 89
all 23074
imp 23075 89
* 1 534
+ 23077 17
= 285 23078
imp 23079 89
all 23080
imp 23081 89
imp 23082 89
imp 23076 23083
imp 23084 89
subst 23085 5 628 3289 3289
mp 22915 23072 23086
subst 22900 621 1 23087 3289
subst 22884 628 5 22885 23088
mp 962 3289 23089
intro 23090
mp 22563 22865 23091
intro 23092
dne 23093
intro 23094
intro 23095
gen 23096
gen 23097
mp 20308 3289 23098
mp 22349 23099 3289
intro 23100
mp 22352 22561 23101
intro 23102
mp 22355 22518 23103
intro 23104
mp 22516 22517 23105
intro 23106
intro 23107
mp 22378 3289 3289
intro 23109
intro 23110
mp 22380 3289 23111
intro 23112
dne 23113
mp 22378 23108 23114
intro 23115
mp 22349 3289 3289
intro 23117
intro 23118
mp 22380 3289 23119
intro 23120
dne 23121
mp 22349 23116 23122
intro 23123
mp 22381 23124 3289
mp 22482 3289 23125
intro 23126
gen 23127
mp 22383 3289 23128
intro 23129
dne 23130
mp 22452 3289 23131
intro 23132
gen 23133
mp 22386 22425 23134
intro 23135
dne 23136
intro 23137
mp 783 3289 3289
intro 23139
intro 23140
mp 882 3289 23141
intro 23142
dne 23143
mp 783 23138 23144
intro 23145
mp 880 3289 3289
intro 23147
intro 23148
mp 882 3289 23149
intro 23150
dne 23151
mp 880 23146 23152
intro 23153
mp 883 3289 3289
intro 23155
intro 23156
mp 885 3289 23157
intro 23158
dne 23159
mp 883 23154 23160
intro 23161
mp 885 3289 20968
intro 23163
dne 23164
mp 265 23162 23165
intro 23166
mp 886 23167 3289
mp 22361 3289 23168
intro 23169
gen 23170
mp 888 3289 23171
intro 23172
dne 23173
mp 22335 3289 23174
intro 23175
gen 23176
mp 891 3289 23177
intro 23178
dne 23179
intro 23180
gen 23181
gen 23182
gen 23183
mp 935 22309 23184
intro 23185
* 412 628
s 23187
= 7 23188
imp 23189 89
all 23190
imp 23191 89
* 1 23188
+ 23193 5
= 794 23194
imp 23195 89
all 23196
imp 23197 89
imp 23198 89
imp 23192 23199
imp 23200 89
imp 23201 89
all 23202
imp 836 89
all 23204
imp 23205 89
= 1411 277
imp 23207 89
all 23208
imp 23209 89
imp 23210 89
imp 275 23211
imp 23212 89
imp 23213 89
all 23214
imp 23215 89
all 23216
spec 449 621 3289
spec 23217 285 23218
spec 23206 5 23219
= 184 23188
imp 23221 89
all 23222
imp 23223 89
+ 23193 17
= 794 23225
imp 23226 89
all 23227
imp 23228 89
imp 23229 89
imp 23224 23230
imp 23231 89
* 322 794
s 23233
= 7 23234
imp 23235 89
all 23236
imp 23237 89
* 1 23234
+ 23239 5
= 827 23240
imp 23241 89
all 23242
imp 23243 89
imp 23244 89
imp 23238 23245
imp 23246 89
* 322 621
s 23248
= 184 23249
imp 23250 89
all 23251
imp 23252 89
* 1 23249
+ 23254 17
= 628 23255
imp 23256 89
all 23257
imp 23258 89
imp 23259 89
imp 23253 23260
imp 23261 89
= 7 23249
imp 23263 89
all 23264
imp 23265 89
+ 23254 5
= 628 23267
imp 23268 89
all 23269
imp 23270 89
imp 23271 89
imp 23266 23272
imp 23273 89
imp 23274 119
imp 23262 23275
* 667 628
s 23277
= 184 23278
imp 23279 89
all 23280
imp 23281 89
* 1 23278
+ 23283 17
= 794 23284
imp 23285 89
all 23286
imp 23287 89
imp 23288 89
imp 23282 23289
imp 23290 89
= 7 23278
imp 23292 89
all 23293
imp 23294 89
+ 23283 5
= 794 23296
imp 23297 89
all 23298
imp 23299 89
imp 23300 89
imp 23295 23301
imp 23302 89
imp 23303 119
imp 23291 23304
all 23305
* 412 794
s 23307
= 184 23308
imp 23309 89
all 23310
imp 23311 89
* 1 23308
+ 23313 17
= 827 23314
imp 23315 89
all 23316
imp 23317 89
imp 23318 89
imp 23312 23319
imp 23320 89
= 7 23308
imp 23322 89
all 23323
imp 23324 89
+ 23313 5
= 827 23326
imp 23327 89
all 23328
imp 23329 89
imp 23330 89
imp 23325 23331
imp 23332 89
imp 23333 119
imp 23321 23334
all 23335
all 23336
= 1411 571
imp 23338 89
all 23339
imp 23340 89
imp 23341 89
imp 569 23342
imp 23343 89
= 1411 721
imp 23345 89
all 23346
imp 23347 89
imp 23348 89
imp 720 23349
imp 23350 89
imp 23351 119
imp 23344 23352
all 23353
all 23354
all 23355
spec 734 285 3289
spec 23356 142 23357
spec 23337 17 23358
spec 23306 1 23359
spec 23276 5 23360
= 769 142
imp 23362 89
all 23363
imp 23364 89
= 323 285
imp 23366 89
all 23367
imp 23368 89
imp 23247 23274
imp 23369 23370
imp 787 22715
all 23372
spec 23373 17 3289
spec 23371 1 23374
mp 23365 23375 3289
mp 23201 23376 3289
mp 20681 23361 23377
mp 20856 23378 3289
subst 23247 1 5 23379 3289
mp 23232 3289 23380
intro 23381
gen 23382
mp 23203 23220 23383
intro 23384
dne 23385
intro 23386
intro 23387
intro 23388
gen 23389
gen 23390
gen 23391
gen 23392
gen 23393
gen 23394
gen 23395
mp 861 23186 23396
intro 23397
imp 477 397
imp 361 23399
all 23400
+ 285 17
+ 23402 1
= 23403 5
imp 23404 89
all 23405
imp 23406 89
imp 23407 89
imp 23401 23408
imp 23409 89
imp 23410 89
imp 361 23411
imp 23412 89
imp 23413 89
all 23414
+ 8377 1
= 23416 5
imp 23417 89
all 23418
imp 23419 89
imp 23420 89
imp 400 23421
imp 23422 89
imp 23423 89
imp 361 23424
imp 23425 89
imp 23426 89
all 23427
imp 23428 89
spec 410 128 3289
spec 23429 5 23430
imp 836 284
imp 947 23432
all 23433
all 23434
imp 23435 89
imp 1275 23436
imp 23437 89
imp 23438 89
all 23439
imp 23440 89
imp 23441 89
all 23442
imp 23443 89
imp 803 754
imp 787 23445
all 23446
all 23447
imp 23448 89
all 23449
imp 17887 397
imp 361 23451
all 23452
imp 836 754
imp 947 23454
all 23455
all 23456
imp 23457 89
all 23458
imp 23459 89
imp 17293 23460
imp 23453 23461
imp 361 23462
imp 22714 754
imp 620 23464
all 23465
all 23466
imp 23467 89
all 23468
imp 23469 89
imp 18002 23470
imp 400 23471
imp 361 23472
all 23473
= 1626 630
imp 23475 89
all 23476
imp 23477 89
imp 23478 89
imp 627 23479
imp 23480 89
imp 23481 754
imp 620 23482
all 23483
all 23484
imp 23485 89
all 23486
imp 23487 89
imp 20727 23488
imp 400 23489
imp 361 23490
all 23491
all 23492
spec 767 142 3289
spec 23493 127 23494
spec 23474 17 23495
spec 23463 1 23496
mp 361 23497 3289
mp 23401 23498 3289
= 1505 23402
imp 23500 89
all 23501
imp 23502 89
= 1618 8377
imp 23504 89
all 23505
imp 23506 89
imp 23420 17293
imp 23507 23508
imp 123 18002
imp 17966 23510
all 23511
spec 140 142 3289
spec 23512 15641 23513
spec 23509 1 23514
= 15641 15641
spec 23501 5 3289
refl 15641
law 23518
mp 23516 23517 23519
intro 23520
mp 23503 23515 23521
mp 23407 23522 3289
mp 15865 23499 23523
imp 22714 284
imp 1358 23525
all 23526
all 23527
imp 23528 89
imp 3518 23529
imp 23530 89
imp 23531 89
all 23532
imp 23533 89
imp 23534 89
all 23535
imp 23536 89
* 667 127
s 23538
= 323 23539
imp 23540 89
all 23541
imp 23542 89
* 1 23539
+ 23544 142
= 5 23545
imp 23546 89
all 23547
imp 23548 89
imp 23549 89
imp 23543 23550
imp 23551 89
= 142 22367
imp 23553 89
all 23554
imp 23555 89
imp 23556 89
imp 22365 23557
imp 23558 89
= 127 22367
imp 23560 89
all 23561
imp 23562 89
imp 23563 89
imp 22365 23564
imp 23565 89
imp 23559 23566
imp 947 23567
all 23568
all 23569
imp 23570 89
imp 23552 23571
imp 23572 89
imp 23573 89
all 23574
imp 17887 525
imp 361 23576
all 23577
imp 17297 606
imp 361 23579
all 23580
* 893 142
s 23582
= 184 23583
imp 23584 89
all 23585
imp 23586 89
* 1 23583
+ 23588 17
= 5 23589
imp 23590 89
all 23591
imp 23592 89
imp 23593 89
imp 23587 23594
imp 23595 89
= 285 630
imp 23597 89
all 23598
imp 23599 89
imp 23600 89
imp 627 23601
imp 23602 89
imp 23603 644
imp 1358 23604
all 23605
all 23606
imp 23607 89
imp 23596 23608
imp 23609 89
imp 23610 89
all 23611
imp 23612 89
imp 393 23613
imp 23581 23614
imp 602 23615
imp 393 481
imp 361 23617
all 23618
= 5 20849
imp 23620 89
all 23621
imp 23622 89
imp 23623 89
imp 20848 23624
imp 23625 89
= 621 796
imp 23627 89
all 23628
imp 23629 89
imp 23630 89
imp 793 23631
imp 23632 89
= 127 796
imp 23634 89
all 23635
imp 23636 89
imp 23637 89
imp 793 23638
imp 23639 89
imp 23633 23640
imp 620 23641
all 23642
all 23643
imp 23644 89
imp 23626 23645
imp 23646 89
imp 23647 89
all 23648
imp 23649 89
imp 477 23650
imp 23619 23651
imp 473 23652
all 23653
spec 660 1 3289
spec 659 5 23655
spec 23654 127 23656
spec 23616 17 23657
mp 332 23658 3289
mp 23578 23659 3289
= 23416 17
imp 23661 89
all 23662
imp 23663 89
= 128 8377
imp 23665 89
all 23666
imp 23667 89
+ 628 142
= 143 23669
imp 23670 89
all 23671
imp 23672 89
+ 23669 1
= 23674 5
imp 23675 89
all 23676
imp 23677 89
imp 23678 739
imp 23673 23679
imp 123 15865
imp 15794 23681
all 23682
spec 140 17 3289
spec 23683 23402 23684
spec 23680 5 23685
+ 17 285
= 23687 23402
spec 23666 285 3289
spec 15298 285 15299
mp 23688 23689 23690
intro 23691
mp 23668 23686 23692
mp 23664 23693 3289
mp 132 23660 23694
imp 22737 284
imp 1453 23696
all 23697
all 23698
imp 23699 89
imp 4053 23700
imp 23701 89
imp 23702 89
all 23703
imp 23704 89
imp 23705 89
all 23706
imp 23707 89
spec 23706 1 3289
imp 836 23566
imp 947 23710
all 23711
all 23712
imp 23713 89
imp 23552 23714
imp 23715 89
spec 23532 17 3289
mp 23552 3289 3289
= 285 22642
imp 23719 89
all 23720
imp 23721 89
imp 23722 89
imp 22640 23723
imp 23724 89
= 142 22642
imp 23726 89
all 23727
imp 23728 89
imp 23729 89
imp 22640 23730
imp 23731 89
imp 23725 23732
imp 14303 23733
= 285 796
imp 23735 89
all 23736
imp 23737 89
imp 23738 89
imp 793 23739
imp 23740 89
imp 23633 23741
imp 1453 23742
all 23743
spec 23744 5 3289
spec 23734 1 23745
mp 947 23746 3289
* 412 827
s 23748
= 7 23749
imp 23750 89
all 23751
imp 23752 89
* 1 23749
+ 23754 5
= 1411 23755
imp 23756 89
all 23757
imp 23758 89
imp 23759 89
imp 23753 23760
imp 23761 89
imp 23762 23725
imp 14303 23763
imp 22737 23633
imp 1453 23765
all 23766
spec 23767 5 3289
spec 23764 1 23768
mp 947 23769 3289
mp 836 23770 3289
mp 23559 23747 23771
intro 23772
intro 23773
gen 23774
gen 23775
mp 23713 23718 23776
intro 23777
mp 23716 23717 23778
intro 23779
mp 23534 23709 23780
intro 23781
intro 23782
mp 23570 3289 3289
intro 23784
intro 23785
mp 23572 3289 23786
intro 23787
dne 23788
mp 23570 23783 23789
intro 23790
intro 23718
intro 23792
mp 23572 3289 23793
intro 23794
dne 23795
mp 23552 23791 23796
intro 23797
mp 23573 23798 3289
mp 23708 3289 23799
intro 23800
gen 23801
mp 23575 23695 23802
intro 23803
dne 23804
mp 23537 3289 23805
intro 23806
gen 23807
mp 23450 23524 23808
intro 23809
dne 23810
intro 23811
mp 23407 3289 3289
intro 23813
intro 23814
mp 23409 3289 23815
intro 23816
dne 23817
mp 23407 23812 23818
intro 23819
mp 23401 3289 3289
intro 23821
intro 23822
mp 23409 3289 23823
intro 23824
dne 23825
mp 23401 23820 23826
intro 23827
mp 23410 3289 3289
intro 23829
intro 23830
mp 23412 3289 23831
intro 23832
dne 23833
mp 23410 23828 23834
intro 23835
mp 361 3289 3289
intro 23837
intro 23838
mp 23412 3289 23839
intro 23840
dne 23841
mp 361 23836 23842
intro 23843
mp 23413 23844 3289
mp 23444 3289 23845
intro 23846
gen 23847
mp 23415 23431 23848
intro 23849
dne 23850
gen 23851
gen 23852
gen 23853
gen 23854
mp 820 23398 23855
intro 23856
imp 803 23566
imp 2153 23858
all 23859
all 23860
imp 23861 89
all 23862
imp 23863 89
imp 393 23864
all 23865
spec 23865 5 3289
mp 13521 23867 13547
intro 23868
= 184 322
imp 23870 89
all 23871
imp 23872 89
imp 23873 23858
all 23874
all 23875
imp 23876 89
all 23877
imp 23878 89
imp 532 23879
imp 23865 23880
all 23881
= 2 17
imp 23883 89
all 23884
imp 23885 89
imp 269 755
all 23887
all 23888
imp 23889 89
all 23890
imp 23891 89
imp 23886 23892
ind 23865
= 0 277
imp 23895 89
all 23896
imp 23897 89
imp 23898 89
imp 275 23899
imp 23900 89
imp 22374 23901
imp 269 23902
all 23903
all 23904
spec 23890 0 3289
= 184 17
imp 23907 89
all 23908
imp 23909 89
spec 196 5 3289
= 769 0
imp 23912 89
all 23913
imp 23914 89
imp 112 13656
imp 23915 23916
spec 20736 0 20737
spec 23917 5 23918
mp 269 23919 3289
spec 112 5 3289
mp 23886 23920 23921
mp 23910 23911 23922
intro 23923
dne 23924
intro 23925
intro 23926
gen 23927
gen 23928
mp 23905 23906 23929
intro 23930
intro 23931
mp 23893 23894 23932
mp 393 3289 3289
= 184 667
imp 23935 89
all 23936
imp 23937 89
imp 836 644
imp 23938 23939
all 23940
all 23941
imp 23942 89
all 23943
imp 23944 89
imp 22649 89
all 23946
imp 803 89
all 23948
imp 23949 89
= 827 277
imp 23951 89
all 23952
imp 23953 89
imp 23954 89
imp 275 23955
imp 23956 89
imp 23957 89
all 23958
imp 23959 89
all 23960
spec 449 285 3289
spec 23961 142 23962
spec 23950 5 23963
imp 22714 23640
imp 897 23965
all 23966
all 23967
imp 23968 89
all 23969
imp 23970 89
* 322 285
s 23972
= 184 23973
imp 23974 89
all 23975
imp 23976 89
* 1 23973
+ 23978 17
= 5 23979
imp 23980 89
all 23981
imp 23982 89
imp 23983 89
imp 23977 23984
imp 23985 89
imp 23741 23640
imp 787 23987
all 23988
all 23989
imp 23990 89
imp 23986 23991
imp 23992 89
imp 23993 89
all 23994
imp 17887 2204
imp 361 23996
all 23997
* 667 621
s 23999
= 184 24000
imp 24001 89
all 24002
imp 24003 89
* 1 24000
+ 24005 17
= 5 24006
imp 24007 89
all 24008
imp 24009 89
imp 24010 89
imp 24004 24011
imp 24012 89
= 621 829
imp 24014 89
all 24015
imp 24016 89
imp 24017 89
imp 826 24018
imp 24019 89
= 127 829
imp 24021 89
all 24022
imp 24023 89
imp 24024 89
imp 826 24025
imp 24026 89
imp 24020 24027
imp 947 24028
all 24029
all 24030
imp 24031 89
imp 24013 24032
imp 24033 89
imp 24034 89
all 24035
imp 24036 89
imp 17887 24037
imp 23998 24038
imp 2926 24039
imp 393 2582
imp 361 24041
all 24042
= 5 23225
imp 24044 89
all 24045
imp 24046 89
imp 24047 89
imp 23224 24048
imp 24049 89
= 628 22707
imp 24051 89
all 24052
imp 24053 89
imp 24054 89
imp 22705 24055
imp 24056 89
= 127 22707
imp 24058 89
all 24059
imp 24060 89
imp 24061 89
imp 22705 24062
imp 24063 89
imp 24057 24064
imp 620 24065
all 24066
all 24067
imp 24068 89
imp 24050 24069
imp 24070 89
imp 24071 89
all 24072
imp 24073 89
imp 17297 24074
imp 24043 24075
imp 4017 24076
all 24077
= 794 630
imp 24079 89
all 24080
imp 24081 89
imp 24082 89
imp 627 24083
imp 24084 89
imp 24085 644
imp 620 24086
all 24087
all 24088
imp 24089 89
imp 616 24090
imp 24091 89
imp 24092 89
all 24093
imp 24094 89
imp 393 24095
imp 609 24096
imp 602 24097
all 24098
all 24099
spec 660 5 3289
spec 24100 127 24101
spec 24078 17 24102
spec 24040 1 24103
mp 473 24104 3289
= 8 628
imp 24106 89
all 24107
imp 24108 89
imp 24109 2204
imp 361 24110
spec 24111 1 3289
mp 361 24112 3289
= 143 621
imp 24114 89
all 24115
imp 24116 89
imp 15865 123
imp 13627 24118
spec 140 1 3289
spec 139 127 24120
spec 24119 285 24121
mp 477 24122 3289
mp 24117 24123 3289
mp 17297 24113 24124
intro 24125
intro 24126
gen 24127
mp 484 24105 24128
= 2314 142
imp 24130 89
all 24131
imp 24132 89
imp 20727 123
imp 22854 24134
spec 139 621 24120
spec 24135 127 24136
* 322 628
s 24138
= 7 24139
imp 24140 89
all 24141
imp 24142 89
* 1 24139
+ 24144 5
= 794 24145
imp 24146 89
all 24147
imp 24148 89
imp 24149 89
imp 24143 24150
imp 24151 89
= 8 794
imp 24153 89
all 24154
imp 24155 89
imp 24152 24156
= 8 827
imp 24158 89
all 24159
imp 24160 89
imp 836 24161
all 24162
= 8 1411
imp 24164 89
all 24165
imp 24166 89
imp 23213 24167
all 24168
all 24169
spec 665 621 3289
spec 24170 285 24171
spec 24163 17 24172
spec 24157 1 24173
mp 22649 24174 3289
mp 24109 24137 24175
mp 24133 24176 3289
mp 477 24129 24177
imp 22737 24027
imp 17020 24179
all 24180
all 24181
imp 24182 89
all 24183
imp 24184 89
spec 24183 1 3289
= 5 285
imp 24187 89
= 769 628
imp 24189 89
all 24190
imp 24191 89
= 621 23326
imp 24193 89
all 24194
imp 24195 89
imp 24196 89
imp 23325 24197
imp 24198 89
= 142 23326
imp 24200 89
all 24201
imp 24202 89
imp 24203 89
imp 23325 24204
imp 24205 89
imp 24199 24206
imp 24192 24207
= 285 22707
imp 24209 89
all 24210
imp 24211 89
imp 24212 89
imp 22705 24213
imp 24214 89
imp 24057 24215
imp 1358 24216
all 24217
spec 24218 5 3289
spec 24208 1 24219
mp 787 24220 3289
* 412 1411
s 24222
= 7 24223
imp 24224 89
all 24225
imp 24226 89
* 1 24223
+ 24228 5
= 1626 24229
imp 24230 89
all 24231
imp 24232 89
imp 24233 89
imp 24227 24234
imp 24235 89
imp 24236 24199
imp 24192 24237
imp 22761 24057
imp 1358 24239
all 24240
spec 24241 5 3289
spec 24238 1 24242
mp 787 24243 3289
mp 22714 24244 3289
mp 23741 24221 24245
intro 24246
spec 22856 285 22857
spec 22292 285 22293
mp 897 24249 3289
mp 13632 24248 24250
mp 24188 24251 3289
mp 787 24247 24252
mp 23640 3289 24253
intro 24254
* 6 794
s 24256
= 184 24257
imp 24258 89
all 24259
imp 24260 89
* 1 24257
+ 24262 17
= 142 24263
imp 24264 89
all 24265
imp 24266 89
imp 24267 89
imp 24261 24268
imp 24269 89
subst 1037 5 285 3289 10434
* 893 827
s 24272
= 7 24273
imp 24274 89
all 24275
imp 24276 89
* 1 24273
+ 24278 5
= 1411 24279
imp 24280 89
all 24281
imp 24282 89
imp 24283 89
imp 24277 24284
imp 24285 89
* 1457 794
s 24287
= 7 24288
imp 24289 89
all 24290
imp 24291 89
* 1 24288
+ 24293 5
= 142 24294
imp 24295 89
all 24296
imp 24297 89
imp 24298 89
imp 24292 24299
imp 24300 89
= 323 24273
imp 24302 89
all 24303
imp 24304 89
+ 24278 142
= 1411 24306
imp 24307 89
all 24308
imp 24309 89
imp 24310 89
imp 24305 24311
imp 24312 89
* 1457 1411
s 24314
= 3506 24315
imp 24316 89
all 24317
imp 24318 89
* 1 24315
+ 24320 285
= 1626 24321
imp 24322 89
all 24323
imp 24324 89
imp 24325 89
imp 24319 24326
imp 24327 89
= 7 24315
imp 24329 89
all 24330
imp 24331 89
+ 24320 5
= 1626 24333
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
imp 24332 24338
imp 24339 89
imp 24340 15886
imp 24328 24341
* 2895 1626
s 24343
= 184 24344
imp 24345 89
all 24346
imp 24347 89
* 1 24344
+ 24349 17
= 2320 24350
imp 24351 89
all 24352
imp 24353 89
imp 24354 89
imp 24348 24355
imp 24356 89
= 7 24344
imp 24358 89
all 24359
imp 24360 89
+ 24349 5
= 2320 24362
imp 24363 89
all 24364
imp 24365 89
imp 24366 89
imp 24361 24367
imp 24368 89
imp 24369 119
imp 24357 24370
all 24371
* 412 2320
s 24373
= 184 24374
imp 24375 89
all 24376
imp 24377 89
* 1 24374
+ 24379 17
= 2676 24380
imp 24381 89
all 24382
imp 24383 89
imp 24384 89
imp 24378 24385
imp 24386 89
= 7 24374
imp 24388 89
all 24389
imp 24390 89
+ 24379 5
= 2676 24392
imp 24393 89
all 24394
imp 24395 89
imp 24396 89
imp 24391 24397
imp 24398 89
imp 24399 119
imp 24387 24400
all 24401
all 24402
= 2749 571
imp 24404 89
all 24405
imp 24406 89
imp 24407 89
imp 569 24408
imp 24409 89
= 2749 721
imp 24411 89
all 24412
imp 24413 89
imp 24414 89
imp 720 24415
imp 24416 89
imp 24417 119
imp 24410 24418
all 24419
all 24420
all 24421
spec 734 827 3289
spec 24422 794 24423
spec 24403 285 24424
spec 24372 127 24425
spec 24342 1 24426
mp 24313 24427 3289
mp 24286 24428 3289
subst 24301 127 1 24429 3289
intro 24430
* 6 1411
s 24432
= 184 24433
imp 24434 89
all 24435
imp 24436 89
* 1 24433
+ 24438 17
= 1626 24439
imp 24440 89
all 24441
imp 24442 89
imp 24443 89
imp 24437 24444
imp 24445 89
refl 285
law 24447
subst 2583 285 5 24271 24448
subst 24446 5 285 24449 3289
mp 24286 24431 24450
subst 24270 285 5 24271 24451
mp 23640 3289 24452
intro 24453
mp 24188 24255 24454
intro 24455
dne 24456
intro 24457
intro 24458
gen 24459
gen 24460
mp 23968 24186 24461
intro 24462
intro 24463
mp 23990 3289 3289
intro 24465
intro 24466
mp 23992 3289 24467
intro 24468
dne 24469
mp 23990 24464 24470
intro 24471
mp 23986 3289 3289
intro 24473
intro 24474
mp 23992 3289 24475
intro 24476
dne 24477
mp 23986 24472 24478
intro 24479
mp 23993 24480 3289
mp 24185 3289 24481
intro 24482
gen 24483
mp 23995 24178 24484
intro 24485
dne 24486
mp 23971 3289 24487
intro 24488
gen 24489
mp 23947 23964 24490
intro 24491
dne 24492
mp 23945 3289 24493
intro 24494
gen 24495
mp 23863 23934 24496
intro 24497
dne 24498
intro 24499
= 25 183
imp 24501 89
all 24502
imp 24503 89
imp 201 123
imp 24504 24505
spec 139 208 24120
spec 24506 17 24507
spec 117 1 3289
mp 117 24508 24509
mp 532 24510 3289
mp 393 24500 24511
intro 24512
intro 24513
gen 24514
mp 23882 23933 24515
mp 23866 23869 24516
intro 24517
intro 24518
intro 24519
gen 24520
gen 24521
gen 24522
gen 24523
mp 768 23857 24524
intro 24525
+ 579 5
= 24527 285
imp 24528 89
all 24529
imp 24530 89
imp 24531 89
imp 720 24532
imp 24533 89
+ 579 17
= 24535 285
imp 24536 89
all 24537
imp 24538 89
imp 24539 89
imp 569 24540
imp 24541 89
= 769 23973
imp 24543 89
all 24544
imp 24545 89
* 23973 1
+ 24547 127
= 24548 621
imp 24549 89
all 24550
imp 24551 89
imp 24552 89
imp 24546 24553
imp 24554 89
= 7 23973
imp 24556 89
all 24557
imp 24558 89
+ 24547 5
= 24560 621
imp 24561 89
all 24562
imp 24563 89
imp 24564 89
imp 24559 24565
imp 24566 89
imp 24567 1817
imp 24555 24568
* 24000 1
+ 24570 17
= 24571 628
imp 24572 89
all 24573
imp 24574 89
imp 24575 89
imp 24004 24576
imp 24577 89
= 7 24000
imp 24579 89
all 24580
imp 24581 89
+ 24570 5
= 24583 628
imp 24584 89
all 24585
imp 24586 89
imp 24587 89
imp 24582 24588
imp 24589 89
imp 24590 119
imp 24578 24591
all 24592
= 691 794
imp 24594 89
all 24595
imp 24596 89
imp 24597 89
imp 690 24598
imp 24599 89
= 418 794
imp 24601 89
all 24602
imp 24603 89
imp 24604 89
imp 416 24605
imp 24606 89
imp 24607 119
imp 24600 24608
all 24609
all 24610
spec 710 142 3289
spec 24611 270 24612
spec 24593 5 24613
spec 24569 1 24614
+ 23978 5
= 621 24616
imp 24617 89
all 24618
imp 24619 89
imp 24620 89
imp 24559 24621
imp 24622 89
imp 24623 24567
* 623 1
+ 24625 5
= 24626 628
imp 24627 89
all 24628
imp 24629 89
imp 24630 89
imp 627 24631
imp 24632 89
imp 637 24633
all 24634
= 794 277
imp 24636 89
all 24637
imp 24638 89
imp 24639 89
imp 275 24640
imp 24641 89
= 432 794
imp 24643 89
all 24644
imp 24645 89
imp 24646 89
imp 275 24647
imp 24648 89
imp 24642 24649
all 24650
all 24651
spec 715 142 3289
spec 24652 127 24653
spec 24635 17 24654
spec 24624 5 24655
mp 578 24656 3289
mp 24542 24615 24657
spec 24624 1 24655
mp 728 24659 3289
mp 24534 24658 24660
intro 24661
intro 24662
gen 24663
gen 24664
gen 24665
gen 24666
gen 24667
mp 735 24526 24668
intro 24669
mp 275 3289 3289
intro 24671
intro 24672
mp 283 3289 24673
intro 24674
dne 24675
mp 275 3289 24676
mp 281 3289 3289
intro 24678
intro 24679
mp 283 3289 24680
intro 24681
dne 24682
spec 24537 1 3289
* 537 5
+ 24685 17
= 24686 1
subst 5098 142 277 3289 7851
= 24686 42
= 579 570
spec 66 271 3289
spec 24690 1 24691
refl 432
law 24693
subst 24689 431 276 24692 24694
subst 24687 277 142 24688 24695
mp 433 24684 24696
intro 24697
mp 24539 3289 24698
intro 24699
gen 24700
mp 280 24683 24701
intro 24702
dne 24703
mp 436 24677 24704
intro 24705
intro 24706
gen 24707
gen 24708
gen 24709
gen 24710
mp 716 24670 24711
intro 24712
imp 677 89
all 24714
+ 672 17
= 673 24716
= 14895 15297
imp 24718 17150
spec 17417 17 17418
spec 24719 672 24720
+ 20539 142
= 24722 1
* 667 1
+ 24724 127
+ 20539 127
= 24725 24726
imp 393 1817
imp 136 24728
spec 229 5 3289
spec 24729 1 24730
= 769 667
imp 24732 89
all 24733
imp 24734 89
= 323 893
imp 24736 89
all 24737
imp 24738 89
+ 967 127
= 24740 621
+ 24724 142
= 24742 621
imp 24743 219
imp 24741 24744
imp 24739 24745
= 3506 1457
imp 24747 89
all 24748
imp 24749 89
+ 1362 142
= 24751 628
* 893 1
+ 24753 285
= 24754 628
imp 24755 219
imp 24752 24756
imp 24750 24757
all 24758
= 4041 2895
imp 24760 89
all 24761
imp 24762 89
+ 1458 285
= 24764 794
* 1457 1
+ 24766 17
= 24767 794
imp 24768 219
imp 24765 24769
imp 24763 24770
all 24771
all 24772
= 323 3589
imp 24774 89
all 24775
imp 24776 89
+ 2896 127
= 24778 827
* 2895 1
+ 24780 17
= 24781 827
imp 24782 219
imp 24779 24783
imp 24777 24784
all 24785
all 24786
all 24787
all 17348
spec 685 285 3289
spec 24789 142 24790
spec 24788 17 24791
spec 24773 127 24792
spec 24759 1 24793
spec 24746 5 24794
mp 24735 24795 3289
mp 677 24796 3289
mp 674 24797 3289
mp 123 24731 24798
= 3506 893
imp 24800 89
all 24801
imp 24802 89
= 24722 621
= 24725 621
imp 24805 393
imp 24804 24806
imp 24803 24807
= 4041 1457
imp 24809 89
all 24810
imp 24811 89
+ 1362 285
= 24813 628
+ 24753 142
= 24815 628
imp 24816 219
imp 24814 24817
imp 24812 24818
all 24819
= 2894 2895
imp 24821 89
all 24822
imp 24823 89
+ 1458 621
= 24825 794
imp 24826 24769
imp 24824 24827
all 24828
all 24829
spec 24788 127 24791
spec 24830 17 24831
spec 24820 5 24832
spec 24808 1 24833
mp 671 24834 3289
mp 674 24835 3289
mp 677 24836 3289
mp 219 24799 24837
subst 1037 5 1 24838 10434
subst 9950 1 5 24839 10046
refl 24716
law 24841
subst 24727 5 1 24840 24842
= 1 24740
refl 676
law 24845
subst 24844 676 285 3289 24846
subst 10454 676 24716 24843 24847
subst 24723 285 24716 24848 3289
mp 24717 24721 24849
mp 17143 3289 24850
intro 24851
gen 24852
mp 24715 3289 24853
intro 24854
dne 24855
mp 37 3289 24856
intro 24857
gen 24858
mp 694 3289 24859
intro 24860
dne 24861
intro 24862
mp 702 3289 3289
intro 24864
intro 24865
mp 704 3289 24866
intro 24867
dne 24868
mp 702 24863 24869
intro 24870
mp 416 3289 3289
intro 24872
intro 24873
mp 704 3289 24874
intro 24875
dne 24876
mp 416 24871 24877
intro 24878
mp 705 24879 3289
intro 24880
mp 695 3289 3289
intro 24882
intro 24883
mp 697 3289 24884
intro 24885
dne 24886
mp 695 24881 24887
intro 24888
intro 21298
intro 24890
mp 697 3289 24891
intro 24892
dne 24893
mp 690 24889 24894
intro 24895
mp 698 24896 3289
intro 24897
intro 24898
gen 24899
gen 24900
gen 24901
gen 24902
mp 711 24713 24903
intro 24904
s 24722
+ 24906 1
= 24907 24722
imp 24908 89
all 24909
imp 24910 89
spec 196 673 3289
+ 24740 1
= 24913 24722
imp 24914 89
all 24915
imp 24916 89
= 24907 24740
imp 24918 89
all 24919
imp 24920 89
+ 20894 285
s 24922
+ 24923 1
* 893 17
+ 24925 142
= 24924 24926
imp 24927 89
all 24928
imp 24929 89
+ 24926 1
= 24931 5
imp 24932 89
all 24933
imp 24934 89
= 24924 5
imp 24936 89
all 24937
imp 24938 89
imp 24935 24939
imp 24930 24940
* 1457 142
+ 24942 621
s 24943
+ 24944 1
= 24945 17
imp 24946 89
all 24947
imp 24948 89
= 24945 5
imp 24950 89
all 24951
imp 24952 89
imp 123 24953
imp 24949 24954
all 24955
s 673
spec 140 24957 3289
spec 24956 676 24958
spec 24941 673 24959
+ 20539 667
+ 24961 1
= 24962 24740
imp 24963 89
all 24964
imp 24965 89
= 24907 24961
imp 24967 89
all 24968
imp 24969 89
+ 20894 893
= 24924 24971
imp 24972 89
all 24973
imp 24974 89
+ 24971 1
= 24976 5
imp 24977 89
all 24978
imp 24979 89
imp 24980 24939
imp 24975 24981
+ 672 322
spec 24956 24983 24958
spec 24982 676 24984
+ 20539 322
+ 24986 1
= 24987 24961
imp 24988 89
all 24989
imp 24990 89
= 24907 24986
imp 24992 89
all 24993
imp 24994 89
+ 20894 667
= 24924 24996
imp 24997 89
all 24998
imp 24999 89
+ 24996 1
= 25001 5
imp 25002 89
all 25003
imp 25004 89
imp 25005 24939
imp 25000 25006
+ 672 412
spec 24956 25008 24958
spec 25007 24983 25009
= 24957 25008
= 24906 1
imp 25012 24939
spec 125 24957 3289
spec 25013 25008 25014
= 1 24986
addS 672 127
law 25017
refl 25008
law 25019
subst 25016 25008 24957 25018 25020
mp 25011 25015 25021
mp 24995 25010 25022
+ 20539 1
= 25024 20539
imp 25025 89
all 25026
imp 25027 89
+ 20894 1
= 25029 20894
imp 25030 89
all 25031
imp 25032 89
+ 20894 5
= 25001 25034
imp 25035 89
all 25036
imp 25037 89
imp 17478 25038
imp 25033 25039
+ 24942 1
= 25041 24942
imp 25042 89
all 25043
imp 25044 89
+ 24942 17
+ 25046 1
+ 24942 5
= 25047 25048
imp 25049 89
all 25050
imp 25051 89
imp 123 25052
imp 25045 25053
all 25054
+ 23027 1
= 25056 127
imp 25057 89
all 25058
imp 25059 89
+ 23027 17
+ 25061 1
= 25062 150
imp 25063 89
all 25064
imp 25065 89
imp 123 25066
imp 25060 25067
all 25068
all 25069
spec 159 672 3289
spec 25070 672 25071
spec 25055 412 25072
spec 25040 322 25073
spec 107 672 3289
mp 25028 25074 25075
mp 671 25076 3289
mp 24991 25023 25077
mp 24970 24985 25078
+ 967 1
= 25080 24740
imp 25081 89
all 25082
imp 25083 89
= 24962 967
imp 25085 89
all 25086
imp 25087 89
= 24976 24925
imp 25089 89
all 25090
imp 25091 89
+ 24925 1
= 25093 5
imp 25094 89
all 25095
imp 25096 89
imp 25097 24980
imp 25092 25098
+ 24942 1457
+ 25100 1
= 25101 17
imp 25102 89
all 25103
imp 25104 89
= 25101 5
imp 25106 89
all 25107
imp 25108 89
imp 123 25109
imp 25105 25110
all 25111
spec 140 24983 3289
spec 25112 675 25113
spec 25099 676 25114
* 667 183
+ 25116 1
= 25117 967
imp 25118 89
all 25119
imp 25120 89
= 24962 25116
imp 25122 89
all 25123
imp 25124 89
* 893 412
= 24976 25126
imp 25127 89
all 25128
imp 25129 89
+ 25126 1
= 25131 5
imp 25132 89
all 25133
imp 25134 89
imp 25135 24980
imp 25130 25136
* 322 6
spec 25112 25138 25113
spec 25137 675 25139
= 24983 25138
= 24961 1
imp 25142 24980
spec 125 24983 3289
spec 25143 25138 25144
= 1 25116
mulS 322 5
law 25147
refl 25138
law 25149
subst 25146 25138 24983 25148 25150
mp 25141 25145 25151
mp 25125 25140 25152
= 25131 1362
imp 25154 89
all 25155
imp 25156 89
imp 13656 25157
imp 20893 25158
= 2894 1457
imp 25160 89
all 25161
imp 25162 89
* 1457 17
+ 25164 1
= 25165 1458
imp 25166 89
all 25167
imp 25168 89
imp 123 25169
imp 25163 25170
all 25171
= 3988 127
imp 25173 89
all 25174
imp 25175 89
* 2895 17
+ 25177 1
= 25178 163
imp 25179 89
all 25180
imp 25181 89
imp 123 25182
imp 25176 25183
all 25184
all 25185
spec 172 322 3289
spec 25186 322 25187
spec 25172 6 25188
spec 25159 1 25189
mp 20889 25190 20927
mp 201 25191 3289
mp 25121 25153 25192
mp 25088 25115 25193
= 676 676
spec 25082 17 3289
mp 25195 25196 24846
intro 25197
mp 25084 25194 25198
mp 24966 25079 25199
mp 24921 24960 25200
= 676 673
= 24740 1
imp 25203 24935
spec 125 676 3289
spec 25204 673 25205
= 1 24722
refl 673
law 25208
subst 25207 673 285 3289 25209
subst 25203 285 673 25210 3289
mp 25202 25206 25211
mp 24917 25201 25212
mp 24911 24912 25213
intro 25214
imp 219 89
spec 351 1 3289
spec 350 5 25217
mp 25216 25218 3289
mp 201 25215 25219
intro 25220
dne 25221
intro 25222
intro 25223
intro 25224
gen 25225
gen 25226
gen 25227
gen 25228
gen 25229
gen 25230
mp 686 24905 25231
intro 25232
+ 5 276
= 25234 142
spec 13625 276 3289
* 5 537
+ 17 25237
= 25238 1
spec 14133 276 14134
subst 25239 277 142 24688 25240
mp 25235 25236 25241
intro 25242
mp 13627 3289 25243
intro 25244
gen 25245
mp 280 24683 25246
intro 25247
dne 25248
intro 25249
gen 25250
gen 25251
gen 25252
gen 25253
mp 666 25233 25254
intro 25255
s 17372
* 25257 1
* 23973 17
s 25259
= 25258 25260
imp 25261 89
all 25262
imp 25263 89
imp 1145 25264
all 25265
imp 25266 89
all 25267
imp 219 481
imp 361 25269
all 25270
* 6 621
s 25272
* 25273 1
* 22636 17
s 25275
= 25274 25276
imp 25277 89
all 25278
imp 25279 89
imp 532 25280
all 25281
imp 25282 89
all 25283
imp 25284 89
imp 25271 25285
imp 473 25286
spec 551 17 3289
spec 25287 5 25288
mp 602 25289 3289
mp 609 25290 3289
+ 23978 127
= 5 25292
imp 25293 89
all 25294
imp 25295 89
imp 25296 89
imp 24546 25297
imp 25298 89
imp 803 23640
imp 787 25300
all 25301
all 25302
imp 25303 89
imp 25299 25304
imp 25305 89
imp 25306 89
all 25307
imp 25308 89
s 24685
* 536 285
+ 25311 17
* 25310 25312
+ 285 25313
= 25314 571
imp 25315 89
all 25316
imp 25317 89
imp 25318 89
imp 569 25319
imp 25320 89
* 24000 127
s 25322
* 23999 628
+ 25324 142
* 25323 25325
+ 628 25326
= 25327 630
imp 25328 89
all 25329
imp 25330 89
imp 25331 89
imp 627 25332
imp 25333 89
imp 637 25334
imp 620 25335
all 25336
all 25337
imp 25338 89
imp 25321 25339
imp 25340 89
s 431
* 270 142
+ 25343 5
* 25342 25344
+ 142 25345
spec 25307 25346 3289
= 25 536
imp 25348 89
all 25349
imp 25350 89
imp 136 22291
spec 190 5 3289
spec 25352 270 25353
= 143 536
imp 25355 89
all 25356
imp 25357 89
imp 15865 136
imp 17285 25359
imp 123 739
imp 1490 25361
all 25362
spec 140 5 3289
spec 25363 127 25364
spec 25360 270 25365
mp 13541 25366 3289
+ 22539 1
= 25368 536
imp 25369 89
all 25370
imp 25371 89
= 143 22539
imp 25373 89
all 25374
imp 25375 89
* 51 285
= 1505 25377
imp 25378 89
all 25379
imp 25380 89
+ 25377 1
= 25382 5
imp 25383 89
all 25384
imp 25385 89
imp 25386 15865
imp 25381 25387
imp 123 17293
imp 17934 25389
all 25390
spec 140 127 3289
spec 25391 21057 25392
spec 25388 270 25393
= 127 21057
spec 15887 21057 15888
= 1 22539
spec 56 127 3289
refl 21057
law 25399
subst 25397 21057 127 25398 25400
mp 25395 25396 25401
mp 25376 25394 25402
= 143 142
imp 25404 89
all 25405
imp 25406 89
= 25382 672
imp 25408 89
all 25409
imp 25410 89
imp 15865 25411
imp 17243 25412
= 328 667
imp 25414 89
all 25415
imp 25416 89
+ 17849 1
= 25418 967
imp 25419 89
all 25420
imp 25421 89
imp 123 25422
imp 25417 25423
all 25424
= 25418 163
imp 25426 89
all 25427
imp 25428 89
imp 123 25429
imp 602 25430
all 25431
all 25432
spec 172 51 3289
spec 25433 183 25434
spec 25425 127 25435
spec 25413 127 25436
spec 356 17 3289
mp 17239 25437 25438
spec 107 127 3289
mp 25407 25439 25440
mp 25372 25403 25441
mp 25358 25367 25442
mp 25351 25354 25443
mp 569 3289 25444
* 1 25344
+ 25446 142
* 25447 271
+ 25448 5
= 25346 25449
spec 25316 25447 3289
s 579
* 25452 25312
+ 285 25453
* 1 25312
+ 25455 285
* 25456 537
+ 25457 17
= 25454 25458
s 24547
* 23972 621
+ 25461 5
* 25460 25462
+ 621 25463
* 1 25462
+ 25465 621
* 25466 23973
+ 25467 5
= 25464 25468
all 25469
s 24570
* 23999 17
+ 25472 5
* 25471 25473
+ 17 25474
* 1 25473
+ 25476 17
* 25477 24000
+ 25478 5
= 25475 25479
all 25480
all 25481
spec 564 270 3289
spec 25482 142 25483
spec 25470 5 25484
spec 25459 1 25485
mp 25450 25451 25486
intro 25487
mp 25318 25445 25488
intro 25489
mp 25321 3289 25490
= 24625 25326
imp 25492 89
all 25493
imp 25494 89
* 23188 1
= 25496 5
imp 25497 89
all 25498
imp 25499 89
+ 794 5
= 25501 23225
imp 25502 89
all 25503
imp 25504 89
imp 25505 89
imp 23224 25506
imp 25507 89
imp 25500 25508
imp 23232 25509
+ 25461 127
* 25260 25511
= 184 23234
imp 25513 89
all 25514
imp 25515 89
+ 23239 17
= 827 25517
imp 25518 89
all 25519
imp 25520 89
imp 25521 89
imp 25516 25522
imp 25523 89
* 23234 1
= 25525 5
imp 25526 89
all 25527
imp 25528 89
+ 827 5
= 25530 25517
imp 25531 89
all 25532
imp 25533 89
imp 25534 89
imp 25516 25535
imp 25536 89
imp 25529 25537
imp 25524 25538
all 25539
= 184 23749
imp 25541 89
all 25542
imp 25543 89
+ 23754 17
= 1411 25545
imp 25546 89
all 25547
imp 25548 89
imp 25549 89
imp 25544 25550
imp 25551 89
* 23749 1
= 25553 5
imp 25554 89
all 25555
imp 25556 89
+ 1411 5
= 25558 25545
imp 25559 89
all 25560
imp 25561 89
imp 25562 89
imp 25544 25563
imp 25564 89
imp 25557 25565
imp 25552 25566
all 25567
all 25568
= 1626 571
imp 25570 89
all 25571
imp 25572 89
imp 25573 89
imp 569 25574
imp 25575 89
+ 1626 5
= 25577 571
imp 25578 89
all 25579
imp 25580 89
imp 25581 89
imp 569 25582
imp 25583 89
imp 583 25584
imp 25576 25585
all 25586
all 25587
all 25588
spec 597 621 3289
spec 25589 285 25590
spec 25569 5 25591
spec 25540 1 25592
spec 25510 25512 25593
mp 637 25594 3289
= 24625 25323
imp 25596 89
all 25597
imp 25598 89
* 893 628
s 25600
* 25601 142
s 25602
= 25496 25603
imp 25604 89
all 25605
imp 25606 89
* 25603 5
= 25496 25608
imp 25609 89
all 25610
imp 25611 89
imp 25607 25612
= 25525 17
imp 25614 89
all 25615
imp 25616 89
= 25525 69
imp 25618 89
all 25619
imp 25620 89
imp 25617 25621
all 25622
spec 381 25257 3289
spec 25623 25260 25624
spec 25613 25511 25625
* 6 628
s 25627
* 25628 1
= 25629 25603
imp 25630 89
all 25631
imp 25632 89
imp 2930 25633
spec 25634 5 3289
mp 620 25635 3289
mp 25599 25626 25636
mp 25495 25595 25637
intro 25638
intro 25639
gen 25640
gen 25641
mp 25338 25491 25642
intro 25643
mp 25341 25347 25644
intro 25645
mp 25309 3289 25646
intro 25647
gen 25648
mp 25268 25291 25649
intro 25650
dne 25651
intro 25652
intro 25653
intro 25654
gen 25655
gen 25656
gen 25657
gen 25658
mp 661 25256 25659
intro 25660
mp 569 3289 3289
intro 25662
intro 25663
mp 577 3289 25664
intro 25665
dne 25666
mp 569 3289 25667
mp 575 3289 3289
intro 25669
intro 25670
mp 577 3289 25671
intro 25672
dne 25673
= 11749 25292
imp 25675 89
all 25676
imp 25677 89
= 24547 17
imp 25679 89
all 25680
+ 628 127
+ 24005 142
= 25682 25683
imp 25684 89
all 25685
imp 25686 89
* 8 23973
+ 25688 127
= 11749 25689
spec 25685 8 3289
* 18 24000
+ 25692 142
= 15297 25693
* 5 23973
+ 25695 127
refl 621
law 25697
subst 2307 621 25696 3289 25698
* 17 24000
+ 25700 142
+ 25701 1
= 25702 25693
* 24000 5
= 1 25704
refl 24547
law 25706
subst 25705 24547 17 3289 25707
subst 1746 17 24547 25708 15758
+ 25701 25704
= 25710 1
* 1 9181
+ 286 127
+ 9189 25713
+ 5 25714
+ 8108 25715
+ 25712 25716
+ 1 25717
= 1 25693
= 25693 1
+ 9189 286
+ 5 25721
+ 8108 25722
+ 25712 25723
+ 1 25724
+ 25725 127
* 5 9191
+ 9192 9242
+ 17 25728
+ 1173 25729
+ 25727 25730
+ 5 25731
+ 25732 142
= 25733 1
+ 25724 127
+ 1 25735
+ 25731 142
+ 5 25737
= 25738 8
= 25737 1
+ 25723 127
+ 25712 25741
+ 25730 142
+ 25727 25743
+ 25727 1
= 25744 25745
= 25743 1
+ 25722 127
+ 8108 25748
+ 25729 142
+ 1173 25750
+ 1173 1
= 25751 25752
= 25750 1
+ 25721 127
+ 5 25755
+ 25728 142
+ 17 25757
= 25758 25
+ 25728 1
+ 9242 1
+ 9192 25761
= 25760 25762
* 621 628
* 127 25764
+ 25765 5
+ 25766 1
+ 25765 8
= 25767 25768
all 25769
spec 23 9189 3289
spec 25770 286 25771
spec 25763 127 25772
refl 25756
law 25774
subst 25759 25755 25714 25773 25775
+ 25729 1
+ 17 25760
= 25777 25778
+ 127 8
= 174 25780
all 25781
spec 23 5 3289
spec 25782 25721 25783
spec 25779 127 25784
subst 25754 25756 25715 25776 25785
refl 25749
law 25787
subst 25753 25748 25715 25786 25788
+ 25730 1
+ 1173 25777
= 25790 25791
+ 15023 5
+ 25793 1
+ 15023 8
= 25794 25795
all 25796
spec 23 8108 3289
spec 25797 25722 25798
spec 25792 127 25799
subst 25747 25749 25716 25789 25800
refl 25742
law 25802
subst 25746 25741 25716 25801 25803
+ 25731 1
+ 25727 25790
= 25805 25806
* 17 25764
+ 25808 5
+ 25809 1
+ 25808 8
= 25810 25811
all 25812
spec 23 25712 3289
spec 25813 25723 25814
spec 25807 127 25815
subst 25740 25742 25717 25804 25816
refl 25736
law 25818
subst 25739 25735 25717 25817 25819
+ 25732 1
+ 5 25805
= 25821 25822
spec 23 1 3289
spec 22 25724 25824
spec 25823 127 25825
subst 25734 25736 25718 25820 25826
= 25693 14895
= 25692 1
+ 9181 285
+ 51 25830
* 13 25831
+ 9191 621
+ 51 25833
* 15709 25834
= 25835 1
+ 25712 8108
+ 1 25837
+ 25838 25722
+ 25727 1173
+ 5 25840
+ 25841 25729
= 25842 1
+ 25837 25722
+ 1 25844
+ 25840 25729
+ 5 25846
= 25847 8
+ 25840 1
+ 25727 25752
= 25849 25850
spec 25813 8108 25814
spec 25851 25722 25852
refl 25845
law 25854
subst 25848 25844 25724 25853 25855
+ 25841 1
+ 5 25849
= 25857 25858
spec 22 25837 25824
spec 25859 25722 25860
subst 25843 25845 25725 25856 25861
* 1 25831
* 5 25831
+ 25863 25864
* 5 25834
* 17 25834
+ 25866 25867
= 25868 1
+ 25838 25864
+ 25841 25867
= 25871 25857
= 25867 1
* 5 51
* 5 25830
+ 25874 25875
* 17 25833
+ 13024 25877
= 25878 1
+ 5 25875
+ 17 25877
= 25881 25
+ 9191 1
* 17 25883
+ 9192 70
= 25884 25885
* 127 8
+ 163 370
= 25887 25888
all 25889
spec 74 5 3289
spec 25890 9181 25891
spec 25886 285 25892
refl 25880
law 25894
subst 25882 25875 25721 25893 25895
+ 1 25877
= 25878 25897
refl 25876
law 25899
subst 25898 25874 5 19724 25900
subst 25879 25880 25722 25896 25901
* 17 328
+ 13024 70
= 25903 25904
spec 25890 51 25891
spec 25905 25830 25906
subst 25873 25876 25722 25902 25907
refl 25870
law 25909
subst 25872 25864 25722 25908 25910
+ 1 25867
= 25868 25912
= 25866 1
* 1 25830
+ 52 25915
* 5 25833
+ 25874 25917
= 25918 1
+ 1 25915
+ 5 25917
= 25921 8
* 5 25883
+ 25727 59
= 25923 25924
spec 74 1 3289
spec 73 9181 25926
spec 25925 285 25927
refl 25920
law 25929
subst 25922 25915 25837 25928 25930
+ 1 25917
= 25918 25932
spec 53 1 3289
refl 25916
law 25935
subst 25933 52 1 25934 25936
subst 25919 25920 25838 25931 25937
* 5 328
+ 25874 59
= 25939 25940
spec 73 51 25926
spec 25941 25830 25942
subst 25914 25916 25838 25938 25943
refl 25865
law 25945
subst 25913 25863 25838 25944 25946
subst 25869 25870 25839 25911 25947
* 15709 1
+ 59 70
= 25949 25950
spec 80 1 3289
spec 79 5 25952
spec 25951 25831 25953
subst 25836 25865 25839 25948 25954
subst 25836 25839 25725 25862 25955
* 13 23973
* 15709 24000
= 25958 25949
= 24000 1
+ 25830 51
+ 25833 51
= 25962 1
+ 51 285
+ 9181 25964
+ 9191 328
+ 51 25883
= 25966 25967
+ 25764 8
+ 25764 1
+ 5 25970
= 25969 25971
all 25972
spec 34 9181 3289
spec 25973 51 25974
spec 25968 285 25975
+ 9181 19993
+ 621 51
+ 9191 25978
= 25979 25883
spec 15368 51 15369
refl 25977
law 25982
subst 25980 19993 25964 25981 25983
+ 25833 1
+ 9191 1618
= 25985 25986
+ 25764 5
+ 25988 1
= 25989 25969
all 25990
spec 23 9181 3289
spec 25991 285 25992
spec 25987 51 25993
subst 25963 25977 25965 25984 25994
subst 25963 25965 25831 25976 25995
s 25830
= 1 25962
+ 25830 0
s 25999
+ 25833 0
s 26001
= 26002 208
add0 25830
law 26004
refl 26000
law 26006
subst 26003 25999 25830 26005 26007
addS 25830 0
law 26009
subst 25963 26000 25997 26008 26010
refl 25961
law 26012
subst 25998 25961 25997 26011 26013
= 24000 208
= 23999 1
* 19979 285
* 25964 621
= 26018 1
+ 285 9181
spec 15368 9181 15369
+ 25377 9181
* 51 621
+ 26023 9191
+ 1 9191
= 26024 26025
spec 56 285 3289
refl 26022
law 26028
subst 26026 25377 285 26027 26029
* 25964 1
+ 55 1444
= 26031 26032
+ 51 5
* 26034 1
+ 55 59
= 26035 26036
all 26037
spec 80 51 3289
spec 26038 142 26039
spec 26033 285 26040
subst 26019 26022 26020 26030 26041
subst 26019 26020 25830 26021 26042
= 23999 9234
= 667 1
= 1 19993
= 19993 1
+ 142 0
s 26048
= 19652 208
add0 142
law 26051
refl 26049
law 26053
subst 26050 26048 142 26052 26054
addS 142 0
law 26056
subst 26047 26049 322 26055 26057
refl 19991
law 26059
subst 26046 19991 322 26058 26060
subst 26045 19991 19979 19996 26061
refl 23972
law 26063
subst 26044 322 19979 26062 26064
subst 26016 26017 25830 26043 26065
refl 23973
law 26067
subst 26015 23972 25830 26066 26068
subst 25960 25997 25961 26014 26069
subst 25960 25961 25831 25996 26070
refl 25957
law 26072
subst 25959 23973 25831 26071 26073
= 25692 24005
refl 25688
law 26076
subst 26075 8 13 15735 26077
subst 25829 25957 25832 26074 26078
subst 25829 25832 25725 25956 26079
refl 25689
law 26081
subst 25828 25688 25725 26080 26082
subst 25720 25726 25718 25827 26083
subst 25719 25689 25718 26084 26082
+ 25715 25838
+ 9242 142
+ 9192 26087
+ 17 26088
+ 26089 25841
= 26090 1
+ 8108 25714
+ 25712 26092
+ 1 26093
+ 5 26094
+ 1173 26088
+ 25727 26096
+ 5 26097
+ 17 26098
= 26099 1
+ 5 26093
+ 1 26101
+ 17 26097
+ 5 26103
= 26104 8
= 26103 1
+ 5 26092
+ 25712 26107
+ 17 26096
+ 25727 26109
= 26110 25745
+ 17 25752
+ 1173 25
= 26112 26113
+ 5 128
= 25780 26115
all 26116
spec 34 5 3289
spec 26117 8108 26118
spec 26114 25714 26119
refl 26108
law 26121
subst 26111 26107 25716 26120 26122
+ 17 25745
+ 25727 25
= 26124 26125
spec 26117 25712 26118
spec 26126 26092 26127
subst 26106 26108 25717 26123 26128
refl 26102
law 26130
subst 26105 26101 25717 26129 26131
spec 26117 1 26118
spec 32 26093 26133
subst 26100 26102 25718 26132 26134
+ 25714 25838
+ 5 26136
+ 26088 25841
+ 17 26138
= 26139 25
= 26138 1
+ 8108 25713
+ 25712 26142
+ 1 26143
+ 9189 26144
+ 1173 26087
+ 25727 26146
+ 5 26147
+ 9192 26148
= 26149 1
+ 9189 26143
+ 1 26151
+ 9192 26147
+ 5 26153
= 26154 8
= 26153 1
+ 9189 26142
+ 25712 26157
+ 9192 26146
+ 25727 26159
= 26160 25745
+ 9192 25752
+ 9192 1
+ 1173 26163
= 26162 26164
+ 25765 1
+ 5 26166
= 25768 26167
all 26168
spec 34 9189 3289
spec 26169 8108 26170
spec 26165 25713 26171
refl 26158
law 26173
subst 26161 26157 26092 26172 26174
+ 9192 25745
+ 25727 26163
= 26176 26177
spec 26169 25712 26170
spec 26178 26142 26179
subst 26156 26158 26093 26175 26180
refl 26152
law 26182
subst 26155 26151 26093 26181 26183
+ 9192 8
+ 5 26163
= 26185 26186
spec 26169 1 26170
spec 26187 26143 26188
subst 26150 26152 26094 26184 26189
+ 25713 25838
+ 9189 26191
+ 26087 25841
+ 9192 26193
= 26194 26163
= 26193 1
+ 8108 127
+ 25712 26197
+ 1 26198
+ 286 26199
+ 1173 142
+ 25727 26201
+ 5 26202
+ 9242 26203
= 26204 1
+ 286 26198
+ 1 26206
+ 9242 26202
+ 5 26208
= 26209 8
= 26208 1
+ 286 26197
+ 25712 26212
+ 9242 26201
+ 25727 26214
= 26215 25745
+ 9242 25752
+ 1173 25761
= 26217 26218
+ 14951 8
+ 14951 1
+ 5 26221
= 26220 26222
all 26223
spec 34 286 3289
spec 26224 8108 26225
spec 26219 127 26226
refl 26213
law 26228
subst 26216 26212 26142 26227 26229
+ 9242 25745
+ 25727 25761
= 26231 26232
spec 26224 25712 26225
spec 26233 26197 26234
subst 26211 26213 26143 26230 26235
refl 26207
law 26237
subst 26210 26206 26143 26236 26238
+ 9242 8
+ 5 25761
= 26240 26241
spec 26224 1 26225
spec 26242 26198 26243
subst 26205 26207 26144 26239 26244
+ 127 25838
+ 286 26246
+ 142 25841
+ 9242 26248
= 26249 25761
= 26248 1
+ 127 25837
+ 1 26252
+ 142 25840
+ 5 26254
= 26255 8
= 26254 1
+ 127 8108
+ 25712 26258
+ 142 1173
+ 25727 26260
= 26261 25745
spec 14896 8108 14897
refl 26259
law 26264
subst 26262 26258 26197 26263 26265
+ 142 25745
+ 25727 143
= 26267 26268
+ 285 8
+ 5 1505
= 26270 26271
all 26272
spec 34 127 3289
spec 26273 25712 26274
spec 26269 8108 26275
subst 26257 26259 26198 26266 26276
refl 26253
law 26278
subst 26256 26252 26198 26277 26279
spec 26273 1 26274
spec 19986 25837 26281
subst 26251 26253 26199 26280 26282
refl 26247
law 26284
subst 26250 26246 26199 26283 26285
+ 26087 1
+ 9242 143
= 26287 26288
+ 14951 5
+ 26290 1
= 26291 26220
all 26292
spec 23 286 3289
spec 26293 127 26294
spec 26289 25838 26295
subst 26196 26247 26200 26286 26296
subst 26196 26200 26144 26245 26297
refl 26192
law 26299
subst 26195 26191 26144 26298 26300
+ 26088 1
+ 9192 26287
= 26302 26303
spec 25770 25713 25771
spec 26304 25838 26305
subst 26141 26192 26145 26301 26306
subst 26141 26145 26094 26190 26307
refl 26137
law 26309
subst 26140 26136 26094 26308 26310
+ 26089 1
+ 17 26302
= 26312 26313
spec 25782 25714 25783
spec 26314 25838 26315
subst 26091 26137 26095 26311 26316
subst 26091 26095 25718 26135 26317
+ 25715 24547
+ 26089 25704
= 26320 26312
= 25704 1
* 25831 1
* 25834 5
= 26324 1
* 25830 1
+ 55 26326
* 25833 5
+ 251 26328
= 26329 1
+ 1 26326
+ 5 26328
= 26332 8
= 26328 1
+ 19251 1444
* 9191 5
+ 26336 4022
= 26337 1
+ 25712 1444
+ 25727 4022
= 26340 25745
spec 9235 1 9236
refl 26339
law 26343
subst 26341 1444 8108 26342 26344
= 26337 16036
= 26336 1
* 142 8108
* 285 1173
= 26349 1
* 12527 285
* 286 1
* 5 1444
= 26352 26353
spec 85 142 12500
spec 26354 285 26355
* 1006 285
* 2033 621
= 26358 9234
spec 8109 1 8110
refl 26357
law 26361
subst 26359 1006 12527 26360 26362
= 1 26358
spec 9327 1 9328
spec 12550 285 26365
subst 26364 26357 26348 26366 26362
subst 26350 26357 26351 26363 26367
subst 26350 26351 25712 26356 26368
* 285 4022
= 26370 1444
refl 19252
law 26372
subst 26371 1444 8108 26342 26373
spec 9386 1 9387
subst 26347 19252 26348 26374 26375
subst 26347 26348 25712 26369 26376
refl 26335
law 26378
subst 26346 19251 25712 26377 26379
subst 26338 26339 25837 26345 26380
* 25833 1
+ 9384 1669
= 26382 26383
* 25988 1
* 25764 1
+ 26386 59
= 26385 26387
all 26388
spec 80 9181 3289
spec 26389 285 26390
spec 26384 1 26391
subst 26334 26335 25837 26381 26392
refl 26331
law 26394
subst 26333 26326 25837 26393 26395
+ 1 26328
= 26329 26397
refl 26327
law 26399
subst 26398 55 1 16682 26400
subst 26330 26331 25838 26396 26401
* 25834 1
+ 55 26382
= 26403 26404
spec 26038 25830 26039
spec 26405 1 26406
subst 26325 26327 25838 26402 26407
= 25704 64
subst 26409 23973 25831 26071 25707
subst 26322 26323 25838 26408 26410
refl 26319
law 26412
subst 26321 24547 25838 26411 26413
+ 1 25704
= 25710 26415
= 25701 1
= 25701 14895
= 25700 1
= 25700 70
refl 25695
law 26421
subst 26420 23973 25831 26071 26422
subst 26419 25864 25722 25908 26423
refl 25696
law 26425
subst 26418 25695 25722 26424 26426
subst 26417 25748 25715 25786 26427
+ 25696 24547
refl 26429
law 26430
subst 26416 25696 25715 26428 26431
subst 25711 26319 26086 26414 26432
subst 25711 26086 25718 26318 26433
subst 25711 25718 25689 26085 26434
subst 25703 24547 17 25709 26435
subst 25694 25696 621 25699 26436
mp 25690 25691 26437
intro 26438
mp 25687 3289 26439
intro 26440
gen 26441
mp 25681 3289 26442
intro 26443
dne 26444
mp 25678 3289 26445
intro 26446
gen 26447
mp 574 25674 26448
intro 26449
dne 26450
mp 588 25668 26451
intro 26452
intro 26453
intro 26454
gen 26455
gen 26456
gen 26457
gen 26458
gen 26459
mp 598 25661 26460
intro 26461
* 770 1802
+ 127 26463
= 26464 1
* 127 127
* 17 26466
* 1 26467
+ 17 2224
+ 5 26469
+ 26468 26470
+ 12490 26471
+ 12481 26472
+ 64 26473
* 5 1802
+ 26475 127
* 26476 322
+ 26477 17
= 1 26478
= 26478 1
+ 26468 26469
+ 12490 26481
+ 12481 26482
+ 64 26483
+ 26484 5
* 5 2219
* 142 142
* 127 26487
* 5 26488
+ 127 12492
+ 26489 26490
+ 12493 26491
+ 26486 26492
+ 9195 26493
+ 26494 17
= 26495 1
+ 26483 5
+ 64 26497
+ 26493 17
+ 9195 26499
+ 9195 1
= 26500 26501
= 26499 1
+ 26482 5
+ 12481 26504
+ 26492 17
+ 26486 26506
+ 26486 1
= 26507 26508
= 26506 1
+ 26481 5
+ 12490 26511
+ 26491 17
+ 12493 26513
+ 12493 1
= 26514 26515
= 26513 1
+ 26469 5
+ 26468 26518
+ 26490 17
+ 26489 26520
+ 26489 1
= 26521 26522
= 26520 1
+ 5 2224
+ 17 26525
+ 127 25
+ 17 128
= 26527 26528
spec 19987 5 19988
spec 26529 2224 26530
+ 2224 5
+ 17 26532
+ 12492 17
+ 127 26534
= 26535 128
+ 12492 1
+ 1 12492
= 26537 26538
spec 15 2224 3289
spec 26539 5 26540
refl 26533
law 26542
subst 26536 26532 26525 26541 26543
+ 26490 1
+ 127 26537
= 26545 26546
spec 20004 2224 20005
spec 26547 5 26548
subst 26524 26533 26526 26544 26549
subst 26524 26526 26470 26531 26550
refl 26519
law 26552
subst 26523 26518 26470 26551 26553
+ 26491 1
+ 26489 26545
= 26555 26556
* 285 285
* 142 26558
* 17 26559
+ 26560 5
+ 26561 1
+ 26560 8
= 26562 26563
all 26564
spec 23 26468 3289
spec 26565 26469 26566
spec 26557 5 26567
subst 26517 26519 26471 26554 26568
refl 26512
law 26570
subst 26516 26511 26471 26569 26571
+ 26492 1
+ 12493 26555
= 26573 26574
+ 9182 5
+ 26576 1
+ 9182 8
= 26577 26578
all 26579
spec 23 12490 3289
spec 26580 26481 26581
spec 26575 5 26582
subst 26510 26512 26472 26572 26583
refl 26505
law 26585
subst 26509 26504 26472 26584 26586
+ 26493 1
+ 26486 26573
= 26588 26589
* 17 901
+ 26591 5
+ 26592 1
+ 26591 8
= 26593 26594
all 26595
spec 23 12481 3289
spec 26596 26482 26597
spec 26590 5 26598
subst 26503 26505 26473 26587 26599
refl 26498
law 26601
subst 26502 26497 26473 26600 26602
+ 26494 1
+ 9195 26588
= 26604 26605
+ 26532 1
+ 2224 8
= 26607 26608
all 26609
spec 23 64 3289
spec 26610 26483 26611
spec 26606 5 26612
subst 26496 26498 26474 26603 26613
= 26478 42
= 26477 1
+ 12490 17
+ 64 26617
* 26618 19934
+ 12493 127
+ 9195 26620
* 26621 19979
= 26622 1
+ 64 12481
+ 26624 26482
+ 9195 26486
+ 26626 1
+ 9195 26508
= 26627 26628
spec 26610 12481 26611
spec 26629 26482 26630
* 64 19934
* 26617 19934
+ 26632 26633
* 9195 19979
* 26620 19979
+ 26635 26636
= 26637 1
+ 26624 26633
+ 26626 26636
= 26640 26627
= 26636 1
+ 12490 26468
+ 26643 26469
+ 12493 26489
+ 26645 1
+ 12493 26522
= 26646 26647
spec 26580 26468 26581
spec 26648 26469 26649
* 12490 19934
* 17 19934
+ 26651 26652
* 12493 19979
* 127 19979
+ 26654 26655
= 26656 1
+ 26643 26652
+ 26645 26655
= 26659 26646
= 26655 1
+ 13024 2224
* 127 51
+ 26663 12492
= 26664 26538
refl 26662
law 26666
subst 26665 13024 17 13025 26667
* 127 328
+ 26663 370
= 26669 26670
* 142 8
+ 1811 1006
= 26672 26673
all 26674
spec 74 17 3289
spec 26675 51 26676
spec 26671 127 26677
subst 26661 26662 26469 26668 26678
refl 26658
law 26680
subst 26660 26652 26469 26679 26681
+ 1 26655
= 26656 26683
= 26654 1
* 12490 51
* 12490 127
+ 26686 26687
* 12493 51
* 12493 142
+ 26689 26690
= 26691 1
+ 12490 26687
+ 12493 26690
= 26694 26515
= 26690 1
* 2224 127
* 1 26697
* 12492 142
* 5 26699
= 26700 59
spec 13492 127 13493
refl 26698
law 26703
subst 26701 26697 26467 26702 26704
* 12493 1
* 5 13490
= 26706 26707
spec 85 2224 12500
spec 26708 127 26709
subst 26696 26698 26468 26705 26710
refl 26693
law 26712
subst 26695 26687 26468 26711 26713
+ 1 26690
= 26691 26715
spec 53 12490 3289
refl 26688
law 26718
subst 26716 26686 12490 26717 26719
subst 26692 26693 26643 26714 26720
* 12493 328
+ 26689 26706
= 26722 26723
* 9182 8
* 9182 5
* 9182 1
+ 26726 26727
= 26725 26728
all 26729
spec 74 12490 3289
spec 26730 51 26731
spec 26724 127 26732
subst 26685 26688 26643 26721 26733
refl 26653
law 26735
subst 26684 26651 26643 26734 26736
subst 26657 26658 26644 26682 26737
* 26620 1
+ 26706 370
= 26739 26740
* 26576 1
+ 26727 59
= 26742 26743
all 26744
spec 80 12490 3289
spec 26745 17 26746
spec 26741 19934 26747
subst 26642 26653 26644 26738 26748
subst 26642 26644 26482 26650 26749
refl 26639
law 26751
subst 26641 26633 26482 26750 26752
+ 1 26636
= 26637 26754
= 26635 1
* 64 51
* 64 127
+ 26757 26758
* 9195 51
* 9195 142
+ 26760 26761
= 26762 1
+ 64 26758
+ 9195 26761
= 26765 26501
spec 12499 127 12501
refl 26764
law 26768
subst 26766 26758 12481 26767 26769
+ 1 26761
= 26762 26771
spec 53 64 3289
refl 26759
law 26774
subst 26772 26757 64 26773 26775
subst 26763 26764 26624 26770 26776
* 9195 328
+ 26760 12497
= 26778 26779
* 2224 8
* 2224 5
+ 26782 9197
= 26781 26783
all 26784
spec 74 64 3289
spec 26785 51 26786
spec 26780 127 26787
subst 26756 26759 26624 26777 26788
refl 26634
law 26790
subst 26755 26632 26624 26789 26791
subst 26638 26639 26625 26753 26792
* 26621 1
+ 12497 26739
= 26794 26795
* 26532 1
+ 9197 59
= 26797 26798
all 26799
spec 80 64 3289
spec 26800 26617 26801
spec 26796 19934 26802
subst 26623 26634 26625 26793 26803
subst 26623 26625 26484 26631 26804
* 26618 412
* 26621 322
= 26807 26794
= 322 1
spec 14896 51 14897
= 1 19991
= 19991 1
= 26049 208
refl 19958
law 26814
subst 26813 14013 127 14015 26815
addS 127 0
law 26817
subst 26812 19958 412 26816 26818
refl 19954
law 26820
subst 26811 19954 412 26819 26821
subst 26809 19954 19934 26810 26822
refl 26806
law 26824
subst 26808 412 19934 26823 26825
* 1 322
= 26477 26827
= 26476 1
+ 64 12490
+ 26830 17
+ 9195 12493
+ 26832 1
+ 9195 26515
= 26833 26834
spec 26610 12490 26611
spec 26835 17 26836
= 26476 15297
= 26475 1
* 1 26525
* 5 25
+ 9195 59
= 26841 26842
spec 73 5 25926
spec 26843 2224 26844
= 26475 59
= 1802 1
= 1802 42
refl 554
law 26849
subst 26848 462 2224 12530 26850
subst 26847 26532 26525 26541 26851
refl 557
law 26853
subst 26846 554 26525 26852 26854
subst 26839 26840 26830 26845 26855
refl 558
law 26857
subst 26838 557 26830 26856 26858
subst 26829 26831 26618 26837 26859
refl 559
law 26861
subst 26828 558 26618 26860 26862
subst 26616 26806 26619 26826 26863
subst 26616 26619 26484 26805 26864
refl 560
law 26866
subst 26615 559 26484 26865 26867
subst 26480 26485 26474 26614 26868
subst 26479 560 26474 26869 26867
+ 26468 26525
+ 12490 26871
+ 12481 26872
+ 64 26873
+ 17 26874
+ 17 12492
+ 26489 26876
+ 12493 26877
+ 26486 26878
+ 9195 26879
+ 127 26880
= 26881 1
+ 17 26873
+ 64 26883
+ 127 26879
+ 9195 26885
= 26886 26501
= 26885 1
+ 17 26872
+ 12481 26889
+ 127 26878
+ 26486 26891
= 26892 26508
= 26891 1
+ 17 26871
+ 12490 26895
+ 127 26877
+ 12493 26897
= 26898 26515
= 26897 1
+ 26468 26526
+ 127 26876
+ 26489 26902
= 26903 26522
refl 26901
law 26905
subst 26904 26526 26470 26531 26906
+ 127 26522
+ 26489 128
= 26908 26909
spec 19987 26468 19988
spec 26910 26525 26911
subst 26900 26901 26471 26907 26912
refl 26896
law 26914
subst 26899 26895 26471 26913 26915
+ 127 26515
+ 12493 128
= 26917 26918
spec 19987 12490 19988
spec 26919 26871 26920
subst 26894 26896 26472 26916 26921
refl 26890
law 26923
subst 26893 26889 26472 26922 26924
+ 127 26508
+ 26486 128
= 26926 26927
spec 19987 12481 19988
spec 26928 26872 26929
subst 26888 26890 26473 26925 26930
refl 26884
law 26932
subst 26887 26883 26473 26931 26933
+ 127 26501
+ 9195 128
= 26935 26936
spec 19987 64 19988
spec 26937 26873 26938
subst 26882 26884 26474 26934 26939
= 26464 128
= 26463 1
+ 1 1252
+ 51 26943
* 26944 26525
+ 5 8094
+ 51 26946
* 26947 26876
= 26948 1
+ 12481 26643
+ 64 26950
+ 26525 26951
+ 26486 26645
+ 9195 26953
+ 26876 26954
= 26955 1
+ 26468 2224
+ 12490 26957
+ 12481 26958
+ 64 26959
+ 5 26960
+ 26489 12492
+ 12493 26962
+ 26486 26963
+ 9195 26964
+ 17 26965
= 26966 1
+ 5 26959
+ 64 26968
+ 17 26964
+ 9195 26970
= 26971 26501
= 26970 1
+ 5 26958
+ 12481 26974
+ 17 26963
+ 26486 26976
= 26977 26508
= 26976 1
+ 5 26957
+ 12490 26980
+ 17 26962
+ 12493 26982
= 26983 26515
+ 17 26522
+ 26489 25
= 26985 26986
spec 26117 26468 26118
spec 26987 2224 26988
refl 26981
law 26990
subst 26984 26980 26871 26989 26991
+ 17 26515
+ 12493 25
= 26993 26994
spec 26117 12490 26118
spec 26995 26957 26996
subst 26979 26981 26872 26992 26997
refl 26975
law 26999
subst 26978 26974 26872 26998 27000
+ 17 26508
+ 26486 25
= 27002 27003
spec 26117 12481 26118
spec 27004 26958 27005
subst 26973 26975 26873 27001 27006
refl 26969
law 27008
subst 26972 26968 26873 27007 27009
+ 17 26501
+ 9195 25
= 27011 27012
spec 26117 64 26118
spec 27013 26959 27014
subst 26967 26969 26874 27010 27015
+ 2224 26951
+ 5 27017
+ 12492 26954
+ 17 27019
= 27020 25
= 27019 1
+ 2224 26950
+ 64 27023
+ 12492 26953
+ 9195 27025
= 27026 26501
= 27025 1
+ 2224 26643
+ 12481 27029
+ 12492 26645
+ 26486 27031
= 27032 26508
= 27031 1
+ 2224 26468
+ 12490 27035
+ 12492 26489
+ 12493 27037
= 27038 26515
spec 26539 26468 26540
refl 27036
law 27041
subst 27039 27035 26957 27040 27042
+ 12492 26515
+ 12493 26537
= 27044 27045
+ 9181 8
+ 9181 1
+ 5 27048
= 27047 27049
all 27050
spec 34 2224 3289
spec 27051 12490 27052
spec 27046 26468 27053
subst 27034 27036 26958 27043 27054
refl 27030
law 27056
subst 27033 27029 26958 27055 27057
+ 12492 26508
+ 26486 26537
= 27059 27060
spec 27051 12481 27052
spec 27061 26643 27062
subst 27028 27030 26959 27058 27063
refl 27024
law 27065
subst 27027 27023 26959 27064 27066
+ 12492 26501
+ 9195 26537
= 27068 27069
spec 27051 64 27052
spec 27070 26950 27071
subst 27022 27024 26960 27067 27072
refl 27018
law 27074
subst 27021 27017 26960 27073 27075
+ 26876 1
+ 17 26537
= 27077 27078
spec 25782 2224 25783
spec 27079 26951 27080
subst 26956 27018 26961 27076 27081
subst 26956 26961 26874 27016 27082
* 51 26525
* 26943 26525
+ 27084 27085
* 51 26876
* 26946 26876
+ 27087 27088
= 27089 1
+ 26525 27085
+ 26876 27088
= 27092 27077
= 27088 1
+ 12481 26468
+ 26830 27095
+ 26486 26489
+ 26832 27097
= 27098 1
+ 12490 27095
+ 64 27100
+ 12493 27097
+ 9195 27102
= 27103 26501
+ 12493 26508
+ 26486 26515
= 27105 27106
+ 9182 1
+ 5 27108
= 26578 27109
all 27110
spec 34 12490 3289
spec 27111 12481 27112
spec 27107 26468 27113
refl 27101
law 27115
subst 27104 27100 26950 27114 27116
spec 26835 27095 26836
subst 27099 27101 26951 27117 27118
* 1252 26525
+ 26840 27120
* 5 26876
* 8094 26876
+ 27122 27123
= 27124 1
+ 26830 27120
+ 26832 27123
= 27127 26833
= 27123 1
* 1252 5
* 1252 2224
+ 27130 27131
* 8094 17
* 8094 12492
+ 27133 27134
= 27135 1
+ 12481 27131
+ 26486 27134
= 27138 26508
= 27134 1
* 127 2224
* 1 27141
* 142 12492
* 5 27143
= 27144 59
= 27143 1
* 462 127
* 1801 142
= 27148 12527
refl 27147
law 27150
subst 27149 462 2224 12530 27151
= 1 27148
* 142 370
= 13444 27154
spec 12551 17 12552
spec 27155 127 27156
subst 27153 27147 27141 27157 27151
subst 27146 27147 26697 27152 27158
subst 27146 26697 26467 26702 27159
refl 27142
law 27161
subst 27145 27141 26467 27160 27162
spec 12537 2224 12538
subst 27140 27142 26468 27163 27164
refl 27137
law 27166
subst 27139 27131 26468 27165 27167
+ 1 27134
= 27135 27169
= 27133 1
* 5 161
= 27172 59
refl 11552
law 27174
subst 27173 163 12471 19234 27175
spec 12537 5 12538
subst 27171 11552 12481 27176 27177
refl 27132
law 27179
subst 27170 27130 12481 27178 27180
subst 27136 27137 27095 27168 27181
* 8094 25
+ 27133 12535
= 27183 27184
* 2214 8
* 2214 5
+ 27187 8096
= 27186 27188
all 27189
spec 74 1252 3289
spec 27190 5 27191
spec 27185 2224 27192
subst 27129 27132 27095 27182 27193
refl 27126
law 27195
subst 27128 27120 27095 27194 27196
+ 1 27123
= 27124 27198
refl 27121
law 27200
subst 27199 26840 26830 26845 27201
subst 27125 27126 27096 27197 27202
* 26946 1
+ 59 12535
= 27204 27205
spec 79 1252 25952
spec 27206 26525 27207
subst 27094 27121 27096 27203 27208
subst 27094 27096 26951 27119 27209
refl 27091
law 27211
subst 27093 27085 26951 27210 27212
+ 1 27088
= 27089 27214
= 27087 1
* 51 2224
+ 251 27217
* 51 12492
+ 17849 27219
= 27220 1
+ 5 27217
+ 17 27219
= 27223 25
spec 56 2224 3289
refl 27222
law 27226
subst 27224 27217 2224 27225 27227
+ 1 27219
= 27220 27229
spec 56 5 3289
refl 27218
law 27232
subst 27230 251 5 27231 27233
subst 27221 27222 26525 27228 27234
* 51 25
+ 17849 55
= 27236 27237
* 51 8
+ 251 55
= 27239 27240
all 27241
spec 74 51 3289
spec 27242 5 27243
spec 27238 2224 27244
subst 27216 27218 26525 27235 27245
refl 27086
law 27247
subst 27215 27084 26525 27246 27248
subst 27090 27091 26952 27213 27249
* 26947 1
+ 55 27204
= 27251 27252
spec 26038 26943 26039
spec 27253 26525 27254
subst 26949 27086 26952 27250 27255
subst 26949 26952 26874 27083 27256
* 26944 554
* 26947 1802
= 27259 27251
refl 27258
law 27261
subst 27260 554 26525 26852 27262
* 1 1802
= 26463 27264
= 770 1
+ 26943 51
+ 26946 51
= 27268 1
+ 51 1252
+ 1 27270
+ 5 328
+ 51 8
= 27272 27273
spec 34 1 3289
spec 33 51 27275
spec 27274 1252 27276
+ 1252 51
+ 1 27278
+ 8094 51
+ 5 27280
= 27281 8
+ 8094 1
+ 1 8094
= 27283 27284
spec 15 1252 3289
spec 27285 51 27286
refl 27279
law 27288
subst 27282 27278 27270 27287 27289
+ 26946 1
+ 5 27283
= 27291 27292
spec 22 1252 25824
spec 27293 51 27294
subst 27269 27279 27271 27290 27295
subst 27269 27271 26944 27277 27296
s 26943
= 1 27268
+ 26943 0
s 27300
+ 26946 0
s 27302
= 27303 208
add0 26943
law 27305
refl 27301
law 27307
subst 27304 27300 26943 27306 27308
addS 26943 0
law 27310
subst 27269 27301 27298 27309 27311
refl 27267
law 27313
subst 27299 27267 27298 27312 27314
= 770 208
= 672 1
* 19934 1
* 19979 5
= 27319 1
+ 55 370
+ 251 1811
= 27322 1
+ 1 370
+ 5 1811
= 27325 8
refl 27324
law 27327
subst 27326 370 1252 12543 27328
+ 1 1811
= 27322 27330
refl 27321
law 27332
subst 27331 55 1 16682 27333
subst 27323 27324 26943 27329 27334
* 19979 1
+ 55 1006
= 27336 27337
spec 26038 127 26039
spec 27338 1 27339
subst 27320 27321 26943 27335 27340
= 672 64
refl 417
law 27343
subst 27342 412 19934 26823 27344
subst 27317 27318 26943 27341 27345
refl 553
law 27347
subst 27316 417 26943 27346 27348
subst 27266 27298 27267 27315 27349
subst 27266 27267 26944 27297 27350
refl 555
law 27352
subst 27265 553 26944 27351 27353
subst 26942 27258 26945 27263 27354
subst 26942 26945 26874 27257 27355
refl 556
law 27357
subst 26941 555 26874 27356 27358
subst 26465 26875 26474 26940 27359
subst 26465 26474 560 26870 27360
gen 27361
gen 27362
gen 27363
gen 27364
mp 565 26462 27365
intro 27366
imp 532 25264
all 27368
imp 27369 89
all 27370
imp 27371 89
imp 219 27372
all 27373
spec 27373 1 3289
mp 107 27375 21909
intro 27376
imp 416 25264
all 27378
imp 27379 89
all 27380
imp 27381 89
imp 349 27382
imp 27373 27383
all 27384
imp 21632 543
all 27386
imp 27387 89
all 27388
imp 27389 89
imp 112 27390
ind 27373
s 17307
* 27393 1
* 271 0
s 27395
= 27394 27396
imp 27397 89
all 27398
imp 27399 89
imp 21632 27400
all 27401
spec 27388 0 3289
mp 27402 27403 21647
intro 27404
intro 27405
mp 27391 27392 27406
spec 24506 5 24507
mp 117 27408 24509
mp 349 27409 3289
mp 219 3289 27410
* 24000 17
s 27412
= 25274 27413
imp 27414 89
all 27415
imp 27416 89
imp 13640 27417
all 27418
imp 27419 89
all 27420
imp 27421 89
* 493 5
= 27423 25460
imp 27424 89
all 27425
imp 27426 89
imp 27427 89
all 27428
* 623 5
= 27430 25471
imp 27431 89
all 27432
imp 27433 89
imp 27434 89
all 27435
imp 27436 89
imp 1145 27437
imp 25407 27438
imp 23998 27439
imp 2926 27440
imp 17297 2582
imp 361 27442
all 27443
* 789 5
s 25496
= 27445 27446
imp 27447 89
all 27448
imp 27449 89
imp 27450 89
all 27451
imp 27452 89
imp 349 27453
imp 13627 27454
imp 27444 27455
imp 4017 27456
all 27457
imp 477 2306
imp 361 27459
all 27460
* 822 5
* 23308 1
s 27463
= 27462 27464
imp 27465 89
all 27466
imp 27467 89
imp 27468 89
all 27469
imp 27470 89
imp 349 27471
imp 488 27472
imp 27461 27473
imp 5406 27474
all 27475
all 27476
spec 509 127 3289
spec 27477 17 27478
spec 27458 17 27479
spec 27441 5 27480
mp 473 27481 3289
mp 484 27482 3289
spec 107 17 3289
mp 13525 27483 27484
mp 844 27485 3289
* 25601 17
s 27487
= 25629 27488
imp 27489 89
all 27490
imp 27491 89
imp 21282 27492
all 27493
imp 27494 89
all 27495
imp 27496 89
= 7 893
imp 27498 89
all 27499
imp 27500 89
* 24257 1
* 24288 17
s 27503
= 27502 27504
imp 27505 89
all 27506
imp 27507 89
imp 27501 27508
all 27509
imp 27510 89
all 27511
imp 27512 89
* 142 27488
+ 27514 17
* 25601 27515
s 27516
= 25629 27517
imp 27518 89
all 27519
imp 27520 89
imp 21282 27521
all 27522
* 17 25460
+ 27524 1
spec 27511 27525 3289
* 822 1
= 27527 5
imp 27528 89
all 27529
imp 27530 89
s 25704
* 25323 27532
* 127 27532
+ 27534 5
* 24000 27535
s 27536
= 1 27517
* 25601 1
s 27539
* 142 27540
+ 27541 1
* 25601 27542
s 27543
* 25603 27540
= 27544 27545
* 24288 1
s 27547
* 5 27548
+ 27549 1
* 24288 27550
s 27551
* 24288 5
s 27553
* 27554 27548
= 27552 27555
all 27556
spec 520 24000 3289
spec 27557 127 27558
spec 27546 5 27559
refl 27537
law 27561
subst 27538 27537 27533 27560 27562
imp 1858 89
* 25603 27488
= 25629 27565
imp 27566 89
all 27567
imp 27568 89
* 24288 285
s 27570
= 27527 27571
imp 27572 89
all 27573
imp 27574 89
* 27571 5
= 27527 27576
imp 27577 89
all 27578
imp 27579 89
imp 27575 27580
= 25553 17
imp 27582 89
all 27583
imp 27584 89
= 25553 69
imp 27586 89
all 27587
imp 27588 89
imp 27585 27589
all 27590
* 208 621
s 27592
spec 381 27593 3289
spec 27591 25323 27594
spec 27581 27532 27595
= 27502 27571
imp 27597 89
all 27598
imp 27599 89
imp 2930 27600
spec 27601 1 3289
spec 225 1 3289
spec 224 142 27603
spec 246 142 13641
mp 21282 27605 3289
mp 17887 27604 27606
mp 27564 27607 3289
mp 1810 27602 27608
mp 25633 27596 27609
mp 27569 3289 27610
intro 27611
* 24288 127
s 27613
* 27571 27614
= 27502 27615
imp 27616 89
all 27617
imp 27618 89
subst 9950 1 142 3289 10046
* 893 794
s 27621
* 27622 1
= 27623 5
imp 27624 89
all 27625
imp 27626 89
* 27532 25323
= 1 27565
* 25603 1
* 1 25603
= 27630 27631
spec 66 25323 3289
spec 27632 27532 27633
refl 27533
law 27635
subst 27629 27533 27628 27634 27636
* 23278 1
= 27638 27488
imp 27639 89
all 27640
imp 27641 89
= 27623 27614
imp 27643 89
all 27644
imp 27645 89
* 27614 5
= 27623 27647
imp 27648 89
all 27649
imp 27650 89
imp 27646 27651
* 1457 827
s 27653
* 27654 1
= 27655 17
imp 27656 89
all 27657
imp 27658 89
= 27655 69
imp 27660 89
all 27661
imp 27662 89
imp 27659 27663
all 27664
spec 381 23249 3289
spec 27665 27532 27666
spec 27652 25323 27667
* 23249 17
= 27669 27532
spec 27640 17 3289
mp 27670 27671 3289
intro 27672
mp 27642 27668 27673
subst 27627 27628 27533 27637 27674
subst 27619 142 1 27620 27675
mp 27569 3289 27676
intro 27677
mp 27564 27612 27678
intro 27679
dne 27680
subst 27531 27533 27537 27563 27681
intro 27682
gen 27683
mp 27523 27526 27684
intro 27685
mp 27513 3289 27686
intro 27687
gen 27688
mp 27426 3289 27689
intro 27690
dne 27691
mp 27497 3289 27692
intro 27693
gen 27694
mp 27429 27486 27695
intro 27696
dne 27697
mp 27422 3289 27698
intro 27699
gen 27700
mp 27371 27411 27701
intro 27702
dne 27703
intro 27704
intro 27705
gen 27706
mp 27385 27407 27707
mp 27374 27377 27708
intro 27709
intro 27710
gen 27711
gen 27712
mp 552 27367 27713
intro 27714
s 163
* 17 27716
+ 27717 5
* 127 27718
s 27719
= 27720 1
* 17 17
* 5 27722
* 1 27723
+ 1539 9195
+ 27724 27725
+ 51 27726
s 462
* 27728 27716
= 1 27729
= 27729 1
+ 51 9195
+ 51 1539
* 27732 27733
+ 51 2224
+ 51 12471
* 27735 27736
= 27737 1
+ 27724 9195
+ 27733 27739
* 5 26467
+ 27741 2224
+ 27736 27742
= 27743 1
+ 1539 27739
+ 51 27745
+ 12471 27742
+ 51 27747
= 27748 328
+ 27741 1
+ 12471 27750
+ 12471 1
+ 27741 27752
= 27751 27753
+ 2219 8
+ 2219 1
+ 5 27756
= 27755 27757
all 27758
spec 34 1539 3289
spec 27759 27724 27760
spec 27754 9195 27761
refl 27746
law 27763
subst 27749 27745 27726 27762 27764
+ 27736 1
+ 51 27752
= 27766 27767
+ 26034 1
= 27769 27273
all 27770
spec 23 51 3289
spec 27771 1539 27772
spec 27768 27739 27773
subst 27744 27746 27727 27765 27774
* 51 27733
* 9195 27733
+ 27776 27777
* 51 27736
* 2224 27736
+ 27779 27780
= 27781 1
+ 27733 27777
+ 27736 27780
= 27784 27766
= 27780 1
+ 9195 27724
+ 2224 1
+ 1 2224
= 27788 27789
spec 15 9195 3289
spec 27790 27724 27791
* 9195 1539
+ 26760 27793
* 2224 51
* 2224 12471
+ 27795 27796
= 27797 1
+ 9195 27793
+ 2224 27796
= 27800 27788
= 27796 1
* 1 27722
* 5 27803
* 5 26466
* 17 27805
= 27806 1
* 64 27722
spec 12499 27722 12501
* 59 27722
* 69 26466
* 1 26466
= 27811 27812
refl 27810
law 27814
subst 27813 59 64 12509 27815
= 1 27811
spec 84 27722 12514
subst 27817 27810 27804 27818 27815
subst 27807 27810 27808 27816 27819
subst 27807 27808 27724 27809 27820
* 17 1539
* 5 27822
* 127 12471
* 17 27824
= 27825 70
= 27824 1
* 1539 17
spec 13470 17 13471
* 70 17
* 163 127
= 27831 1252
refl 27830
law 27833
subst 27832 70 1539 13111 27834
= 1 27831
spec 8101 17 13480
subst 27836 27830 27822 27837 27834
subst 27827 27830 27828 27835 27838
subst 27827 27828 27803 27829 27839
refl 27823
law 27841
subst 27826 27822 27803 27840 27842
spec 9199 1539 9200
subst 27802 27823 27804 27843 27844
subst 27802 27804 27724 27821 27845
refl 27799
law 27847
subst 27801 27793 27724 27846 27848
+ 1 27796
= 27797 27850
spec 53 9195 3289
refl 27794
law 27853
subst 27851 26760 9195 27852 27854
subst 27798 27799 27787 27849 27855
* 2224 328
+ 27795 9197
= 27857 27858
* 12492 8
+ 13462 13490
= 27860 27861
all 27862
spec 74 9195 3289
spec 27863 51 27864
spec 27859 1539 27865
subst 27786 27794 27787 27856 27866
subst 27786 27787 27739 27792 27867
refl 27783
law 27869
subst 27785 27777 27739 27868 27870
+ 1 27780
= 27781 27872
= 27779 1
* 51 51
* 51 1539
+ 27875 27876
* 51 12471
+ 27875 27878
= 27879 1
+ 51 27876
+ 51 27878
= 27882 328
spec 56 1539 3289
refl 27881
law 27885
subst 27883 27876 1539 27884 27886
+ 1 27878
= 27879 27888
spec 56 51 3289
refl 27877
law 27891
subst 27889 27875 51 27890 27892
subst 27880 27881 27733 27887 27893
* 51 328
+ 27875 55
= 27895 27896
spec 27242 51 27243
spec 27897 1539 27898
subst 27874 27877 27733 27894 27899
refl 27778
law 27901
subst 27873 27776 27733 27900 27902
subst 27782 27783 27740 27871 27903
* 27735 1
+ 55 9197
= 27905 27906
spec 26038 9195 26039
spec 27907 27733 27908
subst 27738 27778 27740 27904 27909
subst 27738 27740 27727 27775 27910
* 27732 511
* 27735 27716
= 27913 27905
= 27716 1
+ 1539 51
+ 1 12471
= 27752 27917
spec 15 1539 3289
spec 27918 51 27919
s 1539
+ 12471 51
= 1 27922
= 27922 1
s 16860
+ 12471 0
s 27926
= 27927 208
refl 27925
law 27929
subst 27928 16860 1539 16862 27930
addS 1539 0
law 27932
subst 27924 27925 27921 27931 27933
refl 27916
law 27935
subst 27923 27916 27921 27934 27936
= 27716 208
refl 511
law 27939
subst 27938 70 1539 13111 27940
subst 27915 27921 27916 27937 27941
subst 27915 27916 27733 27920 27942
refl 27912
law 27944
subst 27914 511 27733 27943 27945
* 1 27716
= 27729 27947
= 27728 1
+ 9195 51
spec 27790 51 27791
s 9195
+ 2224 51
= 1 27953
= 27953 1
+ 9195 0
s 27956
+ 2224 0
s 27958
= 27959 208
add0 9195
law 27961
refl 27957
law 27963
subst 27960 27956 9195 27962 27964
addS 9195 0
law 27966
subst 27955 27957 27952 27965 27967
refl 27950
law 27969
subst 27954 27950 27952 27968 27970
= 27728 208
refl 516
law 27973
subst 27972 69 9195 9208 27974
subst 27949 27952 27950 27971 27975
subst 27949 27950 27732 27951 27976
refl 517
law 27978
subst 27948 516 27732 27977 27979
subst 27731 27912 27734 27946 27980
subst 27731 27734 27727 27911 27981
subst 27730 517 27727 27982 27979
+ 27726 51
+ 12471 2224
+ 27741 27985
+ 27986 51
= 27987 1
+ 51 27725
+ 27724 27989
+ 27741 328
+ 51 27750
= 27991 27992
* 17 26488
+ 27994 8
+ 27994 1
+ 5 27996
= 27995 27997
all 27998
spec 34 27724 3289
spec 27999 51 28000
spec 27993 27725 28001
+ 27725 51
+ 27724 28003
+ 27985 51
+ 27741 28005
= 28006 27750
= 28005 1
+ 1539 27732
+ 12471 328
= 28010 27767
spec 27759 51 27760
spec 28011 9195 28012
+ 1539 27950
+ 12471 27953
= 28015 27752
refl 28014
law 28017
subst 28016 27950 27732 27951 28018
+ 27985 1
+ 12471 27788
= 28020 28021
+ 2219 5
+ 28023 1
= 28024 27755
all 28025
spec 23 1539 3289
spec 28026 9195 28027
spec 28022 51 28028
subst 28008 28014 28009 28019 28029
subst 28008 28009 27989 28013 28030
refl 28004
law 28032
subst 28007 28003 27989 28031 28033
+ 27986 1
+ 27741 28020
= 28035 28036
+ 27994 5
+ 28038 1
= 28039 27995
all 28040
spec 23 27724 3289
spec 28041 27725 28042
spec 28037 51 28043
subst 27988 28004 27990 28034 28044
subst 27988 27990 27727 28002 28045
s 27726
= 1 27987
+ 27726 0
s 28049
+ 27986 0
s 28051
= 28052 208
add0 27726
law 28054
refl 28050
law 28056
subst 28053 28049 27726 28055 28057
addS 27726 0
law 28059
subst 27988 28050 28047 28058 28060
refl 27984
law 28062
subst 28048 27984 28047 28061 28063
= 27720 208
= 27719 1
* 1 9195
+ 28067 5
+ 1 28068
* 17 28069
+ 12487 17
+ 5 28071
* 127 28072
= 28073 1
* 17 28068
+ 70 28075
* 127 28071
+ 163 28077
= 28078 1
+ 1539 28075
+ 12471 28077
= 28081 27752
= 28077 1
* 17 28067
+ 28084 69
* 127 12487
+ 28086 462
= 28087 1
+ 27724 69
+ 27741 462
= 28090 27750
refl 28089
law 28092
subst 28091 69 9195 9208 28093
+ 1 462
= 28087 28095
= 28086 1
* 17 9195
* 1 28098
* 5 27141
= 28100 59
= 27141 1
* 9195 17
spec 9199 17 9200
* 69 17
= 27147 1252
refl 28105
law 28107
subst 28106 69 9195 9208 28108
= 1 27147
spec 9214 17 9220
subst 28110 28105 28098 28111 28108
subst 28102 28105 28103 28109 28112
subst 28102 28103 27723 28104 28113
refl 28099
law 28115
subst 28101 28098 27723 28114 28116
* 1539 9195
spec 13470 9195 13471
* 70 9195
* 163 2224
= 28121 12490
refl 28120
law 28123
subst 28122 70 1539 13111 28124
= 1 28121
spec 8101 9195 13480
subst 28126 28120 28084 28127 28124
subst 28097 28120 28118 28125 28128
subst 28097 28118 28099 28119 28129
subst 28097 28099 27724 28117 28130
refl 28085
law 28132
subst 28096 28084 27724 28131 28133
subst 28088 28089 27739 28094 28134
+ 12487 1
* 127 28136
+ 28086 370
= 28137 28138
spec 26675 28067 26676
spec 28139 5 28140
subst 28083 28085 27739 28135 28141
refl 28080
law 28143
subst 28082 28075 27739 28142 28144
+ 1 28077
= 28078 28146
refl 28076
law 28148
subst 28147 70 1539 13111 28149
subst 28079 28080 27745 28145 28150
spec 26675 1 26676
spec 25889 28068 28152
subst 28074 28076 27745 28151 28153
subst 28074 27745 27726 27762 28154
= 27719 370
= 27718 1
+ 28068 1
+ 28071 5
= 28159 1
+ 28067 13
+ 12487 8
+ 5 28136
= 28162 28163
* 17 12492
+ 28165 8
+ 28165 1
+ 5 28167
= 28166 28168
all 28169
spec 34 28067 3289
spec 28170 1 28171
spec 28164 5 28172
+ 28067 8
+ 12487 18
= 28175 28136
refl 28174
law 28177
subst 28176 8 13 15735 28178
+ 28071 1
+ 12487 25
= 28180 28181
+ 28165 5
+ 28183 1
= 28184 28166
all 28185
spec 23 28067 3289
spec 28186 5 28187
spec 28182 1 28188
subst 28160 28174 28161 28179 28189
subst 28160 28161 28069 28173 28190
= 27718 13
= 27717 1
* 5 27733
* 17 27736
= 28195 1
+ 5 28067
spec 14133 28067 14134
* 5 1539
+ 25874 28199
* 17 12471
+ 13024 28201
= 28202 1
+ 5 28199
+ 17 28201
= 28205 25
= 28201 1
* 64 17
spec 12499 17 12501
* 59 17
* 69 127
= 28211 1252
refl 28210
law 28213
subst 28212 59 64 12509 28214
= 1 28211
spec 84 17 12514
subst 28216 28210 28199 28217 28214
subst 28207 28210 28208 28215 28218
subst 28207 28208 28067 28209 28219
refl 28204
law 28221
subst 28206 28199 28067 28220 28222
+ 1 28201
= 28202 28224
refl 28200
law 28226
subst 28225 25874 5 19724 28227
subst 28203 28204 28197 28223 28228
spec 25905 1539 25906
subst 28196 28200 28197 28229 28230
subst 28196 28197 28068 28198 28231
= 27717 70
refl 512
law 28234
subst 28233 511 27733 27943 28235
subst 28193 28194 28068 28232 28236
refl 513
law 28238
subst 28192 512 28068 28237 28239
subst 28157 28158 28069 28191 28240
refl 514
law 28242
subst 28156 513 28069 28241 28243
subst 28066 28070 27726 28155 28244
refl 515
law 28246
subst 28065 514 27726 28245 28247
subst 27721 28047 27984 28064 28248
subst 27721 27984 27727 28046 28249
subst 27721 27727 517 27983 28250
gen 28251
gen 28252
gen 28253
mp 521 27715 28254
intro 28255
* 22636 5
* 23249 1
s 28258
= 28257 28259
imp 28260 89
all 28261
imp 28262 89
imp 28263 89
all 28264
imp 28265 89
= 58 285
imp 28267 89
all 28268
spec 23997 208 3289
spec 356 1 3289
mp 356 28270 28271
= 128 142
imp 28273 89
all 28274
imp 28275 89
spec 13648 127 13661
+ 208 5
= 28278 17
spec 530 5 3289
+ 6 17
= 28281 1
+ 51 13
+ 183 5
= 1 28284
= 28284 1
+ 19932 5
= 28287 1
+ 51 18
= 28289 328
refl 27273
law 28291
subst 28290 8 13 15735 28292
+ 19932 1
+ 51 25
= 28294 28295
spec 27771 5 27772
spec 28296 1 28297
subst 28288 27273 28283 28293 28298
= 28284 13
= 183 1
spec 14133 51 14134
= 1 19952
= 19952 1
= 19957 208
refl 21809
law 28306
subst 28305 14813 5 14815 28307
addS 5 0
law 28309
subst 28304 21809 6 28308 28310
refl 21805
law 28312
subst 28303 21805 6 28311 28313
subst 28301 21805 26034 28302 28314
refl 7
law 28316
subst 28300 6 26034 28315 28317
subst 28286 27769 28283 28299 28318
subst 28285 7 28283 28319 28317
+ 328 5
spec 27771 1 27772
spec 27770 5 28322
= 28281 42
refl 28278
law 28325
subst 28324 208 328 21829 28326
subst 28282 28321 28283 28323 28327
subst 28282 28283 7 28320 28328
subst 28282 7 17 3289 28329
mp 28279 28280 28330
intro 28331
mp 532 28277 28332
mp 28276 28333 3289
mp 1145 28272 28334
* 24139 5
s 27638
= 28336 28337
imp 28338 89
all 28339
imp 28340 89
imp 28341 89
all 28342
imp 28343 89
* 22636 1
* 22635 22635
* 22635 28346
s 28347
= 28345 28348
imp 28349 89
all 28350
= 328 22635
imp 28352 89
all 28353
imp 28354 89
spec 460 489 3289
= 328 672
imp 28357 89
all 28358
imp 28359 89
imp 361 28360
imp 17243 28361
spec 368 183 3289
spec 28362 285 28363
mp 17239 28364 25438
mp 4017 28365 3289
mp 28355 28356 28366
* 667 794
s 28368
* 28369 5
s 27623
= 28370 28371
imp 28372 89
all 28373
imp 28374 89
imp 28375 89
all 28376
imp 28377 89
* 322 17
* 322 24138
* 28379 28380
+ 28381 5
* 24139 28382
= 28383 28337
imp 28384 89
all 28385
imp 28386 89
* 412 22635
* 8385 28388
+ 28389 1
spec 28376 28390 3289
* 22636 28390
* 23249 28389
s 28393
= 28392 28394
spec 28385 28389 3289
= 28383 1
* 22636 28389
+ 28398 28345
* 24139 28381
+ 28400 28336
= 28401 1
+ 28398 28348
* 24138 24138
* 24138 28404
s 28405
+ 28400 28406
= 28407 1
* 622 28389
s 28409
+ 28398 28410
* 23187 28381
s 28412
+ 28400 28413
= 28414 1
+ 22636 622
* 28416 28389
s 28417
+ 24139 23187
* 28419 28381
s 28420
* 1 28381
s 28422
= 28421 28423
= 1 23278
= 23278 1
+ 412 183
* 28427 621
s 28428
+ 322 412
* 28430 628
s 28431
= 28432 1
+ 22635 622
s 28434
= 1 28419
+ 24139 1
+ 24138 1
s 28438
= 28437 28439
spec 11 22635 3289
spec 28440 622 28441
refl 28416
law 28443
subst 28436 28416 28435 28442 28444
= 28432 208
* 28430 1
+ 675 417
= 28447 28448
+ 667 5
* 28450 1
+ 24724 59
= 28451 28452
all 28453
spec 80 412 3289
spec 28454 183 28455
spec 28449 621 28456
refl 28429
law 28458
subst 28446 28428 28434 28457 28459
subst 28433 28435 28416 28445 28460
s 14907
= 23278 28462
+ 412 17
s 28464
= 1 28430
addS 412 17
law 28467
refl 28427
law 28469
subst 28466 28427 28465 28468 28470
= 667 208
+ 322 127
= 1 28473
refl 28464
law 28475
subst 28474 28464 142 3289 28476
refl 322
law 28478
subst 28472 142 28464 28477 28479
subst 26045 28465 28427 28471 28480
refl 23249
law 28482
subst 28463 322 28427 28481 28483
subst 28426 28429 28416 28461 28484
subst 28425 23249 28416 28485 28483
refl 28418
law 28487
subst 28424 28416 23249 28486 28488
+ 28398 28409
s 28490
+ 28400 28412
s 28492
= 28493 208
= 1 28420
* 28419 1
* 24139 1
* 23187 1
+ 28497 28498
= 28496 28499
+ 28369 5
* 28501 1
* 28369 1
+ 28503 59
= 28502 28504
all 28505
spec 80 22636 3289
spec 28506 622 28507
spec 28500 28389 28508
refl 28417
law 28510
subst 28495 28417 28490 28509 28511
refl 28491
law 28513
subst 28494 28490 28417 28512 28514
addS 28398 28409
law 28516
subst 28415 28491 28418 28515 28517
subst 28415 28418 28394 28489 28518
+ 28400 208
= 28407 28520
= 1 28412
= 28412 1
* 183 8385
* 621 28388
* 28524 28525
* 628 28380
* 1 28527
= 28528 28405
* 412 28379
= 1 28530
= 28530 1
* 412 17319
* 412 17
* 322 28534
= 28535 675
refl 28533
law 28537
subst 28536 17319 621 3289 28538
+ 12487 12471
+ 9195 28540
+ 5 28541
= 1 28535
= 28535 1
+ 5 9195
* 19934 28545
* 19979 26469
= 28547 1
+ 28545 28540
+ 26469 1
+ 17 27788
= 28550 28551
spec 25782 9195 25783
spec 28552 28540 28553
* 51 28545
* 127 28545
+ 28555 28556
* 51 26469
* 142 26469
+ 28558 28559
= 28560 1
+ 28545 28556
+ 26469 28559
= 28563 28550
= 28559 1
+ 12471 12487
+ 1 2219
= 27756 28567
spec 15 12471 3289
spec 28568 12487 28569
* 127 9195
+ 163 28571
* 142 2224
+ 161 28573
= 28574 1
+ 12471 28571
+ 2219 28573
= 28577 27756
= 28573 1
* 5 462
* 17 1801
= 28581 70
refl 28580
law 28583
subst 28582 462 2224 12530 28584
* 12471 17
spec 12564 17 12565
* 163 17
* 161 127
= 28589 1252
refl 28588
law 28591
subst 28590 163 12471 19234 28592
= 1 28589
spec 19240 17 19241
subst 28594 28588 28571 28595 28592
subst 28579 28588 28586 28593 28596
subst 28579 28586 28580 28587 28597
subst 28579 28580 12487 28585 28598
refl 28576
law 28600
subst 28578 28571 12487 28599 28601
+ 1 28573
= 28574 28603
refl 28572
law 28605
subst 28604 163 12471 19234 28606
subst 28575 28576 28566 28602 28607
* 142 25
+ 161 1006
= 28609 28610
* 285 8
+ 2033 1444
= 28612 28613
all 28614
spec 74 127 3289
spec 28615 5 28616
spec 28611 9195 28617
subst 28565 28572 28566 28608 28618
subst 28565 28566 28540 28570 28619
refl 28562
law 28621
subst 28564 28556 28540 28620 28622
+ 1 28559
= 28560 28624
= 28558 1
* 51 9195
+ 251 28627
+ 17849 27217
= 28629 1
+ 5 28627
+ 17 27217
= 28632 25
spec 56 9195 3289
refl 28631
law 28635
subst 28633 28627 9195 28634 28636
+ 1 27217
= 28629 28638
refl 28628
law 28640
subst 28639 251 5 27231 28641
subst 28630 28631 28545 28637 28642
spec 27238 9195 27244
subst 28626 28628 28545 28643 28644
refl 28557
law 28646
subst 28625 28555 28545 28645 28647
subst 28561 28562 28549 28623 28648
spec 27338 28545 27339
subst 28548 28557 28549 28649 28650
subst 28548 28549 28542 28554 28651
* 19934 17319
* 19979 28534
= 28654 27336
= 28534 1
* 19932 5
* 19934 17
= 28658 1
+ 251 69
+ 17849 462
= 28661 1
+ 5 69
+ 17 462
= 28664 25
refl 28663
law 28666
subst 28665 69 9195 9208 28667
= 28661 28095
refl 28660
law 28670
subst 28669 251 5 27231 28671
subst 28662 28663 28545 28668 28672
= 27318 27321
spec 26038 17 26039
spec 28674 5 28675
subst 28659 28660 28545 28673 28676
= 28534 1539
refl 17319
law 28679
subst 28678 183 19932 19969 28680
subst 28656 28657 28545 28677 28681
refl 28653
law 28683
subst 28655 17319 28545 28682 28684
* 1 28534
= 28535 28686
subst 28687 412 19934 26823 28538
subst 28544 28653 28546 28685 28688
subst 28544 28546 28542 28652 28689
subst 28543 28533 28542 28690 28538
+ 5 12471
* 19932 28692
+ 17 2219
* 19934 28694
= 28695 1
+ 9195 12487
+ 28692 28697
+ 2224 28165
+ 28694 28699
= 28700 1
+ 12471 28697
+ 5 28702
+ 2219 28699
+ 17 28704
= 28705 25
= 28704 1
+ 9195 28566
+ 2219 28165
+ 2224 28709
= 28710 27788
refl 28708
law 28712
subst 28711 28566 28540 28570 28713
+ 2219 27788
+ 2224 27756
= 28715 28716
+ 901 8
+ 901 1
+ 5 28719
= 28718 28720
all 28721
spec 34 12471 3289
spec 28722 9195 28723
spec 28717 12487 28724
subst 28707 28708 28541 28714 28725
refl 28703
law 28727
subst 28706 28702 28541 28726 28728
+ 28694 1
+ 17 27756
= 28730 28731
spec 25782 12471 25783
spec 28732 28697 28733
subst 28701 28703 28542 28729 28734
* 51 28692
* 17 28692
+ 28736 28737
* 51 28694
* 127 28694
+ 28739 28740
= 28741 1
+ 28692 28737
+ 28694 28740
= 28744 28730
= 28740 1
+ 69 28201
* 127 2219
+ 462 28748
= 28749 1
+ 9195 28201
+ 2224 28748
= 28752 27788
= 28748 1
* 9195 127
spec 9199 127 9200
* 462 142
= 28757 12527
refl 28211
law 28759
subst 28758 69 9195 9208 28760
= 1 28757
spec 9214 127 9220
subst 28762 28211 28201 28763 28760
subst 28754 28211 28755 28761 28764
subst 28754 28755 12487 28756 28765
refl 28751
law 28767
subst 28753 28201 12487 28766 28768
+ 1 28748
= 28749 28770
refl 28747
law 28772
subst 28771 69 9195 9208 28773
subst 28750 28751 28697 28769 28774
* 127 25
+ 462 370
= 28776 28777
spec 26675 5 26676
spec 28778 12471 28779
subst 28746 28747 28697 28775 28780
refl 28743
law 28782
subst 28745 28737 28697 28781 28783
+ 1 28740
= 28741 28785
= 28739 1
+ 251 27878
* 51 2219
+ 17849 28789
= 28790 1
+ 5 27878
+ 17 28789
= 28793 25
spec 56 12471 3289
refl 28792
law 28796
subst 28794 27878 12471 28795 28797
+ 1 28789
= 28790 28799
refl 28788
law 28801
subst 28800 251 5 27231 28802
subst 28791 28792 28692 28798 28803
spec 27238 12471 27244
subst 28787 28788 28692 28804 28805
refl 28738
law 28807
subst 28786 28736 28692 28806 28808
subst 28742 28743 28698 28784 28809
spec 28674 28692 28675
subst 28696 28738 28698 28810 28811
subst 28696 28698 28542 28735 28812
* 19932 8385
* 19934 28379
= 28815 27318
= 28379 1
* 19934 5
* 19979 17
= 28819 1
+ 251 163
+ 17849 161
= 28822 1
+ 5 163
+ 17 161
= 28825 25
refl 28824
law 28827
subst 28826 163 12471 19234 28828
+ 1 161
= 28822 28830
refl 28821
law 28832
subst 28831 251 5 27231 28833
subst 28823 28824 28692 28829 28834
spec 27338 5 27339
subst 28820 28821 28692 28835 28836
= 28379 1539
refl 8385
law 28839
subst 28838 412 19934 26823 28840
subst 28817 28818 28692 28837 28841
refl 28814
law 28843
subst 28816 8385 28692 28842 28844
* 1 28379
= 28530 28846
refl 28524
law 28848
subst 28847 183 19932 19969 28849
subst 28532 28814 28693 28845 28850
subst 28532 28693 28542 28813 28851
subst 28532 28542 28533 28691 28852
subst 28532 28533 22635 28539 28853
subst 28531 28524 22635 28854 28849
* 24138 1
= 28856 28405
= 1 28527
= 28527 1
* 621 412
* 28860 22635
* 628 322
* 28862 24138
* 1 24138
= 28863 28864
spec 14908 412 14909
refl 28861
law 28867
subst 28865 28860 22635 28866 28868
= 1 28863
* 28862 1
* 628 675
= 28871 28872
spec 14931 412 14932
spec 28873 22635 28874
subst 28870 28861 28525 28875 28868
subst 28859 28861 28346 28869 28876
refl 28525
law 28878
subst 28858 28525 28346 28877 28879
refl 28347
law 28881
subst 28857 28346 28525 28880 28882
subst 28529 22635 28524 28855 28883
* 28379 1
* 23187 28885
* 28530 2358
= 28886 28887
* 23233 59
* 672 3083
= 28889 28890
all 28891
* 20539 59
* 967 70
= 28893 28894
all 28895
all 28896
spec 468 183 3289
spec 28897 621 28898
spec 28892 8385 28899
spec 28888 28388 28900
subst 28523 28526 28347 28884 28901
refl 28409
law 28903
subst 28522 28409 28347 28902 28904
refl 28403
law 28906
subst 28521 28347 28409 28905 28907
subst 28408 28411 28394 28519 28908
+ 28400 1
= 28401 28910
refl 28399
law 28912
subst 28911 28345 28348 3289 28913
subst 28402 28403 28394 28909 28914
+ 28381 1
* 24139 28916
+ 28400 28497
= 28917 28918
* 28369 8
+ 28370 28503
= 28920 28921
all 28922
spec 74 22636 3289
spec 28923 28389 28924
spec 28919 1 28925
subst 28397 28399 28394 28915 28926
mp 28395 28396 28927
intro 28928
mp 28387 28391 28929
intro 28930
mp 28378 3289 28931
intro 28932
gen 28933
mp 28351 28367 28934
intro 28935
dne 28936
mp 28344 3289 28937
intro 28938
gen 28939
mp 28269 28335 28940
intro 28941
dne 28942
mp 28266 3289 28943
intro 28944
gen 28945
mp 348 3289 28946
intro 28947
dne 28948
intro 28949
intro 28950
intro 28951
intro 28952
gen 28953
gen 28954
gen 28955
gen 28956
mp 510 28256 28957
intro 28958
* 1801 69
= 28960 1
* 127 83
* 127 69
* 142 28963
= 28964 1
* 127 12498
* 161 163
= 1 28967
spec 19240 70 19241
refl 464
law 28970
subst 28968 464 28966 28969 28971
= 28964 1006
= 28963 1
* 17 163
= 1 28975
= 28975 1
= 28975 70
refl 12498
law 28979
subst 28978 70 1539 13111 28980
subst 28977 28199 28067 28220 28981
subst 28976 12498 28067 28982 28980
* 17 64
= 28571 1
= 28580 59
refl 2454
law 28987
subst 28986 69 9195 9208 28988
* 1539 5
spec 13470 5 13471
* 70 5
= 28588 1539
refl 28992
law 28994
subst 28993 70 1539 13111 28995
= 1 28588
spec 8101 5 13480
subst 28997 28992 28984 28998 28995
subst 28985 28992 28990 28996 28999
subst 28985 28990 2454 28991 29000
subst 28985 2454 28067 28989 29001
= 28963 370
refl 83
law 29004
subst 29003 59 64 12509 29005
subst 28974 28984 28067 29002 29006
subst 28974 28067 12498 28983 29007
refl 28962
law 29009
subst 28973 83 12498 29008 29010
subst 28965 28966 464 28972 29011
spec 27155 59 27156
subst 28961 28962 464 29012 29013
gen 29014
gen 29015
gen 29016
gen 29017
mp 469 28959 29018
intro 29019
* 17 27722
s 29021
= 17322 29022
imp 29023 89
all 29024
imp 29025 89
s 59
* 6 29027
= 29028 455
spec 29024 29027 3289
s 64
* 208 29031
* 1 1
* 1 29033
s 29034
= 29032 29035
* 6 5
s 29037
* 22869 29038
= 29039 1
+ 29033 29034
+ 29033 29041
+ 29033 29042
+ 1 29043
+ 1 29044
+ 1 29045
+ 51 29046
+ 51 29047
* 208 208
* 208 29049
s 29050
* 6 6
* 6 29052
s 29053
= 1 29054
= 29054 1
+ 29047 51
+ 453 454
+ 453 29058
+ 453 29059
+ 5 29060
+ 5 29061
+ 5 29062
+ 51 29063
+ 29064 51
= 29065 1
+ 29046 51
+ 51 29067
+ 29063 51
+ 51 29069
= 29070 328
= 29069 1
+ 51 29045
+ 1 29073
spec 27274 29045 27276
+ 29045 51
+ 1 29076
+ 29062 51
+ 5 29078
= 29079 8
= 29078 1
+ 51 29044
+ 1 29082
spec 27274 29044 27276
+ 29044 51
+ 1 29085
+ 29061 51
+ 5 29087
= 29088 8
= 29087 1
+ 51 29043
+ 1 29091
spec 27274 29043 27276
+ 29043 51
+ 1 29094
+ 29060 51
+ 5 29096
= 29097 8
= 29096 1
+ 51 29042
+ 29033 29100
+ 453 328
+ 453 1
+ 51 29103
= 29102 29104
+ 27722 8
+ 27722 1
+ 5 29107
= 29106 29108
all 29109
spec 34 29033 3289
spec 29110 51 29111
spec 29105 29042 29112
+ 29042 51
+ 29033 29114
+ 29059 51
+ 453 29116
= 29117 29103
= 29116 1
+ 51 29041
+ 29033 29120
spec 29105 29041 29112
+ 29041 51
+ 29033 29123
+ 29058 51
+ 453 29125
= 29126 29103
= 29125 1
+ 51 29034
+ 29033 29129
spec 29105 29034 29112
+ 29034 51
+ 29033 29132
+ 454 51
+ 453 29134
= 29135 29103
+ 454 1
+ 1 454
= 29137 29138
spec 15 29034 3289
spec 29139 51 29140
refl 29133
law 29142
subst 29136 29132 29129 29141 29143
+ 29058 1
+ 453 29137
= 29145 29146
+ 27722 5
+ 29148 1
= 29149 29106
all 29150
spec 23 29033 3289
spec 29151 29034 29152
spec 29147 51 29153
subst 29128 29133 29130 29144 29154
subst 29128 29130 29120 29131 29155
refl 29124
law 29157
subst 29127 29123 29120 29156 29158
+ 29059 1
+ 453 29145
= 29160 29161
spec 29151 29041 29152
spec 29162 51 29163
subst 29119 29124 29121 29159 29164
subst 29119 29121 29100 29122 29165
refl 29115
law 29167
subst 29118 29114 29100 29166 29168
+ 29060 1
+ 453 29160
= 29170 29171
spec 29151 29042 29152
spec 29172 51 29173
subst 29099 29115 29101 29169 29174
subst 29099 29101 29091 29113 29175
refl 29095
law 29177
subst 29098 29094 29091 29176 29178
+ 29061 1
+ 5 29170
= 29180 29181
spec 22 29043 25824
spec 29182 51 29183
subst 29090 29095 29092 29179 29184
subst 29090 29092 29082 29093 29185
refl 29086
law 29187
subst 29089 29085 29082 29186 29188
+ 29062 1
+ 5 29180
= 29190 29191
spec 22 29044 25824
spec 29192 51 29193
subst 29081 29086 29083 29189 29194
subst 29081 29083 29073 29084 29195
refl 29077
law 29197
subst 29080 29076 29073 29196 29198
+ 29063 1
+ 5 29190
= 29200 29201
spec 22 29045 25824
spec 29202 51 29203
subst 29072 29077 29074 29199 29204
subst 29072 29074 29047 29075 29205
refl 29068
law 29207
subst 29071 29067 29047 29206 29208
+ 29064 1
+ 51 29200
= 29210 29211
spec 27771 29046 27772
spec 29212 51 29213
subst 29066 29068 29048 29209 29214
s 29047
= 1 29065
+ 29047 0
s 29218
+ 29064 0
s 29220
= 29221 208
add0 29047
law 29223
refl 29219
law 29225
subst 29222 29218 29047 29224 29226
addS 29047 0
law 29228
subst 29066 29219 29216 29227 29229
refl 29057
law 29231
subst 29217 29057 29216 29230 29232
= 29054 208
= 29053 1
+ 1 29033
+ 1 29236
+ 51 29237
* 328 29238
+ 5 453
+ 5 29240
+ 51 29241
* 26034 29242
= 29243 1
+ 1 29042
+ 29238 29245
+ 5 29059
+ 29242 29247
= 29248 1
+ 29237 29245
+ 51 29250
+ 29241 29247
+ 51 29252
= 29253 328
= 29252 1
+ 29236 29245
+ 1 29256
+ 29240 29247
+ 5 29258
= 29259 8
= 29258 1
+ 29033 29245
+ 1 29262
+ 453 29247
+ 5 29264
= 29265 8
+ 453 8
+ 5 29103
= 29267 29268
spec 29110 1 29111
spec 29269 29042 29270
refl 29263
law 29272
subst 29266 29262 29044 29271 29273
+ 29240 1
= 29275 29268
spec 22 29033 25824
spec 29276 29245 29277
subst 29261 29263 29045 29274 29278
refl 29257
law 29280
subst 29260 29256 29045 29279 29281
+ 29241 1
+ 5 29275
= 29283 29284
spec 22 29236 25824
spec 29285 29245 29286
subst 29255 29257 29046 29282 29287
refl 29251
law 29289
subst 29254 29250 29046 29288 29290
+ 29242 1
+ 51 29283
= 29292 29293
spec 27771 29237 27772
spec 29294 29245 29295
subst 29249 29251 29047 29291 29296
* 51 29238
* 1 29238
+ 29298 29299
* 51 29242
* 5 29242
+ 29301 29302
= 29303 1
+ 29238 29299
+ 29242 29302
= 29306 29292
= 29302 1
* 1 29237
+ 52 29309
* 5 29241
+ 25874 29311
= 29312 1
+ 1 29309
+ 5 29311
= 29315 8
= 29311 1
* 1 29236
+ 29033 29318
* 5 29240
+ 453 29320
= 29321 29103
* 5 8
+ 453 59
= 29323 29324
spec 73 1 25926
spec 29325 29033 29326
refl 29319
law 29328
subst 29322 29318 29041 29327 29329
spec 29325 29236 29326
subst 29317 29319 29042 29330 29331
refl 29314
law 29333
subst 29316 29309 29042 29332 29334
+ 1 29311
= 29312 29336
refl 29310
law 29338
subst 29337 52 1 25934 29339
subst 29313 29314 29245 29335 29340
spec 25941 29237 25942
subst 29308 29310 29245 29341 29342
refl 29305
law 29344
subst 29307 29299 29245 29343 29345
+ 1 29302
= 29303 29347
= 29301 1
* 51 29237
+ 27875 29350
* 51 29241
+ 27875 29352
= 29353 1
+ 51 29350
+ 51 29352
= 29356 328
= 29352 1
* 51 29236
+ 55 29359
* 51 29240
+ 251 29361
= 29362 1
+ 1 29359
+ 5 29361
= 29365 8
= 29361 1
* 51 29033
+ 55 29368
* 51 453
+ 251 29370
= 29371 1
+ 1 29368
+ 5 29370
= 29374 8
spec 56 29033 3289
refl 29373
law 29377
subst 29375 29368 29033 29376 29378
+ 1 29370
= 29371 29380
refl 29369
law 29382
subst 29381 55 1 16682 29383
subst 29372 29373 29236 29379 29384
spec 27242 1 27243
spec 27241 29033 29386
subst 29367 29369 29236 29385 29387
refl 29364
law 29389
subst 29366 29359 29236 29388 29390
+ 1 29361
= 29362 29392
refl 29360
law 29394
subst 29393 55 1 16682 29395
subst 29363 29364 29237 29391 29396
spec 27241 29236 29386
subst 29358 29360 29237 29397 29398
refl 29355
law 29400
subst 29357 29350 29237 29399 29401
+ 1 29352
= 29353 29403
refl 29351
law 29405
subst 29404 27875 51 27890 29406
subst 29354 29355 29238 29402 29407
spec 27897 29237 27898
subst 29349 29351 29238 29408 29409
refl 29300
law 29411
subst 29348 29298 29238 29410 29412
subst 29304 29305 29246 29346 29413
spec 26038 1 26039
spec 26037 29238 29415
subst 29244 29300 29246 29414 29416
subst 29244 29246 29047 29297 29417
* 328 29049
* 26034 29052
= 29420 26035
= 29052 1
* 328 328
* 26034 26034
= 29424 1
+ 328 29236
spec 27770 29236 28322
* 1 328
+ 27895 29428
* 51 26034
* 5 26034
+ 29430 29431
= 29432 1
+ 328 29428
+ 26034 29431
= 29435 27769
= 29431 1
+ 52 29033
+ 25874 453
+ 1 453
= 29439 29440
refl 29438
law 29442
subst 29441 52 1 25934 29443
spec 25941 1 25942
subst 29437 29438 29236 29444 29445
refl 29434
law 29447
subst 29436 29428 29236 29446 29448
+ 1 29431
= 29432 29450
= 29430 1
+ 27875 251
= 29453 1
+ 51 55
+ 51 251
= 29456 328
refl 29455
law 29458
subst 29457 55 1 16682 29459
+ 1 251
= 29453 29461
refl 27896
law 29463
subst 29462 27875 51 27890 29464
subst 29454 29455 328 29460 29465
spec 27897 1 27898
subst 29452 27896 328 29466 29467
refl 29429
law 29469
subst 29451 27895 328 29468 29470
subst 29433 29434 29426 29449 29471
spec 26037 328 29415
subst 29425 29429 29426 29472 29473
subst 29425 29426 29238 29427 29474
* 328 208
* 26034 6
= 29477 26035
refl 29476
law 29479
subst 29478 208 328 21829 29480
* 1 6
= 29052 29482
refl 29049
law 29484
subst 29483 208 328 21829 29485
subst 29422 29476 29423 29481 29486
subst 29422 29423 29238 29475 29487
refl 29419
law 29489
subst 29421 29049 29238 29488 29490
* 1 29052
= 29053 29492
refl 29050
law 29494
subst 29493 208 328 21829 29495
subst 29235 29419 29239 29491 29496
subst 29235 29239 29047 29418 29497
refl 29051
law 29499
subst 29234 29050 29047 29498 29500
subst 29056 29216 29057 29233 29501
subst 29056 29057 29048 29215 29502
subst 29055 29051 29048 29503 29500
+ 51 328
+ 51 29236
* 29505 29506
+ 51 26034
+ 51 29240
* 29508 29509
= 29510 1
+ 1 29245
+ 51 29512
+ 29506 29513
+ 5 29247
+ 51 29515
+ 29509 29516
= 29517 1
+ 29236 29513
+ 51 29519
+ 29240 29516
+ 51 29521
= 29522 328
= 29521 1
+ 29033 29513
+ 1 29525
+ 453 29516
+ 5 29527
= 29528 8
= 29527 1
+ 29033 29512
+ 51 29531
+ 453 29515
+ 51 29533
= 29534 328
= 29533 1
spec 29269 29245 29270
subst 29536 29263 29045 29274 29537
refl 29532
law 29539
subst 29535 29531 29045 29538 29540
spec 29105 29512 29112
subst 29530 29532 29073 29541 29542
refl 29526
law 29544
subst 29529 29525 29073 29543 29545
spec 29276 29513 29277
subst 29524 29526 29074 29546 29547
subst 29524 29074 29047 29075 29548
refl 29520
law 29550
subst 29523 29519 29047 29549 29551
+ 29509 1
+ 51 29275
= 29553 29554
spec 27771 29236 27772
spec 29555 29513 29556
subst 29518 29520 29048 29552 29557
* 51 29506
* 328 29506
+ 29559 29560
* 51 29509
* 26034 29509
+ 29562 29563
= 29564 1
+ 29506 29560
+ 29509 29563
= 29567 29553
= 29563 1
+ 1 29041
+ 29506 29570
+ 5 29058
+ 29509 29572
= 29573 1
+ 29236 29570
+ 51 29575
+ 29240 29572
+ 51 29577
= 29578 328
= 29577 1
+ 29033 29570
+ 1 29581
+ 453 29572
+ 5 29583
= 29584 8
spec 29269 29041 29270
refl 29582
law 29587
subst 29585 29581 29245 29586 29588
spec 29276 29570 29277
subst 29580 29582 29512 29589 29590
refl 29576
law 29592
subst 29579 29575 29512 29591 29593
spec 29555 29570 29556
subst 29574 29576 29513 29594 29595
* 1 29506
+ 29559 29597
* 5 29509
+ 29562 29599
= 29600 1
+ 29506 29597
+ 29509 29599
= 29603 29553
= 29599 1
+ 52 29318
+ 25874 29320
= 29607 1
+ 1 29318
+ 5 29320
= 29610 8
refl 29609
law 29612
subst 29611 29318 29041 29327 29613
+ 1 29320
= 29607 29615
refl 29606
law 29617
subst 29616 52 1 25934 29618
subst 29608 29609 29570 29614 29619
spec 25941 29236 25942
subst 29605 29606 29570 29620 29621
refl 29602
law 29623
subst 29604 29597 29570 29622 29624
+ 1 29599
= 29600 29626
= 29562 1
+ 27875 29359
+ 27875 29361
= 29630 1
+ 51 29359
+ 51 29361
= 29633 328
refl 29632
law 29635
subst 29634 29359 29236 29388 29636
= 29630 29392
refl 29629
law 29639
subst 29638 27875 51 27890 29640
subst 29631 29632 29506 29637 29641
spec 27897 29236 27898
subst 29628 29629 29506 29642 29643
refl 29598
law 29645
subst 29627 29559 29506 29644 29646
subst 29601 29602 29571 29625 29647
spec 26037 29506 29415
subst 29569 29598 29571 29648 29649
subst 29569 29571 29513 29596 29650
refl 29566
law 29652
subst 29568 29560 29513 29651 29653
+ 1 29563
= 29564 29655
refl 29561
law 29657
subst 29656 29559 29506 29644 29658
subst 29565 29566 29514 29654 29659
* 29508 1
+ 55 26035
= 29661 29662
spec 26038 328 26039
spec 29663 29506 29664
subst 29511 29561 29514 29660 29665
subst 29511 29514 29048 29558 29666
* 208 1
s 29668
* 29505 29669
* 29508 29038
= 29671 29661
= 29038 1
+ 29236 51
+ 29240 51
= 29675 1
+ 51 29033
+ 1 29677
spec 27274 29033 27276
+ 29033 51
+ 1 29680
+ 453 51
+ 5 29682
= 29683 8
= 29103 29440
spec 15 29033 3289
spec 29685 51 29686
refl 29681
law 29688
subst 29684 29680 29677 29687 29689
spec 29276 51 29277
subst 29676 29681 29678 29690 29691
subst 29676 29678 29506 29679 29692
s 29236
= 1 29675
+ 29236 0
s 29696
+ 29240 0
s 29698
= 29699 208
add0 29236
law 29701
refl 29697
law 29703
subst 29700 29696 29236 29702 29704
addS 29236 0
law 29706
subst 29676 29697 29694 29705 29707
refl 29674
law 29709
subst 29695 29674 29694 29708 29710
= 29038 208
= 29037 1
* 328 1
* 26034 5
= 29715 1
+ 55 29033
+ 251 453
= 29718 29440
refl 29717
law 29720
subst 29719 55 1 16682 29721
spec 26037 1 29415
subst 29716 29717 29236 29722 29723
= 29037 64
refl 29668
law 29726
subst 29725 208 328 21829 29727
subst 29713 29714 29236 29724 29728
refl 29669
law 29730
subst 29712 29668 29236 29729 29731
subst 29673 29694 29674 29711 29732
subst 29673 29674 29506 29693 29733
refl 29670
law 29735
subst 29672 29669 29506 29734 29736
* 1 29038
= 29039 29738
s 208
= 22869 1
+ 328 51
+ 26034 51
= 29743 1
+ 51 21802
+ 51 21805
= 29746 328
refl 29745
law 29748
subst 29747 21802 328 21804 29749
spec 27770 51 28322
subst 29744 29745 29505 29750 29751
s 328
= 1 29743
+ 328 0
s 29755
+ 26034 0
s 29757
= 29758 208
add0 328
law 29760
refl 29756
law 29762
subst 29759 29755 328 29761 29763
addS 328 0
law 29765
subst 29744 29756 29753 29764 29766
refl 29742
law 29768
subst 29754 29742 29753 29767 29769
= 22869 208
refl 29740
law 29772
subst 29771 208 328 21829 29773
subst 29741 29753 29742 29770 29774
subst 29741 29742 29505 29752 29775
* 29740 29669
refl 29777
law 29778
subst 29739 29740 29505 29776 29779
subst 29040 29670 29507 29737 29780
subst 29040 29507 29048 29667 29781
subst 29040 29048 29051 29504 29782
subst 29036 208 5 21251 29783
mp 29029 29030 29784
intro 29785
mp 29026 3289 29786
intro 29787
gen 29788
mp 211 21244 29789
intro 29790
dne 29791
intro 29792
gen 29793
mp 461 29020 29794
intro 29795
spec 213 1 3289
mp 207 29797 16237
intro 29798
gen 29799
mp 452 29796 29800
intro 29801
imp 439 89
all 29803
= 24527 17
imp 29805 89
all 29806
imp 29807 89
imp 29808 89
imp 720 29809
imp 29810 89
imp 29811 89
all 29812
imp 29813 89
* 208 5
spec 429 29815 3289
spec 29814 17 29816
imp 728 89
all 29818
imp 29819 89
spec 29818 1 3289
imp 24534 728
* 490 1
+ 29823 5
= 29824 621
imp 29825 89
all 29826
imp 29827 89
imp 29828 89
imp 22365 29829
imp 29830 89
imp 29831 22374
all 29832
= 432 628
imp 29834 89
all 29835
imp 29836 89
imp 29837 89
imp 275 29838
imp 29839 89
= 628 277
imp 29841 89
all 29842
imp 29843 89
imp 29844 89
imp 275 29845
imp 29846 89
imp 29840 29847
all 29848
all 29849
spec 443 127 3289
spec 29850 17 29851
spec 29833 5 29852
spec 29822 1 29853
mp 439 29854 3289
mp 284 29821 29855
intro 29856
mp 29820 3289 29857
intro 29858
gen 29859
mp 29804 29817 29860
intro 29861
dne 29862
gen 29863
gen 29864
gen 29865
mp 450 29802 29866
intro 29867
mp 438 3289 24673
intro 29869
dne 29870
mp 275 3289 29871
mp 436 3289 3289
intro 29873
intro 29874
mp 438 3289 29875
intro 29876
dne 29877
spec 573 1 3289
= 1 24686
subst 29880 432 142 3289 24694
subst 17298 432 277 24695 29881
mp 278 29879 29882
intro 29883
mp 575 3289 29884
intro 29885
gen 29886
mp 435 29878 29887
intro 29888
dne 29889
mp 281 29872 29890
intro 29891
intro 29892
gen 29893
gen 29894
gen 29895
gen 29896
mp 444 29868 29897
intro 29898
= 418 183
imp 29900 89
all 29901
imp 29902 89
imp 29903 89
imp 416 29904
imp 29905 89
imp 29906 89
all 29907
imp 29908 89
imp 428 29909
all 29910
= 21256 0
imp 29912 89
all 29913
imp 29914 89
imp 29915 89
imp 21255 29916
imp 29917 89
imp 29918 89
all 29919
imp 29920 89
ind 428
+ 58 0
= 29923 0
imp 29924 89
all 29925
imp 29926 89
imp 29927 89
imp 356 29928
imp 29929 89
spec 29919 0 3289
mp 356 3289 28271
* 208 0
+ 29933 0
= 29934 0
spec 29925 0 3289
* 6 0
+ 29937 0
= 29938 1
mul0 208
law 29940
add0 29933
law 29942
subst 29939 29933 0 29941 29943
mp 29935 29936 29944
intro 29945
mp 29927 29932 29946
intro 29947
mp 29930 29931 29948
intro 29949
mp 29921 29922 29950
+ 675 5
= 29952 412
imp 29953 89
all 29954
imp 29955 89
imp 29956 89
imp 13640 29957
imp 29958 89
imp 29959 89
all 29960
imp 29961 89
mp 422 3289 3289
intro 29963
intro 29964
mp 424 3289 29965
intro 29966
dne 29967
+ 24724 5
= 29969 322
imp 29970 89
all 29971
imp 29972 89
imp 29973 89
imp 21282 29974
imp 29975 89
imp 29976 89
all 29977
imp 29978 89
= 6 412
imp 29980 89
= 22579 322
imp 29982 89
all 29983
imp 29984 89
+ 675 183
= 29986 412
imp 29987 89
all 29988
imp 29989 89
imp 29990 89
imp 29985 29991
imp 29992 89
spec 29977 6 3289
imp 28301 89
= 22584 5
imp 29996 89
all 29997
imp 29998 89
imp 29995 29999
imp 13656 30000
spec 225 6 3289
spec 30001 412 30002
mp 23873 30003 3289
mp 29981 30004 3289
mp 29985 3289 30005
+ 417 6
= 30007 183
spec 29988 1 3289
+ 672 183
= 30010 1
s 418
s 24716
= 30013 208
refl 30012
law 30015
subst 30014 418 17 3289 30016
addS 417 5
law 30018
subst 30011 30012 183 30017 30019
mp 30008 30009 30020
intro 30021
mp 29990 30006 30022
intro 30023
mp 29993 29994 30024
intro 30025
mp 29979 3289 30026
intro 30027
+ 675 0
= 30029 412
imp 30030 89
all 30031
imp 30032 89
imp 30033 89
imp 17243 30034
imp 30035 89
spec 29977 0 3289
spec 356 127 3289
mp 17243 3289 30038
* 412 208
+ 30040 0
= 30041 183
spec 30031 208 3289
+ 25138 0
= 30044 1
+ 417 412
= 24983 1
+ 64 1
+ 64 183
= 30048 30049
= 1 322
= 1 183
refl 6
law 30053
subst 30052 6 412 3289 30054
refl 412
law 30056
subst 30051 412 6 30055 30057
+ 58 6
refl 30059
law 30060
subst 30050 6 412 30058 30061
subst 30047 30007 183 30020 30062
mulS 412 1
law 30064
add0 30040
law 30066
subst 30045 30040 30046 30065 30067
subst 30045 30046 183 30063 30068
mp 30042 30043 30069
intro 30070
mp 30033 30039 30071
intro 30072
mp 30036 30037 30073
intro 30074
mp 29979 3289 30075
intro 30076
mp 29981 30028 30077
intro 30078
dne 30079
mp 29979 3289 30080
intro 30081
gen 30082
mp 421 29968 30083
intro 30084
dne 30085
intro 30086
mp 424 3289 24874
intro 30088
dne 30089
mp 416 30087 30090
mp 29962 3289 30091
intro 30092
gen 30093
mp 427 3289 30094
intro 30095
dne 30096
intro 30097
gen 30098
mp 29911 29951 30099
gen 30100
mp 430 29899 30101
intro 30102
= 8 412
imp 30104 89
all 30105
imp 30106 89
imp 30107 397
imp 361 30108
all 30109
imp 30110 401
imp 30111 89
imp 30112 89
imp 361 30113
imp 30114 89
imp 30115 89
all 30116
imp 30117 89
imp 409 30118
all 30119
imp 1936 397
imp 361 30121
all 30122
imp 30123 215
imp 30124 89
imp 30125 89
imp 361 30126
imp 30127 89
imp 30128 89
all 30129
imp 30130 89
ind 409
= 59 183
imp 30133 89
all 30134
imp 30135 89
imp 1936 30136
imp 361 30137
all 30138
imp 117 89
imp 30139 30140
imp 30141 89
imp 30142 89
imp 356 30143
imp 30144 89
spec 30129 208 3289
= 328 0
imp 30147 89
all 30148
imp 30149 89
spec 196 0 3289
spec 16262 1 16263
spec 16261 0 30152
mp 361 30153 3289
mp 1936 30154 3289
mp 30150 30151 30155
intro 30156
dne 30157
intro 30158
intro 30159
gen 30160
mp 30139 3289 30161
mp 117 30162 24509
intro 30163
mp 30142 29932 30164
intro 30165
mp 30145 30146 30166
intro 30167
mp 30131 30132 30168
= 8 322
imp 30170 89
all 30171
imp 30172 89
imp 30173 397
imp 361 30174
all 30175
imp 739 89
imp 30176 30177
imp 30178 89
imp 30179 89
imp 361 30180
imp 30181 89
imp 30182 89
all 30183
imp 30184 89
* 5 183
= 328 30186
imp 30187 89
all 30188
imp 30189 89
* 17 412
= 59 30191
imp 30192 89
all 30193
imp 30194 89
imp 30107 30195
imp 361 30196
all 30197
= 128 30186
imp 30199 89
all 30200
imp 30201 89
imp 30202 89
imp 30198 30203
imp 30204 89
imp 30205 89
imp 30190 30206
imp 30207 89
spec 30183 29482 3289
spec 367 6 17094
mp 361 30210 3289
spec 356 5 3289
mp 16257 30211 30212
mp 30190 3289 30213
imp 30052 89
spec 13009 183 13011
imp 477 525
imp 361 30217
spec 30218 1 3289
mp 361 30219 3289
spec 246 17 13641
spec 224 183 27603
mp 30107 30222 3289
mp 30215 30223 3289
mp 416 30221 30224
mp 393 30220 30225
mp 397 30216 30226
mp 30195 3289 30227
intro 30228
= 64 30186
spec 30193 5 3289
= 1539 30191
subst 9950 1 183 3289 10046
* 1 412
= 417 30234
spec 66 183 3289
spec 30235 5 30236
subst 30232 183 1 30233 30237
mp 30230 30231 30238
intro 30239
mp 30195 3289 30240
intro 30241
mp 30215 30229 30242
intro 30243
dne 30244
intro 30245
intro 30246
gen 30247
mp 30198 3289 30248
= 8 30186
imp 30250 89
all 30251
imp 30252 89
spec 23683 1 23684
spec 25362 29482 30254
mp 136 30255 3289
spec 388 1 3289
spec 387 6 30257
mp 16257 30258 30212
mp 30253 30256 30259
mp 30202 30249 30260
intro 30261
mp 30205 30214 30262
intro 30263
mp 30208 30209 30264
intro 30265
intro 30266
mp 136 3289 3289
intro 30268
intro 30269
mp 402 3289 30270
intro 30271
dne 30272
mp 136 30267 30273
intro 30274
mp 400 3289 3289
intro 30276
intro 30277
mp 402 3289 30278
intro 30279
dne 30280
mp 400 30275 30281
intro 30282
mp 403 3289 3289
intro 30284
intro 30285
mp 405 3289 30286
intro 30287
dne 30288
mp 403 30283 30289
intro 30290
mp 405 3289 23839
intro 30292
dne 30293
mp 361 30291 30294
intro 30295
mp 406 30296 3289
mp 30185 3289 30297
intro 30298
gen 30299
mp 408 3289 30300
intro 30301
dne 30302
intro 30303
gen 30304
mp 30120 30169 30305
gen 30306
mp 411 30103 30307
intro 30308
+ 13024 1
= 30310 69
imp 30311 89
all 30312
imp 30313 89
= 25 13024
imp 30315 89
all 30316
imp 30317 89
= 128 26663
imp 30319 89
all 30320
imp 30321 89
+ 26663 1
= 30323 5
imp 30324 89
all 30325
imp 30326 89
imp 30327 136
imp 30322 30328
spec 25363 25874 25364
spec 30329 59 30330
= 5 25874
imp 1817 136
spec 125 5 3289
spec 30333 25874 30334
= 1 13024
refl 25874
law 30337
subst 30336 25874 5 19724 30338
mp 30332 30335 30339
mp 30318 30331 30340
= 30323 163
imp 30342 89
all 30343
imp 30344 89
imp 361 30345
imp 13525 30346
= 162 1811
imp 30348 89
all 30349
imp 30350 89
imp 123 30351
imp 25407 30352
all 30353
= 14064 163
imp 30355 89
all 30356
imp 30357 89
imp 123 30358
imp 17289 30359
all 30360
all 30361
spec 172 5 3289
spec 30362 5 30363
spec 30354 51 30364
spec 30347 1 30365
mp 13521 30366 13547
mp 361 30367 3289
mp 30314 30341 30368
intro 30369
gen 30370
gen 30371
mp 389 30309 30372
intro 30373
= 1006 462
imp 30375 89
all 30376
imp 30377 89
* 127 64
= 30379 69
spec 30376 64 3289
* 142 9195
= 30382 1
* 370 5
* 1811 17
= 30385 1539
refl 30384
law 30387
subst 30386 370 17 3289 30388
= 1 30385
spec 9217 5 12553
subst 30390 30384 30379 30391 30388
subst 30383 30384 69 30389 30392
mp 30380 30381 30393
intro 30394
mp 30378 3289 30395
intro 30396
gen 30397
mp 373 3289 30398
intro 30399
dne 30400
intro 30401
gen 30402
gen 30403
gen 30404
mp 382 30374 30405
intro 30406
+ 27875 1
= 30408 69
imp 30409 89
all 30410
imp 30411 89
= 328 27875
imp 30413 89
all 30414
imp 30415 89
= 30408 5
imp 30417 89
all 30418
imp 30419 89
imp 30420 361
imp 30416 30421
spec 16262 27875 16263
spec 30422 59 30423
= 51 27875
= 51 1
imp 30426 361
spec 125 51 3289
spec 30427 27875 30428
= 1 27875
refl 27875
law 30431
subst 30430 27875 51 27890 30432
mp 30425 30429 30433
mp 30416 30424 30434
= 30408 163
imp 30436 89
all 30437
imp 30438 89
imp 361 30439
imp 602 30440
= 25418 1811
imp 30442 89
all 30443
imp 30444 89
imp 123 30445
imp 473 30446
all 30447
spec 25433 5 25434
spec 30448 51 30449
spec 30441 1 30450
mp 332 30451 3289
mp 361 30452 3289
mp 30412 30435 30453
intro 30454
intro 30455
gen 30456
gen 30457
mp 369 30407 30458
intro 30459
gen 16269
mp 357 30460 30461
intro 30462
imp 9950 89
spec 224 5 27603
mp 219 30465 16016
spec 30333 1 30334
subst 9950 1 5 3289 10046
mp 119 30467 30468
mp 123 3289 30469
intro 30470
mp 30464 30466 30471
intro 30472
gen 30473
gen 30474
mp 352 30463 30475
intro 30476
+ 28379 1
= 30478 163
imp 30479 89
all 30480
imp 30481 89
= 334 28379
imp 30483 89
all 30484
imp 30485 89
= 1318 23538
imp 30487 89
all 30488
imp 30489 89
+ 23538 1
= 30491 5
imp 30492 89
all 30493
imp 30494 89
= 1318 5
imp 30496 89
all 30497
imp 30498 89
imp 30495 30499
imp 30490 30500
= 19799 17
imp 30502 89
all 30503
imp 30504 89
= 19799 5
imp 30506 89
all 30507
imp 30508 89
imp 123 30509
imp 30505 30510
all 30511
spec 140 27716 3289
spec 30512 8385 30513
spec 30501 70 30514
+ 161 51
+ 30516 1
= 30517 28379
imp 30518 89
all 30519
imp 30520 89
= 334 30516
imp 30522 89
all 30523
imp 30524 89
+ 1316 51
= 1318 30526
imp 30527 89
all 30528
imp 30529 89
+ 30526 1
= 30531 5
imp 30532 89
all 30533
imp 30534 89
imp 30535 30499
imp 30530 30536
+ 163 51
spec 30512 30538 30513
spec 30537 8385 30539
= 27716 30538
= 333 1
imp 30542 30499
spec 125 27716 3289
spec 30543 30538 30544
= 1 30516
= 30516 1
spec 28568 51 28569
= 30516 21802
refl 30538
law 30550
subst 30549 163 12471 19234 30551
subst 30547 27922 27736 30548 30552
subst 30546 30538 27736 30553 30551
s 12471
+ 2219 51
= 1 30556
= 30556 1
+ 2219 0
s 30559
= 30560 208
add0 12471
law 30562
refl 27927
law 30564
subst 30561 27926 12471 30563 30565
addS 12471 0
law 30567
subst 30558 27927 30555 30566 30568
refl 27922
law 30570
subst 30557 27922 30555 30569 30571
= 333 208
refl 27716
law 30574
subst 30573 163 12471 19234 30575
subst 30542 30555 27922 30572 30576
subst 30542 27922 27736 30548 30577
subst 30542 27736 30538 30554 30578
mp 30541 30545 30579
mp 30525 30540 30580
+ 161 17
+ 30582 1
= 30583 28379
imp 30584 89
all 30585
imp 30586 89
= 30517 30582
imp 30588 89
all 30589
imp 30590 89
+ 1316 127
= 30531 30592
imp 30593 89
all 30594
imp 30595 89
+ 30592 1
= 30597 5
imp 30598 89
all 30599
imp 30600 89
imp 30601 30535
imp 30596 30602
+ 4355 51
+ 30604 1
= 30605 17
imp 30606 89
all 30607
imp 30608 89
= 30605 5
imp 30610 89
all 30611
imp 30612 89
imp 123 30613
imp 30609 30614
all 30615
+ 163 5
spec 140 30538 3289
spec 30616 30617 30618
spec 30603 8385 30619
= 162 161
imp 30621 89
all 30622
imp 30623 89
= 17145 1316
imp 30625 89
all 30626
imp 30627 89
+ 1316 5
= 30531 30629
imp 30630 89
all 30631
imp 30632 89
imp 361 30633
imp 30628 30634
= 4356 4355
imp 30636 89
all 30637
imp 30638 89
+ 4355 17
+ 30640 1
+ 4355 5
= 30641 30642
imp 30643 89
all 30644
imp 30645 89
imp 123 30646
imp 30639 30647
all 30648
* 628 285
+ 30650 1
= 30651 127
imp 30652 89
all 30653
imp 30654 89
+ 30650 17
+ 30656 1
= 30657 150
imp 30658 89
all 30659
imp 30660 89
imp 123 30661
imp 30655 30662
all 30663
all 30664
spec 159 163 3289
spec 30665 163 30666
spec 30649 51 30667
spec 30635 5 30668
spec 107 163 3289
mp 30624 30669 30670
mp 332 30671 3289
mp 30591 30620 30672
= 30617 8385
= 30582 1
imp 30675 30601
spec 125 30617 3289
spec 30676 8385 30677
= 1 28379
subst 30679 8385 28692 28842 28840
+ 12471 5
spec 28568 5 28569
= 30582 42
refl 30617
law 30684
subst 30683 163 12471 19234 30685
subst 30675 30681 28692 30682 30686
subst 30675 28692 8385 30680 30687
mp 30674 30678 30688
mp 30587 30673 30689
mp 30521 30581 30690
mp 30486 30515 30691
= 3506 142
imp 30693 89
all 30694
imp 30695 89
= 30491 1811
imp 30697 89
all 30698
imp 30699 89
imp 136 30700
imp 30696 30701
= 4041 285
imp 30703 89
all 30704
imp 30705 89
= 25093 2033
imp 30707 89
all 30708
imp 30709 89
imp 123 30710
imp 30706 30711
all 30712
= 25165 163
imp 30714 89
all 30715
imp 30716 89
imp 123 30717
imp 18898 30718
all 30719
all 30720
spec 172 412 3289
spec 30721 17 30722
spec 30713 5 30723
spec 30702 1 30724
mp 327 30725 3289
mp 123 30726 3289
mp 30482 30692 30727
intro 30728
intro 30729
intro 30730
gen 30731
gen 30732
gen 30733
gen 30734
mp 345 30477 30735
intro 30736
= 51 258
imp 30738 89
all 30739
imp 30740 89
imp 30741 89
imp 256 30742
imp 30743 89
= 51 277
imp 30745 89
all 30746
imp 30747 89
imp 30748 89
imp 275 30749
imp 30750 89
s 8094
+ 30752 1
= 30753 291
imp 30754 89
all 30755
imp 30756 89
+ 296 8094
= 51 30758
imp 30759 89
all 30760
imp 30761 89
imp 30762 89
imp 30757 30763
imp 30764 89
imp 30751 30765
imp 269 30766
all 30767
all 30768
imp 30744 89
imp 30769 30770
imp 30771 89
imp 30772 89
imp 30744 30773
imp 30774 89
imp 30775 89
all 30776
imp 30777 89
spec 318 51 3289
s 27875
= 250 30780
imp 30781 89
all 30782
imp 30783 89
* 1 30780
+ 30785 51
= 51 30786
imp 30787 89
all 30788
imp 30789 89
imp 30790 89
imp 30784 30791
imp 30792 89
* 183 51
s 30794
= 7 30795
imp 30796 89
all 30797
imp 30798 89
* 1 30795
+ 30800 5
= 51 30801
imp 30802 89
all 30803
imp 30804 89
imp 30805 89
imp 30799 30806
imp 30807 89
+ 30555 1
* 289 51
s 30810
= 30809 30811
imp 30812 89
all 30813
imp 30814 89
* 1 30811
+ 30816 12471
= 51 30817
imp 30818 89
all 30819
imp 30820 89
imp 30821 89
imp 30815 30822
imp 30823 89
imp 30808 30824
imp 269 30825
all 30826
all 30827
imp 30793 89
imp 30828 30829
imp 30830 89
imp 30831 89
imp 30793 30832
imp 30833 89
spec 30776 51 3289
+ 249 0
= 30836 30780
spec 30782 0 3289
= 30836 1
+ 51 51
= 1 30780
= 30780 1
= 1 30840
= 30840 1
+ 51 0
s 30845
= 30846 208
add0 51
law 30848
refl 30846
law 30850
subst 30847 30845 51 30849 30851
addS 51 0
law 30853
subst 30844 30846 249 30852 30854
refl 30840
law 30856
subst 30843 30840 249 30855 30857
= 30780 208
refl 30780
law 30860
subst 30859 27875 51 27890 30861
subst 30842 249 30840 30858 30862
subst 30841 30780 30840 30863 30861
+ 30840 0
add0 30840
law 30866
= 30836 16863
refl 30836
law 30869
subst 30868 249 30840 30858 30870
subst 30839 30865 30840 30867 30871
subst 30839 30840 30780 30864 30872
mp 30837 30838 30873
intro 30874
mp 30784 3289 30875
* 0 30780
+ 30877 51
= 51 30878
spec 30788 0 3289
= 1 30878
= 30878 1
+ 0 51
spec 3 51 3289
= 30878 21802
= 30877 1
* 0 30840
spec 49 30840 3289
= 30877 48
refl 30877
law 30890
subst 30889 30780 30840 30863 30891
subst 30886 30887 0 30888 30892
refl 30878
law 30894
subst 30885 30877 0 30893 30895
subst 30882 30883 51 30884 30896
subst 30881 30878 51 30897 30895
mp 30879 30880 30898
intro 30899
mp 30790 30876 30900
intro 30901
mp 30793 3289 30902
mp 30828 3289 23929
mp 30793 30904 30902
intro 30905
mp 30831 30903 30906
intro 30907
mp 30834 30835 30908
intro 30909
mp 30778 30779 30910
intro 30911
gen 30912
mp 321 30737 30913
intro 30914
+ 19952 1
= 30916 21805
imp 30917 89
all 30918
imp 30919 89
= 15775 18
imp 30921 89
all 30922
imp 30923 89
imp 30924 1490
all 30925
spec 181 5 3289
spec 30926 1 30927
spec 179 51 30928
= 184 21805
imp 30930 89
all 30931
imp 30932 89
= 30916 183
imp 30934 89
all 30935
imp 30936 89
+ 19954 1
= 30938 412
imp 30939 89
all 30940
imp 30941 89
= 30938 5
imp 30943 89
all 30944
imp 30945 89
imp 13656 30946
imp 30942 30947
+ 19991 1
= 30949 17
imp 30950 89
all 30951
imp 30952 89
= 30949 5
imp 30954 89
all 30955
imp 30956 89
imp 123 30957
imp 30953 30958
all 30959
spec 140 21805 3289
spec 30960 6 30961
spec 30948 21802 30962
= 21805 6
imp 28304 30946
spec 125 21805 3289
spec 30965 6 30966
subst 30052 6 26034 28315 30054
subst 28304 26034 6 30968 28302
mp 30964 30967 30969
mp 30937 30963 30970
= 7 21805
imp 30972 89
all 30973
imp 30974 89
imp 201 13656
imp 17306 30976
spec 20736 208 20737
spec 30977 21802 30978
mp 188 30979 3289
= 208 21802
spec 21797 21802 21798
subst 21806 21802 328 21804 21820
subst 21796 328 21802 30983 21829
mp 30981 30982 30984
mp 30975 30980 30985
mp 30933 30971 30986
mp 30920 30929 30987
intro 30988
gen 30989
gen 30990
mp 248 30915 30991
intro 30992
imp 132 89
= 236 235
= 235 10443
imp 30996 13705
imp 28276 30997
imp 1490 10445
all 30999
spec 241 5 3289
spec 31000 17 31001
spec 30998 1 31002
imp 30177 477
spec 221 17 3289
spec 31004 5 31005
mp 30994 31006 3289
mp 488 31003 31007
* 127 6
= 1 31009
refl 235
law 31011
subst 31010 235 236 3289 31012
mp 30995 31008 31013
subst 1037 5 17 31014 10434
mp 37 3289 31015
intro 31016
= 10443 235
imp 31018 17143
imp 147 31019
* 142 208
= 31021 236
imp 31022 14275
imp 15794 31023
all 31024
spec 241 17 3289
spec 31025 5 31026
spec 31020 1 31027
mp 132 31028 3289
mp 237 31029 3289
mp 37 3289 31030
intro 31031
mp 30994 31017 31032
intro 31033
dne 31034
intro 31035
gen 31036
gen 31037
gen 31038
mp 245 30993 31039
intro 31040
= 29482 0
= 142 143
= 1 26048
refl 14013
law 31045
subst 31044 14013 127 14015 31046
subst 31043 0 1 16235 31047
subst 15886 128 17 3289 31048
intro 31049
= 30048 0
= 26501 0
imp 31052 206
spec 233 64 3289
spec 31053 1 31054
+ 9195 5
= 31056 1
= 1 30186
mulS 1 5
law 31059
refl 29482
law 31061
subst 31058 29482 30048 31060 31062
subst 31057 29482 0 3289 31063
mp 31051 31055 31064
mp 206 31050 31065
intro 31066
+ 31009 29482
+ 31009 0
= 31068 31069
+ 1 30186
= 31071 16863
= 30186 0
imp 31072 31073
+ 1 30191
= 31075 13
= 30191 5
imp 31076 31077
all 31078
spec 46 29482 3289
spec 31079 0 31080
spec 31074 31009 31081
* 142 183
+ 31083 30186
= 31084 1
* 128 6
* 15641 183
= 31087 1
* 17 6
* 127 183
= 31090 1
+ 31083 0
= 1 31092
add0 31009
law 31094
refl 31069
law 31096
subst 31093 31069 31009 31095 31097
= 1 31083
refl 31009
law 31100
subst 31099 31009 31089 3289 31101
subst 31091 31009 31069 31098 31102
* 1 183
= 31087 31104
refl 31086
law 31106
subst 31105 128 17 3289 31107
subst 31088 31089 31069 31103 31108
+ 12471 127
+ 64 31110
+ 1 31111
= 1 31087
* 15297 26034
+ 5 142
* 31115 19932
= 31116 1
+ 1 64
+ 31118 31110
+ 28545 1
+ 5 26501
= 31120 31121
spec 22 64 25824
spec 31122 31110 31123
* 1 26034
* 127 26034
+ 31125 31126
* 5 19932
* 142 19932
+ 31128 31129
= 31130 1
+ 31118 31126
+ 28545 31129
= 31133 31120
= 31129 1
+ 127 12471
spec 14896 12471 14897
+ 26663 163
+ 13056 161
= 31139 1
+ 127 163
+ 142 161
= 31142 143
refl 31141
law 31144
subst 31143 163 12471 19234 31145
= 31139 28830
spec 53 127 3289
refl 31138
law 31149
subst 31147 26663 127 31148 31150
subst 31140 31141 31136 31146 31151
* 142 328
+ 13056 1006
= 31153 31154
spec 28615 51 28616
spec 31155 5 31156
subst 31135 31138 31136 31152 31157
subst 31135 31136 31110 31137 31158
refl 31132
law 31160
subst 31134 31126 31110 31159 31161
+ 1 31129
= 31130 31163
= 31128 1
+ 52 64
+ 25874 9195
+ 1 9195
= 31167 31168
refl 31166
law 31170
subst 31169 52 1 25934 31171
spec 25941 5 25942
subst 31165 31166 31118 31172 31173
refl 31127
law 31175
subst 31164 31125 31118 31174 31176
subst 31131 31132 31119 31162 31177
* 31115 1
+ 59 1006
= 31179 31180
spec 79 127 25952
spec 31181 26034 31182
subst 31117 31127 31119 31178 31183
subst 31117 31119 31112 31124 31184
* 15297 6
* 31115 183
= 31187 31179
refl 31186
law 31189
subst 31188 6 26034 28315 31190
spec 14896 1 14897
subst 31105 128 15297 31192 31107
subst 31088 31186 31114 31191 31193
subst 31088 31114 31112 31185 31194
subst 31113 31086 31112 31195 31107
+ 31110 31118
+ 2219 142
+ 31198 28545
= 31199 1
+ 64 127
+ 1 31201
+ 12471 31202
+ 9195 142
+ 5 31204
+ 2219 31205
= 31206 1
+ 12471 31201
+ 1 31208
+ 2219 31204
+ 5 31210
= 31211 8
+ 2219 26501
+ 9195 27756
= 31213 31214
spec 28722 64 28723
spec 31215 127 31216
refl 31209
law 31218
subst 31212 31208 31111 31217 31219
spec 28722 1 28723
spec 27758 31201 31221
subst 31207 31209 31112 31220 31222
+ 127 31118
+ 12471 31224
+ 142 28545
+ 2219 31226
= 31227 27756
= 31226 1
+ 127 64
+ 1 31230
+ 142 9195
+ 5 31232
= 31233 8
spec 14896 64 14897
refl 31231
law 31236
subst 31234 31230 31201 31235 31237
spec 19986 64 26281
subst 31229 31231 31202 31238 31239
refl 31225
law 31241
subst 31228 31224 31202 31240 31242
+ 31198 1
+ 2219 143
= 31244 31245
+ 901 5
+ 31247 1
= 31248 28718
all 31249
spec 23 12471 3289
spec 31250 127 31251
spec 31246 31118 31252
subst 31200 31225 31203 31243 31253
subst 31200 31203 31112 31223 31254
+ 31110 29482
+ 31198 30186
= 31257 31244
= 30186 1
= 30186 59
subst 31260 6 26034 28315 31062
subst 31259 31125 31118 31174 31261
refl 31256
law 31263
subst 31258 29482 31118 31262 31264
= 31084 31071
= 31083 1
= 31083 1006
subst 31268 6 26034 28315 31101
subst 31267 31126 31110 31159 31269
refl 31068
law 31271
subst 31266 31009 31110 31270 31272
subst 31085 31256 31197 31265 31273
subst 31085 31197 31112 31255 31274
subst 31085 31112 31086 31196 31275
subst 31085 31086 31069 31109 31276
mp 31070 31082 31277
mp 31042 31067 31278
mp 17143 3289 31279
intro 31280
gen 31281
mp 131 3289 31282
intro 31283
dne 31284
intro 31285
intro 31286
gen 31287
gen 31288
gen 31289
mp 242 31041 31290
intro 31291
+ 5 208
= 31293 0
= 208 0
imp 31294 31295
imp 232 31296
all 31297
= 16863 0
imp 31299 1588
ind 232
mp 31300 31301 17835
= 9 0
nz 8
law 31304
s 18
= 31306 1
+ 17 6
= 1 31308
addS 5 1
law 31310
refl 31293
law 31312
subst 31309 31293 9 31311 31313
subst 31307 31293 0 3289 31314
mp 31303 31305 31315
intro 31316
dne 31317
intro 31318
intro 31319
gen 31320
mp 31298 31302 31321
gen 31322
mp 234 31292 31323
intro 31324
spec 20736 1 20737
spec 13658 5 31326
spec 22856 1 22857
mp 123 31328 3289
mp 202 31329 3289
mp 201 31327 31330
mp 219 31331 3289
mp 23910 23911 31332
intro 31333
dne 31334
intro 31335
intro 31336
gen 31337
gen 31338
mp 230 31325 31339
intro 31340
mp 207 29797 3289
spec 325 1 3289
+ 322 5
= 31344 1
= 1 148
refl 150
law 31347
subst 31346 150 17 3289 31348
subst 1746 17 150 31349 15758
= 31344 143
+ 51 15297
+ 127 208
+ 142 6
= 1 31354
= 31354 1
+ 142 26034
= 31357 1
+ 51 15641
= 31359 328
refl 19982
law 31361
subst 31360 128 15297 31192 31362
+ 142 328
+ 51 143
= 31364 31365
spec 26273 51 26274
spec 31366 1 31367
subst 31358 19982 31352 31363 31368
= 31354 143
refl 31353
law 31371
subst 31370 208 328 21829 31372
subst 31356 19981 31352 31369 31373
subst 31355 31353 31352 31374 31372
+ 19934 1
+ 19979 5
= 31377 1
+ 19979 1
= 31379 31365
spec 27771 127 27772
spec 31380 1 31381
subst 31378 19982 31352 31363 31382
= 31344 13
refl 769
law 31385
subst 31384 412 19934 26823 31386
subst 31345 31376 31352 31383 31387
subst 31345 31352 31353 31375 31388
subst 31351 208 5 21251 31389
subst 31345 150 17 31350 31390
mp 13649 31343 31391
intro 31392
mp 327 3289 31393
intro 31394
gen 31395
mp 211 31342 31396
intro 31397
dne 31398
mp 13652 3289 31399
intro 31400
= 127 128
subst 31402 0 1 16235 19735
subst 10708 25 5 3289 31403
mp 37 3289 31404
intro 31405
dne 31406
mp 13652 3289 31407
intro 31408
mp 207 31401 31409
intro 31410
dne 31411
mp 13652 3289 31412
intro 31413
gen 31414
mp 122 3289 31415
intro 31416
dne 31417
intro 31418
intro 31419
gen 31420
gen 31421
mp 226 31341 31422
intro 31423
imp 201 89
= 8 183
imp 31426 89
all 31427
imp 31428 89
imp 31425 31429
all 31430
imp 221 31431
all 31432
imp 112 89
imp 31434 1936
all 31435
ind 221
mp 112 3289 16175
intro 31438
dne 31439
intro 31440
gen 31441
mp 31436 31437 31442
spec 190 1 3289
spec 189 17 31444
spec 31004 1 3289
imp 739 17269
spec 190 17 3289
spec 31447 1 31448
mp 136 31449 3289
subst 17247 208 5 21251 31450
mp 13652 3289 31451
intro 31452
mp 401 31446 31453
mp 393 31445 31454
subst 30173 208 5 21251 31455
mp 13556 3289 31456
intro 31457
gen 31458
mp 211 31342 31459
intro 31460
dne 31461
mp 31429 3289 31462
intro 31463
spec 112 6 3289
subst 30107 0 1 16235 31465
mp 31429 3289 31466
intro 31467
mp 207 31464 31468
intro 31469
dne 31470
intro 31471
gen 31472
intro 31473
gen 31474
mp 31433 31443 31475
mp 222 31424 31476
intro 31477
imp 31295 89
= 6 208
imp 31480 89
all 31481
imp 31482 89
imp 31479 31483
imp 213 31484
all 31485
= 0 208
imp 31487 89
all 31488
imp 31489 89
imp 1597 31490
ind 213
dne 18386
intro 31493
mp 31491 31492 31494
= 208 208
spec 31481 1 3289
refl 208
law 31498
mp 31496 31497 31499
intro 31500
intro 31501
intro 31502
gen 31503
mp 31486 31495 31504
mp 214 31478 31505
intro 31506
mp 201 31327 3289
spec 125 1 3289
spec 124 5 31509
subst 1037 5 1 3289 10434
mp 9950 31510 31511
mp 219 31508 31512
mp 23910 23911 31513
intro 31514
intro 31515
gen 31516
gen 31517
mp 205 31507 31518
intro 31519
nz 1
law 31521
= 31293 14813
+ 1 6
= 31524 16863
= 6 0
imp 31525 31526
+ 1 183
= 31528 13
= 183 5
imp 31529 31530
all 31531
spec 46 208 3289
spec 31532 0 31533
spec 31527 5 31534
= 31308 1
= 1 19729
refl 14813
law 31538
subst 31537 14813 5 14815 31539
subst 28286 5 14813 31540 3289
+ 17 26034
= 31542 1
+ 17 328
= 31544 28295
spec 26117 51 26118
spec 31545 1 31546
subst 31543 27273 28283 28293 31547
= 31308 25
subst 31549 208 328 21829 31313
subst 31536 27272 28283 31548 31550
subst 31536 28283 7 28320 31551
subst 31536 7 14813 31541 31552
mp 31523 31535 31553
mp 31295 31522 31554
mp 89 3289 31555
intro 31556
gen 31557
mp 194 3289 31558
intro 31559
dne 31560
intro 31561
gen 31562
mp 197 31520 31563
intro 31564
spec 17304 1 3289
+ 412 5
= 31567 208
= 1 150
refl 25
law 31570
subst 31569 25 5 3289 31571
subst 1037 5 25 31572 10434
= 31567 1
+ 51 42
s 25
s 150
= 1 31577
= 31577 1
+ 42 51
+ 15262 51
= 31581 1
+ 1 19932
spec 27274 17 27276
+ 1 19952
+ 5 19954
= 31586 8
refl 31585
law 31588
subst 31587 19952 19932 19953 31589
+ 15262 1
= 31591 26115
spec 22 17 25824
spec 31592 51 31593
subst 31582 31585 31583 31590 31594
subst 31582 31583 31575 31584 31595
s 42
= 1 31581
+ 42 0
s 31599
+ 15262 0
s 31601
= 31602 208
add0 42
law 31604
refl 31600
law 31606
subst 31603 31599 42 31605 31607
addS 42 0
law 31609
subst 31582 31600 31597 31608 31610
refl 31580
law 31612
subst 31598 31580 31597 31611 31613
= 31577 208
refl 31576
law 31616
subst 31615 25 42 15300 31617
subst 31579 31597 31580 31614 31618
subst 31579 31580 31575 31596 31619
subst 31578 31576 31575 31620 31617
+ 19934 5
= 31622 1
+ 51 150
= 31624 328
refl 28295
law 31626
subst 31625 25 42 15300 31627
= 31376 19982
spec 27771 17 27772
spec 31629 1 31630
subst 31623 28295 31575 31628 31631
= 31567 13
refl 184
law 31634
subst 31633 183 19932 19969 31635
subst 31574 28294 31575 31632 31636
subst 31574 31575 31576 31621 31637
subst 31568 25 5 31573 31638
mp 185 31566 31639
intro 31640
mp 17306 3289 31641
intro 31642
gen 31643
mp 122 3289 31644
intro 31645
dne 31646
intro 31647
gen 31648
gen 31649
mp 191 31565 31650
intro 31651
spec 145 1 3289
+ 128 5
= 31654 18
= 15775 128
= 15641 127
imp 31656 31657
= 23403 8
= 23402 5
imp 31659 31660
all 31661
spec 40 128 3289
spec 31662 17 31663
spec 31658 5 31664
+ 15641 17
= 31666 1
+ 1 15262
+ 148 5
= 1 31669
= 31669 1
+ 15560 5
= 31672 1
+ 5 15297
spec 32 127 26133
+ 17 15641
= 31676 25
refl 26115
law 31678
subst 31677 128 15297 31192 31679
+ 15560 1
+ 17 143
= 31681 31682
spec 25782 127 25783
spec 31683 1 31684
subst 31673 26115 31674 31680 31685
subst 31673 31674 31668 31675 31686
= 31669 13
refl 174
law 31689
subst 31688 150 15262 15585 31690
subst 31671 31591 31668 31687 31691
subst 31670 174 31668 31692 31690
+ 15297 5
+ 31115 17
= 31695 1
+ 1 150
+ 5 148
= 31698 8
refl 31697
law 31700
subst 31699 150 15262 15585 31701
+ 31115 1
= 31703 19985
spec 22 127 25824
spec 31704 5 31705
subst 31696 31697 31668 31702 31706
= 31666 42
refl 31654
law 31709
subst 31708 128 15297 31192 31710
subst 31667 31694 31668 31707 31711
subst 31667 31668 174 31693 31712
subst 31667 174 18 3289 31713
mp 31655 31665 31714
mp 129 31653 31715
intro 31716
mp 147 3289 31717
intro 31718
gen 31719
mp 177 3289 31720
intro 31721
dne 31722
intro 31723
gen 31724
gen 31725
gen 31726
mp 182 31652 31727
intro 31728
= 17145 161
imp 31730 89
all 31731
imp 31732 89
= 4356 1316
imp 31734 89
all 31735
imp 31736 89
+ 12471 1006
+ 1316 31738
= 31739 161
spec 31735 31738 3289
+ 2219 64
+ 4355 31742
= 31743 1252
= 1 11749
refl 584
law 31746
subst 31745 584 142 3289 31747
subst 5098 142 584 31748 7851
* 11749 5
+ 2219 31750
+ 4355 31751
* 11749 1
= 31752 31753
= 1 15641
refl 128
law 31756
subst 31755 128 17 3289 31757
subst 1746 17 128 31758 15758
= 31752 1
+ 12471 901
+ 8108 31761
+ 64 31762
* 584 128
* 11749 15641
= 1 31765
= 31765 1
+ 5 285
* 31768 15297
+ 17 621
* 31770 31115
= 31771 1
+ 64 12471
+ 8108 901
+ 31773 31774
+ 9195 2219
+ 1173 13185
+ 31776 31777
= 31778 1
+ 12471 31774
+ 64 31780
+ 2219 31777
+ 9195 31782
= 31783 26501
+ 2219 25752
+ 1173 27756
= 31785 31786
spec 28722 8108 28723
spec 31787 901 31788
refl 31781
law 31790
subst 31784 31780 31762 31789 31791
+ 31776 1
= 31793 31214
spec 26610 12471 26611
spec 31794 31774 31795
subst 31779 31781 31763 31792 31796
* 5 15297
* 285 15297
+ 31798 31799
* 17 31115
* 621 31115
+ 31801 31802
= 31803 1
+ 31773 31799
+ 31776 31802
= 31806 31793
= 31802 1
+ 1444 1316
+ 4022 4355
= 31810 1
+ 8108 1316
+ 1173 4355
= 31813 25752
spec 9235 127 9236
refl 31812
law 31816
subst 31814 1316 901 31815 31817
+ 1 4355
= 31810 31819
refl 31809
law 31821
subst 31820 1444 8108 26342 31822
subst 31811 31812 31774 31818 31823
* 621 8
+ 4022 1669
= 31825 31826
spec 16067 1 16068
spec 31827 127 31828
subst 31808 31809 31774 31824 31829
refl 31805
law 31831
subst 31807 31799 31774 31830 31832
+ 1 31802
= 31803 31834
= 31801 1
+ 59 12471
+ 69 2219
= 31838 28567
refl 31837
law 31840
subst 31839 59 64 12509 31841
spec 25890 1 25891
spec 72 127 31843
subst 31836 31837 31773 31842 31844
refl 31800
law 31846
subst 31835 31798 31773 31845 31847
subst 31804 31805 31775 31833 31848
* 31770 1
+ 70 1669
= 31850 31851
* 150 1
+ 370 59
= 31853 31854
all 31855
spec 80 5 3289
spec 31856 285 31857
spec 31852 15297 31858
subst 31772 31800 31775 31849 31859
subst 31772 31775 31763 31797 31860
* 31768 128
* 31770 15641
= 31863 31850
refl 31862
law 31865
subst 31864 128 15297 31192 31866
* 1 15641
= 31765 31868
spec 15368 5 15369
refl 31764
law 31871
subst 31869 584 31768 31870 31872
subst 31767 31862 31769 31867 31873
subst 31767 31769 31763 31861 31874
subst 31766 31764 31763 31875 31872
+ 8108 12471
+ 64 31877
+ 901 31878
+ 1173 2219
+ 9195 31880
+ 13185 31881
= 31882 1
+ 901 31877
+ 64 31884
+ 13185 31880
+ 9195 31886
= 31887 26501
= 31886 1
+ 901 12471
+ 8108 31890
+ 13185 2219
+ 1173 31892
= 31893 25752
+ 13185 1
+ 1 13185
= 31895 31896
spec 15 901 3289
spec 31897 12471 31898
refl 31891
law 31900
subst 31894 31890 31761 31899 31901
+ 13185 25752
+ 1173 31895
= 31903 31904
+ 13282 8
+ 13282 1
+ 5 31907
= 31906 31908
all 31909
spec 34 901 3289
spec 31910 8108 31911
spec 31905 12471 31912
subst 31889 31891 31762 31902 31913
refl 31885
law 31915
subst 31888 31884 31762 31914 31916
+ 13185 26501
+ 9195 31895
= 31918 31919
spec 31910 64 31911
spec 31920 31877 31921
subst 31883 31885 31763 31917 31922
* 584 1
+ 12471 31924
+ 901 31925
+ 13185 31751
= 31927 31895
= 31751 1
+ 64 8108
+ 12471 31930
+ 9195 1173
+ 2219 31932
= 31933 1
+ 12471 8108
+ 64 31935
+ 2219 1173
+ 9195 31937
= 31938 26501
spec 28568 8108 28569
refl 31936
law 31941
subst 31939 31935 31877 31940 31942
spec 31215 8108 31216
subst 31934 31936 31878 31943 31944
= 31751 27756
= 31750 1
* 31768 1
* 31770 5
= 31949 1
+ 59 1444
+ 69 4022
= 31952 1
+ 64 1444
+ 9195 4022
= 31955 26501
refl 31954
law 31957
subst 31956 1444 8108 26342 31958
= 31952 16036
refl 31951
law 31961
subst 31960 59 64 12509 31962
subst 31953 31954 31930 31959 31963
spec 31852 1 31858
subst 31950 31951 31930 31964 31965
= 31750 64
refl 31924
law 31968
subst 31967 584 31768 31870 31969
subst 31947 31948 31930 31966 31970
refl 31925
law 31972
subst 31946 31924 31930 31971 31973
subst 31929 31931 31878 31945 31974
refl 31926
law 31976
subst 31928 31925 31878 31975 31977
+ 1 31751
= 31752 31979
+ 1316 31925
refl 31981
law 31982
subst 31980 1316 901 31815 31983
subst 31760 31926 31879 31978 31984
subst 31760 31879 31763 31923 31985
subst 31760 31763 31764 31876 31986
subst 31754 128 17 31759 31987
subst 31744 584 142 31749 31988
mp 31740 31741 31989
intro 31990
mp 31737 3289 31991
intro 31992
gen 31993
mp 131 3289 31994
intro 31995
dne 31996
mp 31733 3289 31997
intro 31998
gen 31999
mp 146 3289 32000
intro 32001
dne 32002
intro 32003
intro 32004
gen 32005
gen 32006
gen 32007
gen 32008
mp 173 31729 32009
intro 32010
+ 19925 1
= 32012 148
imp 32013 89
all 32014
imp 32015 89
+ 1319 1
= 32017 19925
imp 32018 89
all 32019
imp 32020 89
+ 19925 8
= 32022 148
spec 32019 8 3289
+ 1319 18
= 32025 15297
+ 11749 1
= 32025 32027
= 32025 1
+ 5 19976
+ 1 32030
+ 584 128
+ 11749 15641
= 1 32033
= 32033 1
+ 31768 15297
+ 31770 31115
= 32037 1
+ 1 19976
+ 5 32039
spec 32 19976 26133
+ 285 15297
+ 5 32042
+ 621 31115
+ 17 32044
= 32045 25
= 32044 1
+ 1 19925
+ 5 1319
= 32049 8
spec 15368 127 15369
refl 32048
law 32052
subst 32050 19925 19976 32051 32053
+ 628 8
+ 5 2314
= 32055 32056
all 32057
spec 34 285 3289
spec 32058 1 32059
spec 15253 127 32060
subst 32047 32048 32039 32054 32061
refl 32043
law 32063
subst 32046 32042 32039 32062 32064
+ 31770 1
+ 17 1618
= 32066 32067
spec 25782 285 25783
spec 32068 15297 32069
subst 32038 32043 32040 32065 32070
subst 32038 32040 32031 32041 32071
+ 31768 128
+ 31770 15641
= 32074 32066
refl 32073
law 32076
subst 32075 128 15297 31192 32077
+ 1 15641
= 32033 32079
refl 32032
law 32081
subst 32080 584 31768 31870 32082
subst 32035 32073 32036 32078 32083
subst 32035 32036 32031 32072 32084
subst 32034 32032 32031 32085 32082
+ 19976 13
+ 142 621
+ 32088 15709
= 32089 1
+ 1 31768
+ 127 32091
+ 5 31770
+ 142 32093
= 32094 1
+ 127 31768
+ 1 32096
+ 142 31770
+ 5 32098
= 32099 8
+ 142 25
= 32101 31682
spec 26273 5 26274
spec 32102 285 32103
refl 32097
law 32105
subst 32100 32096 32030 32104 32106
spec 19986 31768 26281
subst 32095 32097 32031 32107 32108
+ 285 13
+ 127 32110
+ 621 15709
+ 142 32112
= 32113 143
= 32112 1
+ 1 584
+ 5 11749
= 32117 8
refl 32116
law 32119
subst 32118 584 31768 31870 32120
spec 15253 5 32060
subst 32115 32116 32091 32121 32122
refl 32111
law 32124
subst 32114 32110 32091 32123 32125
+ 32088 1
+ 142 1618
= 32127 32128
= 15786 26270
all 32130
spec 23 127 3289
spec 32131 285 32132
spec 32129 13 32133
subst 32090 32111 32092 32126 32134
subst 32090 32092 32031 32109 32135
+ 19976 8
+ 32088 18
= 32138 32127
refl 32137
law 32140
subst 32139 8 13 15735 32141
+ 1 18
= 32025 32143
refl 32022
law 32145
subst 32144 19925 19976 32051 32146
subst 32029 32137 32087 32142 32147
subst 32029 32087 32031 32136 32148
subst 32029 32031 32032 32086 32149
subst 32028 128 17 31759 32150
subst 32026 584 142 31749 32151
mp 32023 32024 32152
intro 32153
mp 32021 3289 32154
intro 32155
gen 32156
mp 131 3289 32157
intro 32158
dne 32159
mp 32016 3289 32160
intro 32161
gen 32162
mp 146 3289 32163
intro 32164
dne 32165
intro 32166
intro 32167
gen 32168
gen 32169
gen 32170
gen 32171
mp 160 32011 32172
intro 32173
= 19984 17
spec 17287 8 3289
+ 285 18
= 32177 1
= 32177 13
= 1 23402
subst 32180 15641 127 3289 23519
subst 1858 127 15641 32181 10263
+ 1 31115
+ 23402 5
= 1 32184
= 32184 1
+ 23687 5
= 32187 1
+ 5 14895
spec 32 142 26133
+ 17 584
= 32191 25
spec 15014 1 15015
refl 19985
law 32194
subst 32192 143 14895 32193 32195
+ 23687 1
+ 17 1505
= 32197 32198
spec 25782 142 25783
spec 32199 1 32200
subst 32188 19985 32189 32196 32201
subst 32188 32189 32183 32190 32202
= 32184 13
spec 15014 5 15015
refl 15775
law 32206
subst 32204 15641 31115 32205 32207
subst 32186 31703 32183 32203 32208
subst 32185 15775 32183 32209 32207
+ 142 13
+ 285 15709
= 32212 1
+ 5 23402
= 32214 8
refl 32079
law 32216
subst 32215 15641 31115 32205 32217
spec 15254 1 15255
spec 26272 5 32219
subst 32213 32079 32183 32218 32220
= 32177 1505
refl 19984
law 32223
subst 32222 8 13 15735 32224
subst 32178 32211 32183 32221 32225
subst 32178 32183 15775 32210 32226
subst 32179 15641 127 32182 32227
subst 32178 128 17 31759 32228
mp 32175 32176 32229
intro 32230
mp 17289 3289 32231
intro 32232
gen 32233
mp 131 3289 32234
intro 32235
dne 32236
mp 1490 3289 32237
intro 32238
gen 32239
mp 131 3289 32240
intro 32241
dne 32242
intro 32243
intro 32244
gen 32245
gen 32246
gen 32247
mp 141 32174 32248
intro 32249
= 14813 1
spec 121 0 3289
= 19729 1
subst 32253 5 1 3289 14815
mp 32251 32252 32254
intro 32255
intro 32256
gen 32257
gen 32258
mp 126 32250 32259
intro 32260
= 21802 208
spec 115 51 3289
= 1 6
subst 32264 208 328 21829 31499
subst 21807 328 208 32265 21804
mp 32262 32263 32266
intro 32267
gen 32268
mp 118 32261 32269
intro 32270
spec 110 1 3289
mp 3 32272 14205
intro 32273
gen 32274
mp 113 32271 32275
intro 32276
= 16863 1
spec 105 0 3289
mp 32278 32279 21812
intro 32280
gen 32281
mp 108 32277 32282
intro 32283
* 1 0
= 32285 0
spec 100 0 3289
mul0 1
law 32288
mp 32286 32287 32289
intro 32290
gen 32291
mp 103 32284 32292
intro 32293
spec 95 1 3289
mp 56 32295 16682
intro 32296
gen 32297
mp 98 32294 32298
intro 32299
spec 90 51 3289
mp 53 32301 25934
intro 32302
gen 32303
mp 93 32300 32304
intro 32305
* 69 208
* 17 236
= 32307 32308
imp 84 32309
all 32310
* 59 0
* 5 32285
= 32312 32313
ind 84
* 69 0
= 32316 1
= 14002 70
= 1 21201
refl 32285
law 32320
subst 32319 32285 0 32289 32321
refl 21201
law 32323
subst 32318 0 32285 32322 32324
= 1 14002
mul0 5
law 32327
subst 32326 21201 0 32328 32324
subst 7902 21201 32313 32325 32329
mul0 59
law 32331
subst 32317 0 32313 32330 32332
mp 32314 32315 32333
* 462 6
= 32335 1
+ 82 69
* 462 5
+ 32338 462
= 32339 1
+ 83 69
+ 28963 462
= 32342 1
+ 59 5
* 17 32344
+ 69 17
* 127 32346
= 32347 370
= 1 31089
mulS 5 1
law 32350
refl 236
law 32352
subst 32349 236 32344 32351 32353
refl 32345
law 32355
subst 32348 32344 236 32354 32356
= 1 32347
* 127 1128
+ 28963 370
= 32359 32360
spec 26675 59 26676
spec 32361 5 32362
subst 32358 32345 32341 32363 32356
subst 32343 32345 32308 32357 32364
= 32339 28095
refl 32337
law 32367
subst 32366 82 83 3289 32368
subst 32340 32341 32308 32365 32369
mulS 69 1
law 32371
subst 32336 32337 32308 32370 32372
intro 32373
gen 32374
mp 32311 32334 32375
gen 32376
gen 32377
mp 87 32306 32378
intro 32379
* 2411 5
= 32381 1
* 1 18
* 5 2411
= 32384 1
+ 1539 64
+ 12471 9195
= 32387 1
+ 70 64
+ 163 9195
= 32390 1830
spec 66 1 3289
spec 65 5 32392
refl 32389
law 32394
subst 32391 64 59 32393 32395
= 32387 31168
spec 65 17 32392
refl 32386
law 32399
subst 32397 1539 70 32398 32400
subst 32388 32389 77 32396 32401
* 5 128
+ 12471 59
= 32403 32404
spec 73 17 25926
spec 32405 5 32406
subst 32385 32386 77 32402 32407
* 2411 1
* 1 2411
= 32409 32410
spec 66 18 3289
spec 32411 1 32412
subst 32382 32383 77 32408 32413
gen 32414
gen 32415
gen 32416
mp 81 32380 32417
intro 32418
* 17 31293
+ 69 235
= 32420 32421
imp 72 32422
all 32423
* 5 16863
+ 59 21201
= 32425 32426
ind 72
* 17 14813
= 32429 1
= 69 1
+ 59 0
+ 69 0
= 32433 1128
refl 32432
law 32435
subst 32434 0 21201 32329 32436
= 1 32433
add0 59
law 32439
subst 32438 32432 59 32440 32436
subst 32431 32432 32426 32437 32441
= 32429 70
refl 32425
law 32444
subst 32443 16863 1 21812 32445
subst 32430 59 32426 32442 32446
mp 32427 32428 32447
* 127 31308
= 32449 1
* 17 9
* 127 31306
= 32452 1
+ 68 17
* 127 18
+ 32455 127
= 32456 1
+ 71 17
+ 462 163
+ 32459 127
= 32460 1
+ 70 17
+ 69 32462
+ 163 127
+ 462 32464
= 32465 1146
mulS 17 1
law 32467
subst 31010 235 32462 32468 31012
refl 32463
law 32470
subst 32466 32462 235 32469 32471
+ 32459 1
+ 462 1830
= 32473 32474
+ 14256 1
+ 1801 8
= 32476 32477
all 32478
spec 23 69 3289
spec 32479 70 32480
spec 32475 17 32481
subst 32461 32463 32421 32472 32482
= 32456 15297
refl 32454
law 32485
subst 32484 68 71 3289 32486
subst 32457 32458 32421 32483 32487
mulS 17 8
law 32489
subst 32453 32454 32421 32488 32490
= 32449 370
refl 32420
law 32493
subst 32492 31293 9 31311 32494
subst 32450 32451 32421 32491 32495
intro 32496
gen 32497
mp 32424 32448 32498
gen 32499
gen 32500
mp 75 32419 32501
intro 32502
= 236 29815
imp 65 32504
all 32505
= 32285 48
ind 65
= 21201 1
= 1 14207
refl 48
law 32511
subst 32510 48 0 10265 32512
subst 32509 0 48 32513 32289
mp 32507 32508 32514
= 31089 1
= 32346 1
+ 64 5
* 6 17
= 1 32519
spec 62 1 3289
spec 61 5 32521
refl 29815
law 32523
subst 32520 29815 32518 32522 32524
= 32346 42
refl 32344
law 32527
subst 32526 59 64 3289 32528
subst 32517 32518 29815 32525 32529
subst 32516 32344 29815 32530 32351
intro 32531
gen 32532
mp 32506 32515 32533
gen 32534
mp 67 32503 32535
intro 32536
* 6 208
+ 236 208
= 32538 32539
imp 61 32540
all 32541
+ 32285 0
= 29933 32543
ind 61
= 29937 1
+ 21201 0
= 1 32547
add0 32285
law 32549
refl 32543
law 32551
subst 32548 32543 32285 32550 32552
subst 7902 32285 32543 32553 32322
subst 32546 0 32543 32554 29941
mp 32544 32545 32555
* 183 6
= 32557 1
+ 17319 183
= 32559 1
+ 60 6
+ 69 5
+ 32562 183
= 32563 1
+ 60 5
s 32565
+ 32562 17
s 32567
= 32568 1
+ 32344 1
s 32570
+ 32346 5
s 32572
= 32573 1
+ 32344 208
+ 32346 6
= 32576 31524
refl 32575
law 32578
subst 32577 32344 236 32354 32579
= 1 32576
addS 32344 1
law 32582
subst 32581 32575 32571 32583 32579
subst 32574 32575 32539 32580 32584
= 32568 208
+ 32562 1
+ 1128 5
= 32587 32588
+ 554 1
+ 1146 5
= 32590 32591
all 32592
spec 29 59 3289
spec 32593 1 32594
spec 32589 5 32595
refl 32566
law 32597
subst 32586 32565 32570 32596 32598
subst 32569 32571 32539 32585 32599
addS 60 5
law 32601
subst 32564 32566 32539 32600 32602
= 32559 31528
subst 32604 58 60 3289 30061
subst 32560 32561 32539 32603 32605
mulS 6 1
law 32607
subst 32558 30059 32539 32606 32608
intro 32609
gen 32610
mp 32542 32556 32611
gen 32612
mp 63 32537 32613
intro 32614
* 51 208
= 32616 208
imp 56 32617
all 32618
* 51 0
= 32620 0
ind 56
mul0 51
law 32623
mp 32621 32622 32624
* 51 6
= 32626 1
+ 55 51
+ 251 51
= 32629 1
+ 55 0
s 32631
+ 251 0
s 32633
= 32634 1
subst 21822 55 1 3289 21824
= 32634 208
add0 55
law 32638
refl 32632
law 32640
subst 32637 32631 55 32639 32641
subst 32635 21792 208 32636 32642
addS 55 0
law 32644
subst 32630 32632 208 32643 32645
mulS 51 1
law 32647
subst 32627 32628 208 32646 32648
intro 32649
gen 32650
mp 32619 32625 32651
mp 57 32615 32652
intro 32653
= 25874 1
+ 32285 1
+ 21201 5
= 32657 1
= 32657 13
refl 32656
law 32660
subst 32659 32285 0 32289 32661
subst 32658 2 1 14205 32662
mulS 1 0
law 32664
subst 32655 32656 1 32663 32665
gen 32666
mp 54 32654 32667
intro 32668
= 10439 0
imp 49 32670
all 32671
* 0 0
= 32673 0
ind 49
mul0 0
law 32676
mp 32674 32675 32677
* 0 6
= 32679 1
+ 48 0
+ 14207 0
= 32682 1
add0 48
law 32684
subst 32683 48 0 3289 32685
mulS 0 1
law 32687
subst 32680 32681 0 32686 32688
intro 32689
gen 32690
mp 32672 32678 32691
mp 50 32669 32692
intro 32693
= 128 25
imp 32695 17143
= 143 8
imp 32697 14275
all 32698
spec 40 17 3289
spec 32699 5 32700
spec 32696 1 32701
= 150 1
= 15262 1
spec 14 5 21803
subst 32704 13 8 32705 3289
subst 32703 42 8 32706 15300
mp 36 32702 32707
intro 32708
gen 32709
gen 32710
gen 32711
mp 47 32694 32712
intro 32713
+ 17 208
= 32715 31293
imp 32716 37
imp 38 32717
all 32718
= 14813 16863
imp 32720 119
ind 38
subst 32253 16863 1 21812 3289
subst 1817 14813 1 32723 31540
intro 32724
mp 32721 32722 32725
= 31576 9
inj 25 8
law 32728
+ 127 6
= 32730 1
subst 32731 31293 9 31311 3289
= 1 32730
addS 17 1
law 32734
refl 32715
law 32736
subst 32733 32715 31576 32735 32737
subst 31579 32715 9 32732 32738
mp 32727 32729 32739
mp 36 3289 32740
intro 32741
intro 32742
gen 32743
mp 32719 32726 32744
gen 32745
gen 32746
mp 41 32714 32747
intro 32748
+ 127 18
= 32750 1
+ 2411 5
= 32752 1
+ 15709 1
+ 15839 1
= 32755 26528
spec 25782 17 25783
spec 32756 1 32757
= 32752 13
spec 15298 5 15299
refl 19
law 32761
subst 32759 18 15709 32760 32762
subst 32753 32754 31 32758 32763
= 1 32752
+ 2411 1
= 32766 26527
spec 20004 5 20005
spec 32767 1 32768
subst 32765 19 20 32769 32762
subst 32751 19 31 32764 32770
gen 32771
gen 32772
gen 32773
mp 35 32749 32774
intro 32775
+ 17 13
+ 150 17
= 1 32778
spec 20004 1 20005
spec 25781 5 32780
refl 26
law 32782
subst 32779 26 32777 32781 32783
= 32750 128
refl 20
law 32786
subst 32785 8 13 15735 32787
subst 32751 32777 26 32784 32788
subst 32753 20 26 32789 32769
gen 32790
gen 32791
gen 32792
mp 30 32776 32793
intro 32794
+ 18 208
+ 17 31293
= 32796 32797
imp 21 32798
all 32799
+ 8 0
+ 5 16863
= 32801 32802
ind 21
+ 18 0
= 32805 1
= 18 25
= 1 14813
refl 16863
law 32809
subst 32808 16863 1 21812 32810
subst 32807 1 16863 32811 10733
add0 8
law 32813
subst 32806 8 32802 32812 32814
mp 32803 32804 32815
+ 2411 6
= 32817 1
s 19
s 32752
= 32820 1
s 20
s 32750
= 32823 1
+ 17 9
+ 127 31306
= 32826 128
refl 32825
law 32828
subst 32827 9 31293 31314 32829
= 1 32826
addS 17 8
law 32832
subst 32831 32825 32822 32833 32829
subst 32824 32825 32797 32830 32834
= 32820 208
refl 32819
law 32837
subst 32836 19 20 3289 32838
subst 32821 32822 32797 32835 32839
addS 18 1
law 32841
subst 32818 32819 32797 32840 32842
intro 32843
gen 32844
mp 32800 32816 32845
gen 32846
gen 32847
mp 24 32795 32848
intro 32849
= 31293 28278
imp 14 32851
all 32852
= 16863 2
ind 14
= 1 15776
refl 2
law 32857
subst 32856 2 1 14205 32858
subst 32251 1 2 32859 21812
mp 32854 32855 32860
s 13
= 1 28281
spec 11 1 3289
spec 10 5 32864
subst 32863 28278 32862 32865 28326
= 31306 208
refl 9
law 32868
subst 32867 8 13 3289 32869
subst 31307 32862 28278 32866 32870
subst 31536 9 28278 32871 31311
intro 32872
gen 32873
mp 32853 32861 32874
gen 32875
mp 16 32850 32876
intro 32877
+ 6 208
s 31293
= 32879 32880
imp 10 32881
all 32882
+ 208 0
= 32884 21808
ind 10
+ 6 0
= 32887 1
subst 31480 1 16863 32811 31499
add0 208
law 32890
subst 32888 208 21808 32889 32891
mp 32885 32886 32892
+ 183 6
= 32894 1
s 7
s 28284
= 32897 1
s 9
s 31306
= 32900 208
refl 32899
law 32902
subst 32901 9 31293 31314 32903
= 32897 208
refl 32896
law 32906
subst 32905 7 9 3289 32907
subst 32898 32899 32880 32904 32908
addS 6 1
law 32910
subst 32895 32896 32880 32909 32911
intro 32912
gen 32913
mp 32883 32893 32914
gen 32915
mp 12 32878 32916
intro 32917
+ 0 208
= 32919 208
imp 3 32920
all 32921
+ 0 0
= 32923 0
ind 3
mp 32924 32925 10729
+ 0 6
= 32927 1
s 2
s 15776
= 32930 208
refl 32929
law 32932
subst 32931 2 1 3289 32933
addS 0 1
law 32935
subst 32928 32929 208 32934 32936
intro 32937
gen 32938
mp 32922 32926 32939
mp 4 32918 32940"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 13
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
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 13 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 12 result15
    (link Peanis.Theory.pa target part15.rest 5 result16
    (link Peanis.Theory.pa target part16.rest 2 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((((n4 * n5) + n6) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 * n3) = n2)) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n3 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (((n4 * n5) + n6) = n2))))) → (∃ n6 : Nat, ((n1 * n6) = n5))))))))))))) :=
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
