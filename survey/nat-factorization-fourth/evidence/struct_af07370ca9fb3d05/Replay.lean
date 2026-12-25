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
v n10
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
v n11
* 11 67
s 68
+ 69 3
s 42
* 71 13
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 57 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
imp 66 86
imp 48 87
all 88
all 89
v n7
s 91
+ 92 3
v n8
s 94
* 95 11
s 96
= 93 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 91
= 5 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 110 7
imp 90 111
imp 112 7
imp 113 7
imp 41 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
v n6
s 123
+ 124 3
= 125 97
imp 126 7
all 127
imp 128 7
+ 102 123
= 5 130
imp 131 7
all 132
imp 133 7
imp 134 7
imp 129 135
imp 136 7
imp 137 7
imp 90 138
imp 139 7
imp 140 7
imp 41 141
imp 142 7
imp 143 7
all 144
imp 145 7
imp 146 7
all 147
imp 148 7
= 4 91
imp 150 7
all 151
imp 152 7
= 12 94
imp 154 7
all 155
imp 156 7
= 3 91
imp 19 158
imp 157 159
all 160
imp 161 7
imp 153 162
imp 163 7
+ 94 3
= 165 1
imp 166 7
all 167
imp 168 7
= 13 0
imp 169 170
= 57 0
imp 172 170
v n9
= 43 174
imp 175 7
all 176
imp 177 7
v n13
* 11 179
s 180
+ 181 3
= 182 73
imp 183 7
all 184
imp 185 7
+ 78 180
= 57 187
imp 188 7
all 189
imp 190 7
imp 191 7
imp 186 192
imp 193 7
imp 66 194
imp 178 195
all 196
all 197
s 13
+ 199 3
* 92 11
s 201
= 200 202
imp 203 7
all 204
imp 205 7
* 3 202
+ 207 13
= 5 208
imp 209 7
all 210
imp 211 7
imp 212 7
imp 206 213
imp 214 7
imp 215 7
imp 198 216
imp 217 7
imp 218 7
imp 41 219
imp 220 7
imp 221 7
all 222
imp 223 7
imp 224 7
all 225
imp 226 7
* 3 11
v n5
= 228 229
imp 230 7
imp 227 231
imp 232 7
imp 233 7
all 234
imp 235 7
= 4 94
imp 237 7
all 238
imp 239 7
imp 172 7
* 94 3
= 242 11
imp 243 7
all 244
imp 245 7
imp 246 7
imp 241 247
imp 240 248
imp 249 7
imp 236 250
imp 251 7
imp 252 7
imp 173 253
imp 254 7
imp 255 7
imp 171 256
imp 257 7
imp 258 7
all 259
imp 260 7
imp 164 261
imp 164 7
= 5 0
imp 263 264
imp 265 7
imp 262 266
imp 267 7
= 43 91
imp 269 7
all 270
imp 271 7
imp 272 87
all 273
all 274
s 57
+ 276 3
s 229
* 278 11
s 279
= 277 280
imp 281 7
all 282
imp 283 7
* 3 280
+ 285 57
= 5 286
imp 287 7
all 288
imp 289 7
imp 290 7
imp 284 291
imp 292 7
imp 293 7
imp 275 294
imp 295 7
imp 296 7
imp 41 297
imp 298 7
imp 299 7
all 300
imp 301 7
imp 302 7
all 303
imp 304 7
= 11 0
= 3 0
imp 306 307
+ 1 3
= 309 5
imp 310 7
all 311
imp 312 7
= 50 13
imp 314 7
all 315
imp 316 7
* 5 11
+ 318 3
= 319 229
imp 320 7
imp 317 321
imp 322 7
imp 323 7
all 324
imp 325 7
imp 313 326
imp 327 7
imp 308 328
imp 329 7
imp 330 18
imp 305 331
imp 268 332
imp 149 333
imp 122 334
all 335
all 336
all 337
all 338
all 339
imp 26 340
all 341
all 342"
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
= 55 5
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
= 7 17
imp 236 89
all 237
imp 238 89
imp 205 239
all 240
all 241
s 132
+ 243 1
v n5
s 245
= 244 246
imp 247 89
all 248
imp 249 89
* 243 5
+ 251 117
= 252 245
* 243 1
+ 254 17
= 255 245
imp 256 209
imp 253 257
imp 250 258
all 259
all 260
all 261
all 262
all 263
all 264
s 117
= 174 266
imp 267 89
all 268
imp 269 89
* 266 1
+ 271 17
= 272 132
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
= 7 266
imp 280 89
all 281
imp 282 89
+ 271 5
= 284 132
imp 285 89
all 286
imp 287 89
imp 288 89
imp 283 289
imp 290 89
imp 291 109
imp 279 292
all 293
all 294
all 295
all 296
* 173 117
s 298
= 7 299
imp 300 89
all 301
imp 302 89
* 1 299
+ 304 5
= 132 305
imp 306 89
all 307
imp 308 89
imp 309 89
imp 303 310
imp 311 89
* 299 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 303 319
imp 320 89
imp 312 321
all 322
all 323
all 324
all 325
* 266 132
s 327
= 174 328
imp 329 89
all 330
imp 331 89
* 1 328
+ 333 17
= 245 334
imp 335 89
all 336
imp 337 89
imp 338 89
imp 332 339
imp 340 89
= 7 328
imp 342 89
all 343
imp 344 89
+ 333 5
= 245 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 345 351
imp 352 89
imp 353 109
imp 341 354
all 355
all 356
all 357
all 358
all 359
s 51
+ 361 1
* 51 5
s 363
= 362 364
imp 365 89
all 366
imp 367 89
* 1 364
+ 369 51
= 17 370
imp 371 89
all 372
imp 373 89
imp 374 89
imp 368 375
imp 376 89
= 174 0
imp 378 89
all 379
imp 380 89
v n6
* 5 382
s 383
+ 384 1
s 173
* 386 117
s 387
= 385 388
imp 389 89
all 390
imp 391 89
* 1 388
+ 393 383
= 132 394
imp 395 89
all 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
imp 312 401
imp 381 402
all 403
all 404
+ 266 1
= 406 364
imp 407 89
all 408
imp 409 89
+ 369 117
= 17 411
imp 412 89
all 413
imp 414 89
imp 415 89
imp 410 416
imp 417 89
imp 418 89
imp 405 419
imp 420 89
imp 421 89
imp 377 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
= 1 51
imp 430 431
all 432
all 433
+ 51 1
= 435 6
imp 436 89
all 437
imp 438 89
all 439
= 284 17
imp 441 89
all 442
imp 443 89
imp 444 89
imp 283 445
imp 446 89
imp 447 89
all 448
imp 449 89
all 450
all 451
imp 321 312
all 453
all 454
all 455
all 456
imp 312 89
all 458
imp 459 89
all 460
all 461
all 462
s 382
= 174 464
imp 465 89
all 466
imp 467 89
v n7
* 5 469
s 470
+ 471 1
= 472 388
imp 473 89
all 474
imp 475 89
+ 393 470
= 132 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 476 482
imp 483 89
imp 312 484
imp 468 485
all 486
all 487
s 243
* 489 5
s 490
= 406 491
imp 492 89
all 493
imp 494 89
* 1 491
+ 496 117
= 17 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 495 502
imp 503 89
imp 504 89
imp 488 505
imp 506 89
imp 507 89
imp 377 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 513 89
all 514
imp 515 89
= 174 469
imp 517 89
all 518
imp 519 89
v n8
* 5 521
s 522
+ 523 1
= 524 388
imp 525 89
all 526
imp 527 89
+ 393 522
= 132 529
imp 530 89
all 531
imp 532 89
imp 533 89
imp 528 534
imp 535 89
imp 312 536
imp 520 537
all 538
all 539
* 246 5
s 541
= 406 542
imp 543 89
all 544
imp 545 89
* 1 542
+ 547 117
= 17 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
imp 555 89
imp 540 556
imp 557 89
imp 558 89
imp 377 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
* 1 117
= 5 568
imp 569 89
imp 567 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 516 575
all 576
all 577
all 578
= 435 17
imp 580 89
all 581
imp 582 89
= 435 5
imp 584 89
all 585
imp 586 89
= 435 69
imp 588 89
all 589
imp 590 89
imp 587 591
imp 583 592
all 593
all 594
= 174 382
imp 596 89
all 597
imp 598 89
imp 599 485
all 600
all 601
s 251
= 406 603
imp 604 89
all 605
imp 606 89
* 1 603
+ 608 117
= 17 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 607 614
imp 615 89
imp 616 89
imp 602 617
imp 618 89
imp 619 89
imp 377 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 628 587
all 629
all 630
imp 587 631
all 632
= 362 117
imp 634 89
all 635
imp 636 89
= 59 132
imp 638 89
all 639
imp 640 89
imp 431 89
= 1 117
imp 642 643
imp 641 644
all 645
imp 646 89
imp 637 647
imp 648 89
= 133 51
imp 650 89
all 651
imp 652 89
= 17 0
imp 653 654
= 132 0
imp 656 654
= 174 521
imp 658 89
all 659
imp 660 89
v n9
* 5 662
s 663
+ 664 1
= 665 388
imp 666 89
all 667
imp 668 89
+ 393 663
= 132 670
imp 671 89
all 672
imp 673 89
imp 674 89
imp 669 675
imp 676 89
imp 312 677
imp 661 678
all 679
all 680
* 464 5
s 682
= 406 683
imp 684 89
all 685
imp 686 89
* 1 683
+ 688 117
= 17 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 687 694
imp 695 89
imp 696 89
imp 681 697
imp 698 89
imp 699 89
imp 377 700
imp 701 89
imp 702 89
all 703
imp 704 89
imp 705 89
all 706
imp 707 89
= 64 245
imp 709 89
imp 708 710
imp 711 89
imp 712 89
all 713
imp 714 89
= 362 132
imp 716 89
all 717
imp 718 89
imp 656 89
* 132 1
= 721 5
imp 722 89
all 723
imp 724 89
imp 725 89
imp 720 726
imp 719 727
imp 728 89
imp 715 729
imp 730 89
imp 731 89
imp 657 732
imp 733 89
imp 734 89
imp 655 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 649 740
imp 649 89
= 5 0
imp 742 743
imp 744 89
imp 741 745
imp 746 89
imp 747 629
all 748
all 749
all 750
all 751
= 244 542
imp 753 89
all 754
imp 755 89
+ 547 132
= 17 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 756 762
imp 763 89
imp 764 89
imp 540 765
imp 766 89
imp 767 89
imp 377 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 773 89
all 774
imp 775 89
imp 567 109
imp 776 777
all 778
all 779
all 780
all 781
+ 245 1
= 783 51
imp 784 89
all 785
imp 786 89
imp 787 654
= 117 0
imp 789 654
v n10
* 5 791
s 792
+ 793 1
= 794 388
imp 795 89
all 796
imp 797 89
+ 393 792
= 132 799
imp 800 89
all 801
imp 802 89
imp 803 89
imp 798 804
imp 805 89
imp 312 806
imp 661 807
all 808
all 809
imp 810 697
imp 811 89
imp 812 89
imp 377 813
imp 814 89
imp 815 89
all 816
imp 817 89
imp 818 89
all 819
imp 820 89
* 1 17
= 822 132
imp 823 89
imp 821 824
imp 825 89
imp 826 89
all 827
imp 828 89
= 362 245
imp 830 89
all 831
imp 832 89
imp 789 89
* 245 1
= 835 17
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 833 841
imp 842 89
imp 829 843
imp 844 89
imp 845 89
imp 790 846
imp 847 89
imp 848 89
imp 788 849
imp 850 89
imp 520 678
all 852
all 853
imp 854 556
imp 855 89
imp 856 89
imp 377 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
= 64 117
imp 865 866
imp 851 867
all 868
all 869
all 870
all 871
all 872
imp 628 641
imp 747 874
all 875
all 876
all 877
all 878
imp 587 202
all 880
= 406 245
imp 882 89
all 883
imp 884 89
* 132 117
+ 886 17
= 887 245
imp 888 89
imp 885 889
imp 890 89
= 7 245
imp 892 89
all 893
imp 894 89
* 132 5
+ 896 1
= 897 245
imp 898 89
imp 895 899
imp 900 89
= 117 5
= 17 1
imp 903 89
imp 902 904
imp 905 89
imp 901 906
imp 891 907
all 908
all 909
all 910
all 911
all 912
all 913
imp 654 743
= 435 117
imp 916 89
all 917
imp 918 89
= 7 132
imp 920 89
all 921
imp 922 89
* 117 17
+ 924 1
= 925 132
imp 926 89
imp 923 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 919 932
imp 933 89
imp 915 934
imp 935 89
imp 654 196
+ 153 1
= 938 132
imp 939 89
imp 923 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 919 945
imp 946 89
imp 937 947
imp 948 89
imp 949 109
imp 936 950
all 951
all 952
all 953
all 954
= 7 117
imp 956 89
all 957
imp 958 89
+ 69 1
= 960 117
imp 961 89
imp 959 962
imp 963 89
imp 964 936
all 965
all 966
all 967
all 968
= 59 245
imp 970 89
all 971
imp 972 89
= 1 132
imp 642 974
imp 973 975
all 976
imp 977 89
imp 719 978
imp 979 89
imp 787 789
= 245 0
imp 982 789
= 174 662
imp 984 89
all 985
imp 986 89
imp 987 807
all 988
all 989
s 469
* 991 5
s 992
= 406 993
imp 994 89
all 995
imp 996 89
* 1 993
+ 998 117
= 17 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
imp 1006 89
imp 990 1007
imp 1008 89
imp 1009 89
imp 377 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
= 64 382
imp 1019 89
imp 1018 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 982 89
= 835 5
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1026 1031
imp 833 1032
imp 1033 89
imp 1025 1034
imp 1035 89
imp 1036 89
imp 983 1037
imp 1038 89
imp 1039 89
imp 981 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 980 1045
imp 980 89
imp 1047 654
imp 1048 89
imp 1046 1049
imp 1050 89
imp 743 196
= 960 245
imp 1053 89
imp 959 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 583 1059
imp 1060 89
imp 1052 1061
imp 1062 89
imp 1063 638
imp 776 1064
imp 1051 1065
all 1066
all 1067
all 1068
all 1069
all 1070
* 5 245
s 1072
+ 1073 1
= 1074 388
imp 1075 89
all 1076
imp 1077 89
+ 393 1072
= 132 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1078 1084
imp 1085 89
imp 312 1086
imp 381 1087
all 1088
all 1089
imp 377 89
imp 1090 1091
imp 1092 89
imp 1093 89
imp 377 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
all 1102
* 117 1
= 1104 17
imp 1105 89
all 1106
imp 1107 89
= 1104 69
imp 1109 89
all 1110
imp 1111 89
imp 1108 1112
all 1113
all 1114
all 1115
imp 178 113
all 1117
all 1118
= 25 69
imp 1120 89
all 1121
imp 1122 89
imp 587 1123
all 1124
all 1125
= 8 117
imp 1127 89
all 1128
imp 1129 89
= 59 17
imp 1131 89
all 1132
imp 1133 89
imp 1130 1134
imp 587 1135
all 1136
imp 126 89
imp 1137 1138
imp 1139 89
imp 1140 89
imp 587 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
all 1146
all 1147
* 5 5
* 5 1149
s 1150
= 58 1151
imp 1152 89
all 1153
imp 1154 89
imp 587 1155
all 1156
* 924 59
* 153 70
= 1158 1159
all 1160
all 1161
all 1162
all 1163
= 435 132
imp 1165 89
all 1166
imp 1167 89
= 8 132
imp 1169 89
all 1170
imp 1171 89
imp 1172 973
imp 587 1173
all 1174
= 25 117
imp 1176 89
all 1177
imp 1178 89
* 173 245
s 1180
* 1181 5
* 266 245
s 1183
* 1184 1
s 1185
= 1182 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 239 1193
imp 1179 1194
imp 1175 1195
imp 1168 1196
all 1197
all 1198
all 1199
all 1200
s 70
* 5 1202
+ 1203 1
* 17 1204
s 1205
s 69
* 1207 1202
= 1206 1208
all 1209
all 1210
all 1211
= 59 117
imp 1213 89
all 1214
imp 1215 89
imp 209 1216
imp 587 1217
all 1218
* 6 132
s 1220
* 1221 1
* 328 17
s 1223
= 1222 1224
imp 1225 89
all 1226
imp 1227 89
imp 959 1228
all 1229
imp 1230 89
all 1231
imp 1232 89
imp 1219 1233
imp 583 1234
all 1235
all 1236
s 271
+ 924 5
* 1238 1239
+ 17 1240
* 1 1239
+ 1242 17
* 1243 266
+ 1244 5
= 1241 1245
all 1246
all 1247
all 1248
all 1249
* 328 1
= 1251 5
imp 1252 89
all 1253
imp 1254 89
+ 245 5
= 1256 334
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 332 1261
imp 1262 89
imp 1255 1263
imp 341 1264
all 1265
all 1266
all 1267
all 1268
all 1269
imp 1130 641
imp 587 1271
all 1272
= 5 334
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 332 1278
imp 1279 89
= 174 245
imp 1281 89
all 1282
imp 1283 89
* 173 382
s 1285
= 7 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 5
= 469 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
= 117 1292
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1290 1304
imp 1305 89
imp 1299 1306
imp 1284 1307
all 1308
all 1309
imp 1310 89
imp 1280 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1130 1316
imp 1273 1317
imp 919 1318
all 1319
all 1320
all 1321
all 1322
imp 312 1172
all 1324
all 1325
all 1326
all 1327
= 133 5
imp 1329 89
all 1330
imp 1331 89
* 173 132
s 1333
= 7 1334
imp 1335 89
all 1336
imp 1337 89
* 1 1334
+ 1339 5
= 117 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1338 1345
imp 1346 89
imp 1299 1347
imp 1284 1348
all 1349
all 1350
imp 1351 89
all 1352
imp 1353 89
imp 1332 1354
imp 1137 1355
imp 587 1356
all 1357
all 1358
all 1359
all 1360
* 173 469
s 1362
= 7 1363
imp 1364 89
all 1365
imp 1366 89
* 1 1363
+ 1368 5
= 521 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1367 1374
imp 1375 89
imp 1376 312
imp 599 1377
all 1378
all 1379
imp 1380 89
imp 616 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
all 1389
all 1390
all 1391
all 1392
* 173 521
s 1394
= 7 1395
imp 1396 89
all 1397
imp 1398 89
* 1 1395
+ 1400 5
= 662 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1399 1406
imp 1407 89
imp 1408 1299
imp 1284 1409
all 1410
all 1411
= 174 117
imp 1413 89
all 1414
imp 1415 89
= 245 1340
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1338 1421
imp 1422 89
imp 1423 1299
imp 1416 1424
imp 1412 1425
all 1426
all 1427
all 1428
all 1429
all 1430
all 1431
all 1432
* 117 245
s 1434
+ 1435 1
= 1436 491
imp 1437 89
all 1438
imp 1439 89
+ 496 1434
= 17 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1440 1446
imp 1447 89
imp 1448 89
imp 488 1449
imp 1450 89
imp 1451 89
imp 377 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 628 1460
all 1461
all 1462
all 1463
imp 628 89
all 1465
imp 1466 89
all 1467
all 1468
= 70 5
imp 1470 89
all 1471
imp 1472 89
= 1104 5
imp 1474 89
all 1475
imp 1476 89
imp 1473 1477
imp 1108 1478
all 1479
all 1480
all 1481
imp 599 678
all 1483
all 1484
imp 1485 617
imp 1486 89
imp 1487 89
imp 377 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
+ 521 382
= 174 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 678
all 1502
all 1503
* 245 117
s 1505
+ 1506 1
+ 382 132
s 1508
* 1509 5
s 1510
= 1507 1511
imp 1512 89
all 1513
imp 1514 89
* 1 1511
+ 1516 1505
= 17 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1515 1522
imp 1523 89
imp 1524 89
imp 1504 1525
imp 1526 89
imp 1527 89
imp 377 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1496 1536
all 1537
all 1538
imp 628 1539
all 1540
all 1541
all 1542
= 244 683
imp 1544 89
all 1545
imp 1546 89
+ 688 132
= 17 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1547 1553
imp 1554 89
imp 1555 89
imp 681 1556
imp 1557 89
imp 1558 89
imp 377 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 865 1473
imp 1567 1568
imp 137 1569
all 1570
all 1571
all 1572
all 1573
all 1574
imp 654 89
* 924 1
= 1577 153
imp 1578 89
all 1579
imp 1580 89
imp 1581 1473
imp 1576 1582
all 1583
all 1584
all 1585
imp 520 807
all 1587
all 1588
imp 1589 556
imp 1590 89
imp 1591 89
imp 377 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 866
all 1601
imp 1018 641
all 1603
= 133 17
imp 1605 89
all 1606
imp 1607 89
imp 1604 1608
imp 1608 1604
imp 1610 89
imp 1609 1611
imp 1612 89
imp 1031 1613
imp 1602 1614
imp 1576 1615
imp 833 1616
all 1617
all 1618
all 1619
all 1620
all 1621
imp 653 743
imp 866 89
imp 865 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1576 726
imp 719 1630
imp 1631 89
imp 1629 1632
imp 1633 89
imp 1634 89
imp 915 1635
imp 1636 89
imp 1637 89
imp 1623 1638
imp 1639 89
all 867
imp 1640 1641
all 1642
all 1643
all 1644
all 1645
imp 1640 1631
all 1647
all 1648
all 1649
all 1650
imp 865 641
all 1652
imp 1640 1653
all 1654
all 1655
all 1656
all 1657
= 118 51
imp 1659 89
all 1660
imp 1661 89
imp 1662 743
= 0 0
imp 1664 743
= 64 0
imp 1666 89
imp 567 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1664 89
imp 1477 89
imp 1673 1674
imp 637 1675
imp 1676 89
imp 1672 1677
imp 1678 89
imp 1679 89
imp 1665 1680
imp 1681 89
imp 1682 89
imp 1663 1683
imp 1684 89
imp 1685 743
all 1686
all 1687
all 1688
imp 1640 1623
all 1690
all 1691
all 1692
all 1693
+ 382 1
= 1695 51
imp 1696 89
all 1697
imp 1698 89
imp 1699 789
imp 656 789
v n11
* 5 1702
s 1703
+ 1704 1
= 1705 388
imp 1706 89
all 1707
imp 1708 89
+ 393 1703
= 132 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 312 1717
imp 987 1718
all 1719
all 1720
imp 1721 1007
imp 1722 89
imp 1723 89
imp 377 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
= 568 245
imp 1733 89
imp 1732 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
= 362 382
imp 1740 89
all 1741
imp 1742 89
* 382 1
= 1744 117
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 720 1749
imp 1743 1750
imp 1751 89
imp 1739 1752
imp 1753 89
imp 1754 89
imp 1701 1755
imp 1756 89
imp 1757 89
imp 1700 1758
imp 1759 89
imp 1699 743
imp 656 743
imp 520 1718
all 1763
all 1764
imp 1765 556
imp 1766 89
imp 1767 89
imp 377 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 710
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
= 1744 5
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 720 1786
imp 1743 1787
imp 1788 89
imp 1781 1789
imp 1790 89
imp 1791 89
imp 1762 1792
imp 1793 89
imp 1794 89
imp 1761 1795
imp 1796 89
imp 1797 902
imp 1760 1798
all 1799
all 1800
all 1801
all 1802
all 1803
all 1804
imp 1797 89
all 1806
imp 1807 89
= 1 17
imp 1808 1809
all 1810
imp 1640 1811
all 1812
all 1813
all 1814
all 1815
imp 197 113
imp 1473 1817
all 1818
all 1819
= 48 5
imp 1821 89
all 1822
imp 1823 89
imp 1824 196
all 1825
imp 1134 109
imp 1473 1827
all 1828
all 1829
= 59 51
imp 1831 89
all 1832
imp 1833 89
imp 1834 431
all 1835
imp 196 743
= 52 5
imp 1838 89
imp 567 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
= 1104 51
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 197 1849
imp 637 1850
imp 1851 89
imp 1844 1852
imp 1853 89
imp 1854 89
imp 1837 1855
imp 1856 89
imp 1857 89
imp 1663 1858
imp 1859 89
imp 628 1860
imp 637 1861
all 1862
all 1863
all 1864
= 362 17
imp 1866 89
all 1867
imp 1868 89
imp 787 743
imp 1600 1624
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1576 1031
imp 833 1876
imp 1877 89
imp 1875 1878
imp 1879 89
imp 1880 89
imp 915 1881
imp 1882 89
imp 1883 89
imp 1870 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 1809
imp 776 1890
all 1891
all 1892
imp 1869 1893
all 1894
all 1895
imp 642 1809
imp 1216 1897
all 1898
imp 1899 89
imp 1869 1900
imp 1901 89
imp 789 743
= 64 132
imp 1904 89
imp 567 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 834 1674
imp 637 1911
imp 1912 89
imp 1910 1913
imp 1914 89
imp 1915 89
imp 1903 1916
imp 1917 89
imp 1918 89
imp 1663 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1902 1924
imp 1902 89
imp 1926 196
imp 1927 89
imp 1925 1928
imp 1929 89
imp 1930 1924
imp 1902 1931
all 1932
all 1933
all 1934
imp 980 1889
imp 1047 196
imp 1937 89
imp 1936 1938
imp 1939 89
imp 1940 1809
imp 776 1941
all 1942
all 1943
imp 1902 1944
all 1945
all 1946
+ 464 1
= 1948 993
imp 1949 89
all 1950
imp 1951 89
+ 998 382
= 17 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1952 1958
imp 1959 89
imp 1960 89
imp 990 1961
imp 1962 89
imp 1963 89
imp 377 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
= 59 469
imp 1973 89
all 1974
imp 1975 89
= 1 382
imp 642 1977
imp 1976 1978
all 1979
imp 1980 89
imp 1743 1981
imp 1982 89
+ 469 1
= 1984 51
imp 1985 89
all 1986
imp 1987 89
imp 1988 789
v n12
* 5 1990
s 1991
+ 1992 1
= 1993 388
imp 1994 89
all 1995
imp 1996 89
+ 393 1991
= 132 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 312 2005
imp 987 2006
all 2007
all 2008
imp 2009 1007
imp 2010 89
imp 2011 89
imp 377 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 710
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
= 362 469
imp 2026 89
all 2027
imp 2028 89
* 469 1
= 2030 5
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 720 2035
imp 2029 2036
imp 2037 89
imp 2025 2038
imp 2039 89
imp 2040 89
imp 1701 2041
imp 2042 89
imp 2043 89
imp 1989 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 1983 2049
imp 1983 89
imp 2051 654
imp 2052 89
imp 2050 2053
imp 2054 89
imp 1589 765
imp 2056 89
imp 2057 89
imp 377 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
= 960 132
imp 2067 89
imp 959 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 583 2073
imp 2074 89
imp 1052 2075
imp 2076 89
imp 2077 431
imp 2066 2078
imp 2055 2079
imp 1972 2080
all 2081
all 2082
all 2083
all 2084
imp 1902 2085
all 2086
all 2087
imp 1765 765
imp 2089 89
imp 2090 89
imp 377 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
= 59 521
imp 2100 89
all 2101
imp 2102 89
= 1 469
imp 642 2104
imp 2103 2105
all 2106
imp 2107 89
imp 2029 2108
imp 2109 89
+ 521 1
= 2111 51
imp 2112 89
all 2113
imp 2114 89
imp 2115 789
v n13
* 5 2117
s 2118
+ 2119 1
= 2120 388
imp 2121 89
all 2122
imp 2123 89
+ 393 2118
= 132 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2124 2130
imp 2131 89
imp 312 2132
imp 987 2133
all 2134
all 2135
imp 2136 1007
imp 2137 89
imp 2138 89
imp 377 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 710
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
= 362 521
imp 2153 89
all 2154
imp 2155 89
* 521 1
= 2157 5
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 720 2162
imp 2156 2163
imp 2164 89
imp 2152 2165
imp 2166 89
imp 2167 89
imp 1701 2168
imp 2169 89
imp 2170 89
imp 2116 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2110 2176
imp 2110 89
imp 2178 654
imp 2179 89
imp 2177 2180
imp 2181 89
= 174 791
imp 2183 89
all 2184
imp 2185 89
imp 2186 1718
all 2187
all 2188
s 521
* 2190 5
s 2191
= 1948 2192
imp 2193 89
all 2194
imp 2195 89
* 1 2192
+ 2197 382
= 17 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2196 2203
imp 2204 89
imp 2205 89
imp 2189 2206
imp 2207 89
imp 2208 89
imp 377 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
= 174 1702
imp 2218 89
all 2219
imp 2220 89
imp 2221 2006
all 2222
all 2223
+ 991 1
s 662
* 2226 5
s 2227
= 2225 2228
imp 2229 89
all 2230
imp 2231 89
* 1 2228
+ 2233 469
= 17 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2232 2239
imp 2240 89
imp 2241 89
imp 2224 2242
imp 2243 89
imp 2244 89
imp 377 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
= 59 662
imp 2254 89
all 2255
imp 2256 89
= 1 521
imp 642 2258
imp 2257 2259
all 2260
imp 2261 89
imp 2156 2262
imp 2263 89
+ 662 1
= 2265 51
imp 2266 89
all 2267
imp 2268 89
imp 2269 656
imp 982 656
v n14
* 5 2272
s 2273
+ 2274 1
= 2275 388
imp 2276 89
all 2277
imp 2278 89
+ 393 2273
= 132 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2279 2285
imp 2286 89
imp 312 2287
imp 2186 2288
all 2289
all 2290
= 406 2192
imp 2292 89
all 2293
imp 2294 89
+ 2197 117
= 17 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2295 2301
imp 2302 89
imp 2303 89
imp 2291 2304
imp 2305 89
imp 2306 89
imp 377 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 1020
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
= 362 662
imp 2321 89
all 2322
imp 2323 89
* 662 1
= 2325 5
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 1026 2330
imp 2324 2331
imp 2332 89
imp 2320 2333
imp 2334 89
imp 2335 89
imp 2271 2336
imp 2337 89
imp 2338 89
imp 2270 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2264 2344
imp 2264 89
imp 2346 789
imp 2347 89
imp 2345 2348
imp 2349 89
imp 661 2006
all 2351
all 2352
+ 246 1
= 2354 683
imp 2355 89
all 2356
imp 2357 89
+ 688 245
= 17 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2358 2364
imp 2365 89
imp 2366 89
imp 2353 2367
imp 2368 89
imp 2369 89
imp 377 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
= 938 245
imp 2379 89
imp 923 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 919 2385
imp 2386 89
imp 937 2387
imp 2388 89
imp 2389 431
imp 2378 2390
imp 2350 2391
imp 2253 2392
= 174 1990
imp 2394 89
all 2395
imp 2396 89
imp 2397 2133
all 2398
all 2399
+ 2190 1
s 791
* 2402 5
s 2403
= 2401 2404
imp 2405 89
all 2406
imp 2407 89
* 1 2404
+ 2409 521
= 17 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2408 2415
imp 2416 89
imp 2417 89
imp 2400 2418
imp 2419 89
imp 2420 89
imp 377 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
= 59 791
imp 2430 89
all 2431
imp 2432 89
= 1 662
imp 642 2434
imp 2433 2435
all 2436
imp 2437 89
imp 2324 2438
imp 2439 89
+ 791 1
= 2441 51
imp 2442 89
all 2443
imp 2444 89
imp 2445 982
= 382 0
imp 2447 982
v n15
* 5 2449
s 2450
+ 2451 1
= 2452 388
imp 2453 89
all 2454
imp 2455 89
+ 393 2450
= 132 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2456 2462
imp 2463 89
imp 312 2464
imp 2221 2465
all 2466
all 2467
= 406 2228
imp 2469 89
all 2470
imp 2471 89
+ 2233 117
= 17 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2472 2478
imp 2479 89
imp 2480 89
imp 2468 2481
imp 2482 89
imp 2483 89
imp 377 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
= 64 469
imp 2493 89
imp 2492 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
= 362 791
imp 2500 89
all 2501
imp 2502 89
imp 2447 89
* 791 1
= 2505 5
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2504 2510
imp 2503 2511
imp 2512 89
imp 2499 2513
imp 2514 89
imp 2515 89
imp 2448 2516
imp 2517 89
imp 2518 89
imp 2446 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2440 2524
imp 2440 89
imp 2526 656
imp 2527 89
imp 2525 2528
imp 2529 89
= 244 993
imp 2531 89
all 2532
imp 2533 89
+ 998 132
= 17 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2534 2540
imp 2541 89
imp 2542 89
imp 2136 2543
imp 2544 89
imp 2545 89
imp 377 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
= 960 382
imp 2555 89
imp 959 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 583 2561
imp 2562 89
imp 1052 2563
imp 2564 89
imp 2565 431
imp 2554 2566
imp 2530 2567
imp 2429 2568
all 2569
= 174 2117
imp 2571 89
all 2572
imp 2573 89
imp 2574 2288
all 2575
all 2576
+ 2226 1
s 1702
* 2579 5
s 2580
= 2578 2581
imp 2582 89
all 2583
imp 2584 89
* 1 2581
+ 2586 662
= 17 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2585 2592
imp 2593 89
imp 2594 89
imp 2577 2595
imp 2596 89
imp 2597 89
imp 377 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
= 59 1702
imp 2607 89
all 2608
imp 2609 89
= 1 791
imp 642 2611
imp 2610 2612
all 2613
imp 2614 89
imp 2503 2615
imp 2616 89
+ 1702 1
= 2618 51
imp 2619 89
all 2620
imp 2621 89
imp 2622 789
= 469 0
imp 2624 789
v n16
* 5 2626
s 2627
+ 2628 1
= 2629 388
imp 2630 89
all 2631
imp 2632 89
+ 393 2627
= 132 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2633 2639
imp 2640 89
imp 312 2641
imp 987 2642
all 2643
all 2644
imp 2645 1007
imp 2646 89
imp 2647 89
imp 377 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
= 64 521
imp 2657 89
imp 2656 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
= 362 1702
imp 2664 89
all 2665
imp 2666 89
imp 2624 89
* 1702 1
= 2669 5
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2668 2674
imp 2667 2675
imp 2676 89
imp 2663 2677
imp 2678 89
imp 2679 89
imp 2625 2680
imp 2681 89
imp 2682 89
imp 2623 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2617 2688
imp 2617 89
imp 2690 654
imp 2691 89
imp 2689 2692
imp 2693 89
imp 520 2288
all 2695
all 2696
imp 2697 765
imp 2698 89
imp 2699 89
imp 377 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
= 960 469
imp 2709 89
imp 959 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 583 2715
imp 2716 89
imp 1052 2717
imp 2718 89
imp 2719 431
imp 2708 2720
imp 2694 2721
imp 2606 2722
all 2723
all 2724
= 174 2272
imp 2726 89
all 2727
imp 2728 89
imp 2729 2465
all 2730
all 2731
s 1990
* 2733 5
s 2734
= 1948 2735
imp 2736 89
all 2737
imp 2738 89
* 1 2735
+ 2740 382
= 17 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2739 2746
imp 2747 89
imp 2748 89
imp 2732 2749
imp 2750 89
imp 2751 89
imp 377 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
= 59 1990
imp 2761 89
all 2762
imp 2763 89
= 1 1702
imp 642 2765
imp 2764 2766
all 2767
imp 2768 89
imp 2667 2769
imp 2770 89
+ 1990 1
= 2772 51
imp 2773 89
all 2774
imp 2775 89
imp 2776 789
v n17
* 5 2778
s 2779
+ 2780 1
= 2781 388
imp 2782 89
all 2783
imp 2784 89
+ 393 2779
= 132 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2785 2791
imp 2792 89
imp 312 2793
imp 987 2794
all 2795
all 2796
imp 2797 1007
imp 2798 89
imp 2799 89
imp 377 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 710
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
= 362 1990
imp 2814 89
all 2815
imp 2816 89
* 1990 1
= 2818 5
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 720 2823
imp 2817 2824
imp 2825 89
imp 2813 2826
imp 2827 89
imp 2828 89
imp 1701 2829
imp 2830 89
imp 2831 89
imp 2777 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2771 2837
imp 2771 89
imp 2839 654
imp 2840 89
imp 2838 2841
imp 2842 89
imp 520 2465
all 2844
all 2845
imp 2846 765
imp 2847 89
imp 2848 89
imp 377 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 2078
imp 2843 2858
imp 2760 2859
all 2860
all 2861
all 2862
imp 2645 1961
imp 2864 89
imp 2865 89
imp 377 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
= 59 2117
imp 2875 89
all 2876
imp 2877 89
= 1 1990
imp 642 2879
imp 2878 2880
all 2881
imp 2882 89
imp 2817 2883
imp 2884 89
+ 2117 1
= 2886 51
imp 2887 89
all 2888
imp 2889 89
imp 2890 789
v n18
* 5 2892
s 2893
+ 2894 1
= 2895 388
imp 2896 89
all 2897
imp 2898 89
+ 393 2893
= 132 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2899 2905
imp 2906 89
imp 312 2907
imp 987 2908
all 2909
all 2910
imp 2911 1007
imp 2912 89
imp 2913 89
imp 377 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 710
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
= 362 2117
imp 2928 89
all 2929
imp 2930 89
* 2117 1
= 2932 5
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 720 2937
imp 2931 2938
imp 2939 89
imp 2927 2940
imp 2941 89
imp 2942 89
imp 1701 2943
imp 2944 89
imp 2945 89
imp 2891 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2885 2951
imp 2885 89
imp 2953 654
imp 2954 89
imp 2952 2955
imp 2956 89
imp 520 2642
all 2958
all 2959
imp 2960 765
imp 2961 89
imp 2962 89
imp 377 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 2078
imp 2957 2972
imp 2874 2973
all 2974
all 2975
all 2976
all 2977
imp 2264 2978
hyp
spec 2087 382 2980
spec 2979 245 2981
mp 2110 2982 2980
spec 2863 117 2983
spec 2725 17 2984
spec 2570 5 2985
spec 2393 1 2986
mp 2217 2987 2980
mp 2182 2988 2980
mp 2099 2989 2980
= 925 5
imp 2991 89
imp 923 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 919 2997
imp 2998 89
imp 915 2999
imp 3000 89
= 2225 2192
imp 3002 89
all 3003
imp 3004 89
+ 2197 469
= 17 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3005 3011
imp 3012 89
imp 3013 89
imp 2189 3014
imp 3015 89
imp 3016 89
imp 377 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
= 2401 2228
imp 3026 89
all 3027
imp 3028 89
+ 2233 521
= 17 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3029 3035
imp 3036 89
imp 3037 89
imp 2224 3038
imp 3039 89
imp 3040 89
imp 377 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 2224 2481
imp 3050 89
imp 3051 89
imp 377 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
= 245 1
imp 3060 3061
imp 3049 3062
= 244 2404
imp 3064 89
all 3065
imp 3066 89
+ 2409 132
= 17 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3067 3073
imp 3074 89
imp 3075 89
imp 2400 3076
imp 3077 89
imp 3078 89
imp 377 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
= 406 2404
imp 3088 89
all 3089
imp 3090 89
+ 2409 117
= 17 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3091 3097
imp 3098 89
imp 3099 89
imp 2400 3100
imp 3101 89
imp 3102 89
imp 377 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 109
imp 3087 3112
all 3113
imp 2697 556
imp 3115 89
imp 3116 89
imp 377 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 109
imp 2708 3126
all 3127
all 3128
spec 781 382 2980
spec 3129 245 3130
spec 3114 132 3131
spec 3063 117 3132
mp 3025 3133 2980
mp 2217 3134 2980
subst 3001 132 117 3135 2980
mp 2077 2990 3136
intro 3137
intro 3138
intro 3139
intro 3140
intro 3141
gen 3142
gen 3143
gen 3144
gen 3145
gen 3146
intro 3147
gen 3148
gen 3149
intro 3150
= 17 198
imp 3152 89
all 3153
imp 743 89
spec 203 5 2980
= 0 5
= 0 1
imp 3158 89
imp 587 3159
spec 194 0 2980
spec 3160 5 3161
imp 2115 656
imp 2186 2133
all 3164
all 3165
imp 3166 2304
imp 3167 89
imp 3168 89
imp 377 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 1020
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 1026 2162
imp 2156 3183
imp 3184 89
imp 3182 3185
imp 3186 89
imp 3187 89
imp 2271 3188
imp 3189 89
imp 3190 89
imp 3163 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 2110 3196
imp 2178 789
imp 3198 89
imp 3197 3199
imp 3200 89
imp 661 1718
all 3202
all 3203
imp 3204 697
imp 3205 89
imp 3206 89
imp 377 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 587
imp 3201 3216
imp 2269 654
imp 2447 654
imp 661 2288
all 3220
all 3221
imp 3222 697
imp 3223 89
imp 3224 89
imp 377 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 2494
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 2504 2330
imp 2324 3239
imp 3240 89
imp 3238 3241
imp 3242 89
imp 3243 89
imp 3219 3244
imp 3245 89
imp 3246 89
imp 3218 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 2264 3252
imp 2346 743
imp 3254 89
imp 3253 3255
imp 3256 89
imp 599 2006
all 3258
all 3259
imp 3260 617
imp 3261 89
imp 3262 89
imp 377 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 587
imp 3257 3272
all 3273
imp 2624 654
imp 708 2658
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 2668 726
imp 719 3281
imp 3282 89
imp 3280 3283
imp 3284 89
imp 3285 89
imp 3275 3286
imp 3287 89
imp 3288 89
imp 655 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 649 3294
imp 3295 745
imp 3296 89
imp 3297 629
all 3298
all 3299
spec 751 117 2980
spec 3300 245 3301
spec 3274 17 3302
spec 3217 5 3303
mp 2055 3304 2980
mp 2066 3305 2980
mp 583 3162 3306
refl 5
law 3308
subst 1809 5 0 2980 3309
mp 3157 3307 3310
intro 3311
mp 3155 3156 3312
= 5 51
* 51 198
= 226 3315
= 225 3315
= 17 51
imp 3317 3318
* 117 198
= 3320 226
imp 3321 902
all 3322
spec 234 5 2980
spec 3323 51 3324
spec 3319 1 3325
= 70 55
* 17 117
= 3328 1
* 51 17
= 924 1
* 51 117
= 1 3332
spec 56 17 2980
refl 3330
law 3335
subst 3333 3330 17 3334 3336
= 2354 2192
imp 3338 89
all 3339
imp 3340 89
+ 2197 245
= 17 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 89
imp 2189 3350
imp 3351 89
imp 3352 89
imp 377 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
= 1948 2228
imp 3362 89
all 3363
imp 3364 89
+ 2233 382
= 17 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3365 3371
imp 3372 89
imp 3373 89
imp 2224 3374
imp 3375 89
imp 3376 89
imp 377 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
= 117 1
imp 3060 3386
imp 3385 3387
spec 3114 17 3131
spec 3388 132 3389
imp 1284 2006
all 3391
all 3392
* 266 5
s 3394
= 1948 3395
imp 3396 89
all 3397
imp 3398 89
* 1 3395
+ 3400 382
= 17 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 3399 3406
imp 3407 89
imp 3408 89
imp 3393 3409
imp 3410 89
imp 3411 89
imp 377 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 2269 743
imp 2447 743
imp 3125 2494
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 3241
imp 3428 89
imp 3429 89
imp 3422 3430
imp 3431 89
imp 3432 89
imp 3421 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 2264 3438
imp 2346 196
imp 3440 89
imp 3439 3441
imp 3442 89
imp 3443 1977
imp 3049 3444
imp 2445 743
imp 2846 556
imp 3447 89
imp 3448 89
imp 377 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 1624
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 1576 2510
imp 2503 3463
imp 3464 89
imp 3462 3465
imp 3466 89
imp 3467 89
imp 915 3468
imp 3469 89
imp 3470 89
imp 3446 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 2440 3476
imp 2526 196
imp 3478 89
imp 3477 3479
imp 3480 89
imp 3481 2104
imp 3087 3482
all 3483
imp 2622 743
imp 2960 556
imp 3486 89
imp 3487 89
imp 377 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 1624
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 1576 2674
imp 2667 3502
imp 3503 89
imp 3501 3504
imp 3505 89
imp 3506 89
imp 915 3507
imp 3508 89
imp 3509 89
imp 3485 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 2617 3515
imp 2690 196
imp 3517 89
imp 3516 3518
imp 3519 89
imp 3520 1809
imp 2708 3521
all 3522
all 3523
imp 2264 3524
spec 1946 382 2980
spec 3525 245 3526
mp 2110 3527 2980
spec 3484 132 3528
spec 3445 117 3529
mp 3025 3530 2980
mp 3201 3531 2980
subst 3420 117 245 3532 2980
mp 3361 3390 3533
mp 3025 3534 2980
refl 17
law 3536
subst 643 17 132 3535 3537
subst 3061 17 3330 3337 3538
= 925 245
imp 3540 89
imp 923 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 919 3546
imp 3547 89
imp 915 3548
imp 3549 89
imp 3204 2367
imp 3551 89
imp 3552 89
imp 377 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 2269 982
imp 2221 2288
all 3563
all 3564
imp 3565 2481
imp 3566 89
imp 3567 89
imp 377 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 2494
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 3241
imp 3582 89
imp 3583 89
imp 2448 3584
imp 3585 89
imp 3586 89
imp 3562 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 2264 3592
imp 2346 656
imp 3594 89
imp 3593 3595
imp 3596 89
imp 2009 1961
imp 3598 89
imp 3599 89
imp 377 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 789 196
= 897 382
imp 3610 89
imp 895 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 1168 3616
imp 3617 89
imp 3609 3618
imp 3619 89
= 1104 245
imp 3620 3621
imp 3608 3622
imp 3597 3623
imp 2445 2447
imp 2624 2447
imp 2397 2465
all 3627
all 3628
imp 3629 3100
imp 3630 89
imp 3631 89
imp 377 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 2658
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 2668 2510
imp 2503 3646
imp 3647 89
imp 3645 3648
imp 3649 89
imp 3650 89
imp 3626 3651
imp 3652 89
imp 3653 89
imp 3625 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 2440 3659
imp 2526 982
imp 3661 89
imp 3660 3662
imp 3663 89
= 244 2192
imp 3665 89
all 3666
imp 3667 89
+ 2197 132
= 17 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3668 3674
imp 3675 89
imp 3676 89
imp 3166 3677
imp 3678 89
imp 3679 89
imp 377 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
= 59 382
imp 2719 3689
imp 3688 3690
imp 3664 3691
all 3692
= 521 0
imp 3694 789
= 64 662
imp 3696 89
imp 2656 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3694 89
imp 3703 2674
imp 2667 3704
imp 3705 89
imp 3702 3706
imp 3707 89
imp 3708 89
imp 3695 3709
imp 3710 89
imp 3711 89
imp 2623 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 2617 3717
imp 3718 2692
imp 3719 89
= 960 521
imp 3721 89
imp 959 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 583 3727
imp 3728 89
imp 1052 3729
imp 3730 89
imp 3731 1973
imp 2708 3732
imp 3720 3733
all 3734
all 3735
= 662 0
imp 3737 789
= 64 791
imp 3739 89
imp 1018 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3737 89
imp 3746 1031
imp 833 3747
imp 3748 89
imp 3745 3749
imp 3750 89
imp 3751 89
imp 3738 3752
imp 3753 89
imp 3754 89
imp 981 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 980 3760
imp 3761 1049
imp 3762 89
= 960 662
imp 3764 89
imp 959 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 583 3770
imp 3771 89
imp 1052 3772
imp 3773 89
imp 3774 2100
imp 776 3775
imp 3763 3776
all 3777
all 3778
all 3779
spec 1070 132 2980
spec 3780 382 3781
spec 3736 117 3782
spec 3693 17 3783
spec 3624 5 3784
mp 3201 3785 2980
mp 3561 3786 2980
mp 3550 3787 2980
subst 3331 132 3330 3539 3788
= 1 924
* 5 17
= 1104 568
spec 66 17 2980
spec 3792 5 3793
refl 69
law 3795
subst 3790 69 3791 3794 3796
subst 3329 69 3330 3789 3797
subst 3327 17 198 2980 3798
mp 3316 3326 3799
mp 3314 2980 3800
intro 3801
gen 3802
mp 3154 3313 3803
intro 3804
dne 3805
intro 3806
intro 3807
intro 3808
intro 3809
gen 3810
gen 3811
gen 3812
gen 3813
intro 3814
gen 3815
gen 3816
mp 2088 3151 3817
intro 3818
imp 681 2367
imp 3820 89
imp 3821 89
imp 377 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 1776 1905
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 834 1786
imp 1743 3836
imp 3837 89
imp 3835 3838
imp 3839 89
imp 3840 89
imp 1903 3841
imp 3842 89
imp 3843 89
imp 1761 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 643
imp 3830 3850
imp 990 2543
imp 3852 89
imp 3853 89
imp 377 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 1988 743
imp 520 2006
all 3864
all 3865
imp 3866 556
imp 3867 89
imp 3868 89
imp 377 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 1624
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 1576 2035
imp 2029 3883
imp 3884 89
imp 3882 3885
imp 3886 89
imp 3887 89
imp 915 3888
imp 3889 89
imp 3890 89
imp 3863 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 974
imp 3862 3897
all 3898
imp 2115 743
imp 520 2133
all 3901
all 3902
imp 3903 556
imp 3904 89
imp 3905 89
imp 377 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 1624
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 1576 2162
imp 2156 3920
imp 3921 89
imp 3919 3922
imp 3923 89
imp 3924 89
imp 915 3925
imp 3926 89
imp 3927 89
imp 3900 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 1809
imp 2099 3934
all 3935
all 3936
imp 833 3937
spec 1895 117 2980
spec 3938 17 3939
mp 719 2980 2980
intro 3941
intro 3942
mp 979 2980 3943
intro 3944
dne 3945
mp 719 3940 3946
spec 3899 5 3947
spec 3851 1 3948
mp 776 3949 2980
imp 3689 89
all 3951
imp 3952 89
= 1 245
imp 642 3954
imp 3953 3955
all 3956
imp 3957 89
imp 833 3958
imp 3959 89
imp 3960 3849
imp 3960 89
imp 3962 196
imp 3963 89
imp 3961 3964
imp 3965 89
imp 3966 3849
imp 3960 3967
imp 567 710
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 720 1674
imp 637 3974
imp 3975 89
imp 3973 3976
imp 3977 89
imp 3978 89
imp 1762 3979
imp 3980 89
imp 3981 89
imp 1663 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 1902 3987
imp 3988 1928
imp 3989 89
imp 3990 3987
imp 1902 3991
all 3992
spec 1934 5 2980
spec 3993 117 3994
spec 3968 1 3995
mp 980 3996 2980
mp 1940 3997 2980
mp 1889 3950 3998
intro 3999
intro 4000
gen 4001
gen 4002
intro 4003
gen 4004
gen 4005
mp 1947 3819 4006
intro 4007
mp 1925 2980 2980
intro 4009
intro 4010
mp 1929 2980 4011
intro 4012
dne 4013
mp 1902 4014 2980
intro 4015
intro 4016
gen 4017
gen 4018
gen 4019
mp 1935 4008 4020
intro 4021
imp 743 654
= 52 17
imp 4024 89
imp 708 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
= 721 51
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 3155 4035
imp 719 4036
imp 4037 89
imp 4030 4038
imp 4039 89
imp 4040 89
imp 4023 4041
imp 4042 89
imp 4043 89
imp 655 4044
imp 4045 89
imp 654 789
imp 1018 1624
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 1878
imp 4053 89
imp 4054 89
imp 4047 4055
imp 4056 89
imp 4057 89
imp 981 4058
imp 4059 89
imp 3877 710
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 2038
imp 4066 89
imp 4067 89
imp 1762 4068
imp 4069 89
imp 4070 89
imp 3863 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 974
all 4077
imp 4060 4078
imp 982 743
imp 3914 1020
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 3185
imp 4086 89
imp 4087 89
imp 4080 4088
imp 4089 89
imp 4090 89
imp 3900 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 1809
all 4097
imp 3846 4098
all 4099
imp 3125 710
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 720 2330
imp 2324 4106
imp 4107 89
imp 4105 4108
imp 4109 89
imp 4110 89
imp 1762 4111
imp 4112 89
imp 4113 89
imp 3421 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 1809
all 4120
imp 3893 4121
all 4122
all 4123
spec 1815 117 2980
spec 4124 5 4125
spec 4100 17 4126
spec 4079 51 4127
imp 196 789
imp 1018 1839
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
= 835 51
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 197 4139
imp 833 4140
imp 4141 89
imp 4134 4142
imp 4143 89
imp 4144 89
imp 4129 4145
imp 4146 89
imp 4147 89
imp 981 4148
imp 4149 89
imp 708 4150
imp 833 4151
imp 599 807
all 4153
all 4154
imp 4155 617
imp 4156 89
imp 4157 89
imp 377 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 1776 1839
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
= 1744 51
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 197 4176
imp 1743 4177
imp 4178 89
imp 4171 4179
imp 4180 89
imp 4181 89
imp 1837 4182
imp 4183 89
imp 4184 89
imp 1761 4185
imp 4186 89
imp 4166 4187
imp 1743 4188
all 4189
spec 1864 117 2980
spec 4190 17 4191
spec 4152 5 4192
mp 719 4193 2980
mp 776 4194 2980
mp 4046 4128 4195
spec 3850 1 4196
mp 1889 4197 2980
intro 4198
intro 4199
gen 4200
gen 4201
intro 4202
gen 4203
gen 4204
mp 1896 4022 4205
intro 4206
= 362 51
imp 4208 89
all 4209
imp 4210 89
spec 186 51 2980
= 362 5
imp 4213 89
all 4214
imp 4215 89
imp 1332 4216
imp 719 4217
imp 113 4216
imp 1869 4219
all 4220
spec 130 361 2980
spec 4221 17 4222
spec 4218 51 4223
mp 637 4224 2980
mp 1662 4225 2980
mp 4211 4212 4226
intro 4227
dne 4228
intro 4229
mp 1663 2980 4230
spec 3160 1 3161
imp 567 587
imp 1496 587
all 4234
spec 632 17 2980
= 435 361
imp 4237 89
all 4238
imp 4239 89
imp 4216 587
imp 4240 4241
imp 113 587
imp 583 4243
all 4244
spec 130 51 2980
spec 4245 361 4246
spec 4242 17 4247
spec 107 51 2980
mp 4240 4248 4249
mp 637 4250 2980
mp 919 4236 4251
spec 4235 5 4252
spec 4233 1 4253
mp 628 4254 2980
mp 587 4232 4255
= 1 5
refl 1
law 4258
subst 4257 1 0 2980 4259
mp 3158 4256 4260
intro 4261
mp 196 4262 2980
intro 4263
dne 4264
intro 4265
mp 1837 2980 4266
imp 53 89
imp 628 4268
imp 4269 89
spec 1842 1 2980
mp 628 2980 2980
spec 53 1 2980
mp 53 4272 4273
intro 4274
mp 4270 4271 4275
intro 4276
mp 1844 2980 4277
= 51 17
= 51 1
imp 4280 89
imp 4216 4281
spec 194 51 2980
spec 4282 17 4283
mp 637 4284 2980
subst 643 17 51 2980 3537
mp 4279 4285 4286
intro 4287
spec 1835 17 2980
mp 1848 4289 2980
mp 3318 4288 4290
intro 4291
intro 4292
intro 4293
mp 1851 4278 4294
intro 4295
mp 1854 4267 4296
intro 4297
mp 1857 4231 4298
intro 4299
intro 4300
intro 4301
gen 4302
gen 4303
gen 4304
mp 1865 4207 4305
intro 4306
spec 1829 1 2980
spec 1828 51 4308
mp 1834 4309 2980
spec 92 1 2980
mp 92 4310 4311
intro 4312
gen 4313
mp 1836 4307 4314
intro 4315
imp 1130 903
imp 126 4317
spec 219 5 2980
spec 4318 1 4319
imp 197 126
imp 1477 4321
spec 1819 5 2980
spec 4322 1 4323
mp 1473 4324 2980
mp 197 4325 2980
mp 113 4320 4326
spec 1819 1 2980
spec 1818 5 4328
mp 1134 4329 2980
mp 3155 4330 2980
mp 209 4327 4331
mp 109 2980 4332
intro 4333
subst 109 0 5 3310 2980
intro 4335
= 48 17
imp 4337 89
all 4338
imp 4339 89
spec 1825 5 2980
subst 1216 1 0 2980 2980
mp 4340 4341 4342
mp 743 4336 4343
subst 4257 1 5 4344 4259
mp 109 2980 4345
intro 4346
mp 197 4334 4347
intro 4348
dne 4349
mp 109 2980 4350
intro 4351
subst 903 0 1 4260 2980
intro 4353
spec 1825 1 2980
subst 1134 5 0 2980 2980
mp 1824 4355 4356
mp 196 4354 4357
mp 109 2980 4358
intro 4359
mp 3155 4352 4360
intro 4361
dne 4362
intro 4363
intro 4364
gen 4365
gen 4366
mp 1830 4316 4367
intro 4368
spec 49 1 2980
* 0 5
= 1 4371
refl 48
law 4373
subst 4372 48 5 2980 4374
subst 903 48 0 4370 4375
mp 743 2980 4376
intro 4377
gen 4378
mp 1823 2980 4379
intro 4380
dne 4381
intro 4382
gen 4383
mp 1826 4369 4384
intro 4385
= 938 17
imp 4387 89
all 4388
imp 4389 89
= 118 153
imp 4391 89
all 4392
imp 4393 89
= 133 151
imp 4395 89
all 4396
imp 4397 89
= 152 5
imp 4399 89
all 4400
imp 4401 89
imp 4402 1332
imp 4398 4403
= 783 17
imp 4405 89
all 4406
imp 4407 89
= 783 5
imp 4409 89
all 4410
imp 4411 89
imp 113 4412
imp 4408 4413
all 4414
spec 130 17 2980
spec 4415 70 4416
spec 4404 5 4417
= 133 896
imp 4419 89
all 4420
imp 4421 89
imp 587 4422
spec 1125 17 2980
spec 4423 1 4424
imp 3159 587
imp 102 4426
spec 215 0 2980
spec 4427 1 4428
spec 102 1 2980
mp 102 4429 4430
refl 0
law 4432
subst 196 0 1 2980 4433
mp 196 2980 4434
intro 4435
mp 3159 4431 4436
mp 587 4425 4437
mp 4394 4418 4438
= 153 1
imp 4440 4402
spec 115 70 2980
spec 4441 5 4442
mp 1470 4443 2980
mp 4390 4439 4444
intro 4445
* 17 0
mul0 17
law 4448
= 153 1104
refl 70
law 4451
subst 4450 1 0 2980 4452
subst 4440 4447 0 4449 4453
= 1 153
subst 4455 70 5 2980 4452
subst 903 70 0 4454 4456
mp 743 2980 4457
intro 4458
mp 197 4446 4459
mp 122 2980 4460
intro 4461
gen 4462
mp 1472 2980 4463
intro 4464
dne 4465
intro 4466
intro 4467
gen 4468
gen 4469
mp 1820 4386 4470
intro 4471
= 5 117
imp 1988 654
imp 982 654
imp 2353 697
imp 4476 89
imp 4477 89
imp 377 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
= 822 382
imp 4487 89
imp 4486 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
= 2030 17
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 1026 4498
imp 2029 4499
imp 4500 89
imp 4493 4501
imp 4502 89
imp 4503 89
imp 4475 4504
imp 4505 89
imp 4506 89
imp 4474 4507
imp 4508 89
imp 1988 656
imp 2186 2006
all 4511
all 4512
imp 4513 2304
imp 4514 89
imp 4515 89
imp 377 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 1020
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 1026 2035
imp 2029 4530
imp 4531 89
imp 4529 4532
imp 4533 89
imp 4534 89
imp 2271 4535
imp 4536 89
imp 4537 89
imp 4510 4538
imp 4539 89
= 17 132
imp 4540 4541
imp 4509 4542
imp 2447 789
= 568 469
imp 4545 89
imp 2147 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
= 2157 117
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 2504 4556
imp 2156 4557
imp 4558 89
imp 4551 4559
imp 4560 89
imp 4561 89
imp 4544 4562
imp 4563 89
imp 4564 89
imp 2116 4565
imp 4566 89
imp 3914 2494
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 2504 2162
imp 2156 4573
imp 4574 89
imp 4572 4575
imp 4576 89
imp 4577 89
imp 3422 4578
imp 4579 89
imp 4580 89
imp 3900 4581
imp 4582 89
imp 4583 902
imp 4567 4584
all 4585
imp 2624 656
= 568 521
imp 4588 89
imp 2315 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
= 2325 117
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 2668 4599
imp 2324 4600
imp 4601 89
imp 4594 4602
imp 4603 89
imp 4604 89
imp 4587 4605
imp 4606 89
imp 4607 89
imp 2270 4608
imp 4609 89
imp 2624 743
imp 3125 2658
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 2668 2330
imp 2324 4617
imp 4618 89
imp 4616 4619
imp 4620 89
imp 4621 89
imp 4611 4622
imp 4623 89
imp 4624 89
imp 3421 4625
imp 4626 89
= 132 5
imp 4627 4628
imp 4610 4629
all 4630
all 4631
imp 2445 789
imp 987 2465
all 4634
all 4635
imp 4636 1007
imp 4637 89
imp 4638 89
imp 377 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
= 568 662
imp 4648 89
imp 4647 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
= 2505 117
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 3703 4659
imp 2503 4660
imp 4661 89
imp 4654 4662
imp 4663 89
imp 4664 89
imp 3695 4665
imp 4666 89
imp 4667 89
imp 4633 4668
imp 4669 89
imp 3694 743
imp 3457 3697
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 3703 2510
imp 2503 4677
imp 4678 89
imp 4676 4679
imp 4680 89
imp 4681 89
imp 4671 4682
imp 4683 89
imp 4684 89
imp 3446 4685
imp 4686 89
imp 4687 902
imp 4670 4688
all 4689
all 4690
all 4691
imp 2656 1734
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
= 2669 117
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 720 4702
imp 2667 4703
imp 4704 89
imp 4697 4705
imp 4706 89
imp 4707 89
imp 1701 4708
imp 4709 89
imp 4710 89
imp 2623 4711
imp 4712 89
imp 3496 710
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 720 2674
imp 2667 4719
imp 4720 89
imp 4718 4721
imp 4722 89
imp 4723 89
imp 1762 4724
imp 4725 89
imp 4726 89
imp 3485 4727
imp 4728 89
imp 4729 902
imp 4713 4730
all 4731
all 4732
all 4733
all 4734
spec 1804 245 2980
spec 4735 132 4736
spec 4692 5 4737
spec 4632 1 4738
spec 4586 117 4739
spec 4543 17 4740
mp 1797 4741 2980
mp 1760 4742 2980
mp 4473 2980 4743
intro 4744
gen 4745
mp 1807 2980 4746
intro 4747
dne 4748
intro 4749
gen 4750
intro 4751
gen 4752
gen 4753
gen 4754
gen 4755
mp 1816 4472 4756
intro 4757
imp 1699 89
= 25 132
imp 4760 89
all 4761
imp 4762 89
= 8 245
imp 4764 89
all 4765
imp 4766 89
= 132 1
imp 4767 4768
imp 4412 4769
spec 219 117 2980
spec 4770 5 4771
imp 1732 3953
all 4773
imp 4774 1608
imp 1608 4774
imp 4776 89
imp 4775 4777
imp 1776 709
all 4779
imp 4486 1019
all 4781
imp 4524 1976
all 4783
= 783 117
imp 4785 89
all 4786
imp 4787 89
imp 4784 4788
imp 4788 4784
imp 4790 89
imp 4789 4791
imp 4792 89
imp 2035 4793
imp 4782 4794
imp 1026 4795
imp 2029 4796
imp 3914 2493
all 4798
imp 2221 2133
all 4800
all 4801
imp 4802 2481
imp 4803 89
imp 4804 89
imp 377 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 2103
all 4814
= 1695 17
imp 4816 89
all 4817
imp 4818 89
imp 4815 4819
imp 4819 4815
imp 4821 89
imp 4820 4822
imp 4823 89
imp 2162 4824
imp 4799 4825
imp 2504 4826
imp 2156 4827
all 4828
imp 3125 866
all 4830
imp 2397 2288
all 4832
all 4833
imp 4834 3100
imp 4835 89
imp 4836 89
imp 377 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 641
all 4846
= 1984 17
imp 4848 89
all 4849
imp 4850 89
imp 4847 4851
imp 4851 4847
imp 4853 89
imp 4852 4854
imp 4855 89
imp 2330 4856
imp 4831 4857
imp 1576 4858
imp 2324 4859
all 4860
all 4861
imp 3457 866
all 4863
imp 4647 641
all 4865
imp 4866 1608
imp 1608 4866
imp 4868 89
imp 4867 4869
imp 4870 89
imp 2510 4871
imp 4864 4872
imp 1576 4873
imp 2503 4874
all 4875
all 4876
all 4877
spec 1621 245 2980
spec 4878 117 4879
spec 4862 132 4880
spec 4829 5 4881
spec 4797 1 4882
= 1984 5
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
= 7 469
imp 4889 89
all 4890
imp 4891 89
imp 4888 4892
spec 241 245 2980
spec 4893 51 4894
mp 4759 4895 2980
mp 1743 4883 4896
mp 720 4897 2980
imp 4486 1020
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 4532
imp 4904 89
imp 4905 89
imp 4475 4906
imp 4907 89
imp 4908 89
imp 4474 4909
imp 4910 89
imp 4911 4782
imp 4583 4799
all 4913
imp 3125 1624
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 1576 2330
imp 2324 4920
imp 4921 89
imp 4919 4922
imp 4923 89
imp 4924 89
imp 915 4925
imp 4926 89
imp 4927 89
imp 3421 4928
imp 4929 89
imp 4930 4831
all 4931
all 4932
spec 1645 245 2980
spec 4933 132 4934
spec 4914 5 4935
spec 4912 1 4936
mp 1797 4937 2980
mp 4780 4898 4938
imp 4911 4531
imp 4583 4574
all 4941
imp 4930 4921
all 4943
all 4944
spec 1650 245 2980
spec 4945 132 4946
spec 4942 5 4947
spec 4940 1 4948
mp 1797 4949 2980
mp 1743 4950 4896
mp 720 4951 2980
mp 1786 4939 4952
mp 4775 2980 2980
intro 4954
intro 4955
mp 4778 4953 4956
intro 4957
dne 4958
imp 4540 4784
imp 3914 2103
all 4961
imp 4583 4962
all 4963
imp 3125 641
all 4965
imp 4930 4966
all 4967
all 4968
spec 1657 245 2980
spec 4969 132 4970
spec 4964 117 4971
spec 4960 17 4972
mp 1760 4973 2980
mp 4774 4959 4974
mp 1608 4772 4975
imp 1776 3953
all 4977
imp 4978 4763
imp 4763 4978
imp 4980 89
imp 4979 4981
imp 1732 1733
all 4983
imp 4524 1019
all 4985
imp 4486 1976
all 4987
= 118 245
imp 4989 89
all 4990
imp 4991 89
imp 4988 4992
imp 4992 4988
imp 4994 89
imp 4993 4995
imp 4996 89
imp 2035 4997
imp 4986 4998
imp 1026 4999
imp 2029 5000
imp 2147 2103
all 5002
imp 5003 1608
imp 1608 5003
imp 5005 89
imp 5004 5006
imp 5007 89
imp 2162 5008
imp 4799 5009
imp 2504 5010
imp 2156 5011
all 5012
imp 2315 641
all 5014
imp 5015 4408
imp 4408 5015
imp 5017 89
imp 5016 5018
imp 5019 89
imp 2330 5020
imp 4831 5021
imp 1576 5022
imp 2324 5023
all 5024
all 5025
spec 4878 5 4879
spec 5026 132 5027
spec 5013 117 5028
spec 5001 17 5029
mp 1743 5030 4896
mp 720 5031 2980
imp 4540 4986
spec 4914 117 4935
spec 5033 17 5034
mp 1760 5035 2980
mp 4984 5032 5036
imp 4540 4531
spec 4942 117 4947
spec 5038 17 5039
mp 1760 5040 2980
mp 1743 5041 4896
mp 720 5042 2980
mp 1749 5037 5043
mp 4979 2980 2980
intro 5045
intro 5046
mp 4982 5044 5047
intro 5048
dne 5049
imp 4911 4988
spec 4964 5 4971
spec 5051 1 5052
mp 1797 5053 2980
mp 4978 5050 5054
mp 4763 4976 5055
mp 902 2980 5056
intro 5057
imp 1776 1667
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 1673 1786
imp 1743 5064
imp 5065 89
imp 5063 5066
imp 5067 89
imp 5068 89
imp 1665 5069
imp 5070 89
imp 5071 89
imp 1761 5072
imp 5073 89
imp 1664 654
imp 4486 1667
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 1673 2035
imp 2029 5081
imp 5082 89
imp 5080 5083
imp 5084 89
imp 5085 89
imp 5075 5086
imp 5087 89
imp 5088 89
imp 4474 5089
imp 5090 89
imp 5091 654
imp 3914 1667
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 1673 2162
imp 2156 5098
imp 5099 89
imp 5097 5100
imp 5101 89
imp 5102 89
imp 1665 5103
imp 5104 89
imp 5105 89
imp 3900 5106
imp 5107 89
imp 5108 743
all 5109
spec 1688 245 2980
spec 5110 5 5111
spec 5092 1 5112
imp 196 654
= 822 5
imp 5115 89
imp 4486 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 197 4498
imp 2029 5122
imp 5123 89
imp 5121 5124
imp 5125 89
imp 5126 89
imp 5114 5127
imp 5128 89
imp 5129 89
imp 4474 5130
imp 5131 89
subst 5132 132 0 2980 2980
mp 5074 5113 5133
subst 1809 5 0 5134 3309
imp 1664 789
= 568 0
imp 5137 89
imp 1732 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 1673 1749
imp 1743 5144
imp 5145 89
imp 5143 5146
imp 5147 89
imp 5148 89
imp 5136 5149
imp 5150 89
imp 5151 89
imp 1700 5152
imp 5153 89
imp 1664 656
imp 4524 1667
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 5083
imp 5161 89
imp 5162 89
imp 5155 5163
imp 5164 89
imp 5165 89
imp 4510 5166
imp 5167 89
imp 5168 656
spec 5110 117 5111
spec 5169 17 5170
imp 196 656
* 1 132
= 5173 5
imp 5174 89
imp 4524 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
= 2030 132
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 197 5185
imp 2029 5186
imp 5187 89
imp 5180 5188
imp 5189 89
imp 5190 89
imp 5172 5191
imp 5192 89
imp 5193 89
imp 4510 5194
imp 5195 89
subst 5196 132 0 2980 2980
mp 5154 5171 5197
subst 4768 0 5 5135 5198
mp 902 2980 5199
intro 5200
mp 720 5058 5201
intro 5202
dne 5203
mp 902 2980 5204
intro 5205
imp 4911 4474
imp 4583 3900
all 5208
imp 4930 3421
all 5210
all 5211
spec 1693 245 2980
spec 5212 132 5213
spec 5209 5 5214
spec 5207 1 5215
mp 1797 5216 2980
mp 1699 5217 2980
subst 1809 5 0 5218 3309
imp 4540 4510
spec 5209 117 5214
spec 5220 17 5221
mp 1760 5222 2980
mp 1699 5223 2980
subst 4768 0 5 5219 5224
mp 902 2980 5225
intro 5226
mp 4759 5206 5227
intro 5228
dne 5229
intro 5230
intro 5231
gen 5232
gen 5233
gen 5234
gen 5235
gen 5236
gen 5237
mp 1805 4758 5238
intro 5239
mp 653 2980 2980
intro 5241
mp 1631 2980 2980
intro 5243
intro 5244
mp 1633 2980 5245
intro 5246
dne 5247
mp 1631 5242 5248
intro 5249
mp 1629 2980 2980
intro 5251
intro 5252
mp 1633 2980 5253
intro 5254
dne 5255
mp 1629 5250 5256
intro 5257
mp 1634 2980 2980
intro 5259
intro 5260
mp 1636 2980 5261
intro 5262
dne 5263
mp 1634 5258 5264
intro 5265
mp 915 2980 2980
intro 5267
intro 5268
mp 1636 2980 5269
intro 5270
dne 5271
mp 915 5266 5272
intro 5273
mp 1637 2980 2980
intro 5275
intro 5276
mp 1639 2980 5277
intro 5278
dne 5279
mp 1637 5274 5280
intro 5281
mp 1623 2980 2980
intro 5283
intro 5284
mp 1639 2980 5285
intro 5286
dne 5287
mp 1623 5282 5288
intro 5289
mp 1640 5290 2980
intro 5291
intro 5292
gen 5293
gen 5294
gen 5295
gen 5296
mp 1694 5240 5297
intro 5298
mp 1664 2980 4433
intro 5300
mp 1676 2980 2980
intro 5302
intro 5303
mp 1678 2980 5304
intro 5305
dne 5306
mp 1676 5301 5307
intro 5308
mp 1672 2980 2980
intro 5310
intro 5311
mp 1678 2980 5312
intro 5313
dne 5314
mp 1672 5309 5315
intro 5316
mp 1679 2980 2980
intro 5318
intro 5319
mp 1681 2980 5320
intro 5321
dne 5322
mp 1679 5317 5323
intro 5324
mp 1665 2980 2980
intro 5326
intro 5327
mp 1681 2980 5328
intro 5329
dne 5330
mp 1665 5325 5331
intro 5332
mp 1682 2980 2980
intro 5334
intro 5335
mp 1684 2980 5336
intro 5337
dne 5338
mp 1682 5333 5339
intro 5340
mp 1663 2980 2980
intro 5342
intro 5343
mp 1684 2980 5344
intro 5345
dne 5346
mp 1663 5341 5347
intro 5348
mp 1685 5349 2980
intro 5350
gen 5351
gen 5352
gen 5353
mp 1689 5299 5354
intro 5355
spec 639 5 2980
imp 821 823
imp 1760 5358
imp 4524 4488
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 4501
imp 5365 89
imp 5366 89
imp 2271 5367
imp 5368 89
imp 5369 89
imp 4510 5370
imp 5371 89
imp 1732 709
imp 5372 5373
all 5374
imp 2115 654
imp 661 2133
all 5377
all 5378
imp 5379 697
imp 5380 89
imp 5381 89
imp 377 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
= 822 469
imp 5391 89
imp 5390 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
= 2157 17
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 2504 5402
imp 2156 5403
imp 5404 89
imp 5397 5405
imp 5406 89
imp 5407 89
imp 3219 5408
imp 5409 89
imp 5410 89
imp 5376 5411
imp 5412 89
imp 3877 1019
imp 5413 5414
all 5415
all 5416
imp 3233 824
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
= 2325 17
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 834 5427
imp 2324 5428
imp 5429 89
imp 5422 5430
imp 5431 89
imp 5432 89
imp 790 5433
imp 5434 89
imp 5435 89
imp 3218 5436
imp 5437 89
imp 3914 866
imp 5438 5439
all 5440
all 5441
all 5442
spec 872 132 2980
spec 5443 117 5444
spec 5417 17 5445
spec 5375 5 5446
spec 5359 1 5447
mp 851 5448 2980
mp 865 5449 2980
mp 866 5357 5450
intro 5451
intro 5452
gen 5453
intro 5454
gen 5455
gen 5456
gen 5457
gen 5458
mp 1658 5356 5459
intro 5460
mp 1576 3941 2980
intro 5462
mp 1631 5463 5248
intro 5464
mp 1629 5465 5256
intro 5466
mp 1634 5467 5264
intro 5468
mp 915 5469 5272
intro 5470
mp 1637 5471 5280
intro 5472
mp 1623 5473 5288
intro 5474
mp 1640 5475 2980
intro 5476
intro 5477
intro 5478
gen 5479
gen 5480
gen 5481
gen 5482
mp 1651 5461 5483
intro 5484
intro 5450
gen 5486
intro 5487
gen 5488
gen 5489
gen 5490
gen 5491
mp 1646 5485 5492
intro 5493
imp 1600 89
all 5495
imp 599 1718
all 5497
all 5498
imp 5499 617
imp 5500 89
imp 5501 89
imp 377 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
spec 1468 132 2980
spec 5513 5 5514
imp 2189 2304
imp 5516 89
imp 5517 89
imp 377 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 3271 89
all 5529
imp 5530 89
spec 1468 245 2980
spec 5531 132 5532
= 3791 132
* 17 469
* 5535 1
= 5536 245
imp 5537 89
all 5538
imp 5539 89
= 2030 117
imp 5541 89
all 5542
imp 5543 89
= 5536 3328
imp 5545 89
all 5546
imp 5547 89
* 117 521
* 5549 1
= 5550 153
imp 5551 89
all 5552
imp 5553 89
imp 5554 2161
imp 1576 5555
* 151 1
= 5557 896
imp 5558 89
all 5559
imp 5560 89
imp 5561 1473
imp 834 5562
all 5563
spec 1585 5 2980
spec 5564 382 5565
spec 5556 17 5566
spec 49 17 2980
subst 5137 0 5 3310 5568
= 1 3328
refl 3791
law 5571
subst 5570 3791 132 2980 5572
subst 3061 3791 0 5569 5573
mp 656 2980 5574
intro 5575
mp 3155 5567 5576
= 5550 5
imp 5578 89
all 5579
imp 5580 89
subst 5581 132 3791 5573 2980
mp 5548 5577 5582
mp 5544 2980 5583
intro 5584
= 5536 5
imp 5586 89
all 5587
imp 5588 89
= 5550 17
imp 5590 89
all 5591
imp 5592 89
imp 1473 5581
imp 5593 5594
* 132 662
* 5596 1
= 5597 17
imp 5598 89
all 5599
imp 5600 89
= 5597 5
imp 5602 89
all 5603
imp 5604 89
imp 1473 5605
imp 5601 5606
all 5607
spec 1481 383 2980
spec 5608 1 5609
spec 5595 132 5610
= 174 2190
imp 5612 89
all 5613
imp 5614 89
imp 5615 1718
all 5616
all 5617
s 5596
+ 5619 1
s 464
* 5621 5
s 5622
= 5620 5623
imp 5624 89
all 5625
imp 5626 89
* 1 5623
+ 5628 5596
= 17 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5627 5634
imp 5635 89
imp 5636 89
imp 5618 5637
imp 5638 89
imp 5639 89
imp 377 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
= 244 382
imp 5649 89
all 5650
imp 5651 89
= 2354 469
imp 5653 89
all 5654
imp 5655 89
= 174 2226
imp 5657 89
all 5658
imp 5659 89
imp 5660 2006
all 5661
all 5662
* 245 791
s 5664
+ 5665 1
s 991
* 5667 5
s 5668
= 5666 5669
imp 5670 89
all 5671
imp 5672 89
* 1 5669
+ 5674 5664
= 17 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5673 5680
imp 5681 89
imp 5682 89
imp 5663 5683
imp 5684 89
imp 5685 89
imp 377 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 3060 5581
imp 5694 5695
imp 5656 5696
= 1948 521
imp 5698 89
all 5699
imp 5700 89
= 174 2402
imp 5702 89
all 5703
imp 5704 89
imp 5705 2133
all 5706
all 5707
s 2190
* 5709 5
s 5710
= 244 5711
imp 5712 89
all 5713
imp 5714 89
* 1 5711
+ 5716 132
= 17 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5715 5722
imp 5723 89
imp 5724 89
imp 5708 5725
imp 5726 89
imp 5727 89
imp 377 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 3111 1473
imp 5736 5737
imp 5701 5738
all 5739
= 2225 117
imp 5741 89
all 5742
imp 5743 89
= 174 2579
imp 5745 89
all 5746
imp 5747 89
imp 5748 2288
all 5749
all 5750
s 2226
* 5752 5
s 5753
= 244 5754
imp 5755 89
all 5756
imp 5757 89
* 1 5754
+ 5759 132
= 17 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5758 5765
imp 5766 89
imp 5767 89
imp 5751 5768
imp 5769 89
imp 5770 89
imp 377 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 3125 1473
imp 5779 5780
imp 5744 5781
all 5782
all 5783
imp 661 2465
all 5785
all 5786
imp 5787 1556
imp 5788 89
imp 5789 89
imp 377 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 3457 1473
imp 5798 5799
imp 137 5800
all 5801
all 5802
all 5803
spec 1574 382 2980
spec 5804 266 5805
spec 5784 245 5806
spec 5740 383 5807
spec 5697 1 5808
= 1695 132
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
spec 4893 117 4894
mp 5814 5815 2980
mp 5652 5809 5816
imp 3204 1556
imp 5818 89
imp 5819 89
imp 377 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
* 117 791
s 5829
+ 5830 1
= 5831 5669
imp 5832 89
all 5833
imp 5834 89
+ 5674 5829
= 17 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5835 5841
imp 5842 89
imp 5843 89
imp 5663 5844
imp 5845 89
imp 5846 89
imp 377 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 2020 5855
imp 599 2133
all 5857
all 5858
imp 5859 617
imp 5860 89
imp 5861 89
imp 377 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 468 2133
all 5871
all 5872
* 117 1702
s 5874
+ 5875 1
= 5876 491
imp 5877 89
all 5878
imp 5879 89
+ 496 5874
= 17 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5880 5886
imp 5887 89
imp 5888 89
imp 5873 5889
imp 5890 89
imp 5891 89
imp 377 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5870 5900
all 5901
spec 1463 382 2980
spec 5902 117 5903
spec 5856 5 5904
mp 5828 5905 2980
mp 5648 5817 5906
mp 5526 5907 2980
mp 5589 5611 5908
imp 3060 3953
spec 5910 1 2980
mp 5526 5911 2980
mp 973 5909 5912
mp 5540 5585 5913
intro 5914
imp 2020 1733
spec 5916 5 2980
mp 5828 5917 2980
mp 5534 5915 5918
mp 89 2980 5919
intro 5920
gen 5921
mp 5528 5533 5922
intro 5923
dne 5924
mp 89 2980 5925
intro 5926
gen 5927
mp 5496 5515 5928
intro 5929
dne 5930
intro 5931
dne 5932
intro 5933
mp 1609 2980 5934
imp 3215 89
all 5936
spec 5531 17 5532
= 70 245
imp 5939 89
all 5940
imp 5941 89
= 721 17
imp 5943 89
all 5944
imp 5945 89
imp 1473 725
imp 5946 5947
all 5948
spec 1481 5 2980
spec 5949 1 5950
spec 1479 132 5951
imp 2189 3677
imp 5953 89
imp 5954 89
imp 377 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
= 1984 245
imp 5964 89
all 5965
imp 5966 89
= 2354 2228
imp 5968 89
all 5969
imp 5970 89
+ 2233 245
= 17 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 5971 5977
imp 5978 89
imp 5979 89
imp 2224 5980
imp 5981 89
imp 5982 89
imp 377 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 2020 1477
imp 5991 5992
imp 5967 5993
= 2111 382
imp 5995 89
all 5996
imp 5997 89
imp 3177 1473
imp 3087 5999
imp 5998 6000
all 6001
= 2265 117
imp 6003 89
all 6004
imp 6005 89
= 244 2581
imp 6007 89
all 6008
imp 6009 89
+ 2586 132
= 17 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6010 6016
imp 6017 89
imp 6018 89
imp 2577 6019
imp 6020 89
imp 6021 89
imp 377 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 5780
imp 6006 6031
all 6032
all 6033
spec 5804 245 5805
spec 6034 117 6035
spec 6002 5 6036
spec 5994 1 6037
mp 5813 6038 2980
mp 5963 6039 2980
mp 3215 6040 2980
mp 1473 5952 6041
spec 971 17 2980
spec 5916 1 2980
mp 3215 6044 2980
mp 823 6043 6045
intro 6046
mp 973 6042 6047
mp 5942 2980 6048
intro 6049
gen 6050
mp 5937 5938 6051
intro 6052
dne 6053
intro 6054
gen 6055
intro 6056
mp 1610 5935 6057
intro 6058
intro 6059
intro 6060
intro 6061
intro 6062
gen 6063
gen 6064
gen 6065
gen 6066
gen 6067
mp 1622 5494 6068
intro 6069
spec 1106 1 2980
= 132 198
imp 6072 89
all 6073
spec 203 117 2980
mp 834 6075 2980
= 153 17
* 153 198
= 6078 225
* 151 198
= 6080 3320
= 151 117
imp 6081 6082
* 1505 198
= 6084 226
= 1505 5
imp 6085 6086
all 6087
spec 234 153 2980
spec 6088 17 6089
spec 6083 1 6090
= 5557 1104
* 151 245
= 6093 1
* 886 5
* 17 132
* 245 132
* 6097 17
= 6098 1
* 1 245
= 835 6100
spec 66 132 2980
spec 6101 17 6102
subst 6099 151 6096 6103 2980
* 117 132
* 5 6105
= 1 6098
* 6105 5
* 132 245
* 6109 17
= 6110 1
* 5 132
* 117 6112
* 17 245
* 132 6114
= 6115 1
* 5 117
* 6117 132
* 6096 1
* 17 721
= 6119 6120
* 153 1
* 117 59
= 6122 6123
all 6124
spec 86 5 2980
spec 6125 117 6126
spec 6121 132 6127
* 153 132
= 6093 6100
= 721 5173
spec 66 117 2980
spec 6131 5 6132
refl 6129
law 6134
subst 6130 153 6117 6133 6135
= 1 6093
* 132 70
= 5557 6138
* 245 5
* 6140 1
* 245 59
= 6141 6142
all 6143
spec 86 117 2980
spec 6144 5 6145
spec 6139 132 6146
subst 6137 6129 6113 6147 6135
subst 6116 6129 6118 6136 6148
subst 6116 6118 6106 6128 6149
* 117 896
* 245 17
* 132 6152
= 6153 721
spec 6101 5 6102
refl 6151
law 6156
subst 6154 896 6112 6155 6157
* 6109 1
* 132 835
= 6159 6160
spec 6144 132 6145
spec 6161 5 6162
subst 6111 6151 6113 6158 6163
subst 6111 6113 6106 6150 6164
= 6098 822
spec 6101 117 6102
refl 6095
law 6168
subst 6166 886 6105 6167 6169
subst 6099 6108 6106 6165 6170
subst 6107 6095 6106 6171 6169
subst 6094 6118 6106 6128 6136
subst 6094 6106 6095 6172 6173
subst 6094 6095 6096 6104 6174
subst 6092 132 198 2980 6175
mp 6079 6091 6176
mp 6077 2980 6177
intro 6178
gen 6179
mp 6074 6076 6180
intro 6181
dne 6182
mp 1470 6071 6183
intro 6184
mp 1108 2980 6185
intro 6186
gen 6187
mp 1580 2980 6188
intro 6189
dne 6190
intro 6191
intro 6192
gen 6193
gen 6194
gen 6195
mp 1586 6070 6196
intro 6197
spec 5531 1 5532
= 721 117
imp 6200 89
all 6201
imp 6202 89
= 2354 993
imp 6204 89
all 6205
imp 6206 89
+ 998 245
= 17 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 6207 6213
imp 6214 89
imp 6215 89
imp 1721 6216
imp 6217 89
imp 6218 89
imp 377 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
* 382 117
s 6228
+ 6229 1
= 6230 993
imp 6231 89
all 6232
imp 6233 89
+ 998 6228
= 17 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6234 6240
imp 6241 89
imp 6242 89
imp 1721 6243
imp 6244 89
imp 6245 89
imp 377 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
* 469 132
s 6255
+ 6256 1
= 6257 2192
imp 6258 89
all 6259
imp 6260 89
+ 2197 6255
= 17 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6261 6267
imp 6268 89
imp 6269 89
imp 4513 6270
imp 6271 89
imp 6272 89
imp 377 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
= 896 1
imp 4524 6282
imp 6281 6283
= 244 2228
imp 6285 89
all 6286
imp 6287 89
+ 2233 132
= 17 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6288 6294
imp 6295 89
imp 6296 89
imp 4802 6297
imp 6298 89
imp 6299 89
imp 377 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 4813 109
imp 6308 6309
all 6310
spec 3129 132 3130
spec 6311 1104 6312
spec 6284 17 6313
= 6257 3395
imp 6315 89
all 6316
imp 6317 89
+ 3400 6255
= 17 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 6318 6324
imp 6325 89
imp 6326 89
imp 3393 6327
imp 6328 89
imp 6329 89
imp 377 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
+ 1702 469
= 174 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 2006
all 6344
all 6345
* 469 117
s 6347
+ 6348 1
+ 662 245
s 6350
* 6351 5
s 6352
= 6349 6353
imp 6354 89
all 6355
imp 6356 89
* 1 6353
+ 6358 6347
= 17 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6357 6364
imp 6365 89
imp 6366 89
imp 6346 6367
imp 6368 89
imp 6369 89
imp 377 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 3877 6378
+ 1990 382
= 174 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 2133
all 6385
all 6386
* 521 117
s 6388
+ 6389 1
+ 791 132
s 6391
* 6392 5
s 6393
= 6390 6394
imp 6395 89
all 6396
imp 6397 89
* 1 6394
+ 6399 6388
= 17 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6398 6405
imp 6406 89
imp 6407 89
imp 6387 6408
imp 6409 89
imp 6410 89
imp 377 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 5870 6419
all 6420
imp 599 2288
all 6422
all 6423
imp 6424 617
imp 6425 89
imp 6426 89
imp 377 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
+ 2117 382
= 174 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 2288
all 6441
all 6442
+ 1702 132
s 6444
* 6445 5
s 6446
= 1507 6447
imp 6448 89
all 6449
imp 6450 89
* 1 6447
+ 6452 1505
= 17 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6451 6458
imp 6459 89
imp 6460 89
imp 6443 6461
imp 6462 89
imp 6463 89
imp 377 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6435 6472
all 6473
all 6474
imp 3060 6475
imp 599 2465
all 6477
all 6478
imp 6479 617
imp 6480 89
imp 6481 89
imp 377 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 1501 2465
all 6491
all 6492
imp 6493 1525
imp 6494 89
imp 6495 89
imp 377 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6490 6504
all 6505
all 6506
imp 5870 6507
all 6508
spec 1542 382 2980
spec 6509 245 6510
spec 6476 117 6511
mp 2217 6512 2980
spec 6421 5 6513
spec 6379 1 6514
mp 5510 6515 2980
subst 6338 1256 132 2980 6516
mp 6254 6314 6517
mp 6227 6518 2980
= 1104 1104
= 721 896
imp 6521 89
spec 6522 1 2980
refl 1104
law 6524
mp 6520 6523 6525
intro 6526
subst 1030 1104 17 6519 6527
mp 6203 2980 6528
intro 6529
gen 6530
mp 5512 6199 6531
intro 6532
dne 6533
mp 1108 2980 6534
intro 6535
gen 6536
mp 136 2980 6537
intro 6538
dne 6539
intro 6540
intro 6541
intro 6542
gen 6543
gen 6544
gen 6545
gen 6546
gen 6547
mp 1575 6198 6548
intro 6549
imp 468 678
all 6551
all 6552
imp 6553 505
imp 6554 89
imp 6555 89
imp 377 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
+ 521 464
= 174 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 678
all 6570
all 6571
+ 382 243
s 6573
* 6574 5
s 6575
= 1507 6576
imp 6577 89
all 6578
imp 6579 89
* 1 6576
+ 6581 1505
= 17 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6580 6587
imp 6588 89
imp 6589 89
imp 6572 6590
imp 6591 89
imp 6592 89
imp 377 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6564 6601
all 6602
imp 1538 6603
all 6604
imp 381 537
all 6606
all 6607
imp 6608 419
imp 6609 89
imp 6610 89
imp 377 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
+ 469 0
= 174 6620
imp 6621 89
all 6622
imp 6623 89
imp 6624 537
all 6625
all 6626
s 886
+ 6628 1
+ 245 0
s 6630
* 6631 5
s 6632
= 6629 6633
imp 6634 89
all 6635
imp 6636 89
* 1 6633
+ 6638 886
= 17 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6637 6644
imp 6645 89
imp 6646 89
imp 6627 6647
imp 6648 89
imp 6649 89
imp 377 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6619 6658
all 6659
ind 1538
+ 521 0
= 174 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 678
all 6667
all 6668
+ 382 0
s 6670
* 6671 5
s 6672
= 406 6673
imp 6674 89
all 6675
imp 6676 89
* 1 6673
+ 6678 117
= 17 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 6677 6684
imp 6685 89
imp 6686 89
imp 6669 6687
imp 6688 89
imp 6689 89
imp 377 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
= 1 69
= 70 17
imp 381 678
all 6701
all 6702
imp 6703 419
imp 6704 89
imp 6705 89
imp 377 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 431
spec 433 117 2980
spec 6715 1 6716
mp 6619 6717 2980
subst 4257 1 51 6718 4259
spec 53 5 2980
subst 6700 51 1 6719 6720
refl 59
law 6722
subst 6699 59 5 6721 6723
imp 1284 678
all 6725
all 6726
= 2354 3395
imp 6728 89
all 6729
imp 6730 89
+ 3400 245
= 17 6732
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
imp 6731 6737
imp 6738 89
imp 6739 89
imp 6727 6740
imp 6741 89
imp 6742 89
imp 377 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
+ 17 0
+ 117 0
= 1 6753
add0 17
law 6755
refl 6752
law 6757
subst 6754 6752 17 6756 6758
subst 6751 17 6752 6759 2980
subst 6698 5 59 6724 6760
intro 6761
gen 6762
mp 6660 6661 6763
= 5 6100
imp 6765 89
imp 1600 6766
imp 6767 89
imp 6768 89
all 6769
= 174 991
imp 6771 89
all 6772
imp 6773 89
imp 6774 807
all 6775
all 6776
s 246
* 6778 5
s 6779
= 406 6780
imp 6781 89
all 6782
imp 6783 89
* 1 6780
+ 6785 117
= 17 6786
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 6784 6791
imp 6792 89
imp 6793 89
imp 6777 6794
imp 6795 89
imp 6796 89
imp 377 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
* 1 382
= 5 6806
imp 6807 89
imp 3215 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6805 6813
imp 468 1718
all 6815
all 6816
imp 6817 505
imp 6818 89
imp 6819 89
imp 377 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
* 1 469
= 5 6829
imp 6830 89
imp 3877 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6828 6836
all 6837
spec 578 132 2980
spec 6838 5 6839
spec 6814 1 6840
mp 6564 6841 2980
+ 662 991
= 174 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 807
all 6848
all 6849
* 382 132
s 6851
+ 6852 1
+ 469 246
s 6854
* 6855 5
s 6856
= 6853 6857
imp 6858 89
all 6859
imp 6860 89
* 1 6857
+ 6862 6851
= 17 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6861 6868
imp 6869 89
imp 6870 89
imp 6850 6871
imp 6872 89
imp 6873 89
imp 377 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
+ 791 2190
= 174 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 1718
all 6888
all 6889
s 6565
* 6891 5
s 6892
= 406 6893
imp 6894 89
all 6895
imp 6896 89
* 1 6893
+ 6898 117
= 17 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6897 6904
imp 6905 89
imp 6906 89
imp 6890 6907
imp 6908 89
imp 6909 89
imp 377 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
* 1104 245
* 896 382
= 6920 1
* 117 6100
* 132 383
= 6923 721
subst 1809 5 6100 2980 3309
refl 6922
law 6926
subst 6924 6100 5 6925 6927
* 1 1434
= 1 6923
= 6923 1
* 568 245
* 6112 1
* 5 721
= 6933 6934
spec 86 1 2980
spec 85 117 6936
spec 6935 245 6937
= 6920 6806
spec 6131 1 6132
refl 6919
law 6941
subst 6939 1104 568 6940 6942
= 1 6920
* 896 1
* 132 59
= 6945 6946
spec 6144 1 6145
spec 6947 245 6948
subst 6944 6919 6922 6949 6942
subst 6931 6919 6932 6943 6950
subst 6931 6932 6929 6938 6951
subst 6930 6922 6929 6952 6927
subst 6921 6932 6929 6938 6943
subst 6921 6929 6922 6953 6954
subst 6921 6922 153 6928 6955
imp 1284 1718
all 6957
all 6958
* 6255 662
s 6960
+ 6961 1
= 6962 3395
imp 6963 89
all 6964
imp 6965 89
+ 3400 6960
= 17 6967
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 6966 6972
imp 6973 89
imp 6974 89
imp 6959 6975
imp 6976 89
imp 6977 89
imp 377 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
s 138
+ 132 173
+ 245 117
s 6989
= 6990 1
+ 17 132
+ 51 6992
+ 245 266
= 1 6994
= 6994 1
+ 51 17
+ 132 6997
+ 51 117
+ 245 6999
= 7000 1
+ 51 138
+ 51 6989
= 7003 435
+ 1 245
= 783 7005
spec 15 132 2980
spec 7006 17 7007
refl 7002
law 7009
subst 7004 138 6992 7008 7010
+ 245 435
+ 51 783
= 7012 7013
+ 382 8
+ 5 1695
= 7015 7016
all 7017
spec 34 132 2980
spec 7018 51 7019
spec 7014 17 7020
subst 7001 7002 6993 7011 7021
= 6994 783
= 266 1
+ 17 51
+ 1 117
= 118 7026
spec 15 17 2980
spec 7027 51 7028
+ 117 51
= 1 7030
= 7030 1
s 6752
s 6753
= 7034 198
refl 7033
law 7036
subst 7035 6752 17 6756 7037
addS 17 0
law 7039
subst 7032 7033 173 7038 7040
refl 7025
law 7042
subst 7031 7025 173 7041 7043
subst 7024 7025 6997 7029 7044
refl 6988
law 7046
subst 7023 173 6997 7045 7047
subst 6996 6998 6993 7022 7048
subst 6995 6988 6993 7049 7047
+ 6992 51
+ 117 245
+ 7052 51
= 7053 1
+ 51 132
+ 17 7055
+ 117 435
+ 51 118
= 7057 7058
+ 132 8
+ 5 133
= 7060 7061
all 7062
spec 34 17 2980
spec 7063 51 7064
spec 7059 132 7065
+ 132 51
+ 17 7067
+ 245 51
+ 117 7069
= 7070 118
spec 7006 51 7007
refl 7068
law 7073
subst 7071 7067 7055 7072 7074
+ 7052 1
+ 117 783
= 7076 7077
+ 132 5
+ 7079 1
= 7080 7060
all 7081
spec 23 17 2980
spec 7082 132 7083
spec 7078 51 7084
subst 7054 7068 7056 7075 7085
subst 7054 7056 6993 7066 7086
s 6992
= 1 7053
+ 6992 0
s 7090
+ 7052 0
s 7092
= 7093 198
add0 6992
law 7095
refl 7091
law 7097
subst 7094 7090 6992 7096 7098
addS 6992 0
law 7100
subst 7054 7091 7088 7099 7101
refl 7051
law 7103
subst 7089 7051 7088 7102 7104
= 6990 198
refl 6987
law 7107
subst 7106 138 6992 7008 7108
subst 6991 7088 7051 7105 7109
subst 6991 7051 6993 7087 7110
subst 6991 6993 6988 7050 7111
+ 662 469
= 174 7113
imp 7114 89
all 7115
imp 7116 89
imp 7117 807
all 7118
all 7119
+ 469 245
s 7121
* 7122 5
s 7123
= 6230 7124
imp 7125 89
all 7126
imp 7127 89
* 1 7124
+ 7129 6228
= 17 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7128 7135
imp 7136 89
imp 7137 89
imp 7120 7138
imp 7139 89
imp 7140 89
imp 377 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
+ 791 521
= 174 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 1718
all 7155
all 7156
s 1497
* 7158 5
s 7159
= 406 7160
imp 7161 89
all 7162
imp 7163 89
* 1 7160
+ 7165 117
= 17 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7164 7171
imp 7172 89
imp 7173 89
imp 7157 7174
imp 7175 89
imp 7176 89
imp 377 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
s 7150
= 174 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 1718
all 7191
all 7192
* 117 662
s 7194
+ 7195 1
s 7158
* 7197 5
s 7198
= 7196 7199
imp 7200 89
all 7201
imp 7202 89
* 1 7199
+ 7204 7194
= 17 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7203 7210
imp 7211 89
imp 7212 89
imp 7193 7213
imp 7214 89
imp 7215 89
imp 377 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7185 7224
imp 468 2006
all 7226
all 7227
= 5831 491
imp 7229 89
all 7230
imp 7231 89
+ 496 5829
= 17 7233
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 7232 7238
imp 7239 89
imp 7240 89
imp 7228 7241
imp 7242 89
imp 7243 89
imp 377 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 3271 7252
all 7253
spec 1463 245 2980
spec 7254 138 7255
spec 7225 1104 7256
= 6349 7160
imp 7258 89
all 7259
imp 7260 89
+ 7165 6347
= 17 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 7261 7267
imp 7268 89
imp 7269 89
imp 7157 7270
imp 7271 89
imp 7272 89
imp 377 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 3215 7281
spec 7282 1 2980
mp 1600 7283 2980
mp 7149 7257 7284
subst 6986 6987 6988 7112 7285
subst 6918 6919 153 6956 7286
intro 7287
mp 6765 2980 2980
intro 7289
intro 7290
mp 6767 2980 7291
intro 7292
dne 7293
mp 6765 7288 7294
intro 7295
mp 1600 2980 2980
intro 7297
intro 7298
mp 6767 2980 7299
intro 7300
dne 7301
mp 1600 7296 7302
intro 7303
mp 6768 7304 2980
mp 6882 2980 7305
intro 7306
gen 7307
mp 6770 6842 7308
intro 7309
dne 7310
intro 7311
gen 7312
intro 7313
gen 7314
mp 6605 6764 7315
intro 7316
gen 7317
gen 7318
gen 7319
mp 1543 6550 7320
intro 7321
= 835 117
imp 7323 89
all 7324
imp 7325 89
= 6946 17
spec 7324 59 2980
* 245 69
= 7329 1
* 6152 5
= 7331 1
= 7331 64
refl 6945
law 7334
subst 7333 896 117 2980 7335
subst 7332 1104 17 2980 7336
= 1 7331
* 6152 1
* 245 70
= 7339 7340
* 382 5
* 7342 1
* 382 59
= 7343 7344
all 7345
spec 86 132 2980
spec 7346 5 7347
spec 7341 1 7348
subst 7338 6945 6946 7349 7335
subst 7330 6945 17 7337 7350
mp 7327 7328 7351
intro 7352
mp 7326 2980 7353
intro 7354
gen 7355
mp 1107 2980 7356
intro 7357
dne 7358
mp 5946 2980 7359
intro 7360
gen 7361
mp 1107 2980 7362
intro 7363
dne 7364
intro 7365
intro 7366
gen 7367
gen 7368
gen 7369
mp 1482 7322 7370
intro 7371
imp 516 89
all 7373
imp 7374 89
imp 1467 7375
all 7376
imp 430 89
all 7378
imp 7379 89
ind 1467
spec 7378 51 2980
spec 1102 1 2980
mp 1102 7382 7383
intro 7384
mp 7380 7381 7385
imp 6774 537
all 7387
all 7388
imp 7389 6794
imp 7390 89
imp 7391 89
imp 377 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
spec 7401 822 2980
* 117 382
s 7405
+ 7406 1
= 7407 6780
imp 7408 89
all 7409
imp 7410 89
+ 6785 7405
= 17 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 7411 7417
imp 7418 89
imp 7419 89
imp 7389 7420
imp 7421 89
imp 7422 89
imp 377 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 567 7431
* 117 469
s 7433
+ 7434 1
= 7435 491
imp 7436 89
all 7437
imp 7438 89
+ 496 7433
= 17 7440
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 7439 7445
imp 7446 89
imp 7447 89
imp 6553 7448
imp 7449 89
imp 7450 89
imp 377 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 1496 7459
all 7460
spec 1463 17 2980
spec 7461 5 7462
spec 7432 1 7463
mp 628 7464 2980
mp 1460 7404 7465
intro 7466
mp 7403 2980 7467
intro 7468
gen 7469
mp 1466 2980 7470
intro 7471
dne 7472
intro 7473
gen 7474
mp 7377 7386 7475
gen 7476
mp 1469 7372 7477
intro 7478
* 132 382
s 7480
+ 7481 1
= 7482 6780
imp 7483 89
all 7484
imp 7485 89
+ 6785 7480
= 17 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 7486 7492
imp 7493 89
imp 7494 89
imp 7389 7495
imp 7496 89
imp 7497 89
imp 377 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 5615 678
all 7507
all 7508
* 245 469
s 7510
+ 7511 1
= 7512 5623
imp 7513 89
all 7514
imp 7515 89
+ 5628 7510
= 17 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7516 7522
imp 7523 89
imp 7524 89
imp 7509 7525
imp 7526 89
imp 7527 89
imp 377 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
= 7 1181
imp 7537 89
all 7538
imp 7539 89
* 1 1181
+ 7541 5
= 382 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7540 7547
imp 7548 89
imp 7549 312
imp 5615 7550
all 7551
all 7552
imp 7553 89
imp 7524 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
= 406 5669
imp 7562 89
all 7563
imp 7564 89
+ 5674 117
= 17 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7565 7571
imp 7572 89
imp 1299 312
imp 5660 7574
all 7575
all 7576
imp 7577 89
imp 7573 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
= 662 1369
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 1367 7591
imp 7592 89
imp 7593 312
imp 599 7594
all 7595
all 7596
imp 7597 89
imp 616 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
all 7606
all 7607
spec 1392 5 2980
spec 7608 1 7609
spec 1390 266 7610
spec 7586 6096 7611
imp 5660 807
all 7613
all 7614
* 382 521
s 7616
+ 7617 1
= 7618 5669
imp 7619 89
all 7620
imp 7621 89
+ 5674 7616
= 17 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7622 7628
imp 7629 89
imp 7630 89
imp 7615 7631
imp 7632 89
imp 7633 89
imp 377 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 5705 1718
all 7643
all 7644
* 469 662
s 7646
+ 7647 1
= 7648 5711
imp 7649 89
all 7650
imp 7651 89
+ 5716 7646
= 17 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7652 7658
imp 7659 89
imp 7660 89
imp 7645 7661
imp 7662 89
imp 7663 89
imp 377 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
= 117 370
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 368 7677
imp 7678 89
= 245 305
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 303 7684
imp 7685 89
= 245 799
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 798 7691
imp 7692 89
imp 7686 7693
imp 5660 7694
all 7695
all 7696
= 117 7623
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7622 7702
imp 7703 89
imp 7704 89
imp 7697 7705
imp 7706 89
imp 7707 89
imp 7679 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
spec 7670 5 2980
spec 7711 1 2980
s 3332
= 362 7716
imp 7717 89
all 7718
imp 7719 89
* 1 7716
+ 7721 51
= 132 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7720 7727
imp 7728 89
= 435 464
imp 7730 89
all 7731
imp 7732 89
= 435 991
imp 7734 89
all 7735
imp 7736 89
* 51 132
s 7738
= 7 7739
imp 7740 89
all 7741
imp 7742 89
* 1 7739
+ 7744 5
= 245 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7743 7750
imp 7751 89
s 3330
= 7 7753
imp 7754 89
all 7755
imp 7756 89
* 1 7753
+ 7758 5
= 117 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7757 7764
imp 7765 89
imp 7752 7766
imp 7737 7767
spec 7552 0 2980
spec 7768 51 7769
spec 439 245 2980
mp 7733 7770 7771
mp 7729 7772 2980
mp 377 2980 7773
= 5 469
imp 7775 89
* 386 245
s 7777
= 665 7778
imp 7779 89
all 7780
imp 7781 89
* 1 7778
+ 7783 663
= 382 7784
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 7782 7789
imp 7790 89
+ 386 1
= 7792 2190
imp 7793 89
all 7794
imp 7795 89
s 266
+ 7797 1
= 7798 2226
imp 7799 89
all 7800
imp 7801 89
* 7797 382
s 7803
= 7 7804
imp 7805 89
all 7806
imp 7807 89
* 1 7804
+ 7809 5
= 469 7810
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
imp 7808 7815
imp 7816 89
* 7797 132
s 7818
= 7 7819
imp 7820 89
all 7821
imp 7822 89
* 1 7819
+ 7824 5
= 245 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 7823 7830
imp 7831 89
imp 7817 7832
imp 7802 7833
* 1 521
imp 1376 7549
imp 5705 7836
all 7837
spec 7838 6 2980
spec 7834 7835 7839
= 406 5
imp 7841 89
all 7842
imp 7843 89
= 7798 6
imp 7845 89
all 7846
imp 7847 89
imp 7844 7848
spec 180 6 2980
spec 7849 469 7850
mp 661 7851 2980
mp 7796 7840 7852
= 406 662
imp 7854 89
all 7855
imp 7856 89
* 266 382
s 7858
= 7 7859
imp 7860 89
all 7861
imp 7862 89
* 1 7859
+ 7864 5
= 469 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7863 7870
imp 7871 89
= 794 7804
imp 7873 89
all 7874
imp 7875 89
+ 7809 792
= 469 7877
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 7876 7882
imp 7883 89
imp 7872 7884
imp 7857 7885
* 386 469
s 7887
= 1705 7888
imp 7889 89
all 7890
imp 7891 89
* 1 7888
+ 7893 1703
= 521 7894
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 7892 7899
imp 7900 89
imp 1376 7901
imp 2186 7902
all 7903
spec 7904 5 2980
spec 7886 1 7905
mp 661 7906 2980
all 7838
imp 5748 1409
all 7909
all 7910
= 406 2226
imp 7912 89
all 7913
imp 7914 89
imp 353 7872
imp 7915 7916
imp 7911 7917
= 174 2733
imp 7919 89
all 7920
imp 7921 89
* 173 662
s 7923
= 7 7924
imp 7925 89
all 7926
imp 7927 89
* 1 7924
+ 7929 5
= 791 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7928 7935
imp 7936 89
imp 7937 1376
imp 7922 7938
all 7939
all 7940
imp 7549 1376
imp 5705 7942
imp 7941 7943
all 7944
* 173 791
s 7946
= 7 7947
imp 7948 89
all 7949
imp 7950 89
* 1 7947
+ 7952 5
= 1702 7953
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
imp 7951 7958
imp 7959 89
imp 7960 1408
imp 1284 7961
all 7962
all 7963
imp 1299 1408
imp 1416 7965
imp 7964 7966
all 7967
all 7968
* 173 1702
s 7970
= 7 7971
imp 7972 89
all 7973
imp 7974 89
* 1 7971
+ 7976 5
= 1990 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7975 7982
imp 7983 89
= 791 1292
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 1290 7989
imp 7990 89
imp 7984 7991
imp 1284 7992
all 7993
all 7994
= 521 1340
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 1338 8000
imp 8001 89
imp 8002 7937
imp 1416 8003
imp 7995 8004
all 8005
all 8006
all 8007
* 173 1990
s 8009
= 7 8010
imp 8011 89
all 8012
imp 8013 89
* 1 8010
+ 8015 5
= 2117 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8014 8021
imp 8022 89
imp 8023 1299
imp 1284 8024
all 8025
all 8026
imp 1423 7960
imp 1416 8028
imp 8027 8029
all 8030
all 8031
all 8032
all 8033
= 2272 1401
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 1399 8039
imp 8040 89
imp 8041 1299
imp 1284 8042
all 8043
all 8044
= 1990 1292
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 1290 8050
imp 8051 89
imp 1423 8052
imp 1416 8053
imp 8045 8054
all 8055
all 8056
all 8057
all 8058
all 8059
spec 1432 245 2980
spec 8060 132 8061
spec 8034 117 8062
spec 8008 17 8063
spec 7969 991 8064
spec 7945 5 8065
spec 7918 1 8066
mp 7908 8067 2980
mp 5615 8068 2980
mp 312 8069 2980
mp 7549 7907 8070
mp 7791 7853 8071
intro 8072
= 25 521
imp 8074 89
all 8075
imp 8076 89
imp 904 7844
imp 126 8078
spec 215 5 2980
spec 8079 469 8080
= 406 6
imp 8082 89
all 8083
imp 8084 89
imp 8085 126
spec 1118 5 2980
spec 8086 469 8087
mp 5615 8088 2980
mp 8077 8081 8089
mp 7776 8090 2980
mp 661 8073 8091
mp 677 2980 8092
intro 8093
* 17 791
s 8095
+ 8096 1
s 6
* 8098 132
s 8099
= 8097 8100
imp 8101 89
all 8102
imp 8103 89
* 1 8100
+ 8105 8095
= 245 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8104 8111
imp 8112 89
subst 1809 5 469 2980 3309
* 5752 132
s 8115
= 794 8116
imp 8117 89
all 8118
imp 8119 89
* 1 8116
+ 8121 792
= 245 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
imp 8120 8127
imp 8128 89
* 2190 117
s 8130
= 7 8131
imp 8132 89
all 8133
imp 8134 89
* 1 8131
+ 8136 5
= 132 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8135 8142
imp 8143 89
= 2225 8131
imp 8145 89
all 8146
imp 8147 89
+ 8136 469
= 132 8149
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 8148 8154
imp 8155 89
* 2226 132
s 8157
= 2401 8158
imp 8159 89
all 8160
imp 8161 89
* 1 8158
+ 8163 521
= 245 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 8162 8169
imp 8170 89
= 7 8158
imp 8172 89
all 8173
imp 8174 89
+ 8163 5
= 245 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 8175 8181
imp 8182 89
= 469 1
imp 8183 8184
imp 8171 8185
* 2402 245
s 8187
= 174 8188
imp 8189 89
all 8190
imp 8191 89
* 1 8188
+ 8193 17
= 382 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8192 8199
imp 8200 89
= 7 8188
imp 8202 89
all 8203
imp 8204 89
+ 8193 5
= 382 8206
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8205 8211
imp 8212 89
imp 8213 109
imp 8201 8214
all 8215
= 174 7859
imp 8217 89
all 8218
imp 8219 89
+ 7864 17
= 469 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8220 8226
imp 8227 89
imp 7872 109
imp 8228 8229
all 8230
all 8231
= 521 334
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 332 8237
imp 8238 89
= 521 346
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 345 8244
imp 8245 89
imp 8246 109
imp 8239 8247
all 8248
all 8249
all 8250
spec 359 117 2980
spec 8251 17 8252
spec 8232 469 8253
spec 8216 382 8254
spec 8186 1 8255
* 2190 245
s 8257
= 2225 8258
imp 8259 89
all 8260
imp 8261 89
* 1 8258
+ 8263 469
= 382 8264
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 8262 8269
imp 8270 89
= 2401 2190
imp 8272 89
all 8273
imp 8274 89
= 2578 2226
imp 8276 89
all 8277
imp 8278 89
* 2226 382
s 8280
= 7 8281
imp 8282 89
all 8283
imp 8284 89
* 1 8281
+ 8286 5
= 469 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
imp 8285 8292
imp 8293 89
imp 8294 8183
imp 8279 8295
spec 7838 469 2980
spec 8296 382 8297
spec 97 991 2980
mp 8275 8298 8299
mp 8271 8300 2980
mp 8156 8256 8301
= 174 1221
imp 8303 89
all 8304
imp 8305 89
* 1 1221
+ 8307 17
= 245 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8306 8313
imp 8314 89
subst 8315 5 469 2980 2980
mp 8144 8302 8316
subst 8129 382 1 8317 2980
subst 8113 469 5 8114 8318
mp 677 2980 8319
intro 8320
mp 7776 8094 8321
intro 8322
dne 8323
intro 8324
intro 8325
gen 8326
gen 8327
mp 7509 2980 8328
mp 7524 8329 2980
intro 8330
mp 7527 7774 8331
intro 8332
mp 7530 7715 8333
intro 8334
mp 7713 7714 8335
intro 8336
intro 8337
mp 7553 2980 2980
intro 8339
intro 8340
mp 7555 2980 8341
intro 8342
dne 8343
mp 7553 8338 8344
intro 8345
mp 7524 2980 2980
intro 8347
intro 8348
mp 7555 2980 8349
intro 8350
dne 8351
mp 7524 8346 8352
intro 8353
mp 7556 8354 2980
mp 7672 2980 8355
intro 8356
gen 8357
mp 7558 2980 8358
intro 8359
dne 8360
mp 7642 2980 8361
intro 8362
gen 8363
mp 7561 7612 8364
intro 8365
dne 8366
intro 8367
mp 616 2980 2980
intro 8369
intro 8370
mp 618 2980 8371
intro 8372
dne 8373
mp 616 8368 8374
intro 8375
mp 602 2980 2980
intro 8377
intro 8378
mp 618 2980 8379
intro 8380
dne 8381
mp 602 8376 8382
intro 8383
mp 619 2980 2980
intro 8385
intro 8386
mp 621 2980 8387
intro 8388
dne 8389
mp 619 8384 8390
intro 8391
mp 377 2980 2980
intro 8393
intro 8394
mp 621 2980 8395
intro 8396
dne 8397
mp 377 8392 8398
intro 8399
mp 622 8400 2980
mp 7536 2980 8401
intro 8402
gen 8403
mp 624 2980 8404
intro 8405
dne 8406
mp 7506 2980 8407
intro 8408
gen 8409
mp 627 2980 8410
intro 8411
dne 8412
intro 8413
gen 8414
gen 8415
gen 8416
mp 1464 7479 8417
intro 8418
* 266 469
s 8420
= 7 8421
imp 8422 89
all 8423
imp 8424 89
* 1 8421
+ 8426 5
= 521 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8425 8432
imp 8433 89
imp 8434 89
all 8435
imp 1408 89
all 8437
imp 8438 89
= 791 305
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
imp 303 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
all 8449
spec 462 382 2980
spec 8450 245 8451
spec 8439 5 8452
= 174 8421
imp 8454 89
all 8455
imp 8456 89
+ 8426 17
= 521 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8457 8463
imp 8464 89
* 243 521
s 8466
= 7 8467
imp 8468 89
all 8469
imp 8470 89
* 1 8467
+ 8472 5
= 662 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 8471 8478
imp 8479 89
= 174 1184
imp 8481 89
all 8482
imp 8483 89
* 1 1184
+ 8485 17
= 382 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 8484 8491
imp 8492 89
= 7 1184
imp 8494 89
all 8495
imp 8496 89
+ 8485 5
= 382 8498
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 8497 8503
imp 8504 89
* 243 382
s 8506
= 174 8507
imp 8508 89
all 8509
imp 8510 89
* 1 8507
+ 8512 17
= 469 8513
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 8511 8518
imp 8519 89
= 7 8507
imp 8521 89
all 8522
imp 8523 89
+ 8512 5
= 469 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
imp 8524 8530
imp 8531 89
imp 8532 109
imp 8520 8533
* 246 469
s 8535
= 174 8536
imp 8537 89
all 8538
imp 8539 89
* 1 8536
+ 8541 17
= 521 8542
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 8540 8547
imp 8548 89
= 7 8536
imp 8550 89
all 8551
imp 8552 89
+ 8541 5
= 521 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8553 8559
imp 8560 89
imp 8561 109
imp 8549 8562
all 8563
* 266 521
s 8565
= 174 8566
imp 8567 89
all 8568
imp 8569 89
* 1 8566
+ 8571 17
= 662 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8570 8577
imp 8578 89
= 7 8566
imp 8580 89
all 8581
imp 8582 89
+ 8571 5
= 662 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 8583 8589
imp 8590 89
imp 8591 109
imp 8579 8592
all 8593
all 8594
= 791 334
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 332 8600
imp 8601 89
= 791 346
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 345 8607
imp 8608 89
imp 8609 109
imp 8602 8610
all 8611
all 8612
all 8613
spec 359 245 2980
spec 8614 132 8615
spec 8595 17 8616
spec 8564 1 8617
spec 8534 5 8618
= 406 132
imp 8620 89
all 8621
imp 8622 89
= 244 245
imp 8624 89
all 8625
imp 8626 89
imp 8480 8532
imp 8627 8628
imp 599 7938
all 8630
spec 8631 17 2980
spec 8629 1 8632
mp 8623 8633 2980
mp 8434 8634 2980
mp 8505 8619 8635
mp 8493 8636 2980
subst 8480 1 5 8637 2980
mp 8465 2980 8638
intro 8639
gen 8640
mp 8436 8453 8641
intro 8642
dne 8643
intro 8644
intro 8645
intro 8646
gen 8647
gen 8648
gen 8649
gen 8650
gen 8651
gen 8652
gen 8653
mp 1433 8419 8654
intro 8655
imp 1172 1134
imp 587 8657
all 8658
+ 245 17
+ 8660 1
= 8661 5
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8659 8666
imp 8667 89
imp 8668 89
imp 587 8669
imp 8670 89
imp 8671 89
all 8672
+ 382 117
+ 8674 1
= 8675 5
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 1137 8680
imp 8681 89
imp 8682 89
imp 587 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
spec 1147 118 2980
spec 8688 5 8689
imp 1408 312
imp 520 8691
all 8692
all 8693
imp 8694 89
imp 764 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 1376 1347
imp 599 8704
all 8705
all 8706
imp 8707 89
all 8708
imp 4767 1134
imp 587 8710
all 8711
= 1695 5
imp 8713 89
all 8714
imp 8715 89
imp 1408 1347
imp 520 8717
all 8718
all 8719
imp 8720 89
all 8721
imp 8722 89
imp 8716 8723
imp 8712 8724
imp 587 8725
imp 7937 1347
imp 1284 8727
all 8728
all 8729
imp 8730 89
all 8731
imp 8732 89
imp 4887 8733
imp 1137 8734
imp 587 8735
all 8736
= 2111 5
imp 8738 89
all 8739
imp 8740 89
= 1702 1292
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
imp 1290 8746
imp 8747 89
imp 8748 1347
imp 1284 8749
all 8750
all 8751
imp 8752 89
all 8753
imp 8754 89
imp 8741 8755
imp 1137 8756
imp 587 8757
all 8758
all 8759
spec 1360 132 2980
spec 8760 117 8761
spec 8737 17 8762
spec 8726 1 8763
mp 587 8764 2980
mp 8659 8765 2980
= 783 8660
imp 8767 89
all 8768
imp 8769 89
= 1695 8674
imp 8771 89
all 8772
imp 8773 89
imp 8679 8716
imp 8774 8775
imp 113 4887
imp 4851 8777
all 8778
spec 130 132 2980
spec 8779 7079 8780
spec 8776 1 8781
= 7079 7079
spec 8768 5 2980
refl 7079
law 8785
mp 8783 8784 8786
intro 8787
mp 8770 8782 8788
mp 8665 8789 2980
mp 4412 8766 8790
imp 7937 312
imp 661 8792
all 8793
all 8794
imp 8795 89
imp 2366 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
* 246 117
s 8805
= 244 8806
imp 8807 89
all 8808
imp 8809 89
* 1 8806
+ 8811 132
= 5 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8810 8817
imp 8818 89
= 132 7542
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 7540 8824
imp 8825 89
= 117 7542
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 7540 8831
imp 8832 89
imp 8826 8833
imp 520 8834
all 8835
all 8836
imp 8837 89
imp 8819 8838
imp 8839 89
imp 8840 89
all 8841
imp 4767 1216
imp 587 8843
all 8844
= 8 382
imp 8846 89
all 8847
imp 8848 89
imp 8849 641
imp 587 8850
all 8851
* 464 132
s 8853
= 174 8854
imp 8855 89
all 8856
imp 8857 89
* 1 8854
+ 8859 17
= 5 8860
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 8858 8865
imp 8866 89
= 245 1292
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 1290 8872
imp 8873 89
imp 8874 1306
imp 661 8875
all 8876
all 8877
imp 8878 89
imp 8867 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 1130 8884
imp 8852 8885
imp 919 8886
imp 1130 973
imp 587 8888
all 8889
= 5 8486
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 8484 8895
imp 8896 89
= 382 1369
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 1367 8902
imp 8903 89
= 117 1369
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 1367 8909
imp 8910 89
imp 8904 8911
imp 1284 8912
all 8913
all 8914
imp 8915 89
imp 8897 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 1172 8921
imp 8890 8922
imp 1168 8923
all 8924
spec 1322 1 2980
spec 1321 5 8926
spec 8925 117 8927
spec 8887 17 8928
mp 583 8929 2980
mp 8845 8930 2980
= 8675 17
imp 8932 89
all 8933
imp 8934 89
= 118 8674
imp 8936 89
all 8937
imp 8938 89
+ 469 132
= 133 8940
imp 8941 89
all 8942
imp 8943 89
+ 8940 1
= 8945 5
imp 8946 89
all 8947
imp 8948 89
imp 8949 1332
imp 8944 8950
spec 4415 8660 4416
spec 8951 5 8952
+ 17 245
= 8954 8660
spec 8937 245 2980
spec 7027 245 7028
mp 8955 8956 8957
intro 8958
mp 8939 8953 8959
mp 8935 8960 2980
mp 122 8931 8961
imp 7960 312
imp 987 8963
all 8964
all 8965
imp 8966 89
imp 1960 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
spec 8973 1 2980
imp 1408 8833
imp 520 8977
all 8978
all 8979
imp 8980 89
imp 8819 8981
imp 8982 89
spec 8799 17 2980
mp 8819 2980 2980
= 406 521
imp 8986 89
all 8987
imp 8988 89
= 245 7865
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
imp 7863 8994
imp 8995 89
= 132 7865
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 7863 9001
imp 9002 89
imp 8996 9003
imp 8989 9004
= 245 1369
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 1367 9010
imp 9011 89
imp 8904 9012
imp 987 9013
all 9014
spec 9015 5 2980
spec 9005 1 9016
mp 520 9017 2980
* 266 662
s 9019
= 7 9020
imp 9021 89
all 9022
imp 9023 89
* 1 9020
+ 9025 5
= 791 9026
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 9024 9031
imp 9032 89
imp 9033 8996
imp 8989 9034
imp 7960 8904
imp 987 9036
all 9037
spec 9038 5 2980
spec 9035 1 9039
mp 520 9040 2980
mp 1408 9041 2980
mp 8826 9018 9042
intro 9043
intro 9044
gen 9045
gen 9046
mp 8980 8985 9047
intro 9048
mp 8983 8984 9049
intro 9050
mp 8801 8976 9051
intro 9052
intro 9053
mp 8837 2980 2980
intro 9055
intro 9056
mp 8839 2980 9057
intro 9058
dne 9059
mp 8837 9054 9060
intro 9061
intro 8985
intro 9063
mp 8839 2980 9064
intro 9065
dne 9066
mp 8819 9062 9067
intro 9068
mp 8840 9069 2980
mp 8975 2980 9070
intro 9071
gen 9072
mp 8842 8962 9073
intro 9074
dne 9075
mp 8804 2980 9076
intro 9077
gen 9078
mp 8709 8791 9079
intro 9080
dne 9081
intro 9082
mp 8665 2980 2980
intro 9084
intro 9085
mp 8667 2980 9086
intro 9087
dne 9088
mp 8665 9083 9089
intro 9090
mp 8659 2980 2980
intro 9092
intro 9093
mp 8667 2980 9094
intro 9095
dne 9096
mp 8659 9091 9097
intro 9098
mp 8668 2980 2980
intro 9100
intro 9101
mp 8670 2980 9102
intro 9103
dne 9104
mp 8668 9099 9105
intro 9106
mp 587 2980 2980
intro 9108
intro 9109
mp 8670 2980 9110
intro 9111
dne 9112
mp 587 9107 9113
intro 9114
mp 8671 9115 2980
mp 8703 2980 9116
intro 9117
gen 9118
mp 8673 8690 9119
intro 9120
dne 9121
gen 9122
gen 9123
gen 9124
gen 9125
mp 1393 8656 9126
intro 9127
= 174 132
imp 9129 89
all 9130
imp 9131 89
imp 1376 8833
imp 9132 9133
all 9134
all 9135
imp 9136 89
all 9137
imp 9138 89
imp 1130 9139
all 9140
= 25 17
imp 9142 89
all 9143
imp 9144 89
spec 9140 5 2980
spec 97 5 2980
mp 9145 9146 9147
intro 9148
= 174 243
imp 9150 89
all 9151
imp 9152 89
imp 9153 9133
all 9154
all 9155
imp 9156 89
all 9157
imp 9158 89
imp 959 9159
imp 9140 9160
all 9161
= 2 17
imp 9163 89
all 9164
imp 9165 89
imp 381 1348
all 9167
all 9168
imp 9169 89
all 9170
imp 9171 89
imp 9166 9172
ind 9140
= 0 305
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 303 9179
imp 9180 89
imp 7549 9181
imp 381 9182
all 9183
all 9184
spec 9170 0 2980
= 174 17
imp 9187 89
all 9188
imp 9189 89
spec 186 5 2980
= 406 0
imp 9192 89
all 9193
imp 9194 89
imp 102 7844
imp 9195 9196
= 244 17
imp 9198 89
all 9199
imp 9200 89
= 244 5
imp 9202 89
all 9203
imp 9204 89
imp 113 9205
imp 9201 9206
all 9207
spec 130 6 2980
spec 9208 0 9209
spec 9197 5 9210
mp 381 9211 2980
spec 102 5 2980
mp 9166 9212 9213
mp 9190 9191 9214
intro 9215
dne 9216
intro 9217
intro 9218
gen 9219
gen 9220
mp 9185 9186 9221
intro 9222
intro 9223
mp 9173 9174 9224
mp 1130 2980 2980
= 174 246
imp 9227 89
all 9228
imp 9229 89
imp 1408 1306
imp 9230 9231
all 9232
all 9233
imp 9234 89
all 9235
imp 9236 89
imp 7872 89
all 9238
imp 1376 89
all 9240
imp 9241 89
= 662 305
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 303 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
all 9252
spec 462 245 2980
spec 9253 132 9254
spec 9242 5 9255
imp 7937 8911
imp 468 9257
all 9258
all 9259
imp 9260 89
all 9261
imp 9262 89
* 243 245
s 9264
= 174 9265
imp 9266 89
all 9267
imp 9268 89
* 1 9265
+ 9270 17
= 5 9271
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9269 9276
imp 9277 89
imp 9012 8911
imp 599 9279
all 9280
all 9281
imp 9282 89
imp 9278 9283
imp 9284 89
imp 9285 89
all 9286
= 435 245
imp 9288 89
all 9289
imp 9290 89
imp 4767 3953
imp 587 9292
all 9293
* 246 382
s 9295
= 174 9296
imp 9297 89
all 9298
imp 9299 89
* 1 9296
+ 9301 17
= 5 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9300 9307
imp 9308 89
= 382 1401
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
imp 1399 9314
imp 9315 89
= 117 1401
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 1399 9321
imp 9322 89
imp 9316 9323
imp 520 9324
all 9325
all 9326
imp 9327 89
imp 9309 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 4767 9333
imp 9294 9334
imp 9291 9335
= 435 382
imp 9337 89
all 9338
imp 9339 89
imp 1130 1976
imp 587 9341
all 9342
= 5 8458
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 8457 9348
imp 9349 89
= 469 7930
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
imp 7928 9355
imp 9356 89
= 117 7930
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 7928 9362
imp 9363 89
imp 9357 9364
imp 1284 9365
all 9366
all 9367
imp 9368 89
imp 9350 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 8849 9374
imp 9343 9375
imp 9340 9376
all 9377
= 521 1292
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
imp 1290 9383
imp 9384 89
imp 9385 1306
imp 1284 9386
all 9387
all 9388
imp 9389 89
imp 1280 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 1130 9395
imp 1273 9396
imp 919 9397
all 9398
all 9399
spec 1322 5 2980
spec 9400 117 9401
spec 9378 17 9402
spec 9336 1 9403
mp 1168 9404 2980
= 8 469
imp 9406 89
all 9407
imp 9408 89
imp 9409 3953
imp 587 9410
spec 9411 1 2980
mp 587 9412 2980
= 133 382
imp 9414 89
all 9415
imp 9416 89
= 25 245
imp 9418 89
all 9419
imp 9420 89
imp 4412 113
imp 9421 9422
spec 130 1 2980
spec 129 117 9424
spec 9423 245 9425
mp 1172 9426 2980
mp 9417 9427 2980
mp 8849 9413 9428
intro 9429
intro 9430
gen 9431
mp 1175 9405 9432
= 1984 132
imp 9434 89
all 9435
imp 9436 89
imp 8741 113
imp 8077 9438
spec 129 382 9424
spec 9439 117 9440
* 243 469
s 9442
= 7 9443
imp 9444 89
all 9445
imp 9446 89
* 1 9443
+ 9448 5
= 521 9449
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
imp 9447 9454
imp 9455 89
= 8 521
imp 9457 89
all 9458
imp 9459 89
imp 9456 9460
= 8 662
imp 9462 89
all 9463
imp 9464 89
imp 1408 9465
all 9466
= 8 791
imp 9468 89
all 9469
imp 9470 89
imp 8446 9471
all 9472
all 9473
spec 1327 382 2980
spec 9474 245 9475
spec 9467 17 9476
spec 9461 1 9477
mp 7872 9478 2980
mp 9409 9441 9479
mp 9437 9480 2980
mp 1172 9433 9481
imp 7960 9323
imp 6774 9483
all 9484
all 9485
imp 9486 89
all 9487
imp 9488 89
spec 9487 1 2980
= 5 245
imp 9491 89
= 406 469
imp 9493 89
all 9494
imp 9495 89
= 382 8584
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 8583 9501
imp 9502 89
= 132 8584
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
imp 8583 9508
imp 9509 89
imp 9503 9510
imp 9496 9511
= 245 7930
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 7928 9517
imp 9518 89
imp 9357 9519
imp 661 9520
all 9521
spec 9522 5 2980
spec 9512 1 9523
mp 599 9524 2980
* 266 791
s 9526
= 7 9527
imp 9528 89
all 9529
imp 9530 89
* 1 9527
+ 9532 5
= 1702 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9531 9538
imp 9539 89
imp 9540 9503
imp 9496 9541
imp 7984 9357
imp 661 9543
all 9544
spec 9545 5 2980
spec 9542 1 9546
mp 599 9547 2980
mp 7937 9548 2980
mp 9012 9525 9549
intro 9550
= 25 382
imp 9552 89
all 9553
imp 9554 89
spec 8079 245 8080
spec 8086 245 8087
mp 468 9557 2980
mp 9555 9556 9558
mp 9492 9559 2980
mp 599 9551 9560
mp 8911 2980 9561
intro 9562
* 6 521
s 9564
= 174 9565
imp 9566 89
all 9567
imp 9568 89
* 1 9565
+ 9570 17
= 132 9571
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 9569 9576
imp 9577 89
subst 1809 5 245 2980 3309
* 464 662
s 9580
= 7 9581
imp 9582 89
all 9583
imp 9584 89
* 1 9581
+ 9586 5
= 791 9587
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
imp 9585 9592
imp 9593 89
* 991 521
s 9595
= 7 9596
imp 9597 89
all 9598
imp 9599 89
* 1 9596
+ 9601 5
= 132 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 9600 9607
imp 9608 89
= 244 9581
imp 9610 89
all 9611
imp 9612 89
+ 9586 132
= 791 9614
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
imp 9613 9619
imp 9620 89
* 991 791
s 9622
= 2354 9623
imp 9624 89
all 9625
imp 9626 89
* 1 9623
+ 9628 245
= 1702 9629
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 9627 9634
imp 9635 89
= 7 9623
imp 9637 89
all 9638
imp 9639 89
+ 9628 5
= 1702 9641
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 9640 9646
imp 9647 89
imp 9648 4768
imp 9636 9649
* 2190 1702
s 9651
= 174 9652
imp 9653 89
all 9654
imp 9655 89
* 1 9652
+ 9657 17
= 1990 9658
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
imp 9656 9663
imp 9664 89
= 7 9652
imp 9666 89
all 9667
imp 9668 89
+ 9657 5
= 1990 9670
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 9669 9675
imp 9676 89
imp 9677 109
imp 9665 9678
all 9679
* 266 1990
s 9681
= 174 9682
imp 9683 89
all 9684
imp 9685 89
* 1 9682
+ 9687 17
= 2117 9688
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 9686 9693
imp 9694 89
= 7 9682
imp 9696 89
all 9697
imp 9698 89
+ 9687 5
= 2117 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
imp 9699 9705
imp 9706 89
imp 9707 109
imp 9695 9708
all 9709
all 9710
= 2272 334
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 332 9716
imp 9717 89
= 2272 346
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
imp 345 9723
imp 9724 89
imp 9725 109
imp 9718 9726
all 9727
all 9728
all 9729
spec 359 662 2980
spec 9730 521 9731
spec 9711 245 9732
spec 9680 117 9733
spec 9650 1 9734
mp 9621 9735 2980
mp 9594 9736 2980
subst 9609 117 1 9737 2980
intro 9738
* 6 791
s 9740
= 174 9741
imp 9742 89
all 9743
imp 9744 89
* 1 9741
+ 9746 17
= 1702 9747
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
imp 9745 9752
imp 9753 89
refl 245
law 9755
subst 1977 245 5 9579 9756
subst 9754 5 245 9757 2980
mp 9594 9739 9758
subst 9578 245 5 9579 9759
mp 8911 2980 9760
intro 9761
mp 9492 9563 9762
intro 9763
dne 9764
intro 9765
intro 9766
gen 9767
gen 9768
mp 9260 9490 9769
intro 9770
intro 9771
mp 9282 2980 2980
intro 9773
intro 9774
mp 9284 2980 9775
intro 9776
dne 9777
mp 9282 9772 9778
intro 9779
mp 9278 2980 2980
intro 9781
intro 9782
mp 9284 2980 9783
intro 9784
dne 9785
mp 9278 9780 9786
intro 9787
mp 9285 9788 2980
mp 9489 2980 9789
intro 9790
gen 9791
mp 9287 9482 9792
intro 9793
dne 9794
mp 9263 2980 9795
intro 9796
gen 9797
mp 9239 9256 9798
intro 9799
dne 9800
mp 9237 2980 9801
intro 9802
gen 9803
mp 9138 9226 9804
intro 9805
dne 9806
intro 9807
= 25 173
imp 9809 89
all 9810
imp 9811 89
imp 191 113
imp 9812 9813
spec 129 198 9424
spec 9814 17 9815
spec 107 1 2980
mp 107 9816 9817
mp 959 9818 2980
mp 1130 9808 9819
intro 9820
intro 9821
gen 9822
mp 9162 9225 9823
mp 9141 9149 9824
intro 9825
intro 9826
intro 9827
gen 9828
gen 9829
gen 9830
gen 9831
mp 1361 9128 9832
intro 9833
mp 309 2980 2980
intro 9835
intro 9836
mp 311 2980 9837
intro 9838
dne 9839
+ 5 304
= 9841 132
spec 9419 304 2980
* 5 328
+ 17 9844
= 9845 1
refl 132
law 9847
subst 3954 132 305 2980 9848
= 25 42
spec 15 5 2980
spec 9850 304 9851
subst 9846 305 132 9849 9852
mp 9842 9843 9853
intro 9854
mp 9421 2980 9855
intro 9856
gen 9857
mp 308 9840 9858
intro 9859
dne 9860
intro 9861
gen 9862
gen 9863
gen 9864
gen 9865
mp 1328 9834 9866
intro 9867
* 6 245
s 9869
* 9870 1
* 9265 17
s 9872
= 9871 9873
imp 9874 89
all 9875
imp 9876 89
imp 923 9877
all 9878
imp 9879 89
all 9880
imp 209 973
imp 587 9882
all 9883
* 6 382
s 9885
* 9886 1
* 7859 17
s 9888
= 9887 9889
imp 9890 89
all 9891
imp 9892 89
imp 959 9893
all 9894
imp 9895 89
all 9896
imp 9897 89
imp 9884 9898
imp 1168 9899
spec 1236 17 2980
spec 9900 5 9901
mp 919 9902 2980
mp 1273 9903 2980
= 406 9265
imp 9905 89
all 9906
imp 9907 89
+ 9270 117
= 5 9909
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
imp 9908 9914
imp 9915 89
imp 1376 8911
imp 599 9917
all 9918
all 9919
imp 9920 89
imp 9916 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
* 328 5
s 9927
* 327 245
+ 9929 17
* 9928 9930
+ 245 9931
= 9932 334
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
imp 332 9937
imp 9938 89
* 9296 117
s 9940
* 9295 469
+ 9942 132
* 9941 9943
+ 469 9944
= 9945 1292
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
imp 1290 9950
imp 9951 89
imp 1299 9952
imp 1284 9953
all 9954
all 9955
imp 9956 89
imp 9939 9957
imp 9958 89
s 313
* 298 132
+ 9961 5
* 9960 9962
+ 132 9963
spec 9924 9964 2980
= 25 327
imp 9966 89
all 9967
imp 9968 89
imp 126 8085
spec 180 5 2980
spec 9970 298 9971
= 133 327
imp 9973 89
all 9974
imp 9975 89
imp 4412 126
imp 4992 9977
imp 113 1332
imp 1608 9979
all 9980
spec 130 5 2980
spec 9981 117 9982
spec 9978 298 9983
mp 4763 9984 2980
+ 7738 1
= 9986 327
imp 9987 89
all 9988
imp 9989 89
= 133 7738
imp 9991 89
all 9992
imp 9993 89
* 51 245
= 783 9995
imp 9996 89
all 9997
imp 9998 89
+ 9995 1
= 10000 5
imp 10001 89
all 10002
imp 10003 89
imp 10004 4412
imp 9999 10005
imp 113 8716
imp 4819 10007
all 10008
spec 130 117 2980
spec 10009 3332 10010
spec 10006 298 10011
= 117 3332
imp 4768 4412
spec 115 117 2980
spec 10014 3332 10015
= 1 7738
spec 56 117 2980
refl 3332
law 10019
subst 10017 3332 117 10018 10020
mp 10013 10016 10021
mp 9994 10012 10022
= 133 132
imp 10024 89
all 10025
imp 10026 89
= 435 266
imp 10028 89
all 10029
imp 10030 89
= 435 243
imp 10032 89
all 10033
imp 10034 89
= 10000 251
imp 10036 89
all 10037
imp 10038 89
imp 4412 10039
imp 10035 10040
= 435 246
imp 10042 89
all 10043
imp 10044 89
+ 3330 1
= 10046 541
imp 10047 89
all 10048
imp 10049 89
imp 113 10050
imp 10045 10051
all 10052
= 10046 153
imp 10054 89
all 10055
imp 10056 89
imp 113 10057
imp 919 10058
all 10059
all 10060
spec 162 51 2980
spec 10061 173 10062
spec 10053 117 10063
spec 10041 117 10064
spec 439 17 2980
mp 10031 10065 10066
spec 97 117 2980
mp 10027 10067 10068
mp 9990 10023 10069
mp 9976 9985 10070
mp 9969 9972 10071
mp 332 2980 10072
* 1 9962
+ 10074 132
* 10075 299
+ 10076 5
= 9964 10077
spec 9934 10075 2980
s 1251
* 10080 9930
+ 245 10081
* 1 9930
+ 10083 245
* 10084 328
+ 10085 17
= 10082 10086
* 9265 1
s 10088
* 9264 382
+ 10090 5
* 10089 10091
+ 382 10092
* 1 10091
+ 10094 382
* 10095 9265
+ 10096 5
= 10093 10097
all 10098
* 9296 1
s 10100
* 9295 17
+ 10102 5
* 10101 10103
+ 17 10104
* 1 10103
+ 10106 17
* 10107 9296
+ 10108 5
= 10105 10109
all 10110
all 10111
spec 1249 298 2980
spec 10112 132 10113
spec 10099 5 10114
spec 10087 1 10115
mp 10078 10079 10116
intro 10117
mp 9936 10073 10118
intro 10119
mp 9939 2980 10120
* 1286 1
= 10122 9944
imp 10123 89
all 10124
imp 10125 89
* 8421 1
= 10127 5
imp 10128 89
all 10129
imp 10130 89
+ 521 5
= 10132 8458
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
imp 8457 10137
imp 10138 89
imp 10131 10139
imp 8465 10140
+ 10090 117
* 9873 10142
= 174 8467
imp 10144 89
all 10145
imp 10146 89
+ 8472 17
= 662 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 10147 10153
imp 10154 89
* 8467 1
= 10156 5
imp 10157 89
all 10158
imp 10159 89
+ 662 5
= 10161 10148
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10147 10166
imp 10167 89
imp 10160 10168
imp 10155 10169
all 10170
= 174 9020
imp 10172 89
all 10173
imp 10174 89
+ 9025 17
= 791 10176
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
imp 10175 10181
imp 10182 89
* 9020 1
= 10184 5
imp 10185 89
all 10186
imp 10187 89
+ 791 5
= 10189 10176
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
imp 10175 10194
imp 10195 89
imp 10188 10196
imp 10183 10197
all 10198
all 10199
= 1702 334
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
imp 332 10205
imp 10206 89
+ 1702 5
= 10208 334
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 332 10213
imp 10214 89
imp 1255 10215
imp 10207 10216
all 10217
all 10218
all 10219
spec 1269 382 2980
spec 10220 245 10221
spec 10200 5 10222
spec 10171 1 10223
spec 10141 10143 10224
mp 1299 10225 2980
= 10122 9941
imp 10227 89
all 10228
imp 10229 89
* 464 469
s 10231
* 10232 132
s 10233
= 10127 10234
imp 10235 89
all 10236
imp 10237 89
* 10234 5
= 10127 10239
imp 10240 89
all 10241
imp 10242 89
imp 10238 10243
= 10156 17
imp 10245 89
all 10246
imp 10247 89
= 10156 69
imp 10249 89
all 10250
imp 10251 89
imp 10248 10252
all 10253
spec 1115 9870 2980
spec 10254 9873 10255
spec 10244 10142 10256
= 7 382
imp 10258 89
all 10259
imp 10260 89
* 6 469
s 10262
* 10263 1
= 10264 10234
imp 10265 89
all 10266
imp 10267 89
imp 10261 10268
spec 10269 5 2980
mp 1284 10270 2980
mp 10230 10257 10271
mp 10126 10226 10272
intro 10273
intro 10274
gen 10275
gen 10276
mp 9956 10121 10277
intro 10278
mp 9959 9965 10279
intro 10280
mp 9926 2980 10281
intro 10282
gen 10283
mp 9881 9904 10284
intro 10285
dne 10286
intro 10287
intro 10288
intro 10289
gen 10290
gen 10291
gen 10292
gen 10293
mp 1323 9868 10294
intro 10295
mp 332 2980 2980
intro 10297
intro 10298
mp 340 2980 10299
intro 10300
dne 10301
mp 332 2980 10302
mp 338 2980 2980
intro 10304
intro 10305
mp 340 2980 10306
intro 10307
dne 10308
+ 382 17
= 10310 9909
imp 10311 89
all 10312
imp 10313 89
= 10088 17
imp 10315 89
all 10316
+ 469 117
+ 9301 132
= 10318 10319
imp 10320 89
all 10321
imp 10322 89
* 8 9265
+ 10324 117
= 10310 10325
spec 10321 8 2980
* 18 9296
+ 10328 132
= 7026 10329
* 5 9265
+ 10331 117
refl 382
law 10333
subst 2104 382 10332 2980 10334
* 17 9296
+ 10336 132
+ 10337 1
= 10338 10329
* 9296 5
= 1 10340
refl 10088
law 10342
subst 10341 10088 17 2980 10343
subst 643 17 10088 10344 3537
+ 10337 10340
= 10346 1
* 1 6109
* 5 6109
+ 1072 117
+ 10349 10350
+ 5 10351
+ 6100 10352
+ 10348 10353
+ 1 10354
= 1 10329
= 10329 1
+ 10349 1072
+ 5 10358
+ 6100 10359
+ 10348 10360
+ 1 10361
+ 10362 117
* 245 382
* 5 10364
* 17 10364
* 17 382
+ 10366 10367
+ 17 10368
+ 383 10369
+ 10365 10370
+ 5 10371
+ 10372 132
= 10373 1
+ 10361 117
+ 1 10375
+ 10371 132
+ 5 10377
= 10378 8
= 10377 1
+ 10360 117
+ 10348 10381
+ 10370 132
+ 10365 10383
+ 10365 1
= 10384 10385
= 10383 1
+ 10359 117
+ 6100 10388
+ 10369 132
+ 383 10390
+ 383 1
= 10391 10392
= 10390 1
+ 10358 117
+ 5 10395
+ 10368 132
+ 17 10397
= 10398 25
+ 10368 1
+ 10367 1
+ 10366 10401
= 10400 10402
* 382 469
* 117 10404
+ 10405 5
+ 10406 1
+ 10405 8
= 10407 10408
all 10409
spec 23 10349 2980
spec 10410 1072 10411
spec 10403 117 10412
refl 10396
law 10414
subst 10399 10395 10351 10413 10415
+ 10369 1
+ 17 10400
= 10417 10418
+ 117 8
= 164 10420
all 10421
spec 23 5 2980
spec 10422 10358 10423
spec 10419 117 10424
subst 10394 10396 10352 10416 10425
refl 10389
law 10427
subst 10393 10388 10352 10426 10428
+ 10370 1
+ 383 10417
= 10430 10431
+ 5535 5
+ 10433 1
+ 5535 8
= 10434 10435
all 10436
spec 23 6100 2980
spec 10437 10359 10438
spec 10432 117 10439
subst 10387 10389 10353 10429 10440
refl 10382
law 10442
subst 10386 10381 10353 10441 10443
+ 10371 1
+ 10365 10430
= 10445 10446
* 17 10404
+ 10448 5
+ 10449 1
+ 10448 8
= 10450 10451
all 10452
spec 23 10348 2980
spec 10453 10360 10454
spec 10447 117 10455
subst 10380 10382 10354 10444 10456
refl 10376
law 10458
subst 10379 10375 10354 10457 10459
+ 10372 1
+ 5 10445
= 10461 10462
spec 23 1 2980
spec 22 10361 10464
spec 10463 117 10465
subst 10374 10376 10355 10460 10466
+ 1 132
= 10329 10468
= 10328 1
+ 6109 245
+ 51 10471
* 13 10472
+ 5 17
+ 10364 382
+ 51 10475
* 10474 10476
= 10477 1
+ 10348 6100
+ 1 10479
+ 10480 10359
+ 10365 383
+ 5 10482
+ 10483 10369
= 10484 1
+ 10479 10359
+ 1 10486
+ 10482 10369
+ 5 10488
= 10489 8
+ 10482 1
+ 10365 10392
= 10491 10492
spec 10453 6100 10454
spec 10493 10359 10494
refl 10487
law 10496
subst 10490 10486 10361 10495 10497
+ 10483 1
+ 5 10491
= 10499 10500
spec 22 10479 10464
spec 10501 10359 10502
subst 10485 10487 10362 10498 10503
* 1 10472
* 5 10472
+ 10505 10506
* 5 10476
* 17 10476
+ 10508 10509
= 10510 1
+ 10480 10506
+ 10483 10509
= 10513 10499
= 10509 1
* 5 51
* 5 10471
+ 10516 10517
* 17 51
* 17 10475
+ 10519 10520
= 10521 1
+ 5 10517
+ 17 10520
= 10524 25
+ 10364 1
* 17 10526
+ 10366 70
= 10527 10528
* 117 8
+ 153 1104
= 10530 10531
all 10532
spec 74 5 2980
spec 10533 6109 10534
spec 10529 245 10535
refl 10523
law 10537
subst 10525 10517 10358 10536 10538
+ 1 10520
= 10521 10540
refl 10518
law 10542
subst 10541 10516 5 6720 10543
subst 10522 10523 10359 10539 10544
* 17 435
+ 10519 70
= 10546 10547
spec 10533 51 10534
spec 10548 10471 10549
subst 10515 10518 10359 10545 10550
refl 10512
law 10552
subst 10514 10506 10359 10551 10553
+ 1 10509
= 10510 10555
= 10508 1
* 1 10471
+ 52 10558
* 5 10475
+ 10516 10560
= 10561 1
+ 1 10558
+ 5 10560
= 10564 8
* 5 10526
+ 10365 59
= 10566 10567
spec 74 1 2980
spec 73 6109 10569
spec 10568 245 10570
refl 10563
law 10572
subst 10565 10558 10479 10571 10573
+ 1 10560
= 10561 10575
refl 10559
law 10577
subst 10576 52 1 4273 10578
subst 10562 10563 10480 10574 10579
* 5 435
+ 10516 59
= 10581 10582
spec 73 51 10569
spec 10583 10471 10584
subst 10557 10559 10480 10580 10585
refl 10507
law 10587
subst 10556 10505 10480 10586 10588
subst 10511 10512 10481 10554 10589
* 10474 1
+ 59 70
= 10591 10592
spec 80 1 2980
spec 79 5 10594
spec 10593 10472 10595
subst 10478 10507 10481 10590 10596
subst 10478 10481 10362 10504 10597
* 13 9265
* 10474 9296
= 10600 10591
= 9296 1
+ 10471 51
+ 10475 51
= 10604 1
+ 51 245
+ 6109 10606
+ 10364 435
+ 51 10526
= 10608 10609
+ 10404 8
+ 10404 1
+ 5 10612
= 10611 10613
all 10614
spec 34 6109 2980
spec 10615 51 10616
spec 10610 245 10617
+ 6109 7069
+ 382 51
+ 10364 10620
= 10621 10526
+ 1 382
= 1695 10623
spec 15 245 2980
spec 10624 51 10625
refl 10619
law 10627
subst 10622 7069 10606 10626 10628
+ 10475 1
+ 10364 1695
= 10630 10631
+ 10404 5
+ 10633 1
= 10634 10611
all 10635
spec 23 6109 2980
spec 10636 245 10637
spec 10632 51 10638
subst 10605 10619 10607 10629 10639
subst 10605 10607 10472 10618 10640
s 10471
= 1 10604
+ 10471 0
s 10644
+ 10475 0
s 10646
= 10647 198
add0 10471
law 10649
refl 10645
law 10651
subst 10648 10644 10471 10650 10652
addS 10471 0
law 10654
subst 10605 10645 10642 10653 10655
refl 10603
law 10657
subst 10643 10603 10642 10656 10658
= 9296 198
= 9295 1
* 7055 245
* 10606 382
= 10663 1
+ 245 6109
spec 10624 6109 10625
+ 9995 6109
* 51 382
+ 10668 10364
+ 1 10364
= 10669 10670
spec 56 245 2980
refl 10667
law 10673
subst 10671 9995 245 10672 10674
* 10606 1
+ 55 835
= 10676 10677
+ 51 5
* 10679 1
+ 55 59
= 10680 10681
all 10682
spec 80 51 2980
spec 10683 132 10684
spec 10678 245 10685
subst 10664 10667 10665 10675 10686
subst 10664 10665 10471 10666 10687
= 9295 6806
= 246 1
= 1 7069
= 7069 1
+ 132 0
s 10693
= 6631 198
add0 132
law 10696
refl 10694
law 10698
subst 10695 10693 132 10697 10699
addS 132 0
law 10701
subst 10692 10694 243 10700 10702
refl 7067
law 10704
subst 10691 7067 243 10703 10705
subst 10690 7067 7055 7072 10706
refl 9264
law 10708
subst 10689 243 7055 10707 10709
subst 10661 10662 10471 10688 10710
refl 9265
law 10712
subst 10660 9264 10471 10711 10713
subst 10602 10642 10603 10659 10714
subst 10602 10603 10472 10641 10715
refl 10599
law 10717
subst 10601 9265 10472 10716 10718
= 10328 9301
spec 9850 1 9851
refl 10324
law 10722
subst 10720 8 13 10721 10723
subst 10470 10599 10473 10719 10724
subst 10470 10473 10362 10598 10725
refl 10325
law 10727
subst 10469 10324 10362 10726 10728
subst 10357 10363 10355 10467 10729
subst 10356 10325 10355 10730 10728
+ 10352 10480
+ 10367 132
+ 10366 10733
+ 17 10734
+ 10735 10483
= 10736 1
+ 6100 10351
+ 10348 10738
+ 1 10739
+ 5 10740
+ 383 10734
+ 10365 10742
+ 5 10743
+ 17 10744
= 10745 1
+ 5 10739
+ 1 10747
+ 17 10743
+ 5 10749
= 10750 8
= 10749 1
+ 5 10738
+ 10348 10753
+ 17 10742
+ 10365 10755
= 10756 10385
+ 17 10392
+ 383 25
= 10758 10759
+ 5 118
= 10420 10761
all 10762
spec 34 5 2980
spec 10763 6100 10764
spec 10760 10351 10765
refl 10754
law 10767
subst 10757 10753 10353 10766 10768
+ 17 10385
+ 10365 25
= 10770 10771
spec 10763 10348 10764
spec 10772 10738 10773
subst 10752 10754 10354 10769 10774
refl 10748
law 10776
subst 10751 10747 10354 10775 10777
spec 10763 1 10764
spec 32 10739 10779
subst 10746 10748 10355 10778 10780
+ 10351 10480
+ 5 10782
+ 10734 10483
+ 17 10784
= 10785 25
= 10784 1
+ 6100 10350
+ 10348 10788
+ 1 10789
+ 10349 10790
+ 383 10733
+ 10365 10792
+ 5 10793
+ 10366 10794
= 10795 1
+ 10349 10789
+ 1 10797
+ 10366 10793
+ 5 10799
= 10800 8
= 10799 1
+ 10349 10788
+ 10348 10803
+ 10366 10792
+ 10365 10805
= 10806 10385
+ 10366 10392
+ 10366 1
+ 383 10809
= 10808 10810
+ 10405 1
+ 5 10812
= 10408 10813
all 10814
spec 34 10349 2980
spec 10815 6100 10816
spec 10811 10350 10817
refl 10804
law 10819
subst 10807 10803 10738 10818 10820
+ 10366 10385
+ 10365 10809
= 10822 10823
spec 10815 10348 10816
spec 10824 10788 10825
subst 10802 10804 10739 10821 10826
refl 10798
law 10828
subst 10801 10797 10739 10827 10829
+ 10366 8
+ 5 10809
= 10831 10832
spec 10815 1 10816
spec 10833 10789 10834
subst 10796 10798 10740 10830 10835
+ 10350 10480
+ 10349 10837
+ 10733 10483
+ 10366 10839
= 10840 10809
= 10839 1
+ 6100 117
+ 10348 10843
+ 1 10844
+ 1072 10845
+ 383 132
+ 10365 10847
+ 5 10848
+ 10367 10849
= 10850 1
+ 1072 10844
+ 1 10852
+ 10367 10848
+ 5 10854
= 10855 8
= 10854 1
+ 1072 10843
+ 10348 10858
+ 10367 10847
+ 10365 10860
= 10861 10385
+ 10367 10392
+ 383 10401
= 10863 10864
+ 7433 8
+ 7433 1
+ 5 10867
= 10866 10868
all 10869
spec 34 1072 2980
spec 10870 6100 10871
spec 10865 117 10872
refl 10859
law 10874
subst 10862 10858 10788 10873 10875
+ 10367 10385
+ 10365 10401
= 10877 10878
spec 10870 10348 10871
spec 10879 10843 10880
subst 10857 10859 10789 10876 10881
refl 10853
law 10883
subst 10856 10852 10789 10882 10884
+ 10367 8
+ 5 10401
= 10886 10887
spec 10870 1 10871
spec 10888 10844 10889
subst 10851 10853 10790 10885 10890
+ 117 10480
+ 1072 10892
+ 132 10483
+ 10367 10894
= 10895 10401
= 10894 1
+ 117 10479
+ 1 10898
+ 132 10482
+ 5 10900
= 10901 8
= 10900 1
+ 117 6100
+ 10348 10904
+ 132 383
+ 10365 10906
= 10907 10385
= 133 10468
spec 15 117 2980
spec 10909 6100 10910
refl 10905
law 10912
subst 10908 10904 10843 10911 10913
+ 132 10385
+ 10365 133
= 10915 10916
+ 245 8
+ 5 783
= 10918 10919
all 10920
spec 34 117 2980
spec 10921 10348 10922
spec 10917 6100 10923
subst 10903 10905 10844 10914 10924
refl 10899
law 10926
subst 10902 10898 10844 10925 10927
spec 10921 1 10922
spec 7062 10479 10929
subst 10897 10899 10845 10928 10930
refl 10893
law 10932
subst 10896 10892 10845 10931 10933
+ 10733 1
+ 10367 133
= 10935 10936
+ 7433 5
+ 10938 1
= 10939 10866
all 10940
spec 23 1072 2980
spec 10941 117 10942
spec 10937 10480 10943
subst 10842 10893 10846 10934 10944
subst 10842 10846 10790 10891 10945
refl 10838
law 10947
subst 10841 10837 10790 10946 10948
+ 10734 1
+ 10366 10935
= 10950 10951
spec 10410 10350 10411
spec 10952 10480 10953
subst 10787 10838 10791 10949 10954
subst 10787 10791 10740 10836 10955
refl 10783
law 10957
subst 10786 10782 10740 10956 10958
+ 10735 1
+ 17 10950
= 10960 10961
spec 10422 10351 10423
spec 10962 10480 10963
subst 10737 10783 10741 10959 10964
subst 10737 10741 10355 10781 10965
+ 10352 10088
+ 10735 10340
= 10968 10960
= 10340 1
* 10472 1
* 10476 5
= 10972 1
* 10471 1
+ 55 10974
* 10475 5
+ 363 10976
= 10977 1
+ 1 10974
+ 5 10976
= 10980 8
= 10976 1
+ 6159 835
* 10364 5
+ 10984 7342
= 10985 1
+ 10348 835
+ 10365 7342
= 10988 10385
= 1744 6806
spec 66 245 2980
spec 10990 1 10991
refl 10987
law 10993
subst 10989 835 6100 10992 10994
+ 1 7342
= 10985 10996
= 10984 1
* 132 6100
* 245 383
= 11000 1
* 5173 245
* 1072 1
* 5 835
= 11003 11004
spec 85 132 6936
spec 11005 245 11006
* 721 245
* 6140 382
= 11009 6806
spec 6101 1 6102
refl 11008
law 11012
subst 11010 721 5173 11011 11013
= 1 11009
spec 7346 1 7347
spec 6143 245 11016
subst 11015 11008 10999 11017 11013
subst 11001 11008 11002 11014 11018
subst 11001 11002 10348 11007 11019
* 245 7342
= 11021 835
refl 6160
law 11023
subst 11022 835 6100 10992 11024
* 10364 1
* 245 1744
= 11026 11027
spec 7346 245 7347
spec 11028 1 11029
subst 10998 6160 10999 11025 11030
subst 10998 10999 10348 11020 11031
refl 10983
law 11033
subst 10997 6159 10348 11032 11034
subst 10986 10987 10479 10995 11035
* 10475 1
+ 11026 1744
= 11037 11038
* 10633 1
* 10404 1
+ 11041 59
= 11040 11042
all 11043
spec 80 6109 2980
spec 11044 245 11045
spec 11039 1 11046
subst 10982 10983 10479 11036 11047
refl 10979
law 11049
subst 10981 10974 10479 11048 11050
+ 1 10976
= 10977 11052
spec 56 1 2980
refl 10975
law 11055
subst 11053 55 1 11054 11056
subst 10978 10979 10480 11051 11057
* 10476 1
+ 55 11037
= 11059 11060
spec 10683 10471 10684
spec 11061 1 11062
subst 10973 10975 10480 11058 11063
= 10340 64
subst 11065 9265 10472 10716 10343
subst 10970 10971 10480 11064 11066
refl 10967
law 11068
subst 10969 10088 10480 11067 11069
+ 1 10340
= 10346 11071
= 10337 1
= 10337 10468
= 10336 1
= 10336 70
refl 10331
law 11077
subst 11076 9265 10472 10716 11078
subst 11075 10506 10359 10551 11079
refl 10332
law 11081
subst 11074 10331 10359 11080 11082
subst 11073 10388 10352 10426 11083
+ 10332 10088
refl 11085
law 11086
subst 11072 10332 10352 11084 11087
subst 10347 10967 10732 11070 11088
subst 10347 10732 10355 10966 11089
subst 10347 10355 10325 10731 11090
subst 10339 10088 17 10345 11091
subst 10330 10332 382 10335 11092
mp 10326 10327 11093
intro 11094
mp 10323 2980 11095
intro 11096
gen 11097
mp 10317 2980 11098
intro 11099
dne 11100
mp 10314 2980 11101
intro 11102
gen 11103
mp 337 10309 11104
intro 11105
dne 11106
mp 1260 10303 11107
intro 11108
intro 11109
intro 11110
gen 11111
gen 11112
gen 11113
gen 11114
gen 11115
mp 1270 10296 11116
intro 11117
* 603 887
+ 117 11119
= 11120 1
* 1 6117
* 1 3328
* 117 117
* 17 11124
* 1 11125
+ 17 3328
+ 5 11127
+ 11126 11128
+ 11123 11129
+ 11122 11130
+ 64 11131
* 5 887
+ 11133 117
* 11134 243
+ 11135 17
= 1 11136
= 11136 1
+ 11126 11127
+ 11123 11139
+ 11122 11140
+ 64 11141
+ 11142 5
* 5 6096
* 132 132
* 117 11145
* 5 11146
+ 117 6105
+ 11147 11148
+ 6106 11149
+ 11144 11150
+ 3791 11151
+ 11152 17
= 11153 1
+ 11141 5
+ 64 11155
+ 11151 17
+ 3791 11157
+ 3791 1
= 11158 11159
= 11157 1
+ 11140 5
+ 11122 11162
+ 11150 17
+ 11144 11164
+ 11144 1
= 11165 11166
= 11164 1
+ 11139 5
+ 11123 11169
+ 11149 17
+ 6106 11171
+ 6106 1
= 11172 11173
= 11171 1
+ 11127 5
+ 11126 11176
+ 11148 17
+ 11147 11178
+ 11147 1
= 11179 11180
= 11178 1
+ 5 3328
+ 17 11183
+ 117 25
+ 17 118
= 11185 11186
spec 7063 5 7064
spec 11187 3328 11188
+ 3328 5
+ 17 11190
+ 6105 17
+ 117 11192
= 11193 118
+ 6105 1
+ 1 6105
= 11195 11196
spec 15 3328 2980
spec 11197 5 11198
refl 11191
law 11200
subst 11194 11190 11183 11199 11201
+ 11148 1
+ 117 11195
= 11203 11204
spec 7082 3328 7083
spec 11205 5 11206
subst 11182 11191 11184 11202 11207
subst 11182 11184 11128 11189 11208
refl 11177
law 11210
subst 11181 11176 11128 11209 11211
+ 11149 1
+ 11147 11203
= 11213 11214
* 245 245
* 132 11216
* 17 11217
+ 11218 5
+ 11219 1
+ 11218 8
= 11220 11221
all 11222
spec 23 11126 2980
spec 11223 11127 11224
spec 11215 5 11225
subst 11175 11177 11129 11212 11226
refl 11170
law 11228
subst 11174 11169 11129 11227 11229
+ 11150 1
+ 6106 11213
= 11231 11232
* 17 6109
+ 11234 5
+ 11235 1
+ 11234 8
= 11236 11237
all 11238
spec 23 11123 2980
spec 11239 11139 11240
spec 11233 5 11241
subst 11168 11170 11130 11230 11242
refl 11163
law 11244
subst 11167 11162 11130 11243 11245
+ 11151 1
+ 11144 11231
= 11247 11248
* 17 1434
+ 11250 5
+ 11251 1
+ 11250 8
= 11252 11253
all 11254
spec 23 11122 2980
spec 11255 11140 11256
spec 11249 5 11257
subst 11161 11163 11131 11246 11258
refl 11156
law 11260
subst 11160 11155 11131 11259 11261
+ 11152 1
+ 3791 11247
= 11263 11264
+ 11190 1
+ 3328 8
= 11266 11267
all 11268
spec 23 64 2980
spec 11269 11141 11270
spec 11265 5 11271
subst 11154 11156 11132 11262 11272
= 11136 42
= 11135 1
+ 11123 17
+ 64 11276
* 11277 6999
+ 6106 117
+ 3791 11279
* 11280 7055
= 11281 1
+ 64 11122
+ 11283 11140
+ 3791 11144
+ 11285 1
+ 3791 11166
= 11286 11287
spec 11269 11122 11270
spec 11288 11140 11289
* 64 6999
* 11276 6999
+ 11291 11292
* 3791 7055
* 11279 7055
+ 11294 11295
= 11296 1
+ 11283 11292
+ 11285 11295
= 11299 11286
= 11295 1
+ 11123 11126
+ 11302 11127
+ 6106 11147
+ 11304 1
+ 6106 11180
= 11305 11306
spec 11239 11126 11240
spec 11307 11127 11308
* 11123 6999
* 17 6999
+ 11310 11311
* 6106 7055
* 117 7055
+ 11313 11314
= 11315 1
+ 11302 11311
+ 11304 11314
= 11318 11305
= 11314 1
+ 10519 3328
* 117 51
+ 11322 6105
= 11323 11196
spec 53 17 2980
refl 11321
law 11326
subst 11324 10519 17 11325 11327
* 117 435
+ 11322 1104
= 11329 11330
* 132 8
+ 896 721
= 11332 11333
all 11334
spec 74 17 2980
spec 11335 51 11336
spec 11331 117 11337
subst 11320 11321 11127 11328 11338
refl 11317
law 11340
subst 11319 11311 11127 11339 11341
+ 1 11314
= 11315 11343
= 11313 1
* 11123 51
* 11123 117
+ 11346 11347
* 6106 51
* 6106 132
+ 11349 11350
= 11351 1
+ 11123 11347
+ 6106 11350
= 11354 11173
= 11350 1
* 3328 117
* 1 11357
* 6105 132
* 5 11359
= 11360 59
* 6105 1
* 117 721
= 11362 11363
all 6947
spec 86 17 2980
spec 11365 117 11366
spec 11364 117 11367
refl 11358
law 11369
subst 11361 11357 11125 11368 11370
* 6106 1
* 5 11362
= 11372 11373
spec 85 3328 6936
spec 11374 117 11375
subst 11356 11358 11126 11371 11376
refl 11353
law 11378
subst 11355 11347 11126 11377 11379
+ 1 11350
= 11351 11381
spec 53 11123 2980
refl 11348
law 11384
subst 11382 11346 11123 11383 11385
subst 11352 11353 11302 11380 11386
* 6106 435
+ 11349 11372
= 11388 11389
* 11234 8
* 11234 5
* 11234 1
+ 11392 11393
= 11391 11394
all 11395
spec 74 11123 2980
spec 11396 51 11397
spec 11390 117 11398
subst 11345 11348 11302 11387 11399
refl 11312
law 11401
subst 11344 11310 11302 11400 11402
subst 11316 11317 11303 11342 11403
* 11279 1
+ 11372 1104
= 11405 11406
* 11235 1
+ 11393 59
= 11408 11409
all 11410
spec 80 11123 2980
spec 11411 17 11412
spec 11407 6999 11413
subst 11301 11312 11303 11404 11414
subst 11301 11303 11140 11309 11415
refl 11298
law 11417
subst 11300 11292 11140 11416 11418
+ 1 11295
= 11296 11420
= 11294 1
* 64 51
* 64 117
+ 11423 11424
* 3791 51
* 3791 132
+ 11426 11427
= 11428 1
+ 64 11424
+ 3791 11427
= 11431 11159
* 3791 1
* 5 70
= 11433 11434
spec 85 5 6936
spec 11435 117 11436
refl 11430
law 11438
subst 11432 11424 11122 11437 11439
+ 1 11427
= 11428 11441
spec 53 64 2980
refl 11425
law 11444
subst 11442 11423 64 11443 11445
subst 11429 11430 11283 11440 11446
* 3791 435
+ 11426 11433
= 11448 11449
* 3328 8
* 3328 5
* 3328 1
+ 11452 11453
= 11451 11454
all 11455
spec 74 64 2980
spec 11456 51 11457
spec 11450 117 11458
subst 11422 11425 11283 11447 11459
refl 11293
law 11461
subst 11421 11291 11283 11460 11462
subst 11297 11298 11284 11419 11463
* 11280 1
+ 11433 11405
= 11465 11466
* 11190 1
+ 11453 59
= 11468 11469
all 11470
spec 80 64 2980
spec 11471 11276 11472
spec 11467 6999 11473
subst 11282 11293 11284 11464 11474
subst 11282 11284 11142 11290 11475
* 11277 266
* 11280 243
= 11478 11465
= 243 1
spec 10909 51 10910
= 1 7067
= 7067 1
= 10694 198
add0 117
law 11485
refl 7034
law 11487
subst 11484 6753 117 11486 11488
addS 117 0
law 11490
subst 11483 7034 266 11489 11491
refl 7030
law 11493
subst 11482 7030 266 11492 11494
subst 11480 7030 6999 11481 11495
refl 11477
law 11497
subst 11479 266 6999 11496 11498
* 1 243
= 11135 11500
= 11134 1
+ 64 11123
+ 11503 17
+ 3791 6106
+ 11505 1
+ 3791 11173
= 11506 11507
spec 11269 11123 11270
spec 11508 17 11509
= 11134 7026
= 11133 1
* 1 11183
* 5 25
+ 3791 59
= 11514 11515
spec 73 5 10569
spec 11516 3328 11517
= 11133 59
= 887 1
= 887 42
spec 6131 17 6132
refl 1239
law 11523
subst 11521 924 3328 11522 11524
subst 11520 11190 11183 11199 11525
refl 1242
law 11527
subst 11519 1239 11183 11526 11528
subst 11512 11513 11503 11518 11529
refl 1243
law 11531
subst 11511 1242 11503 11530 11532
subst 11502 11504 11277 11510 11533
refl 1244
law 11535
subst 11501 1243 11277 11534 11536
subst 11275 11477 11278 11499 11537
subst 11275 11278 11142 11476 11538
refl 1245
law 11540
subst 11274 1244 11142 11539 11541
subst 11138 11143 11132 11273 11542
subst 11137 1245 11132 11543 11541
+ 11126 11183
+ 11123 11545
+ 11122 11546
+ 64 11547
+ 17 11548
+ 17 6105
+ 11147 11550
+ 6106 11551
+ 11144 11552
+ 3791 11553
+ 117 11554
= 11555 1
+ 17 11547
+ 64 11557
+ 117 11553
+ 3791 11559
= 11560 11159
= 11559 1
+ 17 11546
+ 11122 11563
+ 117 11552
+ 11144 11565
= 11566 11166
= 11565 1
+ 17 11545
+ 11123 11569
+ 117 11551
+ 6106 11571
= 11572 11173
= 11571 1
+ 11126 11184
+ 117 11550
+ 11147 11576
= 11577 11180
refl 11575
law 11579
subst 11578 11184 11128 11189 11580
+ 117 11180
+ 11147 118
= 11582 11583
spec 7063 11126 7064
spec 11584 11183 11585
subst 11574 11575 11129 11581 11586
refl 11570
law 11588
subst 11573 11569 11129 11587 11589
+ 117 11173
+ 6106 118
= 11591 11592
spec 7063 11123 7064
spec 11593 11545 11594
subst 11568 11570 11130 11590 11595
refl 11564
law 11597
subst 11567 11563 11130 11596 11598
+ 117 11166
+ 11144 118
= 11600 11601
spec 7063 11122 7064
spec 11602 11546 11603
subst 11562 11564 11131 11599 11604
refl 11558
law 11606
subst 11561 11557 11131 11605 11607
+ 117 11159
+ 3791 118
= 11609 11610
spec 7063 64 7064
spec 11611 11547 11612
subst 11556 11558 11132 11608 11613
= 11120 118
= 11119 1
+ 1 568
+ 51 11617
* 11618 11183
+ 5 6112
+ 51 11620
* 11621 11550
= 11622 1
+ 11122 11302
+ 64 11624
+ 11183 11625
+ 11144 11304
+ 3791 11627
+ 11550 11628
= 11629 1
+ 11126 3328
+ 11123 11631
+ 11122 11632
+ 64 11633
+ 5 11634
+ 11147 6105
+ 6106 11636
+ 11144 11637
+ 3791 11638
+ 17 11639
= 11640 1
+ 5 11633
+ 64 11642
+ 17 11638
+ 3791 11644
= 11645 11159
= 11644 1
+ 5 11632
+ 11122 11648
+ 17 11637
+ 11144 11650
= 11651 11166
= 11650 1
+ 5 11631
+ 11123 11654
+ 17 11636
+ 6106 11656
= 11657 11173
+ 17 11180
+ 11147 25
= 11659 11660
spec 10763 11126 10764
spec 11661 3328 11662
refl 11655
law 11664
subst 11658 11654 11545 11663 11665
+ 17 11173
+ 6106 25
= 11667 11668
spec 10763 11123 10764
spec 11669 11631 11670
subst 11653 11655 11546 11666 11671
refl 11649
law 11673
subst 11652 11648 11546 11672 11674
+ 17 11166
+ 11144 25
= 11676 11677
spec 10763 11122 10764
spec 11678 11632 11679
subst 11647 11649 11547 11675 11680
refl 11643
law 11682
subst 11646 11642 11547 11681 11683
+ 17 11159
+ 3791 25
= 11685 11686
spec 10763 64 10764
spec 11687 11633 11688
subst 11641 11643 11548 11684 11689
+ 3328 11625
+ 5 11691
+ 6105 11628
+ 17 11693
= 11694 25
= 11693 1
+ 3328 11624
+ 64 11697
+ 6105 11627
+ 3791 11699
= 11700 11159
= 11699 1
+ 3328 11302
+ 11122 11703
+ 6105 11304
+ 11144 11705
= 11706 11166
= 11705 1
+ 3328 11126
+ 11123 11709
+ 6105 11147
+ 6106 11711
= 11712 11173
spec 11197 11126 11198
refl 11710
law 11715
subst 11713 11709 11631 11714 11716
+ 6105 11173
+ 6106 11195
= 11718 11719
+ 6109 8
+ 6109 1
+ 5 11722
= 11721 11723
all 11724
spec 34 3328 2980
spec 11725 11123 11726
spec 11720 11126 11727
subst 11708 11710 11632 11717 11728
refl 11704
law 11730
subst 11707 11703 11632 11729 11731
+ 6105 11166
+ 11144 11195
= 11733 11734
spec 11725 11122 11726
spec 11735 11302 11736
subst 11702 11704 11633 11732 11737
refl 11698
law 11739
subst 11701 11697 11633 11738 11740
+ 6105 11159
+ 3791 11195
= 11742 11743
spec 11725 64 11726
spec 11744 11624 11745
subst 11696 11698 11634 11741 11746
refl 11692
law 11748
subst 11695 11691 11634 11747 11749
+ 11550 1
+ 17 11195
= 11751 11752
spec 10422 3328 10423
spec 11753 11625 11754
subst 11630 11692 11635 11750 11755
subst 11630 11635 11548 11690 11756
* 51 11183
* 11617 11183
+ 11758 11759
* 51 11550
* 11620 11550
+ 11761 11762
= 11763 1
+ 11183 11759
+ 11550 11762
= 11766 11751
= 11762 1
+ 11122 11126
+ 11503 11769
+ 11144 11147
+ 11505 11771
= 11772 1
+ 11123 11769
+ 64 11774
+ 6106 11771
+ 3791 11776
= 11777 11159
+ 6106 11166
+ 11144 11173
= 11779 11780
+ 11234 1
+ 5 11782
= 11237 11783
all 11784
spec 34 11123 2980
spec 11785 11122 11786
spec 11781 11126 11787
refl 11775
law 11789
subst 11778 11774 11624 11788 11790
spec 11508 11769 11509
subst 11773 11775 11625 11791 11792
* 568 11183
+ 11513 11794
* 5 11550
* 6112 11550
+ 11796 11797
= 11798 1
+ 11503 11794
+ 11505 11797
= 11801 11506
= 11797 1
* 568 5
* 568 3328
+ 11804 11805
* 6112 17
* 6112 6105
+ 11807 11808
= 11809 1
+ 11122 11805
+ 11144 11808
= 11812 11166
= 11808 1
* 117 3328
* 1 11815
* 132 6105
* 5 11817
= 11818 59
= 11817 1
* 924 117
* 886 132
= 11822 5173
refl 11821
law 11824
subst 11823 924 3328 11522 11825
= 1 11822
* 886 1
* 132 1104
= 11828 11829
spec 6144 17 6145
spec 11830 117 11831
subst 11827 11821 11815 11832 11825
subst 11820 11821 11357 11826 11833
subst 11820 11357 11125 11368 11834
refl 11816
law 11836
subst 11819 11815 11125 11835 11837
spec 6935 3328 6937
subst 11814 11816 11126 11838 11839
refl 11811
law 11841
subst 11813 11805 11126 11840 11842
+ 1 11808
= 11809 11844
= 11807 1
* 1 153
* 5 151
= 11848 59
refl 11847
law 11850
subst 11849 153 6117 6133 11851
spec 6935 5 6937
subst 11846 11847 11122 11852 11853
refl 11806
law 11855
subst 11845 11804 11122 11854 11856
subst 11810 11811 11769 11843 11857
* 6112 25
+ 11807 6933
= 11859 11860
* 6114 8
* 6114 5
* 6114 1
+ 11863 11864
= 11862 11865
all 11866
spec 74 568 2980
spec 11867 5 11868
spec 11861 3328 11869
subst 11803 11806 11769 11858 11870
refl 11800
law 11872
subst 11802 11794 11769 11871 11873
+ 1 11797
= 11798 11875
refl 11795
law 11877
subst 11876 11513 11503 11518 11878
subst 11799 11800 11770 11874 11879
* 11620 1
+ 59 6933
= 11881 11882
spec 79 568 10594
spec 11883 11183 11884
subst 11768 11795 11770 11880 11885
subst 11768 11770 11625 11793 11886
refl 11765
law 11888
subst 11767 11759 11625 11887 11889
+ 1 11762
= 11763 11891
= 11761 1
* 51 3328
+ 363 11894
* 51 6105
+ 3330 11896
= 11897 1
+ 5 11894
+ 17 11896
= 11900 25
spec 56 3328 2980
refl 11899
law 11903
subst 11901 11894 3328 11902 11904
+ 1 11896
= 11897 11906
spec 56 5 2980
refl 11895
law 11909
subst 11907 363 5 11908 11910
subst 11898 11899 11183 11905 11911
* 51 25
+ 3330 55
= 11913 11914
* 51 8
+ 363 55
= 11916 11917
all 11918
spec 74 51 2980
spec 11919 5 11920
spec 11915 3328 11921
subst 11893 11895 11183 11912 11922
refl 11760
law 11924
subst 11892 11758 11183 11923 11925
subst 11764 11765 11626 11890 11926
* 11621 1
+ 55 11881
= 11928 11929
spec 10683 11617 10684
spec 11930 11183 11931
subst 11623 11760 11626 11927 11932
subst 11623 11626 11548 11757 11933
* 11618 1239
* 11621 887
= 11936 11928
refl 11935
law 11938
subst 11937 1239 11183 11526 11939
* 1 887
= 11119 11941
= 603 1
+ 11617 51
+ 11620 51
= 11945 1
+ 51 568
+ 1 11947
+ 5 435
+ 51 8
= 11949 11950
spec 34 1 2980
spec 33 51 11952
spec 11951 568 11953
+ 568 51
+ 1 11955
+ 6112 51
+ 5 11957
= 11958 8
+ 6112 1
+ 1 6112
= 11960 11961
spec 15 568 2980
spec 11962 51 11963
refl 11956
law 11965
subst 11959 11955 11947 11964 11966
+ 11620 1
+ 5 11960
= 11968 11969
spec 22 568 10464
spec 11970 51 11971
subst 11946 11956 11948 11967 11972
subst 11946 11948 11618 11954 11973
s 11617
= 1 11945
+ 11617 0
s 11977
+ 11620 0
s 11979
= 11980 198
add0 11617
law 11982
refl 11978
law 11984
subst 11981 11977 11617 11983 11985
addS 11617 0
law 11987
subst 11946 11978 11975 11986 11988
refl 11944
law 11990
subst 11976 11944 11975 11989 11991
= 603 198
= 251 1
* 6999 1
* 7055 5
= 11996 1
+ 55 1104
+ 363 896
= 11999 1
+ 1 1104
+ 5 896
= 12002 8
refl 12001
law 12004
subst 12003 1104 568 6940 12005
+ 1 896
= 11999 12007
refl 11998
law 12009
subst 12008 55 1 11054 12010
subst 12000 12001 11617 12006 12011
* 7055 1
+ 55 721
= 12013 12014
spec 10683 117 10684
spec 12015 1 12016
subst 11997 11998 11617 12012 12017
= 251 64
refl 271
law 12020
subst 12019 266 6999 11496 12021
subst 11994 11995 11617 12018 12022
refl 1238
law 12024
subst 11993 271 11617 12023 12025
subst 11943 11975 11944 11992 12026
subst 11943 11944 11618 11974 12027
refl 1240
law 12029
subst 11942 1238 11618 12028 12030
subst 11616 11935 11619 11940 12031
subst 11616 11619 11548 11934 12032
refl 1241
law 12034
subst 11615 1240 11548 12033 12035
subst 11121 11549 11132 11614 12036
subst 11121 11132 1245 11544 12037
gen 12038
gen 12039
gen 12040
gen 12041
mp 1250 11118 12042
intro 12043
imp 959 9877
all 12045
imp 12046 89
all 12047
imp 12048 89
imp 209 12049
all 12050
spec 12050 1 2980
spec 97 1 2980
mp 97 12052 12053
intro 12054
imp 283 9877
all 12056
imp 12057 89
all 12058
imp 12059 89
imp 239 12060
imp 12050 12061
all 12062
= 7 0
imp 12064 89
all 12065
imp 12066 89
imp 12067 1228
all 12068
imp 12069 89
all 12070
imp 12071 89
imp 102 12072
ind 12050
* 6 117
s 12075
* 12076 1
* 299 0
s 12078
= 12077 12079
imp 12080 89
all 12081
imp 12082 89
imp 12067 12083
all 12084
spec 12070 0 2980
spec 186 1 2980
imp 102 191
imp 381 12088
= 406 17
imp 12090 89
all 12091
imp 12092 89
imp 113 7844
imp 12093 12094
all 12095
spec 130 198 2980
spec 12096 0 12097
spec 12089 1 12098
mp 12067 12099 2980
mp 102 12100 4430
mp 185 12087 12101
intro 12102
dne 12103
intro 12104
gen 12105
mp 12085 12086 12106
intro 12107
intro 12108
mp 12073 12074 12109
spec 9814 5 9815
mp 107 12111 9817
mp 239 12112 2980
mp 209 2980 12113
= 7 243
imp 12115 89
all 12116
imp 12117 89
* 9296 17
s 12119
= 9887 12120
imp 12121 89
all 12122
imp 12123 89
imp 12118 12124
all 12125
imp 12126 89
all 12127
imp 12128 89
* 1184 5
= 12130 10089
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
all 12135
= 118 117
imp 12137 89
all 12138
imp 12139 89
* 1286 5
= 12141 10101
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
imp 923 12148
imp 10027 12149
imp 9294 12150
imp 9291 12151
imp 8849 1976
imp 587 12153
all 12154
* 1363 5
s 10127
= 12156 12157
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 239 12164
imp 9421 12165
imp 12155 12166
imp 9340 12167
all 12168
= 435 469
imp 12170 89
all 12171
imp 12172 89
imp 1172 2103
imp 587 12174
all 12175
* 1395 5
* 8566 1
s 12178
= 12177 12179
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 239 12186
imp 1179 12187
imp 12176 12188
imp 12173 12189
all 12190
all 12191
spec 1200 117 2980
spec 12192 17 12193
spec 12169 17 12194
spec 12152 5 12195
mp 1168 12196 2980
mp 1175 12197 2980
spec 97 17 2980
mp 12140 12198 12199
mp 1416 12200 2980
= 7 246
imp 12202 89
all 12203
imp 12204 89
* 10232 17
s 12206
= 10264 12207
imp 12208 89
all 12209
imp 12210 89
imp 12205 12211
all 12212
imp 12213 89
all 12214
imp 12215 89
= 7 464
imp 12217 89
all 12218
imp 12219 89
* 9565 1
* 9596 17
s 12222
= 12221 12223
imp 12224 89
all 12225
imp 12226 89
imp 12220 12227
all 12228
imp 12229 89
all 12230
imp 12231 89
* 132 12207
+ 12233 17
* 10232 12234
s 12235
= 10264 12236
imp 12237 89
all 12238
imp 12239 89
imp 12205 12240
all 12241
* 17 10089
+ 12243 1
spec 12230 12244 2980
* 1395 1
= 12246 5
imp 12247 89
all 12248
imp 12249 89
s 10340
* 9941 12251
* 117 12251
+ 12253 5
* 9296 12254
s 12255
= 1 12236
* 10232 1
s 12258
* 132 12259
+ 12260 1
* 10232 12261
s 12262
* 10234 12259
= 12263 12264
* 9596 1
s 12266
* 5 12267
+ 12268 1
* 9596 12269
s 12270
* 9596 5
s 12272
* 12273 12267
= 12271 12274
all 12275
spec 1211 9296 2980
spec 12276 117 12277
spec 12265 5 12278
refl 12256
law 12280
subst 12257 12256 12252 12279 12281
imp 974 89
* 10234 12207
= 10264 12284
imp 12285 89
all 12286
imp 12287 89
* 9596 245
s 12289
= 12246 12290
imp 12291 89
all 12292
imp 12293 89
* 12290 5
= 12246 12295
imp 12296 89
all 12297
imp 12298 89
imp 12294 12299
= 10184 17
imp 12301 89
all 12302
imp 12303 89
= 10184 69
imp 12305 89
all 12306
imp 12307 89
imp 12304 12308
all 12309
* 198 382
s 12311
spec 1115 12312 2980
spec 12310 9941 12313
spec 12300 12251 12314
= 12221 12290
imp 12316 89
all 12317
imp 12318 89
imp 10261 12319
spec 12320 1 2980
spec 215 1 2980
spec 214 132 12322
spec 1118 1 2980
spec 1117 132 12324
mp 12205 12325 2980
mp 4767 12323 12326
mp 12283 12327 2980
mp 895 12321 12328
mp 10268 12315 12329
mp 12288 2980 12330
intro 12331
* 9596 117
s 12333
* 12290 12334
= 12221 12335
imp 12336 89
all 12337
imp 12338 89
subst 4257 1 132 2980 4259
* 464 521
s 12341
* 12342 1
= 12343 5
imp 12344 89
all 12345
imp 12346 89
* 12251 9941
= 1 12284
* 10234 1
* 1 10234
= 12350 12351
spec 66 9941 2980
spec 12352 12251 12353
refl 12252
law 12355
subst 12349 12252 12348 12354 12356
* 8536 1
= 12358 12207
imp 12359 89
all 12360
imp 12361 89
= 12343 12334
imp 12363 89
all 12364
imp 12365 89
* 12334 5
= 12343 12367
imp 12368 89
all 12369
imp 12370 89
imp 12366 12371
* 991 662
s 12373
* 12374 1
= 12375 17
imp 12376 89
all 12377
imp 12378 89
= 12375 69
imp 12380 89
all 12381
imp 12382 89
imp 12379 12383
all 12384
spec 1115 8507 2980
spec 12385 12251 12386
spec 12372 9941 12387
* 8507 17
= 12389 12251
spec 12360 17 2980
mp 12390 12391 2980
intro 12392
mp 12362 12388 12393
subst 12347 12348 12252 12357 12394
subst 12339 132 1 12340 12395
mp 12288 2980 12396
intro 12397
mp 12283 12332 12398
intro 12399
dne 12400
subst 12250 12252 12256 12282 12401
intro 12402
gen 12403
mp 12242 12245 12404
intro 12405
mp 12232 2980 12406
intro 12407
gen 12408
mp 12133 2980 12409
intro 12410
dne 12411
mp 12216 2980 12412
intro 12413
gen 12414
mp 12136 12201 12415
intro 12416
dne 12417
mp 12129 2980 12418
intro 12419
gen 12420
mp 12048 12114 12421
intro 12422
dne 12423
intro 12424
intro 12425
gen 12426
mp 12063 12110 12427
mp 12051 12055 12428
intro 12429
intro 12430
gen 12431
gen 12432
mp 1237 12044 12433
intro 12434
s 153
* 17 12436
+ 12437 5
* 117 12438
s 12439
= 12440 1
* 17 17
* 5 12442
* 1 12443
+ 822 3791
+ 12444 12445
+ 51 12446
s 924
* 12448 12436
= 1 12449
= 12449 1
+ 51 3791
+ 51 822
* 12452 12453
+ 51 3328
+ 51 6117
* 12455 12456
= 12457 1
+ 12444 3791
+ 12453 12459
* 5 11125
+ 12461 3328
+ 12456 12462
= 12463 1
+ 822 12459
+ 51 12465
+ 6117 12462
+ 51 12467
= 12468 435
+ 12461 1
+ 6117 12470
+ 6117 1
+ 12461 12472
= 12471 12473
+ 6096 8
+ 6096 1
+ 5 12476
= 12475 12477
all 12478
spec 34 822 2980
spec 12479 12444 12480
spec 12474 3791 12481
refl 12466
law 12483
subst 12469 12465 12446 12482 12484
+ 12456 1
+ 51 12472
= 12486 12487
+ 10679 1
= 12489 11950
all 12490
spec 23 51 2980
spec 12491 822 12492
spec 12488 12459 12493
subst 12464 12466 12447 12485 12494
* 51 12453
* 3791 12453
+ 12496 12497
* 51 12456
* 3328 12456
+ 12499 12500
= 12501 1
+ 12453 12497
+ 12456 12500
= 12504 12486
= 12500 1
+ 3791 12444
+ 3328 1
+ 1 3328
= 12508 12509
spec 15 3791 2980
spec 12510 12444 12511
* 3791 822
+ 11426 12513
* 3328 51
* 3328 6117
+ 12515 12516
= 12517 1
+ 3791 12513
+ 3328 12516
= 12520 12508
= 12516 1
* 1 12442
* 5 12523
* 5 11124
* 17 12525
= 12526 1
* 64 12442
spec 11435 12442 11436
* 59 12442
* 69 11124
* 1 11124
= 12531 12532
= 70 822
spec 66 5 2980
spec 12534 1 12535
refl 12530
law 12537
subst 12533 59 64 12536 12538
= 1 12531
spec 6125 1 6126
spec 84 12442 12541
subst 12540 12530 12524 12542 12538
subst 12527 12530 12528 12539 12543
subst 12527 12528 12444 12529 12544
* 17 822
* 5 12546
* 117 6117
* 17 12548
= 12549 70
= 12548 1
* 822 17
* 6117 1
* 5 1104
= 12553 12554
spec 85 17 6936
spec 12555 17 12556
* 70 17
* 153 117
= 12559 568
spec 3792 1 3793
refl 12558
law 12562
subst 12560 70 822 12561 12563
= 1 12559
spec 11365 1 11366
spec 6124 17 12566
subst 12565 12558 12546 12567 12563
subst 12551 12558 12552 12564 12568
subst 12551 12552 12523 12557 12569
refl 12547
law 12571
subst 12550 12546 12523 12570 12572
* 17 1104
= 11453 12574
spec 6125 17 6126
spec 12575 822 12576
subst 12522 12547 12524 12573 12577
subst 12522 12524 12444 12545 12578
refl 12519
law 12580
subst 12521 12513 12444 12579 12581
+ 1 12516
= 12517 12583
spec 53 3791 2980
refl 12514
law 12586
subst 12584 11426 3791 12585 12587
subst 12518 12519 12507 12582 12588
* 3328 435
+ 12515 11453
= 12590 12591
* 6105 8
+ 6108 11362
= 12593 12594
all 12595
spec 74 3791 2980
spec 12596 51 12597
spec 12592 822 12598
subst 12506 12514 12507 12589 12599
subst 12506 12507 12459 12512 12600
refl 12503
law 12602
subst 12505 12497 12459 12601 12603
+ 1 12500
= 12501 12605
= 12499 1
* 51 51
* 51 822
+ 12608 12609
* 51 6117
+ 12608 12611
= 12612 1
+ 51 12609
+ 51 12611
= 12615 435
spec 56 822 2980
refl 12614
law 12618
subst 12616 12609 822 12617 12619
+ 1 12611
= 12612 12621
spec 56 51 2980
refl 12610
law 12624
subst 12622 12608 51 12623 12625
subst 12613 12614 12453 12620 12626
* 51 435
+ 12608 55
= 12628 12629
spec 11919 51 11920
spec 12630 822 12631
subst 12607 12610 12453 12627 12632
refl 12498
law 12634
subst 12606 12496 12453 12633 12635
subst 12502 12503 12460 12604 12636
* 12455 1
+ 55 11453
= 12638 12639
spec 10683 3791 10684
spec 12640 12453 12641
subst 12458 12498 12460 12637 12642
subst 12458 12460 12447 12495 12643
* 12452 1202
* 12455 12436
= 12646 12638
= 12436 1
+ 822 51
+ 1 6117
= 12472 12650
spec 15 822 2980
spec 12651 51 12652
s 822
+ 6117 51
= 1 12655
= 12655 1
+ 822 0
s 12658
+ 6117 0
s 12660
= 12661 198
add0 822
law 12663
refl 12659
law 12665
subst 12662 12658 822 12664 12666
addS 822 0
law 12668
subst 12657 12659 12654 12667 12669
refl 12649
law 12671
subst 12656 12649 12654 12670 12672
= 12436 198
refl 1202
law 12675
subst 12674 70 822 12561 12676
subst 12648 12654 12649 12673 12677
subst 12648 12649 12453 12653 12678
refl 12645
law 12680
subst 12647 1202 12453 12679 12681
* 1 12436
= 12449 12683
= 12448 1
+ 3791 51
spec 12510 51 12511
s 3791
+ 3328 51
= 1 12689
= 12689 1
+ 3791 0
s 12692
+ 3328 0
s 12694
= 12695 198
add0 3791
law 12697
refl 12693
law 12699
subst 12696 12692 3791 12698 12700
addS 3791 0
law 12702
subst 12691 12693 12688 12701 12703
refl 12686
law 12705
subst 12690 12686 12688 12704 12706
= 12448 198
refl 1207
law 12709
subst 12708 69 3791 3794 12710
subst 12685 12688 12686 12707 12711
subst 12685 12686 12452 12687 12712
refl 1208
law 12714
subst 12684 1207 12452 12713 12715
subst 12451 12645 12454 12682 12716
subst 12451 12454 12447 12644 12717
subst 12450 1208 12447 12718 12715
+ 12446 51
+ 6117 3328
+ 12461 12721
+ 12722 51
= 12723 1
+ 51 12445
+ 12444 12725
+ 12461 435
+ 51 12470
= 12727 12728
* 17 11146
+ 12730 8
+ 12730 1
+ 5 12732
= 12731 12733
all 12734
spec 34 12444 2980
spec 12735 51 12736
spec 12729 12445 12737
+ 12445 51
+ 12444 12739
+ 12721 51
+ 12461 12741
= 12742 12470
= 12741 1
+ 822 12452
+ 6117 435
= 12746 12487
spec 12479 51 12480
spec 12747 3791 12748
+ 822 12686
+ 6117 12689
= 12751 12472
refl 12750
law 12753
subst 12752 12686 12452 12687 12754
+ 12721 1
+ 6117 12508
= 12756 12757
+ 6096 5
+ 12759 1
= 12760 12475
all 12761
spec 23 822 2980
spec 12762 3791 12763
spec 12758 51 12764
subst 12744 12750 12745 12755 12765
subst 12744 12745 12725 12749 12766
refl 12740
law 12768
subst 12743 12739 12725 12767 12769
+ 12722 1
+ 12461 12756
= 12771 12772
+ 12730 5
+ 12774 1
= 12775 12731
all 12776
spec 23 12444 2980
spec 12777 12445 12778
spec 12773 51 12779
subst 12724 12740 12726 12770 12780
subst 12724 12726 12447 12738 12781
s 12446
= 1 12723
+ 12446 0
s 12785
+ 12722 0
s 12787
= 12788 198
add0 12446
law 12790
refl 12786
law 12792
subst 12789 12785 12446 12791 12793
addS 12446 0
law 12795
subst 12724 12786 12783 12794 12796
refl 12720
law 12798
subst 12784 12720 12783 12797 12799
= 12440 198
= 12439 1
* 1 3791
+ 12803 5
+ 1 12804
* 17 12805
* 5 3328
+ 12807 17
+ 5 12808
* 117 12809
= 12810 1
* 17 12804
+ 70 12812
* 117 12808
+ 153 12814
= 12815 1
+ 822 12812
+ 6117 12814
= 12818 12472
= 12814 1
* 17 12803
+ 12821 69
* 117 12807
+ 12823 924
= 12824 1
+ 12444 69
+ 12461 924
= 12827 12470
refl 12826
law 12829
subst 12828 69 3791 3794 12830
+ 1 924
= 12824 12832
= 12823 1
* 17 3791
* 1 12835
* 5 11815
= 12837 59
= 11815 1
* 3791 17
spec 12575 17 12576
* 69 17
= 11821 568
refl 12842
law 12844
subst 12843 69 3791 3794 12845
= 1 11821
* 117 70
= 1577 12848
spec 11365 5 11366
spec 12849 17 12850
subst 12847 12842 12835 12851 12845
subst 12839 12842 12840 12846 12852
subst 12839 12840 12443 12841 12853
refl 12836
law 12855
subst 12838 12835 12443 12854 12856
* 822 3791
spec 12555 3791 12556
* 70 3791
* 153 3328
= 12861 11123
refl 12860
law 12863
subst 12862 70 822 12561 12864
= 1 12861
spec 6124 3791 12566
subst 12866 12860 12821 12867 12864
subst 12834 12860 12858 12865 12868
subst 12834 12858 12836 12859 12869
subst 12834 12836 12444 12857 12870
refl 12822
law 12872
subst 12833 12821 12444 12871 12873
subst 12825 12826 12459 12831 12874
+ 12807 1
* 117 12876
+ 12823 1104
= 12877 12878
spec 11335 12803 11336
spec 12879 5 12880
subst 12820 12822 12459 12875 12881
refl 12817
law 12883
subst 12819 12812 12459 12882 12884
+ 1 12814
= 12815 12886
refl 12813
law 12888
subst 12887 70 822 12561 12889
subst 12816 12817 12465 12885 12890
spec 11335 1 11336
spec 10532 12804 12892
subst 12811 12813 12465 12891 12893
subst 12811 12465 12446 12482 12894
= 12439 1104
= 12438 1
+ 12804 1
+ 12808 5
= 12899 1
+ 12803 13
+ 12807 8
+ 5 12876
= 12902 12903
* 17 6105
+ 12905 8
+ 12905 1
+ 5 12907
= 12906 12908
all 12909
spec 34 12803 2980
spec 12910 1 12911
spec 12904 5 12912
+ 12803 8
+ 12807 18
= 12915 12876
refl 12914
law 12917
subst 12916 8 13 10721 12918
+ 12808 1
+ 12807 25
= 12920 12921
+ 12905 5
+ 12923 1
= 12924 12906
all 12925
spec 23 12803 2980
spec 12926 5 12927
spec 12922 1 12928
subst 12900 12914 12901 12919 12929
subst 12900 12901 12805 12913 12930
= 12438 13
= 12437 1
* 5 12453
* 17 12456
= 12935 1
+ 5 12803
spec 9850 12803 9851
* 5 822
+ 10516 12939
* 17 6117
+ 10519 12941
= 12942 1
+ 5 12939
+ 17 12941
= 12945 25
= 12941 1
* 64 17
spec 11435 17 11436
* 59 17
* 69 117
= 12951 568
refl 12950
law 12953
subst 12952 59 64 12536 12954
= 1 12951
spec 84 17 12541
subst 12956 12950 12939 12957 12954
subst 12947 12950 12948 12955 12958
subst 12947 12948 12803 12949 12959
refl 12944
law 12961
subst 12946 12939 12803 12960 12962
+ 1 12941
= 12942 12964
refl 12940
law 12966
subst 12965 10516 5 6720 12967
subst 12943 12944 12937 12963 12968
spec 10548 822 10549
subst 12936 12940 12937 12969 12970
subst 12936 12937 12804 12938 12971
= 12437 70
refl 1203
law 12974
subst 12973 1202 12453 12679 12975
subst 12933 12934 12804 12972 12976
refl 1204
law 12978
subst 12932 1203 12804 12977 12979
subst 12897 12898 12805 12931 12980
refl 1205
law 12982
subst 12896 1204 12805 12981 12983
subst 12802 12806 12446 12895 12984
refl 1206
law 12986
subst 12801 1205 12446 12985 12987
subst 12441 12783 12720 12800 12988
subst 12441 12720 12447 12782 12989
subst 12441 12447 1208 12719 12990
gen 12991
gen 12992
gen 12993
mp 1212 12435 12994
intro 12995
* 7859 5
* 8507 1
s 12998
= 12997 12999
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
= 58 245
imp 13007 89
all 13008
spec 9293 198 2980
spec 439 1 2980
mp 439 13010 13011
= 118 132
imp 13013 89
all 13014
imp 13015 89
imp 1332 191
imp 9132 13017
spec 12096 17 12097
spec 13018 117 13019
+ 198 5
= 13021 17
spec 957 5 2980
+ 6 17
= 13024 1
+ 51 13
+ 173 5
= 1 13027
= 13027 1
+ 6997 5
= 13030 1
+ 51 18
= 13032 435
refl 11950
law 13034
subst 13033 8 13 10721 13035
+ 6997 1
+ 51 25
= 13037 13038
spec 12491 5 12492
spec 13039 1 13040
subst 13031 11950 13026 13036 13041
= 13027 13
= 173 1
+ 5 51
spec 9850 51 9851
= 1 7025
= 7025 1
+ 5 0
s 13049
= 7033 198
add0 5
law 13052
refl 13050
law 13054
subst 13051 13049 5 13053 13055
addS 5 0
law 13057
subst 13048 13050 6 13056 13058
refl 13045
law 13060
subst 13047 13045 6 13059 13061
subst 13044 13045 10679 13046 13062
refl 7
law 13064
subst 13043 6 10679 13063 13065
subst 13029 12489 13026 13042 13066
subst 13028 7 13026 13067 13065
+ 435 5
spec 12491 1 12492
spec 12490 5 13070
= 13024 42
= 6 1
+ 1 51
spec 15 1 2980
spec 14 51 13075
= 1 13045
= 13045 1
+ 1 0
s 13079
= 13050 198
add0 1
law 13082
refl 13080
law 13084
subst 13081 13079 1 13083 13085
addS 1 0
law 13087
subst 13078 13080 198 13086 13088
refl 13074
law 13090
subst 13077 13074 198 13089 13091
subst 13073 13074 435 13076 13092
refl 13021
law 13094
subst 13072 198 435 13093 13095
subst 13025 13069 13026 13071 13096
subst 13025 13026 7 13068 13097
subst 13025 7 17 2980 13098
mp 13022 13023 13099
intro 13100
mp 959 13020 13101
mp 13016 13102 2980
mp 923 13012 13103
* 9443 5
s 12358
= 13105 13106
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
* 7859 1
* 7858 7858
* 7858 13115
s 13116
= 13114 13117
imp 13118 89
all 13119
= 435 7858
imp 13121 89
all 13122
imp 13123 89
spec 1156 1180 2980
= 435 251
imp 13126 89
all 13127
imp 13128 89
imp 587 13129
imp 10035 13130
spec 594 173 2980
spec 13131 245 13132
mp 10031 13133 10066
mp 9340 13134 2980
mp 13124 13125 13135
* 246 521
s 13137
* 13138 5
s 12343
= 13139 13140
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
* 243 17
* 243 9442
* 13148 13149
+ 13150 5
* 9443 13151
= 13152 13106
imp 13153 89
all 13154
imp 13155 89
* 266 7858
* 3394 13157
+ 13158 1
spec 13145 13159 2980
* 7859 13159
* 8507 13158
s 13162
= 13161 13163
spec 13154 13158 2980
= 13152 1
* 7859 13158
+ 13167 13114
* 9443 13150
+ 13169 13105
= 13170 1
+ 13167 13117
* 9442 9442
* 9442 13173
s 13174
+ 13169 13175
= 13176 1
* 1285 13158
s 13178
+ 13167 13179
* 8420 13150
s 13181
+ 13169 13182
= 13183 1
+ 7859 1285
* 13185 13158
s 13186
+ 9443 8420
* 13188 13150
s 13189
* 1 13150
s 13191
= 13190 13192
= 1 8536
= 8536 1
+ 266 173
* 13196 382
s 13197
+ 243 266
* 13199 469
s 13200
= 13201 1
+ 7858 1285
s 13203
= 1 13188
+ 9443 1
+ 9442 1
s 13207
= 13206 13208
spec 11 7858 2980
spec 13209 1285 13210
refl 13185
law 13212
subst 13205 13185 13204 13211 13213
= 13201 198
* 13199 1
+ 254 271
= 13216 13217
+ 246 5
* 13219 1
* 246 1
+ 13221 59
= 13220 13222
all 13223
spec 80 266 2980
spec 13224 173 13225
spec 13218 382 13226
refl 13198
law 13228
subst 13215 13197 13203 13227 13229
subst 13202 13204 13185 13214 13230
s 6829
= 8536 13232
+ 266 17
s 13234
= 1 13199
addS 266 17
law 13237
refl 13196
law 13239
subst 13236 13196 13235 13238 13240
= 246 198
+ 243 117
= 1 13243
refl 13234
law 13245
subst 13244 13234 132 2980 13246
refl 243
law 13248
subst 13242 132 13234 13247 13249
subst 10690 13235 13196 13241 13250
refl 8507
law 13252
subst 13233 243 13196 13251 13253
subst 13195 13198 13185 13231 13254
subst 13194 8507 13185 13255 13253
refl 13187
law 13257
subst 13193 13185 8507 13256 13258
+ 13167 13178
s 13260
+ 13169 13181
s 13262
= 13263 198
= 1 13189
* 13188 1
* 9443 1
* 8420 1
+ 13267 13268
= 13266 13269
+ 13138 5
* 13271 1
* 13138 1
+ 13273 59
= 13272 13274
all 13275
spec 80 7859 2980
spec 13276 1285 13277
spec 13270 13158 13278
refl 13186
law 13280
subst 13265 13186 13260 13279 13281
refl 13261
law 13283
subst 13264 13260 13186 13282 13284
addS 13167 13178
law 13286
subst 13184 13261 13187 13285 13287
subst 13184 13187 13163 13259 13288
+ 13169 198
= 13176 13290
= 1 13181
= 13181 1
* 173 3394
* 382 13157
* 13294 13295
* 469 13149
* 1 13297
= 13298 13174
* 266 13148
= 1 13300
= 13300 1
* 173 5
* 266 13303
* 266 17
* 243 13305
= 13306 254
refl 13304
law 13308
subst 13307 13303 382 2980 13309
+ 12807 6117
+ 3791 13311
+ 5 13312
= 1 13306
= 13306 1
+ 5 3791
* 6999 13316
* 7055 11127
= 13318 1
+ 13316 13311
+ 11127 1
+ 17 12508
= 13321 13322
spec 10422 3791 10423
spec 13323 13311 13324
* 51 13316
* 117 13316
+ 13326 13327
* 51 11127
* 132 11127
+ 13329 13330
= 13331 1
+ 13316 13327
+ 11127 13330
= 13334 13321
= 13330 1
+ 6117 12807
+ 1 6096
= 12476 13338
spec 15 6117 2980
spec 13339 12807 13340
* 117 3791
+ 153 13342
* 132 3328
+ 151 13344
= 13345 1
+ 6117 13342
+ 6096 13344
= 13348 12476
= 13344 1
* 5 924
* 17 886
= 13352 70
refl 13351
law 13354
subst 13353 924 3328 11522 13355
* 6117 17
spec 6121 17 6127
* 153 17
* 151 117
= 13360 568
refl 13359
law 13362
subst 13361 153 6117 6133 13363
= 1 13360
spec 6139 17 6146
subst 13365 13359 13342 13366 13363
subst 13350 13359 13357 13364 13367
subst 13350 13357 13351 13358 13368
subst 13350 13351 12807 13356 13369
refl 13347
law 13371
subst 13349 13342 12807 13370 13372
+ 1 13344
= 13345 13374
refl 13343
law 13376
subst 13375 153 6117 6133 13377
subst 13346 13347 13337 13373 13378
* 132 25
+ 151 721
= 13380 13381
* 245 8
+ 6140 835
= 13383 13384
all 13385
spec 74 117 2980
spec 13386 5 13387
spec 13382 3791 13388
subst 13336 13343 13337 13379 13389
subst 13336 13337 13311 13341 13390
refl 13333
law 13392
subst 13335 13327 13311 13391 13393
+ 1 13330
= 13331 13395
= 13329 1
* 51 3791
+ 363 13398
+ 3330 11894
= 13400 1
+ 5 13398
+ 17 11894
= 13403 25
spec 56 3791 2980
refl 13402
law 13406
subst 13404 13398 3791 13405 13407
+ 1 11894
= 13400 13409
refl 13399
law 13411
subst 13410 363 5 11908 13412
subst 13401 13402 13316 13408 13413
spec 11915 3791 11921
subst 13397 13399 13316 13414 13415
refl 13328
law 13417
subst 13396 13326 13316 13416 13418
subst 13332 13333 13320 13394 13419
spec 12015 13316 12016
subst 13319 13328 13320 13420 13421
subst 13319 13320 13313 13325 13422
* 6999 13303
* 7055 13305
= 13425 12013
= 13305 1
* 6997 5
* 6999 17
= 13429 1
+ 363 69
+ 3330 924
= 13432 1
+ 5 69
+ 17 924
= 13435 25
refl 13434
law 13437
subst 13436 69 3791 3794 13438
= 13432 12832
refl 13431
law 13441
subst 13440 363 5 11908 13442
subst 13433 13434 13316 13439 13443
= 11995 11998
spec 10683 17 10684
spec 13445 5 13446
subst 13430 13431 13316 13444 13447
= 13305 822
refl 13303
law 13450
subst 13449 173 6997 7045 13451
subst 13427 13428 13316 13448 13452
refl 13424
law 13454
subst 13426 13303 13316 13453 13455
* 1 13305
= 13306 13457
subst 13458 266 6999 11496 13309
subst 13315 13424 13317 13456 13459
subst 13315 13317 13313 13423 13460
subst 13314 13304 13313 13461 13309
+ 5 6117
* 6997 13463
+ 17 6096
* 6999 13465
= 13466 1
+ 3791 12807
+ 13463 13468
+ 3328 12905
+ 13465 13470
= 13471 1
+ 6117 13468
+ 5 13473
+ 6096 13470
+ 17 13475
= 13476 25
= 13475 1
+ 3791 13337
+ 6096 12905
+ 3328 13480
= 13481 12508
refl 13479
law 13483
subst 13482 13337 13311 13341 13484
+ 6096 12508
+ 3328 12476
= 13486 13487
+ 1434 8
+ 1434 1
+ 5 13490
= 13489 13491
all 13492
spec 34 6117 2980
spec 13493 3791 13494
spec 13488 12807 13495
subst 13478 13479 13312 13485 13496
refl 13474
law 13498
subst 13477 13473 13312 13497 13499
+ 13465 1
+ 17 12476
= 13501 13502
spec 10422 6117 10423
spec 13503 13468 13504
subst 13472 13474 13313 13500 13505
* 51 13463
* 17 13463
+ 13507 13508
* 51 13465
* 117 13465
+ 13510 13511
= 13512 1
+ 13463 13508
+ 13465 13511
= 13515 13501
= 13511 1
+ 69 12941
* 117 6096
+ 924 13519
= 13520 1
+ 3791 12941
+ 3328 13519
= 13523 12508
= 13519 1
* 3791 117
spec 12575 117 12576
* 924 132
= 13528 5173
refl 12951
law 13530
subst 13529 69 3791 3794 13531
= 1 13528
spec 12849 117 12850
subst 13533 12951 12941 13534 13531
subst 13525 12951 13526 13532 13535
subst 13525 13526 12807 13527 13536
refl 13522
law 13538
subst 13524 12941 12807 13537 13539
+ 1 13519
= 13520 13541
refl 13518
law 13543
subst 13542 69 3791 3794 13544
subst 13521 13522 13468 13540 13545
* 117 25
+ 924 1104
= 13547 13548
spec 11335 5 11336
spec 13549 6117 13550
subst 13517 13518 13468 13546 13551
refl 13514
law 13553
subst 13516 13508 13468 13552 13554
+ 1 13511
= 13512 13556
= 13510 1
+ 363 12611
* 51 6096
+ 3330 13560
= 13561 1
+ 5 12611
+ 17 13560
= 13564 25
spec 56 6117 2980
refl 13563
law 13567
subst 13565 12611 6117 13566 13568
+ 1 13560
= 13561 13570
refl 13559
law 13572
subst 13571 363 5 11908 13573
subst 13562 13563 13463 13569 13574
spec 11915 6117 11921
subst 13558 13559 13463 13575 13576
refl 13509
law 13578
subst 13557 13507 13463 13577 13579
subst 13513 13514 13469 13555 13580
spec 13445 13463 13446
subst 13467 13509 13469 13581 13582
subst 13467 13469 13313 13506 13583
* 6997 3394
* 6999 13148
= 13586 11995
= 13148 1
* 6999 5
* 7055 17
= 13590 1
+ 363 153
+ 3330 151
= 13593 1
+ 5 153
+ 17 151
= 13596 25
refl 13595
law 13598
subst 13597 153 6117 6133 13599
+ 1 151
= 13593 13601
refl 13592
law 13603
subst 13602 363 5 11908 13604
subst 13594 13595 13463 13600 13605
spec 12015 5 12016
subst 13591 13592 13463 13606 13607
= 13148 822
refl 3394
law 13610
subst 13609 266 6999 11496 13611
subst 13588 13589 13463 13608 13612
refl 13585
law 13614
subst 13587 3394 13463 13613 13615
* 1 13148
= 13300 13617
refl 13294
law 13619
subst 13618 173 6997 7045 13620
subst 13302 13585 13464 13616 13621
subst 13302 13464 13313 13584 13622
subst 13302 13313 13304 13462 13623
subst 13302 13304 7858 13310 13624
subst 13301 13294 7858 13625 13620
* 9442 1
= 13627 13174
= 1 13297
= 13297 1
* 382 266
* 13631 7858
* 469 243
* 13633 9442
* 1 9442
= 13634 13635
= 2030 6829
spec 66 382 2980
spec 13637 266 13638
refl 13632
law 13640
subst 13636 13631 7858 13639 13641
= 1 13634
* 13633 1
* 469 254
= 13644 13645
* 521 5
* 13647 1
* 521 59
= 13648 13649
all 13650
spec 86 382 2980
spec 13651 266 13652
spec 13646 7858 13653
subst 13643 13632 13295 13654 13641
subst 13630 13632 13115 13642 13655
refl 13295
law 13657
subst 13629 13295 13115 13656 13658
refl 13116
law 13660
subst 13628 13115 13295 13659 13661
subst 13299 7858 13294 13626 13662
* 13148 1
* 8420 13664
* 13300 2030
= 13665 13666
* 8466 59
* 251 2157
= 13668 13669
all 13670
* 246 17
* 13672 59
* 541 70
= 13673 13674
all 13675
all 13676
spec 1163 173 2980
spec 13677 382 13678
spec 13671 3394 13679
spec 13667 13157 13680
subst 13293 13296 13116 13663 13681
refl 13178
law 13683
subst 13292 13178 13116 13682 13684
refl 13172
law 13686
subst 13291 13116 13178 13685 13687
subst 13177 13180 13163 13289 13688
+ 13169 1
= 13170 13690
refl 13168
law 13692
subst 13691 13114 13117 2980 13693
subst 13171 13172 13163 13689 13694
+ 13150 1
* 9443 13696
+ 13169 13267
= 13697 13698
* 13138 8
+ 13139 13273
= 13700 13701
all 13702
spec 74 7859 2980
spec 13703 13158 13704
spec 13699 1 13705
subst 13166 13168 13163 13695 13706
mp 13164 13165 13707
intro 13708
mp 13156 13160 13709
intro 13710
mp 13147 2980 13711
intro 13712
gen 13713
mp 13120 13136 13714
intro 13715
dne 13716
mp 13113 2980 13717
intro 13718
gen 13719
mp 13009 13104 13720
intro 13721
dne 13722
mp 13006 2980 13723
intro 13724
gen 13725
mp 238 2980 13726
intro 13727
dne 13728
intro 13729
intro 13730
intro 13731
intro 13732
gen 13733
gen 13734
gen 13735
gen 13736
mp 1201 12996 13737
intro 13738
* 886 69
= 13740 1
* 117 83
* 117 69
* 132 13743
= 13744 1
* 117 11434
* 151 153
= 1 13747
spec 6139 70 6146
refl 1159
law 13750
subst 13748 1159 13746 13749 13751
= 13744 721
= 13743 1
* 17 153
= 1 13755
= 13755 1
= 13755 70
refl 11434
law 13759
subst 13758 70 822 12561 13760
subst 13757 12939 12803 12960 13761
subst 13756 11434 12803 13762 13760
* 17 64
= 13342 1
* 1 69
= 13351 59
refl 13766
law 13768
subst 13767 69 3791 3794 13769
* 822 5
spec 12555 5 12556
* 70 5
= 13359 822
refl 13773
law 13775
subst 13774 70 822 12561 13776
= 1 13359
spec 6124 5 12566
subst 13778 13773 13764 13779 13776
subst 13765 13773 13771 13777 13780
subst 13765 13771 13766 13772 13781
subst 13765 13766 12803 13770 13782
= 13743 1104
refl 83
law 13785
subst 13784 59 64 12536 13786
subst 13754 13764 12803 13783 13787
subst 13754 12803 11434 13763 13788
refl 13742
law 13790
subst 13753 83 11434 13789 13791
subst 13745 13746 1159 13752 13792
spec 11830 59 11831
subst 13741 13742 1159 13793 13794
gen 13795
gen 13796
gen 13797
gen 13798
mp 1164 13739 13799
intro 13800
spec 880 1 2980
mp 587 13802 2980
* 173 1
* 17 12442
s 13805
= 13804 13806
imp 13807 89
all 13808
imp 13809 89
s 59
* 6 13811
= 13812 1151
spec 13808 13811 2980
s 64
* 198 13815
* 1 1
* 1 13817
s 13818
= 13816 13819
subst 1809 5 198 2980 3309
* 6 5
s 13822
* 8098 13823
= 13824 1
+ 13817 13818
+ 13817 13826
+ 13817 13827
+ 1 13828
+ 1 13829
+ 1 13830
+ 51 13831
+ 51 13832
* 198 198
* 198 13834
s 13835
* 6 6
* 6 13837
s 13838
= 1 13839
= 13839 1
+ 13832 51
+ 1149 1150
+ 1149 13843
+ 1149 13844
+ 5 13845
+ 5 13846
+ 5 13847
+ 51 13848
+ 13849 51
= 13850 1
+ 13831 51
+ 51 13852
+ 13848 51
+ 51 13854
= 13855 435
= 13854 1
+ 51 13830
+ 1 13858
spec 11951 13830 11953
+ 13830 51
+ 1 13861
+ 13847 51
+ 5 13863
= 13864 8
= 13863 1
+ 51 13829
+ 1 13867
spec 11951 13829 11953
+ 13829 51
+ 1 13870
+ 13846 51
+ 5 13872
= 13873 8
= 13872 1
+ 51 13828
+ 1 13876
spec 11951 13828 11953
+ 13828 51
+ 1 13879
+ 13845 51
+ 5 13881
= 13882 8
= 13881 1
+ 51 13827
+ 13817 13885
+ 1149 435
+ 1149 1
+ 51 13888
= 13887 13889
+ 12442 8
+ 12442 1
+ 5 13892
= 13891 13893
all 13894
spec 34 13817 2980
spec 13895 51 13896
spec 13890 13827 13897
+ 13827 51
+ 13817 13899
+ 13844 51
+ 1149 13901
= 13902 13888
= 13901 1
+ 51 13826
+ 13817 13905
spec 13890 13826 13897
+ 13826 51
+ 13817 13908
+ 13843 51
+ 1149 13910
= 13911 13888
= 13910 1
+ 51 13818
+ 13817 13914
spec 13890 13818 13897
+ 13818 51
+ 13817 13917
+ 1150 51
+ 1149 13919
= 13920 13888
+ 1150 1
+ 1 1150
= 13922 13923
spec 15 13818 2980
spec 13924 51 13925
refl 13918
law 13927
subst 13921 13917 13914 13926 13928
+ 13843 1
+ 1149 13922
= 13930 13931
+ 12442 5
+ 13933 1
= 13934 13891
all 13935
spec 23 13817 2980
spec 13936 13818 13937
spec 13932 51 13938
subst 13913 13918 13915 13929 13939
subst 13913 13915 13905 13916 13940
refl 13909
law 13942
subst 13912 13908 13905 13941 13943
+ 13844 1
+ 1149 13930
= 13945 13946
spec 13936 13826 13937
spec 13947 51 13948
subst 13904 13909 13906 13944 13949
subst 13904 13906 13885 13907 13950
refl 13900
law 13952
subst 13903 13899 13885 13951 13953
+ 13845 1
+ 1149 13945
= 13955 13956
spec 13936 13827 13937
spec 13957 51 13958
subst 13884 13900 13886 13954 13959
subst 13884 13886 13876 13898 13960
refl 13880
law 13962
subst 13883 13879 13876 13961 13963
+ 13846 1
+ 5 13955
= 13965 13966
spec 22 13828 10464
spec 13967 51 13968
subst 13875 13880 13877 13964 13969
subst 13875 13877 13867 13878 13970
refl 13871
law 13972
subst 13874 13870 13867 13971 13973
+ 13847 1
+ 5 13965
= 13975 13976
spec 22 13829 10464
spec 13977 51 13978
subst 13866 13871 13868 13974 13979
subst 13866 13868 13858 13869 13980
refl 13862
law 13982
subst 13865 13861 13858 13981 13983
+ 13848 1
+ 5 13975
= 13985 13986
spec 22 13830 10464
spec 13987 51 13988
subst 13857 13862 13859 13984 13989
subst 13857 13859 13832 13860 13990
refl 13853
law 13992
subst 13856 13852 13832 13991 13993
+ 13849 1
+ 51 13985
= 13995 13996
spec 12491 13831 12492
spec 13997 51 13998
subst 13851 13853 13833 13994 13999
s 13832
= 1 13850
+ 13832 0
s 14003
+ 13849 0
s 14005
= 14006 198
add0 13832
law 14008
refl 14004
law 14010
subst 14007 14003 13832 14009 14011
addS 13832 0
law 14013
subst 13851 14004 14001 14012 14014
refl 13842
law 14016
subst 14002 13842 14001 14015 14017
= 13839 198
= 13838 1
+ 1 13817
+ 1 14021
+ 51 14022
* 435 14023
+ 5 1149
+ 5 14025
+ 51 14026
* 10679 14027
= 14028 1
+ 1 13827
+ 14023 14030
+ 5 13844
+ 14027 14032
= 14033 1
+ 14022 14030
+ 51 14035
+ 14026 14032
+ 51 14037
= 14038 435
= 14037 1
+ 14021 14030
+ 1 14041
+ 14025 14032
+ 5 14043
= 14044 8
= 14043 1
+ 13817 14030
+ 1 14047
+ 1149 14032
+ 5 14049
= 14050 8
+ 1149 8
+ 5 13888
= 14052 14053
spec 13895 1 13896
spec 14054 13827 14055
refl 14048
law 14057
subst 14051 14047 13829 14056 14058
+ 14025 1
= 14060 14053
spec 22 13817 10464
spec 14061 14030 14062
subst 14046 14048 13830 14059 14063
refl 14042
law 14065
subst 14045 14041 13830 14064 14066
+ 14026 1
+ 5 14060
= 14068 14069
spec 22 14021 10464
spec 14070 14030 14071
subst 14040 14042 13831 14067 14072
refl 14036
law 14074
subst 14039 14035 13831 14073 14075
+ 14027 1
+ 51 14068
= 14077 14078
spec 12491 14022 12492
spec 14079 14030 14080
subst 14034 14036 13832 14076 14081
* 51 14023
* 1 14023
+ 14083 14084
* 51 14027
* 5 14027
+ 14086 14087
= 14088 1
+ 14023 14084
+ 14027 14087
= 14091 14077
= 14087 1
* 1 14022
+ 52 14094
* 5 14026
+ 10516 14096
= 14097 1
+ 1 14094
+ 5 14096
= 14100 8
= 14096 1
* 1 14021
+ 13817 14103
* 5 14025
+ 1149 14105
= 14106 13888
* 5 8
+ 1149 59
= 14108 14109
spec 73 1 10569
spec 14110 13817 14111
refl 14104
law 14113
subst 14107 14103 13826 14112 14114
spec 14110 14021 14111
subst 14102 14104 13827 14115 14116
refl 14099
law 14118
subst 14101 14094 13827 14117 14119
+ 1 14096
= 14097 14121
refl 14095
law 14123
subst 14122 52 1 4273 14124
subst 14098 14099 14030 14120 14125
spec 10583 14022 10584
subst 14093 14095 14030 14126 14127
refl 14090
law 14129
subst 14092 14084 14030 14128 14130
+ 1 14087
= 14088 14132
= 14086 1
* 51 14022
+ 12608 14135
* 51 14026
+ 12608 14137
= 14138 1
+ 51 14135
+ 51 14137
= 14141 435
= 14137 1
* 51 14021
+ 55 14144
* 51 14025
+ 363 14146
= 14147 1
+ 1 14144
+ 5 14146
= 14150 8
= 14146 1
* 51 13817
+ 55 14153
* 51 1149
+ 363 14155
= 14156 1
+ 1 14153
+ 5 14155
= 14159 8
spec 56 13817 2980
refl 14158
law 14162
subst 14160 14153 13817 14161 14163
+ 1 14155
= 14156 14165
refl 14154
law 14167
subst 14166 55 1 11054 14168
subst 14157 14158 14021 14164 14169
spec 11919 1 11920
spec 11918 13817 14171
subst 14152 14154 14021 14170 14172
refl 14149
law 14174
subst 14151 14144 14021 14173 14175
+ 1 14146
= 14147 14177
refl 14145
law 14179
subst 14178 55 1 11054 14180
subst 14148 14149 14022 14176 14181
spec 11918 14021 14171
subst 14143 14145 14022 14182 14183
refl 14140
law 14185
subst 14142 14135 14022 14184 14186
+ 1 14137
= 14138 14188
refl 14136
law 14190
subst 14189 12608 51 12623 14191
subst 14139 14140 14023 14187 14192
spec 12630 14022 12631
subst 14134 14136 14023 14193 14194
refl 14085
law 14196
subst 14133 14083 14023 14195 14197
subst 14089 14090 14031 14131 14198
spec 10683 1 10684
spec 10682 14023 14200
subst 14029 14085 14031 14199 14201
subst 14029 14031 13832 14082 14202
* 435 13834
* 10679 13837
= 14205 10680
= 13837 1
* 435 435
* 10679 10679
= 14209 1
+ 435 14021
spec 12490 14021 13070
* 1 435
+ 12628 14213
* 51 10679
* 5 10679
+ 14215 14216
= 14217 1
+ 435 14213
+ 10679 14216
= 14220 12489
= 14216 1
+ 52 13817
+ 10516 1149
+ 1 1149
= 14224 14225
refl 14223
law 14227
subst 14226 52 1 4273 14228
spec 10583 1 10584
subst 14222 14223 14021 14229 14230
refl 14219
law 14232
subst 14221 14213 14021 14231 14233
+ 1 14216
= 14217 14235
= 14215 1
+ 12608 363
= 14238 1
+ 51 55
+ 51 363
= 14241 435
refl 14240
law 14243
subst 14242 55 1 11054 14244
+ 1 363
= 14238 14246
refl 12629
law 14248
subst 14247 12608 51 12623 14249
subst 14239 14240 435 14245 14250
spec 12630 1 12631
subst 14237 12629 435 14251 14252
refl 14214
law 14254
subst 14236 12628 435 14253 14255
subst 14218 14219 14211 14234 14256
spec 10682 435 14200
subst 14210 14214 14211 14257 14258
subst 14210 14211 14023 14212 14259
* 435 198
* 10679 6
= 14262 10680
refl 14261
law 14264
subst 14263 198 435 13093 14265
* 1 6
= 13837 14267
refl 13834
law 14269
subst 14268 198 435 13093 14270
subst 14207 14261 14208 14266 14271
subst 14207 14208 14023 14260 14272
refl 14204
law 14274
subst 14206 13834 14023 14273 14275
* 1 13837
= 13838 14277
refl 13835
law 14279
subst 14278 198 435 13093 14280
subst 14020 14204 14024 14276 14281
subst 14020 14024 13832 14203 14282
refl 13836
law 14284
subst 14019 13835 13832 14283 14285
subst 13841 14001 13842 14018 14286
subst 13841 13842 13833 14000 14287
subst 13840 13836 13833 14288 14285
+ 51 435
+ 51 14021
* 14290 14291
+ 51 10679
+ 51 14025
* 14293 14294
= 14295 1
+ 1 14030
+ 51 14297
+ 14291 14298
+ 5 14032
+ 51 14300
+ 14294 14301
= 14302 1
+ 14021 14298
+ 51 14304
+ 14025 14301
+ 51 14306
= 14307 435
= 14306 1
+ 13817 14298
+ 1 14310
+ 1149 14301
+ 5 14312
= 14313 8
= 14312 1
+ 13817 14297
+ 51 14316
+ 1149 14300
+ 51 14318
= 14319 435
= 14318 1
spec 14054 14030 14055
subst 14321 14048 13830 14059 14322
refl 14317
law 14324
subst 14320 14316 13830 14323 14325
spec 13890 14297 13897
subst 14315 14317 13858 14326 14327
refl 14311
law 14329
subst 14314 14310 13858 14328 14330
spec 14061 14298 14062
subst 14309 14311 13859 14331 14332
subst 14309 13859 13832 13860 14333
refl 14305
law 14335
subst 14308 14304 13832 14334 14336
+ 14294 1
+ 51 14060
= 14338 14339
spec 12491 14021 12492
spec 14340 14298 14341
subst 14303 14305 13833 14337 14342
* 51 14291
* 435 14291
+ 14344 14345
* 51 14294
* 10679 14294
+ 14347 14348
= 14349 1
+ 14291 14345
+ 14294 14348
= 14352 14338
= 14348 1
+ 1 13826
+ 14291 14355
+ 5 13843
+ 14294 14357
= 14358 1
+ 14021 14355
+ 51 14360
+ 14025 14357
+ 51 14362
= 14363 435
= 14362 1
+ 13817 14355
+ 1 14366
+ 1149 14357
+ 5 14368
= 14369 8
spec 14054 13826 14055
refl 14367
law 14372
subst 14370 14366 14030 14371 14373
spec 14061 14355 14062
subst 14365 14367 14297 14374 14375
refl 14361
law 14377
subst 14364 14360 14297 14376 14378
spec 14340 14355 14341
subst 14359 14361 14298 14379 14380
* 1 14291
+ 14344 14382
* 5 14294
+ 14347 14384
= 14385 1
+ 14291 14382
+ 14294 14384
= 14388 14338
= 14384 1
+ 52 14103
+ 10516 14105
= 14392 1
+ 1 14103
+ 5 14105
= 14395 8
refl 14394
law 14397
subst 14396 14103 13826 14112 14398
+ 1 14105
= 14392 14400
refl 14391
law 14402
subst 14401 52 1 4273 14403
subst 14393 14394 14355 14399 14404
spec 10583 14021 10584
subst 14390 14391 14355 14405 14406
refl 14387
law 14408
subst 14389 14382 14355 14407 14409
+ 1 14384
= 14385 14411
= 14347 1
+ 12608 14144
+ 12608 14146
= 14415 1
+ 51 14144
+ 51 14146
= 14418 435
refl 14417
law 14420
subst 14419 14144 14021 14173 14421
= 14415 14177
refl 14414
law 14424
subst 14423 12608 51 12623 14425
subst 14416 14417 14291 14422 14426
spec 12630 14021 12631
subst 14413 14414 14291 14427 14428
refl 14383
law 14430
subst 14412 14344 14291 14429 14431
subst 14386 14387 14356 14410 14432
spec 10682 14291 14200
subst 14354 14383 14356 14433 14434
subst 14354 14356 14298 14381 14435
refl 14351
law 14437
subst 14353 14345 14298 14436 14438
+ 1 14348
= 14349 14440
refl 14346
law 14442
subst 14441 14344 14291 14429 14443
subst 14350 14351 14299 14439 14444
* 14293 1
+ 55 10680
= 14446 14447
spec 10683 435 10684
spec 14448 14291 14449
subst 14296 14346 14299 14445 14450
subst 14296 14299 13833 14343 14451
* 198 1
s 14453
* 14290 14454
* 14293 13823
= 14456 14446
= 13823 1
+ 14021 51
+ 14025 51
= 14460 1
+ 51 13817
+ 1 14462
spec 11951 13817 11953
+ 13817 51
+ 1 14465
+ 1149 51
+ 5 14467
= 14468 8
= 13888 14225
spec 15 13817 2980
spec 14470 51 14471
refl 14466
law 14473
subst 14469 14465 14462 14472 14474
spec 14061 51 14062
subst 14461 14466 14463 14475 14476
subst 14461 14463 14291 14464 14477
s 14021
= 1 14460
+ 14021 0
s 14481
+ 14025 0
s 14483
= 14484 198
add0 14021
law 14486
refl 14482
law 14488
subst 14485 14481 14021 14487 14489
addS 14021 0
law 14491
subst 14461 14482 14479 14490 14492
refl 14459
law 14494
subst 14480 14459 14479 14493 14495
= 13823 198
= 13822 1
* 435 1
* 10679 5
= 14500 1
+ 55 13817
+ 363 1149
= 14503 14225
refl 14502
law 14505
subst 14504 55 1 11054 14506
spec 10682 1 14200
subst 14501 14502 14021 14507 14508
= 13822 64
refl 14453
law 14511
subst 14510 198 435 13093 14512
subst 14498 14499 14021 14509 14513
refl 14454
law 14515
subst 14497 14453 14021 14514 14516
subst 14458 14479 14459 14496 14517
subst 14458 14459 14291 14478 14518
refl 14455
law 14520
subst 14457 14454 14291 14519 14521
* 1 13823
= 13824 14523
s 198
= 8098 1
+ 435 51
+ 10679 51
= 14528 1
+ 51 13074
+ 51 13045
= 14531 435
refl 14530
law 14533
subst 14532 13074 435 13076 14534
spec 12490 51 13070
subst 14529 14530 14290 14535 14536
s 435
= 1 14528
+ 435 0
s 14540
+ 10679 0
s 14542
= 14543 198
add0 435
law 14545
refl 14541
law 14547
subst 14544 14540 435 14546 14548
addS 435 0
law 14550
subst 14529 14541 14538 14549 14551
refl 14527
law 14553
subst 14539 14527 14538 14552 14554
= 8098 198
refl 14525
law 14557
subst 14556 198 435 13093 14558
subst 14526 14538 14527 14555 14559
subst 14526 14527 14290 14537 14560
* 14525 14454
refl 14562
law 14563
subst 14524 14525 14290 14561 14564
subst 13825 14455 14292 14522 14565
subst 13825 14292 13833 14452 14566
subst 13825 13833 13836 14289 14567
subst 13820 198 5 13821 14568
mp 13813 13814 14569
intro 14570
mp 13810 2980 14571
intro 14572
gen 14573
mp 201 13803 14574
intro 14575
dne 14576
intro 14577
gen 14578
mp 1157 13801 14579
intro 14580
= 8 266
imp 14582 89
all 14583
imp 14584 89
imp 14585 1134
imp 587 14586
all 14587
imp 14588 1138
imp 14589 89
imp 14590 89
imp 587 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 1146 14596
all 14597
imp 221 89
all 14599
imp 14600 89
imp 14601 1134
imp 587 14602
all 14603
imp 14604 205
imp 14605 89
imp 14606 89
imp 587 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
ind 1146
= 59 173
imp 14614 89
all 14615
imp 14616 89
imp 14601 14617
imp 587 14618
all 14619
imp 107 89
imp 14620 14621
imp 14622 89
imp 14623 89
imp 439 14624
imp 14625 89
spec 14610 198 2980
mp 439 2980 13011
= 435 0
imp 14629 89
all 14630
imp 14631 89
spec 186 0 2980
spec 4245 1 4246
spec 4244 0 14634
mp 587 14635 2980
mp 14601 14636 2980
mp 14632 14633 14637
intro 14638
dne 14639
intro 14640
intro 14641
gen 14642
mp 14620 2980 14643
mp 107 14644 9817
intro 14645
mp 14623 14628 14646
intro 14647
mp 14626 14627 14648
intro 14649
mp 14612 14613 14650
= 8 243
imp 14652 89
all 14653
imp 14654 89
imp 14655 1134
imp 587 14656
all 14657
imp 1332 89
imp 14658 14659
imp 14660 89
imp 14661 89
imp 587 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
* 5 173
= 435 14668
imp 14669 89
all 14670
imp 14671 89
* 17 266
= 59 14673
imp 14674 89
all 14675
imp 14676 89
imp 14585 14677
imp 587 14678
all 14679
= 118 14668
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14680 14685
imp 14686 89
imp 14687 89
imp 14672 14688
imp 14689 89
spec 14665 14267 2980
= 435 173
imp 14692 89
all 14693
imp 14694 89
spec 594 1 2980
spec 593 6 14696
mp 587 14697 2980
spec 439 5 2980
mp 14695 14698 14699
mp 14672 2980 14700
= 1 173
imp 14702 89
= 70 117
imp 14704 89
all 14705
imp 14706 89
= 70 153
imp 14708 89
all 14709
imp 14710 89
imp 14707 14711
spec 1115 1 2980
spec 1114 5 14713
spec 14712 173 14714
imp 1172 1216
imp 587 14716
spec 14717 1 2980
mp 587 14718 2980
spec 1117 17 12324
spec 214 173 12322
mp 14585 14721 2980
mp 14703 14722 2980
mp 283 14720 14723
mp 1130 14719 14724
mp 1134 14715 14725
mp 14677 2980 14726
intro 14727
= 64 14668
spec 14675 5 2980
= 822 14673
subst 4257 1 173 2980 4259
* 1 266
= 271 14733
spec 66 173 2980
spec 14734 5 14735
subst 14731 173 1 14732 14736
mp 14729 14730 14737
intro 14738
mp 14677 2980 14739
intro 14740
mp 14703 14728 14741
intro 14742
dne 14743
intro 14744
intro 14745
gen 14746
mp 14680 2980 14747
= 8 14668
imp 14749 89
all 14750
imp 14751 89
spec 4415 1 4416
spec 9980 14267 14753
mp 126 14754 2980
spec 1125 1 2980
spec 1124 6 14756
mp 14695 14757 14699
mp 14752 14755 14758
mp 14684 14748 14759
intro 14760
mp 14687 14701 14761
intro 14762
mp 14690 14691 14763
intro 14764
intro 14765
mp 126 2980 2980
intro 14767
intro 14768
mp 1139 2980 14769
intro 14770
dne 14771
mp 126 14766 14772
intro 14773
mp 1137 2980 2980
intro 14775
intro 14776
mp 1139 2980 14777
intro 14778
dne 14779
mp 1137 14774 14780
intro 14781
mp 1140 2980 2980
intro 14783
intro 14784
mp 1142 2980 14785
intro 14786
dne 14787
mp 1140 14782 14788
intro 14789
mp 1142 2980 9110
intro 14791
dne 14792
mp 587 14790 14793
intro 14794
mp 1143 14795 2980
mp 14667 2980 14796
intro 14797
gen 14798
mp 1145 2980 14799
intro 14800
dne 14801
intro 14802
gen 14803
mp 14598 14651 14804
gen 14805
mp 1148 14581 14806
intro 14807
+ 10519 1
= 14809 69
imp 14810 89
all 14811
imp 14812 89
= 25 10519
imp 14814 89
all 14815
imp 14816 89
= 118 11322
imp 14818 89
all 14819
imp 14820 89
+ 11322 1
= 14822 5
imp 14823 89
all 14824
imp 14825 89
imp 14826 126
imp 14821 14827
spec 9981 10516 9982
spec 14828 59 14829
= 5 10516
imp 903 126
spec 115 5 2980
spec 14832 10516 14833
= 1 10519
refl 10516
law 14836
subst 14835 10516 5 6720 14837
mp 14831 14834 14838
mp 14817 14830 14839
= 14822 153
imp 14841 89
all 14842
imp 14843 89
imp 587 14844
imp 12140 14845
= 152 896
imp 14847 89
all 14848
imp 14849 89
imp 113 14850
imp 10027 14851
all 14852
+ 6152 1
= 14854 153
imp 14855 89
all 14856
imp 14857 89
imp 113 14858
imp 4788 14859
all 14860
all 14861
spec 162 5 2980
spec 14862 5 14863
spec 14853 51 14864
spec 14846 1 14865
mp 9145 14866 9147
mp 587 14867 2980
mp 14813 14840 14868
intro 14869
gen 14870
gen 14871
mp 1126 14808 14872
intro 14873
+ 7025 1
= 14875 13045
imp 14876 89
all 14877
imp 14878 89
= 7080 18
imp 14880 89
all 14881
imp 14882 89
imp 14883 1608
all 14884
spec 171 5 2980
spec 14885 1 14886
spec 169 51 14887
= 174 13045
imp 14889 89
all 14890
imp 14891 89
= 14875 173
imp 14893 89
all 14894
imp 14895 89
+ 7030 1
= 14897 266
imp 14898 89
all 14899
imp 14900 89
= 14897 5
imp 14902 89
all 14903
imp 14904 89
imp 7844 14905
imp 14901 14906
+ 7067 1
= 14908 17
imp 14909 89
all 14910
imp 14911 89
= 14908 5
imp 14913 89
all 14914
imp 14915 89
imp 113 14916
imp 14912 14917
all 14918
spec 130 13045 2980
spec 14919 6 14920
spec 14907 13074 14921
= 13045 6
imp 13048 14905
spec 115 13045 2980
spec 14924 6 14925
refl 6
law 14927
subst 14702 6 10679 13063 14928
subst 13048 10679 6 14929 13046
mp 14923 14926 14930
mp 14896 14922 14931
= 7 13045
imp 14933 89
all 14934
imp 14935 89
= 406 173
imp 14937 89
all 14938
imp 14939 89
imp 191 7844
imp 14940 14941
spec 9208 198 9209
spec 14942 13074 14943
mp 178 14944 2980
= 198 13074
imp 13073 191
spec 115 198 2980
spec 14947 13074 14948
subst 13077 13074 435 13076 13091
subst 13073 435 13074 14950 13093
mp 14946 14949 14951
mp 14936 14945 14952
mp 14892 14932 14953
mp 14879 14888 14954
intro 14955
gen 14956
gen 14957
mp 1119 14874 14958
intro 14959
= 721 924
imp 14961 89
all 14962
imp 14963 89
* 117 64
= 14965 69
spec 14962 64 2980
* 132 3791
= 14968 1
* 1104 5
* 896 17
= 14971 822
refl 14970
law 14973
subst 14972 1104 17 2980 14974
= 1 14971
spec 6947 5 6948
subst 14976 14970 14965 14977 14974
subst 14969 14970 69 14975 14978
mp 14966 14967 14979
intro 14980
mp 14964 2980 14981
intro 14982
gen 14983
mp 1107 2980 14984
intro 14985
dne 14986
intro 14987
gen 14988
gen 14989
gen 14990
mp 1116 14960 14991
intro 14992
= 51 370
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
imp 368 14998
imp 14999 89
= 51 305
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 303 15005
imp 15006 89
s 6112
+ 15008 1
= 15009 388
imp 15010 89
all 15011
imp 15012 89
+ 393 6112
= 51 15014
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 15013 15019
imp 15020 89
imp 15007 15021
imp 381 15022
all 15023
all 15024
imp 15000 89
imp 15025 15026
imp 15027 89
imp 15028 89
imp 15000 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
spec 1100 51 2980
s 12608
= 362 15036
imp 15037 89
all 15038
imp 15039 89
* 1 15036
+ 15041 51
= 51 15042
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
imp 15040 15047
imp 15048 89
* 173 51
s 15050
= 7 15051
imp 15052 89
all 15053
imp 15054 89
* 1 15051
+ 15056 5
= 51 15057
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
imp 15055 15062
imp 15063 89
s 6117
+ 15065 1
* 386 51
s 15067
= 15066 15068
imp 15069 89
all 15070
imp 15071 89
* 1 15068
+ 15073 6117
= 51 15074
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 15072 15079
imp 15080 89
imp 15064 15081
imp 381 15082
all 15083
all 15084
imp 15049 89
imp 15085 15086
imp 15087 89
imp 15088 89
imp 15049 15089
imp 15090 89
spec 15032 51 2980
+ 361 0
= 15093 15036
spec 15038 0 2980
= 15093 1
+ 51 51
= 1 15036
= 15036 1
= 1 15097
= 15097 1
+ 51 0
s 15102
= 15103 198
add0 51
law 15105
refl 15103
law 15107
subst 15104 15102 51 15106 15108
addS 51 0
law 15110
subst 15101 15103 361 15109 15111
refl 15097
law 15113
subst 15100 15097 361 15112 15114
= 15036 198
refl 15036
law 15117
subst 15116 12608 51 12623 15118
subst 15099 361 15097 15115 15119
subst 15098 15036 15097 15120 15118
+ 15097 0
add0 15097
law 15123
= 15093 13079
refl 15093
law 15126
subst 15125 361 15097 15115 15127
subst 15096 15122 15097 15124 15128
subst 15096 15097 15036 15121 15129
mp 15094 15095 15130
intro 15131
mp 15040 2980 15132
* 0 15036
+ 15134 51
= 51 15135
spec 15044 0 2980
= 1 15135
= 15135 1
+ 0 51
spec 3 51 2980
= 15135 13074
= 15134 1
* 0 15097
spec 49 15097 2980
= 15134 48
refl 15134
law 15147
subst 15146 15036 15097 15120 15148
subst 15143 15144 0 15145 15149
refl 15135
law 15151
subst 15142 15134 0 15150 15152
subst 15139 15140 51 15141 15153
subst 15138 15135 51 15154 15152
mp 15136 15137 15155
intro 15156
mp 15046 15133 15157
intro 15158
mp 15049 2980 15159
mp 15085 2980 9221
mp 15049 15161 15159
intro 15162
mp 15088 15160 15163
intro 15164
mp 15091 15092 15165
intro 15166
mp 15034 15035 15167
intro 15168
gen 15169
mp 1103 14993 15170
intro 15171
imp 1699 656
imp 2447 656
imp 5526 2494
imp 15175 89
imp 15176 89
all 15177
imp 15178 89
imp 2504 1786
imp 1743 15180
imp 15181 89
imp 15179 15182
imp 15183 89
imp 15184 89
imp 15174 15185
imp 15186 89
imp 15187 89
imp 15173 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 3960 15193
imp 3962 789
imp 15195 89
imp 15194 15196
imp 15197 89
imp 708 3953
imp 15198 15199
imp 4486 2658
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
imp 2668 2035
imp 2029 15206
imp 15207 89
imp 15205 15208
imp 15209 89
imp 15210 89
imp 3275 15211
imp 15212 89
imp 15213 89
imp 4474 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 1983 15219
imp 2051 743
imp 15221 89
imp 15220 15222
imp 15223 89
imp 4166 1976
imp 15224 15225
all 15226
imp 3694 654
imp 708 3697
imp 15229 89
imp 15230 89
all 15231
imp 15232 89
imp 3703 726
imp 719 15234
imp 15235 89
imp 15233 15236
imp 15237 89
imp 15238 89
imp 15228 15239
imp 15240 89
imp 15241 89
imp 655 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
imp 649 15247
imp 15248 745
imp 15249 89
imp 628 2103
imp 15250 15251
all 15252
all 15253
spec 878 132 2980
spec 15254 117 15255
spec 15227 17 15256
spec 15200 5 15257
mp 1051 15258 2980
mp 776 15259 2980
= 69 245
= 1104 382
= 938 382
imp 15263 89
imp 923 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 919 15269
imp 15270 89
imp 937 15271
imp 15272 89
= 925 382
imp 15274 89
imp 923 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
imp 919 15280
imp 15281 89
imp 915 15282
imp 15283 89
+ 886 1
= 15285 469
imp 15286 89
imp 895 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 1168 15292
imp 15293 89
imp 790 15294
imp 15295 89
= 897 469
imp 15297 89
imp 895 15298
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
imp 1168 15303
imp 15304 89
imp 3609 15305
imp 15306 89
imp 15307 903
imp 15296 15308
= 14854 521
imp 15310 89
imp 10261 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 9291 15316
imp 15317 89
imp 1762 15318
imp 15319 89
imp 656 196
+ 6140 1
= 15322 521
imp 15323 89
imp 10261 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
imp 9291 15329
imp 15330 89
imp 15321 15331
imp 15332 89
imp 15333 109
imp 15320 15334
all 15335
= 925 662
imp 15337 89
imp 923 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
imp 919 15343
imp 15344 89
imp 915 15345
imp 15346 89
= 938 662
imp 15348 89
imp 923 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 919 15354
imp 15355 89
imp 937 15356
imp 15357 89
imp 15358 109
imp 15347 15359
all 15360
all 15361
spec 954 245 2980
spec 15362 17 15363
spec 15336 5 15364
spec 15309 1 15365
mp 15284 15366 2980
+ 70 0
= 15368 245
imp 15369 89
imp 919 15370
imp 15371 89
= 152 469
imp 15373 89
imp 895 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 1168 15379
imp 15380 89
imp 1903 15381
imp 15382 89
imp 15266 15383
imp 15300 15320
all 15385
imp 3724 15347
all 15387
all 15388
spec 968 245 2980
spec 15389 17 15390
spec 15386 1 15391
spec 15384 0 15392
imp 1988 982
imp 2624 982
imp 3060 2658
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 15400 15208
imp 15401 89
imp 15402 89
imp 15395 15403
imp 15404 89
imp 15405 89
imp 15394 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
imp 1983 15411
imp 2051 656
imp 15413 89
imp 15412 15414
imp 15415 89
imp 1018 587
imp 15416 15417
imp 5390 3697
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
imp 3703 2162
imp 2156 15424
imp 15425 89
imp 15423 15426
imp 15427 89
imp 15428 89
imp 15228 15429
imp 15430 89
imp 15431 89
imp 5376 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 2110 15437
imp 2178 743
imp 15439 89
imp 15438 15440
imp 15441 89
imp 5510 587
imp 15442 15443
all 15444
imp 3737 654
imp 708 3740
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
imp 3746 726
imp 719 15452
imp 15453 89
imp 15451 15454
imp 15455 89
imp 15456 89
imp 15446 15457
imp 15458 89
imp 15459 89
imp 655 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 649 15465
imp 15466 745
imp 15467 89
imp 15468 629
all 15469
all 15470
spec 751 245 2980
spec 15471 132 15472
spec 15445 117 15473
spec 15418 17 15474
mp 15198 15475 2980
mp 3830 15476 2980
mp 919 2980 15477
+ 153 0
= 15479 1
subst 4455 70 822 12561 4452
= 15479 13079
refl 15368
law 15483
subst 15482 70 822 12561 15484
subst 15480 12658 822 12664 15485
subst 15480 822 70 15481 15486
subst 15480 70 245 2980 15487
mp 15369 15478 15488
intro 15489
mp 15372 15393 15490
mp 15273 15367 15491
subst 1809 5 1 15492 3309
subst 15262 1 5 15493 2980
mp 15261 2980 15494
intro 15495
gen 15496
mp 5941 15260 15497
intro 15498
dne 15499
intro 15500
intro 15501
intro 15502
gen 15503
gen 15504
gen 15505
gen 15506
gen 15507
mp 1071 15172 15508
intro 15509
= 0 17
spec 3160 17 3161
imp 191 587
imp 14695 15513
spec 4245 198 4246
spec 15514 17 15515
imp 102 439
spec 180 0 2980
spec 15517 1 15518
mp 102 15519 4430
mp 439 15516 15520
mp 959 2980 2980
intro 15522
intro 15523
mp 963 2980 15524
intro 15525
dne 15526
mp 959 15521 15527
mp 919 15512 15528
subst 643 17 0 2980 3537
mp 15511 15529 15530
intro 15531
dne 15532
intro 15533
mp 915 2980 15534
spec 930 1 2980
mp 964 15536 2980
intro 15537
intro 15538
mp 933 15535 15539
intro 15540
intro 15541
gen 15542
gen 15543
gen 15544
gen 15545
mp 969 15510 15546
intro 15547
mp 933 2980 2980
intro 15549
intro 15550
mp 935 2980 15551
intro 15552
dne 15553
imp 15511 89
= 2 117
imp 15556 89
all 15557
imp 15558 89
spec 4427 17 4428
spec 102 17 2980
mp 15559 15560 15561
subst 196 0 17 2980 4433
mp 654 2980 15563
intro 15564
mp 15555 15562 15565
mp 919 15554 15566
= 152 245
imp 15568 89
imp 895 15569
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
imp 1168 15574
imp 15575 89
imp 1903 15576
mp 15575 2980 2980
intro 15578
intro 15579
mp 15577 2980 15580
intro 15581
dne 15582
= 0 117
imp 15584 89
= 2 132
imp 15586 89
all 15587
imp 15588 89
spec 4427 117 4428
spec 102 117 2980
mp 15589 15590 15591
subst 196 0 117 2980 4433
mp 789 2980 15593
intro 15594
mp 15585 15592 15595
mp 1168 15583 15596
= 117 17
imp 15598 192
+ 886 5
= 15600 245
imp 15601 89
imp 1284 15602
imp 15603 89
= 406 382
imp 15605 89
all 15606
imp 15607 89
+ 6097 17
= 15609 382
imp 15610 89
imp 15608 15611
imp 15612 89
+ 1505 1
= 15614 382
imp 15615 89
imp 10261 15616
imp 15617 89
= 132 117
imp 15619 904
imp 15620 89
imp 15618 15621
imp 15613 15622
= 244 469
imp 15624 89
all 15625
imp 15626 89
* 382 245
+ 15628 117
= 15629 469
imp 15630 89
imp 15627 15631
imp 15632 89
+ 7342 1
= 15634 469
imp 15635 89
imp 4892 15636
imp 15637 89
= 245 5
imp 3386 89
imp 15639 15640
imp 15641 89
imp 15638 15642
imp 15633 15643
all 15644
* 469 382
+ 15646 17
= 15647 521
imp 15648 89
imp 8989 15649
imp 15650 89
= 7 521
imp 15652 89
all 15653
imp 15654 89
* 469 5
+ 15656 1
= 15657 521
imp 15658 89
imp 15655 15659
imp 15660 89
= 382 5
imp 15662 904
imp 15663 89
imp 15661 15664
imp 15651 15665
all 15666
all 15667
+ 6388 17
= 15669 662
imp 15670 89
imp 7857 15671
imp 15672 89
= 7 662
imp 15674 89
all 15675
imp 15676 89
+ 13647 1
= 15678 662
imp 15679 89
imp 15677 15680
imp 15681 89
imp 15682 906
imp 15673 15683
all 15684
all 15685
all 15686
= 887 791
imp 15688 89
imp 885 15689
imp 15690 89
= 897 791
imp 15692 89
imp 895 15693
imp 15694 89
imp 15695 906
imp 15691 15696
all 15697
all 15698
all 15699
all 15700
spec 913 245 2980
spec 15701 132 15702
spec 15687 117 15703
spec 15668 5 15704
spec 15645 17 15705
spec 15623 1 15706
mp 15604 15707 2980
mp 15571 15708 2980
mp 15598 2980 2980
intro 15710
intro 15711
mp 15599 15709 15712
intro 15713
dne 15714
intro 15715
mp 15568 2980 2980
intro 15717
intro 15718
mp 15570 2980 15719
intro 15720
dne 15721
mp 15568 15716 15722
intro 15723
mp 895 2980 2980
intro 15725
intro 15726
mp 15570 2980 15727
intro 15728
dne 15729
mp 895 15724 15730
intro 15731
mp 15571 15732 2980
mp 15598 2980 15733
intro 15734
gen 15735
mp 15573 15597 15736
intro 15737
dne 15738
intro 15739
mp 926 2980 2980
intro 15741
intro 15742
mp 928 2980 15743
intro 15744
dne 15745
mp 926 15740 15746
intro 15747
mp 923 2980 2980
intro 15749
intro 15750
mp 928 2980 15751
intro 15752
dne 15753
mp 923 15748 15754
intro 15755
mp 929 15756 2980
mp 37 2980 15757
intro 15758
gen 15759
mp 931 15567 15760
intro 15761
dne 15762
mp 109 2980 15763
intro 15764
mp 937 2980 2980
intro 15766
intro 15767
mp 948 2980 15768
intro 15769
dne 15770
mp 654 15771 2980
subst 4257 1 0 15772 4259
mp 935 2980 5269
intro 15774
dne 15775
mp 654 15776 2980
subst 903 0 1 15773 15777
mp 109 2980 15778
intro 15779
mp 1576 15765 15780
intro 15781
dne 15782
intro 15783
intro 15784
gen 15785
gen 15786
gen 15787
gen 15788
mp 955 15548 15789
intro 15790
= 245 198
imp 15792 89
all 15793
spec 880 132 2980
imp 9205 587
imp 10035 15796
spec 4245 173 4246
spec 15797 132 15798
spec 15517 17 15518
mp 15559 15800 15561
mp 10031 15799 15801
mp 885 2980 2980
intro 15803
intro 15804
mp 890 2980 15805
intro 15806
dne 15807
mp 885 15802 15808
mp 9291 15795 15809
= 132 17
imp 902 89
imp 15811 15812
imp 15813 89
= 244 6
imp 15815 89
all 15816
imp 15817 89
* 198 132
+ 15819 117
= 15820 382
imp 15821 89
imp 15818 15822
imp 15823 89
* 198 17
+ 15825 5
= 15826 382
imp 15827 89
imp 178 15828
imp 15829 89
imp 8849 3061
imp 8716 15831
spec 219 132 2980
spec 15832 17 15833
+ 12075 17
= 15835 469
+ 58 132
= 15837 469
imp 15838 1172
imp 15836 15839
imp 14940 15840
= 244 266
imp 15842 89
all 15843
imp 15844 89
+ 13303 117
= 15846 521
+ 13804 245
= 15848 521
imp 15849 209
imp 15847 15850
imp 15845 15851
all 15852
= 2354 243
imp 15854 89
all 15855
imp 15856 89
+ 3394 132
= 15858 662
= 272 662
imp 15860 209
imp 15859 15861
imp 15857 15862
all 15863
all 15864
= 252 791
= 255 791
imp 15867 209
imp 15866 15868
imp 250 15869
all 15870
all 15871
all 15872
= 252 1702
= 255 1702
imp 15875 209
imp 15874 15876
imp 250 15877
all 15878
all 15879
all 15880
all 15881
spec 264 382 2980
spec 15882 1 15883
spec 15873 5 15884
spec 15865 117 15885
spec 15853 17 15886
spec 15841 132 15887
mp 178 15888 2980
mp 15827 15889 2980
mp 15821 15890 2980
mp 4788 15834 15891
= 2354 173
imp 15893 89
all 15894
imp 15895 89
+ 9869 132
= 15897 469
+ 58 17
= 15899 469
imp 15900 8849
imp 15898 15901
imp 15896 15902
= 1948 266
imp 15904 89
all 15905
imp 15906 89
+ 13303 245
= 15908 521
+ 13804 117
= 15910 521
imp 15911 209
imp 15909 15912
imp 15907 15913
all 15914
= 2225 243
imp 15916 89
all 15917
imp 15918 89
+ 3394 382
= 15920 662
imp 15921 15861
imp 15919 15922
all 15923
all 15924
spec 15873 117 15884
spec 15925 5 15926
spec 15915 132 15927
spec 15903 17 15928
mp 15818 15929 2980
mp 15821 15930 2980
mp 15827 15931 2980
mp 4992 15892 15932
mp 15811 2980 15933
+ 15819 5
= 15820 15935
= 10468 42
imp 15937 15811
= 7005 13
imp 15939 15639
all 15940
spec 46 117 2980
spec 15941 5 15942
spec 15938 15819 15943
= 15897 1
= 15835 15899
subst 3954 132 17 15933 9848
refl 15826
law 15948
subst 15946 17 132 15947 15949
= 1 15835
subst 15951 15826 382 2980 15949
subst 8184 15826 15935 15950 15952
subst 15945 382 15935 15953 2980
mp 15936 15944 15954
mp 902 15934 15955
intro 15956
intro 15957
mp 15827 2980 2980
intro 15959
intro 15960
mp 15829 2980 15961
intro 15962
dne 15963
mp 15827 15958 15964
intro 15965
mp 178 2980 2980
intro 15967
intro 15968
mp 15829 2980 15969
intro 15970
dne 15971
mp 178 15966 15972
intro 15973
+ 568 17
= 15975 469
imp 15976 89
imp 7844 15977
imp 15978 89
subst 15979 245 198 2980 2980
mp 15830 15974 15980
intro 15981
mp 15821 2980 2980
intro 15983
intro 15984
mp 15823 2980 15985
intro 15986
dne 15987
mp 15821 15982 15988
intro 15989
mp 15818 2980 2980
intro 15991
intro 15992
mp 15823 2980 15993
intro 15994
dne 15995
mp 15818 15990 15996
intro 15997
= 2354 5
imp 15999 89
all 16000
imp 16001 89
+ 6100 132
= 16003 469
imp 16004 89
imp 16002 16005
imp 16006 89
subst 16007 245 198 2980 2980
mp 15824 15998 16008
mp 15814 2980 16009
intro 16010
gen 16011
mp 15794 15810 16012
intro 16013
dne 16014
intro 16015
intro 16016
gen 16017
gen 16018
gen 16019
gen 16020
gen 16021
gen 16022
mp 914 15791 16023
intro 16024
spec 203 1 2980
mp 587 4232 2980
mp 3158 16027 4260
intro 16028
mp 197 16026 16029
intro 16030
gen 16031
mp 881 16025 16032
intro 16033
imp 381 485
all 16035
all 16036
imp 16037 419
imp 16038 89
imp 16039 89
imp 377 16040
imp 16041 89
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
all 16046
imp 16047 89
imp 6619 431
spec 433 17 2980
spec 16049 1 16050
imp 1284 537
all 16052
all 16053
= 244 3395
imp 16055 89
all 16056
imp 16057 89
+ 3400 132
= 17 16059
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 16058 16064
imp 16065 89
imp 16066 89
imp 16054 16067
imp 16068 89
imp 16069 89
imp 377 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
all 16076
imp 16077 89
mp 744 2980 2980
intro 16079
intro 16080
mp 746 2980 16081
intro 16082
dne 16083
mp 742 16084 2980
subst 16078 5 0 16085 2980
mp 16048 16051 16086
subst 4257 1 51 16087 4259
spec 92 117 2980
subst 973 51 1 16088 16089
mp 641 2980 16090
intro 16091
mp 741 2980 2980
intro 16093
intro 16094
mp 746 2980 16095
intro 16096
dne 16097
mp 649 16098 2980
spec 5940 1 2980
imp 1018 4488
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
imp 1026 840
imp 833 16106
imp 16107 89
imp 16105 16108
imp 16109 89
imp 16110 89
imp 983 16111
imp 16112 89
imp 16113 89
imp 981 16114
imp 16115 89
imp 708 709
imp 16116 16117
imp 5526 5392
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
= 1744 17
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
imp 2504 16128
imp 1743 16129
imp 16130 89
imp 16123 16131
imp 16132 89
imp 16133 89
imp 15174 16134
imp 16135 89
imp 16136 89
imp 15173 16137
imp 16138 89
imp 1018 1019
imp 16139 16140
all 16141
= 822 521
imp 16143 89
imp 4486 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 2668 4498
imp 2029 16150
imp 16151 89
imp 16149 16152
imp 16153 89
imp 16154 89
imp 3275 16155
imp 16156 89
imp 16157 89
imp 4474 16158
imp 16159 89
imp 1776 2493
imp 16160 16161
all 16162
all 16163
imp 5390 824
imp 16165 89
imp 16166 89
all 16167
imp 16168 89
imp 834 5402
imp 2156 16170
imp 16171 89
imp 16169 16172
imp 16173 89
imp 16174 89
imp 790 16175
imp 16176 89
imp 16177 89
imp 5376 16178
imp 16179 89
imp 3877 866
imp 16180 16181
all 16182
all 16183
all 16184
spec 872 117 2980
spec 16185 132 16186
spec 16164 17 16187
spec 16142 1 16188
spec 16118 5 16189
mp 737 16190 2980
mp 776 16191 2980
mp 638 16100 16192
intro 16193
mp 5942 2980 16194
intro 16195
gen 16196
mp 739 16099 16197
intro 16198
dne 16199
mp 641 2980 16200
intro 16201
mp 742 16092 16202
intro 16203
dne 16204
intro 16205
intro 16206
gen 16207
gen 16208
gen 16209
gen 16210
mp 879 16034 16211
intro 16212
imp 810 1556
imp 16214 89
imp 16215 89
imp 377 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 1721 2543
imp 16225 89
imp 16226 89
imp 377 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 1732 109
imp 16235 16236
imp 4513 3677
imp 16238 89
imp 16239 89
imp 377 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
imp 4524 109
imp 16248 16249
all 16250
imp 3903 765
imp 16252 89
imp 16253 89
imp 377 16254
imp 16255 89
imp 16256 89
all 16257
imp 16258 89
imp 16259 89
all 16260
imp 16261 89
imp 3914 109
imp 16262 16263
all 16264
all 16265
spec 781 245 2980
spec 16266 117 16267
spec 16251 1 16268
spec 16237 5 16269
mp 821 16270 2980
mp 16224 16271 2980
subst 1733 1 5 16272 2980
intro 16273
mp 823 2980 2980
intro 16275
intro 16276
mp 825 2980 16277
intro 16278
dne 16279
mp 823 16274 16280
intro 16281
mp 821 2980 2980
intro 16283
intro 16284
mp 825 2980 16285
intro 16286
dne 16287
mp 821 16282 16288
intro 16289
mp 826 16290 2980
mp 5534 2980 16291
intro 16292
gen 16293
mp 828 2980 16294
intro 16295
dne 16296
intro 16297
mp 842 2980 2980
intro 16299
intro 16300
mp 844 2980 16301
intro 16302
dne 16303
mp 842 16298 16304
intro 16305
mp 829 2980 2980
intro 16307
intro 16308
mp 844 2980 16309
intro 16310
dne 16311
mp 829 16306 16312
intro 16313
mp 845 2980 2980
intro 16315
intro 16316
mp 847 2980 16317
intro 16318
dne 16319
mp 845 16314 16320
intro 16321
mp 790 2980 2980
intro 16323
intro 16324
mp 847 2980 16325
intro 16326
dne 16327
mp 790 16322 16328
intro 16329
mp 848 2980 2980
intro 16331
intro 16332
mp 850 2980 16333
intro 16334
dne 16335
mp 848 16330 16336
intro 16337
mp 788 2980 2980
intro 16339
intro 16340
mp 850 2980 16341
intro 16342
dne 16343
mp 788 16338 16344
intro 16345
mp 851 16346 2980
intro 16347
intro 16348
gen 16349
gen 16350
gen 16351
gen 16352
gen 16353
mp 873 16213 16354
intro 16355
= 244 6780
imp 16357 89
all 16358
imp 16359 89
+ 6785 132
= 17 16361
imp 16362 89
all 16363
imp 16364 89
imp 16365 89
imp 16360 16366
imp 16367 89
imp 16368 89
imp 7389 16369
imp 16370 89
imp 16371 89
imp 377 16372
imp 16373 89
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
imp 7400 109
imp 16380 16381
all 16382
all 16383
imp 780 16384
all 16385
= 244 364
imp 16387 89
all 16388
imp 16389 89
+ 369 132
= 17 16391
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
imp 16390 16396
imp 16397 89
imp 16398 89
imp 16037 16399
imp 16400 89
imp 16401 89
imp 377 16402
imp 16403 89
imp 16404 89
all 16405
imp 16406 89
imp 16407 89
all 16408
imp 16409 89
imp 16048 109
imp 16410 16411
all 16412
all 16413
ind 780
mp 16048 16051 2980
subst 4257 1 51 16416 4259
spec 16049 5 16050
mp 16410 16418 2980
subst 903 51 1 16417 16419
intro 16420
intro 16421
gen 16422
gen 16423
mp 16414 16415 16424
= 17 5173
imp 16426 89
imp 708 16427
imp 16428 89
imp 16429 89
all 16430
= 406 5623
imp 16432 89
all 16433
imp 16434 89
+ 5628 117
= 17 16436
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
imp 16435 16441
imp 16442 89
imp 16443 89
imp 7509 16444
imp 16445 89
imp 16446 89
imp 377 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
all 16453
imp 16454 89
imp 1018 6766
imp 16456 89
imp 16457 89
all 16458
imp 16459 89
imp 16455 16460
imp 468 807
all 16462
all 16463
imp 16464 505
imp 16465 89
imp 16466 89
imp 377 16467
imp 16468 89
imp 16469 89
all 16470
imp 16471 89
imp 16472 89
all 16473
imp 16474 89
imp 1776 6808
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 16475 16480
all 16481
spec 578 117 2980
spec 16482 17 16483
spec 16461 5 16484
mp 16380 16485 2980
= 17 6100
imp 16487 89
imp 1018 16488
imp 16489 89
imp 16490 89
all 16491
= 244 5623
imp 16493 89
all 16494
imp 16495 89
+ 5628 132
= 17 16497
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 16496 16502
imp 16503 89
imp 16504 89
imp 7509 16505
imp 16506 89
imp 16507 89
imp 377 16508
imp 16509 89
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
imp 7573 89
imp 7615 16517
imp 16518 89
imp 16519 89
imp 377 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
imp 5526 6808
imp 16529 89
imp 16530 89
all 16531
imp 16532 89
imp 16528 16533
spec 6838 117 6839
spec 16534 5 16535
mp 16516 16536 2980
= 10367 1
mp 16487 2980 2980
intro 16539
intro 16540
mp 16489 2980 16541
intro 16542
dne 16543
subst 643 17 6100 16544 3537
= 10367 6806
imp 5526 903
imp 3361 16547
imp 2224 6297
imp 16549 89
imp 16550 89
imp 377 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
all 16557
imp 16558 89
imp 3060 109
imp 16559 16560
all 16561
spec 16562 5 2980
spec 16548 1 16563
= 117 1072
imp 16565 89
imp 3862 16566
mp 3862 2980 2980
intro 16568
intro 16569
mp 16567 2980 16570
intro 16571
dne 16572
mp 3862 16564 16573
mp 1018 2980 2980
intro 16575
intro 16576
mp 16489 2980 16577
intro 16578
dne 16579
mp 1018 16574 16580
refl 1072
law 16582
subst 16546 5 1 16581 16583
subst 16538 6100 17 16545 16584
mp 16565 2980 2980
intro 16586
intro 16587
mp 16567 2980 16588
intro 16589
dne 16590
subst 4768 1072 17 16585 16591
mp 15598 2980 16592
intro 16593
gen 16594
mp 16492 16537 16595
intro 16596
dne 16597
mp 37 2980 16598
intro 16599
gen 16600
mp 16431 16486 16601
intro 16602
dne 16603
intro 16604
intro 16605
gen 16606
gen 16607
intro 16608
gen 16609
mp 16386 16425 16610
gen 16611
mp 782 16356 16612
intro 16613
spec 439 0 2980
subst 587 51 1 16088 16615
mp 587 2980 16616
intro 16617
mp 637 2980 2980
intro 16619
intro 16620
mp 648 2980 16621
intro 16622
dne 16623
mp 637 4250 16624
mp 919 4236 16625
spec 4235 5 16626
spec 4233 1 16627
mp 628 16628 2980
mp 587 2980 16629
intro 16630
mp 742 16618 16631
intro 16632
dne 16633
intro 16634
intro 16635
gen 16636
gen 16637
gen 16638
gen 16639
mp 752 16614 16640
intro 16641
imp 516 587
all 16643
imp 630 16644
all 16645
imp 430 587
all 16647
ind 630
imp 16048 431
spec 433 5 2980
spec 16650 1 16651
mp 430 16652 2980
subst 4257 1 51 16653 4259
spec 97 51 2980
subst 587 51 1 16654 16655
intro 16656
gen 16657
mp 16648 16649 16658
= 5 5173
imp 16660 89
imp 708 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
imp 7400 16666
imp 6770 89
imp 6564 16668
all 16669
spec 578 17 2980
spec 16670 5 16671
spec 16667 1 16672
mp 516 16673 2980
mp 569 2980 2980
intro 16675
intro 16676
mp 571 2980 16677
intro 16678
dne 16679
subst 1809 5 568 16680 3309
spec 593 117 14696
imp 708 587
spec 16683 1 2980
mp 567 2980 2980
intro 16685
intro 16686
mp 571 2980 16687
intro 16688
dne 16689
mp 567 16684 16690
mp 587 16682 16691
mp 1168 16692 2980
subst 587 568 5 16681 16693
mp 583 2980 16694
intro 16695
gen 16696
mp 574 16674 16697
intro 16698
dne 16699
intro 16700
gen 16701
intro 16702
gen 16703
mp 16646 16659 16704
intro 16705
gen 16706
mp 633 16642 16707
intro 16708
+ 12608 1
= 16710 69
imp 16711 89
all 16712
imp 16713 89
= 435 12608
imp 16715 89
all 16716
imp 16717 89
= 16710 5
imp 16719 89
all 16720
imp 16721 89
imp 16722 587
imp 16718 16723
spec 4245 12608 4246
spec 16724 59 16725
= 51 12608
imp 4280 587
spec 115 51 2980
spec 16728 12608 16729
= 1 12608
refl 12608
law 16732
subst 16731 12608 51 12623 16733
mp 16727 16730 16734
mp 16718 16726 16735
= 16710 153
imp 16737 89
all 16738
imp 16739 89
imp 587 16740
imp 919 16741
= 10046 896
imp 16743 89
all 16744
imp 16745 89
imp 113 16746
imp 1168 16747
all 16748
spec 10061 5 10062
spec 16749 51 16750
spec 16742 1 16751
mp 583 16752 2980
mp 587 16753 2980
mp 16714 16736 16754
intro 16755
intro 16756
gen 16757
gen 16758
mp 595 16709 16759
intro 16760
imp 16431 89
= 117 6100
imp 16763 89
imp 1018 16764
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
s 13672
= 7 16770
imp 16771 89
all 16772
imp 16773 89
* 1 16770
+ 16775 5
= 117 16776
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
imp 16774 16781
imp 16782 89
imp 16783 89
all 16784
imp 7686 89
all 16786
imp 16787 89
all 16788
spec 462 5 2980
spec 16789 1 16790
spec 460 117 16791
= 132 6806
imp 16793 89
imp 5526 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
spec 16797 1 2980
= 132 370
imp 16801 89
all 16802
imp 16803 89
imp 16804 89
imp 368 16805
imp 16806 89
= 382 305
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
imp 303 16812
imp 16813 89
= 382 670
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
imp 669 16819
imp 16820 89
imp 16814 16821
imp 661 16822
all 16823
all 16824
= 174 683
imp 16826 89
all 16827
imp 16828 89
+ 688 17
= 132 16830
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
imp 16829 16835
imp 16836 89
imp 16837 89
imp 16825 16838
imp 16839 89
imp 16840 89
imp 16807 16841
imp 16842 89
imp 16843 89
all 16844
imp 16845 89
spec 1016 17 2980
= 362 7753
imp 16848 89
all 16849
imp 16850 89
+ 7758 51
= 117 16852
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
imp 16851 16857
imp 16858 89
* 386 132
s 16860
= 524 16861
imp 16862 89
all 16863
imp 16864 89
* 1 16861
+ 16866 522
= 245 16867
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
imp 16865 16872
imp 16873 89
imp 1423 16874
imp 520 16875
all 16876
all 16877
imp 16878 16784
imp 16879 89
imp 16880 89
imp 16859 16881
imp 16882 89
spec 16844 5 2980
mp 16859 2980 2980
= 406 2190
imp 16886 89
all 16887
imp 16888 89
* 7797 245
s 16890
= 665 16891
imp 16892 89
all 16893
imp 16894 89
* 1 16891
+ 16896 663
= 382 16897
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
imp 16895 16902
imp 16903 89
imp 8505 16904
imp 16889 16905
* 386 382
s 16907
= 794 16908
imp 16909 89
all 16910
imp 16911 89
* 1 16908
+ 16913 792
= 469 16914
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
imp 16912 16919
imp 16920 89
imp 1299 16921
imp 5660 16922
all 16923
spec 16924 5 2980
spec 16906 1 16925
= 1984 991
imp 16927 89
all 16928
imp 16929 89
imp 8741 7844
imp 8989 16931
spec 9208 382 9209
spec 16932 464 16933
mp 520 16934 2980
spec 107 382 2980
mp 16930 16935 16936
mp 6774 16926 16937
mp 1423 16938 2980
intro 16939
intro 16940
gen 16941
gen 16942
mp 16878 2980 16943
mp 16783 16944 2980
intro 16945
mp 16880 16885 16946
intro 16947
mp 16883 16884 16948
intro 16949
mp 16846 16847 16950
intro 16951
mp 1018 2980 16952
* 6778 17
s 16954
= 385 16955
imp 16956 89
all 16957
imp 16958 89
* 1 16955
+ 16960 383
= 117 16961
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
imp 16959 16966
imp 16967 89
= 244 16955
imp 16969 89
all 16970
imp 16971 89
+ 16960 132
= 117 16973
imp 16974 89
all 16975
imp 16976 89
imp 16977 89
imp 16972 16978
imp 16979 89
* 5621 117
s 16981
= 2354 16982
imp 16983 89
all 16984
imp 16985 89
* 1 16982
+ 16987 245
= 132 16988
imp 16989 89
all 16990
imp 16991 89
imp 16992 89
imp 16986 16993
imp 16994 89
= 7 16982
imp 16996 89
all 16997
imp 16998 89
+ 16987 5
= 132 17000
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
imp 16999 17005
imp 17006 89
imp 17007 4768
imp 16995 17008
* 5667 132
s 17010
= 174 17011
imp 17012 89
all 17013
imp 17014 89
* 1 17011
+ 17016 17
= 245 17017
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
imp 17015 17022
imp 17023 89
= 7 17011
imp 17025 89
all 17026
imp 17027 89
+ 17016 5
= 245 17029
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
imp 17028 17034
imp 17035 89
imp 17036 109
imp 17024 17037
all 17038
imp 8505 109
imp 8493 17040
all 17041
all 17042
= 469 334
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
imp 332 17048
imp 17049 89
= 469 346
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
imp 345 17055
imp 17056 89
imp 17057 109
imp 17050 17058
all 17059
all 17060
all 17061
spec 359 17 2980
spec 17062 5 17063
spec 17043 243 17064
spec 17039 117 17065
spec 17009 6100 17066
mp 16980 17067 2980
= 2354 246
imp 17069 89
all 17070
imp 17071 89
= 1948 464
imp 17073 89
all 17074
imp 17075 89
* 464 117
s 17077
= 7 17078
imp 17079 89
all 17080
imp 17081 89
* 1 17078
+ 17083 5
= 132 17084
imp 17085 89
all 17086
imp 17087 89
imp 17088 89
imp 17082 17089
imp 17090 89
= 472 16982
imp 17092 89
all 17093
imp 17094 89
+ 16987 470
= 132 17096
imp 17097 89
all 17098
imp 17099 89
imp 17100 89
imp 17095 17101
imp 17102 89
imp 17091 17103
imp 17076 17104
imp 6774 16875
all 17106
spec 17107 132 2980
spec 17105 1 17108
spec 97 243 2980
mp 17072 17109 17110
mp 16783 17111 2980
mp 16968 17068 17112
mp 16763 16953 17113
intro 17114
mp 16766 16800 17115
intro 17116
mp 16799 2980 17117
intro 17118
gen 17119
mp 16785 16792 17120
intro 17121
dne 17122
intro 17123
mp 504 2980 2980
intro 17125
intro 17126
mp 506 2980 17127
intro 17128
dne 17129
mp 504 17124 17130
intro 17131
mp 488 2980 2980
intro 17133
intro 17134
mp 506 2980 17135
intro 17136
dne 17137
mp 488 17132 17138
intro 17139
mp 507 2980 2980
intro 17141
intro 17142
mp 509 2980 17143
intro 17144
dne 17145
mp 507 17140 17146
intro 17147
mp 509 2980 8395
intro 17149
dne 17150
mp 377 17148 17151
intro 17152
mp 510 17153 2980
mp 16769 2980 17154
intro 17155
gen 17156
mp 512 2980 17157
intro 17158
dne 17159
mp 16762 2980 17160
intro 17161
gen 17162
mp 515 2980 17163
intro 17164
dne 17165
intro 17166
gen 17167
gen 17168
gen 17169
mp 579 16761 17170
intro 17171
imp 321 89
all 17173
+ 1251 5
= 17175 17
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
imp 345 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
* 198 5
spec 451 17186 2980
spec 17185 17 17187
imp 353 89
all 17189
imp 17190 89
spec 17189 1 2980
= 17175 245
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 345 17197
imp 17198 89
imp 17199 353
* 1181 1
+ 17201 5
= 17202 382
imp 17203 89
all 17204
imp 17205 89
imp 17206 89
imp 7540 17207
imp 17208 89
imp 17209 7549
all 17210
= 314 469
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
imp 303 17216
imp 17217 89
= 469 305
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
imp 303 17223
imp 17224 89
imp 17218 17225
all 17226
all 17227
spec 456 117 2980
spec 17228 17 17229
spec 17211 5 17230
spec 17200 1 17231
mp 321 17232 2980
mp 312 17192 17233
intro 17234
mp 17191 2980 17235
intro 17236
gen 17237
mp 17174 17188 17238
intro 17239
dne 17240
gen 17241
gen 17242
gen 17243
mp 463 17172 17244
intro 17245
mp 303 2980 2980
intro 17247
intro 17248
mp 320 2980 17249
intro 17250
dne 17251
mp 303 2980 17252
mp 318 2980 2980
intro 17254
intro 17255
mp 320 2980 17256
intro 17257
dne 17258
spec 336 1 2980
+ 9927 17
= 17261 42
= 1251 333
spec 66 299 2980
spec 17263 1 17264
refl 314
law 17266
subst 17262 313 304 17265 17267
= 1 17261
subst 17269 314 132 2980 17267
subst 3061 314 305 17268 17270
mp 306 17260 17271
intro 17272
mp 338 2980 17273
intro 17274
gen 17275
mp 317 17259 17276
intro 17277
dne 17278
mp 309 17253 17279
intro 17280
intro 17281
gen 17282
gen 17283
gen 17284
gen 17285
mp 457 17246 17286
intro 17287
= 284 173
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
imp 283 17293
imp 17294 89
imp 17295 89
all 17296
imp 17297 89
imp 450 17298
all 17299
= 7 173
imp 17301 89
all 17302
imp 17303 89
+ 13804 5
= 17305 0
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
imp 17304 17310
imp 17311 89
imp 17312 89
all 17313
imp 17314 89
ind 450
+ 58 0
= 17317 0
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
imp 439 17322
imp 17323 89
spec 17313 0 2980
* 198 0
+ 17326 0
= 17327 0
spec 17319 0 2980
* 6 0
+ 17330 0
= 17331 1
mul0 198
law 17333
add0 17326
law 17335
subst 17332 17326 0 17334 17336
mp 17328 17329 17337
intro 17338
mp 17321 14628 17339
intro 17340
mp 17324 17325 17341
intro 17342
mp 17315 17316 17343
+ 254 5
= 17345 266
imp 17346 89
all 17347
imp 17348 89
imp 17349 89
imp 12118 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
mp 444 2980 2980
intro 17356
intro 17357
mp 446 2980 17358
intro 17359
dne 17360
+ 13221 5
= 17362 243
imp 17363 89
all 17364
imp 17365 89
imp 17366 89
imp 12205 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
= 6 266
imp 17373 89
= 7792 243
imp 17375 89
all 17376
imp 17377 89
+ 254 173
= 17379 266
imp 17380 89
all 17381
imp 17382 89
imp 17383 89
imp 17378 17384
imp 17385 89
spec 17370 6 2980
imp 13044 89
= 7798 5
imp 17389 89
all 17390
imp 17391 89
imp 17388 17392
imp 7844 17393
spec 215 6 2980
spec 17394 266 17395
mp 9153 17396 2980
mp 17374 17397 2980
mp 17378 2980 17398
+ 271 6
= 17400 173
spec 17381 1 2980
+ 251 173
= 17403 1
s 284
+ 251 17
s 17406
= 17407 198
refl 17405
law 17409
subst 17408 284 17 2980 17410
addS 271 5
law 17412
subst 17404 17405 173 17411 17413
mp 17401 17402 17414
intro 17415
mp 17383 17399 17416
intro 17417
mp 17386 17387 17418
intro 17419
mp 17372 2980 17420
intro 17421
+ 254 0
= 17423 266
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 10035 17428
imp 17429 89
spec 17370 0 2980
spec 439 117 2980
mp 10035 2980 17432
* 266 198
+ 17434 0
= 17435 173
spec 17425 198 2980
* 243 6
+ 17438 0
= 17439 1
+ 271 266
+ 251 243
= 17442 1
+ 64 1
+ 64 173
= 17444 17445
= 1 243
subst 14702 6 266 2980 14928
refl 266
law 17449
subst 17447 266 6 17448 17450
+ 58 6
refl 17452
law 17453
subst 17446 6 266 17451 17454
subst 17443 17400 173 17414 17455
mulS 266 1
law 17457
add0 17434
law 17459
subst 17440 17434 17441 17458 17460
subst 17440 17441 173 17456 17461
mp 17436 17437 17462
intro 17463
mp 17427 17433 17464
intro 17465
mp 17430 17431 17466
intro 17467
mp 17372 2980 17468
intro 17469
mp 17374 17422 17470
intro 17471
dne 17472
mp 17372 2980 17473
intro 17474
gen 17475
mp 443 17361 17476
intro 17477
dne 17478
intro 17479
mp 283 2980 2980
intro 17481
intro 17482
mp 446 2980 17483
intro 17484
dne 17485
mp 283 17480 17486
mp 17355 2980 17487
intro 17488
gen 17489
mp 449 2980 17490
intro 17491
dne 17492
intro 17493
gen 17494
mp 17300 17344 17495
gen 17496
mp 452 17288 17497
intro 17498
gen 15520
mp 440 17499 17500
intro 17501
= 244 7753
imp 17503 89
all 17504
imp 17505 89
+ 7758 132
= 117 17507
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
imp 17506 17512
imp 17513 89
imp 7766 3386
imp 17514 17515
= 174 7716
imp 17517 89
all 17518
imp 17519 89
+ 7721 17
= 132 17521
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
imp 17520 17526
imp 17527 89
= 7 7716
imp 17529 89
all 17530
imp 17531 89
+ 7721 5
= 132 17533
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
imp 17532 17538
imp 17539 89
imp 17540 109
imp 17528 17541
all 17542
= 382 334
imp 17544 89
all 17545
imp 17546 89
imp 17547 89
imp 332 17548
imp 17549 89
= 382 346
imp 17551 89
all 17552
imp 17553 89
imp 17554 89
imp 345 17555
imp 17556 89
imp 17557 109
imp 17550 17558
all 17559
all 17560
all 17561
spec 359 5 2980
spec 17562 1 17563
spec 357 0 17564
spec 17543 17 17565
spec 17516 51 17566
mp 418 17567 2980
mp 377 17568 2980
intro 17569
mp 418 2980 2980
intro 17571
intro 17572
mp 420 2980 17573
intro 17574
dne 17575
mp 418 17570 17576
intro 17577
mp 405 2980 2980
intro 17579
intro 17580
mp 420 2980 17581
intro 17582
dne 17583
mp 405 17578 17584
intro 17585
mp 421 2980 2980
intro 17587
intro 17588
mp 423 2980 17589
intro 17590
dne 17591
mp 421 17586 17592
intro 17593
mp 423 2980 8395
intro 17595
dne 17596
mp 377 17594 17597
intro 17598
mp 424 17599 2980
mp 3318 2980 17600
intro 17601
gen 17602
mp 426 2980 17603
intro 17604
dne 17605
mp 3314 2980 17606
intro 17607
gen 17608
mp 429 2980 17609
intro 17610
dne 17611
intro 17612
gen 17613
gen 17614
mp 434 17502 17615
intro 17616
+ 1251 17
= 17618 245
imp 17619 89
all 17620
imp 17621 89
imp 17622 89
imp 332 17623
imp 17624 89
+ 10088 117
= 17626 382
imp 17627 89
all 17628
imp 17629 89
imp 17630 89
imp 9908 17631
imp 17632 89
= 7 9265
imp 17634 89
all 17635
imp 17636 89
+ 10088 5
= 17638 382
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
imp 17637 17643
imp 17644 89
imp 17645 903
imp 17633 17646
+ 10100 17
= 17648 469
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
imp 9300 17653
imp 17654 89
= 7 9296
imp 17656 89
all 17657
imp 17658 89
+ 10100 5
= 17660 469
imp 17661 89
all 17662
imp 17663 89
imp 17664 89
imp 17659 17665
imp 17666 89
imp 17667 109
imp 17655 17668
all 17669
= 272 521
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
imp 270 17675
imp 17676 89
= 284 521
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
imp 283 17682
imp 17683 89
imp 17684 109
imp 17677 17685
all 17686
all 17687
spec 296 132 2980
spec 17688 298 17689
spec 17670 5 17690
spec 17647 1 17691
+ 9270 5
= 382 17693
imp 17694 89
all 17695
imp 17696 89
imp 17697 89
imp 17637 17698
imp 17699 89
imp 17700 17645
+ 10122 5
= 17702 469
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
imp 1290 17707
imp 17708 89
imp 1299 17709
all 17710
= 521 305
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
imp 303 17716
imp 17717 89
= 314 521
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
imp 303 17723
imp 17724 89
imp 17718 17725
all 17726
all 17727
spec 325 132 2980
spec 17728 117 17729
spec 17711 17 17730
spec 17701 5 17731
mp 341 17732 2980
mp 17625 17692 17733
spec 17701 1 17731
mp 353 17735 2980
mp 17199 17734 17736
intro 17737
intro 17738
gen 17739
gen 17740
gen 17741
gen 17742
gen 17743
mp 360 17617 17744
intro 17745
mp 311 2980 17249
intro 17747
dne 17748
mp 303 2980 17749
spec 17620 1 2980
= 17261 1
subst 17752 305 132 9849 17268
mp 315 17751 17753
intro 17754
mp 17622 2980 17755
intro 17756
gen 17757
mp 308 9840 17758
intro 17759
dne 17760
mp 318 17750 17761
intro 17762
intro 17763
gen 17764
gen 17765
gen 17766
gen 17767
mp 326 17746 17768
intro 17769
imp 256 89
all 17771
= 252 17406
= 10468 7026
imp 17774 15619
spec 15941 17 15942
spec 17775 251 17776
+ 13672 132
= 17778 1
= 382 1
+ 13221 117
+ 13672 117
= 17781 17782
= 406 246
imp 17784 89
all 17785
imp 17786 89
= 244 464
imp 17788 89
all 17789
imp 17790 89
+ 541 117
= 17792 382
+ 13221 132
= 17794 382
imp 17795 209
imp 17793 17796
imp 17791 17797
= 2354 991
imp 17799 89
all 17800
imp 17801 89
+ 682 132
= 17803 469
* 464 1
+ 17805 245
= 17806 469
imp 17807 209
imp 17804 17808
imp 17802 17809
all 17810
= 1948 2190
imp 17812 89
all 17813
imp 17814 89
+ 992 245
= 17816 521
* 991 1
+ 17818 17
= 17819 521
imp 17820 209
imp 17817 17821
imp 17815 17822
all 17823
all 17824
= 244 2226
imp 17826 89
all 17827
imp 17828 89
+ 2191 117
= 17830 662
* 2190 1
+ 17832 17
= 17833 662
imp 17834 209
imp 17831 17835
imp 17829 17836
all 17837
all 17838
all 17839
all 15873
spec 264 245 2980
spec 17841 132 17842
spec 17840 17 17843
spec 17825 117 17844
spec 17811 1 17845
spec 17798 5 17846
mp 17787 17847 2980
mp 256 17848 2980
mp 253 17849 2980
mp 113 4320 17850
= 2354 464
imp 17852 89
all 17853
imp 17854 89
= 17778 382
= 17781 382
imp 17857 1130
imp 17856 17858
imp 17855 17859
= 1948 991
imp 17861 89
all 17862
imp 17863 89
+ 682 245
= 17865 469
+ 17805 132
= 17867 469
imp 17868 209
imp 17866 17869
imp 17864 17870
all 17871
= 2225 2190
imp 17873 89
all 17874
imp 17875 89
+ 992 382
= 17877 521
imp 17878 17821
imp 17876 17879
all 17880
all 17881
spec 17840 117 17843
spec 17882 17 17883
spec 17872 5 17884
spec 17860 1 17885
mp 250 17886 2980
mp 253 17887 2980
mp 256 17888 2980
mp 209 17851 17889
subst 1809 5 1 17890 3309
subst 4257 1 5 17891 4259
refl 17406
law 17893
subst 17783 5 1 17892 17894
= 1 17792
refl 255
law 17897
subst 17896 255 245 2980 17898
subst 17780 255 17406 17895 17899
subst 17779 245 17406 17900 2980
mp 17773 17777 17901
mp 15598 2980 17902
intro 17903
gen 17904
mp 17772 2980 17905
intro 17906
dne 17907
mp 37 2980 17908
intro 17909
gen 17910
mp 275 2980 17911
intro 17912
dne 17913
intro 17914
mp 288 2980 2980
intro 17916
intro 17917
mp 290 2980 17918
intro 17919
dne 17920
mp 288 17915 17921
intro 17922
mp 290 2980 17483
intro 17924
dne 17925
mp 283 17923 17926
intro 17927
mp 291 17928 2980
intro 17929
mp 276 2980 2980
intro 17931
intro 17932
mp 278 2980 17933
intro 17934
dne 17935
mp 276 17930 17936
intro 17937
mp 270 2980 2980
intro 17939
intro 17940
mp 278 2980 17941
intro 17942
dne 17943
mp 270 17938 17944
intro 17945
mp 279 17946 2980
intro 17947
intro 17948
gen 17949
gen 17950
gen 17951
gen 17952
mp 297 17770 17953
intro 17954
s 17778
+ 17956 1
= 17957 17778
imp 17958 89
all 17959
imp 17960 89
spec 186 252 2980
+ 17792 1
= 17963 17778
imp 17964 89
all 17965
imp 17966 89
= 17957 17792
imp 17968 89
all 17969
imp 17970 89
+ 17077 245
s 17972
+ 17973 1
* 464 17
+ 17975 132
= 17974 17976
imp 17977 89
all 17978
imp 17979 89
+ 17976 1
= 17981 5
imp 17982 89
all 17983
imp 17984 89
= 17974 5
imp 17986 89
all 17987
imp 17988 89
imp 17985 17989
imp 17980 17990
* 991 132
+ 17992 382
s 17993
+ 17994 1
= 17995 17
imp 17996 89
all 17997
imp 17998 89
= 17995 5
imp 18000 89
all 18001
imp 18002 89
imp 113 18003
imp 17999 18004
all 18005
s 252
spec 130 18007 2980
spec 18006 255 18008
spec 17991 252 18009
+ 13672 246
+ 18011 1
= 18012 17792
imp 18013 89
all 18014
imp 18015 89
= 17957 18011
imp 18017 89
all 18018
imp 18019 89
+ 17077 464
= 17974 18021
imp 18022 89
all 18023
imp 18024 89
+ 18021 1
= 18026 5
imp 18027 89
all 18028
imp 18029 89
imp 18030 17989
imp 18025 18031
spec 18006 17442 18008
spec 18032 255 18033
+ 13672 243
+ 18035 1
= 18036 18011
imp 18037 89
all 18038
imp 18039 89
= 17957 18035
imp 18041 89
all 18042
imp 18043 89
+ 17077 246
= 17974 18045
imp 18046 89
all 18047
imp 18048 89
+ 18045 1
= 18050 5
imp 18051 89
all 18052
imp 18053 89
imp 18054 17989
imp 18049 18055
+ 251 266
spec 18006 18057 18008
spec 18056 17442 18058
= 18007 18057
= 17956 1
imp 18061 17989
spec 115 18007 2980
spec 18062 18057 18063
= 1 18035
addS 251 117
law 18066
refl 18057
law 18068
subst 18065 18057 18007 18067 18069
mp 18060 18064 18070
mp 18044 18059 18071
+ 13672 1
= 18073 13672
imp 18074 89
all 18075
imp 18076 89
+ 17077 1
= 18078 17077
imp 18079 89
all 18080
imp 18081 89
+ 17077 5
= 18050 18083
imp 18084 89
all 18085
imp 18086 89
imp 16002 18087
imp 18082 18088
+ 17992 1
= 18090 17992
imp 18091 89
all 18092
imp 18093 89
+ 17992 17
+ 18095 1
+ 17992 5
= 18096 18097
imp 18098 89
all 18099
imp 18100 89
imp 113 18101
imp 18094 18102
all 18103
+ 8257 1
= 18105 117
imp 18106 89
all 18107
imp 18108 89
+ 8257 17
+ 18110 1
= 18111 140
imp 18112 89
all 18113
imp 18114 89
imp 113 18115
imp 18109 18116
all 18117
all 18118
spec 149 251 2980
spec 18119 251 18120
spec 18104 266 18121
spec 18089 243 18122
spec 97 251 2980
mp 18077 18123 18124
mp 250 18125 2980
mp 18040 18072 18126
mp 18020 18034 18127
+ 541 1
= 18129 17792
imp 18130 89
all 18131
imp 18132 89
= 18012 541
imp 18134 89
all 18135
imp 18136 89
= 18026 17975
imp 18138 89
all 18139
imp 18140 89
+ 17975 1
= 18142 5
imp 18143 89
all 18144
imp 18145 89
imp 18146 18030
imp 18141 18147
+ 17992 991
+ 18149 1
= 18150 17
imp 18151 89
all 18152
imp 18153 89
= 18150 5
imp 18155 89
all 18156
imp 18157 89
imp 113 18158
imp 18154 18159
all 18160
spec 130 17442 2980
spec 18161 254 18162
spec 18148 255 18163
* 246 173
+ 18165 1
= 18166 541
imp 18167 89
all 18168
imp 18169 89
= 18012 18165
imp 18171 89
all 18172
imp 18173 89
* 464 266
= 18026 18175
imp 18176 89
all 18177
imp 18178 89
+ 18175 1
= 18180 5
imp 18181 89
all 18182
imp 18183 89
imp 18184 18030
imp 18179 18185
spec 18161 17438 18162
spec 18186 254 18187
= 17442 17438
= 18011 1
imp 18190 18030
spec 115 17442 2980
spec 18191 17438 18192
= 1 18165
mulS 243 5
law 18195
refl 17438
law 18197
subst 18194 17438 17442 18196 18198
mp 18189 18193 18199
mp 18174 18188 18200
= 18180 682
imp 18202 89
all 18203
imp 18204 89
imp 7844 18205
imp 17076 18206
= 2225 991
imp 18208 89
all 18209
imp 18210 89
* 991 17
+ 18212 1
= 18213 992
imp 18214 89
all 18215
imp 18216 89
imp 113 18217
imp 18211 18218
all 18219
= 2401 117
imp 18221 89
all 18222
imp 18223 89
* 2190 17
+ 18225 1
= 18226 153
imp 18227 89
all 18228
imp 18229 89
imp 113 18230
imp 18224 18231
all 18232
all 18233
spec 162 243 2980
spec 18234 243 18235
spec 18220 6 18236
spec 18207 1 18237
mp 17072 18238 17110
mp 191 18239 2980
mp 18170 18201 18240
mp 18137 18164 18241
= 255 255
spec 18131 17 2980
mp 18243 18244 17898
intro 18245
mp 18133 18242 18246
mp 18016 18128 18247
mp 17971 18010 18248
= 255 252
= 17792 1
imp 18251 17985
spec 115 255 2980
spec 18252 252 18253
= 1 17778
refl 252
law 18256
subst 18255 252 245 2980 18257
subst 18251 245 252 18258 2980
mp 18250 18254 18259
mp 17967 18249 18260
mp 17961 17962 18261
intro 18262
imp 209 89
spec 241 1 2980
spec 240 5 18265
mp 18264 18266 2980
mp 191 18263 18267
intro 18268
dne 18269
intro 18270
intro 18271
intro 18272
gen 18273
gen 18274
gen 18275
gen 18276
gen 18277
gen 18278
mp 265 17955 18279
intro 18280
imp 4257 89
spec 214 5 12322
imp 1138 1130
spec 211 5 2980
spec 18284 1 18285
mp 205 18286 2980
mp 209 18283 18287
spec 14832 1 14833
subst 4257 1 5 2980 4259
mp 109 18289 18290
mp 113 2980 18291
intro 18292
mp 18282 18288 18293
intro 18294
gen 18295
gen 18296
mp 242 18281 18297
intro 18298
imp 122 89
= 226 225
= 225 3320
= 17 117
imp 18302 18303
imp 13016 18304
imp 1608 3322
all 18306
spec 231 5 2980
spec 18307 17 18308
spec 18305 1 18309
imp 14659 1172
spec 211 17 2980
spec 18311 5 18312
mp 18300 18313 2980
mp 1179 18310 18314
* 117 6
= 1 18316
refl 225
law 18318
subst 18317 225 226 2980 18319
mp 18301 18315 18320
subst 1809 5 17 18321 3309
mp 37 2980 18322
intro 18323
= 3320 225
imp 18325 15598
imp 137 18326
* 132 198
= 18328 226
imp 18329 4628
imp 4408 18330
all 18331
spec 231 17 2980
spec 18332 5 18333
spec 18327 1 18334
mp 122 18335 2980
mp 227 18336 2980
mp 37 2980 18337
intro 18338
mp 18300 18324 18339
intro 18340
dne 18341
intro 18342
gen 18343
gen 18344
gen 18345
mp 235 18299 18346
intro 18347
= 14267 0
= 132 133
= 1 10693
refl 6753
law 18352
subst 18351 6753 117 11486 18353
subst 18350 0 1 4260 18354
subst 4768 118 17 2980 18355
intro 18356
= 17444 0
= 11159 0
imp 18359 196
spec 223 64 2980
spec 18360 1 18361
+ 3791 5
= 18363 1
= 1 14668
mulS 1 5
law 18366
refl 14267
law 18368
subst 18365 14267 17444 18367 18369
subst 18364 14267 0 2980 18370
mp 18358 18362 18371
mp 196 18357 18372
intro 18373
+ 18316 14267
+ 18316 0
= 18375 18376
+ 1 14668
= 18378 13079
= 14668 0
imp 18379 18380
+ 1 14673
= 18382 13
= 14673 5
imp 18383 18384
all 18385
spec 46 14267 2980
spec 18386 0 18387
spec 18381 18316 18388
* 132 173
+ 18390 14668
= 18391 1
* 118 6
* 7079 173
= 18394 1
* 17 6
* 117 173
= 18397 1
+ 18390 0
= 1 18399
add0 18316
law 18401
refl 18376
law 18403
subst 18400 18376 18316 18402 18404
= 1 18390
refl 18316
law 18407
subst 18406 18316 18396 2980 18408
subst 18398 18316 18376 18405 18409
* 1 173
= 18394 18411
refl 18393
law 18413
subst 18412 118 17 2980 18414
subst 18395 18396 18376 18410 18415
+ 6117 117
+ 64 18417
+ 1 18418
= 1 18394
* 7026 10679
+ 5 132
* 18422 6997
= 18423 1
+ 1 64
+ 18425 18417
+ 13316 1
+ 5 11159
= 18427 18428
spec 22 64 10464
spec 18429 18417 18430
* 1 10679
* 117 10679
+ 18432 18433
* 5 6997
* 132 6997
+ 18435 18436
= 18437 1
+ 18425 18433
+ 13316 18436
= 18440 18427
= 18436 1
+ 117 6117
spec 10909 6117 10910
+ 11322 153
* 132 51
+ 18446 151
= 18447 1
+ 117 153
+ 132 151
= 18450 133
refl 18449
law 18452
subst 18451 153 6117 6133 18453
= 18447 13601
spec 53 117 2980
refl 18445
law 18457
subst 18455 11322 117 18456 18458
subst 18448 18449 18443 18454 18459
* 132 435
+ 18446 721
= 18461 18462
spec 13386 51 13387
spec 18463 5 18464
subst 18442 18445 18443 18460 18465
subst 18442 18443 18417 18444 18466
refl 18439
law 18468
subst 18441 18433 18417 18467 18469
+ 1 18436
= 18437 18471
= 18435 1
+ 52 64
+ 10516 3791
+ 1 3791
= 18475 18476
refl 18474
law 18478
subst 18477 52 1 4273 18479
spec 10583 5 10584
subst 18473 18474 18425 18480 18481
refl 18434
law 18483
subst 18472 18432 18425 18482 18484
subst 18438 18439 18426 18470 18485
* 18422 1
+ 59 721
= 18487 18488
spec 79 117 10594
spec 18489 10679 18490
subst 18424 18434 18426 18486 18491
subst 18424 18426 18419 18431 18492
* 7026 6
* 18422 173
= 18495 18487
refl 18494
law 18497
subst 18496 6 10679 13063 18498
spec 10909 1 10910
subst 18412 118 7026 18500 18414
subst 18395 18494 18421 18499 18501
subst 18395 18421 18419 18493 18502
subst 18420 18393 18419 18503 18414
+ 18417 18425
+ 6096 132
+ 18506 13316
= 18507 1
+ 64 117
+ 1 18509
+ 6117 18510
+ 3791 132
+ 5 18512
+ 6096 18513
= 18514 1
+ 6117 18509
+ 1 18516
+ 6096 18512
+ 5 18518
= 18519 8
+ 6096 11159
+ 3791 12476
= 18521 18522
spec 13493 64 13494
spec 18523 117 18524
refl 18517
law 18526
subst 18520 18516 18418 18525 18527
spec 13493 1 13494
spec 12478 18509 18529
subst 18515 18517 18419 18528 18530
+ 117 18425
+ 6117 18532
+ 132 13316
+ 6096 18534
= 18535 12476
= 18534 1
+ 117 64
+ 1 18538
+ 132 3791
+ 5 18540
= 18541 8
spec 10909 64 10910
refl 18539
law 18544
subst 18542 18538 18509 18543 18545
spec 7062 64 10929
subst 18537 18539 18510 18546 18547
refl 18533
law 18549
subst 18536 18532 18510 18548 18550
+ 18506 1
+ 6096 133
= 18552 18553
+ 1434 5
+ 18555 1
= 18556 13489
all 18557
spec 23 6117 2980
spec 18558 117 18559
spec 18554 18425 18560
subst 18508 18533 18511 18551 18561
subst 18508 18511 18419 18531 18562
+ 18417 14267
+ 18506 14668
= 18565 18552
= 14668 1
= 14668 59
subst 18568 6 10679 13063 18369
subst 18567 18432 18425 18482 18569
refl 18564
law 18571
subst 18566 14267 18425 18570 18572
= 18391 18378
= 18390 1
= 18390 721
subst 18576 6 10679 13063 18408
subst 18575 18433 18417 18467 18577
refl 18375
law 18579
subst 18574 18316 18417 18578 18580
subst 18392 18564 18505 18573 18581
subst 18392 18505 18419 18563 18582
subst 18392 18419 18393 18504 18583
subst 18392 18393 18376 18416 18584
mp 18377 18389 18585
mp 18349 18374 18586
mp 15598 2980 18587
intro 18588
gen 18589
mp 121 2980 18590
intro 18591
dne 18592
intro 18593
intro 18594
gen 18595
gen 18596
gen 18597
mp 232 18348 18598
intro 18599
+ 5 198
= 18601 0
= 198 0
imp 18602 18603
imp 222 18604
all 18605
= 13079 0
imp 18607 1664
ind 222
intro 4433
mp 18608 18609 18610
= 9 0
nz 8
law 18613
s 18
= 18615 1
+ 17 6
= 1 18617
addS 5 1
law 18619
refl 18601
law 18621
subst 18618 18601 9 18620 18622
subst 18616 18601 0 2980 18623
mp 18612 18614 18624
intro 18625
dne 18626
intro 18627
intro 18628
gen 18629
mp 18606 18611 18630
gen 18631
mp 224 18600 18632
intro 18633
spec 9208 1 9209
spec 12095 5 18635
spec 8079 1 8080
mp 113 18637 2980
mp 192 18638 2980
mp 191 18636 18639
mp 209 18640 2980
mp 9190 9191 18641
intro 18642
dne 18643
intro 18644
intro 18645
gen 18646
gen 18647
mp 220 18634 18648
intro 18649
mp 197 16026 2980
= 244 117
imp 18652 89
all 18653
imp 18654 89
spec 18653 1 2980
+ 243 5
= 18657 1
= 1 138
refl 140
law 18660
subst 18659 140 17 2980 18661
subst 643 17 140 18662 3537
= 18657 133
+ 51 7026
+ 117 198
+ 132 6
= 1 18667
= 18667 1
+ 132 10679
= 18670 1
+ 51 7079
= 18672 435
refl 7058
law 18674
subst 18673 118 7026 18500 18675
+ 132 435
+ 51 133
= 18677 18678
spec 10921 51 10922
spec 18679 1 18680
subst 18671 7058 18665 18676 18681
= 18667 133
refl 18666
law 18684
subst 18683 198 435 13093 18685
subst 18669 7057 18665 18682 18686
subst 18668 18666 18665 18687 18685
+ 6999 1
+ 7055 5
= 18690 1
+ 7055 1
= 18692 18678
spec 12491 117 12492
spec 18693 1 18694
subst 18691 7058 18665 18676 18695
= 18657 13
refl 406
law 18698
subst 18697 266 6999 11496 18699
subst 18658 18689 18665 18696 18700
subst 18658 18665 18666 18688 18701
subst 18664 198 5 13821 18702
subst 18658 140 17 18663 18703
mp 12090 18656 18704
intro 18705
mp 18655 2980 18706
intro 18707
gen 18708
mp 201 18651 18709
intro 18710
dne 18711
mp 12093 2980 18712
intro 18713
= 117 118
subst 18715 0 1 4260 6759
subst 3386 25 5 2980 18716
mp 37 2980 18717
intro 18718
dne 18719
mp 12093 2980 18720
intro 18721
mp 197 18714 18722
intro 18723
dne 18724
mp 12093 2980 18725
intro 18726
gen 18727
mp 112 2980 18728
intro 18729
dne 18730
intro 18731
intro 18732
gen 18733
gen 18734
mp 216 18650 18735
intro 18736
imp 191 89
= 8 173
imp 18739 89
all 18740
imp 18741 89
imp 18738 18742
all 18743
imp 211 18744
all 18745
imp 102 89
imp 18747 14601
all 18748
ind 211
mp 102 2980 4430
intro 18751
dne 18752
intro 18753
gen 18754
mp 18749 18750 18755
= 25 266
imp 18757 89
all 18758
imp 18759 89
spec 180 1 2980
spec 179 17 18761
spec 18311 1 2980
imp 1332 15818
spec 180 17 2980
spec 18764 1 18765
mp 126 18766 2980
subst 9205 198 5 13821 18767
mp 12093 2980 18768
intro 18769
mp 1138 18763 18770
mp 1130 18762 18771
subst 14655 198 5 13821 18772
mp 18760 2980 18773
intro 18774
gen 18775
mp 201 18651 18776
intro 18777
dne 18778
mp 18742 2980 18779
intro 18780
spec 102 6 2980
subst 14585 0 1 4260 18782
mp 18742 2980 18783
intro 18784
mp 197 18781 18785
intro 18786
dne 18787
intro 18788
gen 18789
intro 18790
gen 18791
mp 18746 18756 18792
mp 212 18737 18793
intro 18794
imp 18603 89
= 6 198
imp 18797 89
all 18798
imp 18799 89
imp 18796 18800
imp 203 18801
all 18802
= 0 198
imp 18804 89
all 18805
imp 18806 89
imp 1673 18807
ind 203
dne 5301
intro 18810
mp 18808 18809 18811
= 198 198
spec 18798 1 2980
refl 198
law 18815
mp 18813 18814 18816
intro 18817
intro 18818
intro 18819
gen 18820
mp 18803 18812 18821
mp 204 18795 18822
intro 18823
mp 191 18636 2980
spec 115 1 2980
spec 114 5 18826
subst 1809 5 1 2980 3309
mp 4257 18827 18828
mp 209 18825 18829
mp 9190 9191 18830
intro 18831
intro 18832
gen 18833
gen 18834
mp 195 18824 18835
intro 18836
nz 1
law 18838
= 18601 13049
+ 1 6
= 18841 13079
= 6 0
imp 18842 18843
+ 1 173
= 18845 13
= 173 5
imp 18846 18847
all 18848
spec 46 198 2980
spec 18849 0 18850
spec 18844 5 18851
= 18617 1
= 1 6752
refl 13049
law 18855
subst 18854 13049 5 13053 18856
subst 13029 5 13049 18857 2980
+ 17 10679
= 18859 1
+ 17 435
= 18861 13038
spec 10763 51 10764
spec 18862 1 18863
subst 18860 11950 13026 13036 18864
= 18617 25
subst 18866 198 435 13093 18622
subst 18853 11949 13026 18865 18867
subst 18853 13026 7 13068 18868
subst 18853 7 13049 18858 18869
mp 18840 18852 18870
mp 18603 18839 18871
mp 89 2980 18872
intro 18873
gen 18874
mp 184 2980 18875
intro 18876
dne 18877
intro 18878
gen 18879
mp 187 18837 18880
intro 18881
spec 14938 1 2980
+ 266 5
= 18884 198
= 1 140
refl 25
law 18887
subst 18886 25 5 2980 18888
subst 1809 5 25 18889 3309
= 18884 1
+ 51 42
s 25
s 140
= 1 18894
= 18894 1
+ 42 51
+ 5 117
+ 18898 51
= 18899 1
+ 1 6997
spec 11951 17 11953
+ 1 7025
+ 5 7030
= 18904 8
refl 18903
law 18906
subst 18905 7025 6997 7029 18907
+ 18898 1
= 18909 10761
spec 22 17 10464
spec 18910 51 18911
subst 18900 18903 18901 18908 18912
subst 18900 18901 18892 18902 18913
s 42
= 1 18899
+ 42 0
s 18917
+ 18898 0
s 18919
= 18920 198
add0 42
law 18922
refl 18918
law 18924
subst 18921 18917 42 18923 18925
addS 42 0
law 18927
subst 18900 18918 18915 18926 18928
refl 18897
law 18930
subst 18916 18897 18915 18929 18931
= 18894 198
spec 7027 1 7028
refl 18893
law 18935
subst 18933 25 42 18934 18936
subst 18896 18915 18897 18932 18937
subst 18896 18897 18892 18914 18938
subst 18895 18893 18892 18939 18936
+ 6999 5
= 18941 1
+ 51 140
= 18943 435
refl 13038
law 18945
subst 18944 25 42 18934 18946
= 18689 7058
spec 12491 17 12492
spec 18948 1 18949
subst 18942 13038 18892 18947 18950
= 18884 13
refl 174
law 18953
subst 18952 173 6997 7045 18954
subst 18891 13037 18892 18951 18955
subst 18891 18892 18893 18940 18956
subst 18885 25 5 18890 18957
mp 175 18883 18958
intro 18959
mp 14940 2980 18960
intro 18961
gen 18962
mp 112 2980 18963
intro 18964
dne 18965
intro 18966
gen 18967
gen 18968
mp 181 18882 18969
intro 18970
spec 135 1 2980
+ 118 5
= 18973 18
= 7080 118
= 7079 117
imp 18975 18976
= 8661 8
= 8660 5
imp 18978 18979
all 18980
spec 40 118 2980
spec 18981 17 18982
spec 18977 5 18983
+ 7079 17
= 18985 1
+ 1 18898
+ 138 5
= 1 18988
= 18988 1
+ 6992 5
= 18991 1
+ 5 7026
spec 32 117 10779
+ 17 7079
= 18995 25
refl 10761
law 18997
subst 18996 118 7026 18500 18998
+ 6992 1
+ 17 133
= 19000 19001
spec 10422 117 10423
spec 19002 1 19003
subst 18992 10761 18993 18999 19004
subst 18992 18993 18987 18994 19005
= 18988 13
spec 10909 5 10910
refl 164
law 19009
subst 19007 140 18898 19008 19010
subst 18990 18909 18987 19006 19011
subst 18989 164 18987 19012 19010
+ 7026 5
+ 18422 17
= 19015 1
+ 1 140
+ 5 138
= 19018 8
refl 19017
law 19020
subst 19019 140 18898 19008 19021
+ 18422 1
= 19023 7061
spec 22 117 10464
spec 19024 5 19025
subst 19016 19017 18987 19022 19026
= 18985 42
refl 18973
law 19029
subst 19028 118 7026 18500 19030
subst 18986 19014 18987 19027 19031
subst 18986 18987 164 19013 19032
subst 18986 164 18 2980 19033
mp 18974 18984 19034
mp 119 18972 19035
intro 19036
mp 137 2980 19037
intro 19038
gen 19039
mp 167 2980 19040
intro 19041
dne 19042
intro 19043
gen 19044
gen 19045
gen 19046
mp 172 18971 19047
intro 19048
= 15614 151
imp 19050 89
all 19051
imp 19052 89
+ 6851 1
= 19054 1505
imp 19055 89
all 19056
imp 19057 89
+ 6117 721
+ 1505 19059
= 19060 151
spec 19056 19059 2980
+ 6096 64
+ 6851 19063
= 19064 568
= 1 10310
refl 1256
law 19067
subst 19066 1256 132 2980 19068
subst 3954 132 1256 19069 9848
* 10310 5
+ 6096 19071
+ 6851 19072
* 10310 1
= 19073 19074
= 1 7079
refl 118
law 19077
subst 19076 118 17 2980 19078
subst 643 17 118 19079 3537
= 19073 1
+ 6117 1434
+ 6100 19082
+ 64 19083
* 1256 118
* 10310 7079
= 1 19086
= 19086 1
+ 5 245
* 19089 7026
+ 17 382
* 19091 18422
= 19092 1
+ 64 6117
+ 6100 1434
+ 19094 19095
+ 3791 6096
+ 383 7480
+ 19097 19098
= 19099 1
+ 6117 19095
+ 64 19101
+ 6096 19098
+ 3791 19103
= 19104 11159
+ 6096 10392
+ 383 12476
= 19106 19107
spec 13493 6100 13494
spec 19108 1434 19109
refl 19102
law 19111
subst 19105 19101 19083 19110 19112
+ 19097 1
= 19114 18522
spec 11269 6117 11270
spec 19115 19095 19116
subst 19100 19102 19084 19113 19117
* 5 7026
* 245 7026
+ 19119 19120
* 17 18422
* 382 18422
+ 19122 19123
= 19124 1
+ 19094 19120
+ 19097 19123
= 19127 19114
= 19123 1
+ 835 1505
+ 7342 6851
= 19131 1
+ 6100 1505
+ 383 6851
= 19134 10392
spec 10990 117 10991
refl 19133
law 19137
subst 19135 1505 1434 19136 19138
+ 1 6851
= 19131 19140
refl 19130
law 19142
subst 19141 835 6100 10992 19143
subst 19132 19133 19095 19139 19144
* 382 8
+ 7342 1744
= 19146 19147
* 469 8
+ 15656 2030
= 19149 19150
all 19151
spec 74 245 2980
spec 19152 1 19153
spec 19148 117 19154
subst 19129 19130 19095 19145 19155
refl 19126
law 19157
subst 19128 19120 19095 19156 19158
+ 1 19123
= 19124 19160
= 19122 1
+ 59 6117
+ 69 6096
= 19164 13338
refl 19163
law 19166
subst 19165 59 64 12536 19167
spec 10533 1 10534
spec 72 117 19169
subst 19162 19163 19094 19168 19170
refl 19121
law 19172
subst 19161 19119 19094 19171 19173
subst 19125 19126 19096 19159 19174
* 19091 1
+ 70 1744
= 19176 19177
* 140 1
+ 1104 59
= 19179 19180
all 19181
spec 80 5 2980
spec 19182 245 19183
spec 19178 7026 19184
subst 19093 19121 19096 19175 19185
subst 19093 19096 19084 19118 19186
* 19089 118
* 19091 7079
= 19189 19176
refl 19188
law 19191
subst 19190 118 7026 18500 19192
* 1 7079
= 19086 19194
spec 10624 5 10625
refl 19085
law 19197
subst 19195 1256 19089 19196 19198
subst 19088 19188 19090 19193 19199
subst 19088 19090 19084 19187 19200
subst 19087 19085 19084 19201 19198
+ 6100 6117
+ 64 19203
+ 1434 19204
+ 383 6096
+ 3791 19206
+ 7480 19207
= 19208 1
+ 1434 19203
+ 64 19210
+ 7480 19206
+ 3791 19212
= 19213 11159
= 19212 1
+ 1434 6117
+ 6100 19216
+ 7480 6096
+ 383 19218
= 19219 10392
+ 7480 1
+ 1 7480
= 19221 19222
spec 15 1434 2980
spec 19223 6117 19224
refl 19217
law 19226
subst 19220 19216 19082 19225 19227
+ 7480 10392
+ 383 19221
= 19229 19230
+ 7510 8
+ 7510 1
+ 5 19233
= 19232 19234
all 19235
spec 34 1434 2980
spec 19236 6100 19237
spec 19231 6117 19238
subst 19215 19217 19083 19228 19239
refl 19211
law 19241
subst 19214 19210 19083 19240 19242
+ 7480 11159
+ 3791 19221
= 19244 19245
spec 19236 64 19237
spec 19246 19203 19247
subst 19209 19211 19084 19243 19248
* 1256 1
+ 6117 19250
+ 1434 19251
+ 7480 19072
= 19253 19221
= 19072 1
+ 64 6100
+ 6117 19256
+ 3791 383
+ 6096 19258
= 19259 1
+ 6117 6100
+ 64 19261
+ 6096 383
+ 3791 19263
= 19264 11159
spec 13339 6100 13340
refl 19262
law 19267
subst 19265 19261 19203 19266 19268
spec 18523 6100 18524
subst 19260 19262 19204 19269 19270
= 19072 12476
= 19071 1
* 19089 1
* 19091 5
= 19275 1
+ 59 835
+ 69 7342
= 19278 1
+ 64 835
+ 3791 7342
= 19281 11159
refl 19280
law 19283
subst 19282 835 6100 10992 19284
= 19278 10996
refl 19277
law 19287
subst 19286 59 64 12536 19288
subst 19279 19280 19256 19285 19289
spec 19178 1 19184
subst 19276 19277 19256 19290 19291
= 19071 64
refl 19250
law 19294
subst 19293 1256 19089 19196 19295
subst 19273 19274 19256 19292 19296
refl 19251
law 19298
subst 19272 19250 19256 19297 19299
subst 19255 19257 19204 19271 19300
refl 19252
law 19302
subst 19254 19251 19204 19301 19303
+ 1 19072
= 19073 19305
+ 1505 19251
refl 19307
law 19308
subst 19306 1505 1434 19136 19309
subst 19081 19252 19205 19304 19310
subst 19081 19205 19084 19249 19311
subst 19081 19084 19085 19202 19312
subst 19075 118 17 19080 19313
subst 19065 1256 132 19070 19314
mp 19061 19062 19315
intro 19316
mp 19058 2980 19317
intro 19318
gen 19319
mp 121 2980 19320
intro 19321
dne 19322
mp 19053 2980 19323
intro 19324
gen 19325
mp 136 2980 19326
intro 19327
dne 19328
intro 19329
intro 19330
gen 19331
gen 19332
gen 19333
gen 19334
mp 163 19049 19335
intro 19336
+ 6989 1
= 19338 138
imp 19339 89
all 19340
imp 19341 89
+ 1508 1
= 19343 6989
imp 19344 89
all 19345
imp 19346 89
+ 6989 8
= 19348 138
spec 19345 8 2980
+ 1508 18
= 19351 7026
+ 10310 1
= 19351 19353
= 19351 1
+ 5 7052
+ 1 19356
+ 1256 118
+ 10310 7079
= 1 19359
= 19359 1
+ 19089 7026
+ 19091 18422
= 19363 1
+ 1 7052
+ 5 19365
spec 32 7052 10779
+ 245 7026
+ 5 19368
+ 382 18422
+ 17 19370
= 19371 25
= 19370 1
+ 1 6989
+ 5 1508
= 19375 8
spec 10624 117 10625
refl 19374
law 19378
subst 19376 6989 7052 19377 19379
+ 469 8
+ 5 1984
= 19381 19382
all 19383
spec 34 245 2980
spec 19384 1 19385
spec 7017 117 19386
subst 19373 19374 19365 19380 19387
refl 19369
law 19389
subst 19372 19368 19365 19388 19390
+ 19091 1
+ 17 1695
= 19392 19393
spec 10422 245 10423
spec 19394 7026 19395
subst 19364 19369 19366 19391 19396
subst 19364 19366 19357 19367 19397
+ 19089 118
+ 19091 7079
= 19400 19392
refl 19399
law 19402
subst 19401 118 7026 18500 19403
+ 1 7079
= 19359 19405
refl 19358
law 19407
subst 19406 1256 19089 19196 19408
subst 19361 19399 19362 19404 19409
subst 19361 19362 19357 19398 19410
subst 19360 19358 19357 19411 19408
+ 7052 13
+ 132 382
+ 19414 10474
= 19415 1
+ 1 19089
+ 117 19417
+ 5 19091
+ 132 19419
= 19420 1
+ 117 19089
+ 1 19422
+ 132 19091
+ 5 19424
= 19425 8
+ 132 25
= 19427 19001
spec 10921 5 10922
spec 19428 245 19429
refl 19423
law 19431
subst 19426 19422 19356 19430 19432
spec 7062 19089 10929
subst 19421 19423 19357 19433 19434
+ 245 13
+ 117 19436
+ 382 10474
+ 132 19438
= 19439 133
= 19438 1
+ 1 1256
+ 5 10310
= 19443 8
refl 19442
law 19445
subst 19444 1256 19089 19196 19446
spec 7017 5 19386
subst 19441 19442 19417 19447 19448
refl 19437
law 19450
subst 19440 19436 19417 19449 19451
+ 19414 1
+ 132 1695
= 19453 19454
+ 1256 1
= 19456 10918
all 19457
spec 23 117 2980
spec 19458 245 19459
spec 19455 13 19460
subst 19416 19437 19418 19452 19461
subst 19416 19418 19357 19435 19462
+ 7052 8
+ 19414 18
= 19465 19453
refl 19464
law 19467
subst 19466 8 13 10721 19468
+ 1 18
= 19351 19470
refl 19348
law 19472
subst 19471 6989 7052 19377 19473
subst 19355 19464 19413 19469 19474
subst 19355 19413 19357 19463 19475
subst 19355 19357 19358 19412 19476
subst 19354 118 17 19080 19477
subst 19352 1256 132 19070 19478
mp 19349 19350 19479
intro 19480
mp 19347 2980 19481
intro 19482
gen 19483
mp 121 2980 19484
intro 19485
dne 19486
mp 19342 2980 19487
intro 19488
gen 19489
mp 136 2980 19490
intro 19491
dne 19492
intro 19493
intro 19494
gen 19495
gen 19496
gen 19497
gen 19498
mp 150 19337 19499
intro 19500
= 7060 17
spec 4786 8 2980
+ 245 18
= 19504 1
= 19504 13
= 1 8660
subst 19507 7079 117 2980 8786
refl 117
law 19509
subst 974 117 7079 19508 19510
+ 1 18422
+ 8660 5
= 1 19513
= 19513 1
+ 8954 5
= 19516 1
+ 5 10468
spec 32 132 10779
+ 17 1256
= 19520 25
spec 7006 1 7007
refl 7061
law 19523
subst 19521 133 10468 19522 19524
+ 8954 1
+ 17 783
= 19526 19527
spec 10422 132 10423
spec 19528 1 19529
subst 19517 7061 19518 19525 19530
subst 19517 19518 19512 19519 19531
= 19513 13
spec 7006 5 7007
refl 7080
law 19535
subst 19533 7079 18422 19534 19536
subst 19515 19023 19512 19532 19537
subst 19514 7080 19512 19538 19536
+ 132 13
+ 245 10474
= 19541 1
+ 5 8660
= 19543 8
refl 19405
law 19545
subst 19544 7079 18422 19534 19546
spec 7018 1 7019
spec 10920 5 19548
subst 19542 19405 19512 19547 19549
= 19504 783
refl 7060
law 19552
subst 19551 8 13 10721 19553
subst 19505 19540 19512 19550 19554
subst 19505 19512 7080 19539 19555
subst 19506 7079 117 19511 19556
subst 19505 118 17 19080 19557
mp 19502 19503 19558
intro 19559
mp 4788 2980 19560
intro 19561
gen 19562
mp 121 2980 19563
intro 19564
dne 19565
mp 1608 2980 19566
intro 19567
gen 19568
mp 121 2980 19569
intro 19570
dne 19571
intro 19572
intro 19573
gen 19574
gen 19575
gen 19576
mp 131 19501 19577
intro 19578
= 13049 1
spec 111 0 2980
= 6752 1
subst 19582 5 1 2980 13053
mp 19580 19581 19583
intro 19584
intro 19585
gen 19586
gen 19587
mp 116 19579 19588
intro 19589
= 13074 198
spec 105 51 2980
= 1 6
subst 19593 198 435 13093 18816
subst 13078 435 198 19594 13076
mp 19591 19592 19595
intro 19596
gen 19597
mp 108 19590 19598
intro 19599
spec 100 1 2980
spec 3 1 2980
mp 3 19601 19602
intro 19603
gen 19604
mp 103 19600 19605
intro 19606
= 13079 1
spec 95 0 2980
mp 19608 19609 13083
intro 19610
gen 19611
mp 98 19607 19612
intro 19613
spec 90 1 2980
mp 56 19615 11054
intro 19616
gen 19617
mp 93 19614 19618
intro 19619
* 69 198
* 17 226
= 19621 19622
imp 84 19623
all 19624
* 59 0
* 1 0
* 5 19627
= 19626 19628
ind 84
* 69 0
= 19631 1
* 5 0
= 4447 70
= 1 19633
mul0 1
law 19636
refl 19627
law 19638
subst 19635 19627 0 19637 19639
refl 19633
law 19641
subst 19634 0 19627 19640 19642
= 1 4447
mul0 5
law 19645
subst 19644 19633 0 19646 19642
subst 3158 19633 19628 19643 19647
mul0 59
law 19649
subst 19632 0 19628 19648 19650
mp 19629 19630 19651
* 924 6
= 19653 1
+ 82 69
* 924 5
+ 19656 924
= 19657 1
+ 83 69
+ 13743 924
= 19660 1
+ 59 5
* 17 19662
+ 69 17
* 117 19664
= 19665 1104
= 1 18396
mulS 5 1
law 19668
refl 226
law 19670
subst 19667 226 19662 19669 19671
refl 19663
law 19673
subst 19666 19662 226 19672 19674
= 1 19665
* 117 960
+ 13743 1104
= 19677 19678
spec 11335 59 11336
spec 19679 5 19680
subst 19676 19663 19659 19681 19674
subst 19661 19663 19622 19675 19682
= 19657 12832
refl 19655
law 19685
subst 19684 82 83 2980 19686
subst 19658 19659 19622 19683 19687
mulS 69 1
law 19689
subst 19654 19655 19622 19688 19690
intro 19691
gen 19692
mp 19625 19652 19693
gen 19694
gen 19695
mp 87 19620 19696
intro 19697
+ 117 17
* 19699 5
= 19700 1
* 1 18
* 5 19699
= 19703 1
+ 822 64
+ 6117 3791
= 19706 1
+ 70 64
+ 153 3791
= 19709 938
spec 66 1 2980
spec 65 5 19711
refl 19708
law 19713
subst 19710 64 59 19712 19714
= 19706 18476
spec 65 17 19711
refl 19705
law 19718
subst 19716 822 70 19717 19719
subst 19707 19708 77 19715 19720
* 5 118
+ 6117 59
= 19722 19723
spec 73 17 10569
spec 19724 5 19725
subst 19704 19705 77 19721 19726
* 19699 1
* 1 19699
= 19728 19729
spec 66 18 2980
spec 19730 1 19731
subst 19701 19702 77 19727 19732
gen 19733
gen 19734
gen 19735
mp 81 19698 19736
intro 19737
* 17 18601
+ 69 225
= 19739 19740
imp 72 19741
all 19742
* 5 13079
+ 59 19633
= 19744 19745
ind 72
* 17 13049
= 19748 1
= 69 1
+ 59 0
+ 69 0
= 19752 960
refl 19751
law 19754
subst 19753 0 19633 19647 19755
= 1 19752
add0 59
law 19758
subst 19757 19751 59 19759 19755
subst 19750 19751 19745 19756 19760
= 19748 70
refl 19744
law 19763
subst 19762 13079 1 13083 19764
subst 19749 59 19745 19761 19765
mp 19746 19747 19766
* 117 18617
= 19768 1
* 17 9
* 117 18615
= 19771 1
+ 68 17
* 117 18
+ 19774 117
= 19775 1
+ 71 17
+ 924 153
+ 19778 117
= 19779 1
+ 70 17
+ 69 19781
+ 153 117
+ 924 19783
= 19784 925
mulS 17 1
law 19786
subst 18317 225 19781 19787 18319
refl 19782
law 19789
subst 19785 19781 225 19788 19790
+ 19778 1
+ 924 938
= 19792 19793
+ 15600 1
+ 886 8
= 19795 19796
all 19797
spec 23 69 2980
spec 19798 70 19799
spec 19794 17 19800
subst 19780 19782 19740 19791 19801
= 19775 7026
refl 19773
law 19804
subst 19803 68 71 2980 19805
subst 19776 19777 19740 19802 19806
mulS 17 8
law 19808
subst 19772 19773 19740 19807 19809
= 19768 1104
refl 19739
law 19812
subst 19811 18601 9 18620 19813
subst 19769 19770 19740 19810 19814
intro 19815
gen 19816
mp 19743 19767 19817
gen 19818
gen 19819
mp 75 19738 19820
intro 19821
= 226 17186
imp 65 19823
all 19824
= 19627 48
ind 65
= 19633 1
subst 4372 48 0 4370 4374
subst 19828 0 48 19829 19637
mp 19826 19827 19830
= 18396 1
= 19664 1
+ 64 5
* 6 17
= 1 19835
spec 62 1 2980
spec 61 5 19837
refl 17186
law 19839
subst 19836 17186 19834 19838 19840
= 19664 42
refl 19662
law 19843
subst 19842 59 64 2980 19844
subst 19833 19834 17186 19841 19845
subst 19832 19662 17186 19846 19669
intro 19847
gen 19848
mp 19825 19831 19849
gen 19850
mp 67 19822 19851
intro 19852
* 6 198
+ 226 198
= 19854 19855
imp 61 19856
all 19857
+ 19627 0
= 17326 19859
ind 61
= 17330 1
+ 19633 0
= 1 19863
add0 19627
law 19865
refl 19859
law 19867
subst 19864 19859 19627 19866 19868
subst 3158 19627 19859 19869 19640
subst 19862 0 19859 19870 17334
mp 19860 19861 19871
* 173 6
= 19873 1
+ 13303 173
= 19875 1
+ 60 6
+ 69 5
+ 19878 173
= 19879 1
+ 60 5
s 19881
+ 19878 17
s 19883
= 19884 1
+ 19662 1
s 19886
+ 19664 5
s 19888
= 19889 1
+ 19662 198
+ 19664 6
= 19892 18841
refl 19891
law 19894
subst 19893 19662 226 19672 19895
= 1 19892
addS 19662 1
law 19898
subst 19897 19891 19887 19899 19895
subst 19890 19891 19855 19896 19900
= 19884 198
+ 19878 1
+ 960 5
= 19903 19904
+ 1239 1
+ 925 5
= 19906 19907
all 19908
spec 29 59 2980
spec 19909 1 19910
spec 19905 5 19911
refl 19882
law 19913
subst 19902 19881 19886 19912 19914
subst 19885 19887 19855 19901 19915
addS 60 5
law 19917
subst 19880 19882 19855 19916 19918
= 19875 18845
subst 19920 58 60 2980 17454
subst 19876 19877 19855 19919 19921
mulS 6 1
law 19923
subst 19874 17452 19855 19922 19924
intro 19925
gen 19926
mp 19858 19872 19927
gen 19928
mp 63 19853 19929
intro 19930
= 3315 198
imp 56 19932
all 19933
* 51 0
= 19935 0
ind 56
mul0 51
law 19938
mp 19936 19937 19939
* 51 6
= 19941 1
+ 55 51
+ 363 51
= 19944 1
+ 55 0
s 19946
+ 363 0
s 19948
= 19949 1
s 55
= 364 198
refl 19951
law 19953
subst 19952 55 1 2980 19954
= 19949 198
add0 55
law 19957
refl 19947
law 19959
subst 19956 19946 55 19958 19960
subst 19950 19951 198 19955 19961
addS 55 0
law 19963
subst 19945 19947 198 19962 19964
mulS 51 1
law 19966
subst 19942 19943 198 19965 19967
intro 19968
gen 19969
mp 19934 19940 19970
mp 57 19931 19971
intro 19972
= 10516 1
+ 19627 1
+ 19633 5
= 19976 1
= 19976 13
refl 19975
law 19979
subst 19978 19627 0 19637 19980
subst 19977 2 1 19602 19981
mulS 1 0
law 19983
subst 19974 19975 1 19982 19984
gen 19985
mp 54 19973 19986
intro 19987
* 0 198
= 19989 0
imp 49 19990
all 19991
* 0 0
= 19993 0
ind 49
mul0 0
law 19996
mp 19994 19995 19997
* 0 6
= 19999 1
+ 48 0
+ 4371 0
= 20002 1
add0 48
law 20004
subst 20003 48 0 2980 20005
mulS 0 1
law 20007
subst 20000 20001 0 20006 20008
intro 20009
gen 20010
mp 19992 19998 20011
mp 50 19988 20012
intro 20013
= 118 25
imp 20015 15598
= 133 8
imp 20017 4628
all 20018
spec 40 17 2980
spec 20019 5 20020
spec 20016 1 20021
= 140 1
= 18898 1
spec 14 5 13075
subst 20024 13 8 20025 2980
subst 20023 42 8 20026 18934
mp 36 20022 20027
intro 20028
gen 20029
gen 20030
gen 20031
mp 47 20014 20032
intro 20033
+ 17 198
= 20035 18601
imp 20036 37
imp 38 20037
all 20038
= 13049 13079
imp 20040 109
ind 38
subst 19582 13079 1 13083 2980
subst 903 13049 1 20043 18857
intro 20044
mp 20041 20042 20045
= 18893 9
inj 25 8
law 20048
+ 117 6
= 20050 1
subst 20051 18601 9 18620 2980
= 1 20050
addS 17 1
law 20054
refl 20035
law 20056
subst 20053 20035 18893 20055 20057
subst 18896 20035 9 20052 20058
mp 20047 20049 20059
mp 36 2980 20060
intro 20061
intro 20062
gen 20063
mp 20039 20046 20064
gen 20065
gen 20066
mp 41 20034 20067
intro 20068
+ 117 18
= 20070 1
+ 19699 5
= 20072 1
+ 10474 1
+ 17 117
+ 20075 1
= 20076 11186
spec 10422 17 10423
spec 20077 1 20078
= 20072 13
spec 7027 5 7028
refl 19
law 20082
subst 20080 18 10474 20081 20083
subst 20073 20074 31 20079 20084
= 1 20072
+ 19699 1
= 20087 11185
spec 7082 5 7083
spec 20088 1 20089
subst 20086 19 20 20090 20083
subst 20071 19 31 20085 20091
gen 20092
gen 20093
gen 20094
mp 35 20069 20095
intro 20096
+ 17 13
+ 140 17
= 1 20099
spec 7082 1 7083
spec 10421 5 20101
refl 26
law 20103
subst 20100 26 20098 20102 20104
= 20070 118
refl 20
law 20107
subst 20106 8 13 10721 20108
subst 20071 20098 26 20105 20109
subst 20073 20 26 20110 20090
gen 20111
gen 20112
gen 20113
mp 30 20097 20114
intro 20115
+ 18 198
+ 17 18601
= 20117 20118
imp 21 20119
all 20120
+ 8 0
+ 5 13079
= 20122 20123
ind 21
+ 18 0
= 20126 1
= 18 25
= 1 13049
refl 13079
law 20130
subst 20129 13079 1 13083 20131
refl 8
law 20133
subst 20128 1 13079 20132 20134
add0 8
law 20136
subst 20127 8 20123 20135 20137
mp 20124 20125 20138
+ 19699 6
= 20140 1
s 19
s 20072
= 20143 1
s 20
s 20070
= 20146 1
+ 17 9
+ 117 18615
= 20149 118
refl 20148
law 20151
subst 20150 9 18601 18623 20152
= 1 20149
addS 17 8
law 20155
subst 20154 20148 20145 20156 20152
subst 20147 20148 20118 20153 20157
= 20143 198
refl 20142
law 20160
subst 20159 19 20 2980 20161
subst 20144 20145 20118 20158 20162
addS 18 1
law 20164
subst 20141 20142 20118 20163 20165
intro 20166
gen 20167
mp 20121 20139 20168
gen 20169
gen 20170
mp 24 20116 20171
intro 20172
= 18601 13021
imp 14 20174
all 20175
= 13079 2
ind 14
+ 0 5
= 1 20179
refl 2
law 20181
subst 20180 2 1 19602 20182
subst 19580 1 2 20183 13083
mp 20177 20178 20184
s 13
= 1 13024
spec 11 1 2980
spec 10 5 20188
subst 20187 13021 20186 20189 13095
= 18615 198
refl 9
law 20192
subst 20191 8 13 2980 20193
subst 18616 20186 13021 20190 20194
subst 18853 9 13021 20195 18620
intro 20196
gen 20197
mp 20176 20185 20198
gen 20199
mp 16 20173 20200
intro 20201
+ 6 198
s 18601
= 20203 20204
imp 10 20205
all 20206
+ 198 0
= 20208 13080
ind 10
+ 6 0
= 20211 1
subst 18797 1 13079 20132 18816
add0 198
law 20214
subst 20212 198 13080 20213 20215
mp 20209 20210 20216
+ 173 6
= 20218 1
s 7
s 13027
= 20221 1
s 9
s 18615
= 20224 198
refl 20223
law 20226
subst 20225 9 18601 18623 20227
= 20221 198
refl 20220
law 20230
subst 20229 7 9 2980 20231
subst 20222 20223 20204 20228 20232
addS 6 1
law 20234
subst 20219 20220 20204 20233 20235
intro 20236
gen 20237
mp 20207 20217 20238
gen 20239
mp 12 20202 20240
intro 20241
+ 0 198
= 20243 198
imp 3 20244
all 20245
+ 0 0
= 20247 0
ind 3
add0 0
law 20250
mp 20248 20249 20251
+ 0 6
= 20253 1
s 2
s 20179
= 20256 198
refl 20255
law 20258
subst 20257 2 1 2980 20259
addS 0 1
law 20261
subst 20254 20255 198 20260 20262
intro 20263
gen 20264
mp 20246 20252 20265
mp 4 20242 20266"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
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
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 11 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n3) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((n5 * n6) + n7) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n6 = (Nat.succ 0))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n2)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n3)))))))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)))))))) ∧ ((n8 * n7) = n3))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n3 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → False) → (n4 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n5)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) ∧ (((n5 * n6) + n7) = n2))))) → (n6 = (Nat.succ 0))))))))))))))) :=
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
