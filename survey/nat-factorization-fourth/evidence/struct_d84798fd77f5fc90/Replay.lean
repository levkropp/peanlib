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
z
= 0 1
bot
imp 2 3
s 1
s 5
v n0
+ 6 7
v n3
= 8 9
imp 10 3
all 11
imp 12 3
v n1
* 14 7
v n4
= 15 16
imp 17 3
all 18
imp 19 3
= 7 5
imp 21 3
= 7 9
imp 22 23
imp 20 24
all 25
imp 26 3
imp 13 27
imp 28 3
+ 16 7
= 30 5
imp 31 3
all 32
imp 33 3
imp 34 2
= 16 1
imp 36 2
* 5 14
s 38
= 8 39
imp 40 3
all 41
imp 42 3
* 7 39
+ 44 5
= 0 45
imp 46 3
all 47
imp 48 3
imp 49 3
imp 43 50
imp 51 3
s 0
+ 53 7
v n8
= 54 55
imp 56 3
all 57
imp 58 3
s 14
+ 60 7
* 53 9
s 62
= 61 63
imp 64 3
all 65
imp 66 3
* 7 63
+ 68 14
= 16 69
imp 70 3
all 71
imp 72 3
imp 73 3
imp 67 74
imp 75 3
v n9
* 14 77
s 78
+ 79 7
s 53
* 81 9
s 82
= 80 83
imp 84 3
all 85
imp 86 3
* 7 83
+ 88 78
= 16 89
imp 90 3
all 91
imp 92 3
imp 93 3
imp 87 94
imp 95 3
imp 76 96
imp 59 97
all 98
all 99
s 9
+ 101 7
v n6
s 103
* 104 14
s 105
= 102 106
imp 107 3
all 108
imp 109 3
* 7 106
+ 111 9
= 0 112
imp 113 3
all 114
imp 115 3
imp 116 3
imp 110 117
imp 118 3
imp 119 3
imp 100 120
imp 121 3
imp 122 3
imp 52 123
imp 124 3
imp 125 3
all 126
imp 127 3
imp 128 3
all 129
imp 130 3
* 7 14
v n5
= 132 133
imp 134 3
imp 131 135
imp 136 3
imp 137 3
all 138
imp 139 3
= 8 16
imp 141 3
all 142
imp 143 3
imp 36 3
* 16 7
= 146 14
imp 147 3
all 148
imp 149 3
imp 150 3
imp 145 151
imp 144 152
imp 153 3
imp 140 154
imp 155 3
imp 156 3
imp 37 157
imp 158 3
imp 159 3
imp 35 160
imp 161 3
imp 162 3
all 163
imp 164 3
imp 29 165
imp 29 3
= 14 1
imp 167 168
imp 169 3
imp 166 170
imp 171 3
imp 34 168
* 133 16
= 174 1
imp 175 168
v n7
= 54 177
imp 178 3
all 179
imp 180 3
imp 181 97
all 182
all 183
s 133
* 185 14
s 186
= 102 187
imp 188 3
all 189
imp 190 3
* 7 187
+ 192 9
= 0 193
imp 194 3
all 195
imp 196 3
imp 197 3
imp 191 198
imp 199 3
imp 200 3
imp 184 201
imp 202 3
imp 203 3
imp 52 204
imp 205 3
imp 206 3
all 207
imp 208 3
imp 209 3
all 210
imp 211 3
* 103 133
= 132 213
imp 214 3
imp 212 215
imp 216 3
imp 217 3
all 218
imp 219 3
imp 175 3
imp 221 151
imp 144 222
imp 223 3
imp 220 224
imp 225 3
imp 226 3
imp 176 227
imp 228 3
imp 229 3
imp 173 230
imp 231 3
imp 232 3
all 233
imp 234 3
imp 29 235
= 7 1
imp 167 237
imp 238 3
imp 236 239
imp 240 3
+ 0 7
= 242 14
imp 243 3
all 244
imp 245 3
imp 241 246
imp 172 247
all 248
all 249
imp 4 250
all 251
all 252
all 253"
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
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
= 174 0
imp 253 89
all 254
imp 255 89
* 173 117
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 132 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n5
* 5 272
s 273
+ 274 1
s 173
* 276 117
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 132 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 271 291
imp 256 292
all 293
all 294
imp 252 89
imp 295 296
imp 297 89
imp 298 89
imp 252 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
+ 51 1
= 309 6
imp 310 89
all 311
imp 312 89
all 313
= 309 17
imp 315 89
all 316
imp 317 89
= 309 5
imp 319 89
all 320
imp 321 89
= 309 69
imp 323 89
all 324
imp 325 89
imp 322 326
imp 318 327
all 328
all 329
* 117 1
= 331 17
imp 332 89
all 333
imp 334 89
= 331 69
imp 336 89
all 337
imp 338 89
imp 335 339
all 340
all 341
all 342
imp 178 113
all 344
all 345
= 25 69
imp 347 89
all 348
imp 349 89
imp 322 350
all 351
all 352
= 8 117
imp 354 89
all 355
imp 356 89
= 59 17
imp 358 89
all 359
imp 360 89
imp 357 361
imp 322 362
all 363
imp 126 89
imp 364 365
imp 366 89
imp 367 89
imp 322 368
imp 369 89
imp 370 89
all 371
imp 372 89
all 373
all 374
s 117
= 7 376
imp 377 89
all 378
imp 379 89
* 376 1
+ 381 5
= 382 17
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 389 89
all 390
imp 391 89
all 392
all 393
* 258 1
+ 395 5
= 396 132
imp 397 89
all 398
imp 399 89
imp 400 89
imp 262 401
imp 402 89
imp 403 271
all 404
all 405
all 406
all 407
imp 271 89
all 409
imp 410 89
all 411
all 412
all 413
imp 322 202
all 415
* 5 5
* 5 417
s 418
= 58 419
imp 420 89
all 421
imp 422 89
imp 322 423
all 424
* 117 17
* 426 59
* 153 70
= 427 428
all 429
all 430
all 431
all 432
= 309 132
imp 434 89
all 435
imp 436 89
= 8 132
imp 438 89
all 439
imp 440 89
= 59 272
imp 442 89
all 443
imp 444 89
imp 441 445
imp 322 446
all 447
= 25 117
imp 449 89
all 450
imp 451 89
= 7 17
imp 453 89
all 454
imp 455 89
* 173 272
s 457
* 458 5
* 376 272
s 460
* 461 1
s 462
= 459 463
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 456 470
imp 452 471
imp 448 472
imp 437 473
all 474
all 475
all 476
all 477
s 70
* 5 479
+ 480 1
* 17 481
s 482
s 69
* 484 479
= 483 485
all 486
all 487
all 488
= 59 117
imp 490 89
all 491
imp 492 89
imp 209 493
imp 322 494
all 495
= 7 117
imp 497 89
all 498
imp 499 89
* 6 132
s 501
* 502 1
* 376 132
s 504
* 505 17
s 506
= 503 507
imp 508 89
all 509
imp 510 89
imp 500 511
all 512
imp 513 89
all 514
imp 515 89
imp 496 516
imp 318 517
all 518
all 519
s 381
+ 426 5
* 521 522
+ 17 523
* 1 522
+ 525 17
* 526 376
+ 527 5
= 524 528
all 529
all 530
all 531
all 532
= 174 505
imp 534 89
all 535
imp 536 89
* 1 505
+ 538 17
= 272 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
* 505 1
= 547 5
imp 548 89
all 549
imp 550 89
+ 272 5
= 552 539
imp 553 89
all 554
imp 555 89
imp 556 89
imp 537 557
imp 558 89
imp 551 559
imp 546 560
all 561
all 562
all 563
all 564
all 565
= 309 117
imp 567 89
all 568
imp 569 89
= 59 132
imp 571 89
all 572
imp 573 89
imp 357 574
imp 322 575
all 576
= 5 539
imp 578 89
all 579
imp 580 89
imp 581 89
imp 537 582
imp 583 89
= 174 272
imp 585 89
all 586
imp 587 89
v n6
* 173 589
s 590
= 7 591
imp 592 89
all 593
imp 594 89
v n7
* 1 591
+ 597 5
= 596 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 595 603
imp 604 89
= 117 598
imp 606 89
all 607
imp 608 89
imp 609 89
imp 595 610
imp 611 89
imp 605 612
imp 588 613
all 614
all 615
imp 616 89
imp 584 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 357 622
imp 577 623
imp 570 624
all 625
all 626
all 627
all 628
imp 271 441
all 630
all 631
all 632
all 633
imp 205 456
all 635
all 636
s 132
+ 638 1
s 272
= 639 640
imp 641 89
all 642
imp 643 89
* 638 5
+ 645 117
= 646 272
* 638 1
+ 648 17
= 649 272
imp 650 209
imp 647 651
imp 644 652
all 653
all 654
all 655
all 656
all 657
all 658
= 174 376
imp 660 89
all 661
imp 662 89
+ 381 17
= 664 132
imp 665 89
all 666
imp 667 89
imp 668 89
imp 663 669
imp 670 89
= 382 132
imp 672 89
all 673
imp 674 89
imp 675 89
imp 380 676
imp 677 89
imp 678 109
imp 671 679
all 680
all 681
all 682
all 683
imp 271 403
all 685
all 686
all 687
all 688
= 7 505
imp 690 89
all 691
imp 692 89
+ 538 5
= 272 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 693 699
imp 700 89
imp 701 109
imp 546 702
all 703
all 704
all 705
all 706
all 707
= 133 5
imp 709 89
all 710
imp 711 89
* 173 132
s 713
= 7 714
imp 715 89
all 716
imp 717 89
* 1 714
+ 719 5
= 117 720
imp 721 89
all 722
imp 723 89
imp 724 89
imp 718 725
imp 726 89
imp 605 727
imp 588 728
all 729
all 730
imp 731 89
all 732
imp 733 89
imp 712 734
imp 364 735
imp 322 736
all 737
all 738
all 739
all 740
+ 376 1
s 645
= 742 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 117
= 17 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
= 174 589
imp 757 89
all 758
imp 759 89
* 173 596
s 761
= 7 762
imp 763 89
all 764
imp 765 89
v n8
* 1 762
+ 768 5
= 767 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 766 774
imp 775 89
imp 776 271
imp 760 777
all 778
all 779
imp 780 89
imp 756 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
all 789
all 790
all 791
all 792
* 173 767
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n9
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 605
imp 588 810
all 811
all 812
= 174 117
imp 814 89
all 815
imp 816 89
= 272 720
imp 818 89
all 819
imp 820 89
imp 821 89
imp 718 822
imp 823 89
imp 824 605
imp 817 825
imp 813 826
all 827
all 828
all 829
all 830
all 831
all 832
all 833
* 5 596
s 835
+ 836 1
= 837 278
imp 838 89
all 839
imp 840 89
+ 283 835
= 132 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 841 847
imp 848 89
imp 271 849
imp 760 850
all 851
all 852
imp 756 89
imp 853 854
imp 855 89
imp 856 89
imp 252 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
s 589
= 174 866
imp 867 89
all 868
imp 869 89
imp 870 850
all 871
all 872
* 117 272
s 874
+ 875 1
s 638
* 877 5
s 878
= 876 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 874
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 873 893
imp 894 89
imp 895 89
imp 252 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 865 904
all 905
all 906
all 907
imp 865 89
all 909
imp 910 89
all 911
all 912
= 70 5
imp 914 89
all 915
imp 916 89
= 331 5
imp 918 89
all 919
imp 920 89
imp 917 921
imp 335 922
all 923
all 924
all 925
* 5 589
s 927
+ 928 1
= 929 278
imp 930 89
all 931
imp 932 89
+ 283 927
= 132 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 933 939
imp 940 89
imp 271 941
imp 256 942
all 943
all 944
= 742 239
imp 946 89
all 947
imp 948 89
+ 244 117
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 957 89
imp 945 958
imp 959 89
imp 960 89
imp 252 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
= 1 51
imp 969 970
all 971
all 972
= 742 879
imp 974 89
all 975
imp 976 89
+ 884 117
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 873 986
imp 987 89
imp 988 89
imp 252 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 174 596
imp 998 89
all 999
imp 1000 89
* 5 767
s 1002
+ 1003 1
= 1004 278
imp 1005 89
all 1006
imp 1007 89
+ 283 1002
= 132 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 271 1016
imp 1001 1017
all 1018
all 1019
* 640 5
s 1021
= 742 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 117
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 1035 89
imp 1020 1036
imp 1037 89
imp 1038 89
imp 252 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
* 1 117
= 5 1048
imp 1049 89
imp 1047 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 997 1055
all 1056
all 1057
all 1058
= 639 1022
imp 1060 89
all 1061
imp 1062 89
+ 1027 132
= 17 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 1071 89
imp 1020 1072
imp 1073 89
imp 1074 89
imp 252 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1047 109
imp 1083 1084
all 1085
all 1086
all 1087
all 1088
* 5 800
s 1090
+ 1091 1
= 1092 278
imp 1093 89
all 1094
imp 1095 89
+ 283 1090
= 132 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 271 1104
imp 760 1105
all 1106
all 1107
imp 1108 854
imp 1109 89
imp 1110 89
imp 252 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
+ 767 589
= 174 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 1105
all 1125
all 1126
* 272 117
s 1128
+ 1129 1
+ 589 132
s 1131
* 1132 5
s 1133
= 1130 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 1128
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 89
imp 1127 1148
imp 1149 89
imp 1150 89
imp 252 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1119 1159
all 1160
all 1161
imp 865 1162
all 1163
all 1164
all 1165
= 174 767
imp 1167 89
all 1168
imp 1169 89
imp 1170 1105
all 1171
all 1172
* 866 5
s 1174
= 639 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 132
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1173 1189
imp 1190 89
imp 1191 89
imp 252 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1001 1105
all 1201
all 1202
imp 1203 1036
imp 1204 89
imp 1205 89
imp 252 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 917
imp 1200 1215
imp 137 1216
all 1217
all 1218
all 1219
all 1220
all 1221
= 17 0
imp 1223 89
* 426 1
= 1225 153
imp 1226 89
all 1227
imp 1228 89
imp 1229 917
imp 1224 1230
all 1231
all 1232
all 1233
= 237 272
imp 1235 89
all 1236
imp 1237 89
v n10
* 5 1239
s 1240
+ 1241 1
= 1242 278
imp 1243 89
all 1244
imp 1245 89
+ 283 1240
= 132 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1246 1252
imp 1253 89
imp 271 1254
imp 1001 1255
all 1256
all 1257
imp 1258 1036
imp 1259 89
imp 1260 89
imp 252 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 64 117
imp 1269 1270
all 1271
* 272 1
= 1273 5
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
= 174 800
imp 1279 89
all 1280
imp 1281 89
imp 1282 1255
all 1283
all 1284
s 596
* 1286 5
s 1287
= 742 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 117
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1285 1302
imp 1303 89
imp 1304 89
imp 252 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 574
all 1314
= 133 17
imp 1316 89
all 1317
imp 1318 89
imp 1315 1319
imp 1319 1315
imp 1321 89
imp 1320 1322
imp 1323 89
imp 1278 1324
imp 1272 1325
imp 1224 1326
imp 1238 1327
all 1328
all 1329
all 1330
all 1331
all 1332
+ 272 1
= 1334 51
imp 1335 89
all 1336
imp 1337 89
imp 1338 1223
= 117 0
imp 1340 1223
imp 1170 1255
all 1342
all 1343
= 742 1175
imp 1345 89
all 1346
imp 1347 89
+ 1180 117
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1344 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
* 1 17
= 1369 132
imp 1370 89
imp 1368 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1340 89
= 1273 17
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1377 1382
imp 1238 1383
imp 1384 89
imp 1376 1385
imp 1386 89
imp 1387 89
imp 1341 1388
imp 1389 89
imp 1390 89
imp 1339 1391
imp 1392 89
imp 1214 1270
imp 1393 1394
all 1395
all 1396
all 1397
all 1398
all 1399
= 133 51
imp 1401 89
all 1402
imp 1403 89
= 5 0
imp 1404 1405
imp 1223 1405
imp 1270 89
imp 1214 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 237 132
imp 1414 89
all 1415
imp 1416 89
* 132 1
= 1418 5
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1224 1423
imp 1417 1424
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 1407 1429
imp 1430 89
imp 1431 89
imp 1406 1432
imp 1433 89
all 1394
imp 1434 1435
all 1436
all 1437
all 1438
all 1439
imp 1434 1425
all 1441
all 1442
all 1443
all 1444
= 639 117
imp 1446 89
all 1447
imp 1448 89
s 151
+ 1450 1
= 1451 153
imp 1452 89
all 1453
imp 1454 89
imp 113 1455
imp 318 1456
imp 1449 1457
all 1458
all 1459
all 1460
all 1461
imp 1434 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
all 1468
all 1469
= 237 117
imp 1471 89
all 1472
imp 1473 89
imp 1047 361
all 1475
imp 1338 1405
imp 1269 1408
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1224 1278
imp 1238 1483
imp 1484 89
imp 1482 1485
imp 1486 89
imp 1487 89
imp 1407 1488
imp 1489 89
imp 1490 89
imp 1477 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 126
all 1497
imp 1476 1498
imp 1498 1476
imp 1500 89
imp 1499 1501
imp 1502 89
imp 197 1503
imp 1474 1504
all 1505
all 1506
all 1507
imp 970 89
= 1 117
imp 1509 1510
imp 574 1511
all 1512
imp 1513 89
imp 1474 1514
imp 1515 89
imp 1404 1223
= 132 0
imp 1518 1223
imp 1173 1357
imp 1520 89
imp 1521 89
imp 252 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
= 64 272
imp 1531 89
imp 1530 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1518 89
imp 1538 1423
imp 1417 1539
imp 1540 89
imp 1537 1541
imp 1542 89
imp 1543 89
imp 1519 1544
imp 1545 89
imp 1546 89
imp 1517 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1516 1552
imp 1516 89
imp 1554 1405
imp 1555 89
imp 1553 1556
imp 1557 89
imp 865 574
imp 1558 1559
all 1560
all 1561
all 1562
all 1563
imp 1405 89
= 59 589
imp 1566 89
all 1567
imp 1568 89
= 1 272
imp 1509 1570
imp 1569 1571
all 1572
imp 1573 89
imp 1238 1574
imp 1575 89
+ 589 1
= 1577 51
imp 1578 89
all 1579
imp 1580 89
imp 1581 1223
v n11
* 5 1583
s 1584
+ 1585 1
= 1586 278
imp 1587 89
all 1588
imp 1589 89
+ 283 1584
= 132 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1590 1596
imp 1597 89
imp 271 1598
imp 1170 1599
all 1600
all 1601
imp 1602 1357
imp 1603 89
imp 1604 89
imp 252 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 1532
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
= 237 589
imp 1619 89
all 1620
imp 1621 89
* 589 1
= 1623 5
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1538 1628
imp 1622 1629
imp 1630 89
imp 1618 1631
imp 1632 89
imp 1633 89
imp 1519 1634
imp 1635 89
imp 1636 89
imp 1582 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1576 1642
imp 1576 89
imp 1644 1405
imp 1645 89
imp 1643 1646
imp 1647 89
imp 1581 1405
imp 1340 1405
imp 1001 1599
all 1651
all 1652
imp 1653 1036
imp 1654 89
imp 1655 89
imp 252 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
= 64 132
imp 1665 89
imp 1664 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1377 1628
imp 1622 1672
imp 1673 89
imp 1671 1674
imp 1675 89
imp 1676 89
imp 1650 1677
imp 1678 89
imp 1679 89
imp 1649 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1576 1685
imp 1644 196
imp 1687 89
imp 1686 1688
imp 1689 89
imp 1690 113
imp 1648 1691
all 1692
all 1693
imp 197 1694
imp 1565 1695
imp 917 1696
all 1697
all 1698
all 1699
= 118 51
imp 1701 89
all 1702
imp 1703 89
imp 1704 1405
= 0 0
imp 1706 1405
= 64 0
imp 1708 89
imp 1047 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1706 89
imp 921 89
imp 1715 1716
imp 1474 1717
imp 1718 89
imp 1714 1719
imp 1720 89
imp 1721 89
imp 1707 1722
imp 1723 89
imp 1724 89
imp 1705 1725
imp 1726 89
imp 1727 1405
all 1728
all 1729
all 1730
imp 1727 89
all 1732
imp 1733 89
imp 1734 196
all 1735
all 1736
= 237 17
imp 1738 89
all 1739
imp 1740 89
= 1 17
imp 1509 1742
imp 493 1743
all 1744
imp 1745 89
imp 1741 1746
imp 1747 89
imp 1748 1734
imp 1748 89
imp 1750 196
imp 1751 89
imp 1749 1752
imp 1753 89
imp 1754 196
all 1755
all 1756
* 272 132
= 1758 0
imp 1759 1405
* 589 272
= 64 1761
imp 1762 89
imp 1214 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1759 89
imp 1769 1423
imp 1417 1770
imp 1771 89
imp 1768 1772
imp 1773 89
imp 1774 89
imp 1760 1775
imp 1776 89
imp 1777 89
imp 1406 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1516 1783
imp 1554 196
imp 1785 89
imp 1784 1786
imp 1787 89
imp 1788 113
imp 1558 1789
all 1790
all 1791
all 1792
imp 1565 1793
all 1794
all 1795
= 1 132
imp 1509 1797
imp 445 1798
all 1799
imp 1800 89
imp 1417 1801
imp 1802 89
imp 1338 1340
= 272 0
imp 1805 1340
= 64 589
imp 1807 89
imp 1313 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1805 89
imp 1814 1278
imp 1238 1815
imp 1816 89
imp 1813 1817
imp 1818 89
imp 1819 89
imp 1806 1820
imp 1821 89
imp 1822 89
imp 1804 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1803 1828
imp 1803 89
imp 1830 1223
imp 1831 89
imp 1829 1832
imp 1833 89
= 1761 0
imp 1835 1405
* 596 589
= 64 1837
imp 1838 89
imp 1269 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1835 89
imp 1845 1278
imp 1238 1846
imp 1847 89
imp 1844 1848
imp 1849 89
imp 1850 89
imp 1836 1851
imp 1852 89
imp 1853 89
imp 1477 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1803 1859
imp 1830 196
imp 1861 89
imp 1860 1862
imp 1863 89
imp 1864 126
imp 1834 1865
= 589 0
imp 1867 1223
= 64 596
imp 1869 89
imp 1613 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1867 89
imp 1876 1628
imp 1622 1877
imp 1878 89
imp 1875 1879
imp 1880 89
imp 1881 89
imp 1868 1882
imp 1883 89
imp 1884 89
imp 1582 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1576 1890
imp 1891 1646
imp 1892 89
= 1837 0
imp 1894 1405
* 767 596
= 64 1896
imp 1897 89
imp 1664 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1894 89
imp 1904 1628
imp 1622 1905
imp 1906 89
imp 1903 1907
imp 1908 89
imp 1909 89
imp 1895 1910
imp 1911 89
imp 1912 89
imp 1649 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1576 1918
imp 1919 1688
imp 1920 89
imp 1921 113
imp 1893 1922
all 1923
= 596 0
imp 1925 1223
= 64 767
imp 1927 89
imp 1530 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1925 89
imp 1934 1423
imp 1417 1935
imp 1936 89
imp 1933 1937
imp 1938 89
imp 1939 89
imp 1926 1940
imp 1941 89
imp 1942 89
imp 1517 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1516 1948
imp 1949 1556
imp 1950 89
= 1896 0
imp 1952 1405
* 800 767
= 64 1954
imp 1955 89
imp 1214 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1952 89
imp 1962 1423
imp 1417 1963
imp 1964 89
imp 1961 1965
imp 1966 89
imp 1967 89
imp 1953 1968
imp 1969 89
imp 1970 89
imp 1406 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1516 1976
imp 1977 1786
imp 1978 89
imp 1979 113
imp 1951 1980
all 1981
all 1982
* 800 132
= 1984 0
imp 1985 1405
* 1239 272
= 64 1987
imp 1988 89
imp 1214 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1985 89
imp 1995 1423
imp 1417 1996
imp 1997 89
imp 1994 1998
imp 1999 89
imp 2000 89
imp 1986 2001
imp 2002 89
imp 2003 89
imp 1406 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 1516 2009
imp 2010 1786
imp 2011 89
imp 2012 113
imp 1558 2013
all 2014
all 2015
all 2016
imp 1814 2017
hyp
spec 1795 132 2019
spec 2018 117 2020
mp 1538 2021 2019
spec 1983 17 2022
spec 1924 5 2023
spec 1866 1 2024
mp 1558 2025 2019
mp 1788 2026 2019
intro 2027
intro 2028
gen 2029
gen 2030
intro 2031
gen 2032
gen 2033
gen 2034
intro 2035
* 132 117
= 2037 0
imp 2038 89
= 1418 1758
imp 2040 89
all 2041
imp 2042 89
= 59 596
imp 2044 89
all 2045
imp 2046 89
= 1 589
imp 1509 2048
imp 2047 2049
all 2050
imp 2051 89
imp 1622 2052
imp 2053 89
+ 596 1
= 2055 51
imp 2056 89
all 2057
imp 2058 89
imp 2059 1223
v n12
* 5 2061
s 2062
+ 2063 1
= 2064 278
imp 2065 89
all 2066
imp 2067 89
+ 283 2062
= 132 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2068 2074
imp 2075 89
imp 271 2076
imp 1170 2077
all 2078
all 2079
imp 2080 1357
imp 2081 89
imp 2082 89
imp 252 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 1928
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
= 237 596
imp 2097 89
all 2098
imp 2099 89
* 596 1
= 2101 5
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 1934 2106
imp 2100 2107
imp 2108 89
imp 2096 2109
imp 2110 89
imp 2111 89
imp 1926 2112
imp 2113 89
imp 2114 89
imp 2060 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2054 2120
imp 2054 89
imp 2122 1405
imp 2123 89
imp 2121 2124
imp 2125 89
imp 2059 1405
imp 1001 2077
all 2128
all 2129
imp 2130 1036
imp 2131 89
imp 2132 89
imp 252 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 1666
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 1377 2106
imp 2100 2147
imp 2148 89
imp 2146 2149
imp 2150 89
imp 2151 89
imp 1650 2152
imp 2153 89
imp 2154 89
imp 2127 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2054 2160
imp 2122 196
imp 2162 89
imp 2161 2163
imp 2164 89
imp 2165 113
imp 2126 2166
all 2167
all 2168
imp 197 2169
imp 1538 2170
imp 1277 2171
= 59 767
imp 2173 89
all 2174
imp 2175 89
= 1 596
imp 1509 2177
imp 2176 2178
all 2179
imp 2180 89
imp 2100 2181
imp 2182 89
+ 767 1
= 2184 51
imp 2185 89
all 2186
imp 2187 89
imp 2188 1223
v n13
* 5 2190
s 2191
+ 2192 1
= 2193 278
imp 2194 89
all 2195
imp 2196 89
+ 283 2191
= 132 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2197 2203
imp 2204 89
imp 271 2205
imp 1170 2206
all 2207
all 2208
imp 2209 1357
imp 2210 89
imp 2211 89
imp 252 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 1532
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
= 237 767
imp 2226 89
all 2227
imp 2228 89
* 767 1
= 2230 5
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 1538 2235
imp 2229 2236
imp 2237 89
imp 2225 2238
imp 2239 89
imp 2240 89
imp 1519 2241
imp 2242 89
imp 2243 89
imp 2189 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2183 2249
imp 2183 89
imp 2251 1405
imp 2252 89
imp 2250 2253
imp 2254 89
imp 2188 1405
imp 1001 2206
all 2257
all 2258
imp 2259 1036
imp 2260 89
imp 2261 89
imp 252 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 1666
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 1377 2235
imp 2229 2276
imp 2277 89
imp 2275 2278
imp 2279 89
imp 2280 89
imp 1650 2281
imp 2282 89
imp 2283 89
imp 2256 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2183 2289
imp 2251 196
imp 2291 89
imp 2290 2292
imp 2293 89
imp 2294 113
imp 2255 2295
all 2296
all 2297
imp 197 2298
imp 1565 2299
imp 917 2300
all 2301
spec 1699 17 2019
spec 2302 117 2303
spec 2172 2037 2304
* 117 132
= 2306 2037
spec 2041 132 2019
= 1 1758
* 1 272
= 1273 2310
spec 66 132 2019
spec 2311 117 2312
refl 2037
law 2314
subst 2309 2037 2306 2313 2315
mp 2307 2308 2316
intro 2317
mp 2043 2305 2318
mp 1377 2319 2019
= 0 2037
= 309 1758
imp 2322 89
all 2323
imp 2324 89
= 0 1
imp 2326 89
imp 322 2327
spec 194 0 2019
spec 2328 2037 2329
= 309 272
imp 2331 89
all 2332
imp 2333 89
= 309 589
imp 2335 89
all 2336
imp 2337 89
* 589 5
= 309 2339
imp 2340 89
all 2341
imp 2342 89
imp 322 2343
imp 2338 2344
spec 329 132 2019
spec 2345 117 2346
= 0 132
imp 2348 89
= 2 272
imp 2350 89
all 2351
imp 2352 89
imp 2327 322
imp 102 2354
spec 215 0 2019
spec 2355 132 2356
spec 102 132 2019
mp 2353 2357 2358
refl 0
law 2360
subst 196 0 132 2019 2361
mp 1518 2019 2362
intro 2363
mp 2349 2359 2364
mp 2334 2347 2365
= 0 117
imp 2367 89
= 2 132
imp 2369 89
all 2370
imp 2371 89
spec 2355 117 2356
spec 102 117 2019
mp 2372 2373 2374
subst 196 0 117 2019 2361
mp 1340 2019 2376
intro 2377
mp 2368 2375 2378
mp 437 2366 2379
mp 2325 2330 2380
subst 2309 2037 0 2019 2315
mp 2321 2381 2382
intro 2383
mp 2039 2320 2384
spec 1924 5 2385
spec 1866 1 2386
mp 1558 2387 2019
mp 1788 2388 2019
mp 113 2019 2389
intro 2390
imp 1706 1223
imp 1530 1709
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 1715 1423
imp 1417 2398
imp 2399 89
imp 2397 2400
imp 2401 89
imp 2402 89
imp 2392 2403
imp 2404 89
imp 2405 89
imp 1517 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 1516 2411
imp 2412 1556
imp 2413 89
imp 1269 1709
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 1715 1278
imp 1238 2420
imp 2421 89
imp 2419 2422
imp 2423 89
imp 2424 89
imp 1707 2425
imp 2426 89
imp 2427 89
imp 1477 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 1803 2433
imp 2434 1862
imp 2435 89
imp 2436 196
spec 1756 17 2019
spec 2437 5 2438
imp 1405 1340
= 64 17
imp 2441 89
imp 1313 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 1565 1278
imp 1238 2448
imp 2449 89
imp 2447 2450
imp 2451 89
imp 2452 89
imp 2440 2453
imp 2454 89
imp 2455 89
imp 1804 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 1803 2461
imp 2462 1832
imp 2463 89
subst 2464 117 0 2019 2019
mp 2414 2439 2465
refl 5
law 2467
subst 1742 5 0 2466 2468
spec 102 1 2019
subst 209 0 5 2469 2470
mp 113 2019 2471
intro 2472
mp 1377 2391 2473
intro 2474
dne 2475
intro 2476
intro 2477
gen 2478
gen 2479
gen 2480
intro 2481
gen 2482
gen 2483
mp 1796 2036 2484
intro 2485
mp 1751 2019 2019
intro 2487
intro 2488
mp 1753 2019 2489
intro 2490
dne 2491
mp 1750 2492 2019
mp 196 2019 2493
intro 2494
imp 1214 1709
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 2400
imp 2501 89
imp 2502 89
imp 1707 2503
imp 2504 89
imp 2505 89
imp 1406 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 196
spec 1736 5 2019
spec 2512 1 2513
mp 1749 2019 2019
intro 2515
intro 2516
mp 1753 2019 2517
intro 2518
dne 2519
mp 1748 2520 2019
mp 1734 2514 2521
mp 196 2019 2522
intro 2523
mp 1750 2495 2524
intro 2525
dne 2526
intro 2527
gen 2528
gen 2529
mp 1757 2486 2530
intro 2531
imp 2408 1223
imp 2430 1405
all 2534
spec 1730 17 2019
spec 2535 5 2536
spec 2533 1 2537
mp 1727 2538 2019
mp 1405 2019 2539
intro 2540
gen 2541
mp 1733 2019 2542
intro 2543
dne 2544
intro 2545
gen 2546
gen 2547
mp 1737 2532 2548
intro 2549
mp 1706 2019 2361
intro 2551
mp 1718 2019 2019
intro 2553
intro 2554
mp 1720 2019 2555
intro 2556
dne 2557
mp 1718 2552 2558
intro 2559
mp 1714 2019 2019
intro 2561
intro 2562
mp 1720 2019 2563
intro 2564
dne 2565
mp 1714 2560 2566
intro 2567
mp 1721 2019 2019
intro 2569
intro 2570
mp 1723 2019 2571
intro 2572
dne 2573
mp 1721 2568 2574
intro 2575
mp 1707 2019 2019
intro 2577
intro 2578
mp 1723 2019 2579
intro 2580
dne 2581
mp 1707 2576 2582
intro 2583
mp 1724 2019 2019
intro 2585
intro 2586
mp 1726 2019 2587
intro 2588
dne 2589
mp 1724 2584 2590
intro 2591
mp 1705 2019 2019
intro 2593
intro 2594
mp 1726 2019 2595
intro 2596
dne 2597
mp 1705 2592 2598
intro 2599
mp 1727 2600 2019
intro 2601
gen 2602
gen 2603
gen 2604
mp 1731 2550 2605
intro 2606
= 17 1
imp 2608 126
spec 115 5 2019
spec 2609 1 2610
= 1 5
mp 1687 2019 2019
intro 2613
intro 2614
mp 1689 2019 2615
intro 2616
dne 2617
mp 1644 2618 2019
refl 1
law 2620
subst 2612 1 0 2619 2621
mp 1645 2019 2019
intro 2623
intro 2624
mp 1647 2019 2625
intro 2626
dne 2627
mp 1644 2628 2019
subst 2608 0 1 2622 2629
mp 109 2611 2630
mp 113 2019 2631
intro 2632
imp 1518 1405
imp 2141 1532
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 1538 2106
imp 2100 2640
imp 2641 89
imp 2639 2642
imp 2643 89
imp 2644 89
imp 2634 2645
imp 2646 89
imp 2647 89
imp 2127 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 126
imp 1269 574
all 2655
all 2654
imp 2656 2657
imp 2657 2656
imp 2659 89
imp 2658 2660
imp 1613 361
all 2662
imp 2270 1408
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 1224 2235
imp 2229 2669
imp 2670 89
imp 2668 2671
imp 2672 89
imp 2673 89
imp 1407 2674
imp 2675 89
imp 2676 89
imp 2256 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 712
all 2683
imp 2663 2684
imp 2684 2663
imp 2686 89
imp 2685 2687
imp 2688 89
imp 197 2689
imp 1622 2690
imp 2141 361
all 2692
+ 800 1
= 2694 51
imp 2695 89
all 2696
imp 2697 89
imp 2698 1405
v n14
* 5 2700
s 2701
+ 2702 1
= 2703 278
imp 2704 89
all 2705
imp 2706 89
+ 283 2701
= 132 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2707 2713
imp 2714 89
imp 271 2715
imp 1001 2716
all 2717
all 2718
imp 2719 1036
imp 2720 89
imp 2721 89
imp 252 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 1408
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
= 237 800
imp 2736 89
all 2737
imp 2738 89
* 800 1
= 2740 5
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 1224 2745
imp 2739 2746
imp 2747 89
imp 2735 2748
imp 2749 89
imp 2750 89
imp 1407 2751
imp 2752 89
imp 2753 89
imp 2699 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 126
all 2760
imp 2693 2761
imp 2761 2693
imp 2763 89
imp 2762 2764
imp 2765 89
imp 197 2766
imp 2100 2767
all 2768
spec 1507 132 2019
spec 2769 5 2770
spec 2691 17 2771
mp 1238 2019 2019
intro 2773
intro 2774
mp 1575 2019 2775
intro 2776
dne 2777
mp 1238 2772 2778
mp 1224 2779 2019
mp 2658 2019 2019
intro 2781
intro 2782
mp 2661 2780 2783
intro 2784
dne 2785
= 1273 132
imp 2787 89
all 2788
imp 2789 89
= 70 589
imp 2791 89
all 2792
imp 2793 89
imp 1627 917
imp 2794 2795
spec 925 1 2019
spec 924 132 2797
spec 2796 117 2798
imp 2059 1340
imp 1282 2077
all 2801
all 2802
imp 2803 1302
imp 2804 89
imp 2805 89
imp 252 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 1808
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 1814 2106
imp 2100 2820
imp 2821 89
imp 2819 2822
imp 2823 89
imp 2824 89
imp 1806 2825
imp 2826 89
imp 2827 89
imp 2800 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2054 2833
imp 2122 1223
imp 2835 89
imp 2834 2836
imp 2837 89
imp 2188 1518
imp 1867 1518
= 174 1239
imp 2841 89
all 2842
imp 2843 89
imp 2844 2206
all 2845
all 2846
s 767
* 2848 5
s 2849
= 742 2850
imp 2851 89
all 2852
imp 2853 89
* 1 2850
+ 2855 117
= 17 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2854 2861
imp 2862 89
imp 2863 89
imp 2847 2864
imp 2865 89
imp 2866 89
imp 252 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 1870
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 1876 2235
imp 2229 2881
imp 2882 89
imp 2880 2883
imp 2884 89
imp 2885 89
imp 2840 2886
imp 2887 89
imp 2888 89
imp 2839 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2183 2894
imp 2251 1340
imp 2896 89
imp 2895 2897
imp 2898 89
imp 1613 1569
imp 2899 2900
= 59 800
imp 2902 89
all 2903
imp 2904 89
= 1 767
imp 1509 2906
imp 2905 2907
all 2908
imp 2909 89
imp 2229 2910
imp 2911 89
imp 2698 1223
imp 1170 2716
all 2914
all 2915
imp 2916 1357
imp 2917 89
imp 2918 89
imp 252 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 1928
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 1934 2745
imp 2739 2933
imp 2934 89
imp 2932 2935
imp 2936 89
imp 2937 89
imp 1926 2938
imp 2939 89
imp 2940 89
imp 2913 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2912 2946
imp 2912 89
imp 2948 1405
imp 2949 89
imp 2947 2950
imp 2951 89
imp 760 2077
all 2953
all 2954
imp 2955 854
imp 2956 89
imp 2957 89
imp 252 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 2047
imp 2952 2967
all 2968
= 767 0
imp 2970 1223
= 64 800
imp 2972 89
imp 1530 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2970 89
imp 2979 1423
imp 1417 2980
imp 2981 89
imp 2978 2982
imp 2983 89
imp 2984 89
imp 2971 2985
imp 2986 89
imp 2987 89
imp 1517 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 1516 2993
imp 2994 1556
imp 2995 89
imp 865 2176
imp 2996 2997
all 2998
all 2999
spec 1563 132 2019
spec 3000 272 3001
spec 2969 17 3002
spec 2901 1 3003
mp 2838 3004 2019
mp 1269 3005 2019
mp 445 2799 3006
mp 2790 3007 2019
intro 3008
gen 3009
mp 2656 2786 3010
spec 2654 1 3011
mp 1686 2019 2019
intro 3013
intro 3014
mp 1689 2019 3015
intro 3016
dne 3017
mp 1576 3018 2019
mp 1685 3012 3019
mp 113 2019 3020
intro 3021
mp 1644 2633 3022
intro 3023
dne 3024
intro 3025
intro 3026
gen 3027
gen 3028
intro 3029
intro 3030
intro 3031
gen 3032
gen 3033
gen 3034
mp 1700 2607 3035
intro 3036
imp 256 850
all 3038
all 3039
imp 3040 958
imp 3041 89
imp 3042 89
imp 252 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 256 1017
all 3052
all 3053
imp 3054 958
imp 3055 89
imp 3056 89
imp 252 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 970
spec 972 17 2019
spec 3066 1 3067
imp 588 1017
all 3069
all 3070
* 376 5
s 3072
= 639 3073
imp 3074 89
all 3075
imp 3076 89
* 1 3073
+ 3078 132
= 17 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3077 3084
imp 3085 89
imp 3086 89
imp 3071 3087
imp 3088 89
imp 3089 89
imp 252 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
mp 1555 2019 2019
intro 3099
intro 3100
mp 1557 2019 3101
intro 3102
dne 3103
mp 1554 3104 2019
subst 3098 5 0 3105 2019
mp 3051 3068 3106
subst 2612 1 51 3107 2621
spec 92 117 2019
subst 445 51 1 3108 3109
mp 574 2019 3110
intro 3111
mp 1553 2019 2019
intro 3113
intro 3114
mp 1557 2019 3115
intro 3116
dne 3117
mp 1516 3118 2019
= 70 272
imp 3120 89
all 3121
imp 3122 89
spec 3121 1 2019
= 1369 589
imp 3125 89
imp 1313 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 1814 1382
imp 1238 3132
imp 3133 89
imp 3131 3134
imp 3135 89
imp 3136 89
imp 1806 3137
imp 3138 89
imp 3139 89
imp 1804 3140
imp 3141 89
imp 1530 1531
imp 3142 3143
imp 1581 1518
imp 2844 1599
all 3146
all 3147
imp 3148 2864
imp 3149 89
imp 3150 89
imp 252 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
= 1369 596
imp 3160 89
imp 3159 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
= 1623 17
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 1876 3171
imp 1622 3172
imp 3173 89
imp 3166 3174
imp 3175 89
imp 3176 89
imp 2840 3177
imp 3178 89
imp 3179 89
imp 3145 3180
imp 3181 89
imp 1313 1807
imp 3182 3183
all 3184
= 1369 767
imp 3186 89
imp 2091 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
= 2101 17
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 1934 3197
imp 2100 3198
imp 3199 89
imp 3192 3200
imp 3201 89
imp 3202 89
imp 1926 3203
imp 3204 89
imp 3205 89
imp 2060 3206
imp 3207 89
imp 1664 1869
imp 3208 3209
all 3210
all 3211
imp 2220 1371
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
= 2230 17
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 1377 3222
imp 2229 3223
imp 3224 89
imp 3217 3225
imp 3226 89
imp 3227 89
imp 1341 3228
imp 3229 89
imp 3230 89
imp 2189 3231
imp 3232 89
imp 2141 1270
imp 3233 3234
all 3235
all 3236
all 3237
spec 1399 117 2019
spec 3238 132 3239
spec 3212 17 3240
spec 3185 1 3241
spec 3144 5 3242
mp 1549 3243 2019
mp 1083 3244 2019
mp 571 3124 3245
intro 3246
mp 3123 2019 3247
intro 3248
gen 3249
mp 1551 3119 3250
intro 3251
dne 3252
mp 574 2019 3253
intro 3254
mp 1554 3112 3255
intro 3256
dne 3257
intro 3258
intro 3259
gen 3260
gen 3261
gen 3262
gen 3263
mp 1564 3037 3264
intro 3265
imp 1613 1665
all 3267
imp 3159 445
all 3269
= 1334 117
imp 3271 89
all 3272
imp 3273 89
imp 3270 3274
imp 3274 3270
imp 3276 89
imp 3275 3277
imp 3278 89
imp 1628 3279
imp 3268 3280
imp 1377 3281
imp 1622 3282
imp 2141 1531
all 3284
= 174 1583
imp 3286 89
all 3287
imp 3288 89
imp 3289 2077
all 3290
all 3291
s 800
* 3293 5
s 3294
= 742 3295
imp 3296 89
all 3297
imp 3298 89
* 1 3295
+ 3300 117
= 17 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
imp 3308 89
imp 3292 3309
imp 3310 89
imp 3311 89
imp 252 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 1569
all 3321
= 1577 17
imp 3323 89
all 3324
imp 3325 89
imp 3322 3326
imp 3326 3322
imp 3328 89
imp 3327 3329
imp 3330 89
imp 2106 3331
imp 3285 3332
imp 1538 3333
imp 2100 3334
all 3335
imp 2270 1270
all 3337
= 174 2061
imp 3339 89
all 3340
imp 3341 89
imp 3342 2206
all 3343
all 3344
s 1239
* 3346 5
s 3347
= 742 3348
imp 3349 89
all 3350
imp 3351 89
* 1 3348
+ 3353 117
= 17 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3352 3359
imp 3360 89
imp 3361 89
imp 3345 3362
imp 3363 89
imp 3364 89
imp 252 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 574
all 3374
= 2055 17
imp 3376 89
all 3377
imp 3378 89
imp 3375 3379
imp 3379 3375
imp 3381 89
imp 3380 3382
imp 3383 89
imp 2235 3384
imp 3338 3385
imp 1224 3386
imp 2229 3387
all 3388
all 3389
imp 2730 1270
all 3391
imp 1282 2716
all 3393
all 3394
imp 3395 1302
imp 3396 89
imp 3397 89
imp 252 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 574
all 3407
imp 3408 1319
imp 1319 3408
imp 3410 89
imp 3409 3411
imp 3412 89
imp 2745 3413
imp 3392 3414
imp 1224 3415
imp 2739 3416
all 3417
all 3418
all 3419
spec 1332 132 2019
spec 3420 117 3421
spec 3390 17 3422
spec 3336 5 3423
spec 3283 1 3424
mp 1238 3425 2019
mp 1224 3426 2019
imp 1613 1666
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 1674
imp 3433 89
imp 3434 89
imp 1341 3435
imp 3436 89
imp 3437 89
imp 1582 3438
imp 3439 89
imp 3440 3268
imp 2650 3285
all 3442
imp 2679 3338
all 3444
all 3445
spec 1439 132 2019
spec 3446 17 3447
spec 3443 5 3448
spec 3441 1 3449
mp 1493 3450 2019
mp 1272 3427 3451
imp 3440 1673
imp 2650 2641
all 3454
imp 2679 2670
all 3456
all 3457
spec 1444 132 2019
spec 3458 17 3459
spec 3455 5 3460
spec 3453 1 3461
mp 1493 3462 2019
mp 1238 3463 2019
mp 1224 3464 2019
mp 1278 3452 3465
mp 1320 2019 2019
intro 3467
intro 3468
mp 1323 3466 3469
intro 3470
dne 3471
mp 1315 3472 2019
mp 1319 2019 3473
intro 3474
gen 3475
mp 1495 2019 3476
intro 3477
dne 3478
intro 3479
gen 3480
intro 3481
mp 1499 2019 3482
imp 1496 89
all 3484
imp 1664 1408
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 1224 1628
imp 1622 3491
imp 3492 89
imp 3490 3493
imp 3494 89
imp 3495 89
imp 1407 3496
imp 3497 89
imp 3498 89
imp 1649 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
spec 1469 17 2019
spec 3507 1 3508
imp 1530 493
all 3510
mp 1321 2019 2019
intro 3512
intro 3513
mp 1323 3466 3514
intro 3515
dne 3516
imp 3440 89
all 3518
imp 3519 89
= 1334 5
imp 3521 89
all 3522
imp 3523 89
imp 2653 3524
spec 3525 5 2019
spec 3518 1 2019
mp 1493 3527 2019
intro 3528
mp 3520 3526 3529
mp 1319 3517 3530
mp 1315 2019 3531
intro 3532
gen 3533
mp 1495 2019 3534
intro 3535
dne 3536
mp 3511 2019 3537
intro 3538
gen 3539
mp 3485 3509 3540
intro 3541
dne 3542
intro 3543
mp 1500 3483 3544
intro 3545
intro 3546
intro 3547
gen 3548
gen 3549
gen 3550
mp 1508 3266 3551
intro 3552
imp 3485 89
imp 456 3554
all 3555
all 3556
= 7 6
imp 3558 89
all 3559
imp 3560 89
= 7 173
imp 3562 89
all 3563
imp 3564 89
imp 3565 3554
imp 456 3507
all 3567
spec 3568 198 2019
spec 3566 1 3569
spec 97 198 2019
mp 3561 3570 3571
gen 3572
intro 3573
all 3566
imp 3556 3575
all 3576
= 7 0
imp 3578 89
all 3579
imp 3580 89
imp 3581 1468
all 3582
ind 3556
spec 186 1 2019
imp 102 191
imp 256 3586
= 742 17
imp 3588 89
all 3589
imp 3590 89
= 742 5
imp 3592 89
all 3593
imp 3594 89
imp 113 3595
imp 3591 3596
all 3597
spec 130 198 2019
spec 3598 0 3599
spec 3587 1 3600
mp 3581 3601 2019
mp 102 3602 2470
mp 185 3585 3603
intro 3604
dne 3605
intro 3606
gen 3607
mp 3583 3584 3608
imp 1704 89
imp 1404 1706
imp 1405 1706
imp 256 1105
all 3613
all 3614
imp 3615 958
imp 3616 89
imp 3617 89
imp 252 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 2442
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 1565 1423
imp 1417 3632
imp 3633 89
imp 3631 3634
imp 3635 89
imp 3636 89
imp 3612 3637
imp 3638 89
imp 3639 89
imp 3611 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
spec 3484 0 2019
imp 1704 1706
imp 196 1706
= 64 5
imp 3649 89
imp 3065 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 197 1716
imp 1474 3656
imp 3657 89
imp 3655 3658
imp 3659 89
imp 3660 89
imp 3648 3661
imp 3662 89
imp 3663 89
imp 3647 3664
imp 3665 89
spec 3643 1 2019
intro 2361
mp 3647 2019 3668
mp 3648 2019 3668
imp 3040 296
imp 3671 89
imp 3672 89
imp 252 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 56 89
imp 3681 3682
imp 3683 89
spec 3653 51 2019
spec 307 17 2019
mp 3681 2019 3686
spec 56 1 2019
mp 56 3687 3688
intro 3689
mp 3684 3685 3690
intro 3691
mp 3655 2019 3692
intro 2019
intro 3694
mp 3657 3693 3695
intro 3696
mp 3660 3670 3697
intro 3698
mp 3663 3669 3699
intro 3700
mp 3666 3667 3701
intro 3702
mp 3645 3646 3703
intro 3704
mp 3554 2019 3705
intro 3706
imp 1685 89
all 3708
imp 3709 89
imp 2141 1408
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 1224 2106
imp 2100 3716
imp 3717 89
imp 3715 3718
imp 3719 89
imp 3720 89
imp 1407 3721
imp 3722 89
imp 3723 89
imp 2127 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 500 3732
spec 3733 1 2019
+ 239 1
= 3735 17
imp 3736 89
all 3737
imp 3738 89
= 7 239
imp 3740 89
all 3741
imp 3742 89
* 51 17
s 3744
= 174 3745
imp 3746 89
all 3747
imp 3748 89
+ 3745 1
= 3750 5
imp 3751 89
all 3752
imp 3753 89
imp 3754 191
imp 3749 3755
s 55
spec 3598 3757 3599
spec 3756 5 3758
= 198 3757
= 6 1
imp 3761 191
spec 115 198 2019
spec 3762 3757 3763
= 1 239
= 239 1
+ 1 51
spec 15 1 2019
spec 14 51 3768
+ 5 51
= 1 3770
= 3770 1
+ 1 0
s 3773
+ 5 0
s 3775
= 3776 198
add0 1
law 3778
refl 3774
law 3780
subst 3777 3773 1 3779 3781
addS 1 0
law 3783
subst 3772 3774 198 3782 3784
refl 3767
law 3786
subst 3771 3767 198 3785 3787
= 239 198
refl 3757
law 3790
subst 3789 55 1 3688 3791
subst 3766 198 3767 3788 3792
subst 3766 3767 309 3769 3793
subst 3765 3757 309 3794 3791
subst 3761 3767 309 3769 3788
subst 3761 309 3757 3795 3796
mp 3760 3764 3797
mp 3743 3759 3798
* 132 5
+ 3800 1
= 3801 17
imp 3802 89
all 3803
imp 3804 89
= 3735 3800
imp 3806 89
all 3807
imp 3808 89
* 272 17
= 3750 3810
imp 3811 89
all 3812
imp 3813 89
+ 3810 1
= 3815 5
imp 3816 89
all 3817
imp 3818 89
imp 3819 3754
imp 3814 3820
* 51 117
s 3822
+ 3823 1
= 3824 17
imp 3825 89
all 3826
imp 3827 89
= 3824 5
imp 3829 89
all 3830
imp 3831 89
imp 113 3832
imp 3828 3833
all 3834
spec 130 3757 2019
spec 3835 331 3836
spec 3821 5 3837
* 272 5
= 3750 3839
imp 3840 89
all 3841
imp 3842 89
imp 113 3843
imp 318 3844
imp 1238 3845
= 3750 2339
imp 3847 89
all 3848
imp 3849 89
imp 113 3850
imp 318 3851
imp 1622 3852
all 3853
= 3750 153
imp 3855 89
all 3856
imp 3857 89
imp 113 3858
imp 318 3859
imp 1474 3860
all 3861
all 3862
spec 1461 51 2019
spec 3863 117 3864
spec 3854 1 3865
spec 3846 1 3866
imp 1404 89
imp 3524 89
= 7 272
imp 3870 89
all 3871
imp 3872 89
imp 3869 3873
spec 636 117 2019
spec 3874 51 3875
mp 3868 3876 2019
mp 1417 3867 3877
spec 2355 1 2356
mp 102 3879 2470
= 1418 0
subst 2612 1 0 2019 2621
mul0 117
law 3883
subst 3881 0 1 3882 3884
= 1 3800
refl 331
law 3887
subst 3886 331 5 2019 3888
subst 2608 331 0 3885 3889
mp 1405 2019 3890
intro 3891
subst 196 0 1 2019 2361
mp 196 3892 3893
intro 3894
mp 2327 3880 3895
mp 322 3878 3896
spec 97 1 2019
mp 97 3897 3898
mp 3809 3838 3899
= 3800 1
imp 3901 3819
spec 115 331 2019
spec 3902 5 3903
mp 918 3904 2019
mp 3805 3900 3905
mp 3739 3799 3906
mp 456 3734 3907
imp 2653 89
all 3909
imp 3910 89
imp 1805 1405
imp 2270 1808
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 1814 2235
imp 2229 3918
imp 3919 89
imp 3917 3920
imp 3921 89
imp 3922 89
imp 3912 3923
imp 3924 89
imp 3925 89
imp 2256 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 1867 1405
imp 2730 1870
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 1876 2745
imp 2739 3941
imp 3942 89
imp 3940 3943
imp 3944 89
imp 3945 89
imp 3935 3946
imp 3947 89
imp 3948 89
imp 2699 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
= 376 0
imp 2188 3958
imp 1805 3958
= 174 3293
imp 3961 89
all 3962
imp 3963 89
imp 3964 2206
all 3965
all 3966
s 1286
* 3968 5
s 3969
= 742 3970
imp 3971 89
all 3972
imp 3973 89
* 1 3970
+ 3975 117
= 17 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3974 3981
imp 3982 89
imp 3983 89
imp 3967 3984
imp 3985 89
imp 3986 89
imp 252 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 1808
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 3920
imp 4001 89
imp 4002 89
imp 3960 4003
imp 4004 89
imp 4005 89
imp 3959 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
spec 3955 173 2019
= 173 0
imp 2059 4013
imp 1518 4013
= 174 2848
imp 4016 89
all 4017
imp 4018 89
imp 4019 2077
all 4020
all 4021
s 866
* 4023 5
s 4024
= 742 4025
imp 4026 89
all 4027
imp 4028 89
* 1 4025
+ 4030 117
= 17 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4029 4036
imp 4037 89
imp 4038 89
imp 4022 4039
imp 4040 89
imp 4041 89
imp 252 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
= 1369 272
imp 4051 89
imp 4050 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 1538 3197
imp 2100 4058
imp 4059 89
imp 4057 4060
imp 4061 89
imp 4062 89
imp 4015 4063
imp 4064 89
imp 4065 89
imp 4014 4066
imp 4067 89
spec 4009 5 2019
mp 2059 2019 2019
intro 4070
dne 4071
intro 4072
mp 4014 2019 4073
mp 1518 2019 2019
intro 4075
dne 4076
intro 4077
mp 4015 2019 4078
= 174 1286
imp 4080 89
all 4081
imp 4082 89
imp 4083 1599
all 4084
all 4085
* 117 800
s 4087
+ 4088 1
s 640
* 4090 5
s 4091
= 4089 4092
imp 4093 89
all 4094
imp 4095 89
* 1 4092
+ 4097 4087
= 17 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4096 4103
imp 4104 89
imp 4105 89
imp 4086 4106
imp 4107 89
imp 4108 89
imp 252 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
* 1 589
* 4118 5
= 4119 132
imp 4120 89
imp 4117 4121
imp 4122 89
spec 4055 4118 2019
* 117 1239
s 4125
+ 4126 1
= 4127 4025
imp 4128 89
all 4129
imp 4130 89
+ 4030 4125
= 17 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4131 4137
imp 4138 89
imp 4139 89
imp 4022 4140
imp 4141 89
imp 4142 89
imp 252 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 2091 4151
imp 760 2206
all 4153
all 4154
imp 4155 854
imp 4156 89
imp 4157 89
imp 252 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 870 2206
all 4167
all 4168
* 117 1583
s 4170
+ 4171 1
= 4172 879
imp 4173 89
all 4174
imp 4175 89
+ 884 4170
= 17 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4176 4182
imp 4183 89
imp 4184 89
imp 4169 4185
imp 4186 89
imp 4187 89
imp 252 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4166 4196
all 4197
spec 907 589 2019
spec 4198 17 4199
spec 4152 1 4200
mp 1664 4201 2019
mp 4117 2019 4202
* 835 17
= 4204 1
* 589 64
* 5 17
* 596 4207
= 4208 1
* 589 117
= 4208 2101
refl 4206
law 4212
subst 4211 64 117 2019 4213
subst 4209 4210 132 2019 4214
* 1 927
= 1 4208
* 1 2339
* 596 17
* 5 4219
= 4220 59
* 1 596
= 2101 4222
spec 66 589 2019
spec 4223 5 4224
refl 4218
law 4226
subst 4221 2339 927 4225 4227
* 835 1
* 5 2101
= 4229 4230
spec 86 1 2019
spec 85 589 4232
spec 4231 5 4233
* 1623 5
* 596 5
* 4236 17
= 4237 1369
spec 4223 1 4224
refl 4235
law 4240
subst 4238 1623 4118 4239 4241
= 1 4237
* 4236 1
* 596 59
= 4244 4245
* 767 5
* 4247 1
* 767 59
= 4248 4249
all 4250
spec 86 589 2019
spec 4251 1 4252
spec 4246 5 4253
subst 4243 4235 4206 4254 4241
subst 4209 4235 4119 4242 4255
subst 4209 4119 4218 4234 4256
subst 4209 4218 4216 4228 4257
subst 4217 4206 4216 4258 4213
subst 4205 4218 4216 4228 4234
subst 4205 4216 4206 4259 4260
subst 4205 4206 132 4215 4261
mp 4120 4203 4262
intro 4263
mp 4123 4124 4264
intro 4265
mp 4057 2019 4266
mp 2100 2019 2019
= 272 1
= 2101 0
refl 117
law 4271
subst 1797 117 0 2019 4272
mul0 589
law 4274
subst 4270 0 117 4273 4275
* 596 132
= 1 4277
refl 4210
law 4279
subst 4278 4210 132 2019 4280
subst 4269 4210 0 4276 4281
mp 1518 2019 4282
intro 4283
mp 1377 4268 4284
intro 4285
intro 4286
mp 4059 4267 4287
intro 4288
mp 4062 4079 4289
intro 4290
mp 4065 4074 4291
intro 4292
mp 4068 4069 4293
intro 4294
mp 4011 4012 4295
intro 4296
intro 4297
mp 1270 2019 2019
intro 4299
intro 4300
mp 3486 2019 4301
intro 4302
dne 4303
mp 1270 4298 4304
intro 4305
mp 1664 2019 2019
intro 4307
intro 4308
mp 3486 2019 4309
intro 4310
dne 4311
mp 1664 4306 4312
intro 4313
mp 3487 4314 2019
mp 3957 2019 4315
intro 4316
gen 4317
mp 3489 2019 4318
intro 4319
dne 4320
intro 4321
mp 3492 2019 2019
intro 4323
intro 4324
mp 3494 2019 4325
intro 4326
dne 4327
mp 3492 4322 4328
intro 4329
mp 3490 2019 2019
intro 4331
intro 4332
mp 3494 2019 4333
intro 4334
dne 4335
mp 3490 4330 4336
intro 4337
mp 3495 2019 2019
intro 4339
intro 4340
mp 3497 2019 4341
intro 4342
dne 4343
mp 3495 4338 4344
intro 4345
mp 1407 2019 2019
intro 4347
intro 4348
mp 3497 2019 4349
intro 4350
dne 4351
mp 1407 4346 4352
intro 4353
mp 3498 2019 2019
intro 4355
intro 4356
mp 3500 2019 4357
intro 4358
dne 4359
mp 3498 4354 4360
intro 4361
mp 1649 2019 2019
intro 4363
intro 4364
mp 3500 2019 4365
intro 4366
dne 4367
mp 1649 4362 4368
intro 4369
mp 3501 4370 2019
mp 3934 2019 4371
intro 4372
gen 4373
mp 3503 2019 4374
intro 4375
dne 4376
mp 3911 2019 4377
intro 4378
gen 4379
mp 3506 3908 4380
intro 4381
dne 4382
mp 3710 2019 4383
intro 4384
gen 4385
mp 920 2019 4386
intro 4387
dne 4388
mp 3554 2019 4389
intro 4390
mp 1716 3707 4391
intro 4392
dne 4393
mp 3554 2019 4394
intro 4395
mp 196 2019 2019
intro 4397
dne 4398
intro 4399
intro 4400
mp 3657 3693 4401
intro 4402
mp 3660 3670 4403
intro 4404
mp 3663 3669 4405
intro 4406
mp 3666 3667 4407
intro 4408
mp 3645 3646 4409
intro 4410
mp 3554 2019 4411
intro 4412
mp 197 4396 4413
intro 4414
dne 4415
mp 3554 2019 4416
intro 4417
= 237 51
imp 4419 89
all 4420
imp 4421 89
spec 186 51 2019
= 237 5
imp 4424 89
all 4425
imp 4426 89
imp 712 4427
imp 1417 4428
imp 113 4427
imp 1741 4430
all 4431
spec 130 236 2019
spec 4432 17 4433
spec 4429 51 4434
mp 1474 4435 2019
mp 1704 4436 2019
mp 4422 4423 4437
intro 4438
dne 4439
intro 4440
intro 4441
mp 3657 3693 4442
intro 4443
mp 3660 3670 4444
intro 4445
mp 3663 3669 4446
intro 4447
mp 3666 3667 4448
intro 4449
mp 3645 3646 4450
intro 4451
mp 3554 2019 4452
intro 4453
mp 3610 4418 4454
intro 4455
dne 4456
intro 4457
= 7 132
imp 4459 89
all 4460
imp 4461 89
imp 4462 3732
spec 4463 1 2019
imp 126 191
imp 817 4465
spec 3598 5 3599
spec 4466 17 4467
mp 456 4468 2019
= 742 6
imp 4470 89
all 4471
imp 4472 89
imp 4473 126
spec 345 5 2019
spec 4474 17 4475
mp 663 4476 2019
mp 452 4469 4477
mp 500 4464 4478
intro 4479
gen 4480
mp 3568 4458 4481
intro 4482
gen 4483
intro 4484
gen 4485
mp 3577 3609 4486
mp 3557 3574 4487
gen 4488
mp 1470 3553 4489
intro 4490
* 638 17
+ 4492 1
= 4493 153
imp 4494 89
all 4495
imp 4496 89
= 1451 4492
imp 4498 89
all 4499
imp 4500 89
* 640 117
= 1130 4502
imp 4503 89
all 4504
imp 4505 89
+ 4502 1
= 4507 5
imp 4508 89
all 4509
imp 4510 89
= 1130 5
imp 4512 89
all 4513
imp 4514 89
imp 4511 4515
imp 4506 4516
* 589 132
s 4518
+ 4519 1
= 4520 17
imp 4521 89
all 4522
imp 4523 89
= 4520 5
imp 4525 89
all 4526
imp 4527 89
imp 113 4528
imp 4524 4529
all 4530
s 153
spec 130 4532 2019
spec 4531 3072 4533
spec 4517 70 4534
+ 151 51
+ 4536 1
= 4537 4492
imp 4538 89
all 4539
imp 4540 89
= 1451 4536
imp 4542 89
all 4543
imp 4544 89
+ 1128 51
= 1130 4546
imp 4547 89
all 4548
imp 4549 89
+ 4546 1
= 4551 5
imp 4552 89
all 4553
imp 4554 89
imp 4555 4515
imp 4550 4556
+ 153 51
spec 4531 4558 4533
spec 4557 3072 4559
= 4532 4558
= 1450 1
imp 4562 4515
spec 115 4532 2019
spec 4563 4558 4564
* 5 117
+ 51 4566
= 1 4536
= 4536 1
+ 4566 51
* 17 132
+ 4571 1
+ 1 4571
= 4572 4573
spec 15 4566 2019
spec 4574 51 4575
= 4536 3767
* 1 132
= 1418 4578
spec 66 117 2019
spec 4579 5 4580
refl 4558
law 4582
subst 4577 153 4566 4581 4583
subst 4569 4570 4567 4576 4584
subst 4568 4558 4567 4585 4583
s 4566
+ 4571 51
= 1 4588
= 4588 1
+ 4566 0
s 4591
+ 4571 0
s 4593
= 4594 198
add0 4566
law 4596
refl 4592
law 4598
subst 4595 4591 4566 4597 4599
addS 4566 0
law 4601
subst 4590 4592 4587 4600 4602
refl 4570
law 4604
subst 4589 4570 4587 4603 4605
= 1450 198
refl 4532
law 4608
subst 4607 153 4566 4581 4609
subst 4562 4587 4570 4606 4610
subst 4562 4570 4567 4576 4611
subst 4562 4567 4558 4586 4612
mp 4561 4565 4613
mp 4545 4560 4614
+ 151 17
+ 4616 1
= 4617 4492
imp 4618 89
all 4619
imp 4620 89
= 4537 4616
imp 4622 89
all 4623
imp 4624 89
+ 1128 117
= 4551 4626
imp 4627 89
all 4628
imp 4629 89
+ 4626 1
= 4631 5
imp 4632 89
all 4633
imp 4634 89
imp 4635 4555
imp 4630 4636
+ 4518 51
+ 4638 1
= 4639 17
imp 4640 89
all 4641
imp 4642 89
= 4639 5
imp 4644 89
all 4645
imp 4646 89
imp 113 4647
imp 4643 4648
all 4649
+ 153 5
spec 130 4558 2019
spec 4650 4651 4652
spec 4637 3072 4653
= 152 151
imp 4655 89
all 4656
imp 4657 89
+ 1128 1
= 4659 1128
imp 4660 89
all 4661
imp 4662 89
+ 1128 5
= 4551 4664
imp 4665 89
all 4666
imp 4667 89
imp 322 4668
imp 4663 4669
+ 4518 1
= 4671 4518
imp 4672 89
all 4673
imp 4674 89
+ 4518 17
+ 4676 1
+ 4518 5
= 4677 4678
imp 4679 89
all 4680
imp 4681 89
imp 113 4682
imp 4675 4683
all 4684
* 596 272
+ 4686 1
= 4687 117
imp 4688 89
all 4689
imp 4690 89
+ 4686 17
+ 4692 1
= 4693 140
imp 4694 89
all 4695
imp 4696 89
imp 113 4697
imp 4691 4698
all 4699
all 4700
spec 149 153 2019
spec 4701 153 4702
spec 4685 51 4703
spec 4670 5 4704
spec 97 153 2019
mp 4658 4705 4706
mp 318 4707 2019
mp 4625 4654 4708
= 4651 3072
= 4616 1
imp 4711 4635
spec 115 4651 2019
spec 4712 3072 4713
+ 5 4566
= 1 4492
= 4492 1
+ 51 117
* 4718 5
+ 51 132
* 4720 17
= 4721 1
+ 238 153
+ 3744 151
= 4724 1
+ 5 153
+ 17 151
= 4727 25
refl 4726
law 4729
subst 4728 153 4566 4581 4730
+ 1 151
= 4724 4732
spec 56 5 2019
refl 4723
law 4735
subst 4733 238 5 4734 4736
subst 4725 4726 4715 4731 4737
* 4720 1
+ 55 1418
= 4739 4740
+ 51 5
* 4742 1
+ 55 59
= 4743 4744
all 4745
spec 80 51 2019
spec 4746 117 4747
spec 4741 5 4748
subst 4722 4723 4715 4738 4749
= 4492 1369
= 638 1
+ 117 51
+ 1 132
= 133 4754
spec 15 117 2019
spec 4755 51 4756
+ 132 51
= 1 4758
= 4758 1
+ 117 0
s 4761
+ 132 0
s 4763
= 4764 198
add0 117
law 4766
refl 4762
law 4768
subst 4765 4761 117 4767 4769
addS 117 0
law 4771
subst 4760 4762 376 4770 4772
refl 4753
law 4774
subst 4759 4753 376 4773 4775
subst 4752 4753 4718 4757 4776
refl 3072
law 4778
subst 4751 376 4718 4777 4779
subst 4717 4719 4715 4750 4780
subst 4716 3072 4715 4781 4779
+ 4566 5
spec 4574 5 4575
= 4616 42
refl 4651
law 4786
subst 4785 153 4566 4581 4787
subst 4711 4783 4715 4784 4788
subst 4711 4715 3072 4782 4789
mp 4710 4714 4790
mp 4621 4709 4791
mp 4541 4615 4792
mp 4501 4535 4793
+ 640 1
= 4795 132
imp 4796 89
all 4797
imp 4798 89
= 4507 3800
imp 4800 89
all 4801
imp 4802 89
imp 126 4803
imp 4799 4804
+ 866 1
= 4806 272
imp 4807 89
all 4808
imp 4809 89
* 866 17
+ 4811 1
= 4812 3839
imp 4813 89
all 4814
imp 4815 89
imp 113 4816
imp 4810 4817
all 4818
+ 1286 1
= 4820 117
imp 4821 89
all 4822
imp 4823 89
* 1286 17
+ 4825 1
= 4826 153
imp 4827 89
all 4828
imp 4829 89
imp 113 4830
imp 4824 4831
all 4832
all 4833
spec 162 376 2019
spec 4834 17 4835
spec 4819 5 4836
spec 4805 1 4837
mp 1449 4838 2019
mp 113 4839 2019
mp 4497 4794 4840
intro 4841
intro 4842
intro 4843
gen 4844
gen 4845
gen 4846
gen 4847
mp 1462 4491 4848
intro 4849
mp 1417 2019 2019
mp 1224 4851 2019
intro 4852
mp 1425 2019 2019
intro 4854
intro 4855
mp 1427 2019 4856
intro 4857
dne 4858
mp 1425 4853 4859
intro 4860
mp 1413 2019 2019
intro 4862
intro 4863
mp 1427 2019 4864
intro 4865
dne 4866
mp 1413 4861 4867
intro 4868
mp 1428 2019 2019
intro 4870
intro 4871
mp 1430 2019 4872
intro 4873
dne 4874
mp 1428 4869 4875
intro 4876
mp 1430 2019 4349
intro 4878
dne 4879
mp 1407 4877 4880
intro 4881
mp 1431 2019 2019
intro 4883
intro 4884
mp 1433 2019 4885
intro 4886
dne 4887
mp 1431 4882 4888
intro 4889
mp 1406 2019 2019
intro 4891
intro 4892
mp 1433 2019 4893
intro 4894
dne 4895
mp 1406 4890 4896
intro 4897
mp 1434 4898 2019
intro 4899
intro 4900
intro 4901
gen 4902
gen 4903
gen 4904
gen 4905
mp 1445 4850 4906
intro 4907
imp 1581 1340
imp 1518 1340
imp 1282 1599
all 4911
all 4912
imp 4913 1302
imp 4914 89
imp 4915 89
imp 252 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
= 1048 272
imp 4925 89
imp 4924 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
= 1623 117
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 1538 4936
imp 1622 4937
imp 4938 89
imp 4931 4939
imp 4940 89
imp 4941 89
imp 4910 4942
imp 4943 89
imp 4944 89
imp 4909 4945
imp 4946 89
imp 1368 1370
imp 4947 4948
imp 2059 1518
imp 1805 1518
imp 2844 2077
all 4952
all 4953
imp 4954 2864
imp 4955 89
imp 4956 89
imp 252 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 3126
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 1814 3197
imp 2100 4971
imp 4972 89
imp 4970 4973
imp 4974 89
imp 4975 89
imp 4951 4976
imp 4977 89
imp 4978 89
imp 4950 4979
imp 4980 89
imp 4924 1531
imp 4981 4982
all 4983
imp 2220 3161
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 1876 3222
imp 2229 4990
imp 4991 89
imp 4989 4992
imp 4993 89
imp 4994 89
imp 1868 4995
imp 4996 89
imp 4997 89
imp 2189 4998
imp 4999 89
imp 2141 1807
imp 5000 5001
all 5002
all 5003
imp 2927 1371
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
= 2740 17
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 1377 5014
imp 2739 5015
imp 5016 89
imp 5009 5017
imp 5018 89
imp 5019 89
imp 1341 5020
imp 5021 89
imp 5022 89
imp 2913 5023
imp 5024 89
imp 5025 3337
all 5026
all 5027
all 5028
spec 1399 132 2019
spec 5029 117 5030
spec 5004 17 5031
spec 4984 5 5032
spec 4949 1 5033
mp 1393 5034 2019
mp 1214 5035 2019
intro 5036
gen 5037
intro 5038
gen 5039
gen 5040
gen 5041
gen 5042
mp 1440 4908 5043
intro 5044
= 4207 132
imp 1344 1189
imp 5047 89
imp 5048 89
imp 252 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
= 639 1288
imp 5058 89
all 5059
imp 5060 89
+ 1293 132
= 17 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5061 5067
imp 5068 89
imp 5069 89
imp 4913 5070
imp 5071 89
imp 5072 89
imp 252 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 4924 109
imp 5081 5082
= 639 2850
imp 5084 89
all 5085
imp 5086 89
+ 2855 132
= 17 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5087 5093
imp 5094 89
imp 5095 89
imp 4954 5096
imp 5097 89
imp 5098 89
imp 252 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 4965 109
imp 5107 5108
all 5109
imp 2259 1072
imp 5111 89
imp 5112 89
imp 252 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 2270 109
imp 5121 5122
all 5123
all 5124
spec 1088 272 2019
spec 5125 117 5126
spec 5110 1 5127
spec 5083 5 5128
mp 1368 5129 2019
mp 5057 5130 2019
subst 4925 1 5 5131 2019
intro 5132
mp 1370 2019 2019
intro 5134
intro 5135
mp 1372 2019 5136
intro 5137
dne 5138
mp 1370 5133 5139
intro 5140
mp 1368 2019 2019
intro 5142
intro 5143
mp 1372 2019 5144
intro 5145
dne 5146
mp 1368 5141 5147
intro 5148
mp 1373 5149 2019
mp 5046 2019 5150
intro 5151
gen 5152
mp 1375 2019 5153
intro 5154
dne 5155
intro 5156
mp 1384 2019 2019
intro 5158
intro 5159
mp 1386 2019 5160
intro 5161
dne 5162
mp 1384 5157 5163
intro 5164
mp 1376 2019 2019
intro 5166
intro 5167
mp 1386 2019 5168
intro 5169
dne 5170
mp 1376 5165 5171
intro 5172
mp 1387 2019 2019
intro 5174
intro 5175
mp 1389 2019 5176
intro 5177
dne 5178
mp 1387 5173 5179
intro 5180
mp 1341 2019 2019
intro 5182
intro 5183
mp 1389 2019 5184
intro 5185
dne 5186
mp 1341 5181 5187
intro 5188
mp 1390 2019 2019
intro 5190
intro 5191
mp 1392 2019 5192
intro 5193
dne 5194
mp 1390 5189 5195
intro 5196
mp 1339 2019 2019
intro 5198
intro 5199
mp 1392 2019 5200
intro 5201
dne 5202
mp 1339 5197 5203
intro 5204
mp 1393 5205 2019
intro 5206
intro 5207
gen 5208
gen 5209
gen 5210
gen 5211
gen 5212
mp 1400 5045 5213
intro 5214
imp 1269 89
all 5216
imp 760 1599
all 5218
all 5219
imp 5220 854
imp 5221 89
imp 5222 89
imp 252 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
spec 912 132 2019
spec 5234 5 5235
imp 3159 89
all 5237
imp 2966 89
all 5239
imp 5240 89
spec 912 272 2019
spec 5241 132 5242
* 17 596
* 5244 1
= 5245 272
imp 5246 89
all 5247
imp 5248 89
= 2101 117
imp 5250 89
all 5251
imp 5252 89
* 17 117
= 5245 5254
imp 5255 89
all 5256
imp 5257 89
* 117 767
* 5259 1
= 5260 153
imp 5261 89
all 5262
imp 5263 89
imp 5264 2234
imp 1224 5265
* 151 1
= 5267 3800
imp 5268 89
all 5269
imp 5270 89
imp 5271 917
imp 1377 5272
all 5273
spec 1233 5 2019
spec 5274 589 5275
spec 5266 17 5276
= 1048 0
subst 1742 5 0 2019 2468
spec 49 17 2019
subst 5278 0 5 5279 5280
= 1 5254
refl 4207
law 5283
subst 5282 4207 132 2019 5284
subst 4269 4207 0 5281 5285
mp 1518 2019 5286
intro 5287
mp 1565 5277 5288
= 5260 5
imp 5290 89
all 5291
imp 5292 89
subst 5293 132 4207 5285 2019
mp 5258 5289 5294
mp 5253 2019 5295
intro 5296
= 5245 5
imp 5298 89
all 5299
imp 5300 89
= 5260 17
imp 5302 89
all 5303
imp 5304 89
imp 917 5293
imp 5305 5306
* 132 800
* 5308 1
= 5309 17
imp 5310 89
all 5311
imp 5312 89
= 5309 5
imp 5314 89
all 5315
imp 5316 89
imp 917 5317
imp 5313 5318
all 5319
spec 925 927 2019
spec 5320 1 5321
spec 5307 132 5322
imp 4019 1599
all 5324
all 5325
s 5308
+ 5327 1
= 5328 4025
imp 5329 89
all 5330
imp 5331 89
+ 4030 5308
= 17 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5332 5338
imp 5339 89
imp 5340 89
imp 5326 5341
imp 5342 89
imp 5343 89
imp 252 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
= 639 589
imp 5353 89
all 5354
imp 5355 89
= 4795 596
imp 5357 89
all 5358
imp 5359 89
imp 3964 2077
all 5361
all 5362
* 272 1239
s 5364
+ 5365 1
= 5366 3970
imp 5367 89
all 5368
imp 5369 89
+ 3975 5364
= 17 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5370 5376
imp 5377 89
imp 5378 89
imp 5363 5379
imp 5380 89
imp 5381 89
imp 252 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 3320 5293
imp 5390 5391
imp 5360 5392
= 4806 767
imp 5394 89
all 5395
imp 5396 89
= 174 3346
imp 5398 89
all 5399
imp 5400 89
imp 5401 2206
all 5402
all 5403
s 2848
* 5405 5
s 5406
= 639 5407
imp 5408 89
all 5409
imp 5410 89
* 1 5407
+ 5412 132
= 17 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 5411 5418
imp 5419 89
imp 5420 89
imp 5404 5421
imp 5422 89
imp 5423 89
imp 252 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 3373 917
imp 5432 5433
imp 5397 5434
all 5435
s 1583
= 174 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 2716
all 5442
all 5443
s 3293
* 5445 5
s 5446
= 639 5447
imp 5448 89
all 5449
imp 5450 89
* 1 5447
+ 5452 132
= 17 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5451 5458
imp 5459 89
imp 5460 89
imp 5444 5461
imp 5462 89
imp 5463 89
imp 252 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 2730 917
imp 5472 5473
imp 4824 5474
all 5475
all 5476
v n15
* 5 5478
s 5479
+ 5480 1
= 5481 278
imp 5482 89
all 5483
imp 5484 89
+ 283 5479
= 132 5486
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 5485 5491
imp 5492 89
imp 271 5493
imp 1170 5494
all 5495
all 5496
imp 5497 1189
imp 5498 89
imp 5499 89
imp 252 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 1001 5494
all 5509
all 5510
imp 5511 1036
imp 5512 89
imp 5513 89
imp 252 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 917
imp 5508 5523
imp 137 5524
all 5525
all 5526
all 5527
spec 1221 589 2019
spec 5528 376 5529
spec 5477 272 5530
spec 5436 927 5531
spec 5393 1 5532
= 1577 132
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
= 2055 5
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
= 7 596
imp 5544 89
all 5545
imp 5546 89
imp 5543 5547
spec 636 272 2019
spec 5548 117 5549
mp 5538 5550 2019
mp 5356 5533 5551
imp 1602 1189
imp 5553 89
imp 5554 89
imp 252 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
= 4127 3970
imp 5564 89
all 5565
imp 5566 89
+ 3975 4125
= 17 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5567 5573
imp 5574 89
imp 5575 89
imp 5363 5576
imp 5577 89
imp 5578 89
imp 252 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 2814 5587
spec 4198 117 4199
spec 5588 5 5589
mp 5563 5590 2019
mp 5352 5552 5591
mp 3159 5592 2019
mp 5301 5323 5593
spec 3321 1 2019
mp 3159 5595 2019
mp 445 5594 5596
mp 5249 5297 5597
intro 5598
imp 2814 4925
spec 5600 5 2019
mp 5563 5601 2019
mp 5046 5599 5602
mp 89 2019 5603
intro 5604
gen 5605
mp 5238 5243 5606
intro 5607
dne 5608
mp 89 2019 5609
intro 5610
gen 5611
mp 5217 5236 5612
intro 5613
dne 5614
intro 5615
dne 5616
intro 5617
mp 1320 2019 5618
imp 1613 89
all 5620
spec 5241 17 5242
= 1418 17
imp 5623 89
all 5624
imp 5625 89
imp 917 1422
imp 5626 5627
all 5628
spec 925 5 2019
spec 5629 1 5630
spec 923 132 5631
imp 3148 5096
imp 5633 89
imp 5634 89
imp 252 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
= 2055 272
imp 5644 89
all 5645
imp 5646 89
= 4795 3295
imp 5648 89
all 5649
imp 5650 89
+ 3300 272
= 17 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5651 5657
imp 5658 89
imp 5659 89
imp 3292 5660
imp 5661 89
imp 5662 89
imp 252 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 2814 921
imp 5671 5672
imp 5647 5673
= 2184 589
imp 5675 89
all 5676
imp 5677 89
= 639 3348
imp 5679 89
all 5680
imp 5681 89
+ 3353 132
= 17 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5682 5688
imp 5689 89
imp 5690 89
imp 3345 5691
imp 5692 89
imp 5693 89
imp 252 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 2875 917
imp 5702 5703
imp 5678 5704
all 5705
= 2694 117
imp 5707 89
all 5708
imp 5709 89
= 174 2190
imp 5711 89
all 5712
imp 5713 89
imp 5714 2716
all 5715
all 5716
* 5437 5
s 5718
= 639 5719
imp 5720 89
all 5721
imp 5722 89
* 1 5719
+ 5724 132
= 17 5725
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5723 5730
imp 5731 89
imp 5732 89
imp 5717 5733
imp 5734 89
imp 5735 89
imp 252 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 5473
imp 5710 5745
all 5746
all 5747
spec 5528 272 5529
spec 5748 117 5749
spec 5706 5 5750
spec 5674 1 5751
mp 5537 5752 2019
mp 5643 5753 2019
mp 1613 5754 2019
mp 917 5632 5755
spec 443 17 2019
spec 5600 1 2019
mp 1613 5758 2019
mp 1370 5757 5759
intro 5760
mp 445 5756 5761
mp 3123 2019 5762
intro 5763
gen 5764
mp 5621 5622 5765
intro 5766
dne 5767
intro 5768
gen 5769
intro 5770
mp 1321 5619 5771
intro 5772
intro 5773
intro 5774
intro 5775
intro 5776
gen 5777
gen 5778
gen 5779
gen 5780
gen 5781
mp 1333 5215 5782
intro 5783
spec 333 1 2019
= 132 198
imp 5786 89
all 5787
spec 203 117 2019
mp 1377 5789 2019
= 153 17
* 153 198
= 5792 225
* 151 198
* 117 198
= 5794 5795
= 151 117
imp 5796 5797
* 1128 198
= 5799 226
= 1128 5
imp 5800 5801
all 5802
spec 234 153 2019
spec 5803 17 5804
spec 5798 1 5805
= 5267 331
* 151 272
= 5808 1
* 2037 5
* 1758 17
= 5811 1
spec 2311 17 2312
subst 5812 151 4571 5813 2019
* 5 2306
= 1 5811
* 2306 5
* 132 272
* 5818 17
= 5819 1
* 5 132
* 117 5821
* 17 272
* 132 5823
= 5824 1
* 4566 132
* 4571 1
* 17 1418
= 5827 5828
* 153 1
* 117 59
= 5830 5831
all 5832
spec 86 5 2019
spec 5833 117 5834
spec 5829 132 5835
* 153 132
= 5808 2310
refl 5837
law 5839
subst 5838 153 4566 4581 5840
= 1 5808
* 132 70
= 5267 5843
* 3839 1
* 272 59
= 5845 5846
all 5847
spec 86 117 2019
spec 5848 5 5849
spec 5844 132 5850
subst 5842 5837 5822 5851 5840
subst 5825 5837 5826 5841 5852
subst 5825 5826 5815 5836 5853
* 117 3800
* 132 3810
= 5856 1418
spec 2311 5 2312
refl 5855
law 5859
subst 5857 3800 5821 5858 5860
* 5818 1
* 132 1273
= 5862 5863
spec 5848 132 5849
spec 5864 5 5865
subst 5820 5855 5822 5861 5866
subst 5820 5822 5815 5854 5867
= 5811 1369
refl 5810
law 5870
subst 5869 2037 2306 2313 5871
subst 5812 5817 5815 5868 5872
subst 5816 5810 5815 5873 5871
subst 5809 5826 5815 5836 5841
subst 5809 5815 5810 5874 5875
subst 5809 5810 4571 5814 5876
subst 5807 132 198 2019 5877
mp 5793 5806 5878
mp 5791 2019 5879
intro 5880
gen 5881
mp 5788 5790 5882
intro 5883
dne 5884
mp 914 5785 5885
intro 5886
mp 335 2019 5887
intro 5888
gen 5889
mp 1228 2019 5890
intro 5891
dne 5892
intro 5893
intro 5894
gen 5895
gen 5896
gen 5897
mp 1234 5784 5898
intro 5899
spec 5241 1 5242
= 1418 117
imp 5902 89
all 5903
imp 5904 89
= 4795 1288
imp 5906 89
all 5907
imp 5908 89
+ 1293 272
= 17 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 5909 5915
imp 5916 89
imp 5917 89
imp 4913 5918
imp 5919 89
imp 5920 89
imp 252 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
s 4210
+ 5930 1
= 5931 1288
imp 5932 89
all 5933
imp 5934 89
+ 1293 4210
= 17 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5935 5941
imp 5942 89
imp 5943 89
imp 4913 5944
imp 5945 89
imp 5946 89
imp 252 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
s 4277
+ 5956 1
= 5957 2850
imp 5958 89
all 5959
imp 5960 89
+ 2855 4277
= 17 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5961 5967
imp 5968 89
imp 5969 89
imp 4954 5970
imp 5971 89
imp 5972 89
imp 252 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 4965 3901
imp 5981 5982
imp 3289 2206
all 5984
all 5985
= 639 3295
imp 5987 89
all 5988
imp 5989 89
+ 3300 132
= 17 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 5990 5996
imp 5997 89
imp 5998 89
imp 5986 5999
imp 6000 89
imp 6001 89
imp 252 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 5986 3309
imp 6011 89
imp 6012 89
imp 252 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 109
imp 6010 6022
all 6023
imp 2719 1072
imp 6025 89
imp 6026 89
imp 252 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 2730 109
imp 6035 6036
all 6037
all 6038
spec 1088 589 2019
spec 6039 132 6040
spec 6024 331 6041
spec 5983 17 6042
imp 588 2077
all 6044
all 6045
= 5957 3073
imp 6047 89
all 6048
imp 6049 89
+ 3078 4277
= 17 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6050 6056
imp 6057 89
imp 6058 89
imp 6046 6059
imp 6060 89
imp 6061 89
imp 252 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
+ 1583 596
= 174 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 2077
all 6076
all 6077
* 596 117
s 6079
+ 6080 1
+ 800 272
s 6082
* 6083 5
s 6084
= 6081 6085
imp 6086 89
all 6087
imp 6088 89
* 1 6085
+ 6090 6079
= 17 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6089 6096
imp 6097 89
imp 6098 89
imp 6078 6099
imp 6100 89
imp 6101 89
imp 252 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 2141 6110
+ 2061 589
= 174 6112
imp 6113 89
all 6114
imp 6115 89
imp 6116 2206
all 6117
all 6118
* 767 117
s 6120
+ 6121 1
+ 1239 132
s 6123
* 6124 5
s 6125
= 6122 6126
imp 6127 89
all 6128
imp 6129 89
* 1 6126
+ 6131 6120
= 17 6132
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 6130 6137
imp 6138 89
imp 6139 89
imp 6119 6140
imp 6141 89
imp 6142 89
imp 252 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 4166 6151
all 6152
= 4806 2850
imp 6154 89
all 6155
imp 6156 89
+ 2855 589
= 17 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6157 6163
imp 6164 89
imp 6165 89
imp 3148 6166
imp 6167 89
imp 6168 89
imp 252 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 760 2716
all 6178
all 6179
imp 6180 854
imp 6181 89
imp 6182 89
imp 252 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
+ 2190 589
= 174 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 2716
all 6197
all 6198
+ 1583 132
s 6200
* 6201 5
s 6202
= 1130 6203
imp 6204 89
all 6205
imp 6206 89
* 1 6203
+ 6208 1128
= 17 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6207 6214
imp 6215 89
imp 6216 89
imp 6199 6217
imp 6218 89
imp 6219 89
imp 252 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6191 6228
all 6229
all 6230
imp 3320 6231
imp 760 5494
all 6233
all 6234
imp 6235 854
imp 6236 89
imp 6237 89
imp 252 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 1124 5494
all 6247
all 6248
imp 6249 1148
imp 6250 89
imp 6251 89
imp 252 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6246 6260
all 6261
all 6262
imp 4166 6263
all 6264
spec 1165 589 2019
spec 6265 272 6266
spec 6232 117 6267
mp 6177 6268 2019
spec 6153 5 6269
spec 6111 1 6270
mp 5231 6271 2019
subst 6070 552 132 2019 6272
mp 5955 6043 6273
mp 5929 6274 2019
= 331 331
= 1418 3800
imp 6277 89
spec 6278 1 2019
mp 6276 6279 3888
intro 6280
subst 1277 331 17 6275 6281
mp 5905 2019 6282
intro 6283
gen 6284
mp 5233 5901 6285
intro 6286
dne 6287
mp 335 2019 6288
intro 6289
gen 6290
mp 136 2019 6291
intro 6292
dne 6293
intro 6294
intro 6295
intro 6296
gen 6297
gen 6298
gen 6299
gen 6300
gen 6301
mp 1222 5900 6302
intro 6303
imp 870 1105
all 6305
all 6306
imp 6307 986
imp 6308 89
imp 6309 89
imp 252 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
+ 767 866
= 174 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 1105
all 6324
all 6325
+ 589 638
s 6327
* 6328 5
s 6329
= 1130 6330
imp 6331 89
all 6332
imp 6333 89
* 1 6330
+ 6335 1128
= 17 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6334 6341
imp 6342 89
imp 6343 89
imp 6326 6344
imp 6345 89
imp 6346 89
imp 252 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6318 6355
all 6356
imp 1161 6357
all 6358
+ 596 0
= 174 6360
imp 6361 89
all 6362
imp 6363 89
imp 6364 1017
all 6365
all 6366
s 2037
+ 6368 1
+ 272 0
s 6370
* 6371 5
s 6372
= 6369 6373
imp 6374 89
all 6375
imp 6376 89
* 1 6373
+ 6378 2037
= 17 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 6377 6384
imp 6385 89
imp 6386 89
imp 6367 6387
imp 6388 89
imp 6389 89
imp 252 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 3065 6398
all 6399
ind 1161
+ 767 0
= 174 6402
imp 6403 89
all 6404
imp 6405 89
imp 6406 1105
all 6407
all 6408
+ 589 0
s 6410
* 6411 5
s 6412
= 742 6413
imp 6414 89
all 6415
imp 6416 89
* 1 6413
+ 6418 117
= 17 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 6417 6424
imp 6425 89
imp 6426 89
imp 6409 6427
imp 6428 89
imp 6429 89
imp 252 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
= 1 69
= 70 17
imp 3626 970
spec 972 117 2019
spec 6441 1 6442
mp 3065 6443 2019
subst 2612 1 51 6444 2621
spec 53 5 2019
subst 6440 51 1 6445 6446
refl 59
law 6448
subst 6439 59 5 6447 6449
imp 588 1105
all 6451
all 6452
= 4795 3073
imp 6454 89
all 6455
imp 6456 89
+ 3078 272
= 17 6458
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 6457 6463
imp 6464 89
imp 6465 89
imp 6453 6466
imp 6467 89
imp 6468 89
imp 252 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
+ 17 0
= 1 4761
add0 17
law 6480
refl 6478
law 6482
subst 6479 6478 17 6481 6483
subst 6477 17 6478 6484 2019
subst 6438 5 59 6450 6485
intro 6486
gen 6487
mp 6400 6401 6488
= 5 2310
imp 6490 89
imp 1269 6491
imp 6492 89
imp 6493 89
all 6494
imp 4083 1255
all 6496
all 6497
= 742 4092
imp 6499 89
all 6500
imp 6501 89
+ 4097 117
= 17 6503
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 6502 6508
imp 6509 89
imp 6510 89
imp 6498 6511
imp 6512 89
imp 6513 89
imp 252 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
= 5 4118
imp 6523 89
imp 1613 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6522 6529
imp 870 1599
all 6531
all 6532
imp 6533 986
imp 6534 89
imp 6535 89
imp 252 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
= 5 4222
imp 6545 89
imp 2141 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6544 6551
all 6552
spec 1058 132 2019
spec 6553 5 6554
spec 6530 1 6555
mp 6318 6556 2019
+ 800 1286
= 174 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 1255
all 6563
all 6564
+ 596 640
s 6566
* 6567 5
s 6568
= 4520 6569
imp 6570 89
all 6571
imp 6572 89
* 1 6569
+ 6574 4518
= 17 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6573 6580
imp 6581 89
imp 6582 89
imp 6565 6583
imp 6584 89
imp 6585 89
imp 252 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
+ 1239 2848
= 174 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 1599
all 6600
all 6601
s 6319
* 6603 5
s 6604
= 742 6605
imp 6606 89
all 6607
imp 6608 89
* 1 6605
+ 6610 117
= 17 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6609 6616
imp 6617 89
imp 6618 89
imp 6602 6619
imp 6620 89
imp 6621 89
imp 252 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
* 331 272
* 3800 589
= 6632 1
* 117 2310
* 132 927
= 6635 1418
subst 1742 5 2310 2019 2468
refl 6634
law 6638
subst 6636 2310 5 6637 6639
* 1 874
= 1 6635
= 6635 1
* 1048 272
* 5821 1
* 5 1418
= 6645 6646
spec 85 117 4232
spec 6647 272 6648
= 6632 4118
spec 4579 1 4580
refl 6631
law 6652
subst 6650 331 1048 6651 6653
= 1 6632
* 3800 1
* 132 59
= 6656 6657
spec 5848 1 5849
spec 6658 272 6659
subst 6655 6631 6634 6660 6653
subst 6643 6631 6644 6654 6661
subst 6643 6644 6641 6649 6662
subst 6642 6634 6641 6663 6639
subst 6633 6644 6641 6649 6654
subst 6633 6641 6634 6664 6665
subst 6633 6634 153 6640 6666
imp 588 1599
all 6668
all 6669
* 4277 800
s 6671
+ 6672 1
= 6673 3073
imp 6674 89
all 6675
imp 6676 89
+ 3078 6671
= 17 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6677 6683
imp 6684 89
imp 6685 89
imp 6670 6686
imp 6687 89
imp 6688 89
imp 252 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
s 138
+ 132 173
+ 272 117
s 6700
= 6701 1
+ 17 132
+ 51 6703
+ 272 376
= 1 6705
= 6705 1
+ 51 17
+ 132 6708
+ 272 4718
= 6710 1
+ 51 138
+ 51 6700
= 6713 309
+ 1 272
= 1334 6715
spec 15 132 2019
spec 6716 17 6717
refl 6712
law 6719
subst 6714 138 6703 6718 6720
+ 272 309
+ 51 1334
= 6722 6723
+ 589 8
+ 5 1577
= 6725 6726
all 6727
spec 34 132 2019
spec 6728 51 6729
spec 6724 17 6730
subst 6711 6712 6704 6721 6731
= 6705 1334
= 376 1
+ 17 51
+ 1 117
= 118 6736
spec 15 17 2019
spec 6737 51 6738
= 1 4753
= 4753 1
s 6478
= 4762 198
refl 6742
law 6744
subst 6743 6478 17 6481 6745
addS 17 0
law 6747
subst 6741 6742 173 6746 6748
refl 6735
law 6750
subst 6740 6735 173 6749 6751
subst 6734 6735 6708 6739 6752
refl 6699
law 6754
subst 6733 173 6708 6753 6755
subst 6707 6709 6704 6732 6756
subst 6706 6699 6704 6757 6755
+ 6703 51
+ 117 272
+ 6760 51
= 6761 1
+ 17 4720
+ 117 309
+ 51 118
= 6764 6765
+ 132 8
+ 5 133
= 6767 6768
all 6769
spec 34 17 2019
spec 6770 51 6771
spec 6766 132 6772
+ 17 4758
+ 272 51
+ 117 6775
= 6776 118
spec 6716 51 6717
refl 6774
law 6779
subst 6777 4758 4720 6778 6780
+ 6760 1
+ 117 1334
= 6782 6783
+ 132 5
+ 6785 1
= 6786 6767
all 6787
spec 23 17 2019
spec 6788 132 6789
spec 6784 51 6790
subst 6762 6774 6763 6781 6791
subst 6762 6763 6704 6773 6792
s 6703
= 1 6761
+ 6703 0
s 6796
+ 6760 0
s 6798
= 6799 198
add0 6703
law 6801
refl 6797
law 6803
subst 6800 6796 6703 6802 6804
addS 6703 0
law 6806
subst 6762 6797 6794 6805 6807
refl 6759
law 6809
subst 6795 6759 6794 6808 6810
= 6701 198
refl 6698
law 6813
subst 6812 138 6703 6718 6814
subst 6702 6794 6759 6811 6815
subst 6702 6759 6704 6793 6816
subst 6702 6704 6699 6758 6817
+ 800 596
= 174 6819
imp 6820 89
all 6821
imp 6822 89
imp 6823 1255
all 6824
all 6825
+ 596 272
s 6827
* 6828 5
s 6829
= 5931 6830
imp 6831 89
all 6832
imp 6833 89
* 1 6830
+ 6835 4210
= 17 6836
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
imp 6834 6841
imp 6842 89
imp 6843 89
imp 6826 6844
imp 6845 89
imp 6846 89
imp 252 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
+ 1239 767
= 174 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 1599
all 6861
all 6862
s 1120
* 6864 5
s 6865
= 742 6866
imp 6867 89
all 6868
imp 6869 89
* 1 6866
+ 6871 117
= 17 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
imp 6879 89
imp 6863 6880
imp 6881 89
imp 6882 89
imp 252 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
s 6856
= 174 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 1599
all 6897
all 6898
s 6864
* 6900 5
s 6901
= 4089 6902
imp 6903 89
all 6904
imp 6905 89
* 1 6902
+ 6907 4087
= 17 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 6906 6913
imp 6914 89
imp 6915 89
imp 6899 6916
imp 6917 89
imp 6918 89
imp 252 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6891 6927
imp 870 2077
all 6929
all 6930
= 4127 879
imp 6932 89
all 6933
imp 6934 89
+ 884 4125
= 17 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6935 6941
imp 6942 89
imp 6943 89
imp 6931 6944
imp 6945 89
imp 6946 89
imp 252 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 2966 6955
all 6956
spec 907 272 2019
spec 6957 138 6958
spec 6928 331 6959
= 6081 6866
imp 6961 89
all 6962
imp 6963 89
+ 6871 6079
= 17 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6964 6970
imp 6971 89
imp 6972 89
imp 6863 6973
imp 6974 89
imp 6975 89
imp 252 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 1613 6984
spec 6985 1 2019
mp 1269 6986 2019
mp 6855 6960 6987
subst 6697 6698 6699 6818 6988
subst 6630 6631 153 6667 6989
intro 6990
mp 6490 2019 2019
intro 6992
intro 6993
mp 6492 2019 6994
intro 6995
dne 6996
mp 6490 6991 6997
intro 6998
mp 1269 2019 2019
intro 7000
intro 7001
mp 6492 2019 7002
intro 7003
dne 7004
mp 1269 6999 7005
intro 7006
mp 6493 7007 2019
mp 6594 2019 7008
intro 7009
gen 7010
mp 6495 6557 7011
intro 7012
dne 7013
intro 7014
gen 7015
intro 7016
gen 7017
mp 6359 6489 7018
intro 7019
gen 7020
gen 7021
gen 7022
mp 1166 6304 7023
intro 7024
imp 4083 1017
all 7026
all 7027
= 639 4092
imp 7029 89
all 7030
imp 7031 89
+ 4097 132
= 17 7033
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 7032 7038
imp 7039 89
imp 7040 89
imp 7028 7041
imp 7042 89
imp 7043 89
imp 252 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7028 6511
imp 7053 89
imp 7054 89
imp 252 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7063 109
imp 7052 7064
all 7065
all 7066
imp 1087 7067
all 7068
= 639 239
imp 7070 89
all 7071
imp 7072 89
+ 244 132
= 17 7074
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
imp 7073 7079
imp 7080 89
imp 7081 89
imp 3040 7082
imp 7083 89
imp 7084 89
imp 252 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 3051 109
imp 7093 7094
all 7095
all 7096
ind 1087
mp 3051 3068 2019
subst 2612 1 51 7099 2621
spec 3066 5 3067
mp 7093 7101 2019
subst 2608 51 1 7100 7102
intro 7103
intro 7104
gen 7105
gen 7106
mp 7097 7098 7107
= 17 4578
imp 7109 89
imp 1530 7110
imp 7111 89
imp 7112 89
all 7113
imp 4019 1105
all 7115
all 7116
imp 7117 4039
imp 7118 89
imp 7119 89
imp 252 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 1313 6491
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7128 7133
imp 870 1255
all 7135
all 7136
imp 7137 986
imp 7138 89
imp 7139 89
imp 252 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 1664 6524
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7148 7153
all 7154
spec 1058 117 2019
spec 7155 17 7156
spec 7134 5 7157
mp 7052 7158 2019
= 17 2310
imp 7160 89
imp 1313 7161
imp 7162 89
imp 7163 89
all 7164
= 639 4025
imp 7166 89
all 7167
imp 7168 89
+ 4030 132
= 17 7170
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 7169 7175
imp 7176 89
imp 7177 89
imp 7117 7178
imp 7179 89
imp 7180 89
imp 252 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 3964 1255
all 7190
all 7191
imp 7192 3984
imp 7193 89
imp 7194 89
imp 252 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 3159 6524
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7203 7208
spec 6553 117 6554
spec 7209 5 7210
mp 7189 7211 2019
= 117 17
= 132 1
* 17 589
= 7215 1
mp 7160 2019 2019
intro 7217
intro 7218
mp 7162 2019 7219
intro 7220
dne 7221
refl 17
law 7223
subst 1510 17 2310 7222 7224
= 7215 4118
imp 1285 5070
imp 7227 89
imp 7228 89
imp 252 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
= 4795 2850
imp 7238 89
all 7239
imp 7240 89
+ 2855 272
= 17 7242
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 7241 7247
imp 7248 89
imp 7249 89
imp 3148 7250
imp 7251 89
imp 7252 89
imp 252 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 3159 2608
imp 7261 7262
imp 3292 5999
imp 7264 89
imp 7265 89
imp 252 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 3320 109
imp 7274 7275
all 7276
spec 7277 5 2019
spec 7263 1 7278
= 117 273
imp 7280 89
imp 7237 7281
mp 7237 2019 2019
intro 7283
intro 7284
mp 7282 2019 7285
intro 7286
dne 7287
mp 7237 7279 7288
mp 1313 2019 2019
intro 7290
intro 7291
mp 7162 2019 7292
intro 7293
dne 7294
mp 1313 7289 7295
refl 273
law 7297
subst 7226 5 1 7296 7298
subst 7216 2310 17 7225 7299
mp 7280 2019 2019
intro 7301
intro 7302
mp 7282 2019 7303
intro 7304
dne 7305
subst 7214 273 17 7300 7306
mp 7213 2019 7307
intro 7308
gen 7309
mp 7165 7212 7310
intro 7311
dne 7312
mp 37 2019 7313
intro 7314
gen 7315
mp 7114 7159 7316
intro 7317
dne 7318
intro 7319
intro 7320
gen 7321
gen 7322
intro 7323
gen 7324
mp 7069 7108 7325
gen 7326
mp 1089 7025 7327
intro 7328
imp 7114 89
= 117 2310
imp 7331 89
imp 1313 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
* 640 17
s 7338
= 7 7339
imp 7340 89
all 7341
imp 7342 89
* 1 7339
+ 7344 5
= 117 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 7343 7350
imp 7351 89
imp 7352 89
all 7353
= 272 264
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 262 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
all 7364
spec 413 5 2019
spec 7365 1 7366
spec 411 117 7367
= 132 4118
imp 7369 89
imp 3159 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
spec 7373 1 2019
= 132 245
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 243 7381
imp 7382 89
= 589 264
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 262 7388
imp 7389 89
= 589 1097
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 1096 7395
imp 7396 89
imp 7390 7397
imp 1170 7398
all 7399
all 7400
= 174 1175
imp 7402 89
all 7403
imp 7404 89
+ 1180 17
= 132 7406
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
imp 7405 7411
imp 7412 89
imp 7413 89
imp 7401 7414
imp 7415 89
imp 7416 89
imp 7383 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
spec 1311 17 2019
= 237 3745
imp 7424 89
all 7425
imp 7426 89
* 1 3745
+ 7428 51
= 117 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7427 7434
imp 7435 89
* 276 132
s 7437
= 1004 7438
imp 7439 89
all 7440
imp 7441 89
* 1 7438
+ 7443 1002
= 272 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7442 7449
imp 7450 89
imp 824 7451
imp 1001 7452
all 7453
all 7454
imp 7455 7353
imp 7456 89
imp 7457 89
imp 7436 7458
imp 7459 89
spec 7420 5 2019
mp 7436 2019 2019
= 742 2848
imp 7463 89
all 7464
imp 7465 89
= 7 461
imp 7467 89
all 7468
imp 7469 89
* 1 461
+ 7471 5
= 589 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7470 7477
imp 7478 89
s 376
* 7480 272
s 7481
= 1092 7482
imp 7483 89
all 7484
imp 7485 89
* 1 7482
+ 7487 1090
= 589 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7486 7493
imp 7494 89
imp 7479 7495
imp 7466 7496
* 276 589
s 7498
= 1242 7499
imp 7500 89
all 7501
imp 7502 89
* 1 7499
+ 7504 1240
= 596 7505
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
imp 7503 7510
imp 7511 89
imp 605 7512
imp 3964 7513
all 7514
spec 7515 5 2019
spec 7497 1 7516
= 2055 1286
imp 7518 89
all 7519
imp 7520 89
= 742 767
imp 7522 89
all 7523
imp 7524 89
= 2184 5
imp 7526 89
all 7527
imp 7528 89
imp 7529 3595
imp 7525 7530
= 639 17
imp 7532 89
all 7533
imp 7534 89
= 639 5
imp 7536 89
all 7537
imp 7538 89
imp 113 7539
imp 7535 7540
all 7541
spec 130 6 2019
spec 7542 589 7543
spec 7531 866 7544
mp 1001 7545 2019
spec 107 589 2019
mp 7521 7546 7547
mp 4083 7517 7548
mp 824 7549 2019
intro 7550
intro 7551
gen 7552
gen 7553
mp 7455 2019 7554
mp 7352 7555 2019
intro 7556
mp 7457 7462 7557
intro 7558
mp 7460 7461 7559
intro 7560
mp 7422 7423 7561
intro 7562
mp 1313 2019 7563
* 4090 17
s 7565
= 929 7566
imp 7567 89
all 7568
imp 7569 89
* 1 7566
+ 7571 927
= 117 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7570 7577
imp 7578 89
= 639 7566
imp 7580 89
all 7581
imp 7582 89
+ 7571 132
= 117 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7583 7589
imp 7590 89
* 4023 117
s 7592
= 4795 7593
imp 7594 89
all 7595
imp 7596 89
* 1 7593
+ 7598 272
= 132 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7597 7604
imp 7605 89
= 7 7593
imp 7607 89
all 7608
imp 7609 89
+ 7598 5
= 132 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7610 7616
imp 7617 89
imp 7618 7214
imp 7606 7619
* 3968 132
s 7621
= 174 7622
imp 7623 89
all 7624
imp 7625 89
* 1 7622
+ 7627 17
= 272 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 7626 7633
imp 7634 89
= 7 7622
imp 7636 89
all 7637
imp 7638 89
+ 7627 5
= 272 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7639 7645
imp 7646 89
imp 7647 109
imp 7635 7648
all 7649
= 174 461
imp 7651 89
all 7652
imp 7653 89
+ 7471 17
= 589 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7654 7660
imp 7661 89
imp 7479 109
imp 7662 7663
all 7664
all 7665
= 596 539
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 537 7671
imp 7672 89
= 596 694
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
imp 693 7678
imp 7679 89
imp 7680 109
imp 7673 7681
all 7682
all 7683
all 7684
spec 707 17 2019
spec 7685 5 7686
spec 7666 638 7687
spec 7650 117 7688
spec 7620 2310 7689
mp 7591 7690 2019
= 4795 640
imp 7692 89
all 7693
imp 7694 89
= 4806 866
imp 7696 89
all 7697
imp 7698 89
* 866 117
s 7700
= 7 7701
imp 7702 89
all 7703
imp 7704 89
* 1 7701
+ 7706 5
= 132 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7705 7712
imp 7713 89
= 837 7593
imp 7715 89
all 7716
imp 7717 89
+ 7598 835
= 132 7719
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 7718 7724
imp 7725 89
imp 7714 7726
imp 7699 7727
imp 4083 7452
all 7729
spec 7730 132 2019
spec 7728 1 7731
spec 97 638 2019
mp 7695 7732 7733
mp 7352 7734 2019
mp 7579 7691 7735
mp 7331 7564 7736
intro 7737
mp 7334 7376 7738
intro 7739
mp 7375 2019 7740
intro 7741
gen 7742
mp 7354 7368 7743
intro 7744
dne 7745
intro 7746
mp 985 2019 2019
intro 7748
intro 7749
mp 987 2019 7750
intro 7751
dne 7752
mp 985 7747 7753
intro 7754
mp 873 2019 2019
intro 7756
intro 7757
mp 987 2019 7758
intro 7759
dne 7760
mp 873 7755 7761
intro 7762
mp 988 2019 2019
intro 7764
intro 7765
mp 990 2019 7766
intro 7767
dne 7768
mp 988 7763 7769
intro 7770
mp 252 2019 2019
intro 7772
intro 7773
mp 990 2019 7774
intro 7775
dne 7776
mp 252 7771 7777
intro 7778
mp 991 7779 2019
mp 7337 2019 7780
intro 7781
gen 7782
mp 993 2019 7783
intro 7784
dne 7785
mp 7330 2019 7786
intro 7787
gen 7788
mp 996 2019 7789
intro 7790
dne 7791
intro 7792
gen 7793
gen 7794
gen 7795
mp 1059 7329 7796
intro 7797
= 5 51
= 17 51
= 639 3745
imp 7801 89
all 7802
imp 7803 89
+ 7428 132
= 117 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7804 7810
imp 7811 89
= 7 3745
imp 7813 89
all 7814
imp 7815 89
+ 7428 5
= 117 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7816 7822
imp 7823 89
= 117 1
imp 7824 7825
imp 7812 7826
= 174 3823
imp 7828 89
all 7829
imp 7830 89
* 1 3823
+ 7832 17
= 132 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7831 7838
imp 7839 89
= 7 3823
imp 7841 89
all 7842
imp 7843 89
+ 7832 5
= 132 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7844 7850
imp 7851 89
imp 7852 109
imp 7840 7853
all 7854
= 589 539
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 537 7860
imp 7861 89
= 589 694
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 693 7867
imp 7868 89
imp 7869 109
imp 7862 7870
all 7871
all 7872
all 7873
spec 707 5 2019
spec 7874 1 7875
spec 705 0 7876
spec 7855 17 7877
spec 7827 51 7878
mp 957 7879 2019
mp 252 7880 2019
intro 7881
mp 957 2019 2019
intro 7883
intro 7884
mp 959 2019 7885
intro 7886
dne 7887
mp 957 7882 7888
intro 7889
mp 945 2019 2019
intro 7891
intro 7892
mp 959 2019 7893
intro 7894
dne 7895
mp 945 7890 7896
intro 7897
mp 960 2019 2019
intro 7899
intro 7900
mp 962 2019 7901
intro 7902
dne 7903
mp 960 7898 7904
intro 7905
mp 962 2019 7774
intro 7907
dne 7908
mp 252 7906 7909
intro 7910
mp 963 7911 2019
mp 7800 2019 7912
intro 7913
gen 7914
mp 965 2019 7915
intro 7916
dne 7917
mp 7799 2019 7918
intro 7919
gen 7920
mp 968 2019 7921
intro 7922
dne 7923
intro 7924
gen 7925
gen 7926
mp 973 7798 7927
intro 7928
= 1273 117
imp 7930 89
all 7931
imp 7932 89
= 6657 17
spec 7931 59 2019
* 272 69
= 7936 1
* 3810 5
= 7938 1
= 7938 64
refl 6656
law 7941
subst 7940 3800 117 2019 7942
subst 7939 331 17 2019 7943
= 1 7938
* 3810 1
* 272 70
= 7946 7947
* 2339 1
* 589 59
= 7949 7950
all 7951
spec 86 132 2019
spec 7952 5 7953
spec 7948 1 7954
subst 7945 6656 6657 7955 7942
subst 7937 6656 17 7944 7956
mp 7934 7935 7957
intro 7958
mp 7933 2019 7959
intro 7960
gen 7961
mp 334 2019 7962
intro 7963
dne 7964
mp 5626 2019 7965
intro 7966
gen 7967
mp 334 2019 7968
intro 7969
dne 7970
intro 7971
intro 7972
gen 7973
gen 7974
gen 7975
mp 926 7929 7976
intro 7977
imp 997 89
all 7979
imp 7980 89
imp 911 7981
all 7982
imp 969 89
all 7984
imp 7985 89
ind 911
spec 7984 51 2019
spec 307 1 2019
mp 307 7988 7989
intro 7990
mp 7986 7987 7991
imp 7063 89
all 7993
imp 7994 89
spec 7993 1369 2019
* 117 589
s 7997
+ 7998 1
= 7999 4092
imp 8000 89
all 8001
imp 8002 89
+ 4097 7997
= 17 8004
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 8003 8009
imp 8010 89
imp 8011 89
imp 7028 8012
imp 8013 89
imp 8014 89
imp 252 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 1047 8023
* 117 596
s 8025
+ 8026 1
= 8027 879
imp 8028 89
all 8029
imp 8030 89
+ 884 8025
= 17 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8031 8037
imp 8038 89
imp 8039 89
imp 6307 8040
imp 8041 89
imp 8042 89
imp 252 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 1119 8051
all 8052
spec 907 17 2019
spec 8053 5 8054
spec 8024 1 8055
mp 865 8056 2019
mp 904 7996 8057
intro 8058
mp 7995 2019 8059
intro 8060
gen 8061
mp 910 2019 8062
intro 8063
dne 8064
intro 8065
gen 8066
mp 7983 7992 8067
gen 8068
mp 913 7978 8069
intro 8070
* 132 589
s 8072
+ 8073 1
= 8074 4092
imp 8075 89
all 8076
imp 8077 89
+ 4097 8072
= 17 8079
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 8078 8084
imp 8085 89
imp 8086 89
imp 7028 8087
imp 8088 89
imp 8089 89
imp 252 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
* 272 596
s 8099
+ 8100 1
= 8101 4025
imp 8102 89
all 8103
imp 8104 89
+ 4030 8099
= 17 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8105 8111
imp 8112 89
imp 8113 89
imp 7117 8114
imp 8115 89
imp 8116 89
imp 252 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
= 7 458
imp 8126 89
all 8127
imp 8128 89
* 1 458
+ 8130 5
= 589 8131
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
imp 8129 8136
imp 8137 89
imp 8138 271
imp 4019 8139
all 8140
all 8141
imp 8142 89
imp 8113 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 605 271
imp 3964 8151
all 8152
all 8153
imp 8154 89
imp 3983 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
= 800 769
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 766 8168
imp 8169 89
imp 8170 271
imp 760 8171
all 8172
all 8173
imp 8174 89
imp 756 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
all 8183
all 8184
spec 792 5 2019
spec 8185 1 8186
spec 790 376 8187
spec 8163 4571 8188
* 589 767
s 8190
+ 8191 1
= 8192 3970
imp 8193 89
all 8194
imp 8195 89
+ 3975 8190
= 17 8197
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 8196 8202
imp 8203 89
imp 8204 89
imp 7192 8205
imp 8206 89
imp 8207 89
imp 252 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 5401 1599
all 8217
all 8218
* 596 800
s 8220
+ 8221 1
= 8222 5407
imp 8223 89
all 8224
imp 8225 89
+ 5412 8220
= 17 8227
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 8226 8232
imp 8233 89
imp 8234 89
imp 8219 8235
imp 8236 89
imp 8237 89
imp 252 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
= 117 245
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 243 8251
imp 8252 89
= 272 1247
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
imp 1246 8258
imp 8259 89
imp 7361 8260
imp 3964 8261
all 8262
all 8263
= 117 8197
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 8196 8269
imp 8270 89
imp 8271 89
imp 8264 8272
imp 8273 89
imp 8274 89
imp 8253 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
spec 8244 5 2019
spec 8278 1 2019
= 237 3823
imp 8283 89
all 8284
imp 8285 89
+ 7832 51
= 132 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
imp 8286 8292
imp 8293 89
= 309 866
imp 8295 89
all 8296
imp 8297 89
= 309 1286
imp 8299 89
all 8300
imp 8301 89
* 51 132
s 8303
= 7 8304
imp 8305 89
all 8306
imp 8307 89
* 1 8304
+ 8309 5
= 272 8310
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
imp 8308 8315
imp 8316 89
imp 8317 7824
imp 8302 8318
spec 8141 0 2019
spec 8319 51 8320
spec 313 272 2019
mp 8298 8321 8322
mp 8294 8323 2019
mp 252 2019 8324
= 5 596
imp 8326 89
* 276 272
s 8328
= 1092 8329
imp 8330 89
all 8331
imp 8332 89
* 1 8329
+ 8334 1090
= 589 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 8333 8340
imp 8341 89
+ 276 1
= 8343 2848
imp 8344 89
all 8345
imp 8346 89
+ 7480 1
= 8348 3293
imp 8349 89
all 8350
imp 8351 89
* 7480 589
s 8353
= 7 8354
imp 8355 89
all 8356
imp 8357 89
* 1 8354
+ 8359 5
= 596 8360
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 8358 8365
imp 8366 89
* 7480 132
s 8368
= 7 8369
imp 8370 89
all 8371
imp 8372 89
* 1 8369
+ 8374 5
= 272 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 8373 8380
imp 8381 89
imp 8367 8382
imp 8352 8383
* 1 767
imp 776 8138
imp 5401 8386
all 8387
spec 8388 6 2019
spec 8384 8385 8389
= 8348 6
imp 8391 89
all 8392
imp 8393 89
imp 3595 8394
spec 180 6 2019
spec 8395 596 8396
mp 1170 8397 2019
mp 8347 8390 8398
= 742 800
imp 8400 89
all 8401
imp 8402 89
* 376 589
s 8404
= 7 8405
imp 8406 89
all 8407
imp 8408 89
* 1 8405
+ 8410 5
= 596 8411
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
imp 8409 8416
imp 8417 89
= 1242 8354
imp 8419 89
all 8420
imp 8421 89
+ 8359 1240
= 596 8423
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8422 8428
imp 8429 89
imp 8418 8430
imp 8403 8431
* 276 596
s 8433
= 1586 8434
imp 8435 89
all 8436
imp 8437 89
* 1 8434
+ 8439 1584
= 767 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 8438 8445
imp 8446 89
imp 776 8447
imp 2844 8448
all 8449
spec 8450 5 2019
spec 8432 1 8451
mp 1170 8452 2019
all 8388
imp 5441 810
all 8455
all 8456
= 742 3293
imp 8458 89
all 8459
imp 8460 89
imp 701 8418
imp 8461 8462
imp 8457 8463
s 2061
= 174 8465
imp 8466 89
all 8467
imp 8468 89
* 173 800
s 8470
= 7 8471
imp 8472 89
all 8473
imp 8474 89
* 1 8471
+ 8476 5
= 1239 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8475 8482
imp 8483 89
imp 8484 776
imp 8469 8485
all 8486
all 8487
imp 8138 776
imp 5401 8489
imp 8488 8490
all 8491
* 173 1239
s 8493
= 7 8494
imp 8495 89
all 8496
imp 8497 89
* 1 8494
+ 8499 5
= 1583 8500
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 8498 8505
imp 8506 89
imp 8507 809
imp 588 8508
all 8509
all 8510
imp 605 809
imp 817 8512
imp 8511 8513
all 8514
all 8515
* 173 1583
s 8517
= 7 8518
imp 8519 89
all 8520
imp 8521 89
* 1 8518
+ 8523 5
= 2061 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8522 8529
imp 8530 89
= 1239 598
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 595 8536
imp 8537 89
imp 8531 8538
imp 588 8539
all 8540
all 8541
= 767 720
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 718 8547
imp 8548 89
imp 8549 8484
imp 817 8550
imp 8542 8551
all 8552
all 8553
all 8554
* 173 2061
s 8556
= 7 8557
imp 8558 89
all 8559
imp 8560 89
* 1 8557
+ 8562 5
= 2190 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8561 8568
imp 8569 89
imp 8570 605
imp 588 8571
all 8572
all 8573
imp 824 8507
imp 817 8575
imp 8574 8576
all 8577
all 8578
all 8579
all 8580
= 2700 802
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 799 8586
imp 8587 89
imp 8588 605
imp 588 8589
all 8590
all 8591
= 2061 598
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 595 8597
imp 8598 89
imp 824 8599
imp 817 8600
imp 8592 8601
all 8602
all 8603
all 8604
all 8605
all 8606
spec 833 272 2019
spec 8607 132 8608
spec 8581 117 8609
spec 8555 17 8610
spec 8516 1286 8611
spec 8492 5 8612
spec 8464 1 8613
mp 8454 8614 2019
mp 4019 8615 2019
mp 271 8616 2019
mp 8138 8453 8617
mp 8342 8399 8618
intro 8619
= 25 767
imp 8621 89
all 8622
imp 8623 89
imp 2608 89
imp 8625 3595
imp 126 8626
spec 215 5 2019
spec 8627 596 8628
spec 4474 596 4475
mp 4019 8630 2019
mp 8624 8629 8631
mp 8327 8632 2019
mp 1170 8620 8633
mp 1104 2019 8634
intro 8635
* 17 1239
s 8637
+ 8638 1
s 6
* 8640 132
s 8641
= 8639 8642
imp 8643 89
all 8644
imp 8645 89
* 1 8642
+ 8647 8637
= 272 8648
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 8646 8653
imp 8654 89
subst 1742 5 596 2019 2468
* 5445 132
s 8657
= 1242 8658
imp 8659 89
all 8660
imp 8661 89
* 1 8658
+ 8663 1240
= 272 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
imp 8662 8669
imp 8670 89
* 2848 117
s 8672
= 7 8673
imp 8674 89
all 8675
imp 8676 89
* 1 8673
+ 8678 5
= 132 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 8677 8684
imp 8685 89
= 4820 8673
imp 8687 89
all 8688
imp 8689 89
+ 8678 596
= 132 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8690 8696
imp 8697 89
+ 2848 1
* 3293 132
s 8700
= 8699 8701
imp 8702 89
all 8703
imp 8704 89
* 1 8701
+ 8706 767
= 272 8707
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 8705 8712
imp 8713 89
= 7 8701
imp 8715 89
all 8716
imp 8717 89
+ 8706 5
= 272 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8718 8724
imp 8725 89
= 596 1
imp 8726 8727
imp 8714 8728
* 3346 272
s 8730
= 174 8731
imp 8732 89
all 8733
imp 8734 89
* 1 8731
+ 8736 17
= 589 8737
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
imp 8735 8742
imp 8743 89
= 7 8731
imp 8745 89
all 8746
imp 8747 89
+ 8736 5
= 589 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8748 8754
imp 8755 89
imp 8756 109
imp 8744 8757
all 8758
= 174 8405
imp 8760 89
all 8761
imp 8762 89
+ 8410 17
= 596 8764
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
imp 8763 8769
imp 8770 89
imp 8418 109
imp 8771 8772
all 8773
all 8774
= 767 539
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
imp 537 8780
imp 8781 89
= 767 694
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 693 8787
imp 8788 89
imp 8789 109
imp 8782 8790
all 8791
all 8792
all 8793
spec 707 117 2019
spec 8794 17 8795
spec 8775 596 8796
spec 8759 589 8797
spec 8729 1 8798
* 2848 272
s 8800
= 4820 8801
imp 8802 89
all 8803
imp 8804 89
* 1 8801
+ 8806 596
= 589 8807
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 8805 8812
imp 8813 89
= 8699 2848
imp 8815 89
all 8816
imp 8817 89
+ 3293 1
= 8819 3293
imp 8820 89
all 8821
imp 8822 89
* 3293 589
s 8824
= 7 8825
imp 8826 89
all 8827
imp 8828 89
* 1 8825
+ 8830 5
= 596 8831
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 8829 8836
imp 8837 89
imp 8838 8726
imp 8823 8839
spec 8388 596 2019
spec 8840 589 8841
spec 97 1286 2019
mp 8818 8842 8843
mp 8814 8844 2019
mp 8698 8799 8845
= 174 502
imp 8847 89
all 8848
imp 8849 89
* 1 502
+ 8851 17
= 272 8852
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
imp 8850 8857
imp 8858 89
subst 8859 5 596 2019 2019
mp 8686 8846 8860
subst 8671 589 1 8861 2019
subst 8655 596 5 8656 8862
mp 1104 2019 8863
intro 8864
mp 8327 8636 8865
intro 8866
dne 8867
intro 8868
intro 8869
gen 8870
gen 8871
mp 7117 2019 8872
mp 8113 8873 2019
intro 8874
mp 8116 8325 8875
intro 8876
mp 8119 8282 8877
intro 8878
mp 8280 8281 8879
intro 8880
intro 8881
mp 8142 2019 2019
intro 8883
intro 8884
mp 8144 2019 8885
intro 8886
dne 8887
mp 8142 8882 8888
intro 8889
mp 8113 2019 2019
intro 8891
intro 8892
mp 8144 2019 8893
intro 8894
dne 8895
mp 8113 8890 8896
intro 8897
mp 8145 8898 2019
mp 8246 2019 8899
intro 8900
gen 8901
mp 8147 2019 8902
intro 8903
dne 8904
mp 8216 2019 8905
intro 8906
gen 8907
mp 8150 8189 8908
intro 8909
dne 8910
intro 8911
mp 756 2019 2019
intro 8913
intro 8914
mp 855 2019 8915
intro 8916
dne 8917
mp 756 8912 8918
intro 8919
mp 853 2019 2019
intro 8921
intro 8922
mp 855 2019 8923
intro 8924
dne 8925
mp 853 8920 8926
intro 8927
mp 856 2019 2019
intro 8929
intro 8930
mp 858 2019 8931
intro 8932
dne 8933
mp 856 8928 8934
intro 8935
mp 858 2019 7774
intro 8937
dne 8938
mp 252 8936 8939
intro 8940
mp 859 8941 2019
mp 8125 2019 8942
intro 8943
gen 8944
mp 861 2019 8945
intro 8946
dne 8947
mp 8098 2019 8948
intro 8949
gen 8950
mp 864 2019 8951
intro 8952
dne 8953
intro 8954
gen 8955
gen 8956
gen 8957
mp 908 8071 8958
intro 8959
* 376 596
s 8961
= 7 8962
imp 8963 89
all 8964
imp 8965 89
* 1 8962
+ 8967 5
= 767 8968
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
imp 8966 8973
imp 8974 89
imp 8975 89
all 8976
imp 809 89
all 8978
imp 8979 89
= 1239 264
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 262 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
all 8990
spec 413 589 2019
spec 8991 272 8992
spec 8980 5 8993
= 174 8962
imp 8995 89
all 8996
imp 8997 89
+ 8967 17
= 767 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 8998 9004
imp 9005 89
* 638 767
s 9007
= 7 9008
imp 9009 89
all 9010
imp 9011 89
* 1 9008
+ 9013 5
= 800 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 9012 9019
imp 9020 89
* 638 589
s 9022
= 174 9023
imp 9024 89
all 9025
imp 9026 89
* 1 9023
+ 9028 17
= 596 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 9027 9034
imp 9035 89
= 7 9023
imp 9037 89
all 9038
imp 9039 89
+ 9028 5
= 596 9041
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 9040 9046
imp 9047 89
imp 9048 109
imp 9036 9049
* 640 596
s 9051
= 174 9052
imp 9053 89
all 9054
imp 9055 89
* 1 9052
+ 9057 17
= 767 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 9056 9063
imp 9064 89
= 7 9052
imp 9066 89
all 9067
imp 9068 89
+ 9057 5
= 767 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 9069 9075
imp 9076 89
imp 9077 109
imp 9065 9078
all 9079
* 376 767
s 9081
= 174 9082
imp 9083 89
all 9084
imp 9085 89
* 1 9082
+ 9087 17
= 800 9088
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 9086 9093
imp 9094 89
= 7 9082
imp 9096 89
all 9097
imp 9098 89
+ 9087 5
= 800 9100
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 9099 9105
imp 9106 89
imp 9107 109
imp 9095 9108
all 9109
all 9110
= 1239 539
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 537 9116
imp 9117 89
= 1239 694
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 693 9123
imp 9124 89
imp 9125 109
imp 9118 9126
all 9127
all 9128
all 9129
spec 707 272 2019
spec 9130 132 9131
spec 9111 17 9132
spec 9080 1 9133
spec 9050 5 9134
= 742 132
imp 9136 89
all 9137
imp 9138 89
= 639 272
imp 9140 89
all 9141
imp 9142 89
imp 9021 9048
imp 9143 9144
imp 760 8485
all 9146
spec 9147 17 2019
spec 9145 1 9148
mp 9139 9149 2019
mp 8975 9150 2019
mp 7479 9135 9151
mp 7662 9152 2019
subst 9021 1 5 9153 2019
mp 9006 2019 9154
intro 9155
gen 9156
mp 8977 8994 9157
intro 9158
dne 9159
intro 9160
intro 9161
intro 9162
gen 9163
gen 9164
gen 9165
gen 9166
gen 9167
gen 9168
gen 9169
mp 834 8960 9170
intro 9171
imp 441 361
imp 322 9173
all 9174
+ 272 17
+ 9176 1
= 9177 5
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
imp 9175 9182
imp 9183 89
imp 9184 89
imp 322 9185
imp 9186 89
imp 9187 89
all 9188
+ 589 117
+ 9190 1
= 9191 5
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 364 9196
imp 9197 89
imp 9198 89
imp 322 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
spec 374 118 2019
spec 9204 5 9205
imp 809 271
imp 1001 9207
all 9208
all 9209
imp 9210 89
imp 1071 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 776 727
imp 760 9220
all 9221
all 9222
imp 9223 89
all 9224
= 8 272
imp 9226 89
all 9227
imp 9228 89
imp 9229 361
imp 322 9230
all 9231
= 1577 5
imp 9233 89
all 9234
imp 9235 89
imp 809 727
imp 1001 9237
all 9238
all 9239
imp 9240 89
all 9241
imp 9242 89
imp 9236 9243
imp 9232 9244
imp 322 9245
imp 8484 727
imp 588 9247
all 9248
all 9249
imp 9250 89
all 9251
imp 9252 89
imp 5542 9253
imp 364 9254
imp 322 9255
all 9256
= 1583 598
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 595 9262
imp 9263 89
imp 9264 727
imp 588 9265
all 9266
all 9267
imp 9268 89
all 9269
imp 9270 89
imp 7529 9271
imp 364 9272
imp 322 9273
all 9274
all 9275
spec 740 132 2019
spec 9276 117 9277
spec 9257 17 9278
spec 9246 1 9279
mp 322 9280 2019
mp 9175 9281 2019
= 1334 9176
imp 9283 89
all 9284
imp 9285 89
= 1577 9190
imp 9287 89
all 9288
imp 9289 89
imp 9195 9236
imp 9290 9291
imp 113 5542
imp 3379 9293
all 9294
spec 130 132 2019
spec 9295 6785 9296
spec 9292 1 9297
= 6785 6785
spec 9284 5 2019
refl 6785
law 9301
mp 9299 9300 9302
intro 9303
mp 9286 9298 9304
mp 9181 9305 2019
mp 3524 9282 9306
= 4795 1175
imp 9308 89
all 9309
imp 9310 89
+ 1180 272
= 17 9312
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
imp 9311 9317
imp 9318 89
imp 8484 271
imp 1170 9320
all 9321
all 9322
imp 9323 89
imp 9319 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
s 4502
= 639 9333
imp 9334 89
all 9335
imp 9336 89
* 1 9333
+ 9338 132
= 5 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9337 9344
imp 9345 89
= 132 8131
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 8129 9351
imp 9352 89
= 117 8131
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 8129 9358
imp 9359 89
imp 9353 9360
imp 1001 9361
all 9362
all 9363
imp 9364 89
imp 9346 9365
imp 9366 89
imp 9367 89
all 9368
imp 9229 493
imp 322 9370
all 9371
= 8 589
imp 9373 89
all 9374
imp 9375 89
imp 9376 574
imp 322 9377
all 9378
* 866 132
s 9380
= 174 9381
imp 9382 89
all 9383
imp 9384 89
* 1 9381
+ 9386 17
= 5 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9385 9392
imp 9393 89
= 272 598
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 595 9399
imp 9400 89
imp 9401 612
imp 1170 9402
all 9403
all 9404
imp 9405 89
imp 9394 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 357 9411
imp 9379 9412
imp 570 9413
imp 357 445
imp 322 9415
all 9416
= 5 7655
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 7654 9422
imp 9423 89
= 589 769
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 766 9429
imp 9430 89
= 117 769
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 766 9436
imp 9437 89
imp 9431 9438
imp 588 9439
all 9440
all 9441
imp 9442 89
imp 9424 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 441 9448
imp 9417 9449
imp 437 9450
all 9451
spec 628 1 2019
spec 627 5 9453
spec 9452 117 9454
spec 9414 17 9455
mp 318 9456 2019
mp 9372 9457 2019
= 9191 17
imp 9459 89
all 9460
imp 9461 89
= 118 9190
imp 9463 89
all 9464
imp 9465 89
+ 596 132
= 133 9467
imp 9468 89
all 9469
imp 9470 89
+ 9467 1
= 9472 5
imp 9473 89
all 9474
imp 9475 89
imp 9476 712
imp 9471 9477
= 1334 17
imp 9479 89
all 9480
imp 9481 89
imp 113 3524
imp 9482 9483
all 9484
spec 130 17 2019
spec 9485 9176 9486
spec 9478 5 9487
+ 17 272
= 9489 9176
spec 9464 272 2019
spec 6737 272 6738
mp 9490 9491 9492
intro 9493
mp 9466 9488 9494
mp 9462 9495 2019
mp 122 9458 9496
= 4806 1288
imp 9498 89
all 9499
imp 9500 89
+ 1293 589
= 17 9502
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 9501 9507
imp 9508 89
imp 8507 271
imp 1282 9510
all 9511
all 9512
imp 9513 89
imp 9509 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
spec 9520 1 2019
imp 809 9360
imp 1001 9524
all 9525
all 9526
imp 9527 89
imp 9346 9528
imp 9529 89
spec 9327 17 2019
mp 9346 2019 2019
= 272 8411
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 8409 9537
imp 9538 89
= 132 8411
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 8409 9544
imp 9545 89
imp 9539 9546
imp 7525 9547
= 272 769
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
imp 766 9553
imp 9554 89
imp 9431 9555
imp 1282 9556
all 9557
spec 9558 5 2019
spec 9548 1 9559
mp 1001 9560 2019
* 376 800
s 9562
= 7 9563
imp 9564 89
all 9565
imp 9566 89
* 1 9563
+ 9568 5
= 1239 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 9567 9574
imp 9575 89
imp 9576 9539
imp 7525 9577
imp 8507 9431
imp 1282 9579
all 9580
spec 9581 5 2019
spec 9578 1 9582
mp 1001 9583 2019
mp 809 9584 2019
mp 9353 9561 9585
intro 9586
intro 9587
gen 9588
gen 9589
mp 9527 9532 9590
intro 9591
mp 9530 9531 9592
intro 9593
mp 9329 9523 9594
intro 9595
intro 9596
mp 9364 2019 2019
intro 9598
intro 9599
mp 9366 2019 9600
intro 9601
dne 9602
mp 9364 9597 9603
intro 9604
intro 9532
intro 9606
mp 9366 2019 9607
intro 9608
dne 9609
mp 9346 9605 9610
intro 9611
mp 9367 9612 2019
mp 9522 2019 9613
intro 9614
gen 9615
mp 9369 9497 9616
intro 9617
dne 9618
mp 9332 2019 9619
intro 9620
gen 9621
mp 9225 9307 9622
intro 9623
dne 9624
intro 9625
mp 9181 2019 2019
intro 9627
intro 9628
mp 9183 2019 9629
intro 9630
dne 9631
mp 9181 9626 9632
intro 9633
mp 9175 2019 2019
intro 9635
intro 9636
mp 9183 2019 9637
intro 9638
dne 9639
mp 9175 9634 9640
intro 9641
mp 9184 2019 2019
intro 9643
intro 9644
mp 9186 2019 9645
intro 9646
dne 9647
mp 9184 9642 9648
intro 9649
mp 322 2019 2019
intro 9651
intro 9652
mp 9186 2019 9653
intro 9654
dne 9655
mp 322 9650 9656
intro 9657
mp 9187 9658 2019
mp 9219 2019 9659
intro 9660
gen 9661
mp 9189 9206 9662
intro 9663
dne 9664
gen 9665
gen 9666
gen 9667
gen 9668
mp 793 9172 9669
intro 9670
= 174 132
imp 9672 89
all 9673
imp 9674 89
imp 776 9360
imp 9675 9676
all 9677
all 9678
imp 9679 89
all 9680
imp 9681 89
imp 357 9682
all 9683
= 25 17
imp 9685 89
all 9686
imp 9687 89
spec 9683 5 2019
spec 97 5 2019
mp 9688 9689 9690
intro 9691
= 174 638
imp 9693 89
all 9694
imp 9695 89
imp 9696 9676
all 9697
all 9698
imp 9699 89
all 9700
imp 9701 89
imp 500 9702
imp 9683 9703
all 9704
= 2 17
imp 9706 89
all 9707
imp 9708 89
imp 256 728
all 9710
all 9711
imp 9712 89
all 9713
imp 9714 89
imp 9709 9715
ind 9683
= 0 264
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
imp 262 9722
imp 9723 89
imp 8138 9724
imp 256 9725
all 9726
all 9727
spec 9713 0 2019
= 174 17
imp 9730 89
all 9731
imp 9732 89
spec 186 5 2019
= 742 0
imp 9735 89
all 9736
imp 9737 89
imp 102 3595
imp 9738 9739
spec 7542 0 7543
spec 9740 5 9741
mp 256 9742 2019
spec 102 5 2019
mp 9709 9743 9744
mp 9733 9734 9745
intro 9746
dne 9747
intro 9748
intro 9749
gen 9750
gen 9751
mp 9728 9729 9752
intro 9753
intro 9754
mp 9716 9717 9755
mp 357 2019 2019
= 174 640
imp 9758 89
all 9759
imp 9760 89
imp 809 612
imp 9761 9762
all 9763
all 9764
imp 9765 89
all 9766
imp 9767 89
imp 8418 89
all 9769
imp 776 89
all 9771
imp 9772 89
= 800 264
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 262 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
all 9783
spec 413 272 2019
spec 9784 132 9785
spec 9773 5 9786
imp 8484 9438
imp 870 9788
all 9789
all 9790
imp 9791 89
all 9792
imp 9793 89
* 638 272
s 9795
= 174 9796
imp 9797 89
all 9798
imp 9799 89
* 1 9796
+ 9801 17
= 5 9802
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
imp 9800 9807
imp 9808 89
imp 9555 9438
imp 760 9810
all 9811
all 9812
imp 9813 89
imp 9809 9814
imp 9815 89
imp 9816 89
all 9817
imp 9229 1569
imp 322 9819
all 9820
* 640 589
s 9822
= 174 9823
imp 9824 89
all 9825
imp 9826 89
* 1 9823
+ 9828 17
= 5 9829
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 9827 9834
imp 9835 89
= 589 802
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 799 9841
imp 9842 89
= 117 802
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 799 9848
imp 9849 89
imp 9843 9850
imp 1001 9851
all 9852
all 9853
imp 9854 89
imp 9836 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9229 9860
imp 9821 9861
imp 2334 9862
imp 357 2047
imp 322 9864
all 9865
= 5 8999
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 8998 9871
imp 9872 89
= 596 8477
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 8475 9878
imp 9879 89
= 117 8477
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 8475 9885
imp 9886 89
imp 9880 9887
imp 588 9888
all 9889
all 9890
imp 9891 89
imp 9873 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9376 9897
imp 9866 9898
imp 2338 9899
all 9900
= 767 598
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 595 9906
imp 9907 89
imp 9908 612
imp 588 9909
all 9910
all 9911
imp 9912 89
imp 584 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 357 9918
imp 577 9919
imp 570 9920
all 9921
all 9922
spec 628 5 2019
spec 9923 117 9924
spec 9901 17 9925
spec 9863 1 9926
mp 437 9927 2019
= 8 596
imp 9929 89
all 9930
imp 9931 89
imp 9932 1569
imp 322 9933
spec 9934 1 2019
mp 322 9935 2019
= 133 589
imp 9937 89
all 9938
imp 9939 89
= 25 272
imp 9941 89
all 9942
imp 9943 89
imp 3524 113
imp 9944 9945
spec 130 1 2019
spec 129 117 9947
spec 9946 272 9948
mp 441 9949 2019
mp 9940 9950 2019
mp 9376 9936 9951
intro 9952
intro 9953
gen 9954
mp 448 9928 9955
= 2055 132
imp 9957 89
all 9958
imp 9959 89
imp 7529 113
imp 8624 9961
spec 129 589 9947
spec 9962 117 9963
* 638 596
s 9965
= 7 9966
imp 9967 89
all 9968
imp 9969 89
* 1 9966
+ 9971 5
= 767 9972
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 9970 9977
imp 9978 89
= 8 767
imp 9980 89
all 9981
imp 9982 89
imp 9979 9983
= 8 800
imp 9985 89
all 9986
imp 9987 89
imp 809 9988
all 9989
= 8 1239
imp 9991 89
all 9992
imp 9993 89
imp 8987 9994
all 9995
all 9996
spec 633 589 2019
spec 9997 272 9998
spec 9990 17 9999
spec 9984 1 10000
mp 8418 10001 2019
mp 9932 9964 10002
mp 9960 10003 2019
mp 441 9956 10004
imp 8507 9850
imp 4083 10006
all 10007
all 10008
imp 10009 89
all 10010
imp 10011 89
spec 10010 1 2019
= 5 272
imp 10014 89
= 742 596
imp 10016 89
all 10017
imp 10018 89
= 589 9100
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
imp 9099 10024
imp 10025 89
= 132 9100
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 9099 10031
imp 10032 89
imp 10026 10033
imp 10019 10034
= 272 8477
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
imp 8475 10040
imp 10041 89
imp 9880 10042
imp 1170 10043
all 10044
spec 10045 5 2019
spec 10035 1 10046
mp 760 10047 2019
* 376 1239
s 10049
= 7 10050
imp 10051 89
all 10052
imp 10053 89
* 1 10050
+ 10055 5
= 1583 10056
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 10054 10061
imp 10062 89
imp 10063 10026
imp 10019 10064
imp 8531 9880
imp 1170 10066
all 10067
spec 10068 5 2019
spec 10065 1 10069
mp 760 10070 2019
mp 8484 10071 2019
mp 9555 10048 10072
intro 10073
= 25 589
imp 10075 89
all 10076
imp 10077 89
spec 8627 272 8628
spec 4474 272 4475
mp 870 10080 2019
mp 10078 10079 10081
mp 10015 10082 2019
mp 760 10074 10083
mp 9438 2019 10084
intro 10085
* 6 767
s 10087
= 174 10088
imp 10089 89
all 10090
imp 10091 89
* 1 10088
+ 10093 17
= 132 10094
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
imp 10092 10099
imp 10100 89
subst 1742 5 272 2019 2468
* 866 800
s 10103
= 7 10104
imp 10105 89
all 10106
imp 10107 89
* 1 10104
+ 10109 5
= 1239 10110
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
imp 10108 10115
imp 10116 89
* 1286 767
s 10118
= 7 10119
imp 10120 89
all 10121
imp 10122 89
* 1 10119
+ 10124 5
= 132 10125
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 10123 10130
imp 10131 89
= 639 10104
imp 10133 89
all 10134
imp 10135 89
+ 10109 132
= 1239 10137
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
imp 10136 10142
imp 10143 89
* 1286 1239
s 10145
= 4795 10146
imp 10147 89
all 10148
imp 10149 89
* 1 10146
+ 10151 272
= 1583 10152
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
imp 10150 10157
imp 10158 89
= 7 10146
imp 10160 89
all 10161
imp 10162 89
+ 10151 5
= 1583 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10163 10169
imp 10170 89
imp 10171 7214
imp 10159 10172
* 2848 1583
s 10174
= 174 10175
imp 10176 89
all 10177
imp 10178 89
* 1 10175
+ 10180 17
= 2061 10181
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
imp 10179 10186
imp 10187 89
= 7 10175
imp 10189 89
all 10190
imp 10191 89
+ 10180 5
= 2061 10193
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
imp 10192 10198
imp 10199 89
imp 10200 109
imp 10188 10201
all 10202
* 376 2061
s 10204
= 174 10205
imp 10206 89
all 10207
imp 10208 89
* 1 10205
+ 10210 17
= 2190 10211
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
imp 10209 10216
imp 10217 89
= 7 10205
imp 10219 89
all 10220
imp 10221 89
+ 10210 5
= 2190 10223
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
imp 10222 10228
imp 10229 89
imp 10230 109
imp 10218 10231
all 10232
all 10233
= 2700 539
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 537 10239
imp 10240 89
= 2700 694
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
imp 693 10246
imp 10247 89
imp 10248 109
imp 10241 10249
all 10250
all 10251
all 10252
spec 707 800 2019
spec 10253 767 10254
spec 10234 272 10255
spec 10203 117 10256
spec 10173 1 10257
mp 10144 10258 2019
mp 10117 10259 2019
subst 10132 117 1 10260 2019
intro 10261
* 6 1239
s 10263
= 174 10264
imp 10265 89
all 10266
imp 10267 89
* 1 10264
+ 10269 17
= 1583 10270
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 10268 10275
imp 10276 89
refl 272
law 10278
subst 2048 272 5 10102 10279
subst 10277 5 272 10280 2019
mp 10117 10262 10281
subst 10101 272 5 10102 10282
mp 9438 2019 10283
intro 10284
mp 10015 10086 10285
intro 10286
dne 10287
intro 10288
intro 10289
gen 10290
gen 10291
mp 9791 10013 10292
intro 10293
intro 10294
mp 9813 2019 2019
intro 10296
intro 10297
mp 9815 2019 10298
intro 10299
dne 10300
mp 9813 10295 10301
intro 10302
mp 9809 2019 2019
intro 10304
intro 10305
mp 9815 2019 10306
intro 10307
dne 10308
mp 9809 10303 10309
intro 10310
mp 9816 10311 2019
mp 10012 2019 10312
intro 10313
gen 10314
mp 9818 10005 10315
intro 10316
dne 10317
mp 9794 2019 10318
intro 10319
gen 10320
mp 9770 9787 10321
intro 10322
dne 10323
mp 9768 2019 10324
intro 10325
gen 10326
mp 9681 9757 10327
intro 10328
dne 10329
intro 10330
= 25 173
imp 10332 89
all 10333
imp 10334 89
imp 191 113
imp 10335 10336
spec 129 198 9947
spec 10337 17 10338
spec 107 1 2019
mp 107 10339 10340
mp 500 10341 2019
mp 357 10331 10342
intro 10343
intro 10344
gen 10345
mp 9705 9756 10346
mp 9684 9692 10347
intro 10348
intro 10349
intro 10350
gen 10351
gen 10352
gen 10353
gen 10354
mp 741 9671 10355
intro 10356
+ 547 5
= 10358 272
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 693 10363
imp 10364 89
+ 547 17
= 10366 272
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
imp 537 10371
imp 10372 89
= 742 9796
imp 10374 89
all 10375
imp 10376 89
* 9796 1
+ 10378 117
= 10379 589
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 10377 10384
imp 10385 89
= 7 9796
imp 10387 89
all 10388
imp 10389 89
+ 10378 5
= 10391 589
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
imp 10390 10396
imp 10397 89
imp 10398 2608
imp 10386 10399
* 9823 1
+ 10401 17
= 10402 596
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 9827 10407
imp 10408 89
= 7 9823
imp 10410 89
all 10411
imp 10412 89
+ 10401 5
= 10414 596
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 10413 10419
imp 10420 89
imp 10421 109
imp 10409 10422
all 10423
= 664 767
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
imp 663 10429
imp 10430 89
= 382 767
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 380 10436
imp 10437 89
imp 10438 109
imp 10431 10439
all 10440
all 10441
spec 683 132 2019
spec 10442 257 10443
spec 10424 5 10444
spec 10400 1 10445
+ 9801 5
= 589 10447
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 10390 10452
imp 10453 89
imp 10454 10398
* 591 1
+ 10456 5
= 10457 596
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
imp 595 10462
imp 10463 89
imp 605 10464
all 10465
= 767 264
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 262 10471
imp 10472 89
= 396 767
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
imp 262 10478
imp 10479 89
imp 10473 10480
all 10481
all 10482
spec 688 132 2019
spec 10483 117 10484
spec 10466 17 10485
spec 10455 5 10486
mp 546 10487 2019
mp 10373 10446 10488
spec 10455 1 10486
mp 701 10490 2019
mp 10365 10489 10491
intro 10492
intro 10493
gen 10494
gen 10495
gen 10496
gen 10497
gen 10498
mp 708 10357 10499
intro 10500
mp 262 2019 2019
intro 10502
intro 10503
mp 270 2019 10504
intro 10505
dne 10506
mp 262 2019 10507
mp 268 2019 2019
intro 10509
intro 10510
mp 270 2019 10511
intro 10512
dne 10513
spec 10368 1 2019
* 505 5
+ 10516 17
= 10517 1
refl 132
law 10519
subst 1570 132 264 2019 10520
= 10517 42
= 547 538
spec 66 258 2019
spec 10523 1 10524
refl 396
law 10526
subst 10522 395 263 10525 10527
subst 10518 264 132 10521 10528
mp 397 10515 10529
intro 10530
mp 10370 2019 10531
intro 10532
gen 10533
mp 267 10514 10534
intro 10535
dne 10536
mp 400 10508 10537
intro 10538
intro 10539
gen 10540
gen 10541
gen 10542
gen 10543
mp 689 10501 10544
intro 10545
imp 650 89
all 10547
+ 645 17
= 646 10549
= 4754 6736
= 132 117
imp 10551 10552
= 6715 13
= 272 5
imp 10554 10555
all 10556
spec 46 117 2019
spec 10557 17 10558
spec 10553 645 10559
+ 7338 132
= 10561 1
= 589 1
* 640 1
+ 10564 117
+ 7338 117
= 10565 10566
imp 357 2608
imp 126 10568
spec 219 5 2019
spec 10569 1 10570
= 742 640
imp 10572 89
all 10573
imp 10574 89
= 639 866
imp 10576 89
all 10577
imp 10578 89
+ 1021 117
= 10580 589
+ 10564 132
= 10582 589
imp 10583 209
imp 10581 10584
imp 10579 10585
= 4795 1286
imp 10587 89
all 10588
imp 10589 89
+ 1174 132
= 10591 596
* 866 1
+ 10593 272
= 10594 596
imp 10595 209
imp 10592 10596
imp 10590 10597
all 10598
= 4806 2848
imp 10600 89
all 10601
imp 10602 89
+ 1287 272
= 10604 767
* 1286 1
+ 10606 17
= 10607 767
imp 10608 209
imp 10605 10609
imp 10603 10610
all 10611
all 10612
= 639 3293
imp 10614 89
all 10615
imp 10616 89
+ 2849 117
= 10618 800
* 2848 1
+ 10620 17
= 10621 800
imp 10622 209
imp 10619 10623
imp 10617 10624
all 10625
all 10626
all 10627
= 646 1239
= 649 1239
imp 10630 209
imp 10629 10631
imp 644 10632
all 10633
all 10634
all 10635
all 10636
spec 658 272 2019
spec 10637 132 10638
spec 10628 17 10639
spec 10613 117 10640
spec 10599 1 10641
spec 10586 5 10642
mp 10575 10643 2019
mp 650 10644 2019
mp 647 10645 2019
mp 113 10571 10646
= 4795 866
imp 10648 89
all 10649
imp 10650 89
= 10561 589
= 10565 589
imp 10653 357
imp 10652 10654
imp 10651 10655
= 4806 1286
imp 10657 89
all 10658
imp 10659 89
+ 1174 272
= 10661 596
+ 10593 132
= 10663 596
imp 10664 209
imp 10662 10665
imp 10660 10666
all 10667
= 4820 2848
imp 10669 89
all 10670
imp 10671 89
+ 1287 589
= 10673 767
imp 10674 10609
imp 10672 10675
all 10676
all 10677
spec 10628 117 10639
spec 10678 17 10679
spec 10668 5 10680
spec 10656 1 10681
mp 644 10682 2019
mp 647 10683 2019
mp 650 10684 2019
mp 209 10647 10685
subst 1742 5 1 10686 2468
subst 2612 1 5 10687 2621
refl 10549
law 10689
subst 10567 5 1 10688 10690
= 1 10580
refl 649
law 10693
subst 10692 649 272 2019 10694
subst 10563 649 10549 10691 10695
subst 10562 272 10549 10696 2019
mp 10550 10560 10697
mp 7213 2019 10698
intro 10699
gen 10700
mp 10548 2019 10701
intro 10702
dne 10703
mp 37 2019 10704
intro 10705
gen 10706
mp 667 2019 10707
intro 10708
dne 10709
intro 10710
mp 675 2019 2019
intro 10712
intro 10713
mp 677 2019 10714
intro 10715
dne 10716
mp 675 10711 10717
intro 10718
mp 380 2019 2019
intro 10720
intro 10721
mp 677 2019 10722
intro 10723
dne 10724
mp 380 10719 10725
intro 10726
mp 678 10727 2019
intro 10728
mp 668 2019 2019
intro 10730
intro 10731
mp 670 2019 10732
intro 10733
dne 10734
mp 668 10729 10735
intro 10736
mp 663 2019 2019
intro 10738
intro 10739
mp 670 2019 10740
intro 10741
dne 10742
mp 663 10737 10743
intro 10744
mp 671 10745 2019
intro 10746
intro 10747
gen 10748
gen 10749
gen 10750
gen 10751
mp 684 10546 10752
intro 10753
s 10561
+ 10755 1
= 10756 10561
imp 10757 89
all 10758
imp 10759 89
spec 186 646 2019
+ 10580 1
= 10762 10561
imp 10763 89
all 10764
imp 10765 89
= 10756 10580
imp 10767 89
all 10768
imp 10769 89
+ 7700 272
s 10771
+ 10772 1
+ 4811 132
= 10773 10774
imp 10775 89
all 10776
imp 10777 89
+ 10774 1
= 10779 5
imp 10780 89
all 10781
imp 10782 89
= 10773 5
imp 10784 89
all 10785
imp 10786 89
imp 10783 10787
imp 10778 10788
* 1286 132
+ 10790 589
s 10791
+ 10792 1
= 10793 17
imp 10794 89
all 10795
imp 10796 89
= 10793 5
imp 10798 89
all 10799
imp 10800 89
imp 113 10801
imp 10797 10802
all 10803
s 646
spec 130 10805 2019
spec 10804 649 10806
spec 10789 646 10807
+ 7338 640
+ 10809 1
= 10810 10580
imp 10811 89
all 10812
imp 10813 89
= 10756 10809
imp 10815 89
all 10816
imp 10817 89
+ 7700 866
= 10773 10819
imp 10820 89
all 10821
imp 10822 89
+ 10819 1
= 10824 5
imp 10825 89
all 10826
imp 10827 89
imp 10828 10787
imp 10823 10829
+ 645 638
spec 10804 10831 10806
spec 10830 649 10832
+ 7338 638
+ 10834 1
= 10835 10809
imp 10836 89
all 10837
imp 10838 89
= 10756 10834
imp 10840 89
all 10841
imp 10842 89
+ 7700 640
= 10773 10844
imp 10845 89
all 10846
imp 10847 89
+ 10844 1
= 10849 5
imp 10850 89
all 10851
imp 10852 89
imp 10853 10787
imp 10848 10854
+ 645 376
spec 10804 10856 10806
spec 10855 10831 10857
= 10805 10856
= 10755 1
imp 10860 10787
spec 115 10805 2019
spec 10861 10856 10862
= 1 10834
addS 645 117
law 10865
refl 10856
law 10867
subst 10864 10856 10805 10866 10868
mp 10859 10863 10869
mp 10843 10858 10870
+ 7338 1
= 10872 7338
imp 10873 89
all 10874
imp 10875 89
+ 7700 1
= 10877 7700
imp 10878 89
all 10879
imp 10880 89
= 4795 5
imp 10882 89
all 10883
imp 10884 89
+ 7700 5
= 10849 10886
imp 10887 89
all 10888
imp 10889 89
imp 10885 10890
imp 10881 10891
+ 10790 1
= 10893 10790
imp 10894 89
all 10895
imp 10896 89
+ 10790 17
+ 10898 1
+ 10790 5
= 10899 10900
imp 10901 89
all 10902
imp 10903 89
imp 113 10904
imp 10897 10905
all 10906
+ 8800 1
= 10908 117
imp 10909 89
all 10910
imp 10911 89
+ 8800 17
+ 10913 1
= 10914 140
imp 10915 89
all 10916
imp 10917 89
imp 113 10918
imp 10912 10919
all 10920
all 10921
spec 149 645 2019
spec 10922 645 10923
spec 10907 376 10924
spec 10892 638 10925
spec 97 645 2019
mp 10876 10926 10927
mp 644 10928 2019
mp 10839 10871 10929
mp 10818 10833 10930
+ 1021 1
= 10932 10580
imp 10933 89
all 10934
imp 10935 89
= 10810 1021
imp 10937 89
all 10938
imp 10939 89
= 10824 4811
imp 10941 89
all 10942
imp 10943 89
= 4812 5
imp 10945 89
all 10946
imp 10947 89
imp 10948 10828
imp 10944 10949
+ 10790 1286
+ 10951 1
= 10952 17
imp 10953 89
all 10954
imp 10955 89
= 10952 5
imp 10957 89
all 10958
imp 10959 89
imp 113 10960
imp 10956 10961
all 10962
spec 130 10831 2019
spec 10963 648 10964
spec 10950 649 10965
* 640 173
+ 10967 1
= 10968 1021
imp 10969 89
all 10970
imp 10971 89
= 10810 10967
imp 10973 89
all 10974
imp 10975 89
* 866 376
= 10824 10977
imp 10978 89
all 10979
imp 10980 89
+ 10977 1
= 10982 5
imp 10983 89
all 10984
imp 10985 89
imp 10986 10828
imp 10981 10987
* 638 6
spec 10963 10989 10964
spec 10988 648 10990
= 10831 10989
= 10809 1
imp 10993 10828
spec 115 10831 2019
spec 10994 10989 10995
= 1 10967
mulS 638 5
law 10998
refl 10989
law 11000
subst 10997 10989 10831 10999 11001
mp 10992 10996 11002
mp 10976 10991 11003
= 10982 1174
imp 11005 89
all 11006
imp 11007 89
imp 3595 11008
imp 7699 11009
= 4820 1286
imp 11011 89
all 11012
imp 11013 89
= 4826 1287
imp 11015 89
all 11016
imp 11017 89
imp 113 11018
imp 11014 11019
all 11020
= 8699 117
imp 11022 89
all 11023
imp 11024 89
* 2848 17
+ 11026 1
= 11027 153
imp 11028 89
all 11029
imp 11030 89
imp 113 11031
imp 11025 11032
all 11033
all 11034
spec 162 638 2019
spec 11035 638 11036
spec 11021 6 11037
spec 11010 1 11038
mp 7695 11039 7733
mp 191 11040 2019
mp 10972 11004 11041
mp 10940 10966 11042
= 649 649
spec 10934 17 2019
mp 11044 11045 10694
intro 11046
mp 10936 11043 11047
mp 10814 10931 11048
mp 10770 10808 11049
= 649 646
= 10580 1
imp 11052 10783
spec 115 649 2019
spec 11053 646 11054
= 1 10561
refl 646
law 11057
subst 11056 646 272 2019 11058
subst 11052 272 646 11059 2019
mp 11051 11055 11060
mp 10766 11050 11061
mp 10760 10761 11062
intro 11063
imp 209 89
spec 636 1 2019
spec 635 5 11066
mp 11065 11067 2019
mp 191 11064 11068
intro 11069
dne 11070
intro 11071
intro 11072
intro 11073
gen 11074
gen 11075
gen 11076
gen 11077
gen 11078
gen 11079
mp 659 10754 11080
intro 11081
imp 2612 89
spec 215 1 2019
spec 214 5 11084
imp 365 357
spec 211 5 2019
spec 11086 1 11087
mp 205 11088 2019
mp 209 11085 11089
subst 2612 1 5 2019 2621
mp 109 2611 11091
mp 113 2019 11092
intro 11093
mp 11083 11090 11094
intro 11095
gen 11096
gen 11097
mp 637 11082 11098
intro 11099
+ 5 263
= 11101 132
spec 9942 263 2019
* 5 505
+ 17 11104
= 11105 1
= 25 42
spec 15 5 2019
spec 11107 263 11108
subst 11106 264 132 10521 11109
mp 11102 11103 11110
intro 11111
mp 9944 2019 11112
intro 11113
gen 11114
mp 267 10514 11115
intro 11116
dne 11117
intro 11118
gen 11119
gen 11120
gen 11121
gen 11122
mp 634 11100 11123
intro 11124
* 6 272
s 11126
* 11127 1
* 9796 17
s 11129
= 11128 11130
imp 11131 89
all 11132
imp 11133 89
imp 4462 11134
all 11135
imp 11136 89
all 11137
imp 209 445
imp 322 11139
all 11140
* 6 589
s 11142
* 11143 1
* 8405 17
s 11145
= 11144 11146
imp 11147 89
all 11148
imp 11149 89
imp 500 11150
all 11151
imp 11152 89
all 11153
imp 11154 89
imp 11141 11155
imp 437 11156
spec 519 17 2019
spec 11157 5 11158
mp 570 11159 2019
mp 577 11160 2019
+ 9801 117
= 5 11162
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 10377 11167
imp 11168 89
imp 776 9438
imp 760 11170
all 11171
all 11172
imp 11173 89
imp 11169 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
s 10516
* 504 272
+ 11181 17
* 11180 11182
+ 272 11183
= 11184 539
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 537 11189
imp 11190 89
* 9823 117
s 11192
* 9822 596
+ 11194 132
* 11193 11195
+ 596 11196
= 11197 598
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
imp 595 11202
imp 11203 89
imp 605 11204
imp 588 11205
all 11206
all 11207
imp 11208 89
imp 11191 11209
imp 11210 89
s 395
* 257 132
+ 11213 5
* 11212 11214
+ 132 11215
spec 11177 11216 2019
= 25 504
imp 11218 89
all 11219
imp 11220 89
imp 126 4473
spec 180 5 2019
spec 11222 257 11223
= 133 504
imp 11225 89
all 11226
imp 11227 89
= 25 132
imp 11229 89
all 11230
imp 11231 89
= 118 272
imp 11233 89
all 11234
imp 11235 89
imp 3524 126
imp 11236 11237
imp 113 712
imp 1319 11239
all 11240
spec 130 5 2019
spec 11241 117 11242
spec 11238 257 11243
mp 11232 11244 2019
+ 8303 1
= 11246 504
imp 11247 89
all 11248
imp 11249 89
= 133 8303
imp 11251 89
all 11252
imp 11253 89
* 51 272
= 1334 11255
imp 11256 89
all 11257
imp 11258 89
+ 11255 1
= 11260 5
imp 11261 89
all 11262
imp 11263 89
imp 11264 3524
imp 11259 11265
imp 113 9236
imp 3326 11267
all 11268
spec 130 117 2019
spec 11269 3822 11270
spec 11266 257 11271
= 117 3822
imp 7214 3524
spec 115 117 2019
spec 11274 3822 11275
= 1 8303
spec 56 117 2019
refl 3822
law 11279
subst 11277 3822 117 11278 11280
mp 11273 11276 11281
mp 11254 11272 11282
= 133 132
imp 11284 89
all 11285
imp 11286 89
= 309 376
imp 11288 89
all 11289
imp 11290 89
= 309 638
imp 11292 89
all 11293
imp 11294 89
= 11260 645
imp 11296 89
all 11297
imp 11298 89
imp 3524 11299
imp 11295 11300
= 309 640
imp 11302 89
all 11303
imp 11304 89
+ 3744 1
= 11306 1021
imp 11307 89
all 11308
imp 11309 89
imp 113 11310
imp 11305 11311
all 11312
= 11306 153
imp 11314 89
all 11315
imp 11316 89
imp 113 11317
imp 570 11318
all 11319
all 11320
spec 162 51 2019
spec 11321 173 11322
spec 11313 117 11323
spec 11301 117 11324
spec 313 17 2019
mp 11291 11325 11326
spec 97 117 2019
mp 11287 11327 11328
mp 11250 11283 11329
mp 11228 11245 11330
mp 11221 11224 11331
mp 537 2019 11332
* 1 11214
+ 11334 132
* 11335 258
+ 11336 5
= 11216 11337
spec 11186 11335 2019
s 547
* 11340 11182
+ 272 11341
* 1 11182
+ 11343 272
* 11344 505
+ 11345 17
= 11342 11346
s 10378
* 9795 589
+ 11349 5
* 11348 11350
+ 589 11351
* 1 11350
+ 11353 589
* 11354 9796
+ 11355 5
= 11352 11356
all 11357
s 10401
* 9822 17
+ 11360 5
* 11359 11361
+ 17 11362
* 1 11361
+ 11364 17
* 11365 9823
+ 11366 5
= 11363 11367
all 11368
all 11369
spec 532 257 2019
spec 11370 132 11371
spec 11358 5 11372
spec 11347 1 11373
mp 11338 11339 11374
intro 11375
mp 11188 11333 11376
intro 11377
mp 11191 2019 11378
= 10456 11196
imp 11380 89
all 11381
imp 11382 89
* 8962 1
= 11384 5
imp 11385 89
all 11386
imp 11387 89
+ 767 5
= 11389 8999
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
imp 8998 11394
imp 11395 89
imp 11388 11396
imp 9006 11397
+ 11349 117
* 11130 11399
= 174 9008
imp 11401 89
all 11402
imp 11403 89
+ 9013 17
= 800 11405
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
imp 11404 11410
imp 11411 89
* 9008 1
= 11413 5
imp 11414 89
all 11415
imp 11416 89
+ 800 5
= 11418 11405
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 11404 11423
imp 11424 89
imp 11417 11425
imp 11412 11426
all 11427
= 174 9563
imp 11429 89
all 11430
imp 11431 89
+ 9568 17
= 1239 11433
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
imp 11432 11438
imp 11439 89
* 9563 1
= 11441 5
imp 11442 89
all 11443
imp 11444 89
+ 1239 5
= 11446 11433
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
imp 11432 11451
imp 11452 89
imp 11445 11453
imp 11440 11454
all 11455
all 11456
= 1583 539
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
imp 537 11462
imp 11463 89
+ 1583 5
= 11465 539
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 537 11470
imp 11471 89
imp 551 11472
imp 11464 11473
all 11474
all 11475
all 11476
spec 565 589 2019
spec 11477 272 11478
spec 11457 5 11479
spec 11428 1 11480
spec 11398 11400 11481
mp 605 11482 2019
= 10456 11193
imp 11484 89
all 11485
imp 11486 89
* 866 596
s 11488
* 11489 132
s 11490
= 11384 11491
imp 11492 89
all 11493
imp 11494 89
* 11491 5
= 11384 11496
imp 11497 89
all 11498
imp 11499 89
imp 11495 11500
= 11413 17
imp 11502 89
all 11503
imp 11504 89
= 11413 69
imp 11506 89
all 11507
imp 11508 89
imp 11505 11509
all 11510
spec 342 11127 2019
spec 11511 11130 11512
spec 11501 11399 11513
= 7 589
imp 11515 89
all 11516
imp 11517 89
* 6 596
s 11519
* 11520 1
= 11521 11491
imp 11522 89
all 11523
imp 11524 89
imp 11518 11525
spec 11526 5 2019
mp 588 11527 2019
mp 11487 11514 11528
mp 11383 11483 11529
intro 11530
intro 11531
gen 11532
gen 11533
mp 11208 11379 11534
intro 11535
mp 11211 11217 11536
intro 11537
mp 11179 2019 11538
intro 11539
gen 11540
mp 11138 11161 11541
intro 11542
dne 11543
intro 11544
intro 11545
intro 11546
gen 11547
gen 11548
gen 11549
gen 11550
mp 629 11125 11551
intro 11552
mp 537 2019 2019
intro 11554
intro 11555
mp 545 2019 11556
intro 11557
dne 11558
mp 537 2019 11559
mp 543 2019 2019
intro 11561
intro 11562
mp 545 2019 11563
intro 11564
dne 11565
+ 589 17
= 11567 11162
imp 11568 89
all 11569
imp 11570 89
= 10378 17
imp 11572 89
all 11573
+ 596 117
+ 9828 132
= 11575 11576
imp 11577 89
all 11578
imp 11579 89
* 8 9796
+ 11581 117
= 11567 11582
spec 11578 8 2019
* 18 9823
+ 11585 132
= 6736 11586
* 5 9796
+ 11588 117
refl 589
law 11590
subst 2177 589 11589 2019 11591
* 17 9823
+ 11593 132
+ 11594 1
= 11595 11586
* 9823 5
= 1 11597
refl 10378
law 11599
subst 11598 10378 17 2019 11600
subst 1510 17 10378 11601 7224
+ 11594 11597
= 11603 1
* 1 5818
* 5 5818
+ 273 117
+ 11606 11607
+ 5 11608
+ 2310 11609
+ 11605 11610
+ 1 11611
= 1 11586
= 11586 1
+ 11606 273
+ 5 11615
+ 2310 11616
+ 11605 11617
+ 1 11618
+ 11619 117
* 272 589
* 5 11621
* 17 11621
+ 11623 7215
+ 17 11624
+ 927 11625
+ 11622 11626
+ 5 11627
+ 11628 132
= 11629 1
+ 11618 117
+ 1 11631
+ 11627 132
+ 5 11633
= 11634 8
= 11633 1
+ 11617 117
+ 11605 11637
+ 11626 132
+ 11622 11639
+ 11622 1
= 11640 11641
= 11639 1
+ 11616 117
+ 2310 11644
+ 11625 132
+ 927 11646
+ 927 1
= 11647 11648
= 11646 1
+ 11615 117
+ 5 11651
+ 11624 132
+ 17 11653
= 11654 25
+ 11624 1
+ 7215 1
+ 11623 11657
= 11656 11658
* 589 596
* 117 11660
+ 11661 5
+ 11662 1
+ 11661 8
= 11663 11664
all 11665
spec 23 11606 2019
spec 11666 273 11667
spec 11659 117 11668
refl 11652
law 11670
subst 11655 11651 11608 11669 11671
+ 11625 1
+ 17 11656
= 11673 11674
+ 117 8
= 164 11676
all 11677
spec 23 5 2019
spec 11678 11615 11679
spec 11675 117 11680
subst 11650 11652 11609 11672 11681
refl 11645
law 11683
subst 11649 11644 11609 11682 11684
+ 11626 1
+ 927 11673
= 11686 11687
+ 5244 5
+ 11689 1
+ 5244 8
= 11690 11691
all 11692
spec 23 2310 2019
spec 11693 11616 11694
spec 11688 117 11695
subst 11643 11645 11610 11685 11696
refl 11638
law 11698
subst 11642 11637 11610 11697 11699
+ 11627 1
+ 11622 11686
= 11701 11702
* 17 11660
+ 11704 5
+ 11705 1
+ 11704 8
= 11706 11707
all 11708
spec 23 11605 2019
spec 11709 11617 11710
spec 11703 117 11711
subst 11636 11638 11611 11700 11712
refl 11632
law 11714
subst 11635 11631 11611 11713 11715
+ 11628 1
+ 5 11701
= 11717 11718
spec 23 1 2019
spec 22 11618 11720
spec 11719 117 11721
subst 11630 11632 11612 11716 11722
= 11586 4754
= 11585 1
+ 5818 272
+ 51 11726
* 13 11727
+ 5 17
+ 11621 589
+ 51 11730
* 11729 11731
= 11732 1
+ 11605 2310
+ 1 11734
+ 11735 11616
+ 11622 927
+ 5 11737
+ 11738 11625
= 11739 1
+ 11734 11616
+ 1 11741
+ 11737 11625
+ 5 11743
= 11744 8
+ 11737 1
+ 11622 11648
= 11746 11747
spec 11709 2310 11710
spec 11748 11616 11749
refl 11742
law 11751
subst 11745 11741 11618 11750 11752
+ 11738 1
+ 5 11746
= 11754 11755
spec 22 11734 11720
spec 11756 11616 11757
subst 11740 11742 11619 11753 11758
* 1 11727
* 5 11727
+ 11760 11761
* 5 11731
* 17 11731
+ 11763 11764
= 11765 1
+ 11735 11761
+ 11738 11764
= 11768 11754
= 11764 1
* 5 51
* 5 11726
+ 11771 11772
* 17 51
* 17 11730
+ 11774 11775
= 11776 1
+ 5 11772
+ 17 11775
= 11779 25
+ 11621 1
* 17 11781
+ 11623 70
= 11782 11783
* 117 8
+ 153 331
= 11785 11786
all 11787
spec 74 5 2019
spec 11788 5818 11789
spec 11784 272 11790
refl 11778
law 11792
subst 11780 11772 11615 11791 11793
+ 1 11775
= 11776 11795
refl 11773
law 11797
subst 11796 11771 5 6446 11798
subst 11777 11778 11616 11794 11799
* 17 309
+ 11774 70
= 11801 11802
spec 11788 51 11789
spec 11803 11726 11804
subst 11770 11773 11616 11800 11805
refl 11767
law 11807
subst 11769 11761 11616 11806 11808
+ 1 11764
= 11765 11810
= 11763 1
* 1 11726
+ 52 11813
* 5 11730
+ 11771 11815
= 11816 1
+ 1 11813
+ 5 11815
= 11819 8
* 5 11781
+ 11622 59
= 11821 11822
spec 74 1 2019
spec 73 5818 11824
spec 11823 272 11825
refl 11818
law 11827
subst 11820 11813 11734 11826 11828
+ 1 11815
= 11816 11830
spec 53 1 2019
refl 11814
law 11833
subst 11831 52 1 11832 11834
subst 11817 11818 11735 11829 11835
* 5 309
+ 11771 59
= 11837 11838
spec 73 51 11824
spec 11839 11726 11840
subst 11812 11814 11735 11836 11841
refl 11762
law 11843
subst 11811 11760 11735 11842 11844
subst 11766 11767 11736 11809 11845
* 11729 1
+ 59 70
= 11847 11848
spec 80 1 2019
spec 79 5 11850
spec 11849 11727 11851
subst 11733 11762 11736 11846 11852
subst 11733 11736 11619 11759 11853
* 13 9796
* 11729 9823
= 11856 11847
= 9823 1
+ 11726 51
+ 11730 51
= 11860 1
+ 51 272
+ 5818 11862
+ 11621 309
+ 51 11781
= 11864 11865
+ 11660 8
+ 11660 1
+ 5 11868
= 11867 11869
all 11870
spec 34 5818 2019
spec 11871 51 11872
spec 11866 272 11873
+ 5818 6775
+ 589 51
+ 11621 11876
= 11877 11781
+ 1 589
= 1577 11879
spec 15 272 2019
spec 11880 51 11881
refl 11875
law 11883
subst 11878 6775 11862 11882 11884
+ 11730 1
+ 11621 1577
= 11886 11887
+ 11660 5
+ 11889 1
= 11890 11867
all 11891
spec 23 5818 2019
spec 11892 272 11893
spec 11888 51 11894
subst 11861 11875 11863 11885 11895
subst 11861 11863 11727 11874 11896
s 11726
= 1 11860
+ 11726 0
s 11900
+ 11730 0
s 11902
= 11903 198
add0 11726
law 11905
refl 11901
law 11907
subst 11904 11900 11726 11906 11908
addS 11726 0
law 11910
subst 11861 11901 11898 11909 11911
refl 11859
law 11913
subst 11899 11859 11898 11912 11914
= 9823 198
= 9822 1
* 4720 272
* 11862 589
= 11919 1
+ 272 5818
spec 11880 5818 11881
+ 11255 5818
* 51 589
+ 11924 11621
+ 1 11621
= 11925 11926
spec 56 272 2019
refl 11923
law 11929
subst 11927 11255 272 11928 11930
* 11862 1
+ 55 1273
= 11932 11933
spec 4746 132 4747
spec 11934 272 11935
subst 11920 11923 11921 11931 11936
subst 11920 11921 11726 11922 11937
= 9822 4118
= 640 1
= 1 6775
= 6775 1
= 6371 198
add0 132
law 11944
refl 4764
law 11946
subst 11943 4763 132 11945 11947
addS 132 0
law 11949
subst 11942 4764 638 11948 11950
refl 4758
law 11952
subst 11941 4758 638 11951 11953
subst 11940 4758 4720 6778 11954
refl 9795
law 11956
subst 11939 638 4720 11955 11957
subst 11917 11918 11726 11938 11958
refl 9796
law 11960
subst 11916 9795 11726 11959 11961
subst 11858 11898 11859 11915 11962
subst 11858 11859 11727 11897 11963
refl 11855
law 11965
subst 11857 9796 11727 11964 11966
= 11585 9828
spec 11107 1 11108
refl 11581
law 11970
subst 11968 8 13 11969 11971
subst 11725 11855 11728 11967 11972
subst 11725 11728 11619 11854 11973
refl 11582
law 11975
subst 11724 11581 11619 11974 11976
subst 11614 11620 11612 11723 11977
subst 11613 11582 11612 11978 11976
+ 11609 11735
+ 7215 132
+ 11623 11981
+ 17 11982
+ 11983 11738
= 11984 1
+ 2310 11608
+ 11605 11986
+ 1 11987
+ 5 11988
+ 927 11982
+ 11622 11990
+ 5 11991
+ 17 11992
= 11993 1
+ 5 11987
+ 1 11995
+ 17 11991
+ 5 11997
= 11998 8
= 11997 1
+ 5 11986
+ 11605 12001
+ 17 11990
+ 11622 12003
= 12004 11641
+ 17 11648
+ 927 25
= 12006 12007
+ 5 118
= 11676 12009
all 12010
spec 34 5 2019
spec 12011 2310 12012
spec 12008 11608 12013
refl 12002
law 12015
subst 12005 12001 11610 12014 12016
+ 17 11641
+ 11622 25
= 12018 12019
spec 12011 11605 12012
spec 12020 11986 12021
subst 12000 12002 11611 12017 12022
refl 11996
law 12024
subst 11999 11995 11611 12023 12025
spec 12011 1 12012
spec 32 11987 12027
subst 11994 11996 11612 12026 12028
+ 11608 11735
+ 5 12030
+ 11982 11738
+ 17 12032
= 12033 25
= 12032 1
+ 2310 11607
+ 11605 12036
+ 1 12037
+ 11606 12038
+ 927 11981
+ 11622 12040
+ 5 12041
+ 11623 12042
= 12043 1
+ 11606 12037
+ 1 12045
+ 11623 12041
+ 5 12047
= 12048 8
= 12047 1
+ 11606 12036
+ 11605 12051
+ 11623 12040
+ 11622 12053
= 12054 11641
+ 11623 11648
+ 11623 1
+ 927 12057
= 12056 12058
+ 11661 1
+ 5 12060
= 11664 12061
all 12062
spec 34 11606 2019
spec 12063 2310 12064
spec 12059 11607 12065
refl 12052
law 12067
subst 12055 12051 11986 12066 12068
+ 11623 11641
+ 11622 12057
= 12070 12071
spec 12063 11605 12064
spec 12072 12036 12073
subst 12050 12052 11987 12069 12074
refl 12046
law 12076
subst 12049 12045 11987 12075 12077
+ 11623 8
+ 5 12057
= 12079 12080
spec 12063 1 12064
spec 12081 12037 12082
subst 12044 12046 11988 12078 12083
+ 11607 11735
+ 11606 12085
+ 11981 11738
+ 11623 12087
= 12088 12057
= 12087 1
+ 2310 117
+ 11605 12091
+ 1 12092
+ 273 12093
+ 927 132
+ 11622 12095
+ 5 12096
+ 7215 12097
= 12098 1
+ 273 12092
+ 1 12100
+ 7215 12096
+ 5 12102
= 12103 8
= 12102 1
+ 273 12091
+ 11605 12106
+ 7215 12095
+ 11622 12108
= 12109 11641
+ 7215 11648
+ 927 11657
= 12111 12112
+ 8025 8
+ 8025 1
+ 5 12115
= 12114 12116
all 12117
spec 34 273 2019
spec 12118 2310 12119
spec 12113 117 12120
refl 12107
law 12122
subst 12110 12106 12036 12121 12123
+ 7215 11641
+ 11622 11657
= 12125 12126
spec 12118 11605 12119
spec 12127 12091 12128
subst 12105 12107 12037 12124 12129
refl 12101
law 12131
subst 12104 12100 12037 12130 12132
+ 7215 8
+ 5 11657
= 12134 12135
spec 12118 1 12119
spec 12136 12092 12137
subst 12099 12101 12038 12133 12138
+ 117 11735
+ 273 12140
+ 132 11738
+ 7215 12142
= 12143 11657
= 12142 1
+ 117 11734
+ 1 12146
+ 132 11737
+ 5 12148
= 12149 8
= 12148 1
+ 117 2310
+ 11605 12152
+ 132 927
+ 11622 12154
= 12155 11641
spec 4755 2310 4756
refl 12153
law 12158
subst 12156 12152 12091 12157 12159
+ 132 11641
+ 11622 133
= 12161 12162
+ 272 8
+ 5 1334
= 12164 12165
all 12166
spec 34 117 2019
spec 12167 11605 12168
spec 12163 2310 12169
subst 12151 12153 12092 12160 12170
refl 12147
law 12172
subst 12150 12146 12092 12171 12173
spec 12167 1 12168
spec 6769 11734 12175
subst 12145 12147 12093 12174 12176
refl 12141
law 12178
subst 12144 12140 12093 12177 12179
+ 11981 1
+ 7215 133
= 12181 12182
+ 8025 5
+ 12184 1
= 12185 12114
all 12186
spec 23 273 2019
spec 12187 117 12188
spec 12183 11735 12189
subst 12090 12141 12094 12180 12190
subst 12090 12094 12038 12139 12191
refl 12086
law 12193
subst 12089 12085 12038 12192 12194
+ 11982 1
+ 11623 12181
= 12196 12197
spec 11666 11607 11667
spec 12198 11735 12199
subst 12035 12086 12039 12195 12200
subst 12035 12039 11988 12084 12201
refl 12031
law 12203
subst 12034 12030 11988 12202 12204
+ 11983 1
+ 17 12196
= 12206 12207
spec 11678 11608 11679
spec 12208 11735 12209
subst 11985 12031 11989 12205 12210
subst 11985 11989 11612 12029 12211
+ 11609 10378
+ 11983 11597
= 12214 12206
= 11597 1
* 11727 1
* 11731 5
= 12218 1
* 11726 1
+ 55 12220
* 11730 5
+ 238 12222
= 12223 1
+ 1 12220
+ 5 12222
= 12226 8
= 12222 1
+ 5862 1273
* 11621 5
+ 12230 2339
= 12231 1
+ 11605 1273
+ 11622 2339
= 12234 11641
= 1623 4118
spec 66 272 2019
spec 12236 1 12237
refl 12233
law 12239
subst 12235 1273 2310 12238 12240
+ 1 2339
= 12231 12242
= 12230 1
* 132 2310
* 272 927
= 12246 1
* 4578 272
* 273 1
* 5 1273
= 12249 12250
spec 85 132 4232
spec 12251 272 12252
* 1418 272
* 3839 589
= 12255 4118
spec 2311 1 2312
refl 12254
law 12258
subst 12256 1418 4578 12257 12259
= 1 12255
spec 7952 1 7953
spec 5847 272 12262
subst 12261 12254 12245 12263 12259
subst 12247 12254 12248 12260 12264
subst 12247 12248 11605 12253 12265
* 272 2339
= 12267 1273
refl 5863
law 12269
subst 12268 1273 2310 12238 12270
* 11621 1
* 272 1623
= 12272 12273
spec 7952 272 7953
spec 12274 1 12275
subst 12244 5863 12245 12271 12276
subst 12244 12245 11605 12266 12277
refl 12229
law 12279
subst 12243 5862 11605 12278 12280
subst 12232 12233 11734 12241 12281
* 11730 1
+ 12272 1623
= 12283 12284
* 11889 1
* 11660 1
+ 12287 59
= 12286 12288
all 12289
spec 80 5818 2019
spec 12290 272 12291
spec 12285 1 12292
subst 12228 12229 11734 12282 12293
refl 12225
law 12295
subst 12227 12220 11734 12294 12296
+ 1 12222
= 12223 12298
refl 12221
law 12300
subst 12299 55 1 3688 12301
subst 12224 12225 11735 12297 12302
* 11731 1
+ 55 12283
= 12304 12305
spec 4746 11726 4747
spec 12306 1 12307
subst 12219 12221 11735 12303 12308
= 11597 64
subst 12310 9796 11727 11964 11600
subst 12216 12217 11735 12309 12311
refl 12213
law 12313
subst 12215 10378 11735 12312 12314
+ 1 11597
= 11603 12316
= 11594 1
= 11594 4754
= 11593 1
= 11593 70
refl 11588
law 12322
subst 12321 9796 11727 11964 12323
subst 12320 11761 11616 11806 12324
refl 11589
law 12326
subst 12319 11588 11616 12325 12327
subst 12318 11644 11609 11682 12328
+ 11589 10378
refl 12330
law 12331
subst 12317 11589 11609 12329 12332
subst 11604 12213 11980 12315 12333
subst 11604 11980 11612 12212 12334
subst 11604 11612 11582 11979 12335
subst 11596 10378 17 11602 12336
subst 11587 11589 589 11592 12337
mp 11583 11584 12338
intro 12339
mp 11580 2019 12340
intro 12341
gen 12342
mp 11574 2019 12343
intro 12344
dne 12345
mp 11571 2019 12346
intro 12347
gen 12348
mp 542 11566 12349
intro 12350
dne 12351
mp 556 11560 12352
intro 12353
intro 12354
intro 12355
gen 12356
gen 12357
gen 12358
gen 12359
gen 12360
mp 566 11553 12361
intro 12362
+ 2037 17
* 743 12364
+ 117 12365
= 12366 1
* 1 4566
* 1 5254
* 117 117
* 17 12370
* 1 12371
+ 17 5254
+ 5 12373
+ 12372 12374
+ 12369 12375
+ 12368 12376
+ 64 12377
* 5 12364
+ 12379 117
* 12380 638
+ 12381 17
= 1 12382
= 12382 1
+ 12372 12373
+ 12369 12385
+ 12368 12386
+ 64 12387
+ 12388 5
* 5 4571
* 132 132
* 117 12391
* 5 12392
+ 117 2306
+ 12393 12394
+ 5815 12395
+ 12390 12396
+ 4207 12397
+ 12398 17
= 12399 1
+ 12387 5
+ 64 12401
+ 12397 17
+ 4207 12403
+ 4207 1
= 12404 12405
= 12403 1
+ 12386 5
+ 12368 12408
+ 12396 17
+ 12390 12410
+ 12390 1
= 12411 12412
= 12410 1
+ 12385 5
+ 12369 12415
+ 12395 17
+ 5815 12417
+ 5815 1
= 12418 12419
= 12417 1
+ 12373 5
+ 12372 12422
+ 12394 17
+ 12393 12424
+ 12393 1
= 12425 12426
= 12424 1
+ 5 5254
+ 17 12429
+ 117 25
+ 17 118
= 12431 12432
spec 6770 5 6771
spec 12433 5254 12434
+ 5254 5
+ 17 12436
+ 2306 17
+ 117 12438
= 12439 118
+ 2306 1
+ 1 2306
= 12441 12442
spec 15 5254 2019
spec 12443 5 12444
refl 12437
law 12446
subst 12440 12436 12429 12445 12447
+ 12394 1
+ 117 12441
= 12449 12450
spec 6788 5254 6789
spec 12451 5 12452
subst 12428 12437 12430 12448 12453
subst 12428 12430 12374 12435 12454
refl 12423
law 12456
subst 12427 12422 12374 12455 12457
+ 12395 1
+ 12393 12449
= 12459 12460
* 272 272
* 132 12462
* 17 12463
+ 12464 5
+ 12465 1
+ 12464 8
= 12466 12467
all 12468
spec 23 12372 2019
spec 12469 12373 12470
spec 12461 5 12471
subst 12421 12423 12375 12458 12472
refl 12416
law 12474
subst 12420 12415 12375 12473 12475
+ 12396 1
+ 5815 12459
= 12477 12478
* 17 5818
+ 12480 5
+ 12481 1
+ 12480 8
= 12482 12483
all 12484
spec 23 12369 2019
spec 12485 12385 12486
spec 12479 5 12487
subst 12414 12416 12376 12476 12488
refl 12409
law 12490
subst 12413 12408 12376 12489 12491
+ 12397 1
+ 12390 12477
= 12493 12494
* 17 874
+ 12496 5
+ 12497 1
+ 12496 8
= 12498 12499
all 12500
spec 23 12368 2019
spec 12501 12386 12502
spec 12495 5 12503
subst 12407 12409 12377 12492 12504
refl 12402
law 12506
subst 12406 12401 12377 12505 12507
+ 12398 1
+ 4207 12493
= 12509 12510
+ 12436 1
+ 5254 8
= 12512 12513
all 12514
spec 23 64 2019
spec 12515 12387 12516
spec 12511 5 12517
subst 12400 12402 12378 12508 12518
= 12382 42
= 12381 1
+ 12369 17
+ 64 12522
* 12523 4718
+ 5815 117
+ 4207 12525
* 12526 4720
= 12527 1
+ 64 12368
+ 12529 12386
+ 4207 12390
+ 12531 1
+ 4207 12412
= 12532 12533
spec 12515 12368 12516
spec 12534 12386 12535
* 64 4718
* 12522 4718
+ 12537 12538
* 4207 4720
* 12525 4720
+ 12540 12541
= 12542 1
+ 12529 12538
+ 12531 12541
= 12545 12532
= 12541 1
+ 12369 12372
+ 12548 12373
+ 5815 12393
+ 12550 1
+ 5815 12426
= 12551 12552
spec 12485 12372 12486
spec 12553 12373 12554
* 12369 4718
* 17 4718
+ 12556 12557
* 5815 4720
* 117 4720
+ 12559 12560
= 12561 1
+ 12548 12557
+ 12550 12560
= 12564 12551
= 12560 1
+ 11774 5254
* 117 51
+ 12568 2306
= 12569 12442
spec 53 17 2019
refl 12567
law 12572
subst 12570 11774 17 12571 12573
* 117 309
+ 12568 331
= 12575 12576
* 132 8
+ 3800 1418
= 12578 12579
all 12580
spec 74 17 2019
spec 12581 51 12582
spec 12577 117 12583
subst 12566 12567 12373 12574 12584
refl 12563
law 12586
subst 12565 12557 12373 12585 12587
+ 1 12560
= 12561 12589
= 12559 1
* 12369 51
* 12369 117
+ 12592 12593
* 5815 51
* 5815 132
+ 12595 12596
= 12597 1
+ 12369 12593
+ 5815 12596
= 12600 12419
= 12596 1
* 5254 117
* 1 12603
* 2306 132
* 5 12605
= 12606 59
* 2306 1
* 117 1418
= 12608 12609
all 6658
spec 86 17 2019
spec 12611 117 12612
spec 12610 117 12613
refl 12604
law 12615
subst 12607 12603 12371 12614 12616
* 5815 1
* 5 12608
= 12618 12619
spec 85 5254 4232
spec 12620 117 12621
subst 12602 12604 12372 12617 12622
refl 12599
law 12624
subst 12601 12593 12372 12623 12625
+ 1 12596
= 12597 12627
spec 53 12369 2019
refl 12594
law 12630
subst 12628 12592 12369 12629 12631
subst 12598 12599 12548 12626 12632
* 5815 309
+ 12595 12618
= 12634 12635
* 12480 8
* 12480 5
* 12480 1
+ 12638 12639
= 12637 12640
all 12641
spec 74 12369 2019
spec 12642 51 12643
spec 12636 117 12644
subst 12591 12594 12548 12633 12645
refl 12558
law 12647
subst 12590 12556 12548 12646 12648
subst 12562 12563 12549 12588 12649
* 12525 1
+ 12618 331
= 12651 12652
* 12481 1
+ 12639 59
= 12654 12655
all 12656
spec 80 12369 2019
spec 12657 17 12658
spec 12653 4718 12659
subst 12547 12558 12549 12650 12660
subst 12547 12549 12386 12555 12661
refl 12544
law 12663
subst 12546 12538 12386 12662 12664
+ 1 12541
= 12542 12666
= 12540 1
* 64 51
* 64 117
+ 12669 12670
* 4207 51
* 4207 132
+ 12672 12673
= 12674 1
+ 64 12670
+ 4207 12673
= 12677 12405
* 4207 1
* 5 70
= 12679 12680
spec 85 5 4232
spec 12681 117 12682
refl 12676
law 12684
subst 12678 12670 12368 12683 12685
+ 1 12673
= 12674 12687
spec 53 64 2019
refl 12671
law 12690
subst 12688 12669 64 12689 12691
subst 12675 12676 12529 12686 12692
* 4207 309
+ 12672 12679
= 12694 12695
* 5254 8
* 5254 5
* 5254 1
+ 12698 12699
= 12697 12700
all 12701
spec 74 64 2019
spec 12702 51 12703
spec 12696 117 12704
subst 12668 12671 12529 12693 12705
refl 12539
law 12707
subst 12667 12537 12529 12706 12708
subst 12543 12544 12530 12665 12709
* 12526 1
+ 12679 12651
= 12711 12712
* 12436 1
+ 12699 59
= 12714 12715
all 12716
spec 80 64 2019
spec 12717 12522 12718
spec 12713 4718 12719
subst 12528 12539 12530 12710 12720
subst 12528 12530 12388 12536 12721
* 12523 376
* 12526 638
= 12724 12711
refl 12723
law 12726
subst 12725 376 4718 4777 12727
* 1 638
= 12381 12729
= 12380 1
+ 64 12369
+ 12732 17
+ 4207 5815
+ 12734 1
+ 4207 12419
= 12735 12736
spec 12515 12369 12516
spec 12737 17 12738
= 12380 6736
= 12379 1
* 1 12429
* 5 25
+ 4207 59
= 12743 12744
spec 73 5 11824
spec 12745 5254 12746
= 12379 59
= 12364 1
= 12364 42
spec 4579 17 4580
refl 522
law 12752
subst 12750 426 5254 12751 12753
subst 12749 12436 12429 12445 12754
refl 525
law 12756
subst 12748 522 12429 12755 12757
subst 12741 12742 12732 12747 12758
refl 526
law 12760
subst 12740 525 12732 12759 12761
subst 12731 12733 12523 12739 12762
refl 527
law 12764
subst 12730 526 12523 12763 12765
subst 12521 12723 12524 12728 12766
subst 12521 12524 12388 12722 12767
refl 528
law 12769
subst 12520 527 12388 12768 12770
subst 12384 12389 12378 12519 12771
subst 12383 528 12378 12772 12770
+ 12372 12429
+ 12369 12774
+ 12368 12775
+ 64 12776
+ 17 12777
+ 17 2306
+ 12393 12779
+ 5815 12780
+ 12390 12781
+ 4207 12782
+ 117 12783
= 12784 1
+ 17 12776
+ 64 12786
+ 117 12782
+ 4207 12788
= 12789 12405
= 12788 1
+ 17 12775
+ 12368 12792
+ 117 12781
+ 12390 12794
= 12795 12412
= 12794 1
+ 17 12774
+ 12369 12798
+ 117 12780
+ 5815 12800
= 12801 12419
= 12800 1
+ 12372 12430
+ 117 12779
+ 12393 12805
= 12806 12426
refl 12804
law 12808
subst 12807 12430 12374 12435 12809
+ 117 12426
+ 12393 118
= 12811 12812
spec 6770 12372 6771
spec 12813 12429 12814
subst 12803 12804 12375 12810 12815
refl 12799
law 12817
subst 12802 12798 12375 12816 12818
+ 117 12419
+ 5815 118
= 12820 12821
spec 6770 12369 6771
spec 12822 12774 12823
subst 12797 12799 12376 12819 12824
refl 12793
law 12826
subst 12796 12792 12376 12825 12827
+ 117 12412
+ 12390 118
= 12829 12830
spec 6770 12368 6771
spec 12831 12775 12832
subst 12791 12793 12377 12828 12833
refl 12787
law 12835
subst 12790 12786 12377 12834 12836
+ 117 12405
+ 4207 118
= 12838 12839
spec 6770 64 6771
spec 12840 12776 12841
subst 12785 12787 12378 12837 12842
= 12366 118
= 12365 1
+ 1 1048
+ 51 12846
* 12847 12429
+ 5 5821
+ 51 12849
* 12850 12779
= 12851 1
+ 12368 12548
+ 64 12853
+ 12429 12854
+ 12390 12550
+ 4207 12856
+ 12779 12857
= 12858 1
+ 12372 5254
+ 12369 12860
+ 12368 12861
+ 64 12862
+ 5 12863
+ 12393 2306
+ 5815 12865
+ 12390 12866
+ 4207 12867
+ 17 12868
= 12869 1
+ 5 12862
+ 64 12871
+ 17 12867
+ 4207 12873
= 12874 12405
= 12873 1
+ 5 12861
+ 12368 12877
+ 17 12866
+ 12390 12879
= 12880 12412
= 12879 1
+ 5 12860
+ 12369 12883
+ 17 12865
+ 5815 12885
= 12886 12419
+ 17 12426
+ 12393 25
= 12888 12889
spec 12011 12372 12012
spec 12890 5254 12891
refl 12884
law 12893
subst 12887 12883 12774 12892 12894
+ 17 12419
+ 5815 25
= 12896 12897
spec 12011 12369 12012
spec 12898 12860 12899
subst 12882 12884 12775 12895 12900
refl 12878
law 12902
subst 12881 12877 12775 12901 12903
+ 17 12412
+ 12390 25
= 12905 12906
spec 12011 12368 12012
spec 12907 12861 12908
subst 12876 12878 12776 12904 12909
refl 12872
law 12911
subst 12875 12871 12776 12910 12912
+ 17 12405
+ 4207 25
= 12914 12915
spec 12011 64 12012
spec 12916 12862 12917
subst 12870 12872 12777 12913 12918
+ 5254 12854
+ 5 12920
+ 2306 12857
+ 17 12922
= 12923 25
= 12922 1
+ 5254 12853
+ 64 12926
+ 2306 12856
+ 4207 12928
= 12929 12405
= 12928 1
+ 5254 12548
+ 12368 12932
+ 2306 12550
+ 12390 12934
= 12935 12412
= 12934 1
+ 5254 12372
+ 12369 12938
+ 2306 12393
+ 5815 12940
= 12941 12419
spec 12443 12372 12444
refl 12939
law 12944
subst 12942 12938 12860 12943 12945
+ 2306 12419
+ 5815 12441
= 12947 12948
+ 5818 8
+ 5818 1
+ 5 12951
= 12950 12952
all 12953
spec 34 5254 2019
spec 12954 12369 12955
spec 12949 12372 12956
subst 12937 12939 12861 12946 12957
refl 12933
law 12959
subst 12936 12932 12861 12958 12960
+ 2306 12412
+ 12390 12441
= 12962 12963
spec 12954 12368 12955
spec 12964 12548 12965
subst 12931 12933 12862 12961 12966
refl 12927
law 12968
subst 12930 12926 12862 12967 12969
+ 2306 12405
+ 4207 12441
= 12971 12972
spec 12954 64 12955
spec 12973 12853 12974
subst 12925 12927 12863 12970 12975
refl 12921
law 12977
subst 12924 12920 12863 12976 12978
+ 12779 1
+ 17 12441
= 12980 12981
spec 11678 5254 11679
spec 12982 12854 12983
subst 12859 12921 12864 12979 12984
subst 12859 12864 12777 12919 12985
* 51 12429
* 12846 12429
+ 12987 12988
* 51 12779
* 12849 12779
+ 12990 12991
= 12992 1
+ 12429 12988
+ 12779 12991
= 12995 12980
= 12991 1
+ 12368 12372
+ 12732 12998
+ 12390 12393
+ 12734 13000
= 13001 1
+ 12369 12998
+ 64 13003
+ 5815 13000
+ 4207 13005
= 13006 12405
+ 5815 12412
+ 12390 12419
= 13008 13009
+ 12480 1
+ 5 13011
= 12483 13012
all 13013
spec 34 12369 2019
spec 13014 12368 13015
spec 13010 12372 13016
refl 13004
law 13018
subst 13007 13003 12853 13017 13019
spec 12737 12998 12738
subst 13002 13004 12854 13020 13021
* 1048 12429
+ 12742 13023
* 5 12779
* 5821 12779
+ 13025 13026
= 13027 1
+ 12732 13023
+ 12734 13026
= 13030 12735
= 13026 1
* 1048 5
* 1048 5254
+ 13033 13034
* 5821 17
* 5821 2306
+ 13036 13037
= 13038 1
+ 12368 13034
+ 12390 13037
= 13041 12412
= 13037 1
* 117 5254
* 1 13044
* 132 2306
* 5 13046
= 13047 59
= 13046 1
* 426 117
* 2037 132
= 13051 4578
refl 13050
law 13053
subst 13052 426 5254 12751 13054
= 1 13051
* 2037 1
* 132 331
= 13057 13058
spec 5848 17 5849
spec 13059 117 13060
subst 13056 13050 13044 13061 13054
subst 13049 13050 12603 13055 13062
subst 13049 12603 12371 12614 13063
refl 13045
law 13065
subst 13048 13044 12371 13064 13066
spec 6647 5254 6648
subst 13043 13045 12372 13067 13068
refl 13040
law 13070
subst 13042 13034 12372 13069 13071
+ 1 13037
= 13038 13073
= 13036 1
* 1 153
* 5 151
= 13077 59
refl 13076
law 13079
subst 13078 153 4566 4581 13080
spec 6647 5 6648
subst 13075 13076 12368 13081 13082
refl 13035
law 13084
subst 13074 13033 12368 13083 13085
subst 13039 13040 12998 13072 13086
* 5821 25
+ 13036 6645
= 13088 13089
* 5823 8
* 5823 5
* 5823 1
+ 13092 13093
= 13091 13094
all 13095
spec 74 1048 2019
spec 13096 5 13097
spec 13090 5254 13098
subst 13032 13035 12998 13087 13099
refl 13029
law 13101
subst 13031 13023 12998 13100 13102
+ 1 13026
= 13027 13104
refl 13024
law 13106
subst 13105 12742 12732 12747 13107
subst 13028 13029 12999 13103 13108
* 12849 1
+ 59 6645
= 13110 13111
spec 79 1048 11850
spec 13112 12429 13113
subst 12997 13024 12999 13109 13114
subst 12997 12999 12854 13022 13115
refl 12994
law 13117
subst 12996 12988 12854 13116 13118
+ 1 12991
= 12992 13120
= 12990 1
* 51 5254
+ 238 13123
* 51 2306
+ 3744 13125
= 13126 1
+ 5 13123
+ 17 13125
= 13129 25
spec 56 5254 2019
refl 13128
law 13132
subst 13130 13123 5254 13131 13133
+ 1 13125
= 13126 13135
refl 13124
law 13137
subst 13136 238 5 4734 13138
subst 13127 13128 12429 13134 13139
* 51 25
+ 3744 55
= 13141 13142
* 51 8
+ 238 55
= 13144 13145
all 13146
spec 74 51 2019
spec 13147 5 13148
spec 13143 5254 13149
subst 13122 13124 12429 13140 13150
refl 12989
law 13152
subst 13121 12987 12429 13151 13153
subst 12993 12994 12855 13119 13154
* 12850 1
+ 55 13110
= 13156 13157
spec 4746 12846 4747
spec 13158 12429 13159
subst 12852 12989 12855 13155 13160
subst 12852 12855 12777 12986 13161
* 12847 522
* 12850 12364
= 13164 13156
refl 13163
law 13166
subst 13165 522 12429 12755 13167
* 1 12364
= 12365 13169
= 743 1
+ 12846 51
+ 12849 51
= 13173 1
+ 51 1048
+ 1 13175
+ 5 309
+ 51 8
= 13177 13178
spec 34 1 2019
spec 33 51 13180
spec 13179 1048 13181
+ 1048 51
+ 1 13183
+ 5821 51
+ 5 13185
= 13186 8
+ 5821 1
+ 1 5821
= 13188 13189
spec 15 1048 2019
spec 13190 51 13191
refl 13184
law 13193
subst 13187 13183 13175 13192 13194
+ 12849 1
+ 5 13188
= 13196 13197
spec 22 1048 11720
spec 13198 51 13199
subst 13174 13184 13176 13195 13200
subst 13174 13176 12847 13182 13201
s 12846
= 1 13173
+ 12846 0
s 13205
+ 12849 0
s 13207
= 13208 198
add0 12846
law 13210
refl 13206
law 13212
subst 13209 13205 12846 13211 13213
addS 12846 0
law 13215
subst 13174 13206 13203 13214 13216
refl 13172
law 13218
subst 13204 13172 13203 13217 13219
= 743 198
= 645 1
* 4718 1
* 4720 5
= 13224 1
+ 55 331
+ 238 3800
= 13227 1
+ 1 331
+ 5 3800
= 13230 8
refl 13229
law 13232
subst 13231 331 1048 6651 13233
+ 1 3800
= 13227 13235
refl 13226
law 13237
subst 13236 55 1 3688 13238
subst 13228 13229 12846 13234 13239
spec 4741 1 4748
subst 13225 13226 12846 13240 13241
= 645 64
refl 381
law 13244
subst 13243 376 4718 4777 13245
subst 13222 13223 12846 13242 13246
refl 521
law 13248
subst 13221 381 12846 13247 13249
subst 13171 13203 13172 13220 13250
subst 13171 13172 12847 13202 13251
refl 523
law 13253
subst 13170 521 12847 13252 13254
subst 12845 13163 12848 13168 13255
subst 12845 12848 12777 13162 13256
refl 524
law 13258
subst 12844 523 12777 13257 13259
subst 12367 12778 12378 12843 13260
subst 12367 12378 528 12773 13261
gen 13262
gen 13263
gen 13264
gen 13265
mp 533 12363 13266
intro 13267
imp 500 11134
all 13269
imp 13270 89
all 13271
imp 13272 89
imp 209 13273
all 13274
spec 13274 1 2019
mp 97 13276 3898
intro 13277
imp 380 11134
all 13279
imp 13280 89
all 13281
imp 13282 89
imp 456 13283
imp 13274 13284
all 13285
imp 3581 511
all 13287
imp 13288 89
all 13289
imp 13290 89
imp 102 13291
ind 13274
* 6 117
s 13294
* 13295 1
* 258 0
s 13297
= 13296 13298
imp 13299 89
all 13300
imp 13301 89
imp 3581 13302
all 13303
spec 13289 0 2019
mp 13304 13305 3608
intro 13306
intro 13307
mp 13292 13293 13308
spec 10337 5 10338
mp 107 13310 10340
mp 456 13311 2019
mp 209 2019 13312
= 7 638
imp 13314 89
all 13315
imp 13316 89
* 9823 17
s 13318
= 11144 13319
imp 13320 89
all 13321
imp 13322 89
imp 13317 13323
all 13324
imp 13325 89
all 13326
imp 13327 89
* 461 5
= 13329 11348
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
all 13334
= 118 117
imp 13336 89
all 13337
imp 13338 89
* 591 5
= 13340 11359
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 4462 13347
imp 11287 13348
imp 9821 13349
imp 2334 13350
imp 9376 2047
imp 322 13352
all 13353
* 762 5
s 11384
= 13355 13356
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 456 13363
imp 9944 13364
imp 13354 13365
imp 2338 13366
all 13367
= 309 596
imp 13369 89
all 13370
imp 13371 89
imp 441 2176
imp 322 13373
all 13374
* 795 5
* 9082 1
s 13377
= 13376 13378
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
imp 456 13385
imp 452 13386
imp 13375 13387
imp 13372 13388
all 13389
all 13390
spec 477 117 2019
spec 13391 17 13392
spec 13368 17 13393
spec 13351 5 13394
mp 437 13395 2019
mp 448 13396 2019
spec 97 17 2019
mp 13339 13397 13398
mp 817 13399 2019
= 7 640
imp 13401 89
all 13402
imp 13403 89
* 11489 17
s 13405
= 11521 13406
imp 13407 89
all 13408
imp 13409 89
imp 13404 13410
all 13411
imp 13412 89
all 13413
imp 13414 89
= 7 866
imp 13416 89
all 13417
imp 13418 89
* 10088 1
* 10119 17
s 13421
= 13420 13422
imp 13423 89
all 13424
imp 13425 89
imp 13419 13426
all 13427
imp 13428 89
all 13429
imp 13430 89
* 132 13406
+ 13432 17
* 11489 13433
s 13434
= 11521 13435
imp 13436 89
all 13437
imp 13438 89
imp 13404 13439
all 13440
* 17 11348
+ 13442 1
spec 13429 13443 2019
* 795 1
= 13445 5
imp 13446 89
all 13447
imp 13448 89
s 11597
* 11193 13450
* 117 13450
+ 13452 5
* 9823 13453
s 13454
= 1 13435
* 11489 1
s 13457
* 132 13458
+ 13459 1
* 11489 13460
s 13461
* 11491 13458
= 13462 13463
* 10119 1
s 13465
* 5 13466
+ 13467 1
* 10119 13468
s 13469
* 10119 5
s 13471
* 13472 13466
= 13470 13473
all 13474
spec 488 9823 2019
spec 13475 117 13476
spec 13464 5 13477
refl 13455
law 13479
subst 13456 13455 13451 13478 13480
imp 1797 89
* 11491 13406
= 11521 13483
imp 13484 89
all 13485
imp 13486 89
* 10119 272
s 13488
= 13445 13489
imp 13490 89
all 13491
imp 13492 89
* 13489 5
= 13445 13494
imp 13495 89
all 13496
imp 13497 89
imp 13493 13498
= 11441 17
imp 13500 89
all 13501
imp 13502 89
= 11441 69
imp 13504 89
all 13505
imp 13506 89
imp 13503 13507
all 13508
* 198 589
s 13510
spec 342 13511 2019
spec 13509 11193 13512
spec 13499 13450 13513
= 13420 13489
imp 13515 89
all 13516
imp 13517 89
imp 11518 13518
spec 13519 1 2019
spec 214 132 11084
spec 345 1 2019
spec 344 132 13522
mp 13404 13523 2019
mp 9229 13521 13524
mp 13482 13525 2019
mp 3873 13520 13526
mp 11525 13514 13527
mp 13487 2019 13528
intro 13529
* 10119 117
s 13531
* 13489 13532
= 13420 13533
imp 13534 89
all 13535
imp 13536 89
subst 2612 1 132 2019 2621
* 866 767
s 13539
* 13540 1
= 13541 5
imp 13542 89
all 13543
imp 13544 89
* 13450 11193
= 1 13483
* 11491 1
* 1 11491
= 13548 13549
spec 66 11193 2019
spec 13550 13450 13551
refl 13451
law 13553
subst 13547 13451 13546 13552 13554
* 9052 1
= 13556 13406
imp 13557 89
all 13558
imp 13559 89
= 13541 13532
imp 13561 89
all 13562
imp 13563 89
* 13532 5
= 13541 13565
imp 13566 89
all 13567
imp 13568 89
imp 13564 13569
* 1286 800
s 13571
* 13572 1
= 13573 17
imp 13574 89
all 13575
imp 13576 89
= 13573 69
imp 13578 89
all 13579
imp 13580 89
imp 13577 13581
all 13582
spec 342 9023 2019
spec 13583 13450 13584
spec 13570 11193 13585
* 9023 17
= 13587 13450
spec 13558 17 2019
mp 13588 13589 2019
intro 13590
mp 13560 13586 13591
subst 13545 13546 13451 13555 13592
subst 13537 132 1 13538 13593
mp 13487 2019 13594
intro 13595
mp 13482 13530 13596
intro 13597
dne 13598
subst 13449 13451 13455 13481 13599
intro 13600
gen 13601
mp 13441 13444 13602
intro 13603
mp 13431 2019 13604
intro 13605
gen 13606
mp 13332 2019 13607
intro 13608
dne 13609
mp 13415 2019 13610
intro 13611
gen 13612
mp 13335 13400 13613
intro 13614
dne 13615
mp 13328 2019 13616
intro 13617
gen 13618
mp 13272 13313 13619
intro 13620
dne 13621
intro 13622
intro 13623
gen 13624
mp 13286 13309 13625
mp 13275 13278 13626
intro 13627
intro 13628
gen 13629
gen 13630
mp 520 13268 13631
intro 13632
* 17 4532
+ 13634 5
* 117 13635
s 13636
= 13637 1
* 17 17
* 5 13639
* 1 13640
+ 1369 4207
+ 13641 13642
+ 51 13643
s 426
* 13645 4532
= 1 13646
= 13646 1
+ 51 4207
+ 51 1369
* 13649 13650
+ 51 5254
* 13652 4567
= 13653 1
+ 13641 4207
+ 13650 13655
* 5 12371
+ 13657 5254
+ 4567 13658
= 13659 1
+ 1369 13655
+ 51 13661
+ 4566 13658
+ 51 13663
= 13664 309
+ 13657 1
+ 4566 13666
+ 4566 1
+ 13657 13668
= 13667 13669
+ 4571 8
+ 5 4572
= 13671 13672
all 13673
spec 34 1369 2019
spec 13674 13641 13675
spec 13670 4207 13676
refl 13662
law 13678
subst 13665 13661 13643 13677 13679
+ 4567 1
+ 51 13668
= 13681 13682
+ 4742 1
= 13684 13178
all 13685
spec 23 51 2019
spec 13686 1369 13687
spec 13683 13655 13688
subst 13660 13662 13644 13680 13689
* 51 13650
* 4207 13650
+ 13691 13692
* 51 4567
* 5254 4567
+ 13694 13695
= 13696 1
+ 13650 13692
+ 4567 13695
= 13699 13681
= 13695 1
+ 4207 13641
+ 5254 1
+ 1 5254
= 13703 13704
spec 15 4207 2019
spec 13705 13641 13706
* 4207 1369
+ 12672 13708
* 5254 51
* 5254 4566
+ 13710 13711
= 13712 1
+ 4207 13708
+ 5254 13711
= 13715 13703
= 13711 1
* 1 13639
* 5 13718
* 5 12370
* 17 13720
= 13721 1
* 64 13639
spec 12681 13639 12682
* 59 13639
* 69 12370
* 1 12370
= 13726 13727
= 70 1369
spec 66 5 2019
spec 13729 1 13730
refl 13725
law 13732
subst 13728 59 64 13731 13733
= 1 13726
spec 5833 1 5834
spec 84 13639 13736
subst 13735 13725 13719 13737 13733
subst 13722 13725 13723 13734 13738
subst 13722 13723 13641 13724 13739
* 17 1369
* 5 13741
* 117 4566
* 17 13743
= 13744 70
= 13743 1
* 1369 17
* 4566 1
* 5 331
= 13748 13749
spec 85 17 4232
spec 13750 17 13751
* 70 17
* 153 117
= 13754 1048
= 331 1048
spec 66 17 2019
spec 13756 1 13757
refl 13753
law 13759
subst 13755 70 1369 13758 13760
= 1 13754
spec 12611 1 12612
spec 5832 17 13763
subst 13762 13753 13741 13764 13760
subst 13746 13753 13747 13761 13765
subst 13746 13747 13718 13752 13766
refl 13742
law 13768
subst 13745 13741 13718 13767 13769
* 17 331
= 12699 13771
spec 5833 17 5834
spec 13772 1369 13773
subst 13717 13742 13719 13770 13774
subst 13717 13719 13641 13740 13775
refl 13714
law 13777
subst 13716 13708 13641 13776 13778
+ 1 13711
= 13712 13780
spec 53 4207 2019
refl 13709
law 13783
subst 13781 12672 4207 13782 13784
subst 13713 13714 13702 13779 13785
* 5254 309
+ 13710 12699
= 13787 13788
* 2306 8
+ 5817 12608
= 13790 13791
all 13792
spec 74 4207 2019
spec 13793 51 13794
spec 13789 1369 13795
subst 13701 13709 13702 13786 13796
subst 13701 13702 13655 13707 13797
refl 13698
law 13799
subst 13700 13692 13655 13798 13800
+ 1 13695
= 13696 13802
= 13694 1
* 51 51
* 51 1369
+ 13805 13806
* 51 4566
+ 13805 13808
= 13809 1
+ 51 13806
+ 51 13808
= 13812 309
spec 56 1369 2019
refl 13811
law 13815
subst 13813 13806 1369 13814 13816
+ 1 13808
= 13809 13818
spec 56 51 2019
refl 13807
law 13821
subst 13819 13805 51 13820 13822
subst 13810 13811 13650 13817 13823
* 51 309
+ 13805 55
= 13825 13826
spec 13147 51 13148
spec 13827 1369 13828
subst 13804 13807 13650 13824 13829
refl 13693
law 13831
subst 13803 13691 13650 13830 13832
subst 13697 13698 13656 13801 13833
* 13652 1
+ 55 12699
= 13835 13836
spec 4746 4207 4747
spec 13837 13650 13838
subst 13654 13693 13656 13834 13839
subst 13654 13656 13644 13690 13840
* 13649 479
* 13652 4532
= 13843 13835
= 4532 1
+ 1369 51
+ 1 4566
= 13668 13847
spec 15 1369 2019
spec 13848 51 13849
s 1369
= 1 4570
= 4570 1
+ 1369 0
s 13854
= 4592 198
add0 1369
law 13857
refl 13855
law 13859
subst 13856 13854 1369 13858 13860
addS 1369 0
law 13862
subst 13853 13855 13851 13861 13863
refl 13846
law 13865
subst 13852 13846 13851 13864 13866
= 4532 198
refl 479
law 13869
subst 13868 70 1369 13758 13870
subst 13845 13851 13846 13867 13871
subst 13845 13846 13650 13850 13872
refl 13842
law 13874
subst 13844 479 13650 13873 13875
* 1 4532
= 13646 13877
= 13645 1
+ 4207 51
spec 13705 51 13706
s 4207
+ 5254 51
= 1 13883
= 13883 1
+ 4207 0
s 13886
+ 5254 0
s 13888
= 13889 198
add0 4207
law 13891
refl 13887
law 13893
subst 13890 13886 4207 13892 13894
addS 4207 0
law 13896
subst 13885 13887 13882 13895 13897
refl 13880
law 13899
subst 13884 13880 13882 13898 13900
= 13645 198
spec 13756 5 13757
refl 484
law 13904
subst 13902 69 4207 13903 13905
subst 13879 13882 13880 13901 13906
subst 13879 13880 13649 13881 13907
refl 485
law 13909
subst 13878 484 13649 13908 13910
subst 13648 13842 13651 13876 13911
subst 13648 13651 13644 13841 13912
subst 13647 485 13644 13913 13910
+ 13643 51
+ 4566 5254
+ 13657 13916
+ 13917 51
= 13918 1
+ 51 13642
+ 13641 13920
+ 13657 309
+ 51 13666
= 13922 13923
* 17 12392
+ 13925 8
+ 13925 1
+ 5 13927
= 13926 13928
all 13929
spec 34 13641 2019
spec 13930 51 13931
spec 13924 13642 13932
+ 13642 51
+ 13641 13934
+ 13916 51
+ 13657 13936
= 13937 13666
= 13936 1
+ 1369 13649
+ 4566 309
= 13941 13682
spec 13674 51 13675
spec 13942 4207 13943
+ 1369 13880
+ 4566 13883
= 13946 13668
refl 13945
law 13948
subst 13947 13880 13649 13881 13949
+ 13916 1
+ 4566 13703
= 13951 13952
+ 4571 5
+ 13954 1
= 13955 13671
all 13956
spec 23 1369 2019
spec 13957 4207 13958
spec 13953 51 13959
subst 13939 13945 13940 13950 13960
subst 13939 13940 13920 13944 13961
refl 13935
law 13963
subst 13938 13934 13920 13962 13964
+ 13917 1
+ 13657 13951
= 13966 13967
+ 13925 5
+ 13969 1
= 13970 13926
all 13971
spec 23 13641 2019
spec 13972 13642 13973
spec 13968 51 13974
subst 13919 13935 13921 13965 13975
subst 13919 13921 13644 13933 13976
s 13643
= 1 13918
+ 13643 0
s 13980
+ 13917 0
s 13982
= 13983 198
add0 13643
law 13985
refl 13981
law 13987
subst 13984 13980 13643 13986 13988
addS 13643 0
law 13990
subst 13919 13981 13978 13989 13991
refl 13915
law 13993
subst 13979 13915 13978 13992 13994
= 13637 198
= 13636 1
* 1 4207
+ 13998 5
+ 1 13999
* 17 14000
* 5 5254
+ 14002 17
+ 5 14003
* 117 14004
= 14005 1
* 17 13999
+ 70 14007
* 117 14003
+ 153 14009
= 14010 1
+ 1369 14007
+ 4566 14009
= 14013 13668
= 14009 1
* 17 13998
+ 14016 69
* 117 14002
+ 14018 426
= 14019 1
+ 13641 69
+ 13657 426
= 14022 13666
refl 14021
law 14024
subst 14023 69 4207 13903 14025
+ 1 426
= 14019 14027
= 14018 1
* 17 4207
* 1 14030
* 5 13044
= 14032 59
= 13044 1
* 4207 17
spec 13772 17 13773
* 69 17
= 13050 1048
refl 14037
law 14039
subst 14038 69 4207 13903 14040
= 1 13050
* 117 70
= 1225 14043
spec 12611 5 12612
spec 14044 17 14045
subst 14042 14037 14030 14046 14040
subst 14034 14037 14035 14041 14047
subst 14034 14035 13640 14036 14048
refl 14031
law 14050
subst 14033 14030 13640 14049 14051
* 1369 4207
spec 13750 4207 13751
* 70 4207
* 153 5254
= 14056 12369
refl 14055
law 14058
subst 14057 70 1369 13758 14059
= 1 14056
spec 5832 4207 13763
subst 14061 14055 14016 14062 14059
subst 14029 14055 14053 14060 14063
subst 14029 14053 14031 14054 14064
subst 14029 14031 13641 14052 14065
refl 14017
law 14067
subst 14028 14016 13641 14066 14068
subst 14020 14021 13655 14026 14069
+ 14002 1
* 117 14071
+ 14018 331
= 14072 14073
spec 12581 13998 12582
spec 14074 5 14075
subst 14015 14017 13655 14070 14076
refl 14012
law 14078
subst 14014 14007 13655 14077 14079
+ 1 14009
= 14010 14081
refl 14008
law 14083
subst 14082 70 1369 13758 14084
subst 14011 14012 13661 14080 14085
spec 12581 1 12582
spec 11787 13999 14087
subst 14006 14008 13661 14086 14088
subst 14006 13661 13643 13677 14089
= 13636 331
= 13635 1
+ 13999 1
+ 14003 5
= 14094 1
+ 13998 13
+ 14002 8
+ 5 14071
= 14097 14098
* 17 2306
+ 14100 8
+ 14100 1
+ 5 14102
= 14101 14103
all 14104
spec 34 13998 2019
spec 14105 1 14106
spec 14099 5 14107
+ 13998 8
+ 14002 18
= 14110 14071
refl 14109
law 14112
subst 14111 8 13 11969 14113
+ 14003 1
+ 14002 25
= 14115 14116
+ 14100 5
+ 14118 1
= 14119 14101
all 14120
spec 23 13998 2019
spec 14121 5 14122
spec 14117 1 14123
subst 14095 14109 14096 14114 14124
subst 14095 14096 14000 14108 14125
= 13635 13
= 13634 1
* 5 13650
* 17 4567
= 14130 1
+ 5 13998
spec 11107 13998 11108
* 5 1369
+ 11771 14134
* 17 4566
+ 11774 14136
= 14137 1
+ 5 14134
+ 17 14136
= 14140 25
= 14136 1
* 64 17
spec 12681 17 12682
* 59 17
* 69 117
= 14146 1048
refl 14145
law 14148
subst 14147 59 64 13731 14149
= 1 14146
spec 84 17 13736
subst 14151 14145 14134 14152 14149
subst 14142 14145 14143 14150 14153
subst 14142 14143 13998 14144 14154
refl 14139
law 14156
subst 14141 14134 13998 14155 14157
+ 1 14136
= 14137 14159
refl 14135
law 14161
subst 14160 11771 5 6446 14162
subst 14138 14139 14132 14158 14163
spec 11803 1369 11804
subst 14131 14135 14132 14164 14165
subst 14131 14132 13999 14133 14166
= 13634 70
refl 480
law 14169
subst 14168 479 13650 13873 14170
subst 14128 14129 13999 14167 14171
refl 481
law 14173
subst 14127 480 13999 14172 14174
subst 14092 14093 14000 14126 14175
refl 482
law 14177
subst 14091 481 14000 14176 14178
subst 13997 14001 13643 14090 14179
refl 483
law 14181
subst 13996 482 13643 14180 14182
subst 13638 13978 13915 13995 14183
subst 13638 13915 13644 13977 14184
subst 13638 13644 485 13914 14185
gen 14186
gen 14187
gen 14188
mp 489 13633 14189
intro 14190
* 8405 5
* 9023 1
s 14193
= 14192 14194
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
= 58 272
imp 14202 89
all 14203
spec 9820 198 2019
spec 313 1 2019
mp 313 14205 14206
= 118 132
imp 14208 89
all 14209
imp 14210 89
imp 712 191
imp 9675 14212
spec 3598 17 3599
spec 14213 117 14214
+ 198 5
= 14216 17
spec 498 5 2019
+ 6 17
= 14219 1
+ 51 13
+ 173 5
= 1 14222
= 14222 1
+ 6708 5
= 14225 1
+ 51 18
= 14227 309
refl 13178
law 14229
subst 14228 8 13 11969 14230
+ 6708 1
+ 51 25
= 14232 14233
spec 13686 5 13687
spec 14234 1 14235
subst 14226 13178 14221 14231 14236
= 14222 13
= 173 1
spec 11107 51 11108
= 1 6735
= 6735 1
= 6742 198
add0 5
law 14244
refl 3776
law 14246
subst 14243 3775 5 14245 14247
addS 5 0
law 14249
subst 14242 3776 6 14248 14250
refl 3770
law 14252
subst 14241 3770 6 14251 14253
subst 14239 3770 4742 14240 14254
refl 7
law 14256
subst 14238 6 4742 14255 14257
subst 14224 13684 14221 14237 14258
subst 14223 7 14221 14259 14257
+ 309 5
spec 13686 1 13687
spec 13685 5 14262
= 14219 42
refl 14216
law 14265
subst 14264 198 309 3796 14266
subst 14220 14261 14221 14263 14267
subst 14220 14221 7 14260 14268
subst 14220 7 17 2019 14269
mp 14217 14218 14270
intro 14271
mp 500 14215 14272
mp 14211 14273 2019
mp 4462 14207 14274
* 9966 5
s 13556
= 14276 14277
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
* 8405 1
* 8404 8404
* 8404 14286
s 14287
= 14285 14288
imp 14289 89
all 14290
= 309 8404
imp 14292 89
all 14293
imp 14294 89
spec 424 457 2019
= 309 645
imp 14297 89
all 14298
imp 14299 89
imp 322 14300
imp 11295 14301
spec 329 173 2019
spec 14302 272 14303
mp 11291 14304 11326
mp 2338 14305 2019
mp 14295 14296 14306
* 640 767
s 14308
* 14309 5
s 13541
= 14310 14311
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
* 638 9965
* 4492 14319
+ 14320 5
* 9966 14321
= 14322 14277
imp 14323 89
all 14324
imp 14325 89
* 376 8404
* 3072 14327
+ 14328 1
spec 14316 14329 2019
* 8405 14329
* 9023 14328
s 14332
= 14331 14333
spec 14324 14328 2019
= 14322 1
* 8405 14328
+ 14337 14285
* 9966 14320
+ 14339 14276
= 14340 1
+ 14337 14288
* 9965 9965
* 9965 14343
s 14344
+ 14339 14345
= 14346 1
* 590 14328
s 14348
+ 14337 14349
* 8961 14320
s 14351
+ 14339 14352
= 14353 1
+ 8405 590
* 14355 14328
s 14356
+ 9966 8961
* 14358 14320
s 14359
* 1 14320
s 14361
= 14360 14362
= 1 9052
= 9052 1
+ 376 173
* 14366 589
s 14367
+ 638 376
* 14369 596
s 14370
= 14371 1
+ 8404 590
s 14373
= 1 14358
+ 9966 1
+ 9965 1
s 14377
= 14376 14378
spec 11 8404 2019
spec 14379 590 14380
refl 14355
law 14382
subst 14375 14355 14374 14381 14383
= 14371 198
* 14369 1
+ 648 381
= 14386 14387
+ 640 5
* 14389 1
+ 10564 59
= 14390 14391
all 14392
spec 80 376 2019
spec 14393 173 14394
spec 14388 589 14395
refl 14368
law 14397
subst 14385 14367 14373 14396 14398
subst 14372 14374 14355 14384 14399
s 4222
= 9052 14401
+ 376 17
s 14403
= 1 14369
addS 376 17
law 14406
refl 14366
law 14408
subst 14405 14366 14404 14407 14409
= 640 198
+ 638 117
= 1 14412
refl 14403
law 14414
subst 14413 14403 132 2019 14415
refl 638
law 14417
subst 14411 132 14403 14416 14418
subst 11940 14404 14366 14410 14419
refl 9023
law 14421
subst 14402 638 14366 14420 14422
subst 14365 14368 14355 14400 14423
subst 14364 9023 14355 14424 14422
refl 14357
law 14426
subst 14363 14355 9023 14425 14427
+ 14337 14348
s 14429
+ 14339 14351
s 14431
= 14432 198
= 1 14359
* 14358 1
* 9966 1
* 8961 1
+ 14436 14437
= 14435 14438
+ 14309 5
* 14440 1
* 14309 1
+ 14442 59
= 14441 14443
all 14444
spec 80 8405 2019
spec 14445 590 14446
spec 14439 14328 14447
refl 14356
law 14449
subst 14434 14356 14429 14448 14450
refl 14430
law 14452
subst 14433 14429 14356 14451 14453
addS 14337 14348
law 14455
subst 14354 14430 14357 14454 14456
subst 14354 14357 14333 14428 14457
+ 14339 198
= 14346 14459
= 1 14351
= 14351 1
* 173 3072
* 589 14327
* 14463 14464
* 596 14319
* 1 14466
= 14467 14344
* 376 4492
= 1 14469
= 14469 1
* 173 5
* 376 14472
* 376 17
* 638 14474
= 14475 648
refl 14473
law 14477
subst 14476 14472 589 2019 14478
+ 14002 4566
+ 4207 14480
+ 5 14481
= 1 14475
= 14475 1
+ 5 4207
* 4718 14485
* 4720 12373
= 14487 1
+ 14485 14480
+ 12373 1
+ 17 13703
= 14490 14491
spec 11678 4207 11679
spec 14492 14480 14493
* 51 14485
* 117 14485
+ 14495 14496
* 51 12373
* 132 12373
+ 14498 14499
= 14500 1
+ 14485 14496
+ 12373 14499
= 14503 14490
= 14499 1
+ 4566 14002
spec 4574 14002 4575
* 117 4207
+ 153 14508
* 132 5254
+ 151 14510
= 14511 1
+ 4566 14508
+ 4571 14510
= 14514 4572
= 14510 1
* 5 426
* 17 2037
= 14518 70
refl 14517
law 14520
subst 14519 426 5254 12751 14521
* 4566 17
spec 5829 17 5835
* 153 17
* 151 117
= 14526 1048
refl 14525
law 14528
subst 14527 153 4566 4581 14529
= 1 14526
spec 5844 17 5850
subst 14531 14525 14508 14532 14529
subst 14516 14525 14523 14530 14533
subst 14516 14523 14517 14524 14534
subst 14516 14517 14002 14522 14535
refl 14513
law 14537
subst 14515 14508 14002 14536 14538
+ 1 14510
= 14511 14540
refl 14509
law 14542
subst 14541 153 4566 4581 14543
subst 14512 14513 14506 14539 14544
* 132 25
+ 151 1418
= 14546 14547
* 272 8
+ 3839 1273
= 14549 14550
all 14551
spec 74 117 2019
spec 14552 5 14553
spec 14548 4207 14554
subst 14505 14509 14506 14545 14555
subst 14505 14506 14480 14507 14556
refl 14502
law 14558
subst 14504 14496 14480 14557 14559
+ 1 14499
= 14500 14561
= 14498 1
* 51 4207
+ 238 14564
+ 3744 13123
= 14566 1
+ 5 14564
+ 17 13123
= 14569 25
spec 56 4207 2019
refl 14568
law 14572
subst 14570 14564 4207 14571 14573
+ 1 13123
= 14566 14575
refl 14565
law 14577
subst 14576 238 5 4734 14578
subst 14567 14568 14485 14574 14579
spec 13143 4207 13149
subst 14563 14565 14485 14580 14581
refl 14497
law 14583
subst 14562 14495 14485 14582 14584
subst 14501 14502 14489 14560 14585
spec 4741 14485 4748
subst 14488 14497 14489 14586 14587
subst 14488 14489 14482 14494 14588
* 4718 14472
* 4720 14474
= 14591 4739
= 14474 1
* 6708 5
* 4718 17
= 14595 1
+ 238 69
+ 3744 426
= 14598 1
+ 5 69
+ 17 426
= 14601 25
refl 14600
law 14603
subst 14602 69 4207 13903 14604
= 14598 14027
refl 14597
law 14607
subst 14606 238 5 4734 14608
subst 14599 14600 14485 14605 14609
= 13223 13226
spec 4746 17 4747
spec 14611 5 14612
subst 14596 14597 14485 14610 14613
= 14474 1369
refl 14472
law 14616
subst 14615 173 6708 6753 14617
subst 14593 14594 14485 14614 14618
refl 14590
law 14620
subst 14592 14472 14485 14619 14621
* 1 14474
= 14475 14623
subst 14624 376 4718 4777 14478
subst 14484 14590 14486 14622 14625
subst 14484 14486 14482 14589 14626
subst 14483 14473 14482 14627 14478
* 6708 4715
+ 17 4571
* 4718 14630
= 14631 1
+ 4207 14002
+ 4715 14633
+ 5254 14100
+ 14630 14635
= 14636 1
+ 4566 14633
+ 5 14638
+ 4571 14635
+ 17 14640
= 14641 25
= 14640 1
+ 4207 14506
+ 4571 14100
+ 5254 14645
= 14646 13703
refl 14644
law 14648
subst 14647 14506 14480 14507 14649
+ 4571 13703
+ 5254 4572
= 14651 14652
+ 874 8
+ 874 1
+ 5 14655
= 14654 14656
all 14657
spec 34 4566 2019
spec 14658 4207 14659
spec 14653 14002 14660
subst 14643 14644 14481 14650 14661
refl 14639
law 14663
subst 14642 14638 14481 14662 14664
+ 14630 1
+ 17 4572
= 14666 14667
spec 11678 4566 11679
spec 14668 14633 14669
subst 14637 14639 14482 14665 14670
* 51 4715
* 17 4715
+ 14672 14673
* 51 14630
* 117 14630
+ 14675 14676
= 14677 1
+ 4715 14673
+ 14630 14676
= 14680 14666
= 14676 1
+ 69 14136
* 117 4571
+ 426 14684
= 14685 1
+ 4207 14136
+ 5254 14684
= 14688 13703
= 14684 1
* 4207 117
spec 13772 117 13773
* 426 132
= 14693 4578
refl 14146
law 14695
subst 14694 69 4207 13903 14696
= 1 14693
spec 14044 117 14045
subst 14698 14146 14136 14699 14696
subst 14690 14146 14691 14697 14700
subst 14690 14691 14002 14692 14701
refl 14687
law 14703
subst 14689 14136 14002 14702 14704
+ 1 14684
= 14685 14706
refl 14683
law 14708
subst 14707 69 4207 13903 14709
subst 14686 14687 14633 14705 14710
* 117 25
+ 426 331
= 14712 14713
spec 12581 5 12582
spec 14714 4566 14715
subst 14682 14683 14633 14711 14716
refl 14679
law 14718
subst 14681 14673 14633 14717 14719
+ 1 14676
= 14677 14721
= 14675 1
+ 238 13808
* 51 4571
+ 3744 14725
= 14726 1
+ 5 13808
+ 17 14725
= 14729 25
spec 56 4566 2019
refl 14728
law 14732
subst 14730 13808 4566 14731 14733
+ 1 14725
= 14726 14735
refl 14724
law 14737
subst 14736 238 5 4734 14738
subst 14727 14728 4715 14734 14739
spec 13143 4566 13149
subst 14723 14724 4715 14740 14741
refl 14674
law 14743
subst 14722 14672 4715 14742 14744
subst 14678 14679 14634 14720 14745
spec 14611 4715 14612
subst 14632 14674 14634 14746 14747
subst 14632 14634 14482 14671 14748
* 6708 3072
* 4718 4492
= 14751 13223
refl 14750
law 14753
subst 14752 3072 4715 4781 14754
* 1 4492
= 14469 14756
refl 14463
law 14758
subst 14757 173 6708 6753 14759
subst 14471 14750 14629 14755 14760
subst 14471 14629 14482 14749 14761
subst 14471 14482 14473 14628 14762
subst 14471 14473 8404 14479 14763
subst 14470 14463 8404 14764 14759
* 9965 1
= 14766 14344
= 1 14466
= 14466 1
* 589 376
* 14770 8404
* 596 638
* 14772 9965
* 1 9965
= 14773 14774
spec 4223 376 4224
refl 14771
law 14777
subst 14775 14770 8404 14776 14778
= 1 14773
* 14772 1
* 596 648
= 14781 14782
spec 4251 376 4252
spec 14783 8404 14784
subst 14780 14771 14464 14785 14778
subst 14769 14771 14286 14779 14786
refl 14464
law 14788
subst 14768 14464 14286 14787 14789
refl 14287
law 14791
subst 14767 14286 14464 14790 14792
subst 14468 8404 14463 14765 14793
* 4492 1
* 8961 14795
* 14469 2101
= 14796 14797
* 9007 59
* 645 2230
= 14799 14800
all 14801
* 7338 59
* 1021 70
= 14803 14804
all 14805
all 14806
spec 432 173 2019
spec 14807 589 14808
spec 14802 3072 14809
spec 14798 14327 14810
subst 14462 14465 14287 14794 14811
refl 14348
law 14813
subst 14461 14348 14287 14812 14814
refl 14342
law 14816
subst 14460 14287 14348 14815 14817
subst 14347 14350 14333 14458 14818
+ 14339 1
= 14340 14820
refl 14338
law 14822
subst 14821 14285 14288 2019 14823
subst 14341 14342 14333 14819 14824
+ 14320 1
* 9966 14826
+ 14339 14436
= 14827 14828
* 14309 8
+ 14310 14442
= 14830 14831
all 14832
spec 74 8405 2019
spec 14833 14328 14834
spec 14829 1 14835
subst 14336 14338 14333 14825 14836
mp 14334 14335 14837
intro 14838
mp 14326 14330 14839
intro 14840
mp 14318 2019 14841
intro 14842
gen 14843
mp 14291 14307 14844
intro 14845
dne 14846
mp 14284 2019 14847
intro 14848
gen 14849
mp 14204 14275 14850
intro 14851
dne 14852
mp 14201 2019 14853
intro 14854
gen 14855
mp 455 2019 14856
intro 14857
dne 14858
intro 14859
intro 14860
intro 14861
intro 14862
gen 14863
gen 14864
gen 14865
gen 14866
mp 478 14191 14867
intro 14868
* 2037 69
= 14870 1
* 117 83
* 117 69
* 132 14873
= 14874 1
* 117 12680
* 151 153
= 1 14877
spec 5844 70 5850
refl 428
law 14880
subst 14878 428 14876 14879 14881
= 14874 1418
= 14873 1
* 17 153
= 1 14885
= 14885 1
= 14885 70
refl 12680
law 14889
subst 14888 70 1369 13758 14890
subst 14887 14134 13998 14155 14891
subst 14886 12680 13998 14892 14890
* 17 64
= 14508 1
* 1 69
= 14517 59
refl 14896
law 14898
subst 14897 69 4207 13903 14899
* 1369 5
spec 13750 5 13751
* 70 5
= 14525 1369
refl 14903
law 14905
subst 14904 70 1369 13758 14906
= 1 14525
spec 5832 5 13763
subst 14908 14903 14894 14909 14906
subst 14895 14903 14901 14907 14910
subst 14895 14901 14896 14902 14911
subst 14895 14896 13998 14900 14912
= 14873 331
refl 83
law 14915
subst 14914 59 64 13731 14916
subst 14884 14894 13998 14913 14917
subst 14884 13998 12680 14893 14918
refl 14872
law 14920
subst 14883 83 12680 14919 14921
subst 14875 14876 428 14882 14922
spec 13059 59 13060
subst 14871 14872 428 14923 14924
gen 14925
gen 14926
gen 14927
gen 14928
mp 433 14869 14929
intro 14930
spec 415 1 2019
mp 322 14932 2019
* 173 1
* 17 13639
s 14935
= 14934 14936
imp 14937 89
all 14938
imp 14939 89
s 59
* 6 14941
= 14942 419
spec 14938 14941 2019
s 64
* 198 14945
* 1 1
* 1 14947
s 14948
= 14946 14949
subst 1742 5 198 2019 2468
* 6 5
s 14952
* 8640 14953
= 14954 1
+ 14947 14948
+ 14947 14956
+ 14947 14957
+ 1 14958
+ 1 14959
+ 1 14960
+ 51 14961
+ 51 14962
* 198 198
* 198 14964
s 14965
* 6 6
* 6 14967
s 14968
= 1 14969
= 14969 1
+ 14962 51
+ 417 418
+ 417 14973
+ 417 14974
+ 5 14975
+ 5 14976
+ 5 14977
+ 51 14978
+ 14979 51
= 14980 1
+ 14961 51
+ 51 14982
+ 14978 51
+ 51 14984
= 14985 309
= 14984 1
+ 51 14960
+ 1 14988
spec 13179 14960 13181
+ 14960 51
+ 1 14991
+ 14977 51
+ 5 14993
= 14994 8
= 14993 1
+ 51 14959
+ 1 14997
spec 13179 14959 13181
+ 14959 51
+ 1 15000
+ 14976 51
+ 5 15002
= 15003 8
= 15002 1
+ 51 14958
+ 1 15006
spec 13179 14958 13181
+ 14958 51
+ 1 15009
+ 14975 51
+ 5 15011
= 15012 8
= 15011 1
+ 51 14957
+ 14947 15015
+ 417 309
+ 417 1
+ 51 15018
= 15017 15019
+ 13639 8
+ 13639 1
+ 5 15022
= 15021 15023
all 15024
spec 34 14947 2019
spec 15025 51 15026
spec 15020 14957 15027
+ 14957 51
+ 14947 15029
+ 14974 51
+ 417 15031
= 15032 15018
= 15031 1
+ 51 14956
+ 14947 15035
spec 15020 14956 15027
+ 14956 51
+ 14947 15038
+ 14973 51
+ 417 15040
= 15041 15018
= 15040 1
+ 51 14948
+ 14947 15044
spec 15020 14948 15027
+ 14948 51
+ 14947 15047
+ 418 51
+ 417 15049
= 15050 15018
+ 418 1
+ 1 418
= 15052 15053
spec 15 14948 2019
spec 15054 51 15055
refl 15048
law 15057
subst 15051 15047 15044 15056 15058
+ 14973 1
+ 417 15052
= 15060 15061
+ 13639 5
+ 15063 1
= 15064 15021
all 15065
spec 23 14947 2019
spec 15066 14948 15067
spec 15062 51 15068
subst 15043 15048 15045 15059 15069
subst 15043 15045 15035 15046 15070
refl 15039
law 15072
subst 15042 15038 15035 15071 15073
+ 14974 1
+ 417 15060
= 15075 15076
spec 15066 14956 15067
spec 15077 51 15078
subst 15034 15039 15036 15074 15079
subst 15034 15036 15015 15037 15080
refl 15030
law 15082
subst 15033 15029 15015 15081 15083
+ 14975 1
+ 417 15075
= 15085 15086
spec 15066 14957 15067
spec 15087 51 15088
subst 15014 15030 15016 15084 15089
subst 15014 15016 15006 15028 15090
refl 15010
law 15092
subst 15013 15009 15006 15091 15093
+ 14976 1
+ 5 15085
= 15095 15096
spec 22 14958 11720
spec 15097 51 15098
subst 15005 15010 15007 15094 15099
subst 15005 15007 14997 15008 15100
refl 15001
law 15102
subst 15004 15000 14997 15101 15103
+ 14977 1
+ 5 15095
= 15105 15106
spec 22 14959 11720
spec 15107 51 15108
subst 14996 15001 14998 15104 15109
subst 14996 14998 14988 14999 15110
refl 14992
law 15112
subst 14995 14991 14988 15111 15113
+ 14978 1
+ 5 15105
= 15115 15116
spec 22 14960 11720
spec 15117 51 15118
subst 14987 14992 14989 15114 15119
subst 14987 14989 14962 14990 15120
refl 14983
law 15122
subst 14986 14982 14962 15121 15123
+ 14979 1
+ 51 15115
= 15125 15126
spec 13686 14961 13687
spec 15127 51 15128
subst 14981 14983 14963 15124 15129
s 14962
= 1 14980
+ 14962 0
s 15133
+ 14979 0
s 15135
= 15136 198
add0 14962
law 15138
refl 15134
law 15140
subst 15137 15133 14962 15139 15141
addS 14962 0
law 15143
subst 14981 15134 15131 15142 15144
refl 14972
law 15146
subst 15132 14972 15131 15145 15147
= 14969 198
= 14968 1
+ 1 14947
+ 1 15151
+ 51 15152
* 309 15153
+ 5 417
+ 5 15155
+ 51 15156
* 4742 15157
= 15158 1
+ 1 14957
+ 15153 15160
+ 5 14974
+ 15157 15162
= 15163 1
+ 15152 15160
+ 51 15165
+ 15156 15162
+ 51 15167
= 15168 309
= 15167 1
+ 15151 15160
+ 1 15171
+ 15155 15162
+ 5 15173
= 15174 8
= 15173 1
+ 14947 15160
+ 1 15177
+ 417 15162
+ 5 15179
= 15180 8
+ 417 8
+ 5 15018
= 15182 15183
spec 15025 1 15026
spec 15184 14957 15185
refl 15178
law 15187
subst 15181 15177 14959 15186 15188
+ 15155 1
= 15190 15183
spec 22 14947 11720
spec 15191 15160 15192
subst 15176 15178 14960 15189 15193
refl 15172
law 15195
subst 15175 15171 14960 15194 15196
+ 15156 1
+ 5 15190
= 15198 15199
spec 22 15151 11720
spec 15200 15160 15201
subst 15170 15172 14961 15197 15202
refl 15166
law 15204
subst 15169 15165 14961 15203 15205
+ 15157 1
+ 51 15198
= 15207 15208
spec 13686 15152 13687
spec 15209 15160 15210
subst 15164 15166 14962 15206 15211
* 51 15153
* 1 15153
+ 15213 15214
* 51 15157
* 5 15157
+ 15216 15217
= 15218 1
+ 15153 15214
+ 15157 15217
= 15221 15207
= 15217 1
* 1 15152
+ 52 15224
* 5 15156
+ 11771 15226
= 15227 1
+ 1 15224
+ 5 15226
= 15230 8
= 15226 1
* 1 15151
+ 14947 15233
* 5 15155
+ 417 15235
= 15236 15018
* 5 8
+ 417 59
= 15238 15239
spec 73 1 11824
spec 15240 14947 15241
refl 15234
law 15243
subst 15237 15233 14956 15242 15244
spec 15240 15151 15241
subst 15232 15234 14957 15245 15246
refl 15229
law 15248
subst 15231 15224 14957 15247 15249
+ 1 15226
= 15227 15251
refl 15225
law 15253
subst 15252 52 1 11832 15254
subst 15228 15229 15160 15250 15255
spec 11839 15152 11840
subst 15223 15225 15160 15256 15257
refl 15220
law 15259
subst 15222 15214 15160 15258 15260
+ 1 15217
= 15218 15262
= 15216 1
* 51 15152
+ 13805 15265
* 51 15156
+ 13805 15267
= 15268 1
+ 51 15265
+ 51 15267
= 15271 309
= 15267 1
* 51 15151
+ 55 15274
* 51 15155
+ 238 15276
= 15277 1
+ 1 15274
+ 5 15276
= 15280 8
= 15276 1
* 51 14947
+ 55 15283
* 51 417
+ 238 15285
= 15286 1
+ 1 15283
+ 5 15285
= 15289 8
spec 56 14947 2019
refl 15288
law 15292
subst 15290 15283 14947 15291 15293
+ 1 15285
= 15286 15295
refl 15284
law 15297
subst 15296 55 1 3688 15298
subst 15287 15288 15151 15294 15299
spec 13147 1 13148
spec 13146 14947 15301
subst 15282 15284 15151 15300 15302
refl 15279
law 15304
subst 15281 15274 15151 15303 15305
+ 1 15276
= 15277 15307
refl 15275
law 15309
subst 15308 55 1 3688 15310
subst 15278 15279 15152 15306 15311
spec 13146 15151 15301
subst 15273 15275 15152 15312 15313
refl 15270
law 15315
subst 15272 15265 15152 15314 15316
+ 1 15267
= 15268 15318
refl 15266
law 15320
subst 15319 13805 51 13820 15321
subst 15269 15270 15153 15317 15322
spec 13827 15152 13828
subst 15264 15266 15153 15323 15324
refl 15215
law 15326
subst 15263 15213 15153 15325 15327
subst 15219 15220 15161 15261 15328
spec 4746 1 4747
spec 4745 15153 15330
subst 15159 15215 15161 15329 15331
subst 15159 15161 14962 15212 15332
* 309 14964
* 4742 14967
= 15335 4743
= 14967 1
* 309 309
* 4742 4742
= 15339 1
+ 309 15151
spec 13685 15151 14262
* 1 309
+ 13825 15343
* 51 4742
* 5 4742
+ 15345 15346
= 15347 1
+ 309 15343
+ 4742 15346
= 15350 13684
= 15346 1
+ 52 14947
+ 11771 417
+ 1 417
= 15354 15355
refl 15353
law 15357
subst 15356 52 1 11832 15358
spec 11839 1 11840
subst 15352 15353 15151 15359 15360
refl 15349
law 15362
subst 15351 15343 15151 15361 15363
+ 1 15346
= 15347 15365
= 15345 1
+ 13805 238
= 15368 1
+ 51 55
+ 51 238
= 15371 309
refl 15370
law 15373
subst 15372 55 1 3688 15374
+ 1 238
= 15368 15376
refl 13826
law 15378
subst 15377 13805 51 13820 15379
subst 15369 15370 309 15375 15380
spec 13827 1 13828
subst 15367 13826 309 15381 15382
refl 15344
law 15384
subst 15366 13825 309 15383 15385
subst 15348 15349 15341 15364 15386
spec 4745 309 15330
subst 15340 15344 15341 15387 15388
subst 15340 15341 15153 15342 15389
* 309 198
* 4742 6
= 15392 4743
refl 15391
law 15394
subst 15393 198 309 3796 15395
* 1 6
= 14967 15397
refl 14964
law 15399
subst 15398 198 309 3796 15400
subst 15337 15391 15338 15396 15401
subst 15337 15338 15153 15390 15402
refl 15334
law 15404
subst 15336 14964 15153 15403 15405
* 1 14967
= 14968 15407
refl 14965
law 15409
subst 15408 198 309 3796 15410
subst 15150 15334 15154 15406 15411
subst 15150 15154 14962 15333 15412
refl 14966
law 15414
subst 15149 14965 14962 15413 15415
subst 14971 15131 14972 15148 15416
subst 14971 14972 14963 15130 15417
subst 14970 14966 14963 15418 15415
+ 51 309
+ 51 15151
* 15420 15421
+ 51 4742
+ 51 15155
* 15423 15424
= 15425 1
+ 1 15160
+ 51 15427
+ 15421 15428
+ 5 15162
+ 51 15430
+ 15424 15431
= 15432 1
+ 15151 15428
+ 51 15434
+ 15155 15431
+ 51 15436
= 15437 309
= 15436 1
+ 14947 15428
+ 1 15440
+ 417 15431
+ 5 15442
= 15443 8
= 15442 1
+ 14947 15427
+ 51 15446
+ 417 15430
+ 51 15448
= 15449 309
= 15448 1
spec 15184 15160 15185
subst 15451 15178 14960 15189 15452
refl 15447
law 15454
subst 15450 15446 14960 15453 15455
spec 15020 15427 15027
subst 15445 15447 14988 15456 15457
refl 15441
law 15459
subst 15444 15440 14988 15458 15460
spec 15191 15428 15192
subst 15439 15441 14989 15461 15462
subst 15439 14989 14962 14990 15463
refl 15435
law 15465
subst 15438 15434 14962 15464 15466
+ 15424 1
+ 51 15190
= 15468 15469
spec 13686 15151 13687
spec 15470 15428 15471
subst 15433 15435 14963 15467 15472
* 51 15421
* 309 15421
+ 15474 15475
* 51 15424
* 4742 15424
+ 15477 15478
= 15479 1
+ 15421 15475
+ 15424 15478
= 15482 15468
= 15478 1
+ 1 14956
+ 15421 15485
+ 5 14973
+ 15424 15487
= 15488 1
+ 15151 15485
+ 51 15490
+ 15155 15487
+ 51 15492
= 15493 309
= 15492 1
+ 14947 15485
+ 1 15496
+ 417 15487
+ 5 15498
= 15499 8
spec 15184 14956 15185
refl 15497
law 15502
subst 15500 15496 15160 15501 15503
spec 15191 15485 15192
subst 15495 15497 15427 15504 15505
refl 15491
law 15507
subst 15494 15490 15427 15506 15508
spec 15470 15485 15471
subst 15489 15491 15428 15509 15510
* 1 15421
+ 15474 15512
* 5 15424
+ 15477 15514
= 15515 1
+ 15421 15512
+ 15424 15514
= 15518 15468
= 15514 1
+ 52 15233
+ 11771 15235
= 15522 1
+ 1 15233
+ 5 15235
= 15525 8
refl 15524
law 15527
subst 15526 15233 14956 15242 15528
+ 1 15235
= 15522 15530
refl 15521
law 15532
subst 15531 52 1 11832 15533
subst 15523 15524 15485 15529 15534
spec 11839 15151 11840
subst 15520 15521 15485 15535 15536
refl 15517
law 15538
subst 15519 15512 15485 15537 15539
+ 1 15514
= 15515 15541
= 15477 1
+ 13805 15274
+ 13805 15276
= 15545 1
+ 51 15274
+ 51 15276
= 15548 309
refl 15547
law 15550
subst 15549 15274 15151 15303 15551
= 15545 15307
refl 15544
law 15554
subst 15553 13805 51 13820 15555
subst 15546 15547 15421 15552 15556
spec 13827 15151 13828
subst 15543 15544 15421 15557 15558
refl 15513
law 15560
subst 15542 15474 15421 15559 15561
subst 15516 15517 15486 15540 15562
spec 4745 15421 15330
subst 15484 15513 15486 15563 15564
subst 15484 15486 15428 15511 15565
refl 15481
law 15567
subst 15483 15475 15428 15566 15568
+ 1 15478
= 15479 15570
refl 15476
law 15572
subst 15571 15474 15421 15559 15573
subst 15480 15481 15429 15569 15574
* 15423 1
+ 55 4743
= 15576 15577
spec 4746 309 4747
spec 15578 15421 15579
subst 15426 15476 15429 15575 15580
subst 15426 15429 14963 15473 15581
* 198 1
s 15583
* 15420 15584
* 15423 14953
= 15586 15576
= 14953 1
+ 15151 51
+ 15155 51
= 15590 1
+ 51 14947
+ 1 15592
spec 13179 14947 13181
+ 14947 51
+ 1 15595
+ 417 51
+ 5 15597
= 15598 8
= 15018 15355
spec 15 14947 2019
spec 15600 51 15601
refl 15596
law 15603
subst 15599 15595 15592 15602 15604
spec 15191 51 15192
subst 15591 15596 15593 15605 15606
subst 15591 15593 15421 15594 15607
s 15151
= 1 15590
+ 15151 0
s 15611
+ 15155 0
s 15613
= 15614 198
add0 15151
law 15616
refl 15612
law 15618
subst 15615 15611 15151 15617 15619
addS 15151 0
law 15621
subst 15591 15612 15609 15620 15622
refl 15589
law 15624
subst 15610 15589 15609 15623 15625
= 14953 198
= 14952 1
* 309 1
* 4742 5
= 15630 1
+ 55 14947
+ 238 417
= 15633 15355
refl 15632
law 15635
subst 15634 55 1 3688 15636
spec 4745 1 15330
subst 15631 15632 15151 15637 15638
= 14952 64
refl 15583
law 15641
subst 15640 198 309 3796 15642
subst 15628 15629 15151 15639 15643
refl 15584
law 15645
subst 15627 15583 15151 15644 15646
subst 15588 15609 15589 15626 15647
subst 15588 15589 15421 15608 15648
refl 15585
law 15650
subst 15587 15584 15421 15649 15651
* 1 14953
= 14954 15653
s 198
= 8640 1
+ 309 51
+ 4742 51
= 15658 1
+ 51 3767
+ 51 3770
= 15661 309
refl 15660
law 15663
subst 15662 3767 309 3769 15664
spec 13685 51 14262
subst 15659 15660 15420 15665 15666
s 309
= 1 15658
+ 309 0
s 15670
+ 4742 0
s 15672
= 15673 198
add0 309
law 15675
refl 15671
law 15677
subst 15674 15670 309 15676 15678
addS 309 0
law 15680
subst 15659 15671 15668 15679 15681
refl 15657
law 15683
subst 15669 15657 15668 15682 15684
= 8640 198
refl 15655
law 15687
subst 15686 198 309 3796 15688
subst 15656 15668 15657 15685 15689
subst 15656 15657 15420 15667 15690
* 15655 15584
refl 15692
law 15693
subst 15654 15655 15420 15691 15694
subst 14955 15585 15422 15652 15695
subst 14955 15422 14963 15582 15696
subst 14955 14963 14966 15419 15697
subst 14950 198 5 14951 15698
mp 14943 14944 15699
intro 15700
mp 14940 2019 15701
intro 15702
gen 15703
mp 201 14933 15704
intro 15705
dne 15706
intro 15707
gen 15708
mp 425 14931 15709
intro 15710
spec 203 1 2019
spec 2328 1 2329
mp 322 15713 2019
mp 2326 15714 3882
intro 15715
mp 197 15712 15716
intro 15717
gen 15718
mp 416 15711 15719
intro 15720
imp 403 89
all 15722
= 10358 17
imp 15724 89
all 15725
imp 15726 89
imp 15727 89
imp 693 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
* 198 5
spec 393 15734 2019
spec 15733 17 15735
imp 701 89
all 15737
imp 15738 89
spec 15737 1 2019
imp 10365 701
* 458 1
+ 15742 5
= 15743 589
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
imp 8129 15748
imp 15749 89
imp 15750 8138
all 15751
= 396 596
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
imp 262 15757
imp 15758 89
= 596 264
imp 15760 89
all 15761
imp 15762 89
imp 15763 89
imp 262 15764
imp 15765 89
imp 15759 15766
all 15767
all 15768
spec 407 117 2019
spec 15769 17 15770
spec 15752 5 15771
spec 15741 1 15772
mp 403 15773 2019
mp 271 15740 15774
intro 15775
mp 15739 2019 15776
intro 15777
gen 15778
mp 15723 15736 15779
intro 15780
dne 15781
gen 15782
gen 15783
gen 15784
mp 414 15721 15785
intro 15786
mp 402 2019 10504
intro 15788
dne 15789
mp 262 2019 15790
mp 400 2019 2019
intro 15792
intro 15793
mp 402 2019 15794
intro 15795
dne 15796
spec 541 1 2019
= 1 10517
subst 15799 396 132 2019 10527
subst 4269 396 264 10528 15800
mp 265 15798 15801
intro 15802
mp 543 2019 15803
intro 15804
gen 15805
mp 399 15797 15806
intro 15807
dne 15808
mp 268 15791 15809
intro 15810
intro 15811
gen 15812
gen 15813
gen 15814
gen 15815
mp 408 15787 15816
intro 15817
= 382 173
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 380 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 392 15828
all 15829
+ 14934 5
= 15831 0
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 3565 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
ind 392
+ 58 0
= 15843 0
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
imp 313 15848
imp 15849 89
spec 15839 0 2019
mp 313 2019 14206
* 198 0
+ 15853 0
= 15854 0
spec 15845 0 2019
* 6 0
+ 15857 0
= 15858 1
mul0 198
law 15860
add0 15853
law 15862
subst 15859 15853 0 15861 15863
mp 15855 15856 15864
intro 15865
mp 15847 15852 15866
intro 15867
mp 15850 15851 15868
intro 15869
mp 15841 15842 15870
+ 648 5
= 15872 376
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 13317 15877
imp 15878 89
imp 15879 89
all 15880
imp 15881 89
mp 386 2019 2019
intro 15883
intro 15884
mp 388 2019 15885
intro 15886
dne 15887
+ 10564 5
= 15889 638
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 13404 15894
imp 15895 89
imp 15896 89
all 15897
imp 15898 89
= 6 376
imp 15900 89
= 8343 638
imp 15902 89
all 15903
imp 15904 89
+ 648 173
= 15906 376
imp 15907 89
all 15908
imp 15909 89
imp 15910 89
imp 15905 15911
imp 15912 89
spec 15897 6 2019
imp 14239 89
= 8348 5
imp 15916 89
all 15917
imp 15918 89
imp 15915 15919
imp 3595 15920
spec 215 6 2019
spec 15921 376 15922
mp 9696 15923 2019
mp 15901 15924 2019
mp 15905 2019 15925
+ 381 6
= 15927 173
spec 15908 1 2019
+ 645 173
= 15930 1
s 382
s 10549
= 15933 198
refl 15932
law 15935
subst 15934 382 17 2019 15936
addS 381 5
law 15938
subst 15931 15932 173 15937 15939
mp 15928 15929 15940
intro 15941
mp 15910 15926 15942
intro 15943
mp 15913 15914 15944
intro 15945
mp 15899 2019 15946
intro 15947
+ 648 0
= 15949 376
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
imp 11295 15954
imp 15955 89
spec 15897 0 2019
spec 313 117 2019
mp 11295 2019 15958
* 376 198
+ 15960 0
= 15961 173
spec 15951 198 2019
+ 10989 0
= 15964 1
+ 381 376
= 10831 1
+ 64 1
+ 64 173
= 15968 15969
= 1 638
= 1 173
refl 6
law 15973
subst 15972 6 376 2019 15974
refl 376
law 15976
subst 15971 376 6 15975 15977
+ 58 6
refl 15979
law 15980
subst 15970 6 376 15978 15981
subst 15967 15927 173 15940 15982
mulS 376 1
law 15984
add0 15960
law 15986
subst 15965 15960 15966 15985 15987
subst 15965 15966 173 15983 15988
mp 15962 15963 15989
intro 15990
mp 15953 15959 15991
intro 15992
mp 15956 15957 15993
intro 15994
mp 15899 2019 15995
intro 15996
mp 15901 15948 15997
intro 15998
dne 15999
mp 15899 2019 16000
intro 16001
gen 16002
mp 385 15888 16003
intro 16004
dne 16005
intro 16006
mp 388 2019 10722
intro 16008
dne 16009
mp 380 16007 16010
mp 15882 2019 16011
intro 16012
gen 16013
mp 391 2019 16014
intro 16015
dne 16016
intro 16017
gen 16018
mp 15830 15871 16019
gen 16020
mp 394 15818 16021
intro 16022
= 8 376
imp 16024 89
all 16025
imp 16026 89
imp 16027 361
imp 322 16028
all 16029
imp 16030 365
imp 16031 89
imp 16032 89
imp 322 16033
imp 16034 89
imp 16035 89
all 16036
imp 16037 89
imp 373 16038
all 16039
imp 221 89
all 16041
imp 16042 89
imp 16043 361
imp 322 16044
all 16045
imp 16046 205
imp 16047 89
imp 16048 89
imp 322 16049
imp 16050 89
imp 16051 89
all 16052
imp 16053 89
ind 373
= 59 173
imp 16056 89
all 16057
imp 16058 89
imp 16043 16059
imp 322 16060
all 16061
imp 107 89
imp 16062 16063
imp 16064 89
imp 16065 89
imp 313 16066
imp 16067 89
spec 16052 198 2019
= 309 0
imp 16070 89
all 16071
imp 16072 89
spec 186 0 2019
imp 113 322
imp 318 16075
all 16076
spec 130 51 2019
spec 16077 1 16078
spec 16076 0 16079
mp 322 16080 2019
mp 16043 16081 2019
mp 16073 16074 16082
intro 16083
dne 16084
intro 16085
intro 16086
gen 16087
mp 16062 2019 16088
mp 107 16089 10340
intro 16090
mp 16065 15852 16091
intro 16092
mp 16068 16069 16093
intro 16094
mp 16054 16055 16095
= 8 638
imp 16097 89
all 16098
imp 16099 89
imp 16100 361
imp 322 16101
all 16102
imp 712 89
imp 16103 16104
imp 16105 89
imp 16106 89
imp 322 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
* 5 173
= 309 16113
imp 16114 89
all 16115
imp 16116 89
* 17 376
= 59 16118
imp 16119 89
all 16120
imp 16121 89
imp 16027 16122
imp 322 16123
all 16124
= 118 16113
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
imp 16125 16130
imp 16131 89
imp 16132 89
imp 16117 16133
imp 16134 89
spec 16110 15397 2019
= 309 173
imp 16137 89
all 16138
imp 16139 89
spec 329 1 2019
spec 328 6 16141
mp 322 16142 2019
spec 313 5 2019
mp 16140 16143 16144
mp 16117 2019 16145
imp 15972 89
= 70 117
imp 16148 89
all 16149
imp 16150 89
= 70 153
imp 16152 89
all 16153
imp 16154 89
imp 16151 16155
spec 342 1 2019
spec 341 5 16157
spec 16156 173 16158
imp 441 493
imp 322 16160
spec 16161 1 2019
mp 322 16162 2019
spec 344 17 13522
spec 214 173 11084
mp 16027 16165 2019
mp 16147 16166 2019
mp 380 16164 16167
mp 357 16163 16168
mp 361 16159 16169
mp 16122 2019 16170
intro 16171
= 64 16113
spec 16120 5 2019
= 1369 16118
subst 2612 1 173 2019 2621
* 1 376
= 381 16177
spec 66 173 2019
spec 16178 5 16179
subst 16175 173 1 16176 16180
mp 16173 16174 16181
intro 16182
mp 16122 2019 16183
intro 16184
mp 16147 16172 16185
intro 16186
dne 16187
intro 16188
intro 16189
gen 16190
mp 16125 2019 16191
= 8 16113
imp 16193 89
all 16194
imp 16195 89
spec 9485 1 9486
spec 11240 15397 16197
mp 126 16198 2019
spec 352 1 2019
spec 351 6 16200
mp 16140 16201 16144
mp 16196 16199 16202
mp 16129 16192 16203
intro 16204
mp 16132 16146 16205
intro 16206
mp 16135 16136 16207
intro 16208
intro 16209
mp 126 2019 2019
intro 16211
intro 16212
mp 366 2019 16213
intro 16214
dne 16215
mp 126 16210 16216
intro 16217
mp 364 2019 2019
intro 16219
intro 16220
mp 366 2019 16221
intro 16222
dne 16223
mp 364 16218 16224
intro 16225
mp 367 2019 2019
intro 16227
intro 16228
mp 369 2019 16229
intro 16230
dne 16231
mp 367 16226 16232
intro 16233
mp 369 2019 9653
intro 16235
dne 16236
mp 322 16234 16237
intro 16238
mp 370 16239 2019
mp 16112 2019 16240
intro 16241
gen 16242
mp 372 2019 16243
intro 16244
dne 16245
intro 16246
gen 16247
mp 16040 16096 16248
gen 16249
mp 375 16023 16250
intro 16251
+ 11774 1
= 16253 69
imp 16254 89
all 16255
imp 16256 89
= 25 11774
imp 16258 89
all 16259
imp 16260 89
= 118 12568
imp 16262 89
all 16263
imp 16264 89
+ 12568 1
= 16266 5
imp 16267 89
all 16268
imp 16269 89
imp 16270 126
imp 16265 16271
spec 11241 11771 11242
spec 16272 59 16273
= 5 11771
spec 2609 11771 2610
= 1 11774
refl 11771
law 16278
subst 16277 11771 5 6446 16279
mp 16275 16276 16280
mp 16261 16274 16281
= 16266 153
imp 16283 89
all 16284
imp 16285 89
imp 322 16286
imp 13339 16287
= 152 3800
imp 16289 89
all 16290
imp 16291 89
imp 113 16292
imp 11287 16293
all 16294
= 3815 153
imp 16296 89
all 16297
imp 16298 89
imp 113 16299
imp 3274 16300
all 16301
all 16302
spec 162 5 2019
spec 16303 5 16304
spec 16295 51 16305
spec 16288 1 16306
mp 9688 16307 9690
mp 322 16308 2019
mp 16257 16282 16309
intro 16310
gen 16311
gen 16312
mp 353 16252 16313
intro 16314
+ 6735 1
= 16316 3770
imp 16317 89
all 16318
imp 16319 89
= 6786 18
imp 16321 89
all 16322
imp 16323 89
imp 16324 1319
all 16325
spec 171 5 2019
spec 16326 1 16327
spec 169 51 16328
= 174 3770
imp 16330 89
all 16331
imp 16332 89
= 16316 173
imp 16334 89
all 16335
imp 16336 89
+ 4753 1
= 16338 376
imp 16339 89
all 16340
imp 16341 89
= 16338 5
imp 16343 89
all 16344
imp 16345 89
imp 3595 16346
imp 16342 16347
+ 4758 1
= 16349 17
imp 16350 89
all 16351
imp 16352 89
= 16349 5
imp 16354 89
all 16355
imp 16356 89
imp 113 16357
imp 16353 16358
all 16359
spec 130 3770 2019
spec 16360 6 16361
spec 16348 3767 16362
= 3770 6
imp 14242 16346
spec 115 3770 2019
spec 16365 6 16366
subst 15972 6 4742 14255 15974
subst 14242 4742 6 16368 14240
mp 16364 16367 16369
mp 16337 16363 16370
= 7 3770
imp 16372 89
all 16373
imp 16374 89
= 742 173
imp 16376 89
all 16377
imp 16378 89
imp 191 3595
imp 16379 16380
spec 7542 198 7543
spec 16381 3767 16382
mp 178 16383 2019
= 198 3767
spec 3762 3767 3763
subst 3771 3767 309 3769 3787
subst 3761 309 3767 16387 3796
mp 16385 16386 16388
mp 16375 16384 16389
mp 16333 16371 16390
mp 16320 16329 16391
intro 16392
gen 16393
gen 16394
mp 346 16315 16395
intro 16396
= 1418 426
imp 16398 89
all 16399
imp 16400 89
* 117 64
= 16402 69
spec 16399 64 2019
* 132 4207
= 16405 1
* 331 5
* 3800 17
= 16408 1369
refl 16407
law 16410
subst 16409 331 17 2019 16411
= 1 16408
spec 6658 5 6659
subst 16413 16407 16402 16414 16411
subst 16406 16407 69 16412 16415
mp 16403 16404 16416
intro 16417
mp 16401 2019 16418
intro 16419
gen 16420
mp 334 2019 16421
intro 16422
dne 16423
intro 16424
gen 16425
gen 16426
gen 16427
mp 343 16397 16428
intro 16429
+ 13805 1
= 16431 69
imp 16432 89
all 16433
imp 16434 89
= 309 13805
imp 16436 89
all 16437
imp 16438 89
= 16431 5
imp 16440 89
all 16441
imp 16442 89
imp 16443 322
imp 16439 16444
spec 16077 13805 16078
spec 16445 59 16446
= 51 13805
= 51 1
imp 16449 322
spec 115 51 2019
spec 16450 13805 16451
= 1 13805
refl 13805
law 16454
subst 16453 13805 51 13820 16455
mp 16448 16452 16456
mp 16439 16447 16457
= 16431 153
imp 16459 89
all 16460
imp 16461 89
imp 322 16462
imp 570 16463
= 11306 3800
imp 16465 89
all 16466
imp 16467 89
imp 113 16468
imp 437 16469
all 16470
spec 11321 5 11322
spec 16471 51 16472
spec 16464 1 16473
mp 318 16474 2019
mp 322 16475 2019
mp 16435 16458 16476
intro 16477
intro 16478
gen 16479
gen 16480
mp 330 16430 16481
intro 16482
imp 102 313
spec 180 0 2019
spec 16484 1 16485
mp 102 16486 2470
gen 16487
mp 314 16483 16488
intro 16489
= 51 245
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
imp 243 16495
imp 16496 89
= 51 264
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 262 16502
imp 16503 89
s 5821
+ 16505 1
= 16506 278
imp 16507 89
all 16508
imp 16509 89
+ 283 5821
= 51 16511
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
imp 16510 16516
imp 16517 89
imp 16504 16518
imp 256 16519
all 16520
all 16521
imp 16497 89
imp 16522 16523
imp 16524 89
imp 16525 89
imp 16497 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
spec 305 51 2019
s 13805
= 237 16533
imp 16534 89
all 16535
imp 16536 89
* 1 16533
+ 16538 51
= 51 16539
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 16537 16544
imp 16545 89
* 173 51
s 16547
= 7 16548
imp 16549 89
all 16550
imp 16551 89
* 1 16548
+ 16553 5
= 51 16554
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
imp 16552 16559
imp 16560 89
+ 4587 1
* 276 51
s 16563
= 16562 16564
imp 16565 89
all 16566
imp 16567 89
* 1 16564
+ 16569 4566
= 51 16570
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
imp 16568 16575
imp 16576 89
imp 16561 16577
imp 256 16578
all 16579
all 16580
imp 16546 89
imp 16581 16582
imp 16583 89
imp 16584 89
imp 16546 16585
imp 16586 89
spec 16529 51 2019
+ 236 0
= 16589 16533
spec 16535 0 2019
= 16589 1
+ 51 51
= 1 16533
= 16533 1
= 1 16593
= 16593 1
+ 51 0
s 16598
= 16599 198
add0 51
law 16601
refl 16599
law 16603
subst 16600 16598 51 16602 16604
addS 51 0
law 16606
subst 16597 16599 236 16605 16607
refl 16593
law 16609
subst 16596 16593 236 16608 16610
= 16533 198
refl 16533
law 16613
subst 16612 13805 51 13820 16614
subst 16595 236 16593 16611 16615
subst 16594 16533 16593 16616 16614
+ 16593 0
add0 16593
law 16619
= 16589 3773
refl 16589
law 16622
subst 16621 236 16593 16611 16623
subst 16592 16618 16593 16620 16624
subst 16592 16593 16533 16617 16625
mp 16590 16591 16626
intro 16627
mp 16537 2019 16628
* 0 16533
+ 16630 51
= 51 16631
spec 16541 0 2019
= 1 16631
= 16631 1
+ 0 51
spec 3 51 2019
= 16631 3767
= 16630 1
* 0 16593
spec 49 16593 2019
= 16630 48
refl 16630
law 16643
subst 16642 16533 16593 16616 16644
subst 16639 16640 0 16641 16645
refl 16631
law 16647
subst 16638 16630 0 16646 16648
subst 16635 16636 51 16637 16649
subst 16634 16631 51 16650 16648
mp 16632 16633 16651
intro 16652
mp 16543 16629 16653
intro 16654
mp 16546 2019 16655
mp 16581 2019 9752
mp 16546 16657 16655
intro 16658
mp 16584 16656 16659
intro 16660
mp 16587 16588 16661
intro 16662
mp 16531 16532 16663
intro 16664
gen 16665
mp 308 16490 16666
intro 16667
imp 122 89
= 226 225
= 225 5795
= 17 117
imp 16671 16672
imp 14211 16673
= 5795 226
= 117 5
imp 16675 16676
imp 1319 16677
all 16678
spec 231 5 2019
spec 16679 17 16680
spec 16674 1 16681
imp 16104 441
spec 211 17 2019
spec 16683 5 16684
mp 16669 16685 2019
mp 452 16682 16686
* 117 6
= 1 16688
refl 225
law 16690
subst 16689 225 226 2019 16691
mp 16670 16687 16692
subst 1742 5 17 16693 2468
mp 37 2019 16694
intro 16695
= 5795 225
imp 16697 7213
imp 137 16698
* 132 198
= 16700 226
= 132 5
imp 16701 16702
imp 9482 16703
all 16704
spec 231 17 2019
spec 16705 5 16706
spec 16699 1 16707
mp 122 16708 2019
mp 227 16709 2019
mp 37 2019 16710
intro 16711
mp 16669 16696 16712
intro 16713
dne 16714
intro 16715
gen 16716
gen 16717
gen 16718
mp 235 16668 16719
intro 16720
= 15397 0
= 132 133
= 1 4763
refl 4761
law 16725
subst 16724 4761 117 4767 16726
subst 16723 0 1 3882 16727
subst 7214 118 17 2019 16728
intro 16729
= 15968 0
= 12405 0
imp 16732 196
spec 223 64 2019
spec 16733 1 16734
+ 4207 5
= 16736 1
= 1 16113
mulS 1 5
law 16739
refl 15397
law 16741
subst 16738 15397 15968 16740 16742
subst 16737 15397 0 2019 16743
mp 16731 16735 16744
mp 196 16730 16745
intro 16746
+ 16688 15397
+ 16688 0
= 16748 16749
+ 1 16113
= 16751 3773
= 16113 0
imp 16752 16753
+ 1 16118
= 16755 13
= 16118 5
imp 16756 16757
all 16758
spec 46 15397 2019
spec 16759 0 16760
spec 16754 16688 16761
* 132 173
+ 16763 16113
= 16764 1
* 118 6
* 6785 173
= 16767 1
* 17 6
* 117 173
= 16770 1
+ 16763 0
= 1 16772
add0 16688
law 16774
refl 16749
law 16776
subst 16773 16749 16688 16775 16777
= 1 16763
refl 16688
law 16780
subst 16779 16688 16769 2019 16781
subst 16771 16688 16749 16778 16782
* 1 173
= 16767 16784
refl 16766
law 16786
subst 16785 118 17 2019 16787
subst 16768 16769 16749 16783 16788
+ 4566 117
+ 64 16790
+ 1 16791
= 1 16767
* 6736 4742
+ 5 132
* 16795 6708
= 16796 1
+ 1 64
+ 16798 16790
+ 14485 1
+ 5 12405
= 16800 16801
spec 22 64 11720
spec 16802 16790 16803
* 1 4742
* 117 4742
+ 16805 16806
* 5 6708
* 132 6708
+ 16808 16809
= 16810 1
+ 16798 16806
+ 14485 16809
= 16813 16800
= 16809 1
+ 117 4566
spec 4755 4566 4756
+ 12568 153
* 132 51
+ 16819 151
= 16820 1
+ 117 153
+ 132 151
= 16823 133
refl 16822
law 16825
subst 16824 153 4566 4581 16826
= 16820 4732
spec 53 117 2019
refl 16818
law 16830
subst 16828 12568 117 16829 16831
subst 16821 16822 16816 16827 16832
* 132 309
+ 16819 1418
= 16834 16835
spec 14552 51 14553
spec 16836 5 16837
subst 16815 16818 16816 16833 16838
subst 16815 16816 16790 16817 16839
refl 16812
law 16841
subst 16814 16806 16790 16840 16842
+ 1 16809
= 16810 16844
= 16808 1
+ 52 64
+ 11771 4207
+ 1 4207
= 16848 16849
refl 16847
law 16851
subst 16850 52 1 11832 16852
spec 11839 5 11840
subst 16846 16847 16798 16853 16854
refl 16807
law 16856
subst 16845 16805 16798 16855 16857
subst 16811 16812 16799 16843 16858
* 16795 1
+ 59 1418
= 16860 16861
spec 79 117 11850
spec 16862 4742 16863
subst 16797 16807 16799 16859 16864
subst 16797 16799 16792 16804 16865
* 6736 6
* 16795 173
= 16868 16860
refl 16867
law 16870
subst 16869 6 4742 14255 16871
spec 4755 1 4756
subst 16785 118 6736 16873 16787
subst 16768 16867 16794 16872 16874
subst 16768 16794 16792 16866 16875
subst 16793 16766 16792 16876 16787
+ 16790 16798
+ 4571 132
+ 16879 14485
= 16880 1
+ 64 117
+ 1 16882
+ 4566 16883
+ 4207 132
+ 5 16885
+ 4571 16886
= 16887 1
+ 4566 16882
+ 1 16889
+ 4571 16885
+ 5 16891
= 16892 8
+ 4571 12405
+ 4207 4572
= 16894 16895
spec 14658 64 14659
spec 16896 117 16897
refl 16890
law 16899
subst 16893 16889 16791 16898 16900
spec 14658 1 14659
spec 13673 16882 16902
subst 16888 16890 16792 16901 16903
+ 117 16798
+ 4566 16905
+ 132 14485
+ 4571 16907
= 16908 4572
= 16907 1
+ 117 64
+ 1 16911
+ 132 4207
+ 5 16913
= 16914 8
spec 4755 64 4756
refl 16912
law 16917
subst 16915 16911 16882 16916 16918
spec 6769 64 12175
subst 16910 16912 16883 16919 16920
refl 16906
law 16922
subst 16909 16905 16883 16921 16923
+ 16879 1
+ 4571 133
= 16925 16926
+ 874 5
+ 16928 1
= 16929 14654
all 16930
spec 23 4566 2019
spec 16931 117 16932
spec 16927 16798 16933
subst 16881 16906 16884 16924 16934
subst 16881 16884 16792 16904 16935
+ 16790 15397
+ 16879 16113
= 16938 16925
= 16113 1
= 16113 59
subst 16941 6 4742 14255 16742
subst 16940 16805 16798 16855 16942
refl 16937
law 16944
subst 16939 15397 16798 16943 16945
= 16764 16751
= 16763 1
= 16763 1418
subst 16949 6 4742 14255 16781
subst 16948 16806 16790 16840 16950
refl 16748
law 16952
subst 16947 16688 16790 16951 16953
subst 16765 16937 16878 16946 16954
subst 16765 16878 16792 16936 16955
subst 16765 16792 16766 16877 16956
subst 16765 16766 16749 16789 16957
mp 16750 16762 16958
mp 16722 16747 16959
mp 7213 2019 16960
intro 16961
gen 16962
mp 121 2019 16963
intro 16964
dne 16965
intro 16966
intro 16967
gen 16968
gen 16969
gen 16970
mp 232 16721 16971
intro 16972
+ 5 198
= 16974 0
= 198 0
imp 16975 16976
imp 222 16977
all 16978
= 3773 0
imp 16980 1706
ind 222
mp 16981 16982 3668
= 9 0
nz 8
law 16985
s 18
= 16987 1
+ 17 6
= 1 16989
addS 5 1
law 16991
refl 16974
law 16993
subst 16990 16974 9 16992 16994
subst 16988 16974 0 2019 16995
mp 16984 16986 16996
intro 16997
dne 16998
intro 16999
intro 17000
gen 17001
mp 16979 16983 17002
gen 17003
mp 224 16973 17004
intro 17005
spec 7542 1 7543
spec 3597 5 17007
spec 8627 1 8628
mp 113 17009 2019
mp 192 17010 2019
mp 191 17008 17011
mp 209 17012 2019
mp 9733 9734 17013
intro 17014
dne 17015
intro 17016
intro 17017
gen 17018
gen 17019
mp 220 17006 17020
intro 17021
mp 197 15712 2019
spec 1447 1 2019
+ 638 5
= 17025 1
= 1 138
refl 140
law 17028
subst 17027 140 17 2019 17029
subst 1510 17 140 17030 7224
= 17025 133
+ 51 6736
+ 117 198
+ 132 6
= 1 17035
= 17035 1
+ 132 4742
= 17038 1
+ 51 6785
= 17040 309
refl 6765
law 17042
subst 17041 118 6736 16873 17043
+ 132 309
+ 51 133
= 17045 17046
spec 12167 51 12168
spec 17047 1 17048
subst 17039 6765 17033 17044 17049
= 17035 133
refl 17034
law 17052
subst 17051 198 309 3796 17053
subst 17037 6764 17033 17050 17054
subst 17036 17034 17033 17055 17053
+ 4718 1
+ 4720 5
= 17058 1
+ 4720 1
= 17060 17046
spec 13686 117 13687
spec 17061 1 17062
subst 17059 6765 17033 17044 17063
= 17025 13
refl 742
law 17066
subst 17065 376 4718 4777 17067
subst 17026 17057 17033 17064 17068
subst 17026 17033 17034 17056 17069
subst 17032 198 5 14951 17070
subst 17026 140 17 17031 17071
mp 3588 17024 17072
intro 17073
mp 1449 2019 17074
intro 17075
gen 17076
mp 201 17023 17077
intro 17078
dne 17079
mp 3591 2019 17080
intro 17081
= 117 118
subst 17083 0 1 3882 6484
subst 7825 25 5 2019 17084
mp 37 2019 17085
intro 17086
dne 17087
mp 3591 2019 17088
intro 17089
mp 197 17082 17090
intro 17091
dne 17092
mp 3591 2019 17093
intro 17094
gen 17095
mp 112 2019 17096
intro 17097
dne 17098
intro 17099
intro 17100
gen 17101
gen 17102
mp 216 17022 17103
intro 17104
imp 191 89
= 8 173
imp 17107 89
all 17108
imp 17109 89
imp 17106 17110
all 17111
imp 211 17112
all 17113
imp 102 89
imp 17115 16043
all 17116
ind 211
mp 102 2019 2470
intro 17119
dne 17120
intro 17121
gen 17122
mp 17117 17118 17123
= 25 376
imp 17125 89
all 17126
imp 17127 89
spec 180 1 2019
spec 179 17 17129
spec 16683 1 2019
= 639 6
imp 17132 89
all 17133
imp 17134 89
imp 712 17135
spec 180 17 2019
spec 17136 1 17137
mp 126 17138 2019
subst 7539 198 5 14951 17139
mp 3591 2019 17140
intro 17141
mp 365 17131 17142
mp 357 17130 17143
subst 16100 198 5 14951 17144
mp 17128 2019 17145
intro 17146
gen 17147
mp 201 17023 17148
intro 17149
dne 17150
mp 17110 2019 17151
intro 17152
spec 102 6 2019
subst 16027 0 1 3882 17154
mp 17110 2019 17155
intro 17156
mp 197 17153 17157
intro 17158
dne 17159
intro 17160
gen 17161
intro 17162
gen 17163
mp 17114 17124 17164
mp 212 17105 17165
intro 17166
imp 16976 89
= 6 198
imp 17169 89
all 17170
imp 17171 89
imp 17168 17172
imp 203 17173
all 17174
= 0 198
imp 17176 89
all 17177
imp 17178 89
imp 1715 17179
ind 203
dne 2552
intro 17182
mp 17180 17181 17183
= 198 198
spec 17170 1 2019
refl 198
law 17187
mp 17185 17186 17188
intro 17189
intro 17190
intro 17191
gen 17192
mp 17175 17184 17193
mp 204 17167 17194
intro 17195
mp 191 17008 2019
spec 115 1 2019
spec 114 5 17198
subst 1742 5 1 2019 2468
mp 2612 17199 17200
mp 209 17197 17201
mp 9733 9734 17202
intro 17203
intro 17204
gen 17205
gen 17206
mp 195 17196 17207
intro 17208
nz 1
law 17210
= 16974 3775
+ 1 6
= 17213 3773
= 6 0
imp 17214 17215
+ 1 173
= 17217 13
= 173 5
imp 17218 17219
all 17220
spec 46 198 2019
spec 17221 0 17222
spec 17216 5 17223
= 16989 1
= 1 6478
refl 3775
law 17227
subst 17226 3775 5 14245 17228
subst 14224 5 3775 17229 2019
+ 17 4742
= 17231 1
+ 17 309
= 17233 14233
spec 12011 51 12012
spec 17234 1 17235
subst 17232 13178 14221 14231 17236
= 16989 25
subst 17238 198 309 3796 16994
subst 17225 13177 14221 17237 17239
subst 17225 14221 7 14260 17240
subst 17225 7 3775 17230 17241
mp 17212 17224 17242
mp 16976 17211 17243
mp 89 2019 17244
intro 17245
gen 17246
mp 184 2019 17247
intro 17248
dne 17249
intro 17250
gen 17251
mp 187 17209 17252
intro 17253
spec 16377 1 2019
+ 376 5
= 17256 198
= 1 140
refl 25
law 17259
subst 17258 25 5 2019 17260
subst 1742 5 25 17261 2468
= 17256 1
+ 51 42
s 25
s 140
= 1 17266
= 17266 1
+ 42 51
+ 5 117
+ 17270 51
= 17271 1
+ 1 6708
spec 13179 17 13181
+ 1 6735
+ 5 4753
= 17276 8
refl 17275
law 17278
subst 17277 6735 6708 6739 17279
+ 17270 1
= 17281 12009
spec 22 17 11720
spec 17282 51 17283
subst 17272 17275 17273 17280 17284
subst 17272 17273 17264 17274 17285
s 42
= 1 17271
+ 42 0
s 17289
+ 17270 0
s 17291
= 17292 198
add0 42
law 17294
refl 17290
law 17296
subst 17293 17289 42 17295 17297
addS 42 0
law 17299
subst 17272 17290 17287 17298 17300
refl 17269
law 17302
subst 17288 17269 17287 17301 17303
= 17266 198
spec 6737 1 6738
refl 17265
law 17307
subst 17305 25 42 17306 17308
subst 17268 17287 17269 17304 17309
subst 17268 17269 17264 17286 17310
subst 17267 17265 17264 17311 17308
+ 4718 5
= 17313 1
+ 51 140
= 17315 309
refl 14233
law 17317
subst 17316 25 42 17306 17318
= 17057 6765
spec 13686 17 13687
spec 17320 1 17321
subst 17314 14233 17264 17319 17322
= 17256 13
refl 174
law 17325
subst 17324 173 6708 6753 17326
subst 17263 14232 17264 17323 17327
subst 17263 17264 17265 17312 17328
subst 17257 25 5 17262 17329
mp 175 17255 17330
intro 17331
mp 16379 2019 17332
intro 17333
gen 17334
mp 112 2019 17335
intro 17336
dne 17337
intro 17338
gen 17339
gen 17340
mp 181 17254 17341
intro 17342
spec 135 1 2019
+ 118 5
= 17345 18
= 6786 118
= 6785 117
imp 17347 17348
= 9177 8
= 9176 5
imp 17350 17351
all 17352
spec 40 118 2019
spec 17353 17 17354
spec 17349 5 17355
+ 6785 17
= 17357 1
+ 1 17270
+ 138 5
= 1 17360
= 17360 1
+ 6703 5
= 17363 1
+ 5 6736
spec 32 117 12027
+ 17 6785
= 17367 25
refl 12009
law 17369
subst 17368 118 6736 16873 17370
+ 6703 1
+ 17 133
= 17372 17373
spec 11678 117 11679
spec 17374 1 17375
subst 17364 12009 17365 17371 17376
subst 17364 17365 17359 17366 17377
= 17360 13
spec 4755 5 4756
refl 164
law 17381
subst 17379 140 17270 17380 17382
subst 17362 17281 17359 17378 17383
subst 17361 164 17359 17384 17382
+ 6736 5
+ 16795 17
= 17387 1
+ 1 140
+ 5 138
= 17390 8
refl 17389
law 17392
subst 17391 140 17270 17380 17393
+ 16795 1
= 17395 6768
spec 22 117 11720
spec 17396 5 17397
subst 17388 17389 17359 17394 17398
= 17357 42
refl 17345
law 17401
subst 17400 118 6736 16873 17402
subst 17358 17386 17359 17399 17403
subst 17358 17359 164 17385 17404
subst 17358 164 18 2019 17405
mp 17346 17356 17406
mp 119 17344 17407
intro 17408
mp 137 2019 17409
intro 17410
gen 17411
mp 167 2019 17412
intro 17413
dne 17414
intro 17415
gen 17416
gen 17417
gen 17418
mp 172 17343 17419
intro 17420
= 4659 151
imp 17422 89
all 17423
imp 17424 89
= 4671 1128
imp 17426 89
all 17427
imp 17428 89
+ 4566 1418
+ 1128 17430
= 17431 151
spec 17427 17430 2019
+ 4571 64
+ 4518 17434
= 17435 1048
= 1 11567
refl 552
law 17438
subst 17437 552 132 2019 17439
subst 1570 132 552 17440 10520
* 11567 5
+ 4571 17442
+ 4518 17443
* 11567 1
= 17444 17445
= 1 6785
refl 118
law 17448
subst 17447 118 17 2019 17449
subst 1510 17 118 17450 7224
= 17444 1
+ 4566 874
+ 2310 17453
+ 64 17454
* 552 118
* 11567 6785
= 1 17457
= 17457 1
+ 5 272
* 17460 6736
+ 17 589
* 17462 16795
= 17463 1
+ 64 4566
+ 2310 874
+ 17465 17466
+ 4207 4571
+ 927 8072
+ 17468 17469
= 17470 1
+ 4566 17466
+ 64 17472
+ 4571 17469
+ 4207 17474
= 17475 12405
+ 4571 11648
+ 927 4572
= 17477 17478
spec 14658 2310 14659
spec 17479 874 17480
refl 17473
law 17482
subst 17476 17472 17454 17481 17483
+ 17468 1
= 17485 16895
spec 12515 4566 12516
spec 17486 17466 17487
subst 17471 17473 17455 17484 17488
* 5 6736
* 272 6736
+ 17490 17491
* 17 16795
* 589 16795
+ 17493 17494
= 17495 1
+ 17465 17491
+ 17468 17494
= 17498 17485
= 17494 1
+ 1273 1128
+ 2339 4518
= 17502 1
+ 2310 1128
+ 927 4518
= 17505 11648
spec 12236 117 12237
refl 17504
law 17508
subst 17506 1128 874 17507 17509
+ 1 4518
= 17502 17511
refl 17501
law 17513
subst 17512 1273 2310 12238 17514
subst 17503 17504 17466 17510 17515
* 589 8
+ 2339 1623
= 17517 17518
* 596 8
+ 4236 2101
= 17520 17521
all 17522
spec 74 272 2019
spec 17523 1 17524
spec 17519 117 17525
subst 17500 17501 17466 17516 17526
refl 17497
law 17528
subst 17499 17491 17466 17527 17529
+ 1 17494
= 17495 17531
= 17493 1
+ 59 4566
+ 69 4571
= 17535 4573
refl 17534
law 17537
subst 17536 59 64 13731 17538
spec 11788 1 11789
spec 72 117 17540
subst 17533 17534 17465 17539 17541
refl 17492
law 17543
subst 17532 17490 17465 17542 17544
subst 17496 17497 17467 17530 17545
* 17462 1
+ 70 1623
= 17547 17548
* 140 1
+ 331 59
= 17550 17551
all 17552
spec 80 5 2019
spec 17553 272 17554
spec 17549 6736 17555
subst 17464 17492 17467 17546 17556
subst 17464 17467 17455 17489 17557
* 17460 118
* 17462 6785
= 17560 17547
refl 17559
law 17562
subst 17561 118 6736 16873 17563
* 1 6785
= 17457 17565
spec 11880 5 11881
refl 17456
law 17568
subst 17566 552 17460 17567 17569
subst 17459 17559 17461 17564 17570
subst 17459 17461 17455 17558 17571
subst 17458 17456 17455 17572 17569
+ 2310 4566
+ 64 17574
+ 874 17575
+ 927 4571
+ 4207 17577
+ 8072 17578
= 17579 1
+ 874 17574
+ 64 17581
+ 8072 17577
+ 4207 17583
= 17584 12405
= 17583 1
+ 874 4566
+ 2310 17587
+ 8072 4571
+ 927 17589
= 17590 11648
+ 8072 1
+ 1 8072
= 17592 17593
spec 15 874 2019
spec 17594 4566 17595
refl 17588
law 17597
subst 17591 17587 17453 17596 17598
+ 8072 11648
+ 927 17592
= 17600 17601
+ 8099 8
+ 8099 1
+ 5 17604
= 17603 17605
all 17606
spec 34 874 2019
spec 17607 2310 17608
spec 17602 4566 17609
subst 17586 17588 17454 17599 17610
refl 17582
law 17612
subst 17585 17581 17454 17611 17613
+ 8072 12405
+ 4207 17592
= 17615 17616
spec 17607 64 17608
spec 17617 17574 17618
subst 17580 17582 17455 17614 17619
* 552 1
+ 4566 17621
+ 874 17622
+ 8072 17443
= 17624 17592
= 17443 1
+ 64 2310
+ 4566 17627
+ 4207 927
+ 4571 17629
= 17630 1
+ 4566 2310
+ 64 17632
+ 4571 927
+ 4207 17634
= 17635 12405
spec 4574 2310 4575
refl 17633
law 17638
subst 17636 17632 17574 17637 17639
spec 16896 2310 16897
subst 17631 17633 17575 17640 17641
= 17443 4572
= 17442 1
* 17460 1
* 17462 5
= 17646 1
+ 59 1273
+ 69 2339
= 17649 1
+ 64 1273
+ 4207 2339
= 17652 12405
refl 17651
law 17654
subst 17653 1273 2310 12238 17655
= 17649 12242
refl 17648
law 17658
subst 17657 59 64 13731 17659
subst 17650 17651 17627 17656 17660
spec 17549 1 17555
subst 17647 17648 17627 17661 17662
= 17442 64
refl 17621
law 17665
subst 17664 552 17460 17567 17666
subst 17644 17645 17627 17663 17667
refl 17622
law 17669
subst 17643 17621 17627 17668 17670
subst 17626 17628 17575 17642 17671
refl 17623
law 17673
subst 17625 17622 17575 17672 17674
+ 1 17443
= 17444 17676
+ 1128 17622
refl 17678
law 17679
subst 17677 1128 874 17507 17680
subst 17452 17623 17576 17675 17681
subst 17452 17576 17455 17620 17682
subst 17452 17455 17456 17573 17683
subst 17446 118 17 17451 17684
subst 17436 552 132 17441 17685
mp 17432 17433 17686
intro 17687
mp 17429 2019 17688
intro 17689
gen 17690
mp 121 2019 17691
intro 17692
dne 17693
mp 17425 2019 17694
intro 17695
gen 17696
mp 136 2019 17697
intro 17698
dne 17699
intro 17700
intro 17701
gen 17702
gen 17703
gen 17704
gen 17705
mp 163 17421 17706
intro 17707
+ 6700 1
= 17709 138
imp 17710 89
all 17711
imp 17712 89
+ 1131 1
= 17714 6700
imp 17715 89
all 17716
imp 17717 89
+ 6700 8
= 17719 138
spec 17716 8 2019
+ 1131 18
= 17722 6736
+ 11567 1
= 17722 17724
= 17722 1
+ 5 6760
+ 1 17727
+ 552 118
+ 11567 6785
= 1 17730
= 17730 1
+ 17460 6736
+ 17462 16795
= 17734 1
+ 1 6760
+ 5 17736
spec 32 6760 12027
+ 272 6736
+ 5 17739
+ 589 16795
+ 17 17741
= 17742 25
= 17741 1
+ 1 6700
+ 5 1131
= 17746 8
spec 11880 117 11881
refl 17745
law 17749
subst 17747 6700 6760 17748 17750
+ 596 8
+ 5 2055
= 17752 17753
all 17754
spec 34 272 2019
spec 17755 1 17756
spec 6727 117 17757
subst 17744 17745 17736 17751 17758
refl 17740
law 17760
subst 17743 17739 17736 17759 17761
+ 17462 1
+ 17 1577
= 17763 17764
spec 11678 272 11679
spec 17765 6736 17766
subst 17735 17740 17737 17762 17767
subst 17735 17737 17728 17738 17768
+ 17460 118
+ 17462 6785
= 17771 17763
refl 17770
law 17773
subst 17772 118 6736 16873 17774
+ 1 6785
= 17730 17776
refl 17729
law 17778
subst 17777 552 17460 17567 17779
subst 17732 17770 17733 17775 17780
subst 17732 17733 17728 17769 17781
subst 17731 17729 17728 17782 17779
+ 6760 13
+ 132 589
+ 17785 11729
= 17786 1
+ 1 17460
+ 117 17788
+ 5 17462
+ 132 17790
= 17791 1
+ 117 17460
+ 1 17793
+ 132 17462
+ 5 17795
= 17796 8
+ 132 25
= 17798 17373
spec 12167 5 12168
spec 17799 272 17800
refl 17794
law 17802
subst 17797 17793 17727 17801 17803
spec 6769 17460 12175
subst 17792 17794 17728 17804 17805
+ 272 13
+ 117 17807
+ 589 11729
+ 132 17809
= 17810 133
= 17809 1
+ 1 552
+ 5 11567
= 17814 8
refl 17813
law 17816
subst 17815 552 17460 17567 17817
spec 6727 5 17757
subst 17812 17813 17788 17818 17819
refl 17808
law 17821
subst 17811 17807 17788 17820 17822
+ 17785 1
+ 132 1577
= 17824 17825
+ 552 1
= 17827 12164
all 17828
spec 23 117 2019
spec 17829 272 17830
spec 17826 13 17831
subst 17787 17808 17789 17823 17832
subst 17787 17789 17728 17806 17833
+ 6760 8
+ 17785 18
= 17836 17824
refl 17835
law 17838
subst 17837 8 13 11969 17839
+ 1 18
= 17722 17841
refl 17719
law 17843
subst 17842 6700 6760 17748 17844
subst 17726 17835 17784 17840 17845
subst 17726 17784 17728 17834 17846
subst 17726 17728 17729 17783 17847
subst 17725 118 17 17451 17848
subst 17723 552 132 17441 17849
mp 17720 17721 17850
intro 17851
mp 17718 2019 17852
intro 17853
gen 17854
mp 121 2019 17855
intro 17856
dne 17857
mp 17713 2019 17858
intro 17859
gen 17860
mp 136 2019 17861
intro 17862
dne 17863
intro 17864
intro 17865
gen 17866
gen 17867
gen 17868
gen 17869
mp 150 17708 17870
intro 17871
= 6767 17
spec 3272 8 2019
+ 272 18
= 17875 1
= 17875 13
= 1 9176
subst 17878 6785 117 2019 9302
subst 1797 117 6785 17879 4272
+ 1 16795
+ 9176 5
= 1 17882
= 17882 1
+ 9489 5
= 17885 1
+ 5 4754
spec 32 132 12027
+ 17 552
= 17889 25
spec 6716 1 6717
refl 6768
law 17892
subst 17890 133 4754 17891 17893
+ 9489 1
+ 17 1334
= 17895 17896
spec 11678 132 11679
spec 17897 1 17898
subst 17886 6768 17887 17894 17899
subst 17886 17887 17881 17888 17900
= 17882 13
spec 6716 5 6717
refl 6786
law 17904
subst 17902 6785 16795 17903 17905
subst 17884 17395 17881 17901 17906
subst 17883 6786 17881 17907 17905
+ 132 13
+ 272 11729
= 17910 1
+ 5 9176
= 17912 8
refl 17776
law 17914
subst 17913 6785 16795 17903 17915
spec 6728 1 6729
spec 12166 5 17917
subst 17911 17776 17881 17916 17918
= 17875 1334
refl 6767
law 17921
subst 17920 8 13 11969 17922
subst 17876 17909 17881 17919 17923
subst 17876 17881 6786 17908 17924
subst 17877 6785 117 17880 17925
subst 17876 118 17 17451 17926
mp 17873 17874 17927
intro 17928
mp 3274 2019 17929
intro 17930
gen 17931
mp 121 2019 17932
intro 17933
dne 17934
mp 1319 2019 17935
intro 17936
gen 17937
mp 121 2019 17938
intro 17939
dne 17940
intro 17941
intro 17942
gen 17943
gen 17944
gen 17945
mp 131 17872 17946
intro 17947
= 3775 1
spec 111 0 2019
= 6478 1
subst 17951 5 1 2019 14245
mp 17949 17950 17952
intro 17953
intro 17954
gen 17955
gen 17956
mp 116 17948 17957
intro 17958
= 3767 198
spec 105 51 2019
= 1 6
subst 17962 198 309 3796 17188
subst 3772 309 198 17963 3769
mp 17960 17961 17964
intro 17965
gen 17966
mp 108 17959 17967
intro 17968
spec 100 1 2019
spec 3 1 2019
mp 3 17970 17971
intro 17972
gen 17973
mp 103 17969 17974
intro 17975
= 3773 1
spec 95 0 2019
mp 17977 17978 3779
intro 17979
gen 17980
mp 98 17976 17981
intro 17982
spec 90 1 2019
mp 56 17984 3688
intro 17985
gen 17986
mp 93 17983 17987
intro 17988
* 69 198
* 17 226
= 17990 17991
imp 84 17992
all 17993
* 59 0
* 1 0
* 5 17996
= 17995 17997
ind 84
* 69 0
= 18000 1
* 5 0
* 17 0
= 18003 70
= 1 18002
mul0 1
law 18006
refl 17996
law 18008
subst 18005 17996 0 18007 18009
refl 18002
law 18011
subst 18004 0 17996 18010 18012
= 1 18003
mul0 5
law 18015
subst 18014 18002 0 18016 18012
subst 2326 18002 17997 18013 18017
mul0 59
law 18019
subst 18001 0 17997 18018 18020
mp 17998 17999 18021
* 426 6
= 18023 1
+ 82 69
* 426 5
+ 18026 426
= 18027 1
+ 83 69
+ 14873 426
= 18030 1
+ 59 5
* 17 18032
+ 69 17
* 117 18034
= 18035 331
= 1 16769
mulS 5 1
law 18038
refl 226
law 18040
subst 18037 226 18032 18039 18041
refl 18033
law 18043
subst 18036 18032 226 18042 18044
= 1 18035
+ 69 1
* 117 18047
+ 14873 331
= 18048 18049
spec 12581 59 12582
spec 18050 5 18051
subst 18046 18033 18029 18052 18044
subst 18031 18033 17991 18045 18053
= 18027 14027
refl 18025
law 18056
subst 18055 82 83 2019 18057
subst 18028 18029 17991 18054 18058
mulS 69 1
law 18060
subst 18024 18025 17991 18059 18061
intro 18062
gen 18063
mp 17994 18022 18064
gen 18065
gen 18066
mp 87 17989 18067
intro 18068
+ 117 17
* 18070 5
= 18071 1
* 1 18
* 5 18070
= 18074 1
+ 1369 64
+ 4566 4207
= 18077 1
+ 70 64
+ 153 4207
+ 153 1
= 18080 18081
spec 66 1 2019
spec 65 5 18083
refl 18079
law 18085
subst 18082 64 59 18084 18086
= 18077 16849
spec 65 17 18083
refl 18076
law 18090
subst 18088 1369 70 18089 18091
subst 18078 18079 77 18087 18092
* 5 118
+ 4566 59
= 18094 18095
spec 73 17 11824
spec 18096 5 18097
subst 18075 18076 77 18093 18098
* 18070 1
* 1 18070
= 18100 18101
spec 66 18 2019
spec 18102 1 18103
subst 18072 18073 77 18099 18104
gen 18105
gen 18106
gen 18107
mp 81 18069 18108
intro 18109
* 17 16974
+ 69 225
= 18111 18112
imp 72 18113
all 18114
* 5 3773
+ 59 18002
= 18116 18117
ind 72
* 17 3775
= 18120 1
= 69 1
+ 59 0
+ 69 0
= 18124 18047
refl 18123
law 18126
subst 18125 0 18002 18017 18127
= 1 18124
add0 59
law 18130
subst 18129 18123 59 18131 18127
subst 18122 18123 18117 18128 18132
= 18120 70
refl 18116
law 18135
subst 18134 3773 1 3779 18136
subst 18121 59 18117 18133 18137
mp 18118 18119 18138
* 117 16989
= 18140 1
* 17 9
* 117 16987
= 18143 1
+ 68 17
* 117 18
+ 18146 117
= 18147 1
+ 71 17
+ 426 153
+ 18150 117
= 18151 1
+ 70 17
+ 69 18153
+ 153 117
+ 426 18155
+ 426 1
= 18156 18157
mulS 17 1
law 18159
subst 16689 225 18153 18160 16691
refl 18154
law 18162
subst 18158 18153 225 18161 18163
+ 18150 1
+ 426 18081
= 18165 18166
+ 2037 5
+ 18168 1
+ 2037 8
= 18169 18170
all 18171
spec 23 69 2019
spec 18172 70 18173
spec 18167 17 18174
subst 18152 18154 18112 18164 18175
= 18147 6736
refl 18145
law 18178
subst 18177 68 71 2019 18179
subst 18148 18149 18112 18176 18180
mulS 17 8
law 18182
subst 18144 18145 18112 18181 18183
= 18140 331
refl 18111
law 18186
subst 18185 16974 9 16992 18187
subst 18141 18142 18112 18184 18188
intro 18189
gen 18190
mp 18115 18139 18191
gen 18192
gen 18193
mp 75 18110 18194
intro 18195
= 226 15734
imp 65 18197
all 18198
= 17996 48
ind 65
= 18002 1
* 0 5
= 1 18203
spec 49 1 2019
refl 48
law 18206
subst 18204 48 0 18205 18207
subst 18202 0 48 18208 18007
mp 18200 18201 18209
= 16769 1
= 18034 1
+ 64 5
* 6 17
= 1 18214
spec 62 1 2019
spec 61 5 18216
refl 15734
law 18218
subst 18215 15734 18213 18217 18219
= 18034 42
refl 18032
law 18222
subst 18221 59 64 2019 18223
subst 18212 18213 15734 18220 18224
subst 18211 18032 15734 18225 18039
intro 18226
gen 18227
mp 18199 18210 18228
gen 18229
mp 67 18196 18230
intro 18231
* 6 198
+ 226 198
= 18233 18234
imp 61 18235
all 18236
+ 17996 0
= 15853 18238
ind 61
= 15857 1
+ 18002 0
= 1 18242
add0 17996
law 18244
refl 18238
law 18246
subst 18243 18238 17996 18245 18247
subst 2326 17996 18238 18248 18010
subst 18241 0 18238 18249 15861
mp 18239 18240 18250
* 173 6
= 18252 1
+ 14472 173
= 18254 1
+ 60 6
+ 69 5
+ 18257 173
= 18258 1
+ 60 5
s 18260
+ 18257 17
s 18262
= 18263 1
+ 18032 1
s 18265
+ 18034 5
s 18267
= 18268 1
+ 18032 198
+ 18034 6
= 18271 17213
refl 18270
law 18273
subst 18272 18032 226 18042 18274
= 1 18271
addS 18032 1
law 18277
subst 18276 18270 18266 18278 18274
subst 18269 18270 18234 18275 18279
= 18263 198
+ 18257 1
+ 18047 5
= 18282 18283
+ 522 1
+ 18157 5
= 18285 18286
all 18287
spec 29 59 2019
spec 18288 1 18289
spec 18284 5 18290
refl 18261
law 18292
subst 18281 18260 18265 18291 18293
subst 18264 18266 18234 18280 18294
addS 60 5
law 18296
subst 18259 18261 18234 18295 18297
= 18254 17217
subst 18299 58 60 2019 15981
subst 18255 18256 18234 18298 18300
mulS 6 1
law 18302
subst 18253 15979 18234 18301 18303
intro 18304
gen 18305
mp 18237 18251 18306
gen 18307
mp 63 18232 18308
intro 18309
* 51 198
= 18311 198
imp 56 18312
all 18313
* 51 0
= 18315 0
ind 56
mul0 51
law 18318
mp 18316 18317 18319
* 51 6
= 18321 1
+ 55 51
+ 238 51
= 18324 1
+ 55 0
s 18326
+ 238 0
s 18328
= 18329 1
subst 3789 55 1 2019 3791
= 18329 198
add0 55
law 18333
refl 18327
law 18335
subst 18332 18326 55 18334 18336
subst 18330 3757 198 18331 18337
addS 55 0
law 18339
subst 18325 18327 198 18338 18340
mulS 51 1
law 18342
subst 18322 18323 198 18341 18343
intro 18344
gen 18345
mp 18314 18320 18346
mp 57 18310 18347
intro 18348
= 11771 1
+ 17996 1
+ 18002 5
= 18352 1
= 18352 13
refl 18351
law 18355
subst 18354 17996 0 18007 18356
subst 18353 2 1 17971 18357
mulS 1 0
law 18359
subst 18350 18351 1 18358 18360
gen 18361
mp 54 18349 18362
intro 18363
* 0 198
= 18365 0
imp 49 18366
all 18367
* 0 0
= 18369 0
ind 49
mul0 0
law 18372
mp 18370 18371 18373
* 0 6
= 18375 1
+ 48 0
+ 18203 0
= 18378 1
add0 48
law 18380
subst 18379 48 0 2019 18381
mulS 0 1
law 18383
subst 18376 18377 0 18382 18384
intro 18385
gen 18386
mp 18368 18374 18387
mp 50 18364 18388
intro 18389
= 118 25
imp 18391 7213
= 133 8
imp 18393 16702
all 18394
spec 40 17 2019
spec 18395 5 18396
spec 18392 1 18397
= 140 1
= 17270 1
spec 14 5 3768
subst 18400 13 8 18401 2019
subst 18399 42 8 18402 17306
mp 36 18398 18403
intro 18404
gen 18405
gen 18406
gen 18407
mp 47 18390 18408
intro 18409
+ 17 198
= 18411 16974
imp 18412 37
imp 38 18413
all 18414
= 3775 3773
imp 18416 109
ind 38
subst 17951 3773 1 3779 2019
subst 2608 3775 1 18419 17229
intro 18420
mp 18417 18418 18421
= 17265 9
inj 25 8
law 18424
+ 117 6
= 18426 1
subst 18427 16974 9 16992 2019
= 1 18426
addS 17 1
law 18430
refl 18411
law 18432
subst 18429 18411 17265 18431 18433
subst 17268 18411 9 18428 18434
mp 18423 18425 18435
mp 36 2019 18436
intro 18437
intro 18438
gen 18439
mp 18415 18422 18440
gen 18441
gen 18442
mp 41 18410 18443
intro 18444
+ 117 18
= 18446 1
+ 18070 5
= 18448 1
+ 11729 1
+ 17 117
+ 18451 1
= 18452 12432
spec 11678 17 11679
spec 18453 1 18454
= 18448 13
spec 6737 5 6738
refl 19
law 18458
subst 18456 18 11729 18457 18459
subst 18449 18450 31 18455 18460
= 1 18448
+ 18070 1
= 18463 12431
spec 6788 5 6789
spec 18464 1 18465
subst 18462 19 20 18466 18459
subst 18447 19 31 18461 18467
gen 18468
gen 18469
gen 18470
mp 35 18445 18471
intro 18472
+ 17 13
+ 140 17
= 1 18475
spec 6788 1 6789
spec 11677 5 18477
refl 26
law 18479
subst 18476 26 18474 18478 18480
= 18446 118
refl 20
law 18483
subst 18482 8 13 11969 18484
subst 18447 18474 26 18481 18485
subst 18449 20 26 18486 18466
gen 18487
gen 18488
gen 18489
mp 30 18473 18490
intro 18491
+ 18 198
+ 17 16974
= 18493 18494
imp 21 18495
all 18496
+ 8 0
+ 5 3773
= 18498 18499
ind 21
+ 18 0
= 18502 1
= 18 25
= 1 3775
refl 3773
law 18506
subst 18505 3773 1 3779 18507
refl 8
law 18509
subst 18504 1 3773 18508 18510
add0 8
law 18512
subst 18503 8 18499 18511 18513
mp 18500 18501 18514
+ 18070 6
= 18516 1
s 19
s 18448
= 18519 1
s 20
s 18446
= 18522 1
+ 17 9
+ 117 16987
= 18525 118
refl 18524
law 18527
subst 18526 9 16974 16995 18528
= 1 18525
addS 17 8
law 18531
subst 18530 18524 18521 18532 18528
subst 18523 18524 18494 18529 18533
= 18519 198
refl 18518
law 18536
subst 18535 19 20 2019 18537
subst 18520 18521 18494 18534 18538
addS 18 1
law 18540
subst 18517 18518 18494 18539 18541
intro 18542
gen 18543
mp 18497 18515 18544
gen 18545
gen 18546
mp 24 18492 18547
intro 18548
= 16974 14216
imp 14 18550
all 18551
= 3773 2
ind 14
+ 0 5
= 1 18555
refl 2
law 18557
subst 18556 2 1 17971 18558
subst 17949 1 2 18559 3779
mp 18553 18554 18560
s 13
= 1 14219
spec 11 1 2019
spec 10 5 18564
subst 18563 14216 18562 18565 14266
= 16987 198
refl 9
law 18568
subst 18567 8 13 2019 18569
subst 16988 18562 14216 18566 18570
subst 17225 9 14216 18571 16992
intro 18572
gen 18573
mp 18552 18561 18574
gen 18575
mp 16 18549 18576
intro 18577
+ 6 198
s 16974
= 18579 18580
imp 10 18581
all 18582
+ 198 0
= 18584 3774
ind 10
+ 6 0
= 18587 1
subst 17169 1 3773 18508 17188
add0 198
law 18590
subst 18588 198 3774 18589 18591
mp 18585 18586 18592
+ 173 6
= 18594 1
s 7
s 14222
= 18597 1
s 9
s 16987
= 18600 198
refl 18599
law 18602
subst 18601 9 16974 16995 18603
= 18597 198
refl 18596
law 18606
subst 18605 7 9 2019 18607
subst 18598 18599 18580 18604 18608
addS 6 1
law 18610
subst 18595 18596 18580 18609 18611
intro 18612
gen 18613
mp 18583 18593 18614
gen 18615
mp 12 18578 18616
intro 18617
+ 0 198
= 18619 198
imp 3 18620
all 18621
+ 0 0
= 18623 0
ind 3
add0 0
law 18626
mp 18624 18625 18627
+ 0 6
= 18629 1
s 2
s 18555
= 18632 198
refl 18631
law 18634
subst 18633 2 1 2019 18635
addS 0 1
law 18637
subst 18630 18631 198 18636 18638
intro 18639
gen 18640
mp 18622 18628 18641
mp 4 18618 18642"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((n0 * n1) = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = (n0 * n1)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → ((((n0 * n1) = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n3 = 0))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ ((((n0 * n1) = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = (n0 * n1)))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → ((((n0 * n1) = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n4 = 0))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
