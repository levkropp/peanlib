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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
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
v n2
= 32 0
imp 31 33
= 13 0
imp 35 33
* 1 11
s 37
= 4 38
imp 39 7
all 40
imp 41 7
* 3 38
+ 43 1
= 32 44
imp 45 7
all 46
imp 47 7
imp 48 7
imp 42 49
imp 50 7
s 32
+ 52 3
v n8
= 53 54
imp 55 7
all 56
imp 57 7
s 11
+ 59 3
* 52 5
s 61
= 60 62
imp 63 7
all 64
imp 65 7
* 3 62
+ 67 11
= 13 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 66 73
imp 74 7
v n9
* 11 76
s 77
+ 78 3
s 52
* 80 5
s 81
= 79 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 77
= 13 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 75 95
imp 58 96
all 97
all 98
s 5
+ 100 3
v n6
s 102
* 103 11
s 104
= 101 105
imp 106 7
all 107
imp 108 7
* 3 105
+ 110 5
= 32 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 109 116
imp 117 7
imp 118 7
imp 99 119
imp 120 7
imp 121 7
imp 51 122
imp 123 7
imp 124 7
all 125
imp 126 7
imp 127 7
all 128
imp 129 7
* 3 11
v n5
= 131 132
imp 133 7
imp 130 134
imp 135 7
imp 136 7
all 137
imp 138 7
= 4 13
imp 140 7
all 141
imp 142 7
imp 35 7
* 13 3
= 145 11
imp 146 7
all 147
imp 148 7
imp 149 7
imp 144 150
imp 143 151
imp 152 7
imp 139 153
imp 154 7
imp 155 7
imp 36 156
imp 157 7
imp 158 7
imp 34 159
imp 160 7
imp 161 7
all 162
imp 163 7
imp 26 164
imp 26 7
= 11 0
imp 166 167
imp 168 7
imp 165 169
imp 170 7
= 53 102
imp 172 7
all 173
imp 174 7
v n7
* 11 176
s 177
+ 178 3
= 179 82
imp 180 7
all 181
imp 182 7
+ 87 177
= 13 184
imp 185 7
all 186
imp 187 7
imp 188 7
imp 183 189
imp 190 7
imp 75 191
imp 175 192
all 193
all 194
s 13
* 196 11
s 197
= 101 198
imp 199 7
all 200
imp 201 7
* 3 198
+ 203 5
= 32 204
imp 205 7
all 206
imp 207 7
imp 208 7
imp 202 209
imp 210 7
imp 211 7
imp 195 212
imp 213 7
imp 214 7
imp 51 215
imp 216 7
imp 217 7
all 218
imp 219 7
imp 220 7
all 221
imp 222 7
imp 223 17
imp 171 224
all 225
all 226
all 227
all 228"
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
s 17
+ 164 1
= 165 6
imp 166 89
all 167
imp 168 89
imp 113 169
all 170
all 171
= 7 5
imp 173 89
all 174
imp 175 89
imp 176 89
all 177
= 1 0
imp 179 89
s 1
= 5 181
imp 182 89
all 183
imp 184 89
imp 180 185
all 186
imp 113 89
= 8 17
imp 189 89
all 190
imp 191 89
imp 188 192
all 193
all 194
imp 109 89
= 165 5
imp 197 89
all 198
imp 199 89
imp 196 200
imp 113 201
all 202
all 203
imp 192 109
imp 113 205
all 206
all 207
= 7 17
imp 209 89
all 210
imp 211 89
imp 188 212
all 213
all 214
s 132
+ 216 1
v n5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 216 5
+ 224 117
= 225 218
* 216 1
+ 227 17
= 228 218
imp 229 192
imp 226 230
imp 223 231
all 232
all 233
all 234
all 235
all 236
all 237
s 117
= 165 239
imp 240 89
all 241
imp 242 89
* 239 1
+ 244 17
= 245 132
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
= 7 239
imp 253 89
all 254
imp 255 89
+ 244 5
= 257 132
imp 258 89
all 259
imp 260 89
imp 261 89
imp 256 262
imp 263 89
imp 264 109
imp 252 265
all 266
all 267
all 268
all 269
* 164 117
s 271
= 7 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 5
= 132 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
* 272 1
+ 286 5
= 287 132
imp 288 89
all 289
imp 290 89
imp 291 89
imp 276 292
imp 293 89
imp 285 294
all 295
all 296
all 297
all 298
* 239 132
s 300
= 165 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 17
= 218 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
= 7 301
imp 315 89
all 316
imp 317 89
+ 306 5
= 218 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 318 324
imp 325 89
imp 326 109
imp 314 327
all 328
all 329
all 330
all 331
all 332
s 51
+ 334 1
* 51 5
s 336
= 335 337
imp 338 89
all 339
imp 340 89
* 1 337
+ 342 51
= 17 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 341 348
imp 349 89
= 165 0
imp 351 89
all 352
imp 353 89
v n6
* 5 355
s 356
+ 357 1
s 164
* 359 117
s 360
= 358 361
imp 362 89
all 363
imp 364 89
* 1 361
+ 366 356
= 132 367
imp 368 89
all 369
imp 370 89
imp 371 89
imp 365 372
imp 373 89
imp 285 374
imp 354 375
all 376
all 377
+ 239 1
= 379 337
imp 380 89
all 381
imp 382 89
+ 342 117
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 383 389
imp 390 89
imp 391 89
imp 378 392
imp 393 89
imp 394 89
imp 350 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
= 1 51
imp 403 404
all 405
all 406
+ 51 1
= 408 6
imp 409 89
all 410
imp 411 89
all 412
= 257 17
imp 414 89
all 415
imp 416 89
imp 417 89
imp 256 418
imp 419 89
imp 420 89
all 421
imp 422 89
all 423
all 424
imp 294 285
all 426
all 427
all 428
all 429
imp 285 89
all 431
imp 432 89
all 433
all 434
all 435
s 355
= 165 437
imp 438 89
all 439
imp 440 89
v n7
* 5 442
s 443
+ 444 1
= 445 361
imp 446 89
all 447
imp 448 89
+ 366 443
= 132 450
imp 451 89
all 452
imp 453 89
imp 454 89
imp 449 455
imp 456 89
imp 285 457
imp 441 458
all 459
all 460
s 216
* 462 5
s 463
= 379 464
imp 465 89
all 466
imp 467 89
* 1 464
+ 469 117
= 17 470
imp 471 89
all 472
imp 473 89
imp 474 89
imp 468 475
imp 476 89
imp 477 89
imp 461 478
imp 479 89
imp 480 89
imp 350 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 486 89
all 487
imp 488 89
= 165 442
imp 490 89
all 491
imp 492 89
v n8
* 5 494
s 495
+ 496 1
= 497 361
imp 498 89
all 499
imp 500 89
+ 366 495
= 132 502
imp 503 89
all 504
imp 505 89
imp 506 89
imp 501 507
imp 508 89
imp 285 509
imp 493 510
all 511
all 512
* 219 5
s 514
= 379 515
imp 516 89
all 517
imp 518 89
* 1 515
+ 520 117
= 17 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 519 526
imp 527 89
imp 528 89
imp 513 529
imp 530 89
imp 531 89
imp 350 532
imp 533 89
imp 534 89
all 535
imp 536 89
imp 537 89
all 538
imp 539 89
* 1 117
= 5 541
imp 542 89
imp 540 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 489 548
all 549
all 550
all 551
= 217 515
imp 553 89
all 554
imp 555 89
+ 520 132
= 17 557
imp 558 89
all 559
imp 560 89
imp 561 89
imp 556 562
imp 563 89
imp 564 89
imp 513 565
imp 566 89
imp 567 89
imp 350 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 540 109
imp 576 577
all 578
all 579
all 580
all 581
+ 218 1
= 583 51
imp 584 89
all 585
imp 586 89
= 17 0
imp 587 588
= 117 0
imp 590 588
= 165 494
imp 592 89
all 593
imp 594 89
v n10
* 5 596
s 597
+ 598 1
= 599 361
imp 600 89
all 601
imp 602 89
+ 366 597
= 132 604
imp 605 89
all 606
imp 607 89
imp 608 89
imp 603 609
imp 610 89
imp 285 611
imp 595 612
all 613
all 614
* 437 5
s 616
= 379 617
imp 618 89
all 619
imp 620 89
* 1 617
+ 622 117
= 17 623
imp 624 89
all 625
imp 626 89
imp 627 89
imp 621 628
imp 629 89
imp 630 89
imp 615 631
imp 632 89
imp 633 89
imp 350 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
* 1 17
= 643 132
imp 644 89
imp 642 645
imp 646 89
imp 647 89
all 648
imp 649 89
= 335 218
imp 651 89
all 652
imp 653 89
imp 590 89
* 218 1
= 656 17
imp 657 89
all 658
imp 659 89
imp 660 89
imp 655 661
imp 654 662
imp 663 89
imp 650 664
imp 665 89
imp 666 89
imp 591 667
imp 668 89
imp 669 89
imp 589 670
imp 671 89
v n9
* 5 673
s 674
+ 675 1
= 676 361
imp 677 89
all 678
imp 679 89
+ 366 674
= 132 681
imp 682 89
all 683
imp 684 89
imp 685 89
imp 680 686
imp 687 89
imp 285 688
imp 493 689
all 690
all 691
imp 692 529
imp 693 89
imp 694 89
imp 350 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 89
all 701
imp 702 89
= 64 117
imp 703 704
imp 672 705
all 706
all 707
all 708
all 709
all 710
= 335 117
imp 712 89
all 713
imp 714 89
= 59 132
imp 716 89
all 717
imp 718 89
imp 404 89
= 1 117
imp 720 721
imp 719 722
all 723
imp 724 89
imp 715 725
imp 726 89
imp 727 89
hyp
= 59 218
imp 730 89
all 731
imp 732 89
= 1 5
imp 354 458
all 735
all 736
imp 737 392
imp 738 89
imp 739 89
imp 350 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 89
all 746
imp 747 89
imp 354 510
all 749
all 750
imp 751 392
imp 752 89
imp 753 89
imp 350 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 759 89
all 760
imp 761 89
imp 762 404
spec 406 17 729
spec 763 1 764
= 165 218
imp 766 89
all 767
imp 768 89
imp 769 510
all 770
all 771
* 239 5
s 773
= 217 774
imp 775 89
all 776
imp 777 89
* 1 774
+ 779 132
= 17 780
imp 781 89
all 782
imp 783 89
imp 784 89
imp 778 785
imp 786 89
imp 787 89
imp 772 788
imp 789 89
imp 790 89
imp 350 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
= 133 51
imp 800 89
all 801
imp 802 89
imp 803 588
= 132 0
imp 805 588
imp 595 689
all 807
all 808
imp 809 631
imp 810 89
imp 811 89
imp 350 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 817 89
all 818
imp 819 89
= 64 218
imp 821 89
imp 820 822
imp 823 89
imp 824 89
all 825
imp 826 89
= 335 132
imp 828 89
all 829
imp 830 89
imp 805 89
* 132 1
= 833 5
imp 834 89
all 835
imp 836 89
imp 837 89
imp 832 838
imp 831 839
imp 840 89
imp 827 841
imp 842 89
imp 843 89
imp 806 844
imp 845 89
imp 846 89
imp 804 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 727 852
= 5 0
imp 728 854
imp 855 89
imp 853 856
mp 855 729 729
intro 858
intro 859
mp 857 729 860
intro 861
dne 862
mp 728 863 729
subst 799 5 0 864 729
mp 748 765 865
refl 1
law 867
subst 734 1 51 866 868
spec 92 117 729
subst 733 51 1 869 870
mp 719 729 871
intro 872
mp 853 729 729
intro 874
intro 875
mp 857 729 876
intro 877
dne 878
mp 727 879 729
= 70 218
imp 881 89
all 882
imp 883 89
spec 882 1 729
imp 587 590
= 218 0
imp 887 590
= 165 673
imp 889 89
all 890
imp 891 89
imp 892 612
all 893
all 894
s 442
* 896 5
s 897
= 379 898
imp 899 89
all 900
imp 901 89
* 1 898
+ 903 117
= 17 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 902 909
imp 910 89
imp 911 89
imp 895 912
imp 913 89
imp 914 89
imp 350 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 920 89
all 921
imp 922 89
= 643 355
imp 924 89
imp 923 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 887 89
imp 931 661
imp 654 932
imp 933 89
imp 930 934
imp 935 89
imp 936 89
imp 888 937
imp 938 89
imp 939 89
imp 886 940
imp 941 89
imp 820 821
imp 942 943
+ 355 1
= 945 51
imp 946 89
all 947
imp 948 89
imp 949 805
= 355 0
imp 951 805
= 165 596
imp 953 89
all 954
imp 955 89
v n11
* 5 957
s 958
+ 959 1
= 960 361
imp 961 89
all 962
imp 963 89
+ 366 958
= 132 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 964 970
imp 971 89
imp 285 972
imp 956 973
all 974
all 975
s 494
* 977 5
s 978
= 379 979
imp 980 89
all 981
imp 982 89
* 1 979
+ 984 117
= 17 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 983 990
imp 991 89
imp 992 89
imp 976 993
imp 994 89
imp 995 89
imp 350 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
= 643 442
imp 1005 89
imp 1004 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
= 335 355
imp 1012 89
all 1013
imp 1014 89
imp 951 89
* 355 1
= 1017 17
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1016 1022
imp 1015 1023
imp 1024 89
imp 1011 1025
imp 1026 89
imp 1027 89
imp 952 1028
imp 1029 89
imp 1030 89
imp 950 1031
imp 1032 89
= 64 355
imp 923 1034
imp 1033 1035
all 1036
+ 442 1
= 1038 51
imp 1039 89
all 1040
imp 1041 89
imp 1042 588
= 442 0
imp 1044 588
v n12
* 5 1046
s 1047
+ 1048 1
= 1049 361
imp 1050 89
all 1051
imp 1052 89
+ 366 1047
= 132 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1053 1059
imp 1060 89
imp 285 1061
imp 595 1062
all 1063
all 1064
imp 1065 631
imp 1066 89
imp 1067 89
imp 350 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
= 643 494
imp 1077 89
imp 1076 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
= 335 442
imp 1084 89
all 1085
imp 1086 89
imp 1044 89
* 442 1
= 1089 17
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1088 1094
imp 1087 1095
imp 1096 89
imp 1083 1097
imp 1098 89
imp 1099 89
imp 1045 1100
imp 1101 89
imp 1102 89
imp 1043 1103
imp 1104 89
imp 493 973
all 1106
all 1107
imp 1108 529
imp 1109 89
imp 1110 89
imp 350 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
= 64 442
imp 1119 1120
imp 1105 1121
all 1122
all 1123
+ 494 1
= 1125 51
imp 1126 89
all 1127
imp 1128 89
imp 1129 588
v n13
* 5 1131
s 1132
+ 1133 1
= 1134 361
imp 1135 89
all 1136
imp 1137 89
+ 366 1132
= 132 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 285 1146
imp 595 1147
all 1148
all 1149
imp 1150 631
imp 1151 89
imp 1152 89
imp 350 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 645
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
= 335 494
imp 1167 89
all 1168
imp 1169 89
* 494 1
= 1171 17
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 655 1176
imp 1170 1177
imp 1178 89
imp 1166 1179
imp 1180 89
imp 1181 89
imp 591 1182
imp 1183 89
imp 1184 89
imp 1130 1185
imp 1186 89
imp 493 1062
all 1188
all 1189
imp 1190 529
imp 1191 89
imp 1192 89
imp 350 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 704
imp 1187 1202
all 1203
all 1204
all 1205
spec 710 117 729
spec 1206 132 1207
spec 1124 17 1208
spec 1037 1 1209
spec 944 5 1210
mp 849 1211 729
mp 576 1212 729
mp 716 885 1213
intro 1214
mp 884 729 1215
intro 1216
gen 1217
mp 851 880 1218
intro 1219
dne 1220
mp 719 729 1221
intro 1222
mp 728 873 1223
intro 1224
dne 1225
intro 1226
intro 1227
gen 1228
gen 1229
gen 1230
gen 1231
intro 1232
* 5 17
= 1234 132
= 541 218
= 217 617
imp 1237 89
all 1238
imp 1239 89
+ 622 132
= 17 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1240 1246
imp 1247 89
imp 1248 89
imp 615 1249
imp 1250 89
imp 1251 89
imp 350 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 892 973
all 1261
all 1262
= 217 898
imp 1264 89
all 1265
imp 1266 89
+ 903 132
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1267 1273
imp 1274 89
imp 1275 89
imp 1263 1276
imp 1277 89
imp 1278 89
imp 350 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1263 912
imp 1288 89
imp 1289 89
imp 350 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 109
imp 1287 1299
imp 956 1062
all 1301
all 1302
= 217 979
imp 1304 89
all 1305
imp 1306 89
+ 984 132
= 17 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1307 1313
imp 1314 89
imp 1315 89
imp 1303 1316
imp 1317 89
imp 1318 89
imp 350 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1303 993
imp 1328 89
imp 1329 89
imp 350 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 109
imp 1327 1339
all 1340
imp 493 1147
all 1342
all 1343
imp 1344 565
imp 1345 89
imp 1346 89
imp 350 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1344 529
imp 1356 89
imp 1357 89
imp 350 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 109
imp 1355 1367
all 1368
all 1369
spec 581 218 729
spec 1370 117 1371
spec 1341 1 1372
spec 1300 5 1373
mp 642 1374 729
mp 1260 1375 729
subst 1236 1 5 1376 729
intro 1377
mp 644 729 729
intro 1379
intro 1380
mp 646 729 1381
intro 1382
dne 1383
mp 644 1378 1384
intro 1385
mp 642 729 729
intro 1387
intro 1388
mp 646 729 1389
intro 1390
dne 1391
mp 642 1386 1392
intro 1393
mp 647 1394 729
mp 1235 729 1395
intro 1396
gen 1397
mp 649 729 1398
intro 1399
dne 1400
intro 1401
mp 663 729 729
intro 1403
intro 1404
mp 665 729 1405
intro 1406
dne 1407
mp 663 1402 1408
intro 1409
mp 650 729 729
intro 1411
intro 1412
mp 665 729 1413
intro 1414
dne 1415
mp 650 1410 1416
intro 1417
mp 666 729 729
intro 1419
intro 1420
mp 668 729 1421
intro 1422
dne 1423
mp 666 1418 1424
intro 1425
mp 591 729 729
intro 1427
intro 1428
mp 668 729 1429
intro 1430
dne 1431
mp 591 1426 1432
intro 1433
mp 669 729 729
intro 1435
intro 1436
mp 671 729 1437
intro 1438
dne 1439
mp 669 1434 1440
intro 1441
mp 589 729 729
intro 1443
intro 1444
mp 671 729 1445
intro 1446
dne 1447
mp 589 1442 1448
intro 1449
mp 672 1450 729
intro 1451
intro 1452
gen 1453
gen 1454
gen 1455
gen 1456
gen 1457
mp 711 1233 1458
intro 1459
= 165 896
imp 1461 89
all 1462
imp 1463 89
imp 1464 510
all 1465
all 1466
s 219
* 1468 5
s 1469
= 217 1470
imp 1471 89
all 1472
imp 1473 89
* 1 1470
+ 1475 132
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
imp 1483 89
imp 1467 1484
imp 1485 89
imp 1486 89
imp 350 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
= 379 1470
imp 1496 89
all 1497
imp 1498 89
+ 1475 117
= 17 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1499 1505
imp 1506 89
imp 1507 89
imp 1467 1508
imp 1509 89
imp 1510 89
imp 350 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 109
imp 1495 1520
all 1521
all 1522
imp 580 1523
all 1524
= 217 337
imp 1526 89
all 1527
imp 1528 89
+ 342 132
= 17 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 1529 1535
imp 1536 89
imp 1537 89
imp 737 1538
imp 1539 89
imp 1540 89
imp 350 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 748 109
imp 1549 1550
all 1551
all 1552
ind 580
= 17 1
mp 748 765 729
subst 734 1 51 1556 868
spec 763 5 764
mp 1549 1558 729
subst 1555 51 1 1557 1559
intro 1560
intro 1561
gen 1562
gen 1563
mp 1553 1554 1564
* 1 132
= 17 1566
imp 1567 89
imp 820 1568
imp 1569 89
imp 1570 89
all 1571
= 165 977
imp 1573 89
all 1574
imp 1575 89
imp 1576 689
all 1577
all 1578
s 437
* 1580 5
s 1581
= 379 1582
imp 1583 89
all 1584
imp 1585 89
* 1 1582
+ 1587 117
= 17 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 1586 1593
imp 1594 89
imp 1595 89
imp 1579 1596
imp 1597 89
imp 1598 89
imp 350 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
* 1 218
= 5 1608
imp 1609 89
imp 923 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1607 1615
imp 441 612
all 1617
all 1618
imp 1619 478
imp 1620 89
imp 1621 89
imp 350 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
* 1 355
= 5 1631
imp 1632 89
imp 1119 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1630 1638
all 1639
spec 551 117 729
spec 1640 17 1641
spec 1616 5 1642
mp 1495 1643 729
= 17 1608
imp 1645 89
imp 923 1646
imp 1647 89
imp 1648 89
all 1649
= 217 1582
imp 1651 89
all 1652
imp 1653 89
+ 1587 132
= 17 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1654 1660
imp 1661 89
imp 1662 89
imp 1579 1663
imp 1664 89
imp 1665 89
imp 350 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
s 673
= 165 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 612
all 1680
all 1681
s 896
* 1683 5
s 1684
= 379 1685
imp 1686 89
all 1687
imp 1688 89
* 1 1685
+ 1690 117
= 17 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 1689 1696
imp 1697 89
imp 1698 89
imp 1682 1699
imp 1700 89
imp 1701 89
imp 350 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1004 1633
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1710 1715
imp 441 973
all 1717
all 1718
imp 1719 478
imp 1720 89
imp 1721 89
imp 350 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
* 1 442
= 5 1731
imp 1732 89
imp 1201 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1730 1738
all 1739
spec 551 132 729
spec 1740 117 1741
spec 1716 5 1742
mp 1674 1743 729
= 117 17
= 132 1
* 5 218
* 17 355
= 1748 1
mp 1645 729 729
intro 1750
intro 1751
mp 1647 729 1752
intro 1753
dne 1754
refl 17
law 1756
subst 721 17 1608 1755 1757
= 1748 1631
imp 895 1276
imp 1760 89
imp 1761 89
imp 350 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
+ 219 1
= 1771 979
imp 1772 89
all 1773
imp 1774 89
+ 984 218
= 17 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1775 1781
imp 1782 89
imp 1783 89
imp 976 1784
imp 1785 89
imp 1786 89
imp 350 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1004 1555
imp 1795 1796
= 165 957
imp 1798 89
all 1799
imp 1800 89
imp 1801 1062
all 1802
all 1803
* 1675 5
s 1805
= 217 1806
imp 1807 89
all 1808
imp 1809 89
* 1 1806
+ 1811 132
= 17 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1810 1817
imp 1818 89
imp 1819 89
imp 1804 1820
imp 1821 89
imp 1822 89
imp 350 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
= 379 1806
imp 1832 89
all 1833
imp 1834 89
+ 1811 117
= 17 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1835 1841
imp 1842 89
imp 1843 89
imp 1804 1844
imp 1845 89
imp 1846 89
imp 350 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 109
imp 1831 1856
all 1857
spec 1858 5 729
spec 1797 1 1859
= 117 1747
imp 1861 89
imp 1770 1862
mp 1770 729 729
intro 1864
intro 1865
mp 1863 729 1866
intro 1867
dne 1868
mp 1770 1860 1869
mp 923 729 729
intro 1871
intro 1872
mp 1647 729 1873
intro 1874
dne 1875
mp 923 1870 1876
refl 1747
law 1878
subst 1759 5 1 1877 1879
subst 1749 1608 17 1758 1880
mp 1861 729 729
intro 1882
intro 1883
mp 1863 729 1884
intro 1885
dne 1886
subst 1746 1747 17 1881 1887
mp 1745 729 1888
intro 1889
gen 1890
mp 1650 1744 1891
intro 1892
dne 1893
mp 37 729 1894
intro 1895
gen 1896
mp 1572 1644 1897
intro 1898
dne 1899
intro 1900
intro 1901
gen 1902
gen 1903
intro 1904
gen 1905
mp 1525 1565 1906
gen 1907
mp 582 1460 1908
intro 1909
imp 1572 89
= 117 1608
imp 1912 89
imp 923 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
* 219 17
s 1919
= 7 1920
imp 1921 89
all 1922
imp 1923 89
* 1 1920
+ 1925 5
= 117 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1924 1931
imp 1932 89
imp 1933 89
all 1934
= 218 278
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 276 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
all 1945
spec 435 5 729
spec 1946 1 1947
spec 433 117 1948
= 132 1631
imp 1950 89
imp 1004 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
spec 1954 1 729
= 132 343
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 341 1962
imp 1963 89
= 355 278
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 276 1969
imp 1970 89
= 355 681
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 680 1976
imp 1977 89
imp 1971 1978
imp 595 1979
all 1980
all 1981
= 165 617
imp 1983 89
all 1984
imp 1985 89
+ 622 17
= 132 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1986 1992
imp 1993 89
imp 1994 89
imp 1982 1995
imp 1996 89
imp 1997 89
imp 1964 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
spec 921 17 729
* 51 17
s 2005
= 335 2006
imp 2007 89
all 2008
imp 2009 89
* 1 2006
+ 2011 51
= 117 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2010 2017
imp 2018 89
* 164 132
s 2020
= 7 2021
imp 2022 89
all 2023
imp 2024 89
* 1 2021
+ 2026 5
= 218 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2025 2032
imp 2033 89
* 359 132
s 2035
= 497 2036
imp 2037 89
all 2038
imp 2039 89
* 1 2036
+ 2041 495
= 218 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2040 2047
imp 2048 89
imp 2034 2049
imp 493 2050
all 2051
all 2052
imp 2053 1934
imp 2054 89
imp 2055 89
imp 2019 2056
imp 2057 89
spec 2001 5 729
mp 2019 729 729
= 379 977
imp 2061 89
all 2062
imp 2063 89
* 239 218
s 2065
= 7 2066
imp 2067 89
all 2068
imp 2069 89
* 1 2066
+ 2071 5
= 355 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2070 2077
imp 2078 89
s 239
* 2080 218
s 2081
= 676 2082
imp 2083 89
all 2084
imp 2085 89
* 1 2082
+ 2087 674
= 355 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2086 2093
imp 2094 89
imp 2079 2095
imp 2064 2096
* 164 355
s 2098
= 7 2099
imp 2100 89
all 2101
imp 2102 89
* 1 2099
+ 2104 5
= 442 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
* 359 355
s 2113
= 599 2114
imp 2115 89
all 2116
imp 2117 89
* 1 2114
+ 2119 597
= 442 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2118 2125
imp 2126 89
imp 2112 2127
imp 1679 2128
all 2129
spec 2130 5 729
spec 2097 1 2131
= 1038 896
imp 2133 89
all 2134
imp 2135 89
= 379 494
imp 2137 89
all 2138
imp 2139 89
= 1125 5
imp 2141 89
all 2142
imp 2143 89
= 379 5
imp 2145 89
all 2146
imp 2147 89
imp 2144 2148
imp 2140 2149
= 217 17
imp 2151 89
all 2152
imp 2153 89
= 217 5
imp 2155 89
all 2156
imp 2157 89
imp 113 2158
imp 2154 2159
all 2160
spec 130 6 729
spec 2161 355 2162
spec 2150 437 2163
mp 493 2164 729
spec 107 355 729
mp 2136 2165 2166
mp 1464 2132 2167
mp 2034 2168 729
intro 2169
intro 2170
gen 2171
gen 2172
mp 2053 729 2173
mp 1933 2174 729
intro 2175
mp 2055 2060 2176
intro 2177
mp 2058 2059 2178
intro 2179
mp 2003 2004 2180
intro 2181
mp 923 729 2182
* 1468 17
s 2184
= 358 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 356
= 117 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
= 217 2185
imp 2199 89
all 2200
imp 2201 89
+ 2190 132
= 117 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2202 2208
imp 2209 89
* 1580 117
s 2211
= 1771 2212
imp 2213 89
all 2214
imp 2215 89
* 1 2212
+ 2217 218
= 132 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2216 2223
imp 2224 89
= 7 2212
imp 2226 89
all 2227
imp 2228 89
+ 2217 5
= 132 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2229 2235
imp 2236 89
imp 2237 1746
imp 2225 2238
* 1683 132
s 2240
= 165 2241
imp 2242 89
all 2243
imp 2244 89
* 1 2241
+ 2246 17
= 218 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2245 2252
imp 2253 89
= 7 2241
imp 2255 89
all 2256
imp 2257 89
+ 2246 5
= 218 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2258 2264
imp 2265 89
imp 2266 109
imp 2254 2267
all 2268
= 165 2066
imp 2270 89
all 2271
imp 2272 89
+ 2071 17
= 355 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2273 2279
imp 2280 89
imp 2079 109
imp 2281 2282
all 2283
all 2284
= 442 307
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 305 2290
imp 2291 89
= 442 319
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 318 2297
imp 2298 89
imp 2299 109
imp 2292 2300
all 2301
all 2302
all 2303
spec 332 17 729
spec 2304 5 2305
spec 2285 216 2306
spec 2269 117 2307
spec 2239 1608 2308
mp 2210 2309 729
= 1771 219
imp 2311 89
all 2312
imp 2313 89
+ 437 1
= 2315 437
imp 2316 89
all 2317
imp 2318 89
* 437 117
s 2320
= 7 2321
imp 2322 89
all 2323
imp 2324 89
* 1 2321
+ 2326 5
= 132 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2325 2332
imp 2333 89
= 445 2212
imp 2335 89
all 2336
imp 2337 89
+ 2217 443
= 132 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2338 2344
imp 2345 89
imp 2334 2346
imp 2319 2347
imp 1464 2050
all 2349
spec 2350 132 729
spec 2348 1 2351
spec 97 216 729
mp 2314 2352 2353
mp 1933 2354 729
mp 2198 2310 2355
mp 1912 2183 2356
intro 2357
mp 1915 1957 2358
intro 2359
mp 1956 729 2360
intro 2361
gen 2362
mp 1935 1949 2363
intro 2364
dne 2365
intro 2366
mp 477 729 729
intro 2368
intro 2369
mp 479 729 2370
intro 2371
dne 2372
mp 477 2367 2373
intro 2374
mp 461 729 729
intro 2376
intro 2377
mp 479 729 2378
intro 2379
dne 2380
mp 461 2375 2381
intro 2382
mp 480 729 729
intro 2384
intro 2385
mp 482 729 2386
intro 2387
dne 2388
mp 480 2383 2389
intro 2390
mp 350 729 729
intro 2392
intro 2393
mp 482 729 2394
intro 2395
dne 2396
mp 350 2391 2397
intro 2398
mp 483 2399 729
mp 1918 729 2400
intro 2401
gen 2402
mp 485 729 2403
intro 2404
dne 2405
mp 1911 729 2406
intro 2407
gen 2408
mp 488 729 2409
intro 2410
dne 2411
intro 2412
gen 2413
gen 2414
gen 2415
mp 552 1910 2416
intro 2417
imp 294 89
all 2419
* 301 1
+ 2421 5
= 2422 17
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 318 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
* 181 5
spec 424 2433 729
spec 2432 17 2434
imp 326 89
all 2436
imp 2437 89
spec 2436 1 729
= 2422 218
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 318 2444
imp 2445 89
imp 2446 326
* 164 218
s 2448
= 7 2449
imp 2450 89
all 2451
imp 2452 89
* 2449 1
+ 2454 5
= 2455 355
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2453 2460
imp 2461 89
* 1 2449
+ 2463 5
= 355 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2453 2469
imp 2470 89
imp 2462 2471
all 2472
= 287 442
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 276 2478
imp 2479 89
= 442 278
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 276 2485
imp 2486 89
imp 2480 2487
all 2488
all 2489
spec 429 117 729
spec 2490 17 2491
spec 2473 5 2492
spec 2447 1 2493
mp 294 2494 729
mp 285 2439 2495
intro 2496
mp 2438 729 2497
intro 2498
gen 2499
mp 2420 2435 2500
intro 2501
dne 2502
gen 2503
gen 2504
gen 2505
mp 436 2418 2506
intro 2507
mp 276 729 729
intro 2509
intro 2510
mp 293 729 2511
intro 2512
dne 2513
mp 276 729 2514
mp 291 729 729
intro 2516
intro 2517
mp 293 729 2518
intro 2519
dne 2520
spec 309 1 729
= 218 1
* 301 5
+ 2524 17
= 2525 42
= 2421 306
spec 66 272 729
spec 2527 1 2528
refl 287
law 2530
subst 2526 286 277 2529 2531
= 1 2525
subst 2533 287 132 729 2531
subst 2523 287 278 2532 2534
mp 279 2522 2535
intro 2536
mp 311 729 2537
intro 2538
gen 2539
mp 290 2521 2540
intro 2541
dne 2542
mp 282 2515 2543
intro 2544
intro 2545
gen 2546
gen 2547
gen 2548
gen 2549
mp 430 2508 2550
intro 2551
= 257 164
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 256 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 423 2562
all 2563
= 7 164
imp 2565 89
all 2566
imp 2567 89
* 164 1
+ 2569 5
= 2570 0
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2568 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
ind 423
+ 58 0
= 2582 0
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 412 2587
imp 2588 89
spec 2578 0 729
spec 412 1 729
mp 412 729 2591
* 181 0
+ 2593 0
= 2594 0
spec 2584 0 729
* 6 0
+ 2597 0
= 2598 1
mul0 181
law 2600
add0 2593
law 2602
subst 2599 2593 0 2601 2603
mp 2595 2596 2604
intro 2605
mp 2586 2592 2606
intro 2607
mp 2589 2590 2608
intro 2609
mp 2580 2581 2610
= 7 216
imp 2612 89
all 2613
imp 2614 89
+ 227 5
= 2616 239
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
mp 417 729 729
intro 2627
intro 2628
mp 419 729 2629
intro 2630
dne 2631
= 7 219
imp 2633 89
all 2634
imp 2635 89
* 219 1
+ 2637 5
= 2638 216
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2636 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
= 6 239
imp 2649 89
+ 359 1
= 2651 216
imp 2652 89
all 2653
imp 2654 89
+ 227 164
= 2656 239
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2655 2661
imp 2662 89
spec 2646 6 729
= 165 216
imp 2665 89
all 2666
imp 2667 89
= 164 1
imp 2669 89
+ 2080 1
= 2671 5
imp 2672 89
all 2673
imp 2674 89
imp 2670 2675
imp 2148 2676
spec 203 6 729
spec 2677 239 2678
mp 2668 2679 729
mp 2650 2680 729
mp 2655 729 2681
+ 244 6
= 2683 164
spec 2658 1 729
+ 224 164
= 2686 1
s 257
+ 224 17
s 2689
= 2690 181
refl 2688
law 2692
subst 2691 257 17 729 2693
addS 244 5
law 2695
subst 2687 2688 164 2694 2696
mp 2684 2685 2697
intro 2698
mp 2660 2682 2699
intro 2700
mp 2663 2664 2701
intro 2702
mp 2648 729 2703
intro 2704
= 408 216
imp 2706 89
all 2707
imp 2708 89
+ 227 0
= 2710 239
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2709 2715
imp 2716 89
spec 2646 0 729
spec 412 117 729
mp 2709 729 2719
* 239 181
+ 2721 0
= 2722 164
spec 2712 181 729
* 216 6
+ 2725 0
= 2726 1
+ 244 239
+ 224 216
= 2729 1
+ 64 1
+ 64 164
= 2731 2732
= 1 216
= 1 164
refl 6
law 2736
subst 2735 6 239 729 2737
refl 239
law 2739
subst 2734 239 6 2738 2740
+ 58 6
refl 2742
law 2743
subst 2733 6 239 2741 2744
subst 2730 2683 164 2697 2745
mulS 239 1
law 2747
add0 2721
law 2749
subst 2727 2721 2728 2748 2750
subst 2727 2728 164 2746 2751
mp 2723 2724 2752
intro 2753
mp 2714 2720 2754
intro 2755
mp 2717 2718 2756
intro 2757
mp 2648 729 2758
intro 2759
mp 2650 2705 2760
intro 2761
dne 2762
mp 2648 729 2763
intro 2764
gen 2765
mp 416 2632 2766
intro 2767
dne 2768
intro 2769
mp 256 729 729
intro 2771
intro 2772
mp 419 729 2773
intro 2774
dne 2775
mp 256 2770 2776
mp 2626 729 2777
intro 2778
gen 2779
mp 422 729 2780
intro 2781
dne 2782
intro 2783
gen 2784
mp 2564 2611 2785
gen 2786
mp 425 2552 2787
intro 2788
imp 102 412
spec 171 0 729
spec 2790 1 2791
spec 102 1 729
mp 102 2792 2793
gen 2794
mp 413 2789 2795
intro 2796
= 5 51
= 17 51
= 217 2006
imp 2800 89
all 2801
imp 2802 89
+ 2011 132
= 117 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2803 2809
imp 2810 89
= 7 2006
imp 2812 89
all 2813
imp 2814 89
+ 2011 5
= 117 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2815 2821
imp 2822 89
= 117 1
imp 2823 2824
imp 2811 2825
* 51 117
s 2827
= 165 2828
imp 2829 89
all 2830
imp 2831 89
* 1 2828
+ 2833 17
= 132 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 2832 2839
imp 2840 89
= 7 2828
imp 2842 89
all 2843
imp 2844 89
+ 2833 5
= 132 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2845 2851
imp 2852 89
imp 2853 109
imp 2841 2854
all 2855
= 355 307
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 305 2861
imp 2862 89
= 355 319
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 318 2868
imp 2869 89
imp 2870 109
imp 2863 2871
all 2872
all 2873
all 2874
spec 332 5 729
spec 2875 1 2876
spec 330 0 2877
spec 2856 17 2878
spec 2826 51 2879
mp 391 2880 729
mp 350 2881 729
intro 2882
mp 391 729 729
intro 2884
intro 2885
mp 393 729 2886
intro 2887
dne 2888
mp 391 2883 2889
intro 2890
mp 378 729 729
intro 2892
intro 2893
mp 393 729 2894
intro 2895
dne 2896
mp 378 2891 2897
intro 2898
mp 394 729 729
intro 2900
intro 2901
mp 396 729 2902
intro 2903
dne 2904
mp 394 2899 2905
intro 2906
mp 396 729 2394
intro 2908
dne 2909
mp 350 2907 2910
intro 2911
mp 397 2912 729
mp 2799 729 2913
intro 2914
gen 2915
mp 399 729 2916
intro 2917
dne 2918
mp 2798 729 2919
intro 2920
gen 2921
mp 402 729 2922
intro 2923
dne 2924
intro 2925
gen 2926
gen 2927
mp 407 2797 2928
intro 2929
+ 2421 17
= 2931 218
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 305 2936
imp 2937 89
* 216 218
s 2939
= 379 2940
imp 2941 89
all 2942
imp 2943 89
* 2940 1
+ 2945 117
= 2946 355
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2944 2951
imp 2952 89
= 7 2940
imp 2954 89
all 2955
imp 2956 89
+ 2945 5
= 2958 355
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2957 2963
imp 2964 89
imp 2965 1555
imp 2953 2966
* 219 355
s 2968
= 165 2969
imp 2970 89
all 2971
imp 2972 89
* 2969 1
+ 2974 17
= 2975 442
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2973 2980
imp 2981 89
= 7 2969
imp 2983 89
all 2984
imp 2985 89
+ 2974 5
= 2987 442
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2986 2992
imp 2993 89
imp 2994 109
imp 2982 2995
all 2996
= 245 494
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 243 3002
imp 3003 89
= 257 494
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 256 3009
imp 3010 89
imp 3011 109
imp 3004 3012
all 3013
all 3014
spec 269 132 729
spec 3015 271 3016
spec 2997 5 3017
spec 2967 1 3018
* 1 2940
+ 3020 5
= 355 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 2957 3026
imp 3027 89
imp 3028 2965
* 2099 1
+ 3030 5
= 3031 442
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 2103 3036
imp 3037 89
imp 2112 3038
all 3039
= 494 278
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 276 3045
imp 3046 89
= 287 494
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 276 3052
imp 3053 89
imp 3047 3054
all 3055
all 3056
spec 298 132 729
spec 3057 117 3058
spec 3040 17 3059
spec 3029 5 3060
mp 314 3061 729
mp 2938 3019 3062
spec 3029 1 3060
mp 326 3064 729
mp 2446 3063 3065
intro 3066
intro 3067
gen 3068
gen 3069
gen 3070
gen 3071
gen 3072
mp 333 2930 3073
intro 3074
mp 284 729 2511
intro 3076
dne 3077
mp 276 729 3078
mp 282 729 729
intro 3080
intro 3081
mp 284 729 3082
intro 3083
dne 3084
spec 2933 1 729
= 2525 1
= 1 218
refl 132
law 3089
subst 3088 132 278 729 3090
subst 3087 278 132 3091 2532
mp 288 3086 3092
intro 3093
mp 2935 729 3094
intro 3095
gen 3096
mp 281 3085 3097
intro 3098
dne 3099
mp 291 3079 3100
intro 3101
intro 3102
gen 3103
gen 3104
gen 3105
gen 3106
mp 299 3075 3107
intro 3108
imp 229 89
all 3110
= 225 2689
+ 1 132
+ 1 117
= 3113 3114
= 132 117
imp 3115 3116
+ 1 218
= 3118 13
= 218 5
imp 3119 3120
all 3121
spec 46 117 729
spec 3122 17 3123
spec 3117 224 3124
+ 1919 132
= 3126 1
= 355 1
+ 2637 117
+ 1919 117
= 3129 3130
= 1 17
= 8 117
imp 3133 89
all 3134
imp 3135 89
imp 3136 1555
imp 126 3137
spec 207 5 729
spec 3138 1 3139
= 379 219
imp 3141 89
all 3142
imp 3143 89
= 217 437
imp 3145 89
all 3146
imp 3147 89
+ 514 117
= 3149 355
+ 2637 132
= 3151 355
imp 3152 192
imp 3150 3153
imp 3148 3154
= 1771 896
imp 3156 89
all 3157
imp 3158 89
+ 616 132
= 3160 442
* 437 1
+ 3162 218
= 3163 442
imp 3164 192
imp 3161 3165
imp 3159 3166
all 3167
= 2315 977
imp 3169 89
all 3170
imp 3171 89
+ 897 218
= 3173 494
* 896 1
+ 3175 17
= 3176 494
imp 3177 192
imp 3174 3178
imp 3172 3179
all 3180
all 3181
= 217 1675
imp 3183 89
all 3184
imp 3185 89
+ 978 117
= 3187 673
* 977 1
+ 3189 17
= 3190 673
imp 3191 192
imp 3188 3192
imp 3186 3193
all 3194
all 3195
all 3196
= 225 596
= 228 596
imp 3199 192
imp 3198 3200
imp 223 3201
all 3202
all 3203
all 3204
all 3205
spec 237 218 729
spec 3206 132 3207
spec 3197 17 3208
spec 3182 117 3209
spec 3168 1 3210
spec 3155 5 3211
mp 3144 3212 729
mp 229 3213 729
mp 226 3214 729
mp 113 3140 3215
= 1771 437
imp 3217 89
all 3218
imp 3219 89
= 3126 355
= 3129 355
imp 3222 3136
imp 3221 3223
imp 3220 3224
= 2315 896
imp 3226 89
all 3227
imp 3228 89
+ 616 218
= 3230 442
+ 3162 132
= 3232 442
imp 3233 192
imp 3231 3234
imp 3229 3235
all 3236
+ 896 1
= 3238 977
imp 3239 89
all 3240
imp 3241 89
+ 897 355
= 3243 494
imp 3244 3178
imp 3242 3245
all 3246
all 3247
spec 3197 117 3208
spec 3248 17 3249
spec 3237 5 3250
spec 3225 1 3251
mp 223 3252 729
mp 226 3253 729
mp 229 3254 729
mp 192 3216 3255
refl 5
law 3257
subst 3132 5 1 3256 3258
subst 734 1 5 3259 868
refl 2689
law 3261
subst 3131 5 1 3260 3262
= 1 3149
refl 228
law 3265
subst 3264 228 218 729 3266
subst 3128 228 2689 3263 3267
subst 3127 218 2689 3268 729
mp 3112 3125 3269
mp 1745 729 3270
intro 3271
gen 3272
mp 3111 729 3273
intro 3274
dne 3275
mp 37 729 3276
intro 3277
gen 3278
mp 248 729 3279
intro 3280
dne 3281
intro 3282
mp 261 729 729
intro 3284
intro 3285
mp 263 729 3286
intro 3287
dne 3288
mp 261 3283 3289
intro 3290
mp 263 729 2773
intro 3292
dne 3293
mp 256 3291 3294
intro 3295
mp 264 3296 729
intro 3297
mp 249 729 729
intro 3299
intro 3300
mp 251 729 3301
intro 3302
dne 3303
mp 249 3298 3304
intro 3305
mp 243 729 729
intro 3307
intro 3308
mp 251 729 3309
intro 3310
dne 3311
mp 243 3306 3312
intro 3313
mp 252 3314 729
intro 3315
intro 3316
gen 3317
gen 3318
gen 3319
gen 3320
mp 270 3109 3321
intro 3322
s 3126
+ 3324 1
= 3325 3126
imp 3326 89
all 3327
imp 3328 89
spec 177 225 729
+ 3149 1
= 3331 3126
imp 3332 89
all 3333
imp 3334 89
= 3325 3149
imp 3336 89
all 3337
imp 3338 89
+ 2320 218
s 3340
+ 3341 1
* 437 17
+ 3343 132
= 3342 3344
imp 3345 89
all 3346
imp 3347 89
+ 3344 1
= 3349 5
imp 3350 89
all 3351
imp 3352 89
= 3342 5
imp 3354 89
all 3355
imp 3356 89
imp 3353 3357
imp 3348 3358
* 896 132
+ 3360 355
s 3361
+ 3362 1
= 3363 17
imp 3364 89
all 3365
imp 3366 89
= 3363 5
imp 3368 89
all 3369
imp 3370 89
imp 113 3371
imp 3367 3372
all 3373
s 225
spec 130 3375 729
spec 3374 228 3376
spec 3359 225 3377
+ 1919 219
+ 3379 1
= 3380 3149
imp 3381 89
all 3382
imp 3383 89
= 3325 3379
imp 3385 89
all 3386
imp 3387 89
+ 2320 437
= 3342 3389
imp 3390 89
all 3391
imp 3392 89
+ 3389 1
= 3394 5
imp 3395 89
all 3396
imp 3397 89
imp 3398 3357
imp 3393 3399
spec 3374 2729 3376
spec 3400 228 3401
+ 1919 216
+ 3403 1
= 3404 3379
imp 3405 89
all 3406
imp 3407 89
= 3325 3403
imp 3409 89
all 3410
imp 3411 89
+ 2320 219
= 3342 3413
imp 3414 89
all 3415
imp 3416 89
+ 3413 1
= 3418 5
imp 3419 89
all 3420
imp 3421 89
imp 3422 3357
imp 3417 3423
+ 224 239
spec 3374 3425 3376
spec 3424 2729 3426
= 3375 3425
= 3324 1
imp 3429 3357
spec 115 3375 729
spec 3430 3425 3431
= 1 3403
addS 224 117
law 3434
refl 3425
law 3436
subst 3433 3425 3375 3435 3437
mp 3428 3432 3438
mp 3412 3427 3439
+ 1919 1
= 3441 1919
imp 3442 89
all 3443
imp 3444 89
+ 2320 1
= 3446 2320
imp 3447 89
all 3448
imp 3449 89
= 1771 5
imp 3451 89
all 3452
imp 3453 89
+ 2320 5
= 3418 3455
imp 3456 89
all 3457
imp 3458 89
imp 3454 3459
imp 3450 3460
+ 3360 1
= 3462 3360
imp 3463 89
all 3464
imp 3465 89
+ 3360 17
+ 3467 1
+ 3360 5
= 3468 3469
imp 3470 89
all 3471
imp 3472 89
imp 113 3473
imp 3466 3474
all 3475
* 977 218
+ 3477 1
= 3478 117
imp 3479 89
all 3480
imp 3481 89
+ 3477 17
+ 3483 1
= 3484 140
imp 3485 89
all 3486
imp 3487 89
imp 113 3488
imp 3482 3489
all 3490
all 3491
spec 149 224 729
spec 3492 224 3493
spec 3476 239 3494
spec 3461 216 3495
spec 97 224 729
mp 3445 3496 3497
mp 223 3498 729
mp 3408 3440 3499
mp 3388 3402 3500
+ 514 1
= 3502 3149
imp 3503 89
all 3504
imp 3505 89
= 3380 514
imp 3507 89
all 3508
imp 3509 89
= 3394 3343
imp 3511 89
all 3512
imp 3513 89
+ 3343 1
= 3515 5
imp 3516 89
all 3517
imp 3518 89
imp 3519 3398
imp 3514 3520
+ 3360 896
+ 3522 1
= 3523 17
imp 3524 89
all 3525
imp 3526 89
= 3523 5
imp 3528 89
all 3529
imp 3530 89
imp 113 3531
imp 3527 3532
all 3533
spec 130 2729 729
spec 3534 227 3535
spec 3521 228 3536
* 219 164
+ 3538 1
= 3539 514
imp 3540 89
all 3541
imp 3542 89
= 3380 3538
imp 3544 89
all 3545
imp 3546 89
* 437 239
= 3394 3548
imp 3549 89
all 3550
imp 3551 89
+ 3548 1
= 3553 5
imp 3554 89
all 3555
imp 3556 89
imp 3557 3398
imp 3552 3558
spec 3534 2725 3535
spec 3559 227 3560
= 2729 2725
= 3379 1
imp 3563 3398
spec 115 2729 729
spec 3564 2725 3565
= 1 3538
mulS 216 5
law 3568
refl 2725
law 3570
subst 3567 2725 2729 3569 3571
mp 3562 3566 3572
mp 3547 3561 3573
= 3553 616
imp 3575 89
all 3576
imp 3577 89
imp 2148 3578
imp 2319 3579
= 3238 896
imp 3581 89
all 3582
imp 3583 89
* 896 17
+ 3585 1
= 3586 897
imp 3587 89
all 3588
imp 3589 89
imp 113 3590
imp 3584 3591
all 3592
+ 977 1
= 3594 117
imp 3595 89
all 3596
imp 3597 89
* 977 17
+ 3599 1
= 3600 153
imp 3601 89
all 3602
imp 3603 89
imp 113 3604
imp 3598 3605
all 3606
all 3607
spec 162 216 729
spec 3608 216 3609
spec 3593 6 3610
spec 3580 1 3611
mp 2314 3612 2353
mp 200 3613 729
mp 3543 3574 3614
mp 3510 3537 3615
= 228 228
spec 3504 17 729
mp 3617 3618 3266
intro 3619
mp 3506 3616 3620
mp 3384 3501 3621
mp 3339 3378 3622
= 228 225
= 3149 1
imp 3625 3353
spec 115 228 729
spec 3626 225 3627
= 1 3126
refl 225
law 3630
subst 3629 225 218 729 3631
subst 3625 218 225 3632 729
mp 3624 3628 3633
mp 3335 3623 3634
mp 3329 3330 3635
intro 3636
imp 192 89
spec 214 1 729
spec 213 5 3639
mp 3638 3640 729
mp 200 3637 3641
intro 3642
dne 3643
intro 3644
intro 3645
intro 3646
gen 3647
gen 3648
gen 3649
gen 3650
gen 3651
gen 3652
mp 238 3323 3653
intro 3654
imp 734 89
spec 203 1 729
spec 202 5 3657
imp 126 89
imp 3659 3136
spec 194 5 729
spec 3660 1 3661
mp 188 3662 729
mp 192 3658 3663
imp 1555 126
spec 115 5 729
spec 3665 1 3666
subst 734 1 5 729 868
mp 109 3667 3668
mp 113 729 3669
intro 3670
mp 3656 3664 3671
intro 3672
gen 3673
gen 3674
mp 215 3655 3675
intro 3676
= 165 17
imp 3678 89
all 3679
imp 3680 89
spec 177 5 729
= 379 17
imp 3683 89
all 3684
imp 3685 89
imp 113 2148
imp 3686 3687
spec 2161 1 2162
spec 3688 5 3689
imp 1555 89
imp 3691 2148
imp 126 3692
spec 203 5 729
spec 3693 1 3694
mp 113 3695 729
mp 196 3696 729
mp 200 3690 3697
mp 192 3698 729
mp 3681 3682 3699
intro 3700
dne 3701
intro 3702
intro 3703
gen 3704
gen 3705
mp 208 3677 3706
intro 3707
spec 186 1 729
mp 180 3709 729
= 217 117
imp 3711 89
all 3712
imp 3713 89
spec 3712 1 729
+ 216 5
= 3716 1
= 1 138
refl 140
law 3719
subst 3718 140 17 729 3720
subst 721 17 140 3721 1757
= 3716 133
subst 3132 5 181 729 3258
+ 51 3114
+ 117 181
+ 132 6
= 1 3727
= 3727 1
+ 117 408
+ 51 5
+ 132 3731
= 3732 1
+ 51 118
+ 132 5
+ 51 3735
= 3736 408
= 133 3113
spec 15 117 729
spec 3738 1 3739
refl 3734
law 3741
subst 3737 118 3114 3740 3742
+ 132 408
+ 51 133
= 3744 3745
+ 218 8
+ 5 583
= 3747 3748
all 3749
spec 34 117 729
spec 3750 51 3751
spec 3746 1 3752
subst 3733 3734 3725 3743 3753
= 3727 133
= 6 1
+ 1 51
spec 15 1 729
spec 14 51 3758
+ 5 51
= 1 3760
= 3760 1
+ 1 0
s 3763
+ 5 0
s 3765
= 3766 181
add0 1
law 3768
refl 3764
law 3770
subst 3767 3763 1 3769 3771
addS 1 0
law 3773
subst 3762 3764 181 3772 3774
refl 3757
law 3776
subst 3761 3757 181 3775 3777
subst 3756 3757 408 3759 3778
refl 3726
law 3780
subst 3755 181 408 3779 3781
subst 3729 3730 3725 3754 3782
subst 3728 3726 3725 3783 3781
+ 51 117
+ 3785 1
+ 51 132
+ 3787 5
= 3788 1
+ 3787 1
= 3790 3745
+ 3731 1
+ 51 8
= 3792 3793
all 3794
spec 23 51 729
spec 3795 117 3796
spec 3791 1 3797
subst 3789 3734 3725 3743 3798
= 3716 13
= 216 1
+ 117 51
spec 3738 51 3739
+ 132 51
= 1 3804
= 3804 1
+ 117 0
s 3807
+ 132 0
s 3809
= 3810 181
add0 117
law 3812
refl 3808
law 3814
subst 3811 3807 117 3813 3815
addS 117 0
law 3817
subst 3806 3808 239 3816 3818
refl 3802
law 3820
subst 3805 3802 239 3819 3821
subst 3801 3802 3785 3803 3822
refl 379
law 3824
subst 3800 239 3785 3823 3825
subst 3717 3786 3725 3799 3826
subst 3717 3725 3726 3784 3827
subst 3723 181 5 3724 3828
subst 3717 140 17 3722 3829
mp 3683 3715 3830
intro 3831
mp 3714 729 3832
intro 3833
gen 3834
mp 184 3710 3835
intro 3836
dne 3837
mp 3686 729 3838
intro 3839
= 117 118
subst 734 1 0 729 868
= 1 3807
+ 17 0
add0 17
law 3845
refl 3844
law 3847
subst 3843 3844 17 3846 3848
subst 3841 0 1 3842 3849
subst 2824 25 5 729 3850
mp 37 729 3851
intro 3852
dne 3853
mp 3686 729 3854
intro 3855
mp 180 3840 3856
intro 3857
dne 3858
mp 3686 729 3859
intro 3860
gen 3861
mp 112 729 3862
intro 3863
dne 3864
intro 3865
intro 3866
gen 3867
gen 3868
mp 204 3708 3869
intro 3870
imp 200 89
= 8 164
imp 3873 89
all 3874
imp 3875 89
imp 3872 3876
all 3877
imp 194 3878
all 3879
imp 102 89
= 8 0
imp 3882 89
all 3883
imp 3884 89
imp 3881 3885
all 3886
ind 194
mp 102 729 2793
intro 3889
dne 3890
intro 3891
gen 3892
mp 3887 3888 3893
= 25 239
imp 3895 89
all 3896
imp 3897 89
= 8 216
imp 3899 89
all 3900
imp 3901 89
spec 171 1 729
spec 170 17 3903
= 133 5
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
= 8 132
imp 3910 89
all 3911
imp 3912 89
imp 3909 3913
spec 3914 1 729
= 217 6
imp 3916 89
all 3917
imp 3918 89
imp 3908 3919
spec 171 17 729
spec 3920 1 3921
mp 126 3922 729
subst 2158 181 5 3724 3923
mp 3686 729 3924
intro 3925
mp 3659 3915 3926
mp 3136 3904 3927
subst 3902 181 5 3724 3928
mp 3898 729 3929
intro 3930
gen 3931
mp 184 3710 3932
intro 3933
dne 3934
mp 3876 729 3935
intro 3936
= 8 239
imp 3938 89
all 3939
imp 3940 89
spec 102 6 729
subst 3941 0 1 3842 3942
mp 3876 729 3943
intro 3944
mp 180 3937 3945
intro 3946
dne 3947
intro 3948
gen 3949
intro 3950
gen 3951
mp 3880 3894 3952
mp 195 3871 3953
intro 3954
= 181 0
imp 3956 89
= 6 181
imp 3958 89
all 3959
imp 3960 89
imp 3957 3961
imp 186 3962
all 3963
= 0 0
imp 3965 89
= 0 181
imp 3967 89
all 3968
imp 3969 89
imp 3966 3970
ind 186
refl 0
law 3973
mp 3965 729 3974
intro 3975
dne 3976
intro 3977
mp 3971 3972 3978
= 181 181
spec 3959 1 729
refl 181
law 3982
mp 3980 3981 3983
intro 3984
intro 3985
intro 3986
gen 3987
mp 3964 3979 3988
mp 187 3955 3989
intro 3990
nz 1
law 3992
+ 5 181
= 3994 3765
+ 1 6
= 3996 3763
= 6 0
imp 3997 3998
+ 1 164
= 4000 13
= 164 5
imp 4001 4002
all 4003
spec 46 181 729
spec 4004 0 4005
spec 3999 5 4006
+ 17 6
= 4008 1
+ 164 5
= 4010 1
= 1 3844
add0 5
law 4013
refl 3765
law 4015
subst 4012 3765 5 4014 4016
subst 4011 5 3765 4017 729
+ 51 13
= 1 4010
+ 51 17
+ 4021 5
= 4022 1
+ 51 18
= 4024 408
= 25 42
spec 15 5 729
spec 4026 1 4027
refl 3793
law 4029
subst 4025 8 13 4028 4030
+ 4021 1
+ 51 25
= 4032 4033
spec 3795 5 3796
spec 4034 1 4035
subst 4023 3793 4019 4031 4036
= 4010 13
spec 4026 51 4027
+ 17 51
= 1 4040
= 4040 1
s 3844
= 4043 181
refl 3766
law 4045
subst 4044 3765 5 4014 4046
addS 5 0
law 4048
subst 4042 3766 6 4047 4049
refl 3760
law 4051
subst 4041 3760 6 4050 4052
subst 2669 3760 3731 4039 4053
refl 7
law 4055
subst 4038 6 3731 4054 4056
subst 4011 3792 4019 4037 4057
subst 4020 7 4019 4058 4056
+ 5 408
+ 17 3731
= 4061 1
+ 17 408
= 4063 4033
+ 117 8
+ 5 118
= 4065 4066
all 4067
spec 34 5 729
spec 4068 51 4069
spec 4064 1 4070
subst 4062 3793 4019 4031 4071
= 4008 25
refl 3994
law 4074
subst 4073 181 408 3779 4075
subst 4009 4060 4019 4072 4076
subst 4009 4019 7 4059 4077
subst 4009 7 3765 4018 4078
mp 3995 4007 4079
mp 3956 3993 4080
mp 89 729 4081
intro 4082
gen 4083
mp 175 729 4084
intro 4085
dne 4086
intro 4087
gen 4088
mp 178 3991 4089
intro 4090
= 379 164
imp 4092 89
all 4093
imp 4094 89
spec 4093 1 729
+ 239 5
= 4097 181
= 1 140
refl 25
law 4100
subst 4099 25 5 729 4101
subst 3132 5 25 4102 3258
= 4097 1
+ 51 42
s 25
s 140
= 1 4107
= 4107 1
+ 42 51
+ 5 117
+ 4111 51
= 4112 1
+ 1 4021
= 4060 3793
spec 34 1 729
spec 33 51 4116
spec 4115 17 4117
+ 1 4040
+ 5 3802
= 4120 8
= 118 3114
spec 15 17 729
spec 4122 51 4123
refl 4119
law 4125
subst 4121 4040 4021 4124 4126
+ 4111 1
= 4128 4066
spec 23 1 729
spec 22 17 4130
spec 4129 51 4131
subst 4113 4119 4114 4127 4132
subst 4113 4114 4105 4118 4133
s 42
= 1 4112
+ 42 0
s 4137
+ 4111 0
s 4139
= 4140 181
add0 42
law 4142
refl 4138
law 4144
subst 4141 4137 42 4143 4145
addS 42 0
law 4147
subst 4113 4138 4135 4146 4148
refl 4110
law 4150
subst 4136 4110 4135 4149 4151
= 4107 181
spec 4122 1 4123
refl 4106
law 4155
subst 4153 25 42 4154 4156
subst 4109 4135 4110 4152 4157
subst 4109 4110 4105 4134 4158
subst 4108 4106 4105 4159 4156
+ 3785 5
= 4161 1
+ 51 140
= 4163 408
refl 4033
law 4165
subst 4164 25 42 4154 4166
= 3786 3734
spec 3795 17 3796
spec 4168 1 4169
subst 4162 4033 4105 4167 4170
= 4097 13
= 239 1
= 1 3802
= 3802 1
= 3808 181
refl 4043
law 4177
subst 4176 3844 17 3846 4178
addS 17 0
law 4180
subst 4175 4043 164 4179 4181
refl 4040
law 4183
subst 4174 4040 164 4182 4184
subst 4173 4040 4021 4124 4185
refl 165
law 4187
subst 4172 164 4021 4186 4188
subst 4104 4032 4105 4171 4189
subst 4104 4105 4106 4160 4190
subst 4098 25 5 4103 4191
mp 166 4096 4192
intro 4193
mp 4095 729 4194
intro 4195
gen 4196
mp 112 729 4197
intro 4198
dne 4199
intro 4200
gen 4201
gen 4202
mp 172 4091 4203
intro 4204
* 218 117
+ 4206 1
= 4207 151
imp 4208 89
all 4209
imp 4210 89
* 355 132
+ 4212 1
= 4213 4206
imp 4214 89
all 4215
imp 4216 89
* 5 117
+ 4218 833
+ 4206 4219
= 4220 151
spec 4215 4219 729
* 17 132
+ 4223 64
+ 4212 4224
= 4225 541
+ 218 5
+ 355 17
= 1 4228
refl 4227
law 4230
subst 4229 4227 132 729 4231
subst 3088 132 4227 4232 3090
* 4228 5
+ 4223 4234
+ 4212 4235
* 4228 1
= 4236 4237
= 1 3735
refl 118
law 4240
subst 4239 118 17 729 4241
subst 721 17 118 4242 1757
= 4236 1
* 117 218
+ 4218 4245
+ 1608 4246
+ 64 4247
* 4227 118
* 4228 3735
= 1 4250
= 4250 1
+ 5 218
* 4253 3114
+ 17 355
+ 5 132
* 4255 4256
= 4257 1
+ 64 4218
+ 1608 4245
+ 4259 4260
+ 1234 4223
* 132 355
+ 356 4263
+ 4262 4264
= 4265 1
+ 4218 4260
+ 64 4267
+ 4223 4264
+ 1234 4269
+ 1234 1
= 4270 4271
+ 356 1
+ 4223 4273
+ 4223 1
+ 356 4275
= 4274 4276
+ 4245 8
+ 4245 1
+ 5 4279
= 4278 4280
all 4281
spec 34 4218 729
spec 4282 1608 4283
spec 4277 4245 4284
refl 4268
law 4286
subst 4272 4267 4247 4285 4287
+ 4262 1
+ 1234 4275
= 4289 4290
* 17 117
+ 4292 5
+ 4293 1
+ 4292 8
= 4294 4295
all 4296
spec 23 64 729
spec 4297 4218 4298
spec 4291 4260 4299
subst 4266 4268 4248 4288 4300
* 5 3114
* 218 3114
+ 4302 4303
* 17 4256
* 355 4256
+ 4305 4306
= 4307 1
+ 4259 4303
+ 4262 4306
= 4310 4289
= 4306 1
+ 656 4206
* 355 5
+ 4314 4212
= 4315 1
+ 1608 4206
+ 356 4212
= 4318 4273
= 1017 1631
spec 66 218 729
spec 4320 117 4321
refl 4317
law 4323
subst 4319 4206 4245 4322 4324
+ 1 4212
= 4315 4326
spec 4320 1 4321
refl 4313
law 4329
subst 4327 656 1608 4328 4330
subst 4316 4317 4260 4325 4331
* 355 8
+ 4314 1017
= 4333 4334
* 442 8
* 442 5
+ 4337 1089
= 4336 4338
all 4339
spec 74 218 729
spec 4340 1 4341
spec 4335 117 4342
subst 4312 4313 4260 4332 4343
refl 4309
law 4345
subst 4311 4303 4260 4344 4346
+ 1 4306
= 4307 4348
= 4305 1
+ 59 4218
+ 69 4223
+ 1 4223
= 4352 4353
= 70 643
spec 66 5 729
spec 4355 1 4356
refl 4351
law 4358
subst 4354 59 64 4357 4359
* 117 8
* 117 1
+ 153 4362
= 4361 4363
all 4364
spec 74 5 729
spec 4365 1 4366
spec 72 117 4367
subst 4350 4351 4259 4360 4368
refl 4304
law 4370
subst 4349 4302 4259 4369 4371
subst 4308 4309 4261 4347 4372
* 4255 1
+ 70 1017
= 4374 4375
* 140 1
+ 4362 59
= 4377 4378
all 4379
spec 80 5 729
spec 4380 218 4381
spec 4376 3114 4382
subst 4258 4304 4261 4373 4383
subst 4258 4261 4248 4301 4384
* 4253 118
* 4255 3735
= 4387 4374
refl 4386
law 4389
subst 4388 118 3114 3740 4390
* 1 3735
= 4250 4392
+ 1 355
= 945 4394
spec 15 218 729
spec 4395 5 4396
refl 4249
law 4398
subst 4393 4227 4253 4397 4399
subst 4252 4386 4254 4391 4400
subst 4252 4254 4248 4385 4401
subst 4251 4249 4248 4402 4399
+ 1608 4218
+ 64 4404
+ 4245 4405
+ 356 4223
+ 1234 4407
+ 4263 4408
= 4409 1
+ 4245 4404
+ 64 4411
+ 4263 4407
+ 1234 4413
= 4414 4271
= 4413 1
+ 4245 4218
+ 1608 4417
+ 4263 4223
+ 356 4419
= 4420 4273
+ 4263 1
+ 1 4263
= 4422 4423
spec 15 4245 729
spec 4424 4218 4425
refl 4418
law 4427
subst 4421 4417 4246 4426 4428
+ 4263 4273
+ 356 4422
= 4430 4431
* 218 442
+ 4433 8
+ 4433 1
+ 5 4435
= 4434 4436
all 4437
spec 34 4245 729
spec 4438 1608 4439
spec 4432 4218 4440
subst 4416 4418 4247 4429 4441
refl 4412
law 4443
subst 4415 4411 4247 4442 4444
+ 4263 4271
+ 1234 4422
= 4446 4447
spec 4438 64 4439
spec 4448 4404 4449
subst 4410 4412 4248 4445 4450
* 4227 1
+ 4218 4452
+ 4245 4453
+ 4263 4235
= 4455 4422
= 4235 1
+ 64 1608
+ 4218 4458
+ 1234 356
+ 4223 4460
= 4461 1
+ 4218 1608
+ 64 4463
+ 4223 356
+ 1234 4465
= 4466 4271
= 4275 4353
spec 15 4218 729
spec 4468 1608 4469
refl 4464
law 4471
subst 4467 4463 4404 4470 4472
+ 4223 4271
= 4474 4290
spec 4282 64 4283
spec 4475 1608 4476
subst 4462 4464 4405 4473 4477
= 4235 4275
= 4234 1
* 4253 1
* 4255 5
= 4482 1
+ 59 656
+ 69 4314
= 4485 1
+ 64 656
+ 1234 4314
= 4488 4271
refl 4487
law 4490
subst 4489 656 1608 4328 4491
+ 1 4314
= 4485 4493
refl 4484
law 4495
subst 4494 59 64 4357 4496
subst 4486 4487 4458 4492 4497
spec 4376 1 4382
subst 4483 4484 4458 4498 4499
= 4234 64
refl 4452
law 4502
subst 4501 4227 4253 4397 4503
subst 4480 4481 4458 4500 4504
refl 4453
law 4506
subst 4479 4452 4458 4505 4507
subst 4457 4459 4405 4478 4508
refl 4454
law 4510
subst 4456 4453 4405 4509 4511
+ 1 4235
= 4236 4513
+ 4206 4453
refl 4515
law 4516
subst 4514 4206 4245 4322 4517
subst 4244 4454 4406 4512 4518
subst 4244 4406 4248 4451 4519
subst 4244 4248 4249 4403 4520
subst 4238 118 17 4243 4521
subst 4226 4227 132 4233 4522
mp 4221 4222 4523
intro 4524
mp 4217 729 4525
intro 4526
gen 4527
mp 121 729 4528
intro 4529
dne 4530
mp 4211 729 4531
intro 4532
gen 4533
mp 136 729 4534
intro 4535
dne 4536
intro 4537
intro 4538
gen 4539
gen 4540
gen 4541
gen 4542
mp 163 4205 4543
intro 4544
+ 218 117
+ 4546 1
= 4547 138
imp 4548 89
all 4549
imp 4550 89
+ 355 132
+ 4552 1
= 4553 4546
imp 4554 89
all 4555
imp 4556 89
+ 4546 8
= 4558 138
spec 4555 8 729
+ 4552 18
= 4561 3114
+ 4228 1
= 4561 4563
= 4561 1
+ 117 218
+ 5 4566
+ 1 4567
+ 4227 118
+ 4228 3735
= 1 4570
= 4570 1
+ 4253 3114
+ 4255 4256
= 4574 1
+ 1 4566
+ 5 4576
spec 4068 1 4069
spec 32 4566 4578
+ 218 3114
+ 5 4580
+ 355 4256
+ 17 4582
= 4583 25
= 4582 1
+ 1 4546
+ 5 4552
= 4587 8
spec 4395 117 4396
refl 4586
law 4590
subst 4588 4546 4566 4589 4591
+ 355 8
+ 5 945
= 4593 4594
+ 442 8
+ 5 1038
= 4596 4597
all 4598
spec 34 218 729
spec 4599 1 4600
spec 4595 117 4601
subst 4585 4586 4576 4592 4602
refl 4581
law 4604
subst 4584 4580 4576 4603 4605
+ 4255 1
+ 17 945
= 4607 4608
+ 140 1
= 4610 4065
all 4611
spec 23 5 729
spec 4612 218 4613
spec 4609 3114 4614
subst 4575 4581 4577 4606 4615
subst 4575 4577 4568 4579 4616
+ 4253 118
+ 4255 3735
= 4619 4607
refl 4618
law 4621
subst 4620 118 3114 3740 4622
+ 1 3735
= 4570 4624
refl 4569
law 4626
subst 4625 4227 4253 4397 4627
subst 4572 4618 4573 4623 4628
subst 4572 4573 4568 4617 4629
subst 4571 4569 4568 4630 4627
+ 4566 13
+ 132 355
+ 5 17
+ 4633 4634
= 4635 1
+ 1 4253
+ 117 4637
+ 5 4255
+ 132 4639
= 4640 1
+ 117 4253
+ 1 4642
+ 132 4255
+ 5 4644
= 4645 8
+ 132 25
+ 17 133
= 4647 4648
spec 3750 5 3751
spec 4649 218 4650
refl 4643
law 4652
subst 4646 4642 4567 4651 4653
+ 132 8
+ 5 133
= 4655 4656
spec 3750 1 3751
spec 4657 4253 4658
subst 4641 4643 4568 4654 4659
+ 218 13
+ 117 4661
+ 355 4634
+ 132 4663
= 4664 133
= 4663 1
+ 1 4227
+ 5 4228
= 4668 8
refl 4667
law 4670
subst 4669 4227 4253 4397 4671
spec 4595 5 4601
subst 4666 4667 4637 4672 4673
refl 4662
law 4675
subst 4665 4661 4637 4674 4676
+ 4633 1
+ 132 945
= 4678 4679
+ 4227 1
= 4681 3747
all 4682
spec 23 117 729
spec 4683 218 4684
spec 4680 13 4685
subst 4636 4662 4638 4677 4686
subst 4636 4638 4568 4660 4687
+ 4566 8
+ 4633 18
= 4690 4678
refl 4689
law 4692
subst 4691 8 13 4028 4693
+ 1 18
= 4561 4695
refl 4558
law 4697
subst 4696 4546 4566 4589 4698
subst 4565 4689 4632 4694 4699
subst 4565 4632 4568 4688 4700
subst 4565 4568 4569 4631 4701
subst 4564 118 17 4243 4702
subst 4562 4227 132 4233 4703
mp 4559 4560 4704
intro 4705
mp 4557 729 4706
intro 4707
gen 4708
mp 121 729 4709
intro 4710
dne 4711
mp 4551 729 4712
intro 4713
gen 4714
mp 136 729 4715
intro 4716
dne 4717
intro 4718
intro 4719
gen 4720
gen 4721
gen 4722
gen 4723
mp 150 4545 4724
intro 4725
= 133 17
imp 4727 89
all 4728
imp 4729 89
= 583 117
imp 4731 89
all 4732
imp 4733 89
= 4655 17
spec 4732 8 729
+ 218 18
= 4737 1
= 4737 13
= 1 132
+ 218 17
= 1 4741
refl 3735
law 4743
subst 4742 3735 117 729 4744
refl 117
law 4746
subst 4740 117 3735 4745 4747
+ 1 4256
+ 3735 1
+ 4741 5
= 1 4751
= 4751 1
+ 4256 1
+ 17 218
+ 4755 5
= 4756 1
+ 5 3113
spec 32 132 4578
+ 17 4227
= 4760 25
= 583 3118
spec 15 132 729
spec 4762 1 4763
refl 4656
law 4765
subst 4761 133 3113 4764 4766
+ 4755 1
+ 17 583
= 4768 4769
spec 4612 132 4613
spec 4770 1 4771
subst 4757 4656 4758 4767 4772
subst 4757 4758 4749 4759 4773
= 4751 13
spec 4762 5 4763
refl 4750
law 4777
subst 4775 3735 4256 4776 4778
subst 4753 4754 4749 4774 4779
subst 4752 4750 4749 4780 4778
+ 132 13
+ 218 4634
= 4783 1
+ 5 4741
= 4785 8
refl 4624
law 4787
subst 4786 3735 4256 4776 4788
all 4595
spec 34 132 729
spec 4790 1 4791
spec 3749 5 4792
subst 4784 4624 4749 4789 4793
= 4737 583
refl 4655
law 4796
subst 4795 8 13 4028 4797
subst 4738 4782 4749 4794 4798
subst 4738 4749 4750 4781 4799
subst 4739 3735 117 4748 4800
subst 4738 118 17 4243 4801
mp 4735 4736 4802
intro 4803
mp 4734 729 4804
intro 4805
gen 4806
mp 121 729 4807
intro 4808
dne 4809
mp 4730 729 4810
intro 4811
gen 4812
mp 121 729 4813
intro 4814
dne 4815
intro 4816
intro 4817
gen 4818
gen 4819
gen 4820
mp 131 4726 4821
intro 4822
= 3765 1
spec 111 0 729
= 3844 1
subst 4826 5 1 729 4014
mp 4824 4825 4827
intro 4828
intro 4829
gen 4830
gen 4831
mp 116 4823 4832
intro 4833
= 3757 181
spec 105 51 729
= 1 6
subst 4837 181 408 3779 3983
subst 3762 408 181 4838 3759
mp 4835 4836 4839
intro 4840
gen 4841
mp 108 4834 4842
intro 4843
spec 100 1 729
spec 3 1 729
mp 3 4845 4846
intro 4847
gen 4848
mp 103 4844 4849
intro 4850
= 3763 1
spec 95 0 729
mp 4852 4853 3769
intro 4854
gen 4855
mp 98 4851 4856
intro 4857
spec 90 1 729
spec 56 1 729
mp 56 4859 4860
intro 4861
gen 4862
mp 93 4858 4863
intro 4864
* 69 181
* 5 181
* 17 4867
= 4866 4868
imp 84 4869
all 4870
* 59 0
* 1 0
* 5 4873
= 4872 4874
ind 84
* 69 0
= 4877 1
= 0 1
* 5 0
* 17 0
= 4881 70
= 1 4880
mul0 1
law 4884
refl 4873
law 4886
subst 4883 4873 0 4885 4887
refl 4880
law 4889
subst 4882 0 4873 4888 4890
= 1 4881
mul0 5
law 4893
subst 4892 4880 0 4894 4890
subst 4879 4880 4874 4891 4895
mul0 59
law 4897
subst 4878 0 4874 4896 4898
mp 4875 4876 4899
* 117 17
* 4901 6
= 4902 1
+ 82 69
* 4901 5
+ 4905 4901
= 4906 1
+ 83 69
* 117 69
+ 4909 4901
= 4910 1
+ 59 5
* 17 4912
+ 69 17
* 117 4914
= 4915 4362
* 17 6
= 1 4917
mulS 5 1
law 4919
refl 4867
law 4921
subst 4918 4867 4912 4920 4922
refl 4913
law 4924
subst 4916 4912 4867 4923 4925
= 1 4915
+ 69 1
* 117 4928
+ 4909 4362
= 4929 4930
* 132 8
* 132 5
+ 4933 833
= 4932 4934
all 4935
spec 74 17 729
spec 4936 59 4937
spec 4931 5 4938
subst 4927 4913 4908 4939 4925
subst 4911 4913 4868 4926 4940
+ 1 4901
= 4906 4942
refl 4904
law 4944
subst 4943 82 83 729 4945
subst 4907 4908 4868 4941 4946
mulS 69 1
law 4948
subst 4903 4904 4868 4947 4949
intro 4950
gen 4951
mp 4871 4900 4952
gen 4953
gen 4954
mp 87 4865 4955
intro 4956
+ 117 17
* 4958 5
= 4959 1
* 1 18
* 5 4958
= 4962 1
+ 643 64
+ 4218 1234
= 4965 1
+ 70 64
+ 153 1234
+ 153 1
= 4968 4969
spec 66 1 729
spec 65 5 4971
refl 4967
law 4973
subst 4970 64 59 4972 4974
+ 1 1234
= 4965 4976
spec 65 17 4971
refl 4964
law 4979
subst 4977 643 70 4978 4980
subst 4966 4967 77 4975 4981
* 5 118
+ 4218 59
= 4983 4984
spec 74 1 729
spec 73 17 4986
spec 4985 5 4987
subst 4963 4964 77 4982 4988
* 4958 1
* 1 4958
= 4990 4991
spec 66 18 729
spec 4992 1 4993
subst 4960 4961 77 4989 4994
gen 4995
gen 4996
gen 4997
mp 81 4957 4998
intro 4999
* 17 3994
* 17 181
+ 69 5002
= 5001 5003
imp 72 5004
all 5005
* 5 3763
+ 59 4880
= 5007 5008
ind 72
* 17 3765
= 5011 1
= 69 1
+ 59 0
+ 69 0
= 5015 4928
refl 5014
law 5017
subst 5016 0 4880 4895 5018
= 1 5015
add0 59
law 5021
subst 5020 5014 59 5022 5018
subst 5013 5014 5008 5019 5023
= 5011 70
refl 5007
law 5026
subst 5025 3763 1 3769 5027
subst 5012 59 5008 5024 5028
mp 5009 5010 5029
* 117 4008
= 5031 1
* 17 9
s 18
* 117 5034
= 5035 1
+ 68 17
* 117 18
+ 5038 117
= 5039 1
+ 71 17
+ 4901 153
+ 5042 117
= 5043 1
+ 70 17
+ 69 5045
+ 153 117
+ 4901 5047
+ 4901 1
= 5048 5049
* 117 6
= 1 5051
mulS 17 1
law 5053
refl 5002
law 5055
subst 5052 5002 5045 5054 5056
refl 5046
law 5058
subst 5050 5045 5002 5057 5059
+ 5042 1
+ 4901 4969
= 5061 5062
* 132 117
+ 5064 5
+ 5065 1
+ 5064 8
= 5066 5067
all 5068
spec 23 69 729
spec 5069 70 5070
spec 5063 17 5071
subst 5044 5046 5003 5060 5072
= 5039 3114
refl 5037
law 5075
subst 5074 68 71 729 5076
subst 5040 5041 5003 5073 5077
mulS 17 8
law 5079
subst 5036 5037 5003 5078 5080
= 5031 4362
addS 5 1
law 5083
refl 5001
law 5085
subst 5082 3994 9 5084 5086
subst 5032 5033 5003 5081 5087
intro 5088
gen 5089
mp 5006 5030 5090
gen 5091
gen 5092
mp 75 5000 5093
intro 5094
= 4867 2433
imp 65 5096
all 5097
= 4873 48
ind 65
= 4880 1
* 0 5
= 1 5102
spec 49 1 729
refl 48
law 5105
subst 5103 48 0 5104 5106
subst 5101 0 48 5107 4885
mp 5099 5100 5108
= 4917 1
= 4914 1
+ 64 5
* 6 17
= 1 5113
spec 62 1 729
spec 61 5 5115
refl 2433
law 5117
subst 5114 2433 5112 5116 5118
= 4914 42
refl 4912
law 5121
subst 5120 59 64 729 5122
subst 5111 5112 2433 5119 5123
subst 5110 4912 2433 5124 4920
intro 5125
gen 5126
mp 5098 5109 5127
gen 5128
mp 67 5095 5129
intro 5130
* 6 181
+ 4867 181
= 5132 5133
imp 61 5134
all 5135
+ 4873 0
= 2593 5137
ind 61
= 2597 1
+ 4880 0
= 1 5141
add0 4873
law 5143
refl 5137
law 5145
subst 5142 5137 4873 5144 5146
subst 4879 4873 5137 5147 4888
subst 5140 0 5137 5148 2601
mp 5138 5139 5149
* 164 6
= 5151 1
* 164 5
+ 5153 164
= 5154 1
+ 60 6
+ 69 5
+ 5157 164
= 5158 1
+ 60 5
s 5160
+ 5157 17
s 5162
= 5163 1
+ 4912 1
s 5165
+ 4914 5
s 5167
= 5168 1
+ 4912 181
+ 4914 6
= 5171 3996
refl 5170
law 5173
subst 5172 4912 4867 4923 5174
= 1 5171
addS 4912 1
law 5177
subst 5176 5170 5166 5178 5174
subst 5169 5170 5133 5175 5179
= 5163 181
+ 5157 1
+ 4928 5
= 5182 5183
+ 4901 5
+ 5185 1
+ 5049 5
= 5186 5187
all 5188
spec 29 59 729
spec 5189 1 5190
spec 5184 5 5191
refl 5161
law 5193
subst 5181 5160 5165 5192 5194
subst 5164 5166 5133 5180 5195
addS 60 5
law 5197
subst 5159 5161 5133 5196 5198
= 5154 4000
subst 5200 58 60 729 2744
subst 5155 5156 5133 5199 5201
mulS 6 1
law 5203
subst 5152 2742 5133 5202 5204
intro 5205
gen 5206
mp 5136 5150 5207
gen 5208
mp 63 5131 5209
intro 5210
* 51 181
= 5212 181
imp 56 5213
all 5214
* 51 0
= 5216 0
ind 56
mul0 51
law 5219
mp 5217 5218 5220
* 51 6
= 5222 1
+ 55 51
+ 336 51
= 5225 1
+ 55 0
s 5227
+ 336 0
s 5229
= 5230 1
s 55
= 337 181
refl 5232
law 5234
subst 5233 55 1 729 5235
= 5230 181
add0 55
law 5238
refl 5228
law 5240
subst 5237 5227 55 5239 5241
subst 5231 5232 181 5236 5242
addS 55 0
law 5244
subst 5226 5228 181 5243 5245
mulS 51 1
law 5247
subst 5223 5224 181 5246 5248
intro 5249
gen 5250
mp 5215 5221 5251
mp 57 5211 5252
intro 5253
* 5 51
= 5255 1
+ 4873 1
+ 4880 5
= 5258 1
= 5258 13
refl 5257
law 5261
subst 5260 4873 0 4885 5262
subst 5259 2 1 4846 5263
mulS 1 0
law 5265
subst 5256 5257 1 5264 5266
gen 5267
mp 54 5254 5268
intro 5269
* 0 181
= 5271 0
imp 49 5272
all 5273
* 0 0
= 5275 0
ind 49
mul0 0
law 5278
mp 5276 5277 5279
* 0 6
= 5281 1
+ 48 0
+ 5102 0
= 5284 1
add0 48
law 5286
subst 5285 48 0 729 5287
mulS 0 1
law 5289
subst 5282 5283 0 5288 5290
intro 5291
gen 5292
mp 5274 5280 5293
mp 50 5270 5294
intro 5295
= 118 25
imp 5297 1745
= 133 8
= 132 5
imp 5299 5300
all 5301
spec 40 17 729
spec 5302 5 5303
spec 5298 1 5304
= 140 1
= 4111 1
spec 14 5 3758
subst 5307 13 8 5308 729
subst 5306 42 8 5309 4154
mp 36 5305 5310
intro 5311
gen 5312
gen 5313
gen 5314
mp 47 5296 5315
intro 5316
+ 17 181
= 5318 3994
imp 5319 37
imp 38 5320
all 5321
= 3765 3763
imp 5323 109
ind 38
subst 4826 3763 1 3769 729
subst 1555 3765 1 5326 4017
intro 5327
mp 5324 5325 5328
= 4106 9
inj 25 8
law 5331
+ 117 6
= 5333 1
subst 5334 3994 9 5084 729
= 1 5333
addS 17 1
law 5337
refl 5318
law 5339
subst 5336 5318 4106 5338 5340
subst 4109 5318 9 5335 5341
mp 5330 5332 5342
mp 36 729 5343
intro 5344
intro 5345
gen 5346
mp 5322 5329 5347
gen 5348
gen 5349
mp 41 5317 5350
intro 5351
+ 117 18
= 5353 1
+ 4958 5
= 5355 1
+ 4634 1
+ 17 117
+ 5358 1
+ 17 118
= 5359 5360
spec 4612 17 4613
spec 5361 1 5362
= 5355 13
spec 4122 5 4123
refl 19
law 5366
subst 5364 18 4634 5365 5367
subst 5356 5357 31 5363 5368
= 1 5355
+ 4958 1
+ 117 25
= 5371 5372
= 4750 4655
all 5374
spec 23 17 729
spec 5375 5 5376
spec 5373 1 5377
subst 5370 19 20 5378 5367
subst 5354 19 31 5369 5379
gen 5380
gen 5381
gen 5382
mp 35 5352 5383
intro 5384
+ 17 13
+ 140 17
= 1 5387
spec 5375 1 5376
spec 4611 5 5389
refl 26
law 5391
subst 5388 26 5386 5390 5392
= 5353 118
refl 20
law 5395
subst 5394 8 13 4028 5396
subst 5354 5386 26 5393 5397
subst 5356 20 26 5398 5378
gen 5399
gen 5400
gen 5401
mp 30 5385 5402
intro 5403
+ 18 181
+ 17 3994
= 5405 5406
imp 21 5407
all 5408
+ 8 0
+ 5 3763
= 5410 5411
ind 21
+ 18 0
= 5414 1
= 18 25
= 1 3765
refl 3763
law 5418
subst 5417 3763 1 3769 5419
refl 8
law 5421
subst 5416 1 3763 5420 5422
add0 8
law 5424
subst 5415 8 5411 5423 5425
mp 5412 5413 5426
+ 4958 6
= 5428 1
s 19
s 5355
= 5431 1
s 20
s 5353
= 5434 1
+ 17 9
+ 117 5034
= 5437 118
= 1 4008
subst 5439 3994 9 5084 4075
refl 5436
law 5441
subst 5438 9 3994 5440 5442
= 1 5437
addS 17 8
law 5445
subst 5444 5436 5433 5446 5442
subst 5435 5436 5406 5443 5447
= 5431 181
refl 5430
law 5450
subst 5449 19 20 729 5451
subst 5432 5433 5406 5448 5452
addS 18 1
law 5454
subst 5429 5430 5406 5453 5455
intro 5456
gen 5457
mp 5409 5427 5458
gen 5459
gen 5460
mp 24 5404 5461
intro 5462
+ 181 5
= 3994 5464
imp 14 5465
all 5466
= 3763 2
ind 14
+ 0 5
= 1 5470
refl 2
law 5472
subst 5471 2 1 4846 5473
subst 4824 1 2 5474 3769
mp 5468 5469 5475
= 5034 1
s 13
+ 6 17
= 1 5479
spec 11 1 729
spec 10 5 5481
refl 5464
law 5483
subst 5480 5464 5478 5482 5484
= 5034 181
refl 9
law 5487
subst 5486 8 13 729 5488
subst 5477 5478 5464 5485 5489
subst 4009 9 5464 5490 5084
intro 5491
gen 5492
mp 5467 5476 5493
gen 5494
mp 16 5463 5495
intro 5496
+ 6 181
s 3994
= 5498 5499
imp 10 5500
all 5501
+ 181 0
= 5503 3764
ind 10
+ 6 0
= 5506 1
subst 3958 1 3763 5420 3983
add0 181
law 5509
subst 5507 181 3764 5508 5510
mp 5504 5505 5511
+ 164 6
= 5513 1
s 7
s 4010
= 5516 1
s 9
s 5034
= 5519 181
refl 5518
law 5521
subst 5520 9 3994 5440 5522
= 5516 181
refl 5515
law 5525
subst 5524 7 9 729 5526
subst 5517 5518 5499 5523 5527
addS 6 1
law 5529
subst 5514 5515 5499 5528 5530
intro 5531
gen 5532
mp 5502 5512 5533
gen 5534
mp 12 5497 5535
intro 5536
+ 0 181
= 5538 181
imp 3 5539
all 5540
+ 0 0
= 5542 0
ind 3
add0 0
law 5545
mp 5543 5544 5546
+ 0 6
= 5548 1
s 2
s 5470
= 5551 181
refl 5550
law 5553
subst 5552 2 1 729 5554
addS 0 1
law 5556
subst 5549 5550 181 5555 5557
intro 5558
gen 5559
mp 5541 5547 5560
mp 4 5537 5561"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n0) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n4) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((n0 = 0) → False) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → False) → (n2 = 0))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n0)))))))) :=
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
