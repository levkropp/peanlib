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
v n7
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
v n8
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
s 57
+ 91 3
v n5
s 93
* 94 11
s 95
= 92 96
imp 97 7
all 98
imp 99 7
* 3 96
+ 101 57
= 5 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
imp 109 7
imp 90 110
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
= 4 57
imp 122 7
all 123
imp 124 7
= 12 93
imp 126 7
all 127
imp 128 7
= 3 57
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
= 11 0
imp 141 142
= 5 0
imp 144 142
v n10
* 11 146
s 147
+ 148 3
= 149 73
imp 150 7
all 151
imp 152 7
+ 78 147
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
= 192 13
imp 193 7
imp 191 194
imp 195 7
imp 196 7
all 197
imp 198 7
= 4 93
imp 200 7
all 201
imp 202 7
imp 144 7
* 93 3
= 205 11
imp 206 7
all 207
imp 208 7
imp 209 7
imp 204 210
imp 203 211
imp 212 7
imp 199 213
imp 214 7
imp 215 7
imp 145 216
imp 217 7
imp 218 7
imp 143 219
imp 220 7
imp 221 7
all 222
imp 223 7
imp 136 224
imp 136 7
= 3 0
imp 226 227
imp 228 7
imp 225 229
imp 230 7
imp 231 20
imp 121 232
all 233
all 234
imp 26 235
all 236
all 237"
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
imp 1214 574
all 1446
imp 1434 1447
all 1448
all 1449
all 1450
all 1451
= 118 51
imp 1453 89
all 1454
imp 1455 89
imp 1456 1405
= 0 0
imp 1458 1405
= 64 0
imp 1460 89
imp 1047 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
= 237 117
imp 1467 89
all 1468
imp 1469 89
imp 1458 89
imp 921 89
imp 1471 1472
imp 1470 1473
imp 1474 89
imp 1466 1475
imp 1476 89
imp 1477 89
imp 1459 1478
imp 1479 89
imp 1480 89
imp 1457 1481
imp 1482 89
imp 1483 1405
all 1484
all 1485
all 1486
imp 1434 1406
all 1488
all 1489
all 1490
all 1491
+ 589 1
= 1493 51
imp 1494 89
all 1495
imp 1496 89
imp 1497 1340
= 132 0
imp 1499 1340
v n11
* 5 1501
s 1502
+ 1503 1
= 1504 278
imp 1505 89
all 1506
imp 1507 89
+ 283 1502
= 132 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 271 1516
imp 1282 1517
all 1518
all 1519
imp 1520 1302
imp 1521 89
imp 1522 89
imp 252 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
= 1048 272
imp 1532 89
imp 1531 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 237 589
imp 1539 89
all 1540
imp 1541 89
imp 1499 89
* 589 1
= 1544 117
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1542 1550
imp 1551 89
imp 1538 1552
imp 1553 89
imp 1554 89
imp 1500 1555
imp 1556 89
imp 1557 89
imp 1498 1558
imp 1559 89
imp 1497 1405
imp 1499 1405
imp 1001 1517
all 1563
all 1564
imp 1565 1036
imp 1566 89
imp 1567 89
imp 252 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 64 272
imp 1577 89
imp 1576 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
= 1544 5
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1543 1588
imp 1542 1589
imp 1590 89
imp 1583 1591
imp 1592 89
imp 1593 89
imp 1562 1594
imp 1595 89
imp 1596 89
imp 1561 1597
imp 1598 89
= 117 5
imp 1599 1600
imp 1560 1601
all 1602
all 1603
all 1604
all 1605
all 1606
all 1607
imp 1599 89
all 1609
imp 1610 89
= 1 17
imp 1611 1612
all 1613
imp 1434 1614
all 1615
all 1616
all 1617
all 1618
imp 865 322
all 1620
all 1621
imp 322 1622
all 1623
imp 197 113
imp 917 1625
all 1626
all 1627
= 48 5
imp 1629 89
all 1630
imp 1631 89
imp 1632 196
all 1633
imp 361 109
imp 917 1635
all 1636
all 1637
= 59 51
imp 1639 89
all 1640
imp 1641 89
imp 1642 970
all 1643
imp 196 1405
= 52 5
imp 1646 89
imp 1047 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 331 51
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 197 1657
imp 1470 1658
imp 1659 89
imp 1652 1660
imp 1661 89
imp 1662 89
imp 1645 1663
imp 1664 89
imp 1665 89
imp 1457 1666
imp 1667 89
imp 865 1668
imp 1470 1669
all 1670
all 1671
all 1672
= 237 17
imp 1674 89
all 1675
imp 1676 89
imp 1338 1405
imp 1269 1408
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1224 1278
imp 1238 1684
imp 1685 89
imp 1683 1686
imp 1687 89
imp 1688 89
imp 1407 1689
imp 1690 89
imp 1691 89
imp 1678 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 1612
imp 1083 1698
all 1699
all 1700
imp 1677 1701
all 1702
all 1703
imp 970 89
imp 1705 1612
imp 493 1706
all 1707
imp 1708 89
imp 1677 1709
imp 1710 89
imp 1340 1405
= 64 132
imp 1713 89
imp 1047 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1377 1472
imp 1470 1720
imp 1721 89
imp 1719 1722
imp 1723 89
imp 1724 89
imp 1712 1725
imp 1726 89
imp 1727 89
imp 1457 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1711 1733
imp 1711 89
imp 1735 196
imp 1736 89
imp 1734 1737
imp 1738 89
imp 1739 1733
imp 1711 1740
all 1741
all 1742
all 1743
+ 640 1
= 1745 1175
imp 1746 89
all 1747
imp 1748 89
+ 1180 272
= 17 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1749 1755
imp 1756 89
imp 1757 89
imp 1173 1758
imp 1759 89
imp 1760 89
imp 252 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1576 1714
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1377 1588
imp 1542 1775
imp 1776 89
imp 1774 1777
imp 1778 89
imp 1779 89
imp 1712 1780
imp 1781 89
imp 1782 89
imp 1561 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
= 1 117
imp 1788 1789
imp 1769 1790
= 639 1288
imp 1792 89
all 1793
imp 1794 89
+ 1293 132
= 17 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1795 1801
imp 1802 89
imp 1803 89
imp 1285 1804
imp 1805 89
imp 1806 89
imp 252 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
+ 596 1
= 1816 51
imp 1817 89
all 1818
imp 1819 89
imp 1820 1405
v n12
* 5 1822
s 1823
+ 1824 1
= 1825 278
imp 1826 89
all 1827
imp 1828 89
+ 283 1823
= 132 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1829 1835
imp 1836 89
imp 271 1837
imp 1001 1838
all 1839
all 1840
imp 1841 1036
imp 1842 89
imp 1843 89
imp 252 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 1408
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
= 237 596
imp 1858 89
all 1859
imp 1860 89
* 596 1
= 1862 5
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1224 1867
imp 1861 1868
imp 1869 89
imp 1857 1870
imp 1871 89
imp 1872 89
imp 1407 1873
imp 1874 89
imp 1875 89
imp 1821 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
= 1 132
imp 1881 1882
imp 1815 1883
all 1884
imp 1565 1072
imp 1886 89
imp 1887 89
imp 252 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
+ 767 1
= 1897 51
imp 1898 89
all 1899
imp 1900 89
imp 1901 1405
v n13
* 5 1903
s 1904
+ 1905 1
= 1906 278
imp 1907 89
all 1908
imp 1909 89
+ 283 1904
= 132 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1910 1916
imp 1917 89
imp 271 1918
imp 1001 1919
all 1920
all 1921
imp 1922 1036
imp 1923 89
imp 1924 89
imp 252 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 1408
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
= 237 767
imp 1939 89
all 1940
imp 1941 89
* 767 1
= 1943 5
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1224 1948
imp 1942 1949
imp 1950 89
imp 1938 1951
imp 1952 89
imp 1953 89
imp 1407 1954
imp 1955 89
imp 1956 89
imp 1902 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 1612
imp 1896 1963
all 1964
all 1965
imp 1238 1966
hyp
spec 1703 117 1968
spec 1967 17 1969
imp 1705 1882
imp 445 1971
all 1972
imp 1973 89
imp 1417 1974
mp 1417 1968 1968
intro 1976
intro 1977
mp 1975 1968 1978
intro 1979
dne 1980
mp 1417 1970 1981
spec 1885 5 1982
spec 1791 1 1983
mp 1083 1984 1968
imp 1975 89
imp 1986 1697
imp 1986 89
imp 1988 196
imp 1989 89
imp 1987 1990
imp 1991 89
= 59 589
imp 1993 89
all 1994
imp 1995 89
= 1 272
imp 1705 1997
imp 1996 1998
all 1999
imp 2000 89
imp 1238 2001
imp 2002 89
imp 2003 1788
imp 2003 89
imp 2005 196
imp 2006 89
imp 2004 2007
imp 2008 89
imp 2009 1788
imp 2003 2010
imp 1047 1578
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 1543 1472
imp 1470 2017
imp 2018 89
imp 2016 2019
imp 2020 89
imp 2021 89
imp 1562 2022
imp 2023 89
imp 2024 89
imp 1457 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 1711 2030
imp 2031 1737
imp 2032 89
imp 2033 2030
imp 1711 2034
all 2035
spec 1743 5 1968
spec 2036 117 2037
spec 2011 1 2038
mp 1986 2039 1968
mp 1992 2040 1968
mp 1697 1985 2041
intro 2042
intro 2043
gen 2044
gen 2045
intro 2046
gen 2047
gen 2048
intro 2049
mp 1734 1968 1968
intro 2051
intro 2052
mp 1738 1968 2053
intro 2054
dne 2055
mp 1711 2056 1968
intro 2057
intro 2058
gen 2059
gen 2060
gen 2061
mp 1744 2050 2062
intro 2063
imp 1404 1223
imp 1405 1223
imp 1173 1357
imp 2067 89
imp 2068 89
imp 252 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
= 52 17
imp 2078 89
imp 2077 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 1405 89
= 1418 51
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2085 2090
imp 1417 2091
imp 2092 89
imp 2084 2093
imp 2094 89
imp 2095 89
imp 2066 2096
imp 2097 89
imp 2098 89
imp 2065 2099
imp 2100 89
imp 1338 1340
imp 1223 1340
imp 1313 1408
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 1686
imp 2109 89
imp 2110 89
imp 2103 2111
imp 2112 89
imp 2113 89
imp 2102 2114
imp 2115 89
imp 1852 1578
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 1543 1867
imp 1861 2122
imp 2123 89
imp 2121 2124
imp 2125 89
imp 2126 89
imp 1562 2127
imp 2128 89
imp 2129 89
imp 1821 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 1882
all 2136
imp 2116 2137
= 272 0
imp 2139 1405
= 64 589
imp 2141 89
imp 1933 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2139 89
imp 2148 1948
imp 1942 2149
imp 2150 89
imp 2147 2151
imp 2152 89
imp 2153 89
imp 2140 2154
imp 2155 89
imp 2156 89
imp 1902 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 1612
all 2163
imp 1785 2164
all 2165
+ 800 1
= 2167 51
imp 2168 89
all 2169
imp 2170 89
imp 2171 1405
v n14
* 5 2173
s 2174
+ 2175 1
= 2176 278
imp 2177 89
all 2178
imp 2179 89
+ 283 2174
= 132 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2180 2186
imp 2187 89
imp 271 2188
imp 1001 2189
all 2190
all 2191
imp 2192 1036
imp 2193 89
imp 2194 89
imp 252 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 1578
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
= 237 800
imp 2209 89
all 2210
imp 2211 89
* 800 1
= 2213 5
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 1543 2218
imp 2212 2219
imp 2220 89
imp 2208 2221
imp 2222 89
imp 2223 89
imp 1562 2224
imp 2225 89
imp 2226 89
imp 2172 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 1612
all 2233
imp 1878 2234
all 2235
all 2236
spec 1618 117 1968
spec 2237 5 2238
spec 2166 17 2239
spec 2138 51 2240
imp 196 1340
imp 1313 1647
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
= 1273 51
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 197 2252
imp 1238 2253
imp 2254 89
imp 2247 2255
imp 2256 89
imp 2257 89
imp 2242 2258
imp 2259 89
imp 2260 89
imp 2102 2261
imp 2262 89
imp 2077 2263
imp 1238 2264
imp 760 1255
all 2266
all 2267
imp 2268 854
imp 2269 89
imp 2270 89
imp 252 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 1576 1647
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
= 1544 51
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 197 2289
imp 1542 2290
imp 2291 89
imp 2284 2292
imp 2293 89
imp 2294 89
imp 1645 2295
imp 2296 89
imp 2297 89
imp 1561 2298
imp 2299 89
imp 2279 2300
imp 1542 2301
all 2302
spec 1672 117 1968
spec 2303 17 2304
spec 2265 5 2305
mp 1417 2306 1968
mp 1083 2307 1968
mp 2101 2241 2308
spec 1790 1 2309
mp 1697 2310 1968
intro 2311
intro 2312
gen 2313
gen 2314
intro 2315
gen 2316
gen 2317
mp 1704 2064 2318
intro 2319
= 237 51
imp 2321 89
all 2322
imp 2323 89
spec 186 51 1968
= 237 5
imp 2326 89
all 2327
imp 2328 89
imp 712 2329
imp 1417 2330
imp 113 2329
imp 1677 2332
all 2333
spec 130 236 1968
spec 2334 17 2335
spec 2331 51 2336
mp 1470 2337 1968
mp 1456 2338 1968
mp 2324 2325 2339
intro 2340
dne 2341
intro 2342
mp 1457 1968 2343
= 0 1
imp 2345 89
imp 322 2346
spec 194 0 1968
spec 2347 1 2348
imp 1047 322
imp 1119 322
all 2351
spec 1623 17 1968
= 309 236
imp 2354 89
all 2355
imp 2356 89
imp 2329 322
imp 2357 2358
imp 113 322
imp 318 2360
all 2361
spec 130 51 1968
spec 2362 236 2363
spec 2359 17 2364
spec 107 51 1968
mp 2357 2365 2366
mp 1470 2367 1968
mp 570 2353 2368
spec 2352 5 2369
spec 2350 1 2370
mp 865 2371 1968
mp 322 2349 2372
= 1 5
refl 1
law 2375
subst 2374 1 0 1968 2376
mp 2345 2373 2377
intro 2378
mp 196 2379 1968
intro 2380
dne 2381
intro 2382
mp 1645 1968 2383
imp 53 89
imp 865 2385
imp 2386 89
spec 1650 1 1968
mp 865 1968 1968
spec 53 1 1968
mp 53 2389 2390
intro 2391
mp 2387 2388 2392
intro 2393
mp 1652 1968 2394
= 17 51
= 51 17
= 51 1
imp 2398 89
imp 2329 2399
spec 194 51 1968
spec 2400 17 2401
mp 1470 2402 1968
refl 17
law 2404
subst 1789 17 51 1968 2405
mp 2397 2403 2406
intro 2407
spec 1643 17 1968
mp 1656 2409 1968
mp 2396 2408 2410
intro 2411
intro 2412
intro 2413
mp 1659 2395 2414
intro 2415
mp 1662 2384 2416
intro 2417
mp 1665 2344 2418
intro 2419
intro 2420
intro 2421
gen 2422
gen 2423
gen 2424
mp 1673 2320 2425
intro 2426
spec 1637 1 1968
spec 1636 51 2428
mp 1642 2429 1968
spec 92 1 1968
mp 92 2430 2431
intro 2432
gen 2433
mp 1644 2427 2434
intro 2435
= 17 1
imp 357 2437
imp 126 2438
spec 219 5 1968
spec 2439 1 2440
imp 197 126
imp 921 2442
spec 1627 5 1968
spec 2443 1 2444
mp 917 2445 1968
mp 197 2446 1968
mp 113 2441 2447
spec 1627 1 1968
spec 1626 5 2449
mp 361 2450 1968
mp 2085 2451 1968
mp 209 2448 2452
mp 109 1968 2453
intro 2454
refl 5
law 2456
subst 1612 5 0 1968 2457
subst 109 0 5 2458 1968
intro 2459
= 48 17
imp 2461 89
all 2462
imp 2463 89
spec 1633 5 1968
subst 493 1 0 1968 1968
mp 2464 2465 2466
mp 1405 2460 2467
subst 2374 1 5 2468 2376
mp 109 1968 2469
intro 2470
mp 197 2455 2471
intro 2472
dne 2473
mp 109 1968 2474
intro 2475
subst 2437 0 1 2377 1968
intro 2477
spec 1633 1 1968
subst 361 5 0 1968 1968
mp 1632 2479 2480
mp 196 2478 2481
mp 109 1968 2482
intro 2483
mp 2085 2476 2484
intro 2485
dne 2486
intro 2487
intro 2488
gen 2489
gen 2490
mp 1638 2436 2491
intro 2492
spec 49 1 1968
* 0 5
= 1 2495
refl 48
law 2497
subst 2496 48 5 1968 2498
subst 2437 48 0 2494 2499
mp 1405 1968 2500
intro 2501
gen 2502
mp 1631 1968 2503
intro 2504
dne 2505
intro 2506
gen 2507
mp 1634 2493 2508
intro 2509
+ 153 1
= 2511 17
imp 2512 89
all 2513
imp 2514 89
= 118 153
imp 2516 89
all 2517
imp 2518 89
= 133 151
imp 2520 89
all 2521
imp 2522 89
= 152 5
imp 2524 89
all 2525
imp 2526 89
imp 2527 712
imp 2523 2528
= 1334 17
imp 2530 89
all 2531
imp 2532 89
= 1334 5
imp 2534 89
all 2535
imp 2536 89
imp 113 2537
imp 2533 2538
all 2539
spec 130 17 1968
spec 2540 70 2541
spec 2529 5 2542
* 132 5
= 133 2544
imp 2545 89
all 2546
imp 2547 89
imp 322 2548
spec 352 17 1968
spec 2549 1 2550
imp 2346 322
imp 102 2552
spec 215 0 1968
spec 2553 1 2554
spec 102 1 1968
mp 102 2555 2556
refl 0
law 2558
subst 196 0 1 1968 2559
mp 196 1968 2560
intro 2561
mp 2346 2557 2562
mp 322 2551 2563
mp 2519 2543 2564
= 153 1
imp 2566 2527
spec 115 70 1968
spec 2567 5 2568
mp 914 2569 1968
mp 2515 2565 2570
intro 2571
* 17 0
mul0 17
law 2574
= 153 331
refl 70
law 2577
subst 2576 1 0 1968 2578
subst 2566 2573 0 2575 2579
= 1 153
subst 2581 70 5 1968 2578
subst 2437 70 0 2580 2582
mp 1405 1968 2583
intro 2584
mp 197 2572 2585
mp 122 1968 2586
intro 2587
gen 2588
mp 916 1968 2589
intro 2590
dne 2591
intro 2592
intro 2593
gen 2594
gen 2595
mp 1628 2510 2596
intro 2597
imp 997 322
all 2599
imp 1621 2600
all 2601
imp 969 322
all 2603
ind 1621
imp 256 850
all 2606
all 2607
imp 2608 958
imp 2609 89
imp 2610 89
imp 252 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 970
spec 972 5 1968
spec 2620 1 2621
mp 969 2622 1968
subst 2374 1 51 2623 2376
spec 97 51 1968
subst 322 51 1 2624 2625
intro 2626
gen 2627
mp 2604 2605 2628
= 174 1286
imp 2630 89
all 2631
imp 2632 89
imp 2633 1017
all 2634
all 2635
s 640
* 2637 5
s 2638
= 742 2639
imp 2640 89
all 2641
imp 2642 89
* 1 2639
+ 2644 117
= 17 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2643 2650
imp 2651 89
imp 2652 89
imp 2636 2653
imp 2654 89
imp 2655 89
imp 252 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
* 1 132
= 5 2665
imp 2666 89
imp 2077 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2664 2672
imp 870 1105
all 2674
all 2675
imp 2676 986
imp 2677 89
imp 2678 89
imp 252 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
* 1 272
= 5 2688
imp 2689 89
imp 1269 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2687 2695
all 2696
spec 1058 17 1968
spec 2697 5 2698
spec 2673 1 2699
mp 997 2700 1968
mp 1049 1968 1968
intro 2702
intro 2703
mp 1051 1968 2704
intro 2705
dne 2706
subst 1612 5 1048 2707 2457
spec 329 1 1968
spec 328 117 2709
imp 2077 322
spec 2711 1 1968
mp 1047 1968 1968
intro 2713
intro 2714
mp 1051 1968 2715
intro 2716
dne 2717
mp 1047 2712 2718
mp 322 2710 2719
mp 437 2720 1968
subst 322 1048 5 2708 2721
mp 318 1968 2722
intro 2723
gen 2724
mp 1054 2701 2725
intro 2726
dne 2727
intro 2728
gen 2729
intro 2730
gen 2731
mp 2602 2629 2732
intro 2733
gen 2734
mp 1624 2598 2735
intro 2736
= 5 117
imp 1820 1223
imp 2139 1223
imp 1170 1838
all 2741
all 2742
imp 2743 1357
imp 2744 89
imp 2745 89
imp 252 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
= 1369 589
imp 2755 89
imp 2754 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
= 1862 17
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 2148 2766
imp 1861 2767
imp 2768 89
imp 2761 2769
imp 2770 89
imp 2771 89
imp 2740 2772
imp 2773 89
imp 2774 89
imp 2739 2775
imp 2776 89
imp 1820 1499
imp 2139 1499
= 174 1239
imp 2780 89
all 2781
imp 2782 89
imp 2783 1838
all 2784
all 2785
s 767
* 2787 5
s 2788
= 742 2789
imp 2790 89
all 2791
imp 2792 89
* 1 2789
+ 2794 117
= 17 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2793 2800
imp 2801 89
imp 2802 89
imp 2786 2803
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
imp 2814 2142
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2148 1867
imp 1861 2820
imp 2821 89
imp 2819 2822
imp 2823 89
imp 2824 89
imp 2779 2825
imp 2826 89
imp 2827 89
imp 2778 2828
imp 2829 89
= 17 132
imp 2830 2831
imp 2777 2832
imp 1901 1340
= 589 0
imp 2835 1340
imp 1282 1919
all 2837
all 2838
imp 2839 1302
imp 2840 89
imp 2841 89
imp 252 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
= 1048 596
imp 2851 89
imp 2850 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2835 89
= 1943 117
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 2858 2863
imp 1942 2864
imp 2865 89
imp 2857 2866
imp 2867 89
imp 2868 89
imp 2836 2869
imp 2870 89
imp 2871 89
imp 2834 2872
imp 2873 89
imp 2835 1405
= 64 596
imp 2876 89
imp 1933 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2858 1948
imp 1942 2883
imp 2884 89
imp 2882 2885
imp 2886 89
imp 2887 89
imp 2875 2888
imp 2889 89
imp 2890 89
imp 1902 2891
imp 2892 89
imp 2893 1600
imp 2874 2894
all 2895
imp 2171 1499
= 596 0
imp 2898 1499
imp 2783 2189
all 2900
all 2901
imp 2902 2803
imp 2903 89
imp 2904 89
imp 252 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
= 1048 767
imp 2914 89
imp 2913 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2898 89
= 2213 117
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2921 2926
imp 2212 2927
imp 2928 89
imp 2920 2929
imp 2930 89
imp 2931 89
imp 2899 2932
imp 2933 89
imp 2934 89
imp 2897 2935
imp 2936 89
imp 2898 1405
= 64 767
imp 2939 89
imp 2203 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2921 2218
imp 2212 2946
imp 2947 89
imp 2945 2948
imp 2949 89
imp 2950 89
imp 2938 2951
imp 2952 89
imp 2953 89
imp 2172 2954
imp 2955 89
= 132 5
imp 2956 2957
imp 2937 2958
all 2959
all 2960
+ 1239 1
= 2962 51
imp 2963 89
all 2964
imp 2965 89
imp 2966 1340
= 767 0
imp 2968 1340
v n15
* 5 2970
s 2971
+ 2972 1
= 2973 278
imp 2974 89
all 2975
imp 2976 89
+ 283 2971
= 132 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 271 2985
imp 1282 2986
all 2987
all 2988
imp 2989 1302
imp 2990 89
imp 2991 89
imp 252 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
= 1048 800
imp 3001 89
imp 3000 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
= 237 1239
imp 3008 89
all 3009
imp 3010 89
imp 2968 89
* 1239 1
= 3013 117
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3012 3018
imp 3011 3019
imp 3020 89
imp 3007 3021
imp 3022 89
imp 3023 89
imp 2969 3024
imp 3025 89
imp 3026 89
imp 2967 3027
imp 3028 89
imp 2966 1405
imp 2968 1405
imp 1001 2986
all 3032
all 3033
imp 3034 1036
imp 3035 89
imp 3036 89
imp 252 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
= 64 800
imp 3046 89
imp 3045 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
= 3013 5
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3012 3057
imp 3011 3058
imp 3059 89
imp 3052 3060
imp 3061 89
imp 3062 89
imp 3031 3063
imp 3064 89
imp 3065 89
imp 3030 3066
imp 3067 89
imp 3068 1600
imp 3029 3069
all 3070
all 3071
all 3072
+ 1501 1
= 3074 51
imp 3075 89
all 3076
imp 3077 89
imp 3078 1340
v n16
* 5 3080
s 3081
+ 3082 1
= 3083 278
imp 3084 89
all 3085
imp 3086 89
+ 283 3081
= 132 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3087 3093
imp 3094 89
imp 271 3095
imp 1282 3096
all 3097
all 3098
imp 3099 1302
imp 3100 89
imp 3101 89
imp 252 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 1533
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
= 237 1501
imp 3116 89
all 3117
imp 3118 89
* 1501 1
= 3120 117
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 1543 3125
imp 3119 3126
imp 3127 89
imp 3115 3128
imp 3129 89
imp 3130 89
imp 1500 3131
imp 3132 89
imp 3133 89
imp 3079 3134
imp 3135 89
imp 3078 1405
imp 1001 3096
all 3138
all 3139
imp 3140 1036
imp 3141 89
imp 3142 89
imp 252 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 1578
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
= 3120 5
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 1543 3161
imp 3119 3162
imp 3163 89
imp 3156 3164
imp 3165 89
imp 3166 89
imp 1562 3167
imp 3168 89
imp 3169 89
imp 3137 3170
imp 3171 89
imp 3172 1600
imp 3136 3173
all 3174
all 3175
all 3176
all 3177
spec 1607 272 1968
spec 3178 132 3179
spec 3073 5 3180
spec 2961 1 3181
spec 2896 117 3182
spec 2833 17 3183
mp 1599 3184 1968
mp 1560 3185 1968
mp 2738 1968 3186
intro 3187
gen 3188
mp 1610 1968 3189
intro 3190
dne 3191
intro 3192
gen 3193
intro 3194
gen 3195
gen 3196
gen 3197
gen 3198
mp 1619 2737 3199
intro 3200
imp 1497 89
= 25 132
imp 3203 89
all 3204
imp 3205 89
= 8 272
imp 3207 89
all 3208
imp 3209 89
= 132 1
imp 3210 3211
imp 2537 3212
spec 219 117 1968
spec 3213 5 3214
imp 1531 1996
all 3216
imp 3217 1319
imp 1319 3217
imp 3219 89
imp 3218 3220
imp 1576 1577
all 3222
imp 2754 2141
all 3224
= 59 596
imp 3226 89
all 3227
imp 3228 89
imp 2814 3229
all 3230
= 1334 117
imp 3232 89
all 3233
imp 3234 89
imp 3231 3235
imp 3235 3231
imp 3237 89
imp 3236 3238
imp 3239 89
imp 1867 3240
imp 3225 3241
imp 2148 3242
imp 1861 3243
imp 1933 2876
all 3245
= 174 1501
imp 3247 89
all 3248
imp 3249 89
imp 3250 1919
all 3251
all 3252
s 800
* 3254 5
s 3255
= 742 3256
imp 3257 89
all 3258
imp 3259 89
* 1 3256
+ 3261 117
= 17 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3260 3267
imp 3268 89
imp 3269 89
imp 3253 3270
imp 3271 89
imp 3272 89
imp 252 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
= 59 767
imp 3282 89
all 3283
imp 3284 89
imp 3281 3285
all 3286
= 1493 17
imp 3288 89
all 3289
imp 3290 89
imp 3287 3291
imp 3291 3287
imp 3293 89
imp 3292 3294
imp 3295 89
imp 1948 3296
imp 3246 3297
imp 2858 3298
imp 1942 3299
all 3300
imp 2203 1270
all 3302
= 174 1822
imp 3304 89
all 3305
imp 3306 89
imp 3307 2189
all 3308
all 3309
s 1239
* 3311 5
s 3312
= 742 3313
imp 3314 89
all 3315
imp 3316 89
* 1 3313
+ 3318 117
= 17 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3317 3324
imp 3325 89
imp 3326 89
imp 3310 3327
imp 3328 89
imp 3329 89
imp 252 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 574
all 3339
= 1816 17
imp 3341 89
all 3342
imp 3343 89
imp 3340 3344
imp 3344 3340
imp 3346 89
imp 3345 3347
imp 3348 89
imp 2218 3349
imp 3303 3350
imp 1224 3351
imp 2212 3352
all 3353
all 3354
imp 3045 1270
all 3356
imp 3000 574
all 3358
imp 3359 1319
imp 1319 3359
imp 3361 89
imp 3360 3362
imp 3363 89
imp 3057 3364
imp 3357 3365
imp 1224 3366
imp 3011 3367
all 3368
all 3369
all 3370
spec 1332 272 1968
spec 3371 117 3372
spec 3355 132 3373
spec 3301 5 3374
spec 3244 1 3375
= 1816 5
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
= 7 596
imp 3382 89
all 3383
imp 3384 89
imp 3381 3385
spec 636 272 1968
spec 3386 51 3387
mp 3202 3388 1968
mp 1542 3376 3389
mp 1543 3390 1968
imp 2754 2142
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 2822
imp 3397 89
imp 3398 89
imp 2740 3399
imp 3400 89
imp 3401 89
imp 2739 3402
imp 3403 89
imp 3404 3225
imp 2893 3246
all 3406
imp 2203 1408
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 1224 2218
imp 2212 3413
imp 3414 89
imp 3412 3415
imp 3416 89
imp 3417 89
imp 1407 3418
imp 3419 89
imp 3420 89
imp 2172 3421
imp 3422 89
imp 3423 3303
all 3424
all 3425
spec 1439 272 1968
spec 3426 132 3427
spec 3407 5 3428
spec 3405 1 3429
mp 1599 3430 1968
mp 3223 3391 3431
imp 3404 2821
imp 2893 2884
all 3434
imp 3423 3414
all 3436
all 3437
spec 1444 272 1968
spec 3438 132 3439
spec 3435 5 3440
spec 3433 1 3441
mp 1599 3442 1968
mp 1542 3443 3389
mp 1543 3444 1968
mp 1588 3432 3445
mp 3218 1968 1968
intro 3447
intro 3448
mp 3221 3446 3449
intro 3450
dne 3451
imp 2830 3231
imp 1933 3285
all 3454
imp 2893 3455
all 3456
imp 2203 574
all 3458
imp 3423 3459
all 3460
all 3461
spec 1451 272 1968
spec 3462 132 3463
spec 3457 117 3464
spec 3453 17 3465
mp 1560 3466 1968
mp 3217 3452 3467
mp 1319 3215 3468
imp 1576 1996
all 3470
imp 3471 3206
imp 3206 3471
imp 3473 89
imp 3472 3474
imp 1531 1532
all 3476
imp 2814 2141
all 3478
imp 2754 3229
all 3480
= 118 272
imp 3482 89
all 3483
imp 3484 89
imp 3481 3485
imp 3485 3481
imp 3487 89
imp 3486 3488
imp 3489 89
imp 1867 3490
imp 3479 3491
imp 2148 3492
imp 1861 3493
imp 2850 3285
all 3495
imp 3496 1319
imp 1319 3496
imp 3498 89
imp 3497 3499
imp 3500 89
imp 1948 3501
imp 3246 3502
imp 2858 3503
imp 1942 3504
all 3505
imp 2913 574
all 3507
imp 3508 2533
imp 2533 3508
imp 3510 89
imp 3509 3511
imp 3512 89
imp 2218 3513
imp 3303 3514
imp 1224 3515
imp 2212 3516
all 3517
all 3518
spec 3371 5 3372
spec 3519 132 3520
spec 3506 117 3521
spec 3494 17 3522
mp 1542 3523 3389
mp 1543 3524 1968
imp 2830 3479
spec 3407 117 3428
spec 3526 17 3527
mp 1560 3528 1968
mp 3477 3525 3529
imp 2830 2821
spec 3435 117 3440
spec 3531 17 3532
mp 1560 3533 1968
mp 1542 3534 3389
mp 1543 3535 1968
mp 1549 3530 3536
mp 3472 1968 1968
intro 3538
intro 3539
mp 3475 3537 3540
intro 3541
dne 3542
imp 3404 3481
spec 3457 5 3464
spec 3544 1 3545
mp 1599 3546 1968
mp 3471 3543 3547
mp 3206 3469 3548
mp 1600 1968 3549
intro 3550
imp 1576 1461
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 1471 1588
imp 1542 3557
imp 3558 89
imp 3556 3559
imp 3560 89
imp 3561 89
imp 1459 3562
imp 3563 89
imp 3564 89
imp 1561 3565
imp 3566 89
imp 1458 1223
imp 2754 1461
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 1471 1867
imp 1861 3574
imp 3575 89
imp 3573 3576
imp 3577 89
imp 3578 89
imp 3568 3579
imp 3580 89
imp 3581 89
imp 2739 3582
imp 3583 89
imp 3584 1223
imp 1933 1461
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 1471 1948
imp 1942 3591
imp 3592 89
imp 3590 3593
imp 3594 89
imp 3595 89
imp 1459 3596
imp 3597 89
imp 3598 89
imp 1902 3599
imp 3600 89
imp 3601 1405
all 3602
spec 1486 272 1968
spec 3603 5 3604
spec 3585 1 3605
imp 196 1223
= 1369 5
imp 3608 89
imp 2754 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 197 2766
imp 1861 3615
imp 3616 89
imp 3614 3617
imp 3618 89
imp 3619 89
imp 3607 3620
imp 3621 89
imp 3622 89
imp 2739 3623
imp 3624 89
subst 3625 132 0 1968 1968
mp 3567 3606 3626
subst 1612 5 0 3627 2457
imp 1458 1340
= 1048 0
imp 3630 89
imp 1531 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 1471 1549
imp 1542 3637
imp 3638 89
imp 3636 3639
imp 3640 89
imp 3641 89
imp 3629 3642
imp 3643 89
imp 3644 89
imp 1498 3645
imp 3646 89
imp 1458 1499
imp 2814 1461
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 3576
imp 3654 89
imp 3655 89
imp 3648 3656
imp 3657 89
imp 3658 89
imp 2778 3659
imp 3660 89
imp 3661 1499
spec 3603 117 3604
spec 3662 17 3663
imp 196 1499
= 2665 5
imp 3666 89
imp 2814 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
= 1862 132
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 197 3677
imp 1861 3678
imp 3679 89
imp 3672 3680
imp 3681 89
imp 3682 89
imp 3665 3683
imp 3684 89
imp 3685 89
imp 2778 3686
imp 3687 89
subst 3688 132 0 1968 1968
mp 3647 3664 3689
subst 3211 0 5 3628 3690
mp 1600 1968 3691
intro 3692
mp 1543 3551 3693
intro 3694
dne 3695
mp 1600 1968 3696
intro 3697
imp 3404 2739
imp 2893 1902
all 3700
imp 3423 2172
all 3702
all 3703
spec 1491 272 1968
spec 3704 132 3705
spec 3701 5 3706
spec 3699 1 3707
mp 1599 3708 1968
mp 1497 3709 1968
subst 1612 5 0 3710 2457
imp 2830 2778
spec 3701 117 3706
spec 3712 17 3713
mp 1560 3714 1968
mp 1497 3715 1968
subst 3211 0 5 3711 3716
mp 1600 1968 3717
intro 3718
mp 3202 3698 3719
intro 3720
dne 3721
intro 3722
intro 3723
gen 3724
gen 3725
gen 3726
gen 3727
gen 3728
gen 3729
mp 1608 3201 3730
intro 3731
mp 1404 1968 1968
intro 3733
mp 1425 1968 1968
intro 3735
intro 3736
mp 1427 1968 3737
intro 3738
dne 3739
mp 1425 3734 3740
intro 3741
mp 1413 1968 1968
intro 3743
intro 3744
mp 1427 1968 3745
intro 3746
dne 3747
mp 1413 3742 3748
intro 3749
mp 1428 1968 1968
intro 3751
intro 3752
mp 1430 1968 3753
intro 3754
dne 3755
mp 1428 3750 3756
intro 3757
mp 1407 1968 1968
intro 3759
intro 3760
mp 1430 1968 3761
intro 3762
dne 3763
mp 1407 3758 3764
intro 3765
mp 1431 1968 1968
intro 3767
intro 3768
mp 1433 1968 3769
intro 3770
dne 3771
mp 1431 3766 3772
intro 3773
mp 1406 1968 1968
intro 3775
intro 3776
mp 1433 1968 3777
intro 3778
dne 3779
mp 1406 3774 3780
intro 3781
mp 1434 3782 1968
intro 3783
intro 3784
gen 3785
gen 3786
gen 3787
gen 3788
mp 1492 3732 3789
intro 3790
mp 1458 1968 2559
intro 3792
mp 1474 1968 1968
intro 3794
intro 3795
mp 1476 1968 3796
intro 3797
dne 3798
mp 1474 3793 3799
intro 3800
mp 1466 1968 1968
intro 3802
intro 3803
mp 1476 1968 3804
intro 3805
dne 3806
mp 1466 3801 3807
intro 3808
mp 1477 1968 1968
intro 3810
intro 3811
mp 1479 1968 3812
intro 3813
dne 3814
mp 1477 3809 3815
intro 3816
mp 1459 1968 1968
intro 3818
intro 3819
mp 1479 1968 3820
intro 3821
dne 3822
mp 1459 3817 3823
intro 3824
mp 1480 1968 1968
intro 3826
intro 3827
mp 1482 1968 3828
intro 3829
dne 3830
mp 1480 3825 3831
intro 3832
mp 1457 1968 1968
intro 3834
intro 3835
mp 1482 1968 3836
intro 3837
dne 3838
mp 1457 3833 3839
intro 3840
mp 1483 3841 1968
intro 3842
gen 3843
gen 3844
gen 3845
mp 1487 3791 3846
intro 3847
spec 572 5 1968
imp 1368 1370
imp 1560 3850
imp 2814 2756
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 2769
imp 3857 89
imp 3858 89
imp 2779 3859
imp 3860 89
imp 3861 89
imp 2778 3862
imp 3863 89
imp 1531 1577
imp 3864 3865
all 3866
imp 1901 1223
imp 2835 1223
imp 1170 1919
all 3870
all 3871
imp 3872 1357
imp 3873 89
imp 3874 89
imp 252 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
= 1369 596
imp 3884 89
imp 3883 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
= 1943 17
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 2858 3895
imp 1942 3896
imp 3897 89
imp 3890 3898
imp 3899 89
imp 3900 89
imp 3869 3901
imp 3902 89
imp 3903 89
imp 3868 3904
imp 3905 89
imp 1852 2141
imp 3906 3907
all 3908
all 3909
imp 2171 1223
imp 1170 2189
all 3912
all 3913
imp 3914 1357
imp 3915 89
imp 3916 89
imp 252 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 1371
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
= 2213 17
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 1377 3935
imp 2212 3936
imp 3937 89
imp 3930 3938
imp 3939 89
imp 3940 89
imp 1341 3941
imp 3942 89
imp 3943 89
imp 3911 3944
imp 3945 89
imp 1933 1270
imp 3946 3947
all 3948
all 3949
all 3950
spec 1399 132 1968
spec 3951 117 3952
spec 3910 17 3953
spec 3867 5 3954
spec 3851 1 3955
mp 1393 3956 1968
mp 1214 3957 1968
mp 1270 3849 3958
intro 3959
intro 3960
gen 3961
intro 3962
gen 3963
gen 3964
gen 3965
gen 3966
mp 1452 3848 3967
intro 3968
mp 1224 1976 1968
intro 3970
mp 1425 3971 3740
intro 3972
mp 1413 3973 3748
intro 3974
mp 1428 3975 3756
intro 3976
mp 1407 3977 3764
intro 3978
mp 1431 3979 3772
intro 3980
mp 1406 3981 3780
intro 3982
mp 1434 3983 1968
intro 3984
intro 3985
intro 3986
gen 3987
gen 3988
gen 3989
gen 3990
mp 1445 3969 3991
intro 3992
intro 3958
gen 3994
intro 3995
gen 3996
gen 3997
gen 3998
gen 3999
mp 1440 3993 4000
intro 4001
* 5 17
= 4003 132
imp 1344 1189
imp 4005 89
imp 4006 89
imp 252 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 1520 1804
imp 4016 89
imp 4017 89
imp 252 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 1531 109
imp 4026 4027
= 639 2789
imp 4029 89
all 4030
imp 4031 89
+ 2794 132
= 17 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4032 4038
imp 4039 89
imp 4040 89
imp 2786 4041
imp 4042 89
imp 4043 89
imp 252 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 2814 109
imp 4052 4053
all 4054
imp 1922 1072
imp 4056 89
imp 4057 89
imp 252 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 1933 109
imp 4066 4067
all 4068
all 4069
spec 1088 272 1968
spec 4070 117 4071
spec 4055 1 4072
spec 4028 5 4073
mp 1368 4074 1968
mp 4015 4075 1968
subst 1532 1 5 4076 1968
intro 4077
mp 1370 1968 1968
intro 4079
intro 4080
mp 1372 1968 4081
intro 4082
dne 4083
mp 1370 4078 4084
intro 4085
mp 1368 1968 1968
intro 4087
intro 4088
mp 1372 1968 4089
intro 4090
dne 4091
mp 1368 4086 4092
intro 4093
mp 1373 4094 1968
mp 4004 1968 4095
intro 4096
gen 4097
mp 1375 1968 4098
intro 4099
dne 4100
intro 4101
mp 1384 1968 1968
intro 4103
intro 4104
mp 1386 1968 4105
intro 4106
dne 4107
mp 1384 4102 4108
intro 4109
mp 1376 1968 1968
intro 4111
intro 4112
mp 1386 1968 4113
intro 4114
dne 4115
mp 1376 4110 4116
intro 4117
mp 1387 1968 1968
intro 4119
intro 4120
mp 1389 1968 4121
intro 4122
dne 4123
mp 1387 4118 4124
intro 4125
mp 1341 1968 1968
intro 4127
intro 4128
mp 1389 1968 4129
intro 4130
dne 4131
mp 1341 4126 4132
intro 4133
mp 1390 1968 1968
intro 4135
intro 4136
mp 1392 1968 4137
intro 4138
dne 4139
mp 1390 4134 4140
intro 4141
mp 1339 1968 1968
intro 4143
intro 4144
mp 1392 1968 4145
intro 4146
dne 4147
mp 1339 4142 4148
intro 4149
mp 1393 4150 1968
intro 4151
intro 4152
gen 4153
gen 4154
gen 4155
gen 4156
gen 4157
mp 1400 4002 4158
intro 4159
imp 1269 89
all 4161
imp 760 1517
all 4163
all 4164
imp 4165 854
imp 4166 89
imp 4167 89
imp 252 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
spec 912 132 1968
spec 4179 5 4180
imp 2783 1517
all 4182
all 4183
imp 4184 2803
imp 4185 89
imp 4186 89
imp 252 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 760 1838
all 4198
all 4199
imp 4200 854
imp 4201 89
imp 4202 89
imp 252 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
spec 912 272 1968
spec 4214 132 4215
* 17 596
* 4217 1
= 4218 272
imp 4219 89
all 4220
imp 4221 89
= 1862 117
imp 4223 89
all 4224
imp 4225 89
* 17 117
= 4218 4227
imp 4228 89
all 4229
imp 4230 89
* 117 767
* 4232 1
= 4233 153
imp 4234 89
all 4235
imp 4236 89
imp 4237 1947
imp 1224 4238
* 151 1
= 4240 2544
imp 4241 89
all 4242
imp 4243 89
imp 4244 917
imp 1377 4245
all 4246
spec 1233 5 1968
spec 4247 589 4248
spec 4239 17 4249
= 272 1
spec 49 17 1968
subst 3630 0 5 2458 4252
= 1 4227
refl 4003
law 4255
subst 4254 4003 132 1968 4256
subst 4251 4003 0 4253 4257
mp 1499 1968 4258
intro 4259
mp 2085 4250 4260
= 4233 5
imp 4262 89
all 4263
imp 4264 89
subst 4265 132 4003 4257 1968
mp 4231 4261 4266
mp 4226 1968 4267
intro 4268
= 4218 5
imp 4270 89
all 4271
imp 4272 89
= 4233 17
imp 4274 89
all 4275
imp 4276 89
imp 917 4265
imp 4277 4278
* 132 800
* 4280 1
= 4281 17
imp 4282 89
all 4283
imp 4284 89
= 4281 5
imp 4286 89
all 4287
imp 4288 89
imp 917 4289
imp 4285 4290
all 4291
spec 925 927 1968
spec 4292 1 4293
spec 4279 132 4294
= 174 2787
imp 4296 89
all 4297
imp 4298 89
imp 4299 1517
all 4300
all 4301
s 4280
+ 4303 1
s 866
* 4305 5
s 4306
= 4304 4307
imp 4308 89
all 4309
imp 4310 89
* 1 4307
+ 4312 4280
= 17 4313
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 4311 4318
imp 4319 89
imp 4320 89
imp 4302 4321
imp 4322 89
imp 4323 89
imp 252 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
= 639 589
imp 4333 89
all 4334
imp 4335 89
= 1745 596
imp 4337 89
all 4338
imp 4339 89
= 174 3254
imp 4341 89
all 4342
imp 4343 89
imp 4344 1838
all 4345
all 4346
* 272 1239
s 4348
+ 4349 1
s 1286
* 4351 5
s 4352
= 4350 4353
imp 4354 89
all 4355
imp 4356 89
* 1 4353
+ 4358 4348
= 17 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4357 4364
imp 4365 89
imp 4366 89
imp 4347 4367
imp 4368 89
imp 4369 89
imp 252 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 3250 1838
all 4379
all 4380
imp 4381 3270
imp 4382 89
imp 4383 89
imp 252 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 4265
imp 4378 4393
imp 4340 4394
+ 866 1
= 4396 767
imp 4397 89
all 4398
imp 4399 89
= 174 3311
imp 4401 89
all 4402
imp 4403 89
imp 4404 1919
all 4405
all 4406
s 2787
* 4408 5
s 4409
= 639 4410
imp 4411 89
all 4412
imp 4413 89
* 1 4410
+ 4415 132
= 17 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4414 4421
imp 4422 89
imp 4423 89
imp 4407 4424
imp 4425 89
imp 4426 89
imp 252 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 3307 1919
all 4436
all 4437
imp 4438 3327
imp 4439 89
imp 4440 89
imp 252 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 917
imp 4435 4450
imp 4400 4451
all 4452
+ 1286 1
= 4454 117
imp 4455 89
all 4456
imp 4457 89
s 1501
= 174 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 2189
all 4464
all 4465
s 3254
* 4467 5
s 4468
= 639 4469
imp 4470 89
all 4471
imp 4472 89
* 1 4469
+ 4474 132
= 17 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4473 4480
imp 4481 89
imp 4482 89
imp 4466 4483
imp 4484 89
imp 4485 89
imp 252 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 2203 917
imp 4494 4495
imp 4458 4496
all 4497
all 4498
imp 1170 2986
all 4500
all 4501
imp 4502 1189
imp 4503 89
imp 4504 89
imp 252 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 3045 917
imp 4513 4514
imp 137 4515
all 4516
all 4517
all 4518
spec 1221 589 1968
spec 4519 376 4520
spec 4499 272 4521
spec 4453 927 4522
spec 4395 1 4523
= 1493 132
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
spec 3386 117 3387
mp 4529 4530 1968
mp 4336 4524 4531
imp 1170 1517
all 4533
all 4534
imp 4535 1189
imp 4536 89
imp 4537 89
imp 252 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 1282 1838
all 4547
all 4548
imp 4549 1302
imp 4550 89
imp 4551 89
imp 252 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
* 117 1239
s 4561
+ 4562 1
= 4563 4353
imp 4564 89
all 4565
imp 4566 89
+ 4358 4561
= 17 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 4567 4573
imp 4574 89
imp 4575 89
imp 4347 4576
imp 4577 89
imp 4578 89
imp 252 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4560 4587
imp 760 1919
all 4589
all 4590
imp 4591 854
imp 4592 89
imp 4593 89
imp 252 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 870 1919
all 4603
all 4604
* 117 1501
s 4606
+ 4607 1
= 4608 879
imp 4609 89
all 4610
imp 4611 89
+ 884 4606
= 17 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4612 4618
imp 4619 89
imp 4620 89
imp 4605 4621
imp 4622 89
imp 4623 89
imp 252 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4602 4632
all 4633
spec 907 589 1968
spec 4634 117 4635
spec 4588 5 4636
mp 4546 4637 1968
mp 4332 4532 4638
mp 4195 4639 1968
mp 4273 4295 4640
imp 4392 1996
spec 4642 1 1968
mp 4195 4643 1968
mp 445 4641 4644
mp 4222 4269 4645
intro 4646
imp 4560 1532
spec 4648 5 1968
mp 4546 4649 1968
mp 4004 4647 4650
mp 89 1968 4651
intro 4652
gen 4653
mp 4197 4216 4654
intro 4655
dne 4656
mp 89 1968 4657
intro 4658
gen 4659
mp 4162 4181 4660
intro 4661
dne 4662
intro 4663
dne 4664
intro 4665
mp 1320 1968 4666
imp 4535 1357
imp 4668 89
imp 4669 89
imp 252 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
spec 4214 17 4215
= 70 272
imp 4682 89
all 4683
imp 4684 89
= 1418 17
imp 4686 89
all 4687
imp 4688 89
imp 917 1422
imp 4689 4690
all 4691
spec 925 5 1968
spec 4692 1 4693
spec 923 132 4694
imp 4184 4041
imp 4696 89
imp 4697 89
imp 252 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
= 1816 272
imp 4707 89
all 4708
imp 4709 89
= 1745 3256
imp 4711 89
all 4712
imp 4713 89
+ 3261 272
= 17 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4714 4720
imp 4721 89
imp 4722 89
imp 4381 4723
imp 4724 89
imp 4725 89
imp 252 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4560 921
imp 4734 4735
imp 4710 4736
= 1897 589
imp 4738 89
all 4739
imp 4740 89
= 639 3313
imp 4742 89
all 4743
imp 4744 89
+ 3318 132
= 17 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 4745 4751
imp 4752 89
imp 4753 89
imp 4438 4754
imp 4755 89
imp 4756 89
imp 252 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 2783 1919
all 4766
all 4767
imp 4768 2803
imp 4769 89
imp 4770 89
imp 252 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 917
imp 4765 4780
imp 4741 4781
all 4782
= 2167 117
imp 4784 89
all 4785
imp 4786 89
= 174 1903
imp 4788 89
all 4789
imp 4790 89
imp 4791 2189
all 4792
all 4793
* 4459 5
s 4795
= 639 4796
imp 4797 89
all 4798
imp 4799 89
* 1 4796
+ 4801 132
= 17 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4800 4807
imp 4808 89
imp 4809 89
imp 4794 4810
imp 4811 89
imp 4812 89
imp 252 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 4495
imp 4787 4822
all 4823
all 4824
spec 4519 272 4520
spec 4825 117 4826
spec 4783 5 4827
spec 4737 1 4828
mp 4528 4829 1968
mp 4706 4830 1968
mp 4678 4831 1968
mp 917 4695 4832
spec 443 17 1968
spec 4648 1 1968
mp 4678 4835 1968
mp 1370 4834 4836
intro 4837
mp 445 4833 4838
mp 4685 1968 4839
intro 4840
gen 4841
mp 4680 4681 4842
intro 4843
dne 4844
intro 4845
gen 4846
intro 4847
mp 1321 4667 4848
intro 4849
intro 4850
intro 4851
intro 4852
intro 4853
gen 4854
gen 4855
gen 4856
gen 4857
gen 4858
mp 1333 4160 4859
intro 4860
spec 333 1 1968
= 132 198
imp 4863 89
all 4864
spec 203 117 1968
mp 1377 4866 1968
= 153 17
* 153 198
= 4869 225
* 151 198
* 117 198
= 4871 4872
= 151 117
imp 4873 4874
* 1128 198
= 4876 226
= 1128 5
imp 4877 4878
all 4879
spec 234 153 1968
spec 4880 17 4881
spec 4875 1 4882
= 4240 331
* 151 272
= 4885 1
* 132 117
* 4887 5
* 17 132
* 272 132
* 4890 17
= 4891 1
= 1273 2688
spec 66 132 1968
spec 4893 17 4894
subst 4892 151 4889 4895 1968
* 117 132
* 5 4897
= 1 4891
* 4897 5
* 132 272
* 4901 17
= 4902 1
* 5 132
* 117 4904
* 17 272
* 132 4906
= 4907 1
* 5 117
* 4909 132
* 4889 1
* 17 1418
= 4911 4912
* 153 1
* 117 59
= 4914 4915
all 4916
spec 86 5 1968
spec 4917 117 4918
spec 4913 132 4919
* 153 132
= 4885 2688
= 1418 2665
spec 66 117 1968
spec 4923 5 4924
refl 4921
law 4926
subst 4922 153 4909 4925 4927
= 1 4885
* 132 70
= 4240 4930
* 272 5
* 4932 1
* 272 59
= 4933 4934
all 4935
spec 86 117 1968
spec 4936 5 4937
spec 4931 132 4938
subst 4929 4921 4905 4939 4927
subst 4908 4921 4910 4928 4940
subst 4908 4910 4898 4920 4941
* 117 2544
* 272 17
* 132 4944
= 4945 1418
spec 4893 5 4894
refl 4943
law 4948
subst 4946 2544 4904 4947 4949
* 4901 1
* 132 1273
= 4951 4952
spec 4936 132 4937
spec 4953 5 4954
subst 4903 4943 4905 4950 4955
subst 4903 4905 4898 4942 4956
= 4891 1369
spec 4893 117 4894
refl 4888
law 4960
subst 4958 4887 4897 4959 4961
subst 4892 4900 4898 4957 4962
subst 4899 4888 4898 4963 4961
subst 4886 4910 4898 4920 4928
subst 4886 4898 4888 4964 4965
subst 4886 4888 4889 4896 4966
subst 4884 132 198 1968 4967
mp 4870 4883 4968
mp 4868 1968 4969
intro 4970
gen 4971
mp 4865 4867 4972
intro 4973
dne 4974
mp 914 4862 4975
intro 4976
mp 335 1968 4977
intro 4978
gen 4979
mp 1228 1968 4980
intro 4981
dne 4982
intro 4983
intro 4984
gen 4985
gen 4986
gen 4987
mp 1234 4861 4988
intro 4989
spec 4214 1 4215
= 1418 117
imp 4992 89
all 4993
imp 4994 89
= 1745 1288
imp 4996 89
all 4997
imp 4998 89
+ 1293 272
= 17 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4999 5005
imp 5006 89
imp 5007 89
imp 1520 5008
imp 5009 89
imp 5010 89
imp 252 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
* 589 117
s 5020
+ 5021 1
= 5022 1288
imp 5023 89
all 5024
imp 5025 89
+ 1293 5020
= 17 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 5026 5032
imp 5033 89
imp 5034 89
imp 1520 5035
imp 5036 89
imp 5037 89
imp 252 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
* 596 132
s 5047
+ 5048 1
= 5049 2789
imp 5050 89
all 5051
imp 5052 89
+ 2794 5047
= 17 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5053 5059
imp 5060 89
imp 5061 89
imp 2786 5062
imp 5063 89
imp 5064 89
imp 252 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
= 2544 1
imp 2814 5074
imp 5073 5075
= 639 3256
imp 5077 89
all 5078
imp 5079 89
+ 3261 132
= 17 5081
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 5080 5086
imp 5087 89
imp 5088 89
imp 3253 5089
imp 5090 89
imp 5091 89
imp 252 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 3281 109
imp 5100 5101
all 5102
imp 2192 1072
imp 5104 89
imp 5105 89
imp 252 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 2203 109
imp 5114 5115
all 5116
all 5117
spec 1088 589 1968
spec 5118 132 5119
spec 5103 331 5120
spec 5076 17 5121
imp 588 1838
all 5123
all 5124
* 376 5
s 5126
= 5049 5127
imp 5128 89
all 5129
imp 5130 89
* 1 5127
+ 5132 5047
= 17 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5131 5138
imp 5139 89
imp 5140 89
imp 5125 5141
imp 5142 89
imp 5143 89
imp 252 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
+ 1501 596
= 174 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 1838
all 5158
all 5159
* 596 117
s 5161
+ 5162 1
+ 800 272
s 5164
* 5165 5
s 5166
= 5163 5167
imp 5168 89
all 5169
imp 5170 89
* 1 5167
+ 5172 5161
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5171 5178
imp 5179 89
imp 5180 89
imp 5160 5181
imp 5182 89
imp 5183 89
imp 252 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 1852 5192
+ 1822 589
= 174 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 1919
all 5199
all 5200
* 767 117
s 5202
+ 5203 1
+ 1239 132
s 5205
* 5206 5
s 5207
= 5204 5208
imp 5209 89
all 5210
imp 5211 89
* 1 5208
+ 5213 5202
= 17 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5212 5219
imp 5220 89
imp 5221 89
imp 5201 5222
imp 5223 89
imp 5224 89
imp 252 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 4602 5233
all 5234
= 4396 2789
imp 5236 89
all 5237
imp 5238 89
+ 2794 589
= 17 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5239 5245
imp 5246 89
imp 5247 89
imp 4184 5248
imp 5249 89
imp 5250 89
imp 252 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 760 2189
all 5260
all 5261
imp 5262 854
imp 5263 89
imp 5264 89
imp 252 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
+ 1903 589
= 174 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 2189
all 5279
all 5280
+ 1501 132
s 5282
* 5283 5
s 5284
= 1130 5285
imp 5286 89
all 5287
imp 5288 89
* 1 5285
+ 5290 1128
= 17 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5289 5296
imp 5297 89
imp 5298 89
imp 5281 5299
imp 5300 89
imp 5301 89
imp 252 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5273 5310
all 5311
all 5312
imp 4392 5313
imp 760 2986
all 5315
all 5316
imp 5317 854
imp 5318 89
imp 5319 89
imp 252 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 1124 2986
all 5329
all 5330
imp 5331 1148
imp 5332 89
imp 5333 89
imp 252 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5328 5342
all 5343
all 5344
imp 4602 5345
all 5346
spec 1165 589 1968
spec 5347 272 5348
spec 5314 117 5349
mp 5259 5350 1968
spec 5235 5 5351
spec 5193 1 5352
mp 4176 5353 1968
subst 5152 552 132 1968 5354
mp 5046 5122 5355
mp 5019 5356 1968
= 331 331
= 1418 2544
imp 5359 89
spec 5360 1 1968
refl 331
law 5362
mp 5358 5361 5363
intro 5364
subst 1277 331 17 5357 5365
mp 4995 1968 5366
intro 5367
gen 5368
mp 4178 4991 5369
intro 5370
dne 5371
mp 335 1968 5372
intro 5373
gen 5374
mp 136 1968 5375
intro 5376
dne 5377
intro 5378
intro 5379
intro 5380
gen 5381
gen 5382
gen 5383
gen 5384
gen 5385
mp 1222 4990 5386
intro 5387
+ 767 866
= 174 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 1105
all 5394
all 5395
+ 589 638
s 5397
* 5398 5
s 5399
= 1130 5400
imp 5401 89
all 5402
imp 5403 89
* 1 5400
+ 5405 1128
= 17 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5404 5411
imp 5412 89
imp 5413 89
imp 5396 5414
imp 5415 89
imp 5416 89
imp 252 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 2687 5425
all 5426
imp 1161 5427
all 5428
imp 256 1017
all 5430
all 5431
imp 5432 958
imp 5433 89
imp 5434 89
imp 252 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
+ 596 0
= 174 5444
imp 5445 89
all 5446
imp 5447 89
imp 5448 1017
all 5449
all 5450
s 4887
+ 5452 1
+ 272 0
s 5454
* 5455 5
s 5456
= 5453 5457
imp 5458 89
all 5459
imp 5460 89
* 1 5457
+ 5462 4887
= 17 5463
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5461 5468
imp 5469 89
imp 5470 89
imp 5451 5471
imp 5472 89
imp 5473 89
imp 252 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5443 5482
all 5483
ind 1161
+ 767 0
= 174 5486
imp 5487 89
all 5488
imp 5489 89
imp 5490 1105
all 5491
all 5492
+ 589 0
s 5494
* 5495 5
s 5496
= 742 5497
imp 5498 89
all 5499
imp 5500 89
* 1 5497
+ 5502 117
= 17 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5501 5508
imp 5509 89
imp 5510 89
imp 5493 5511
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
= 1 69
= 70 17
imp 256 1105
all 5525
all 5526
imp 5527 958
imp 5528 89
imp 5529 89
imp 252 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 970
spec 972 117 1968
spec 5539 1 5540
mp 5443 5541 1968
subst 2374 1 51 5542 2376
spec 53 5 1968
subst 5524 51 1 5543 5544
refl 59
law 5546
subst 5523 59 5 5545 5547
imp 588 1105
all 5549
all 5550
= 1745 5127
imp 5552 89
all 5553
imp 5554 89
+ 5132 272
= 17 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5555 5561
imp 5562 89
imp 5563 89
imp 5551 5564
imp 5565 89
imp 5566 89
imp 252 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
+ 17 0
+ 117 0
= 1 5577
add0 17
law 5579
refl 5576
law 5581
subst 5578 5576 17 5580 5582
subst 5575 17 5576 5583 1968
subst 5522 5 59 5548 5584
intro 5585
gen 5586
mp 5484 5485 5587
imp 2633 1255
all 5589
all 5590
imp 5591 2653
imp 5592 89
imp 5593 89
imp 252 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
* 1 589
= 5 5603
imp 5604 89
imp 4678 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5602 5610
imp 870 1517
all 5612
all 5613
imp 5614 986
imp 5615 89
imp 5616 89
imp 252 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
* 1 596
= 5 5626
imp 5627 89
imp 1852 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5625 5633
all 5634
spec 1058 132 1968
spec 5635 5 5636
spec 5611 1 5637
mp 2687 5638 1968
+ 800 1286
= 174 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 1255
all 5645
all 5646
* 589 132
s 5648
+ 5649 1
+ 596 640
s 5651
* 5652 5
s 5653
= 5650 5654
imp 5655 89
all 5656
imp 5657 89
* 1 5654
+ 5659 5648
= 17 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5658 5665
imp 5666 89
imp 5667 89
imp 5647 5668
imp 5669 89
imp 5670 89
imp 252 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
+ 1239 2787
= 174 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 1517
all 5685
all 5686
s 5389
* 5688 5
s 5689
= 742 5690
imp 5691 89
all 5692
imp 5693 89
* 1 5690
+ 5695 117
= 17 5696
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 5694 5701
imp 5702 89
imp 5703 89
imp 5687 5704
imp 5705 89
imp 5706 89
imp 252 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
* 331 272
* 2544 589
= 5717 1
* 117 2688
* 132 927
= 5720 1418
subst 1612 5 2688 1968 2457
refl 5719
law 5723
subst 5721 2688 5 5722 5724
* 1 874
= 1 5720
= 5720 1
* 1048 272
* 4904 1
* 5 1418
= 5730 5731
spec 86 1 1968
spec 85 117 5733
spec 5732 272 5734
= 5717 5603
spec 4923 1 4924
refl 5716
law 5738
subst 5736 331 1048 5737 5739
= 1 5717
* 2544 1
* 132 59
= 5742 5743
spec 4936 1 4937
spec 5744 272 5745
subst 5741 5716 5719 5746 5739
subst 5728 5716 5729 5740 5747
subst 5728 5729 5726 5735 5748
subst 5727 5719 5726 5749 5724
subst 5718 5729 5726 5735 5740
subst 5718 5726 5719 5750 5751
subst 5718 5719 153 5725 5752
imp 588 1517
all 5754
all 5755
* 5047 800
s 5757
+ 5758 1
= 5759 5127
imp 5760 89
all 5761
imp 5762 89
+ 5132 5757
= 17 5764
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 5763 5769
imp 5770 89
imp 5771 89
imp 5756 5772
imp 5773 89
imp 5774 89
imp 252 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
s 138
+ 132 173
+ 272 117
s 5786
= 5787 1
+ 17 132
+ 51 5789
+ 272 376
= 1 5791
= 5791 1
+ 51 17
+ 132 5794
+ 51 117
+ 272 5796
= 5797 1
+ 51 138
+ 51 5786
= 5800 309
+ 1 272
= 1334 5802
spec 15 132 1968
spec 5803 17 5804
refl 5799
law 5806
subst 5801 138 5789 5805 5807
+ 272 309
+ 51 1334
= 5809 5810
+ 589 8
+ 5 1493
= 5812 5813
all 5814
spec 34 132 1968
spec 5815 51 5816
spec 5811 17 5817
subst 5798 5799 5790 5808 5818
= 5791 1334
= 376 1
+ 17 51
+ 1 117
= 118 5823
spec 15 17 1968
spec 5824 51 5825
+ 117 51
= 1 5827
= 5827 1
s 5576
s 5577
= 5831 198
refl 5830
law 5833
subst 5832 5576 17 5580 5834
addS 17 0
law 5836
subst 5829 5830 173 5835 5837
refl 5822
law 5839
subst 5828 5822 173 5838 5840
subst 5821 5822 5794 5826 5841
refl 5785
law 5843
subst 5820 173 5794 5842 5844
subst 5793 5795 5790 5819 5845
subst 5792 5785 5790 5846 5844
+ 5789 51
+ 117 272
+ 5849 51
= 5850 1
+ 51 132
+ 17 5852
+ 117 309
+ 51 118
= 5854 5855
+ 132 8
+ 5 133
= 5857 5858
all 5859
spec 34 17 1968
spec 5860 51 5861
spec 5856 132 5862
+ 132 51
+ 17 5864
+ 272 51
+ 117 5866
= 5867 118
spec 5803 51 5804
refl 5865
law 5870
subst 5868 5864 5852 5869 5871
+ 5849 1
+ 117 1334
= 5873 5874
+ 132 5
+ 5876 1
= 5877 5857
all 5878
spec 23 17 1968
spec 5879 132 5880
spec 5875 51 5881
subst 5851 5865 5853 5872 5882
subst 5851 5853 5790 5863 5883
s 5789
= 1 5850
+ 5789 0
s 5887
+ 5849 0
s 5889
= 5890 198
add0 5789
law 5892
refl 5888
law 5894
subst 5891 5887 5789 5893 5895
addS 5789 0
law 5897
subst 5851 5888 5885 5896 5898
refl 5848
law 5900
subst 5886 5848 5885 5899 5901
= 5787 198
refl 5784
law 5904
subst 5903 138 5789 5805 5905
subst 5788 5885 5848 5902 5906
subst 5788 5848 5790 5884 5907
subst 5788 5790 5785 5847 5908
+ 800 596
= 174 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 1255
all 5915
all 5916
+ 596 272
s 5918
* 5919 5
s 5920
= 5022 5921
imp 5922 89
all 5923
imp 5924 89
* 1 5921
+ 5926 5020
= 17 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5925 5932
imp 5933 89
imp 5934 89
imp 5917 5935
imp 5936 89
imp 5937 89
imp 252 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
+ 1239 767
= 174 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 1517
all 5952
all 5953
s 1120
* 5955 5
s 5956
= 742 5957
imp 5958 89
all 5959
imp 5960 89
* 1 5957
+ 5962 117
= 17 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 5961 5968
imp 5969 89
imp 5970 89
imp 5954 5971
imp 5972 89
imp 5973 89
imp 252 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
s 5947
= 174 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 1517
all 5988
all 5989
* 117 800
s 5991
+ 5992 1
s 5955
* 5994 5
s 5995
= 5993 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 5991
= 17 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
imp 6009 89
imp 5990 6010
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
imp 5982 6021
imp 870 1838
all 6023
all 6024
= 4563 879
imp 6026 89
all 6027
imp 6028 89
+ 884 4561
= 17 6030
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 6029 6035
imp 6036 89
imp 6037 89
imp 6025 6038
imp 6039 89
imp 6040 89
imp 252 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 4211 6049
all 6050
spec 907 272 1968
spec 6051 138 6052
spec 6022 331 6053
= 5163 5957
imp 6055 89
all 6056
imp 6057 89
+ 5962 5161
= 17 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 6058 6064
imp 6065 89
imp 6066 89
imp 5954 6067
imp 6068 89
imp 6069 89
imp 252 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 4678 6078
spec 6079 1 1968
mp 1269 6080 1968
mp 5946 6054 6081
subst 5783 5784 5785 5909 6082
subst 5715 5716 153 5753 6083
intro 6084
mp 2689 1968 1968
intro 6086
intro 6087
mp 2691 1968 6088
intro 6089
dne 6090
mp 2689 6085 6091
intro 6092
mp 1269 1968 1968
intro 6094
intro 6095
mp 2691 1968 6096
intro 6097
dne 6098
mp 1269 6093 6099
intro 6100
mp 2692 6101 1968
mp 5679 1968 6102
intro 6103
gen 6104
mp 2694 5639 6105
intro 6106
dne 6107
intro 6108
gen 6109
intro 6110
gen 6111
mp 5429 5588 6112
intro 6113
gen 6114
gen 6115
gen 6116
mp 1166 5388 6117
intro 6118
= 639 2639
imp 6120 89
all 6121
imp 6122 89
+ 2644 132
= 17 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6123 6129
imp 6130 89
imp 6131 89
imp 2636 6132
imp 6133 89
imp 6134 89
imp 252 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 2664 109
imp 6143 6144
all 6145
all 6146
imp 1087 6147
all 6148
= 639 239
imp 6150 89
all 6151
imp 6152 89
+ 244 132
= 17 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6153 6159
imp 6160 89
imp 6161 89
imp 2608 6162
imp 6163 89
imp 6164 89
imp 252 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 2619 109
imp 6173 6174
all 6175
all 6176
ind 1087
imp 5443 970
spec 972 17 1968
spec 6179 1 6180
mp 2619 6181 1968
subst 2374 1 51 6182 2376
spec 6179 5 6180
mp 6173 6184 1968
subst 2437 51 1 6183 6185
intro 6186
intro 6187
gen 6188
gen 6189
mp 6177 6178 6190
= 17 2665
imp 6192 89
imp 2077 6193
imp 6194 89
imp 6195 89
all 6196
imp 4299 1105
all 6198
all 6199
= 742 4307
imp 6201 89
all 6202
imp 6203 89
+ 4312 117
= 17 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6204 6210
imp 6211 89
imp 6212 89
imp 6200 6213
imp 6214 89
imp 6215 89
imp 252 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 1313 2690
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6224 6229
imp 870 1255
all 6231
all 6232
imp 6233 986
imp 6234 89
imp 6235 89
imp 252 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 1576 5605
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6244 6249
all 6250
spec 1058 117 1968
spec 6251 17 6252
spec 6230 5 6253
mp 6143 6254 1968
= 17 2688
imp 6256 89
imp 1313 6257
imp 6258 89
imp 6259 89
all 6260
= 639 4307
imp 6262 89
all 6263
imp 6264 89
+ 4312 132
= 17 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6265 6271
imp 6272 89
imp 6273 89
imp 6200 6274
imp 6275 89
imp 6276 89
imp 252 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 4344 1255
all 6286
all 6287
= 742 4353
imp 6289 89
all 6290
imp 6291 89
+ 4358 117
= 17 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 6292 6298
imp 6299 89
imp 6300 89
imp 6288 6301
imp 6302 89
imp 6303 89
imp 252 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 4195 5605
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6312 6317
spec 5635 117 5636
spec 6318 5 6319
mp 6285 6320 1968
= 117 17
* 17 589
= 6323 1
mp 6256 1968 1968
intro 6325
intro 6326
mp 6258 1968 6327
intro 6328
dne 6329
subst 1789 17 2688 6330 2405
= 6323 5603
= 1745 2789
imp 6333 89
all 6334
imp 6335 89
+ 2794 272
= 17 6337
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 6336 6342
imp 6343 89
imp 6344 89
imp 4184 6345
imp 6346 89
imp 6347 89
imp 252 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 4195 2437
imp 6356 6357
imp 4381 5089
imp 6359 89
imp 6360 89
imp 252 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 4392 109
imp 6369 6370
all 6371
spec 6372 5 1968
spec 6358 1 6373
= 117 273
imp 6375 89
imp 1815 6376
mp 1815 1968 1968
intro 6378
intro 6379
mp 6377 1968 6380
intro 6381
dne 6382
mp 1815 6374 6383
mp 1313 1968 1968
intro 6385
intro 6386
mp 6258 1968 6387
intro 6388
dne 6389
mp 1313 6384 6390
refl 273
law 6392
subst 6332 5 1 6391 6393
subst 6324 2688 17 6331 6394
mp 6375 1968 1968
intro 6396
intro 6397
mp 6377 1968 6398
intro 6399
dne 6400
subst 3211 273 17 6395 6401
mp 6322 1968 6402
intro 6403
gen 6404
mp 6261 6321 6405
intro 6406
dne 6407
mp 37 1968 6408
intro 6409
gen 6410
mp 6197 6255 6411
intro 6412
dne 6413
intro 6414
intro 6415
gen 6416
gen 6417
intro 6418
gen 6419
mp 6149 6191 6420
gen 6421
mp 1089 6119 6422
intro 6423
imp 6197 89
= 117 2688
imp 6426 89
imp 1313 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
* 640 17
s 6433
= 7 6434
imp 6435 89
all 6436
imp 6437 89
* 1 6434
+ 6439 5
= 117 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6438 6445
imp 6446 89
imp 6447 89
all 6448
= 272 264
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 262 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
all 6459
spec 413 5 1968
spec 6460 1 6461
spec 411 117 6462
= 132 5603
imp 6464 89
imp 4195 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
spec 6468 1 1968
= 132 245
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 243 6476
imp 6477 89
= 589 264
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 262 6483
imp 6484 89
= 589 1097
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 1096 6490
imp 6491 89
imp 6485 6492
imp 1170 6493
all 6494
all 6495
= 174 1175
imp 6497 89
all 6498
imp 6499 89
+ 1180 17
= 132 6501
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 6500 6506
imp 6507 89
imp 6508 89
imp 6496 6509
imp 6510 89
imp 6511 89
imp 6478 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
spec 1311 17 1968
* 51 17
s 6519
= 237 6520
imp 6521 89
all 6522
imp 6523 89
* 1 6520
+ 6525 51
= 117 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 6524 6531
imp 6532 89
* 276 132
s 6534
= 1004 6535
imp 6536 89
all 6537
imp 6538 89
* 1 6535
+ 6540 1002
= 272 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6539 6546
imp 6547 89
imp 824 6548
imp 1001 6549
all 6550
all 6551
imp 6552 6448
imp 6553 89
imp 6554 89
imp 6533 6555
imp 6556 89
spec 6515 5 1968
mp 6533 1968 1968
= 742 2787
imp 6560 89
all 6561
imp 6562 89
= 7 461
imp 6564 89
all 6565
imp 6566 89
* 1 461
+ 6568 5
= 589 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6567 6574
imp 6575 89
s 376
* 6577 272
s 6578
= 1092 6579
imp 6580 89
all 6581
imp 6582 89
* 1 6579
+ 6584 1090
= 589 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6583 6590
imp 6591 89
imp 6576 6592
imp 6563 6593
* 276 589
s 6595
= 1242 6596
imp 6597 89
all 6598
imp 6599 89
* 1 6596
+ 6601 1240
= 596 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 6600 6607
imp 6608 89
imp 605 6609
imp 4344 6610
all 6611
spec 6612 5 1968
spec 6594 1 6613
= 1816 1286
imp 6615 89
all 6616
imp 6617 89
= 742 767
imp 6619 89
all 6620
imp 6621 89
= 1897 5
imp 6623 89
all 6624
imp 6625 89
= 742 5
imp 6627 89
all 6628
imp 6629 89
imp 6626 6630
imp 6622 6631
= 639 17
imp 6633 89
all 6634
imp 6635 89
= 639 5
imp 6637 89
all 6638
imp 6639 89
imp 113 6640
imp 6636 6641
all 6642
spec 130 6 1968
spec 6643 589 6644
spec 6632 866 6645
mp 1001 6646 1968
spec 107 589 1968
mp 6618 6647 6648
mp 2633 6614 6649
mp 824 6650 1968
intro 6651
intro 6652
gen 6653
gen 6654
mp 6552 1968 6655
mp 6447 6656 1968
intro 6657
mp 6554 6559 6658
intro 6659
mp 6557 6558 6660
intro 6661
mp 6517 6518 6662
intro 6663
mp 1313 1968 6664
* 2637 17
s 6666
= 929 6667
imp 6668 89
all 6669
imp 6670 89
* 1 6667
+ 6672 927
= 117 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6671 6678
imp 6679 89
= 639 6667
imp 6681 89
all 6682
imp 6683 89
+ 6672 132
= 117 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6684 6690
imp 6691 89
* 4305 117
s 6693
= 1745 6694
imp 6695 89
all 6696
imp 6697 89
* 1 6694
+ 6699 272
= 132 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 6698 6705
imp 6706 89
= 7 6694
imp 6708 89
all 6709
imp 6710 89
+ 6699 5
= 132 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6711 6717
imp 6718 89
imp 6719 3211
imp 6707 6720
* 4351 132
s 6722
= 174 6723
imp 6724 89
all 6725
imp 6726 89
* 1 6723
+ 6728 17
= 272 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 6727 6734
imp 6735 89
= 7 6723
imp 6737 89
all 6738
imp 6739 89
+ 6728 5
= 272 6741
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 6740 6746
imp 6747 89
imp 6748 109
imp 6736 6749
all 6750
= 174 461
imp 6752 89
all 6753
imp 6754 89
+ 6568 17
= 589 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6755 6761
imp 6762 89
imp 6576 109
imp 6763 6764
all 6765
all 6766
= 596 539
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 537 6772
imp 6773 89
= 596 694
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 693 6779
imp 6780 89
imp 6781 109
imp 6774 6782
all 6783
all 6784
all 6785
spec 707 17 1968
spec 6786 5 6787
spec 6767 638 6788
spec 6751 117 6789
spec 6721 2688 6790
mp 6692 6791 1968
= 1745 640
imp 6793 89
all 6794
imp 6795 89
= 4396 866
imp 6797 89
all 6798
imp 6799 89
* 866 117
s 6801
= 7 6802
imp 6803 89
all 6804
imp 6805 89
* 1 6802
+ 6807 5
= 132 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6806 6813
imp 6814 89
= 837 6694
imp 6816 89
all 6817
imp 6818 89
+ 6699 835
= 132 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 6819 6825
imp 6826 89
imp 6815 6827
imp 6800 6828
imp 2633 6549
all 6830
spec 6831 132 1968
spec 6829 1 6832
spec 97 638 1968
mp 6796 6833 6834
mp 6447 6835 1968
mp 6680 6792 6836
mp 6426 6665 6837
intro 6838
mp 6429 6471 6839
intro 6840
mp 6470 1968 6841
intro 6842
gen 6843
mp 6449 6463 6844
intro 6845
dne 6846
intro 6847
mp 985 1968 1968
intro 6849
intro 6850
mp 987 1968 6851
intro 6852
dne 6853
mp 985 6848 6854
intro 6855
mp 873 1968 1968
intro 6857
intro 6858
mp 987 1968 6859
intro 6860
dne 6861
mp 873 6856 6862
intro 6863
mp 988 1968 1968
intro 6865
intro 6866
mp 990 1968 6867
intro 6868
dne 6869
mp 988 6864 6870
intro 6871
mp 252 1968 1968
intro 6873
intro 6874
mp 990 1968 6875
intro 6876
dne 6877
mp 252 6872 6878
intro 6879
mp 991 6880 1968
mp 6432 1968 6881
intro 6882
gen 6883
mp 993 1968 6884
intro 6885
dne 6886
mp 6425 1968 6887
intro 6888
gen 6889
mp 996 1968 6890
intro 6891
dne 6892
intro 6893
gen 6894
gen 6895
gen 6896
mp 1059 6424 6897
intro 6898
= 5 51
= 639 6520
imp 6901 89
all 6902
imp 6903 89
+ 6525 132
= 117 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6904 6910
imp 6911 89
= 7 6520
imp 6913 89
all 6914
imp 6915 89
+ 6525 5
= 117 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6916 6922
imp 6923 89
= 117 1
imp 6924 6925
imp 6912 6926
* 51 117
s 6928
= 174 6929
imp 6930 89
all 6931
imp 6932 89
* 1 6929
+ 6934 17
= 132 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6933 6940
imp 6941 89
= 7 6929
imp 6943 89
all 6944
imp 6945 89
+ 6934 5
= 132 6947
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6946 6952
imp 6953 89
imp 6954 109
imp 6942 6955
all 6956
= 589 539
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 537 6962
imp 6963 89
= 589 694
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 693 6969
imp 6970 89
imp 6971 109
imp 6964 6972
all 6973
all 6974
all 6975
spec 707 5 1968
spec 6976 1 6977
spec 705 0 6978
spec 6957 17 6979
spec 6927 51 6980
mp 957 6981 1968
mp 252 6982 1968
intro 6983
mp 957 1968 1968
intro 6985
intro 6986
mp 959 1968 6987
intro 6988
dne 6989
mp 957 6984 6990
intro 6991
mp 945 1968 1968
intro 6993
intro 6994
mp 959 1968 6995
intro 6996
dne 6997
mp 945 6992 6998
intro 6999
mp 960 1968 1968
intro 7001
intro 7002
mp 962 1968 7003
intro 7004
dne 7005
mp 960 7000 7006
intro 7007
mp 962 1968 6875
intro 7009
dne 7010
mp 252 7008 7011
intro 7012
mp 963 7013 1968
mp 2396 1968 7014
intro 7015
gen 7016
mp 965 1968 7017
intro 7018
dne 7019
mp 6900 1968 7020
intro 7021
gen 7022
mp 968 1968 7023
intro 7024
dne 7025
intro 7026
gen 7027
gen 7028
mp 973 6899 7029
intro 7030
= 1273 117
imp 7032 89
all 7033
imp 7034 89
= 5743 17
spec 7033 59 1968
* 272 69
= 7038 1
* 4944 5
= 7040 1
= 7040 64
refl 5742
law 7043
subst 7042 2544 117 1968 7044
subst 7041 331 17 1968 7045
= 1 7040
* 4944 1
* 272 70
= 7048 7049
* 589 5
* 7051 1
* 589 59
= 7052 7053
all 7054
spec 86 132 1968
spec 7055 5 7056
spec 7050 1 7057
subst 7047 5742 5743 7058 7044
subst 7039 5742 17 7046 7059
mp 7036 7037 7060
intro 7061
mp 7035 1968 7062
intro 7063
gen 7064
mp 334 1968 7065
intro 7066
dne 7067
mp 4689 1968 7068
intro 7069
gen 7070
mp 334 1968 7071
intro 7072
dne 7073
intro 7074
intro 7075
gen 7076
gen 7077
gen 7078
mp 926 7031 7079
intro 7080
imp 997 89
all 7082
imp 7083 89
imp 911 7084
all 7085
imp 969 89
all 7087
imp 7088 89
ind 911
spec 7087 51 1968
spec 307 1 1968
mp 307 7091 7092
intro 7093
mp 7089 7090 7094
imp 2664 89
all 7096
imp 7097 89
spec 7096 1369 1968
* 117 589
s 7100
+ 7101 1
= 7102 2639
imp 7103 89
all 7104
imp 7105 89
+ 2644 7100
= 17 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7106 7112
imp 7113 89
imp 7114 89
imp 2636 7115
imp 7116 89
imp 7117 89
imp 252 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 1047 7126
* 117 596
s 7128
+ 7129 1
= 7130 879
imp 7131 89
all 7132
imp 7133 89
+ 884 7128
= 17 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7134 7140
imp 7141 89
imp 7142 89
imp 2676 7143
imp 7144 89
imp 7145 89
imp 252 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 1119 7154
all 7155
spec 907 17 1968
spec 7156 5 7157
spec 7127 1 7158
mp 865 7159 1968
mp 904 7099 7160
intro 7161
mp 7098 1968 7162
intro 7163
gen 7164
mp 910 1968 7165
intro 7166
dne 7167
intro 7168
gen 7169
mp 7086 7095 7170
gen 7171
mp 913 7081 7172
intro 7173
* 132 589
s 7175
+ 7176 1
= 7177 2639
imp 7178 89
all 7179
imp 7180 89
+ 2644 7175
= 17 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7181 7187
imp 7188 89
imp 7189 89
imp 2636 7190
imp 7191 89
imp 7192 89
imp 252 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
* 272 596
s 7202
+ 7203 1
= 7204 4307
imp 7205 89
all 7206
imp 7207 89
+ 4312 7202
= 17 7209
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 7208 7214
imp 7215 89
imp 7216 89
imp 6200 7217
imp 7218 89
imp 7219 89
imp 252 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
= 7 458
imp 7229 89
all 7230
imp 7231 89
* 1 458
+ 7233 5
= 589 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 7232 7239
imp 7240 89
imp 7241 271
imp 4299 7242
all 7243
all 7244
imp 7245 89
imp 7216 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
all 7252
imp 605 271
imp 4344 7254
all 7255
all 7256
imp 7257 89
imp 6300 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
= 800 769
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 766 7271
imp 7272 89
imp 7273 271
imp 760 7274
all 7275
all 7276
imp 7277 89
imp 756 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
all 7286
all 7287
spec 792 5 1968
spec 7288 1 7289
spec 790 376 7290
spec 7266 4889 7291
* 589 767
s 7293
+ 7294 1
= 7295 4353
imp 7296 89
all 7297
imp 7298 89
+ 4358 7293
= 17 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7299 7305
imp 7306 89
imp 7307 89
imp 6288 7308
imp 7309 89
imp 7310 89
imp 252 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 4404 1517
all 7320
all 7321
* 596 800
s 7323
+ 7324 1
= 7325 4410
imp 7326 89
all 7327
imp 7328 89
+ 4415 7323
= 17 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 7329 7335
imp 7336 89
imp 7337 89
imp 7322 7338
imp 7339 89
imp 7340 89
imp 252 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
= 117 245
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 243 7354
imp 7355 89
= 272 1247
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
imp 1246 7361
imp 7362 89
imp 6456 7363
imp 4344 7364
all 7365
all 7366
= 117 7300
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 7299 7372
imp 7373 89
imp 7374 89
imp 7367 7375
imp 7376 89
imp 7377 89
imp 7356 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
spec 7347 5 1968
spec 7381 1 1968
= 237 6929
imp 7386 89
all 7387
imp 7388 89
+ 6934 51
= 132 7390
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 7389 7395
imp 7396 89
= 309 866
imp 7398 89
all 7399
imp 7400 89
= 309 1286
imp 7402 89
all 7403
imp 7404 89
* 51 132
s 7406
= 7 7407
imp 7408 89
all 7409
imp 7410 89
* 1 7407
+ 7412 5
= 272 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7411 7418
imp 7419 89
imp 7420 6924
imp 7405 7421
spec 7244 0 1968
spec 7422 51 7423
spec 313 272 1968
mp 7401 7424 7425
mp 7397 7426 1968
mp 252 1968 7427
= 5 596
imp 7429 89
* 276 272
s 7431
= 1092 7432
imp 7433 89
all 7434
imp 7435 89
* 1 7432
+ 7437 1090
= 589 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 7436 7443
imp 7444 89
+ 276 1
= 7446 2787
imp 7447 89
all 7448
imp 7449 89
+ 6577 1
= 7451 3254
imp 7452 89
all 7453
imp 7454 89
* 6577 589
s 7456
= 7 7457
imp 7458 89
all 7459
imp 7460 89
* 1 7457
+ 7462 5
= 596 7463
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
imp 7461 7468
imp 7469 89
* 6577 132
s 7471
= 7 7472
imp 7473 89
all 7474
imp 7475 89
* 1 7472
+ 7477 5
= 272 7478
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
imp 7476 7483
imp 7484 89
imp 7470 7485
imp 7455 7486
* 1 767
imp 776 7241
imp 4404 7489
all 7490
spec 7491 6 1968
spec 7487 7488 7492
= 7451 6
imp 7494 89
all 7495
imp 7496 89
imp 6630 7497
spec 180 6 1968
spec 7498 596 7499
mp 1170 7500 1968
mp 7450 7493 7501
= 742 800
imp 7503 89
all 7504
imp 7505 89
* 376 589
s 7507
= 7 7508
imp 7509 89
all 7510
imp 7511 89
* 1 7508
+ 7513 5
= 596 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 7512 7519
imp 7520 89
= 1242 7457
imp 7522 89
all 7523
imp 7524 89
+ 7462 1240
= 596 7526
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 7525 7531
imp 7532 89
imp 7521 7533
imp 7506 7534
* 276 596
s 7536
= 1504 7537
imp 7538 89
all 7539
imp 7540 89
* 1 7537
+ 7542 1502
= 767 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7541 7548
imp 7549 89
imp 776 7550
imp 2783 7551
all 7552
spec 7553 5 1968
spec 7535 1 7554
mp 1170 7555 1968
all 7491
imp 4463 810
all 7558
all 7559
= 742 3254
imp 7561 89
all 7562
imp 7563 89
imp 701 7521
imp 7564 7565
imp 7560 7566
s 1822
= 174 7568
imp 7569 89
all 7570
imp 7571 89
* 173 800
s 7573
= 7 7574
imp 7575 89
all 7576
imp 7577 89
* 1 7574
+ 7579 5
= 1239 7580
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 7578 7585
imp 7586 89
imp 7587 776
imp 7572 7588
all 7589
all 7590
imp 7241 776
imp 4404 7592
imp 7591 7593
all 7594
* 173 1239
s 7596
= 7 7597
imp 7598 89
all 7599
imp 7600 89
* 1 7597
+ 7602 5
= 1501 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 7601 7608
imp 7609 89
imp 7610 809
imp 588 7611
all 7612
all 7613
imp 605 809
imp 817 7615
imp 7614 7616
all 7617
all 7618
* 173 1501
s 7620
= 7 7621
imp 7622 89
all 7623
imp 7624 89
* 1 7621
+ 7626 5
= 1822 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7625 7632
imp 7633 89
= 1239 598
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 595 7639
imp 7640 89
imp 7634 7641
imp 588 7642
all 7643
all 7644
= 767 720
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 718 7650
imp 7651 89
imp 7652 7587
imp 817 7653
imp 7645 7654
all 7655
all 7656
all 7657
* 173 1822
s 7659
= 7 7660
imp 7661 89
all 7662
imp 7663 89
* 1 7660
+ 7665 5
= 1903 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7664 7671
imp 7672 89
imp 7673 605
imp 588 7674
all 7675
all 7676
imp 824 7610
imp 817 7678
imp 7677 7679
all 7680
all 7681
all 7682
all 7683
= 2173 802
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 799 7689
imp 7690 89
imp 7691 605
imp 588 7692
all 7693
all 7694
= 1822 598
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 595 7700
imp 7701 89
imp 824 7702
imp 817 7703
imp 7695 7704
all 7705
all 7706
all 7707
all 7708
all 7709
spec 833 272 1968
spec 7710 132 7711
spec 7684 117 7712
spec 7658 17 7713
spec 7619 1286 7714
spec 7595 5 7715
spec 7567 1 7716
mp 7557 7717 1968
mp 4299 7718 1968
mp 271 7719 1968
mp 7241 7556 7720
mp 7445 7502 7721
intro 7722
= 25 767
imp 7724 89
all 7725
imp 7726 89
imp 2437 89
imp 7728 6630
imp 126 7729
spec 215 5 1968
spec 7730 596 7731
= 742 6
imp 7733 89
all 7734
imp 7735 89
imp 7736 126
spec 345 5 1968
spec 7737 596 7738
mp 4299 7739 1968
mp 7727 7732 7740
mp 7430 7741 1968
mp 1170 7723 7742
mp 1104 1968 7743
intro 7744
* 17 1239
s 7746
+ 7747 1
s 6
* 7749 132
s 7750
= 7748 7751
imp 7752 89
all 7753
imp 7754 89
* 1 7751
+ 7756 7746
= 272 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7755 7762
imp 7763 89
subst 1612 5 596 1968 2457
* 4467 132
s 7766
= 1242 7767
imp 7768 89
all 7769
imp 7770 89
* 1 7767
+ 7772 1240
= 272 7773
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 7771 7778
imp 7779 89
* 2787 117
s 7781
= 7 7782
imp 7783 89
all 7784
imp 7785 89
* 1 7782
+ 7787 5
= 132 7788
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 7786 7793
imp 7794 89
= 4454 7782
imp 7796 89
all 7797
imp 7798 89
+ 7787 596
= 132 7800
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 7799 7805
imp 7806 89
+ 2787 1
* 3254 132
s 7809
= 7808 7810
imp 7811 89
all 7812
imp 7813 89
* 1 7810
+ 7815 767
= 272 7816
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 7814 7821
imp 7822 89
= 7 7810
imp 7824 89
all 7825
imp 7826 89
+ 7815 5
= 272 7828
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
imp 7827 7833
imp 7834 89
= 596 1
imp 7835 7836
imp 7823 7837
* 3311 272
s 7839
= 174 7840
imp 7841 89
all 7842
imp 7843 89
* 1 7840
+ 7845 17
= 589 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7844 7851
imp 7852 89
= 7 7840
imp 7854 89
all 7855
imp 7856 89
+ 7845 5
= 589 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7857 7863
imp 7864 89
imp 7865 109
imp 7853 7866
all 7867
= 174 7508
imp 7869 89
all 7870
imp 7871 89
+ 7513 17
= 596 7873
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 7872 7878
imp 7879 89
imp 7521 109
imp 7880 7881
all 7882
all 7883
= 767 539
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 537 7889
imp 7890 89
= 767 694
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 693 7896
imp 7897 89
imp 7898 109
imp 7891 7899
all 7900
all 7901
all 7902
spec 707 117 1968
spec 7903 17 7904
spec 7884 596 7905
spec 7868 589 7906
spec 7838 1 7907
* 2787 272
s 7909
= 4454 7910
imp 7911 89
all 7912
imp 7913 89
* 1 7910
+ 7915 596
= 589 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7914 7921
imp 7922 89
= 7808 2787
imp 7924 89
all 7925
imp 7926 89
+ 3254 1
= 7928 3254
imp 7929 89
all 7930
imp 7931 89
* 3254 589
s 7933
= 7 7934
imp 7935 89
all 7936
imp 7937 89
* 1 7934
+ 7939 5
= 596 7940
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
imp 7938 7945
imp 7946 89
imp 7947 7835
imp 7932 7948
spec 7491 596 1968
spec 7949 589 7950
spec 97 1286 1968
mp 7927 7951 7952
mp 7923 7953 1968
mp 7807 7908 7954
= 174 502
imp 7956 89
all 7957
imp 7958 89
* 1 502
+ 7960 17
= 272 7961
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 7959 7966
imp 7967 89
subst 7968 5 596 1968 1968
mp 7795 7955 7969
subst 7780 589 1 7970 1968
subst 7764 596 5 7765 7971
mp 1104 1968 7972
intro 7973
mp 7430 7745 7974
intro 7975
dne 7976
intro 7977
intro 7978
gen 7979
gen 7980
mp 6200 1968 7981
mp 7216 7982 1968
intro 7983
mp 7219 7428 7984
intro 7985
mp 7222 7385 7986
intro 7987
mp 7383 7384 7988
intro 7989
intro 7990
mp 7245 1968 1968
intro 7992
intro 7993
mp 7247 1968 7994
intro 7995
dne 7996
mp 7245 7991 7997
intro 7998
mp 7216 1968 1968
intro 8000
intro 8001
mp 7247 1968 8002
intro 8003
dne 8004
mp 7216 7999 8005
intro 8006
mp 7248 8007 1968
mp 7349 1968 8008
intro 8009
gen 8010
mp 7250 1968 8011
intro 8012
dne 8013
mp 7319 1968 8014
intro 8015
gen 8016
mp 7253 7292 8017
intro 8018
dne 8019
intro 8020
mp 756 1968 1968
intro 8022
intro 8023
mp 855 1968 8024
intro 8025
dne 8026
mp 756 8021 8027
intro 8028
mp 853 1968 1968
intro 8030
intro 8031
mp 855 1968 8032
intro 8033
dne 8034
mp 853 8029 8035
intro 8036
mp 856 1968 1968
intro 8038
intro 8039
mp 858 1968 8040
intro 8041
dne 8042
mp 856 8037 8043
intro 8044
mp 858 1968 6875
intro 8046
dne 8047
mp 252 8045 8048
intro 8049
mp 859 8050 1968
mp 7228 1968 8051
intro 8052
gen 8053
mp 861 1968 8054
intro 8055
dne 8056
mp 7201 1968 8057
intro 8058
gen 8059
mp 864 1968 8060
intro 8061
dne 8062
intro 8063
gen 8064
gen 8065
gen 8066
mp 908 7174 8067
intro 8068
* 376 596
s 8070
= 7 8071
imp 8072 89
all 8073
imp 8074 89
* 1 8071
+ 8076 5
= 767 8077
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 8075 8082
imp 8083 89
imp 8084 89
all 8085
imp 809 89
all 8087
imp 8088 89
= 1239 264
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 262 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
all 8099
spec 413 589 1968
spec 8100 272 8101
spec 8089 5 8102
= 174 8071
imp 8104 89
all 8105
imp 8106 89
+ 8076 17
= 767 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 8107 8113
imp 8114 89
* 638 767
s 8116
= 7 8117
imp 8118 89
all 8119
imp 8120 89
* 1 8117
+ 8122 5
= 800 8123
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 8121 8128
imp 8129 89
* 638 589
s 8131
= 174 8132
imp 8133 89
all 8134
imp 8135 89
* 1 8132
+ 8137 17
= 596 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8136 8143
imp 8144 89
= 7 8132
imp 8146 89
all 8147
imp 8148 89
+ 8137 5
= 596 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8149 8155
imp 8156 89
imp 8157 109
imp 8145 8158
* 640 596
s 8160
= 174 8161
imp 8162 89
all 8163
imp 8164 89
* 1 8161
+ 8166 17
= 767 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8165 8172
imp 8173 89
= 7 8161
imp 8175 89
all 8176
imp 8177 89
+ 8166 5
= 767 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8178 8184
imp 8185 89
imp 8186 109
imp 8174 8187
all 8188
* 376 767
s 8190
= 174 8191
imp 8192 89
all 8193
imp 8194 89
* 1 8191
+ 8196 17
= 800 8197
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 8195 8202
imp 8203 89
= 7 8191
imp 8205 89
all 8206
imp 8207 89
+ 8196 5
= 800 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8208 8214
imp 8215 89
imp 8216 109
imp 8204 8217
all 8218
all 8219
= 1239 539
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
imp 537 8225
imp 8226 89
= 1239 694
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 693 8232
imp 8233 89
imp 8234 109
imp 8227 8235
all 8236
all 8237
all 8238
spec 707 272 1968
spec 8239 132 8240
spec 8220 17 8241
spec 8189 1 8242
spec 8159 5 8243
= 742 132
imp 8245 89
all 8246
imp 8247 89
= 639 272
imp 8249 89
all 8250
imp 8251 89
imp 8130 8157
imp 8252 8253
imp 760 7588
all 8255
spec 8256 17 1968
spec 8254 1 8257
mp 8248 8258 1968
mp 8084 8259 1968
mp 6576 8244 8260
mp 6763 8261 1968
subst 8130 1 5 8262 1968
mp 8115 1968 8263
intro 8264
gen 8265
mp 8086 8103 8266
intro 8267
dne 8268
intro 8269
intro 8270
intro 8271
gen 8272
gen 8273
gen 8274
gen 8275
gen 8276
gen 8277
gen 8278
mp 834 8069 8279
intro 8280
imp 441 361
imp 322 8282
all 8283
+ 272 17
+ 8285 1
= 8286 5
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 8284 8291
imp 8292 89
imp 8293 89
imp 322 8294
imp 8295 89
imp 8296 89
all 8297
+ 589 117
+ 8299 1
= 8300 5
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
imp 364 8305
imp 8306 89
imp 8307 89
imp 322 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
spec 374 118 1968
spec 8313 5 8314
imp 809 271
imp 1001 8316
all 8317
all 8318
imp 8319 89
imp 1071 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 776 727
imp 760 8329
all 8330
all 8331
imp 8332 89
all 8333
imp 3210 361
imp 322 8335
all 8336
= 1493 5
imp 8338 89
all 8339
imp 8340 89
imp 809 727
imp 1001 8342
all 8343
all 8344
imp 8345 89
all 8346
imp 8347 89
imp 8341 8348
imp 8337 8349
imp 322 8350
imp 7587 727
imp 588 8352
all 8353
all 8354
imp 8355 89
all 8356
imp 8357 89
imp 3380 8358
imp 364 8359
imp 322 8360
all 8361
= 1501 598
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 595 8367
imp 8368 89
imp 8369 727
imp 588 8370
all 8371
all 8372
imp 8373 89
all 8374
imp 8375 89
imp 6626 8376
imp 364 8377
imp 322 8378
all 8379
all 8380
spec 740 132 1968
spec 8381 117 8382
spec 8362 17 8383
spec 8351 1 8384
mp 322 8385 1968
mp 8284 8386 1968
= 1334 8285
imp 8388 89
all 8389
imp 8390 89
= 1493 8299
imp 8392 89
all 8393
imp 8394 89
imp 8304 8341
imp 8395 8396
imp 113 3380
imp 3344 8398
all 8399
spec 130 132 1968
spec 8400 5876 8401
spec 8397 1 8402
= 5876 5876
spec 8389 5 1968
refl 5876
law 8406
mp 8404 8405 8407
intro 8408
mp 8391 8403 8409
mp 8290 8410 1968
mp 2537 8387 8411
imp 7587 271
imp 1170 8413
all 8414
all 8415
imp 8416 89
imp 1757 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
* 640 117
s 8426
= 639 8427
imp 8428 89
all 8429
imp 8430 89
* 1 8427
+ 8432 132
= 5 8433
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 8431 8438
imp 8439 89
= 132 7234
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 7232 8445
imp 8446 89
= 117 7234
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
imp 7232 8452
imp 8453 89
imp 8447 8454
imp 1001 8455
all 8456
all 8457
imp 8458 89
imp 8440 8459
imp 8460 89
imp 8461 89
all 8462
imp 3210 493
imp 322 8464
all 8465
= 8 589
imp 8467 89
all 8468
imp 8469 89
imp 8470 574
imp 322 8471
all 8472
* 866 132
s 8474
= 174 8475
imp 8476 89
all 8477
imp 8478 89
* 1 8475
+ 8480 17
= 5 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8479 8486
imp 8487 89
= 272 598
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 595 8493
imp 8494 89
imp 8495 612
imp 1170 8496
all 8497
all 8498
imp 8499 89
imp 8488 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 357 8505
imp 8473 8506
imp 570 8507
imp 357 445
imp 322 8509
all 8510
= 5 6756
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
imp 6755 8516
imp 8517 89
= 589 769
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 766 8523
imp 8524 89
= 117 769
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
imp 766 8530
imp 8531 89
imp 8525 8532
imp 588 8533
all 8534
all 8535
imp 8536 89
imp 8518 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 441 8542
imp 8511 8543
imp 437 8544
all 8545
spec 628 1 1968
spec 627 5 8547
spec 8546 117 8548
spec 8508 17 8549
mp 318 8550 1968
mp 8466 8551 1968
= 8300 17
imp 8553 89
all 8554
imp 8555 89
= 118 8299
imp 8557 89
all 8558
imp 8559 89
+ 596 132
= 133 8561
imp 8562 89
all 8563
imp 8564 89
+ 8561 1
= 8566 5
imp 8567 89
all 8568
imp 8569 89
imp 8570 712
imp 8565 8571
spec 2540 8285 2541
spec 8572 5 8573
+ 17 272
= 8575 8285
spec 8558 272 1968
spec 5824 272 5825
mp 8576 8577 8578
intro 8579
mp 8560 8574 8580
mp 8556 8581 1968
mp 122 8552 8582
= 4396 1288
imp 8584 89
all 8585
imp 8586 89
+ 1293 589
= 17 8588
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
imp 8587 8593
imp 8594 89
imp 7610 271
imp 1282 8596
all 8597
all 8598
imp 8599 89
imp 8595 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
spec 8606 1 1968
imp 809 8454
imp 1001 8610
all 8611
all 8612
imp 8613 89
imp 8440 8614
imp 8615 89
spec 8420 17 1968
mp 8440 1968 1968
= 272 7514
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 7512 8623
imp 8624 89
= 132 7514
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 7512 8630
imp 8631 89
imp 8625 8632
imp 6622 8633
= 272 769
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 766 8639
imp 8640 89
imp 8525 8641
imp 1282 8642
all 8643
spec 8644 5 1968
spec 8634 1 8645
mp 1001 8646 1968
* 376 800
s 8648
= 7 8649
imp 8650 89
all 8651
imp 8652 89
* 1 8649
+ 8654 5
= 1239 8655
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
imp 8653 8660
imp 8661 89
imp 8662 8625
imp 6622 8663
imp 7610 8525
imp 1282 8665
all 8666
spec 8667 5 1968
spec 8664 1 8668
mp 1001 8669 1968
mp 809 8670 1968
mp 8447 8647 8671
intro 8672
intro 8673
gen 8674
gen 8675
mp 8613 8618 8676
intro 8677
mp 8616 8617 8678
intro 8679
mp 8422 8609 8680
intro 8681
intro 8682
mp 8458 1968 1968
intro 8684
intro 8685
mp 8460 1968 8686
intro 8687
dne 8688
mp 8458 8683 8689
intro 8690
intro 8618
intro 8692
mp 8460 1968 8693
intro 8694
dne 8695
mp 8440 8691 8696
intro 8697
mp 8461 8698 1968
mp 8608 1968 8699
intro 8700
gen 8701
mp 8463 8583 8702
intro 8703
dne 8704
mp 8425 1968 8705
intro 8706
gen 8707
mp 8334 8412 8708
intro 8709
dne 8710
intro 8711
mp 8290 1968 1968
intro 8713
intro 8714
mp 8292 1968 8715
intro 8716
dne 8717
mp 8290 8712 8718
intro 8719
mp 8284 1968 1968
intro 8721
intro 8722
mp 8292 1968 8723
intro 8724
dne 8725
mp 8284 8720 8726
intro 8727
mp 8293 1968 1968
intro 8729
intro 8730
mp 8295 1968 8731
intro 8732
dne 8733
mp 8293 8728 8734
intro 8735
mp 322 1968 1968
intro 8737
intro 8738
mp 8295 1968 8739
intro 8740
dne 8741
mp 322 8736 8742
intro 8743
mp 8296 8744 1968
mp 8328 1968 8745
intro 8746
gen 8747
mp 8298 8315 8748
intro 8749
dne 8750
gen 8751
gen 8752
gen 8753
gen 8754
mp 793 8281 8755
intro 8756
= 174 132
imp 8758 89
all 8759
imp 8760 89
imp 776 8454
imp 8761 8762
all 8763
all 8764
imp 8765 89
all 8766
imp 8767 89
imp 357 8768
all 8769
= 25 17
imp 8771 89
all 8772
imp 8773 89
spec 8769 5 1968
spec 97 5 1968
mp 8774 8775 8776
intro 8777
= 174 638
imp 8779 89
all 8780
imp 8781 89
imp 8782 8762
all 8783
all 8784
imp 8785 89
all 8786
imp 8787 89
imp 500 8788
imp 8769 8789
all 8790
= 2 17
imp 8792 89
all 8793
imp 8794 89
imp 256 728
all 8796
all 8797
imp 8798 89
all 8799
imp 8800 89
imp 8795 8801
ind 8769
= 0 264
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 262 8808
imp 8809 89
imp 7241 8810
imp 256 8811
all 8812
all 8813
spec 8799 0 1968
= 174 17
imp 8816 89
all 8817
imp 8818 89
spec 186 5 1968
= 742 0
imp 8821 89
all 8822
imp 8823 89
imp 102 6630
imp 8824 8825
spec 6643 0 6644
spec 8826 5 8827
mp 256 8828 1968
spec 102 5 1968
mp 8795 8829 8830
mp 8819 8820 8831
intro 8832
dne 8833
intro 8834
intro 8835
gen 8836
gen 8837
mp 8814 8815 8838
intro 8839
intro 8840
mp 8802 8803 8841
mp 357 1968 1968
= 174 640
imp 8844 89
all 8845
imp 8846 89
imp 809 612
imp 8847 8848
all 8849
all 8850
imp 8851 89
all 8852
imp 8853 89
imp 7521 89
all 8855
imp 776 89
all 8857
imp 8858 89
= 800 264
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 262 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
all 8869
spec 413 272 1968
spec 8870 132 8871
spec 8859 5 8872
imp 7587 8532
imp 870 8874
all 8875
all 8876
imp 8877 89
all 8878
imp 8879 89
* 638 272
s 8881
= 174 8882
imp 8883 89
all 8884
imp 8885 89
* 1 8882
+ 8887 17
= 5 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 8886 8893
imp 8894 89
imp 8641 8532
imp 760 8896
all 8897
all 8898
imp 8899 89
imp 8895 8900
imp 8901 89
imp 8902 89
all 8903
= 309 272
imp 8905 89
all 8906
imp 8907 89
imp 3210 1996
imp 322 8909
all 8910
* 640 589
s 8912
= 174 8913
imp 8914 89
all 8915
imp 8916 89
* 1 8913
+ 8918 17
= 5 8919
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 8917 8924
imp 8925 89
= 589 802
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
imp 799 8931
imp 8932 89
= 117 802
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 799 8938
imp 8939 89
imp 8933 8940
imp 1001 8941
all 8942
all 8943
imp 8944 89
imp 8926 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 3210 8950
imp 8911 8951
imp 8908 8952
= 309 589
imp 8954 89
all 8955
imp 8956 89
imp 357 3229
imp 322 8958
all 8959
= 5 8108
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 8107 8965
imp 8966 89
= 596 7580
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 7578 8972
imp 8973 89
= 117 7580
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 7578 8979
imp 8980 89
imp 8974 8981
imp 588 8982
all 8983
all 8984
imp 8985 89
imp 8967 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8470 8991
imp 8960 8992
imp 8957 8993
all 8994
= 767 598
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 595 9000
imp 9001 89
imp 9002 612
imp 588 9003
all 9004
all 9005
imp 9006 89
imp 584 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 357 9012
imp 577 9013
imp 570 9014
all 9015
all 9016
spec 628 5 1968
spec 9017 117 9018
spec 8995 17 9019
spec 8953 1 9020
mp 437 9021 1968
= 8 596
imp 9023 89
all 9024
imp 9025 89
imp 9026 1996
imp 322 9027
spec 9028 1 1968
mp 322 9029 1968
= 133 589
imp 9031 89
all 9032
imp 9033 89
= 25 272
imp 9035 89
all 9036
imp 9037 89
imp 2537 113
imp 9038 9039
spec 130 1 1968
spec 129 117 9041
spec 9040 272 9042
mp 441 9043 1968
mp 9034 9044 1968
mp 8470 9030 9045
intro 9046
intro 9047
gen 9048
mp 448 9022 9049
= 1816 132
imp 9051 89
all 9052
imp 9053 89
imp 6626 113
imp 7727 9055
spec 129 589 9041
spec 9056 117 9057
* 638 596
s 9059
= 7 9060
imp 9061 89
all 9062
imp 9063 89
* 1 9060
+ 9065 5
= 767 9066
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 9064 9071
imp 9072 89
= 8 767
imp 9074 89
all 9075
imp 9076 89
imp 9073 9077
= 8 800
imp 9079 89
all 9080
imp 9081 89
imp 809 9082
all 9083
= 8 1239
imp 9085 89
all 9086
imp 9087 89
imp 8096 9088
all 9089
all 9090
spec 633 589 1968
spec 9091 272 9092
spec 9084 17 9093
spec 9078 1 9094
mp 7521 9095 1968
mp 9026 9058 9096
mp 9054 9097 1968
mp 441 9050 9098
imp 7610 8940
imp 2633 9100
all 9101
all 9102
imp 9103 89
all 9104
imp 9105 89
spec 9104 1 1968
= 5 272
imp 9108 89
= 742 596
imp 9110 89
all 9111
imp 9112 89
= 589 8209
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 8208 9118
imp 9119 89
= 132 8209
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 8208 9125
imp 9126 89
imp 9120 9127
imp 9113 9128
= 272 7580
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
imp 7578 9134
imp 9135 89
imp 8974 9136
imp 1170 9137
all 9138
spec 9139 5 1968
spec 9129 1 9140
mp 760 9141 1968
* 376 1239
s 9143
= 7 9144
imp 9145 89
all 9146
imp 9147 89
* 1 9144
+ 9149 5
= 1501 9150
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
imp 9148 9155
imp 9156 89
imp 9157 9120
imp 9113 9158
imp 7634 8974
imp 1170 9160
all 9161
spec 9162 5 1968
spec 9159 1 9163
mp 760 9164 1968
mp 7587 9165 1968
mp 8641 9142 9166
intro 9167
= 25 589
imp 9169 89
all 9170
imp 9171 89
spec 7730 272 7731
spec 7737 272 7738
mp 870 9174 1968
mp 9172 9173 9175
mp 9109 9176 1968
mp 760 9168 9177
mp 8532 1968 9178
intro 9179
* 6 767
s 9181
= 174 9182
imp 9183 89
all 9184
imp 9185 89
* 1 9182
+ 9187 17
= 132 9188
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
imp 9186 9193
imp 9194 89
subst 1612 5 272 1968 2457
* 866 800
s 9197
= 7 9198
imp 9199 89
all 9200
imp 9201 89
* 1 9198
+ 9203 5
= 1239 9204
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
imp 9202 9209
imp 9210 89
* 1286 767
s 9212
= 7 9213
imp 9214 89
all 9215
imp 9216 89
* 1 9213
+ 9218 5
= 132 9219
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
imp 9217 9224
imp 9225 89
= 639 9198
imp 9227 89
all 9228
imp 9229 89
+ 9203 132
= 1239 9231
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 9230 9236
imp 9237 89
* 1286 1239
s 9239
= 1745 9240
imp 9241 89
all 9242
imp 9243 89
* 1 9240
+ 9245 272
= 1501 9246
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
imp 9244 9251
imp 9252 89
= 7 9240
imp 9254 89
all 9255
imp 9256 89
+ 9245 5
= 1501 9258
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
imp 9257 9263
imp 9264 89
imp 9265 3211
imp 9253 9266
* 2787 1501
s 9268
= 174 9269
imp 9270 89
all 9271
imp 9272 89
* 1 9269
+ 9274 17
= 1822 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9273 9280
imp 9281 89
= 7 9269
imp 9283 89
all 9284
imp 9285 89
+ 9274 5
= 1822 9287
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
imp 9286 9292
imp 9293 89
imp 9294 109
imp 9282 9295
all 9296
* 376 1822
s 9298
= 174 9299
imp 9300 89
all 9301
imp 9302 89
* 1 9299
+ 9304 17
= 1903 9305
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
imp 9303 9310
imp 9311 89
= 7 9299
imp 9313 89
all 9314
imp 9315 89
+ 9304 5
= 1903 9317
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 9316 9322
imp 9323 89
imp 9324 109
imp 9312 9325
all 9326
all 9327
= 2173 539
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 537 9333
imp 9334 89
= 2173 694
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
imp 693 9340
imp 9341 89
imp 9342 109
imp 9335 9343
all 9344
all 9345
all 9346
spec 707 800 1968
spec 9347 767 9348
spec 9328 272 9349
spec 9297 117 9350
spec 9267 1 9351
mp 9238 9352 1968
mp 9211 9353 1968
subst 9226 117 1 9354 1968
intro 9355
* 6 1239
s 9357
= 174 9358
imp 9359 89
all 9360
imp 9361 89
* 1 9358
+ 9363 17
= 1501 9364
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 9362 9369
imp 9370 89
= 1 589
refl 272
law 9373
subst 9372 272 5 9196 9374
subst 9371 5 272 9375 1968
mp 9211 9356 9376
subst 9195 272 5 9196 9377
mp 8532 1968 9378
intro 9379
mp 9109 9180 9380
intro 9381
dne 9382
intro 9383
intro 9384
gen 9385
gen 9386
mp 8877 9107 9387
intro 9388
intro 9389
mp 8899 1968 1968
intro 9391
intro 9392
mp 8901 1968 9393
intro 9394
dne 9395
mp 8899 9390 9396
intro 9397
mp 8895 1968 1968
intro 9399
intro 9400
mp 8901 1968 9401
intro 9402
dne 9403
mp 8895 9398 9404
intro 9405
mp 8902 9406 1968
mp 9106 1968 9407
intro 9408
gen 9409
mp 8904 9099 9410
intro 9411
dne 9412
mp 8880 1968 9413
intro 9414
gen 9415
mp 8856 8873 9416
intro 9417
dne 9418
mp 8854 1968 9419
intro 9420
gen 9421
mp 8767 8843 9422
intro 9423
dne 9424
intro 9425
= 25 173
imp 9427 89
all 9428
imp 9429 89
imp 191 113
imp 9430 9431
spec 129 198 9041
spec 9432 17 9433
spec 107 1 1968
mp 107 9434 9435
mp 500 9436 1968
mp 357 9426 9437
intro 9438
intro 9439
gen 9440
mp 8791 8842 9441
mp 8770 8778 9442
intro 9443
intro 9444
intro 9445
gen 9446
gen 9447
gen 9448
gen 9449
mp 741 8757 9450
intro 9451
+ 547 5
= 9453 272
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 693 9458
imp 9459 89
+ 547 17
= 9461 272
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 537 9466
imp 9467 89
= 742 8882
imp 9469 89
all 9470
imp 9471 89
* 8882 1
+ 9473 117
= 9474 589
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
imp 9472 9479
imp 9480 89
= 7 8882
imp 9482 89
all 9483
imp 9484 89
+ 9473 5
= 9486 589
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
imp 9485 9491
imp 9492 89
imp 9493 2437
imp 9481 9494
* 8913 1
+ 9496 17
= 9497 596
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 8917 9502
imp 9503 89
= 7 8913
imp 9505 89
all 9506
imp 9507 89
+ 9496 5
= 9509 596
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9508 9514
imp 9515 89
imp 9516 109
imp 9504 9517
all 9518
= 664 767
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 663 9524
imp 9525 89
= 382 767
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 380 9531
imp 9532 89
imp 9533 109
imp 9526 9534
all 9535
all 9536
spec 683 132 1968
spec 9537 257 9538
spec 9519 5 9539
spec 9495 1 9540
+ 8887 5
= 589 9542
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
imp 9485 9547
imp 9548 89
imp 9549 9493
* 591 1
+ 9551 5
= 9552 596
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 595 9557
imp 9558 89
imp 605 9559
all 9560
= 767 264
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 262 9566
imp 9567 89
= 396 767
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
imp 262 9573
imp 9574 89
imp 9568 9575
all 9576
all 9577
spec 688 132 1968
spec 9578 117 9579
spec 9561 17 9580
spec 9550 5 9581
mp 546 9582 1968
mp 9468 9541 9583
spec 9550 1 9581
mp 701 9585 1968
mp 9460 9584 9586
intro 9587
intro 9588
gen 9589
gen 9590
gen 9591
gen 9592
gen 9593
mp 708 9452 9594
intro 9595
mp 262 1968 1968
intro 9597
intro 9598
mp 270 1968 9599
intro 9600
dne 9601
mp 262 1968 9602
mp 268 1968 1968
intro 9604
intro 9605
mp 270 1968 9606
intro 9607
dne 9608
spec 9463 1 1968
* 505 5
+ 9611 17
= 9612 1
refl 132
law 9614
subst 1997 132 264 1968 9615
= 9612 42
= 547 538
spec 66 258 1968
spec 9618 1 9619
refl 396
law 9621
subst 9617 395 263 9620 9622
subst 9613 264 132 9616 9623
mp 397 9610 9624
intro 9625
mp 9465 1968 9626
intro 9627
gen 9628
mp 267 9609 9629
intro 9630
dne 9631
mp 400 9603 9632
intro 9633
intro 9634
gen 9635
gen 9636
gen 9637
gen 9638
mp 689 9596 9639
intro 9640
imp 650 89
all 9642
+ 645 17
= 646 9644
+ 1 132
= 9646 5823
= 132 117
imp 9647 9648
= 5802 13
= 272 5
imp 9650 9651
all 9652
spec 46 117 1968
spec 9653 17 9654
spec 9649 645 9655
+ 6433 132
= 9657 1
= 589 1
* 640 1
+ 9660 117
+ 6433 117
= 9661 9662
= 742 640
imp 9664 89
all 9665
imp 9666 89
= 639 866
imp 9668 89
all 9669
imp 9670 89
+ 1021 117
= 9672 589
+ 9660 132
= 9674 589
imp 9675 209
imp 9673 9676
imp 9671 9677
= 1745 1286
imp 9679 89
all 9680
imp 9681 89
+ 1174 132
= 9683 596
* 866 1
+ 9685 272
= 9686 596
imp 9687 209
imp 9684 9688
imp 9682 9689
all 9690
= 4396 2787
imp 9692 89
all 9693
imp 9694 89
+ 1287 272
= 9696 767
* 1286 1
+ 9698 17
= 9699 767
imp 9700 209
imp 9697 9701
imp 9695 9702
all 9703
all 9704
= 639 3254
imp 9706 89
all 9707
imp 9708 89
+ 2788 117
= 9710 800
* 2787 1
+ 9712 17
= 9713 800
imp 9714 209
imp 9711 9715
imp 9709 9716
all 9717
all 9718
all 9719
= 646 1239
= 649 1239
imp 9722 209
imp 9721 9723
imp 644 9724
all 9725
all 9726
all 9727
all 9728
spec 658 272 1968
spec 9729 132 9730
spec 9720 17 9731
spec 9705 117 9732
spec 9691 1 9733
spec 9678 5 9734
mp 9667 9735 1968
mp 650 9736 1968
mp 647 9737 1968
mp 113 2441 9738
= 1745 866
imp 9740 89
all 9741
imp 9742 89
= 9657 589
= 9661 589
imp 9745 357
imp 9744 9746
imp 9743 9747
= 4396 1286
imp 9749 89
all 9750
imp 9751 89
+ 1174 272
= 9753 596
+ 9685 132
= 9755 596
imp 9756 209
imp 9754 9757
imp 9752 9758
all 9759
= 4454 2787
imp 9761 89
all 9762
imp 9763 89
+ 1287 589
= 9765 767
imp 9766 9701
imp 9764 9767
all 9768
all 9769
spec 9720 117 9731
spec 9770 17 9771
spec 9760 5 9772
spec 9748 1 9773
mp 644 9774 1968
mp 647 9775 1968
mp 650 9776 1968
mp 209 9739 9777
subst 1612 5 1 9778 2457
subst 2374 1 5 9779 2376
refl 9644
law 9781
subst 9663 5 1 9780 9782
= 1 9672
refl 649
law 9785
subst 9784 649 272 1968 9786
subst 9659 649 9644 9783 9787
subst 9658 272 9644 9788 1968
mp 9645 9656 9789
mp 6322 1968 9790
intro 9791
gen 9792
mp 9643 1968 9793
intro 9794
dne 9795
mp 37 1968 9796
intro 9797
gen 9798
mp 667 1968 9799
intro 9800
dne 9801
intro 9802
mp 675 1968 1968
intro 9804
intro 9805
mp 677 1968 9806
intro 9807
dne 9808
mp 675 9803 9809
intro 9810
mp 380 1968 1968
intro 9812
intro 9813
mp 677 1968 9814
intro 9815
dne 9816
mp 380 9811 9817
intro 9818
mp 678 9819 1968
intro 9820
mp 668 1968 1968
intro 9822
intro 9823
mp 670 1968 9824
intro 9825
dne 9826
mp 668 9821 9827
intro 9828
mp 663 1968 1968
intro 9830
intro 9831
mp 670 1968 9832
intro 9833
dne 9834
mp 663 9829 9835
intro 9836
mp 671 9837 1968
intro 9838
intro 9839
gen 9840
gen 9841
gen 9842
gen 9843
mp 684 9641 9844
intro 9845
s 9657
+ 9847 1
= 9848 9657
imp 9849 89
all 9850
imp 9851 89
spec 186 646 1968
+ 9672 1
= 9854 9657
imp 9855 89
all 9856
imp 9857 89
= 9848 9672
imp 9859 89
all 9860
imp 9861 89
+ 6801 272
s 9863
+ 9864 1
* 866 17
+ 9866 132
= 9865 9867
imp 9868 89
all 9869
imp 9870 89
+ 9867 1
= 9872 5
imp 9873 89
all 9874
imp 9875 89
= 9865 5
imp 9877 89
all 9878
imp 9879 89
imp 9876 9880
imp 9871 9881
* 1286 132
+ 9883 589
s 9884
+ 9885 1
= 9886 17
imp 9887 89
all 9888
imp 9889 89
= 9886 5
imp 9891 89
all 9892
imp 9893 89
imp 113 9894
imp 9890 9895
all 9896
s 646
spec 130 9898 1968
spec 9897 649 9899
spec 9882 646 9900
+ 6433 640
+ 9902 1
= 9903 9672
imp 9904 89
all 9905
imp 9906 89
= 9848 9902
imp 9908 89
all 9909
imp 9910 89
+ 6801 866
= 9865 9912
imp 9913 89
all 9914
imp 9915 89
+ 9912 1
= 9917 5
imp 9918 89
all 9919
imp 9920 89
imp 9921 9880
imp 9916 9922
+ 645 638
spec 9897 9924 9899
spec 9923 649 9925
+ 6433 638
+ 9927 1
= 9928 9902
imp 9929 89
all 9930
imp 9931 89
= 9848 9927
imp 9933 89
all 9934
imp 9935 89
+ 6801 640
= 9865 9937
imp 9938 89
all 9939
imp 9940 89
+ 9937 1
= 9942 5
imp 9943 89
all 9944
imp 9945 89
imp 9946 9880
imp 9941 9947
+ 645 376
spec 9897 9949 9899
spec 9948 9924 9950
= 9898 9949
= 9847 1
imp 9953 9880
spec 115 9898 1968
spec 9954 9949 9955
= 1 9927
addS 645 117
law 9958
refl 9949
law 9960
subst 9957 9949 9898 9959 9961
mp 9952 9956 9962
mp 9936 9951 9963
+ 6433 1
= 9965 6433
imp 9966 89
all 9967
imp 9968 89
+ 6801 1
= 9970 6801
imp 9971 89
all 9972
imp 9973 89
= 1745 5
imp 9975 89
all 9976
imp 9977 89
+ 6801 5
= 9942 9979
imp 9980 89
all 9981
imp 9982 89
imp 9978 9983
imp 9974 9984
+ 9883 1
= 9986 9883
imp 9987 89
all 9988
imp 9989 89
+ 9883 17
+ 9991 1
+ 9883 5
= 9992 9993
imp 9994 89
all 9995
imp 9996 89
imp 113 9997
imp 9990 9998
all 9999
+ 7909 1
= 10001 117
imp 10002 89
all 10003
imp 10004 89
+ 7909 17
+ 10006 1
= 10007 140
imp 10008 89
all 10009
imp 10010 89
imp 113 10011
imp 10005 10012
all 10013
all 10014
spec 149 645 1968
spec 10015 645 10016
spec 10000 376 10017
spec 9985 638 10018
spec 97 645 1968
mp 9969 10019 10020
mp 644 10021 1968
mp 9932 9964 10022
mp 9911 9926 10023
+ 1021 1
= 10025 9672
imp 10026 89
all 10027
imp 10028 89
= 9903 1021
imp 10030 89
all 10031
imp 10032 89
= 9917 9866
imp 10034 89
all 10035
imp 10036 89
+ 9866 1
= 10038 5
imp 10039 89
all 10040
imp 10041 89
imp 10042 9921
imp 10037 10043
+ 9883 1286
+ 10045 1
= 10046 17
imp 10047 89
all 10048
imp 10049 89
= 10046 5
imp 10051 89
all 10052
imp 10053 89
imp 113 10054
imp 10050 10055
all 10056
spec 130 9924 1968
spec 10057 648 10058
spec 10044 649 10059
* 640 173
+ 10061 1
= 10062 1021
imp 10063 89
all 10064
imp 10065 89
= 9903 10061
imp 10067 89
all 10068
imp 10069 89
* 866 376
= 9917 10071
imp 10072 89
all 10073
imp 10074 89
+ 10071 1
= 10076 5
imp 10077 89
all 10078
imp 10079 89
imp 10080 9921
imp 10075 10081
* 638 6
spec 10057 10083 10058
spec 10082 648 10084
= 9924 10083
= 9902 1
imp 10087 9921
spec 115 9924 1968
spec 10088 10083 10089
= 1 10061
mulS 638 5
law 10092
refl 10083
law 10094
subst 10091 10083 9924 10093 10095
mp 10086 10090 10096
mp 10070 10085 10097
= 10076 1174
imp 10099 89
all 10100
imp 10101 89
imp 6630 10102
imp 6800 10103
= 4454 1286
imp 10105 89
all 10106
imp 10107 89
* 1286 17
+ 10109 1
= 10110 1287
imp 10111 89
all 10112
imp 10113 89
imp 113 10114
imp 10108 10115
all 10116
= 7808 117
imp 10118 89
all 10119
imp 10120 89
* 2787 17
+ 10122 1
= 10123 153
imp 10124 89
all 10125
imp 10126 89
imp 113 10127
imp 10121 10128
all 10129
all 10130
spec 162 638 1968
spec 10131 638 10132
spec 10117 6 10133
spec 10104 1 10134
mp 6796 10135 6834
mp 191 10136 1968
mp 10066 10098 10137
mp 10033 10060 10138
= 649 649
spec 10027 17 1968
mp 10140 10141 9786
intro 10142
mp 10029 10139 10143
mp 9907 10024 10144
mp 9862 9901 10145
= 649 646
= 9672 1
imp 10148 9876
spec 115 649 1968
spec 10149 646 10150
= 1 9657
refl 646
law 10153
subst 10152 646 272 1968 10154
subst 10148 272 646 10155 1968
mp 10147 10151 10156
mp 9858 10146 10157
mp 9852 9853 10158
intro 10159
imp 209 89
spec 636 1 1968
spec 635 5 10162
mp 10161 10163 1968
mp 191 10160 10164
intro 10165
dne 10166
intro 10167
intro 10168
intro 10169
gen 10170
gen 10171
gen 10172
gen 10173
gen 10174
gen 10175
mp 659 9846 10176
intro 10177
imp 2374 89
spec 215 1 1968
spec 214 5 10180
imp 365 357
spec 211 5 1968
spec 10182 1 10183
mp 205 10184 1968
mp 209 10181 10185
imp 2437 126
spec 115 5 1968
spec 10187 1 10188
subst 2374 1 5 1968 2376
mp 109 10189 10190
mp 113 1968 10191
intro 10192
mp 10179 10186 10193
intro 10194
gen 10195
gen 10196
mp 637 10178 10197
intro 10198
+ 5 263
= 10200 132
spec 9036 263 1968
* 5 505
+ 17 10203
= 10204 1
= 25 42
spec 15 5 1968
spec 10206 263 10207
subst 10205 264 132 9616 10208
mp 10201 10202 10209
intro 10210
mp 9038 1968 10211
intro 10212
gen 10213
mp 267 9609 10214
intro 10215
dne 10216
intro 10217
gen 10218
gen 10219
gen 10220
gen 10221
mp 634 10199 10222
intro 10223
= 7 132
imp 10225 89
all 10226
imp 10227 89
* 6 272
s 10229
* 10230 1
* 8882 17
s 10232
= 10231 10233
imp 10234 89
all 10235
imp 10236 89
imp 10228 10237
all 10238
imp 10239 89
all 10240
imp 209 445
imp 322 10242
all 10243
* 6 589
s 10245
* 10246 1
* 7508 17
s 10248
= 10247 10249
imp 10250 89
all 10251
imp 10252 89
imp 500 10253
all 10254
imp 10255 89
all 10256
imp 10257 89
imp 10244 10258
imp 437 10259
spec 519 17 1968
spec 10260 5 10261
mp 570 10262 1968
mp 577 10263 1968
+ 8887 117
= 5 10265
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 9472 10270
imp 10271 89
imp 776 8532
imp 760 10273
all 10274
all 10275
imp 10276 89
imp 10272 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
s 9611
* 504 272
+ 10284 17
* 10283 10285
+ 272 10286
= 10287 539
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 537 10292
imp 10293 89
* 8913 117
s 10295
* 8912 596
+ 10297 132
* 10296 10298
+ 596 10299
= 10300 598
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
imp 595 10305
imp 10306 89
imp 605 10307
imp 588 10308
all 10309
all 10310
imp 10311 89
imp 10294 10312
imp 10313 89
s 395
* 257 132
+ 10316 5
* 10315 10317
+ 132 10318
spec 10280 10319 1968
= 25 504
imp 10321 89
all 10322
imp 10323 89
imp 126 7736
spec 180 5 1968
spec 10325 257 10326
= 133 504
imp 10328 89
all 10329
imp 10330 89
imp 2537 126
imp 3485 10332
imp 113 712
imp 1319 10334
all 10335
spec 130 5 1968
spec 10336 117 10337
spec 10333 257 10338
mp 3206 10339 1968
+ 7406 1
= 10341 504
imp 10342 89
all 10343
imp 10344 89
= 133 7406
imp 10346 89
all 10347
imp 10348 89
* 51 272
= 1334 10350
imp 10351 89
all 10352
imp 10353 89
+ 10350 1
= 10355 5
imp 10356 89
all 10357
imp 10358 89
imp 10359 2537
imp 10354 10360
imp 113 8341
imp 3291 10362
all 10363
spec 130 117 1968
spec 10364 6928 10365
spec 10361 257 10366
= 117 6928
imp 3211 2537
spec 115 117 1968
spec 10369 6928 10370
= 1 7406
spec 56 117 1968
refl 6928
law 10374
subst 10372 6928 117 10373 10375
mp 10368 10371 10376
mp 10349 10367 10377
= 133 132
imp 10379 89
all 10380
imp 10381 89
= 309 376
imp 10383 89
all 10384
imp 10385 89
= 309 638
imp 10387 89
all 10388
imp 10389 89
= 10355 645
imp 10391 89
all 10392
imp 10393 89
imp 2537 10394
imp 10390 10395
= 309 640
imp 10397 89
all 10398
imp 10399 89
+ 6519 1
= 10401 1021
imp 10402 89
all 10403
imp 10404 89
imp 113 10405
imp 10400 10406
all 10407
= 10401 153
imp 10409 89
all 10410
imp 10411 89
imp 113 10412
imp 570 10413
all 10414
all 10415
spec 162 51 1968
spec 10416 173 10417
spec 10408 117 10418
spec 10396 117 10419
spec 313 17 1968
mp 10386 10420 10421
spec 97 117 1968
mp 10382 10422 10423
mp 10345 10378 10424
mp 10331 10340 10425
mp 10324 10327 10426
mp 537 1968 10427
* 1 10317
+ 10429 132
* 10430 258
+ 10431 5
= 10319 10432
spec 10289 10430 1968
s 547
* 10435 10285
+ 272 10436
* 1 10285
+ 10438 272
* 10439 505
+ 10440 17
= 10437 10441
s 9473
* 8881 589
+ 10444 5
* 10443 10445
+ 589 10446
* 1 10445
+ 10448 589
* 10449 8882
+ 10450 5
= 10447 10451
all 10452
s 9496
* 8912 17
+ 10455 5
* 10454 10456
+ 17 10457
* 1 10456
+ 10459 17
* 10460 8913
+ 10461 5
= 10458 10462
all 10463
all 10464
spec 532 257 1968
spec 10465 132 10466
spec 10453 5 10467
spec 10442 1 10468
mp 10433 10434 10469
intro 10470
mp 10291 10428 10471
intro 10472
mp 10294 1968 10473
= 9551 10299
imp 10475 89
all 10476
imp 10477 89
* 8071 1
= 10479 5
imp 10480 89
all 10481
imp 10482 89
+ 767 5
= 10484 8108
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 8107 10489
imp 10490 89
imp 10483 10491
imp 8115 10492
+ 10444 117
* 10233 10494
= 174 8117
imp 10496 89
all 10497
imp 10498 89
+ 8122 17
= 800 10500
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
imp 10499 10505
imp 10506 89
* 8117 1
= 10508 5
imp 10509 89
all 10510
imp 10511 89
+ 800 5
= 10513 10500
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
imp 10499 10518
imp 10519 89
imp 10512 10520
imp 10507 10521
all 10522
= 174 8649
imp 10524 89
all 10525
imp 10526 89
+ 8654 17
= 1239 10528
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 10527 10533
imp 10534 89
* 8649 1
= 10536 5
imp 10537 89
all 10538
imp 10539 89
+ 1239 5
= 10541 10528
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
imp 10527 10546
imp 10547 89
imp 10540 10548
imp 10535 10549
all 10550
all 10551
= 1501 539
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
imp 537 10557
imp 10558 89
+ 1501 5
= 10560 539
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 537 10565
imp 10566 89
imp 551 10567
imp 10559 10568
all 10569
all 10570
all 10571
spec 565 589 1968
spec 10572 272 10573
spec 10552 5 10574
spec 10523 1 10575
spec 10493 10495 10576
mp 605 10577 1968
= 9551 10296
imp 10579 89
all 10580
imp 10581 89
* 866 596
s 10583
* 10584 132
s 10585
= 10479 10586
imp 10587 89
all 10588
imp 10589 89
* 10586 5
= 10479 10591
imp 10592 89
all 10593
imp 10594 89
imp 10590 10595
= 10508 17
imp 10597 89
all 10598
imp 10599 89
= 10508 69
imp 10601 89
all 10602
imp 10603 89
imp 10600 10604
all 10605
spec 342 10230 1968
spec 10606 10233 10607
spec 10596 10494 10608
= 7 589
imp 10610 89
all 10611
imp 10612 89
* 6 596
s 10614
* 10615 1
= 10616 10586
imp 10617 89
all 10618
imp 10619 89
imp 10613 10620
spec 10621 5 1968
mp 588 10622 1968
mp 10582 10609 10623
mp 10478 10578 10624
intro 10625
intro 10626
gen 10627
gen 10628
mp 10311 10474 10629
intro 10630
mp 10314 10320 10631
intro 10632
mp 10282 1968 10633
intro 10634
gen 10635
mp 10241 10264 10636
intro 10637
dne 10638
intro 10639
intro 10640
intro 10641
gen 10642
gen 10643
gen 10644
gen 10645
mp 629 10224 10646
intro 10647
mp 537 1968 1968
intro 10649
intro 10650
mp 545 1968 10651
intro 10652
dne 10653
mp 537 1968 10654
mp 543 1968 1968
intro 10656
intro 10657
mp 545 1968 10658
intro 10659
dne 10660
+ 589 17
= 10662 10265
imp 10663 89
all 10664
imp 10665 89
= 9473 17
imp 10667 89
all 10668
+ 596 117
+ 8918 132
= 10670 10671
imp 10672 89
all 10673
imp 10674 89
* 8 8882
+ 10676 117
= 10662 10677
spec 10673 8 1968
* 18 8913
+ 10680 132
= 5823 10681
* 5 8882
+ 10683 117
= 1 596
refl 589
law 10686
subst 10685 589 10684 1968 10687
* 17 8913
+ 10689 132
+ 10690 1
= 10691 10681
* 8913 5
= 1 10693
refl 9473
law 10695
subst 10694 9473 17 1968 10696
subst 1789 17 9473 10697 2405
+ 10690 10693
= 10699 1
* 1 4901
* 5 4901
+ 273 117
+ 10702 10703
+ 5 10704
+ 2688 10705
+ 10701 10706
+ 1 10707
= 1 10681
= 10681 1
+ 10702 273
+ 5 10711
+ 2688 10712
+ 10701 10713
+ 1 10714
+ 10715 117
* 272 589
* 5 10717
* 17 10717
+ 10719 6323
+ 17 10720
+ 927 10721
+ 10718 10722
+ 5 10723
+ 10724 132
= 10725 1
+ 10714 117
+ 1 10727
+ 10723 132
+ 5 10729
= 10730 8
= 10729 1
+ 10713 117
+ 10701 10733
+ 10722 132
+ 10718 10735
+ 10718 1
= 10736 10737
= 10735 1
+ 10712 117
+ 2688 10740
+ 10721 132
+ 927 10742
+ 927 1
= 10743 10744
= 10742 1
+ 10711 117
+ 5 10747
+ 10720 132
+ 17 10749
= 10750 25
+ 10720 1
+ 6323 1
+ 10719 10753
= 10752 10754
* 589 596
* 117 10756
+ 10757 5
+ 10758 1
+ 10757 8
= 10759 10760
all 10761
spec 23 10702 1968
spec 10762 273 10763
spec 10755 117 10764
refl 10748
law 10766
subst 10751 10747 10704 10765 10767
+ 10721 1
+ 17 10752
= 10769 10770
+ 117 8
= 164 10772
all 10773
spec 23 5 1968
spec 10774 10711 10775
spec 10771 117 10776
subst 10746 10748 10705 10768 10777
refl 10741
law 10779
subst 10745 10740 10705 10778 10780
+ 10722 1
+ 927 10769
= 10782 10783
+ 4217 5
+ 10785 1
+ 4217 8
= 10786 10787
all 10788
spec 23 2688 1968
spec 10789 10712 10790
spec 10784 117 10791
subst 10739 10741 10706 10781 10792
refl 10734
law 10794
subst 10738 10733 10706 10793 10795
+ 10723 1
+ 10718 10782
= 10797 10798
* 17 10756
+ 10800 5
+ 10801 1
+ 10800 8
= 10802 10803
all 10804
spec 23 10701 1968
spec 10805 10713 10806
spec 10799 117 10807
subst 10732 10734 10707 10796 10808
refl 10728
law 10810
subst 10731 10727 10707 10809 10811
+ 10724 1
+ 5 10797
= 10813 10814
spec 23 1 1968
spec 22 10714 10816
spec 10815 117 10817
subst 10726 10728 10708 10812 10818
= 10681 9646
= 10680 1
+ 4901 272
+ 51 10822
* 13 10823
+ 5 17
+ 10717 589
+ 51 10826
* 10825 10827
= 10828 1
+ 10701 2688
+ 1 10830
+ 10831 10712
+ 10718 927
+ 5 10833
+ 10834 10721
= 10835 1
+ 10830 10712
+ 1 10837
+ 10833 10721
+ 5 10839
= 10840 8
+ 10833 1
+ 10718 10744
= 10842 10843
spec 10805 2688 10806
spec 10844 10712 10845
refl 10838
law 10847
subst 10841 10837 10714 10846 10848
+ 10834 1
+ 5 10842
= 10850 10851
spec 22 10830 10816
spec 10852 10712 10853
subst 10836 10838 10715 10849 10854
* 1 10823
* 5 10823
+ 10856 10857
* 5 10827
* 17 10827
+ 10859 10860
= 10861 1
+ 10831 10857
+ 10834 10860
= 10864 10850
= 10860 1
* 5 51
* 5 10822
+ 10867 10868
* 17 51
* 17 10826
+ 10870 10871
= 10872 1
+ 5 10868
+ 17 10871
= 10875 25
+ 10717 1
* 17 10877
+ 10719 70
= 10878 10879
* 117 8
+ 153 331
= 10881 10882
all 10883
spec 74 5 1968
spec 10884 4901 10885
spec 10880 272 10886
refl 10874
law 10888
subst 10876 10868 10711 10887 10889
+ 1 10871
= 10872 10891
refl 10869
law 10893
subst 10892 10867 5 5544 10894
subst 10873 10874 10712 10890 10895
* 17 309
+ 10870 70
= 10897 10898
spec 10884 51 10885
spec 10899 10822 10900
subst 10866 10869 10712 10896 10901
refl 10863
law 10903
subst 10865 10857 10712 10902 10904
+ 1 10860
= 10861 10906
= 10859 1
* 1 10822
+ 52 10909
* 5 10826
+ 10867 10911
= 10912 1
+ 1 10909
+ 5 10911
= 10915 8
* 5 10877
+ 10718 59
= 10917 10918
spec 74 1 1968
spec 73 4901 10920
spec 10919 272 10921
refl 10914
law 10923
subst 10916 10909 10830 10922 10924
+ 1 10911
= 10912 10926
refl 10910
law 10928
subst 10927 52 1 2390 10929
subst 10913 10914 10831 10925 10930
* 5 309
+ 10867 59
= 10932 10933
spec 73 51 10920
spec 10934 10822 10935
subst 10908 10910 10831 10931 10936
refl 10858
law 10938
subst 10907 10856 10831 10937 10939
subst 10862 10863 10832 10905 10940
* 10825 1
+ 59 70
= 10942 10943
spec 80 1 1968
spec 79 5 10945
spec 10944 10823 10946
subst 10829 10858 10832 10941 10947
subst 10829 10832 10715 10855 10948
* 13 8882
* 10825 8913
= 10951 10942
= 8913 1
+ 10822 51
+ 10826 51
= 10955 1
+ 51 272
+ 4901 10957
+ 10717 309
+ 51 10877
= 10959 10960
+ 10756 8
+ 10756 1
+ 5 10963
= 10962 10964
all 10965
spec 34 4901 1968
spec 10966 51 10967
spec 10961 272 10968
+ 4901 5866
+ 589 51
+ 10717 10971
= 10972 10877
+ 1 589
= 1493 10974
spec 15 272 1968
spec 10975 51 10976
refl 10970
law 10978
subst 10973 5866 10957 10977 10979
+ 10826 1
+ 10717 1493
= 10981 10982
+ 10756 5
+ 10984 1
= 10985 10962
all 10986
spec 23 4901 1968
spec 10987 272 10988
spec 10983 51 10989
subst 10956 10970 10958 10980 10990
subst 10956 10958 10823 10969 10991
s 10822
= 1 10955
+ 10822 0
s 10995
+ 10826 0
s 10997
= 10998 198
add0 10822
law 11000
refl 10996
law 11002
subst 10999 10995 10822 11001 11003
addS 10822 0
law 11005
subst 10956 10996 10993 11004 11006
refl 10954
law 11008
subst 10994 10954 10993 11007 11009
= 8913 198
= 8912 1
* 5852 272
* 10957 589
= 11014 1
+ 272 4901
spec 10975 4901 10976
+ 10350 4901
* 51 589
+ 11019 10717
+ 1 10717
= 11020 11021
spec 56 272 1968
refl 11018
law 11024
subst 11022 10350 272 11023 11025
* 10957 1
+ 55 1273
= 11027 11028
+ 51 5
* 11030 1
+ 55 59
= 11031 11032
all 11033
spec 80 51 1968
spec 11034 132 11035
spec 11029 272 11036
subst 11015 11018 11016 11026 11037
subst 11015 11016 10822 11017 11038
= 8912 5603
= 640 1
= 1 5866
= 5866 1
+ 132 0
s 11044
= 5455 198
add0 132
law 11047
refl 11045
law 11049
subst 11046 11044 132 11048 11050
addS 132 0
law 11052
subst 11043 11045 638 11051 11053
refl 5864
law 11055
subst 11042 5864 638 11054 11056
subst 11041 5864 5852 5869 11057
refl 8881
law 11059
subst 11040 638 5852 11058 11060
subst 11012 11013 10822 11039 11061
refl 8882
law 11063
subst 11011 8881 10822 11062 11064
subst 10953 10993 10954 11010 11065
subst 10953 10954 10823 10992 11066
refl 10950
law 11068
subst 10952 8882 10823 11067 11069
= 10680 8918
spec 10206 1 10207
refl 10676
law 11073
subst 11071 8 13 11072 11074
subst 10821 10950 10824 11070 11075
subst 10821 10824 10715 10949 11076
refl 10677
law 11078
subst 10820 10676 10715 11077 11079
subst 10710 10716 10708 10819 11080
subst 10709 10677 10708 11081 11079
+ 10705 10831
+ 6323 132
+ 10719 11084
+ 17 11085
+ 11086 10834
= 11087 1
+ 2688 10704
+ 10701 11089
+ 1 11090
+ 5 11091
+ 927 11085
+ 10718 11093
+ 5 11094
+ 17 11095
= 11096 1
+ 5 11090
+ 1 11098
+ 17 11094
+ 5 11100
= 11101 8
= 11100 1
+ 5 11089
+ 10701 11104
+ 17 11093
+ 10718 11106
= 11107 10737
+ 17 10744
+ 927 25
= 11109 11110
+ 5 118
= 10772 11112
all 11113
spec 34 5 1968
spec 11114 2688 11115
spec 11111 10704 11116
refl 11105
law 11118
subst 11108 11104 10706 11117 11119
+ 17 10737
+ 10718 25
= 11121 11122
spec 11114 10701 11115
spec 11123 11089 11124
subst 11103 11105 10707 11120 11125
refl 11099
law 11127
subst 11102 11098 10707 11126 11128
spec 11114 1 11115
spec 32 11090 11130
subst 11097 11099 10708 11129 11131
+ 10704 10831
+ 5 11133
+ 11085 10834
+ 17 11135
= 11136 25
= 11135 1
+ 2688 10703
+ 10701 11139
+ 1 11140
+ 10702 11141
+ 927 11084
+ 10718 11143
+ 5 11144
+ 10719 11145
= 11146 1
+ 10702 11140
+ 1 11148
+ 10719 11144
+ 5 11150
= 11151 8
= 11150 1
+ 10702 11139
+ 10701 11154
+ 10719 11143
+ 10718 11156
= 11157 10737
+ 10719 10744
+ 10719 1
+ 927 11160
= 11159 11161
+ 10757 1
+ 5 11163
= 10760 11164
all 11165
spec 34 10702 1968
spec 11166 2688 11167
spec 11162 10703 11168
refl 11155
law 11170
subst 11158 11154 11089 11169 11171
+ 10719 10737
+ 10718 11160
= 11173 11174
spec 11166 10701 11167
spec 11175 11139 11176
subst 11153 11155 11090 11172 11177
refl 11149
law 11179
subst 11152 11148 11090 11178 11180
+ 10719 8
+ 5 11160
= 11182 11183
spec 11166 1 11167
spec 11184 11140 11185
subst 11147 11149 11091 11181 11186
+ 10703 10831
+ 10702 11188
+ 11084 10834
+ 10719 11190
= 11191 11160
= 11190 1
+ 2688 117
+ 10701 11194
+ 1 11195
+ 273 11196
+ 927 132
+ 10718 11198
+ 5 11199
+ 6323 11200
= 11201 1
+ 273 11195
+ 1 11203
+ 6323 11199
+ 5 11205
= 11206 8
= 11205 1
+ 273 11194
+ 10701 11209
+ 6323 11198
+ 10718 11211
= 11212 10737
+ 6323 10744
+ 927 10753
= 11214 11215
+ 7128 8
+ 7128 1
+ 5 11218
= 11217 11219
all 11220
spec 34 273 1968
spec 11221 2688 11222
spec 11216 117 11223
refl 11210
law 11225
subst 11213 11209 11139 11224 11226
+ 6323 10737
+ 10718 10753
= 11228 11229
spec 11221 10701 11222
spec 11230 11194 11231
subst 11208 11210 11140 11227 11232
refl 11204
law 11234
subst 11207 11203 11140 11233 11235
+ 6323 8
+ 5 10753
= 11237 11238
spec 11221 1 11222
spec 11239 11195 11240
subst 11202 11204 11141 11236 11241
+ 117 10831
+ 273 11243
+ 132 10834
+ 6323 11245
= 11246 10753
= 11245 1
+ 117 10830
+ 1 11249
+ 132 10833
+ 5 11251
= 11252 8
= 11251 1
+ 117 2688
+ 10701 11255
+ 132 927
+ 10718 11257
= 11258 10737
= 133 9646
spec 15 117 1968
spec 11260 2688 11261
refl 11256
law 11263
subst 11259 11255 11194 11262 11264
+ 132 10737
+ 10718 133
= 11266 11267
+ 272 8
+ 5 1334
= 11269 11270
all 11271
spec 34 117 1968
spec 11272 10701 11273
spec 11268 2688 11274
subst 11254 11256 11195 11265 11275
refl 11250
law 11277
subst 11253 11249 11195 11276 11278
spec 11272 1 11273
spec 5859 10830 11280
subst 11248 11250 11196 11279 11281
refl 11244
law 11283
subst 11247 11243 11196 11282 11284
+ 11084 1
+ 6323 133
= 11286 11287
+ 7128 5
+ 11289 1
= 11290 11217
all 11291
spec 23 273 1968
spec 11292 117 11293
spec 11288 10831 11294
subst 11193 11244 11197 11285 11295
subst 11193 11197 11141 11242 11296
refl 11189
law 11298
subst 11192 11188 11141 11297 11299
+ 11085 1
+ 10719 11286
= 11301 11302
spec 10762 10703 10763
spec 11303 10831 11304
subst 11138 11189 11142 11300 11305
subst 11138 11142 11091 11187 11306
refl 11134
law 11308
subst 11137 11133 11091 11307 11309
+ 11086 1
+ 17 11301
= 11311 11312
spec 10774 10704 10775
spec 11313 10831 11314
subst 11088 11134 11092 11310 11315
subst 11088 11092 10708 11132 11316
+ 10705 9473
+ 11086 10693
= 11319 11311
= 10693 1
* 10823 1
* 10827 5
= 11323 1
* 10822 1
+ 55 11325
* 10826 5
+ 238 11327
= 11328 1
+ 1 11325
+ 5 11327
= 11331 8
= 11327 1
+ 4951 1273
* 10717 5
+ 11335 7051
= 11336 1
+ 10701 1273
+ 10718 7051
= 11339 10737
= 1544 5603
spec 66 272 1968
spec 11341 1 11342
refl 11338
law 11344
subst 11340 1273 2688 11343 11345
+ 1 7051
= 11336 11347
= 11335 1
* 132 2688
* 272 927
= 11351 1
* 2665 272
* 273 1
* 5 1273
= 11354 11355
spec 85 132 5733
spec 11356 272 11357
* 1418 272
* 4932 589
= 11360 5603
spec 4893 1 4894
refl 11359
law 11363
subst 11361 1418 2665 11362 11364
= 1 11360
spec 7055 1 7056
spec 4935 272 11367
subst 11366 11359 11350 11368 11364
subst 11352 11359 11353 11365 11369
subst 11352 11353 10701 11358 11370
* 272 7051
= 11372 1273
refl 4952
law 11374
subst 11373 1273 2688 11343 11375
* 10717 1
* 272 1544
= 11377 11378
spec 7055 272 7056
spec 11379 1 11380
subst 11349 4952 11350 11376 11381
subst 11349 11350 10701 11371 11382
refl 11334
law 11384
subst 11348 4951 10701 11383 11385
subst 11337 11338 10830 11346 11386
* 10826 1
+ 11377 1544
= 11388 11389
* 10984 1
* 10756 1
+ 11392 59
= 11391 11393
all 11394
spec 80 4901 1968
spec 11395 272 11396
spec 11390 1 11397
subst 11333 11334 10830 11387 11398
refl 11330
law 11400
subst 11332 11325 10830 11399 11401
+ 1 11327
= 11328 11403
spec 56 1 1968
refl 11326
law 11406
subst 11404 55 1 11405 11407
subst 11329 11330 10831 11402 11408
* 10827 1
+ 55 11388
= 11410 11411
spec 11034 10822 11035
spec 11412 1 11413
subst 11324 11326 10831 11409 11414
= 10693 64
subst 11416 8882 10823 11067 10696
subst 11321 11322 10831 11415 11417
refl 11318
law 11419
subst 11320 9473 10831 11418 11420
+ 1 10693
= 10699 11422
= 10690 1
= 10690 9646
= 10689 1
= 10689 70
refl 10683
law 11428
subst 11427 8882 10823 11067 11429
subst 11426 10857 10712 10902 11430
refl 10684
law 11432
subst 11425 10683 10712 11431 11433
subst 11424 10740 10705 10778 11434
+ 10684 9473
refl 11436
law 11437
subst 11423 10684 10705 11435 11438
subst 10700 11318 11083 11421 11439
subst 10700 11083 10708 11317 11440
subst 10700 10708 10677 11082 11441
subst 10692 9473 17 10698 11442
subst 10682 10684 589 10688 11443
mp 10678 10679 11444
intro 11445
mp 10675 1968 11446
intro 11447
gen 11448
mp 10669 1968 11449
intro 11450
dne 11451
mp 10666 1968 11452
intro 11453
gen 11454
mp 542 10661 11455
intro 11456
dne 11457
mp 556 10655 11458
intro 11459
intro 11460
intro 11461
gen 11462
gen 11463
gen 11464
gen 11465
gen 11466
mp 566 10648 11467
intro 11468
+ 4887 17
* 743 11470
+ 117 11471
= 11472 1
* 1 4909
* 1 4227
* 117 117
* 17 11476
* 1 11477
+ 17 4227
+ 5 11479
+ 11478 11480
+ 11475 11481
+ 11474 11482
+ 64 11483
* 5 11470
+ 11485 117
* 11486 638
+ 11487 17
= 1 11488
= 11488 1
+ 11478 11479
+ 11475 11491
+ 11474 11492
+ 64 11493
+ 11494 5
* 5 4889
* 132 132
* 117 11497
* 5 11498
+ 117 4897
+ 11499 11500
+ 4898 11501
+ 11496 11502
+ 4003 11503
+ 11504 17
= 11505 1
+ 11493 5
+ 64 11507
+ 11503 17
+ 4003 11509
+ 4003 1
= 11510 11511
= 11509 1
+ 11492 5
+ 11474 11514
+ 11502 17
+ 11496 11516
+ 11496 1
= 11517 11518
= 11516 1
+ 11491 5
+ 11475 11521
+ 11501 17
+ 4898 11523
+ 4898 1
= 11524 11525
= 11523 1
+ 11479 5
+ 11478 11528
+ 11500 17
+ 11499 11530
+ 11499 1
= 11531 11532
= 11530 1
+ 5 4227
+ 17 11535
+ 117 25
+ 17 118
= 11537 11538
spec 5860 5 5861
spec 11539 4227 11540
+ 4227 5
+ 17 11542
+ 4897 17
+ 117 11544
= 11545 118
+ 4897 1
+ 1 4897
= 11547 11548
spec 15 4227 1968
spec 11549 5 11550
refl 11543
law 11552
subst 11546 11542 11535 11551 11553
+ 11500 1
+ 117 11547
= 11555 11556
spec 5879 4227 5880
spec 11557 5 11558
subst 11534 11543 11536 11554 11559
subst 11534 11536 11480 11541 11560
refl 11529
law 11562
subst 11533 11528 11480 11561 11563
+ 11501 1
+ 11499 11555
= 11565 11566
* 272 272
* 132 11568
* 17 11569
+ 11570 5
+ 11571 1
+ 11570 8
= 11572 11573
all 11574
spec 23 11478 1968
spec 11575 11479 11576
spec 11567 5 11577
subst 11527 11529 11481 11564 11578
refl 11522
law 11580
subst 11526 11521 11481 11579 11581
+ 11502 1
+ 4898 11565
= 11583 11584
* 17 4901
+ 11586 5
+ 11587 1
+ 11586 8
= 11588 11589
all 11590
spec 23 11475 1968
spec 11591 11491 11592
spec 11585 5 11593
subst 11520 11522 11482 11582 11594
refl 11515
law 11596
subst 11519 11514 11482 11595 11597
+ 11503 1
+ 11496 11583
= 11599 11600
* 17 874
+ 11602 5
+ 11603 1
+ 11602 8
= 11604 11605
all 11606
spec 23 11474 1968
spec 11607 11492 11608
spec 11601 5 11609
subst 11513 11515 11483 11598 11610
refl 11508
law 11612
subst 11512 11507 11483 11611 11613
+ 11504 1
+ 4003 11599
= 11615 11616
+ 11542 1
+ 4227 8
= 11618 11619
all 11620
spec 23 64 1968
spec 11621 11493 11622
spec 11617 5 11623
subst 11506 11508 11484 11614 11624
= 11488 42
= 11487 1
+ 11475 17
+ 64 11628
* 11629 5796
+ 4898 117
+ 4003 11631
* 11632 5852
= 11633 1
+ 64 11474
+ 11635 11492
+ 4003 11496
+ 11637 1
+ 4003 11518
= 11638 11639
spec 11621 11474 11622
spec 11640 11492 11641
* 64 5796
* 11628 5796
+ 11643 11644
* 4003 5852
* 11631 5852
+ 11646 11647
= 11648 1
+ 11635 11644
+ 11637 11647
= 11651 11638
= 11647 1
+ 11475 11478
+ 11654 11479
+ 4898 11499
+ 11656 1
+ 4898 11532
= 11657 11658
spec 11591 11478 11592
spec 11659 11479 11660
* 11475 5796
* 17 5796
+ 11662 11663
* 4898 5852
* 117 5852
+ 11665 11666
= 11667 1
+ 11654 11663
+ 11656 11666
= 11670 11657
= 11666 1
+ 10870 4227
* 117 51
+ 11674 4897
= 11675 11548
spec 53 17 1968
refl 11673
law 11678
subst 11676 10870 17 11677 11679
* 117 309
+ 11674 331
= 11681 11682
* 132 8
+ 2544 1418
= 11684 11685
all 11686
spec 74 17 1968
spec 11687 51 11688
spec 11683 117 11689
subst 11672 11673 11479 11680 11690
refl 11669
law 11692
subst 11671 11663 11479 11691 11693
+ 1 11666
= 11667 11695
= 11665 1
* 11475 51
* 11475 117
+ 11698 11699
* 4898 51
* 4898 132
+ 11701 11702
= 11703 1
+ 11475 11699
+ 4898 11702
= 11706 11525
= 11702 1
* 4227 117
* 1 11709
* 4897 132
* 5 11711
= 11712 59
* 4897 1
* 117 1418
= 11714 11715
all 5744
spec 86 17 1968
spec 11717 117 11718
spec 11716 117 11719
refl 11710
law 11721
subst 11713 11709 11477 11720 11722
* 4898 1
* 5 11714
= 11724 11725
spec 85 4227 5733
spec 11726 117 11727
subst 11708 11710 11478 11723 11728
refl 11705
law 11730
subst 11707 11699 11478 11729 11731
+ 1 11702
= 11703 11733
spec 53 11475 1968
refl 11700
law 11736
subst 11734 11698 11475 11735 11737
subst 11704 11705 11654 11732 11738
* 4898 309
+ 11701 11724
= 11740 11741
* 11586 8
* 11586 5
* 11586 1
+ 11744 11745
= 11743 11746
all 11747
spec 74 11475 1968
spec 11748 51 11749
spec 11742 117 11750
subst 11697 11700 11654 11739 11751
refl 11664
law 11753
subst 11696 11662 11654 11752 11754
subst 11668 11669 11655 11694 11755
* 11631 1
+ 11724 331
= 11757 11758
* 11587 1
+ 11745 59
= 11760 11761
all 11762
spec 80 11475 1968
spec 11763 17 11764
spec 11759 5796 11765
subst 11653 11664 11655 11756 11766
subst 11653 11655 11492 11661 11767
refl 11650
law 11769
subst 11652 11644 11492 11768 11770
+ 1 11647
= 11648 11772
= 11646 1
* 64 51
* 64 117
+ 11775 11776
* 4003 51
* 4003 132
+ 11778 11779
= 11780 1
+ 64 11776
+ 4003 11779
= 11783 11511
* 4003 1
* 5 70
= 11785 11786
spec 85 5 5733
spec 11787 117 11788
refl 11782
law 11790
subst 11784 11776 11474 11789 11791
+ 1 11779
= 11780 11793
spec 53 64 1968
refl 11777
law 11796
subst 11794 11775 64 11795 11797
subst 11781 11782 11635 11792 11798
* 4003 309
+ 11778 11785
= 11800 11801
* 4227 8
* 4227 5
* 4227 1
+ 11804 11805
= 11803 11806
all 11807
spec 74 64 1968
spec 11808 51 11809
spec 11802 117 11810
subst 11774 11777 11635 11799 11811
refl 11645
law 11813
subst 11773 11643 11635 11812 11814
subst 11649 11650 11636 11771 11815
* 11632 1
+ 11785 11757
= 11817 11818
* 11542 1
+ 11805 59
= 11820 11821
all 11822
spec 80 64 1968
spec 11823 11628 11824
spec 11819 5796 11825
subst 11634 11645 11636 11816 11826
subst 11634 11636 11494 11642 11827
* 11629 376
* 11632 638
= 11830 11817
= 638 1
spec 11260 51 11261
= 1 5864
= 5864 1
= 11045 198
add0 117
law 11837
refl 5831
law 11839
subst 11836 5577 117 11838 11840
addS 117 0
law 11842
subst 11835 5831 376 11841 11843
refl 5827
law 11845
subst 11834 5827 376 11844 11846
subst 11832 5827 5796 11833 11847
refl 11829
law 11849
subst 11831 376 5796 11848 11850
* 1 638
= 11487 11852
= 11486 1
+ 64 11475
+ 11855 17
+ 4003 4898
+ 11857 1
+ 4003 11525
= 11858 11859
spec 11621 11475 11622
spec 11860 17 11861
= 11486 5823
= 11485 1
* 1 11535
* 5 25
+ 4003 59
= 11866 11867
spec 73 5 10920
spec 11868 4227 11869
= 11485 59
= 11470 1
= 11470 42
spec 4923 17 4924
refl 522
law 11875
subst 11873 426 4227 11874 11876
subst 11872 11542 11535 11551 11877
refl 525
law 11879
subst 11871 522 11535 11878 11880
subst 11864 11865 11855 11870 11881
refl 526
law 11883
subst 11863 525 11855 11882 11884
subst 11854 11856 11629 11862 11885
refl 527
law 11887
subst 11853 526 11629 11886 11888
subst 11627 11829 11630 11851 11889
subst 11627 11630 11494 11828 11890
refl 528
law 11892
subst 11626 527 11494 11891 11893
subst 11490 11495 11484 11625 11894
subst 11489 528 11484 11895 11893
+ 11478 11535
+ 11475 11897
+ 11474 11898
+ 64 11899
+ 17 11900
+ 17 4897
+ 11499 11902
+ 4898 11903
+ 11496 11904
+ 4003 11905
+ 117 11906
= 11907 1
+ 17 11899
+ 64 11909
+ 117 11905
+ 4003 11911
= 11912 11511
= 11911 1
+ 17 11898
+ 11474 11915
+ 117 11904
+ 11496 11917
= 11918 11518
= 11917 1
+ 17 11897
+ 11475 11921
+ 117 11903
+ 4898 11923
= 11924 11525
= 11923 1
+ 11478 11536
+ 117 11902
+ 11499 11928
= 11929 11532
refl 11927
law 11931
subst 11930 11536 11480 11541 11932
+ 117 11532
+ 11499 118
= 11934 11935
spec 5860 11478 5861
spec 11936 11535 11937
subst 11926 11927 11481 11933 11938
refl 11922
law 11940
subst 11925 11921 11481 11939 11941
+ 117 11525
+ 4898 118
= 11943 11944
spec 5860 11475 5861
spec 11945 11897 11946
subst 11920 11922 11482 11942 11947
refl 11916
law 11949
subst 11919 11915 11482 11948 11950
+ 117 11518
+ 11496 118
= 11952 11953
spec 5860 11474 5861
spec 11954 11898 11955
subst 11914 11916 11483 11951 11956
refl 11910
law 11958
subst 11913 11909 11483 11957 11959
+ 117 11511
+ 4003 118
= 11961 11962
spec 5860 64 5861
spec 11963 11899 11964
subst 11908 11910 11484 11960 11965
= 11472 118
= 11471 1
+ 1 1048
+ 51 11969
* 11970 11535
+ 5 4904
+ 51 11972
* 11973 11902
= 11974 1
+ 11474 11654
+ 64 11976
+ 11535 11977
+ 11496 11656
+ 4003 11979
+ 11902 11980
= 11981 1
+ 11478 4227
+ 11475 11983
+ 11474 11984
+ 64 11985
+ 5 11986
+ 11499 4897
+ 4898 11988
+ 11496 11989
+ 4003 11990
+ 17 11991
= 11992 1
+ 5 11985
+ 64 11994
+ 17 11990
+ 4003 11996
= 11997 11511
= 11996 1
+ 5 11984
+ 11474 12000
+ 17 11989
+ 11496 12002
= 12003 11518
= 12002 1
+ 5 11983
+ 11475 12006
+ 17 11988
+ 4898 12008
= 12009 11525
+ 17 11532
+ 11499 25
= 12011 12012
spec 11114 11478 11115
spec 12013 4227 12014
refl 12007
law 12016
subst 12010 12006 11897 12015 12017
+ 17 11525
+ 4898 25
= 12019 12020
spec 11114 11475 11115
spec 12021 11983 12022
subst 12005 12007 11898 12018 12023
refl 12001
law 12025
subst 12004 12000 11898 12024 12026
+ 17 11518
+ 11496 25
= 12028 12029
spec 11114 11474 11115
spec 12030 11984 12031
subst 11999 12001 11899 12027 12032
refl 11995
law 12034
subst 11998 11994 11899 12033 12035
+ 17 11511
+ 4003 25
= 12037 12038
spec 11114 64 11115
spec 12039 11985 12040
subst 11993 11995 11900 12036 12041
+ 4227 11977
+ 5 12043
+ 4897 11980
+ 17 12045
= 12046 25
= 12045 1
+ 4227 11976
+ 64 12049
+ 4897 11979
+ 4003 12051
= 12052 11511
= 12051 1
+ 4227 11654
+ 11474 12055
+ 4897 11656
+ 11496 12057
= 12058 11518
= 12057 1
+ 4227 11478
+ 11475 12061
+ 4897 11499
+ 4898 12063
= 12064 11525
spec 11549 11478 11550
refl 12062
law 12067
subst 12065 12061 11983 12066 12068
+ 4897 11525
+ 4898 11547
= 12070 12071
+ 4901 8
+ 4901 1
+ 5 12074
= 12073 12075
all 12076
spec 34 4227 1968
spec 12077 11475 12078
spec 12072 11478 12079
subst 12060 12062 11984 12069 12080
refl 12056
law 12082
subst 12059 12055 11984 12081 12083
+ 4897 11518
+ 11496 11547
= 12085 12086
spec 12077 11474 12078
spec 12087 11654 12088
subst 12054 12056 11985 12084 12089
refl 12050
law 12091
subst 12053 12049 11985 12090 12092
+ 4897 11511
+ 4003 11547
= 12094 12095
spec 12077 64 12078
spec 12096 11976 12097
subst 12048 12050 11986 12093 12098
refl 12044
law 12100
subst 12047 12043 11986 12099 12101
+ 11902 1
+ 17 11547
= 12103 12104
spec 10774 4227 10775
spec 12105 11977 12106
subst 11982 12044 11987 12102 12107
subst 11982 11987 11900 12042 12108
* 51 11535
* 11969 11535
+ 12110 12111
* 51 11902
* 11972 11902
+ 12113 12114
= 12115 1
+ 11535 12111
+ 11902 12114
= 12118 12103
= 12114 1
+ 11474 11478
+ 11855 12121
+ 11496 11499
+ 11857 12123
= 12124 1
+ 11475 12121
+ 64 12126
+ 4898 12123
+ 4003 12128
= 12129 11511
+ 4898 11518
+ 11496 11525
= 12131 12132
+ 11586 1
+ 5 12134
= 11589 12135
all 12136
spec 34 11475 1968
spec 12137 11474 12138
spec 12133 11478 12139
refl 12127
law 12141
subst 12130 12126 11976 12140 12142
spec 11860 12121 11861
subst 12125 12127 11977 12143 12144
* 1048 11535
+ 11865 12146
* 5 11902
* 4904 11902
+ 12148 12149
= 12150 1
+ 11855 12146
+ 11857 12149
= 12153 11858
= 12149 1
* 1048 5
* 1048 4227
+ 12156 12157
* 4904 17
* 4904 4897
+ 12159 12160
= 12161 1
+ 11474 12157
+ 11496 12160
= 12164 11518
= 12160 1
* 117 4227
* 1 12167
* 132 4897
* 5 12169
= 12170 59
= 12169 1
* 426 117
* 4887 132
= 12174 2665
refl 12173
law 12176
subst 12175 426 4227 11874 12177
= 1 12174
* 4887 1
* 132 331
= 12180 12181
spec 4936 17 4937
spec 12182 117 12183
subst 12179 12173 12167 12184 12177
subst 12172 12173 11709 12178 12185
subst 12172 11709 11477 11720 12186
refl 12168
law 12188
subst 12171 12167 11477 12187 12189
spec 5732 4227 5734
subst 12166 12168 11478 12190 12191
refl 12163
law 12193
subst 12165 12157 11478 12192 12194
+ 1 12160
= 12161 12196
= 12159 1
* 1 153
* 5 151
= 12200 59
refl 12199
law 12202
subst 12201 153 4909 4925 12203
spec 5732 5 5734
subst 12198 12199 11474 12204 12205
refl 12158
law 12207
subst 12197 12156 11474 12206 12208
subst 12162 12163 12121 12195 12209
* 4904 25
+ 12159 5730
= 12211 12212
* 4906 8
* 4906 5
* 4906 1
+ 12215 12216
= 12214 12217
all 12218
spec 74 1048 1968
spec 12219 5 12220
spec 12213 4227 12221
subst 12155 12158 12121 12210 12222
refl 12152
law 12224
subst 12154 12146 12121 12223 12225
+ 1 12149
= 12150 12227
refl 12147
law 12229
subst 12228 11865 11855 11870 12230
subst 12151 12152 12122 12226 12231
* 11972 1
+ 59 5730
= 12233 12234
spec 79 1048 10945
spec 12235 11535 12236
subst 12120 12147 12122 12232 12237
subst 12120 12122 11977 12145 12238
refl 12117
law 12240
subst 12119 12111 11977 12239 12241
+ 1 12114
= 12115 12243
= 12113 1
* 51 4227
+ 238 12246
* 51 4897
+ 6519 12248
= 12249 1
+ 5 12246
+ 17 12248
= 12252 25
spec 56 4227 1968
refl 12251
law 12255
subst 12253 12246 4227 12254 12256
+ 1 12248
= 12249 12258
spec 56 5 1968
refl 12247
law 12261
subst 12259 238 5 12260 12262
subst 12250 12251 11535 12257 12263
* 51 25
+ 6519 55
= 12265 12266
* 51 8
+ 238 55
= 12268 12269
all 12270
spec 74 51 1968
spec 12271 5 12272
spec 12267 4227 12273
subst 12245 12247 11535 12264 12274
refl 12112
law 12276
subst 12244 12110 11535 12275 12277
subst 12116 12117 11978 12242 12278
* 11973 1
+ 55 12233
= 12280 12281
spec 11034 11969 11035
spec 12282 11535 12283
subst 11975 12112 11978 12279 12284
subst 11975 11978 11900 12109 12285
* 11970 522
* 11973 11470
= 12288 12280
refl 12287
law 12290
subst 12289 522 11535 11878 12291
* 1 11470
= 11471 12293
= 743 1
+ 11969 51
+ 11972 51
= 12297 1
+ 51 1048
+ 1 12299
+ 5 309
+ 51 8
= 12301 12302
spec 34 1 1968
spec 33 51 12304
spec 12303 1048 12305
+ 1048 51
+ 1 12307
+ 4904 51
+ 5 12309
= 12310 8
+ 4904 1
+ 1 4904
= 12312 12313
spec 15 1048 1968
spec 12314 51 12315
refl 12308
law 12317
subst 12311 12307 12299 12316 12318
+ 11972 1
+ 5 12312
= 12320 12321
spec 22 1048 10816
spec 12322 51 12323
subst 12298 12308 12300 12319 12324
subst 12298 12300 11970 12306 12325
s 11969
= 1 12297
+ 11969 0
s 12329
+ 11972 0
s 12331
= 12332 198
add0 11969
law 12334
refl 12330
law 12336
subst 12333 12329 11969 12335 12337
addS 11969 0
law 12339
subst 12298 12330 12327 12338 12340
refl 12296
law 12342
subst 12328 12296 12327 12341 12343
= 743 198
= 645 1
* 5796 1
* 5852 5
= 12348 1
+ 55 331
+ 238 2544
= 12351 1
+ 1 331
+ 5 2544
= 12354 8
refl 12353
law 12356
subst 12355 331 1048 5737 12357
+ 1 2544
= 12351 12359
refl 12350
law 12361
subst 12360 55 1 11405 12362
subst 12352 12353 11969 12358 12363
* 5852 1
+ 55 1418
= 12365 12366
spec 11034 117 11035
spec 12367 1 12368
subst 12349 12350 11969 12364 12369
= 645 64
refl 381
law 12372
subst 12371 376 5796 11848 12373
subst 12346 12347 11969 12370 12374
refl 521
law 12376
subst 12345 381 11969 12375 12377
subst 12295 12327 12296 12344 12378
subst 12295 12296 11970 12326 12379
refl 523
law 12381
subst 12294 521 11970 12380 12382
subst 11968 12287 11971 12292 12383
subst 11968 11971 11900 12286 12384
refl 524
law 12386
subst 11967 523 11900 12385 12387
subst 11473 11901 11484 11966 12388
subst 11473 11484 528 11896 12389
gen 12390
gen 12391
gen 12392
gen 12393
mp 533 11469 12394
intro 12395
imp 500 10237
all 12397
imp 12398 89
all 12399
imp 12400 89
imp 209 12401
all 12402
spec 12402 1 1968
spec 97 1 1968
mp 97 12404 12405
intro 12406
imp 380 10237
all 12408
imp 12409 89
all 12410
imp 12411 89
imp 456 12412
imp 12402 12413
all 12414
= 7 0
imp 12416 89
all 12417
imp 12418 89
imp 12419 511
all 12420
imp 12421 89
all 12422
imp 12423 89
imp 102 12424
ind 12402
* 6 117
s 12427
* 12428 1
* 258 0
s 12430
= 12429 12431
imp 12432 89
all 12433
imp 12434 89
imp 12419 12435
all 12436
spec 12422 0 1968
spec 186 1 1968
imp 102 191
imp 256 12440
= 742 17
imp 12442 89
all 12443
imp 12444 89
imp 113 6630
imp 12445 12446
all 12447
spec 130 198 1968
spec 12448 0 12449
spec 12441 1 12450
mp 12419 12451 1968
mp 102 12452 2556
mp 185 12439 12453
intro 12454
dne 12455
intro 12456
gen 12457
mp 12437 12438 12458
intro 12459
intro 12460
mp 12425 12426 12461
spec 9432 5 9433
mp 107 12463 9435
mp 456 12464 1968
mp 209 1968 12465
= 7 638
imp 12467 89
all 12468
imp 12469 89
* 8913 17
s 12471
= 10247 12472
imp 12473 89
all 12474
imp 12475 89
imp 12470 12476
all 12477
imp 12478 89
all 12479
imp 12480 89
* 461 5
= 12482 10443
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
all 12487
= 118 117
imp 12489 89
all 12490
imp 12491 89
* 591 5
= 12493 10454
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 10228 12500
imp 10382 12501
imp 8911 12502
imp 8908 12503
imp 8470 3229
imp 322 12505
all 12506
* 762 5
s 10479
= 12508 12509
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 456 12516
imp 9038 12517
imp 12507 12518
imp 8957 12519
all 12520
= 309 596
imp 12522 89
all 12523
imp 12524 89
imp 441 3285
imp 322 12526
all 12527
* 795 5
* 8191 1
s 12530
= 12529 12531
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 456 12538
imp 452 12539
imp 12528 12540
imp 12525 12541
all 12542
all 12543
spec 477 117 1968
spec 12544 17 12545
spec 12521 17 12546
spec 12504 5 12547
mp 437 12548 1968
mp 448 12549 1968
spec 97 17 1968
mp 12492 12550 12551
mp 817 12552 1968
= 7 640
imp 12554 89
all 12555
imp 12556 89
* 10584 17
s 12558
= 10616 12559
imp 12560 89
all 12561
imp 12562 89
imp 12557 12563
all 12564
imp 12565 89
all 12566
imp 12567 89
= 7 866
imp 12569 89
all 12570
imp 12571 89
* 9182 1
* 9213 17
s 12574
= 12573 12575
imp 12576 89
all 12577
imp 12578 89
imp 12572 12579
all 12580
imp 12581 89
all 12582
imp 12583 89
* 132 12559
+ 12585 17
* 10584 12586
s 12587
= 10616 12588
imp 12589 89
all 12590
imp 12591 89
imp 12557 12592
all 12593
* 17 10443
+ 12595 1
spec 12582 12596 1968
* 795 1
= 12598 5
imp 12599 89
all 12600
imp 12601 89
s 10693
* 10296 12603
* 117 12603
+ 12605 5
* 8913 12606
s 12607
= 1 12588
* 10584 1
s 12610
* 132 12611
+ 12612 1
* 10584 12613
s 12614
* 10586 12611
= 12615 12616
* 9213 1
s 12618
* 5 12619
+ 12620 1
* 9213 12621
s 12622
* 9213 5
s 12624
* 12625 12619
= 12623 12626
all 12627
spec 488 8913 1968
spec 12628 117 12629
spec 12617 5 12630
refl 12608
law 12632
subst 12609 12608 12604 12631 12633
imp 1882 89
* 10586 12559
= 10616 12636
imp 12637 89
all 12638
imp 12639 89
* 9213 272
s 12641
= 12598 12642
imp 12643 89
all 12644
imp 12645 89
* 12642 5
= 12598 12647
imp 12648 89
all 12649
imp 12650 89
imp 12646 12651
= 10536 17
imp 12653 89
all 12654
imp 12655 89
= 10536 69
imp 12657 89
all 12658
imp 12659 89
imp 12656 12660
all 12661
* 198 589
s 12663
spec 342 12664 1968
spec 12662 10296 12665
spec 12652 12603 12666
= 7 272
imp 12668 89
all 12669
imp 12670 89
= 12573 12642
imp 12672 89
all 12673
imp 12674 89
imp 10613 12675
spec 12676 1 1968
spec 214 132 10180
spec 345 1 1968
spec 344 132 12679
mp 12557 12680 1968
mp 3210 12678 12681
mp 12635 12682 1968
mp 12671 12677 12683
mp 10620 12667 12684
mp 12640 1968 12685
intro 12686
* 9213 117
s 12688
* 12642 12689
= 12573 12690
imp 12691 89
all 12692
imp 12693 89
subst 2374 1 132 1968 2376
* 866 767
s 12696
* 12697 1
= 12698 5
imp 12699 89
all 12700
imp 12701 89
* 12603 10296
= 1 12636
* 10586 1
* 1 10586
= 12705 12706
spec 66 10296 1968
spec 12707 12603 12708
refl 12604
law 12710
subst 12704 12604 12703 12709 12711
* 8161 1
= 12713 12559
imp 12714 89
all 12715
imp 12716 89
= 12698 12689
imp 12718 89
all 12719
imp 12720 89
* 12689 5
= 12698 12722
imp 12723 89
all 12724
imp 12725 89
imp 12721 12726
* 1286 800
s 12728
* 12729 1
= 12730 17
imp 12731 89
all 12732
imp 12733 89
= 12730 69
imp 12735 89
all 12736
imp 12737 89
imp 12734 12738
all 12739
spec 342 8132 1968
spec 12740 12603 12741
spec 12727 10296 12742
* 8132 17
= 12744 12603
spec 12715 17 1968
mp 12745 12746 1968
intro 12747
mp 12717 12743 12748
subst 12702 12703 12604 12712 12749
subst 12694 132 1 12695 12750
mp 12640 1968 12751
intro 12752
mp 12635 12687 12753
intro 12754
dne 12755
subst 12602 12604 12608 12634 12756
intro 12757
gen 12758
mp 12594 12597 12759
intro 12760
mp 12584 1968 12761
intro 12762
gen 12763
mp 12485 1968 12764
intro 12765
dne 12766
mp 12568 1968 12767
intro 12768
gen 12769
mp 12488 12553 12770
intro 12771
dne 12772
mp 12481 1968 12773
intro 12774
gen 12775
mp 12400 12466 12776
intro 12777
dne 12778
intro 12779
intro 12780
gen 12781
mp 12415 12462 12782
mp 12403 12407 12783
intro 12784
intro 12785
gen 12786
gen 12787
mp 520 12396 12788
intro 12789
s 153
* 17 12791
+ 12792 5
* 117 12793
s 12794
= 12795 1
* 17 17
* 5 12797
* 1 12798
+ 1369 4003
+ 12799 12800
+ 51 12801
s 426
* 12803 12791
= 1 12804
= 12804 1
+ 51 4003
+ 51 1369
* 12807 12808
+ 51 4227
+ 51 4909
* 12810 12811
= 12812 1
+ 12799 4003
+ 12808 12814
* 5 11477
+ 12816 4227
+ 12811 12817
= 12818 1
+ 1369 12814
+ 51 12820
+ 4909 12817
+ 51 12822
= 12823 309
+ 12816 1
+ 4909 12825
+ 4909 1
+ 12816 12827
= 12826 12828
+ 4889 8
+ 4889 1
+ 5 12831
= 12830 12832
all 12833
spec 34 1369 1968
spec 12834 12799 12835
spec 12829 4003 12836
refl 12821
law 12838
subst 12824 12820 12801 12837 12839
+ 12811 1
+ 51 12827
= 12841 12842
+ 11030 1
= 12844 12302
all 12845
spec 23 51 1968
spec 12846 1369 12847
spec 12843 12814 12848
subst 12819 12821 12802 12840 12849
* 51 12808
* 4003 12808
+ 12851 12852
* 51 12811
* 4227 12811
+ 12854 12855
= 12856 1
+ 12808 12852
+ 12811 12855
= 12859 12841
= 12855 1
+ 4003 12799
+ 4227 1
+ 1 4227
= 12863 12864
spec 15 4003 1968
spec 12865 12799 12866
* 4003 1369
+ 11778 12868
* 4227 51
* 4227 4909
+ 12870 12871
= 12872 1
+ 4003 12868
+ 4227 12871
= 12875 12863
= 12871 1
* 1 12797
* 5 12878
* 5 11476
* 17 12880
= 12881 1
* 64 12797
spec 11787 12797 11788
* 59 12797
* 69 11476
* 1 11476
= 12886 12887
= 70 1369
spec 66 5 1968
spec 12889 1 12890
refl 12885
law 12892
subst 12888 59 64 12891 12893
= 1 12886
spec 4917 1 4918
spec 84 12797 12896
subst 12895 12885 12879 12897 12893
subst 12882 12885 12883 12894 12898
subst 12882 12883 12799 12884 12899
* 17 1369
* 5 12901
* 117 4909
* 17 12903
= 12904 70
= 12903 1
* 1369 17
* 4909 1
* 5 331
= 12908 12909
spec 85 17 5733
spec 12910 17 12911
* 70 17
* 153 117
= 12914 1048
= 331 1048
spec 66 17 1968
spec 12916 1 12917
refl 12913
law 12919
subst 12915 70 1369 12918 12920
= 1 12914
spec 11717 1 11718
spec 4916 17 12923
subst 12922 12913 12901 12924 12920
subst 12906 12913 12907 12921 12925
subst 12906 12907 12878 12912 12926
refl 12902
law 12928
subst 12905 12901 12878 12927 12929
* 17 331
= 11805 12931
spec 4917 17 4918
spec 12932 1369 12933
subst 12877 12902 12879 12930 12934
subst 12877 12879 12799 12900 12935
refl 12874
law 12937
subst 12876 12868 12799 12936 12938
+ 1 12871
= 12872 12940
spec 53 4003 1968
refl 12869
law 12943
subst 12941 11778 4003 12942 12944
subst 12873 12874 12862 12939 12945
* 4227 309
+ 12870 11805
= 12947 12948
* 4897 8
+ 4900 11714
= 12950 12951
all 12952
spec 74 4003 1968
spec 12953 51 12954
spec 12949 1369 12955
subst 12861 12869 12862 12946 12956
subst 12861 12862 12814 12867 12957
refl 12858
law 12959
subst 12860 12852 12814 12958 12960
+ 1 12855
= 12856 12962
= 12854 1
* 51 51
* 51 1369
+ 12965 12966
* 51 4909
+ 12965 12968
= 12969 1
+ 51 12966
+ 51 12968
= 12972 309
spec 56 1369 1968
refl 12971
law 12975
subst 12973 12966 1369 12974 12976
+ 1 12968
= 12969 12978
spec 56 51 1968
refl 12967
law 12981
subst 12979 12965 51 12980 12982
subst 12970 12971 12808 12977 12983
* 51 309
+ 12965 55
= 12985 12986
spec 12271 51 12272
spec 12987 1369 12988
subst 12964 12967 12808 12984 12989
refl 12853
law 12991
subst 12963 12851 12808 12990 12992
subst 12857 12858 12815 12961 12993
* 12810 1
+ 55 11805
= 12995 12996
spec 11034 4003 11035
spec 12997 12808 12998
subst 12813 12853 12815 12994 12999
subst 12813 12815 12802 12850 13000
* 12807 479
* 12810 12791
= 13003 12995
= 12791 1
+ 1369 51
+ 1 4909
= 12827 13007
spec 15 1369 1968
spec 13008 51 13009
s 1369
+ 4909 51
= 1 13012
= 13012 1
+ 1369 0
s 13015
+ 4909 0
s 13017
= 13018 198
add0 1369
law 13020
refl 13016
law 13022
subst 13019 13015 1369 13021 13023
addS 1369 0
law 13025
subst 13014 13016 13011 13024 13026
refl 13006
law 13028
subst 13013 13006 13011 13027 13029
= 12791 198
refl 479
law 13032
subst 13031 70 1369 12918 13033
subst 13005 13011 13006 13030 13034
subst 13005 13006 12808 13010 13035
refl 13002
law 13037
subst 13004 479 12808 13036 13038
* 1 12791
= 12804 13040
= 12803 1
+ 4003 51
spec 12865 51 12866
s 4003
+ 4227 51
= 1 13046
= 13046 1
+ 4003 0
s 13049
+ 4227 0
s 13051
= 13052 198
add0 4003
law 13054
refl 13050
law 13056
subst 13053 13049 4003 13055 13057
addS 4003 0
law 13059
subst 13048 13050 13045 13058 13060
refl 13043
law 13062
subst 13047 13043 13045 13061 13063
= 12803 198
spec 12916 5 12917
refl 484
law 13067
subst 13065 69 4003 13066 13068
subst 13042 13045 13043 13064 13069
subst 13042 13043 12807 13044 13070
refl 485
law 13072
subst 13041 484 12807 13071 13073
subst 12806 13002 12809 13039 13074
subst 12806 12809 12802 13001 13075
subst 12805 485 12802 13076 13073
+ 12801 51
+ 4909 4227
+ 12816 13079
+ 13080 51
= 13081 1
+ 51 12800
+ 12799 13083
+ 12816 309
+ 51 12825
= 13085 13086
* 17 11498
+ 13088 8
+ 13088 1
+ 5 13090
= 13089 13091
all 13092
spec 34 12799 1968
spec 13093 51 13094
spec 13087 12800 13095
+ 12800 51
+ 12799 13097
+ 13079 51
+ 12816 13099
= 13100 12825
= 13099 1
+ 1369 12807
+ 4909 309
= 13104 12842
spec 12834 51 12835
spec 13105 4003 13106
+ 1369 13043
+ 4909 13046
= 13109 12827
refl 13108
law 13111
subst 13110 13043 12807 13044 13112
+ 13079 1
+ 4909 12863
= 13114 13115
+ 4889 5
+ 13117 1
= 13118 12830
all 13119
spec 23 1369 1968
spec 13120 4003 13121
spec 13116 51 13122
subst 13102 13108 13103 13113 13123
subst 13102 13103 13083 13107 13124
refl 13098
law 13126
subst 13101 13097 13083 13125 13127
+ 13080 1
+ 12816 13114
= 13129 13130
+ 13088 5
+ 13132 1
= 13133 13089
all 13134
spec 23 12799 1968
spec 13135 12800 13136
spec 13131 51 13137
subst 13082 13098 13084 13128 13138
subst 13082 13084 12802 13096 13139
s 12801
= 1 13081
+ 12801 0
s 13143
+ 13080 0
s 13145
= 13146 198
add0 12801
law 13148
refl 13144
law 13150
subst 13147 13143 12801 13149 13151
addS 12801 0
law 13153
subst 13082 13144 13141 13152 13154
refl 13078
law 13156
subst 13142 13078 13141 13155 13157
= 12795 198
= 12794 1
* 1 4003
+ 13161 5
+ 1 13162
* 17 13163
* 5 4227
+ 13165 17
+ 5 13166
* 117 13167
= 13168 1
* 17 13162
+ 70 13170
* 117 13166
+ 153 13172
= 13173 1
+ 1369 13170
+ 4909 13172
= 13176 12827
= 13172 1
* 17 13161
+ 13179 69
* 117 13165
+ 13181 426
= 13182 1
+ 12799 69
+ 12816 426
= 13185 12825
refl 13184
law 13187
subst 13186 69 4003 13066 13188
+ 1 426
= 13182 13190
= 13181 1
* 17 4003
* 1 13193
* 5 12167
= 13195 59
= 12167 1
* 4003 17
spec 12932 17 12933
* 69 17
= 12173 1048
refl 13200
law 13202
subst 13201 69 4003 13066 13203
= 1 12173
* 117 70
= 1225 13206
spec 11717 5 11718
spec 13207 17 13208
subst 13205 13200 13193 13209 13203
subst 13197 13200 13198 13204 13210
subst 13197 13198 12798 13199 13211
refl 13194
law 13213
subst 13196 13193 12798 13212 13214
* 1369 4003
spec 12910 4003 12911
* 70 4003
* 153 4227
= 13219 11475
refl 13218
law 13221
subst 13220 70 1369 12918 13222
= 1 13219
spec 4916 4003 12923
subst 13224 13218 13179 13225 13222
subst 13192 13218 13216 13223 13226
subst 13192 13216 13194 13217 13227
subst 13192 13194 12799 13215 13228
refl 13180
law 13230
subst 13191 13179 12799 13229 13231
subst 13183 13184 12814 13189 13232
+ 13165 1
* 117 13234
+ 13181 331
= 13235 13236
spec 11687 13161 11688
spec 13237 5 13238
subst 13178 13180 12814 13233 13239
refl 13175
law 13241
subst 13177 13170 12814 13240 13242
+ 1 13172
= 13173 13244
refl 13171
law 13246
subst 13245 70 1369 12918 13247
subst 13174 13175 12820 13243 13248
spec 11687 1 11688
spec 10883 13162 13250
subst 13169 13171 12820 13249 13251
subst 13169 12820 12801 12837 13252
= 12794 331
= 12793 1
+ 13162 1
+ 13166 5
= 13257 1
+ 13161 13
+ 13165 8
+ 5 13234
= 13260 13261
* 17 4897
+ 13263 8
+ 13263 1
+ 5 13265
= 13264 13266
all 13267
spec 34 13161 1968
spec 13268 1 13269
spec 13262 5 13270
+ 13161 8
+ 13165 18
= 13273 13234
refl 13272
law 13275
subst 13274 8 13 11072 13276
+ 13166 1
+ 13165 25
= 13278 13279
+ 13263 5
+ 13281 1
= 13282 13264
all 13283
spec 23 13161 1968
spec 13284 5 13285
spec 13280 1 13286
subst 13258 13272 13259 13277 13287
subst 13258 13259 13163 13271 13288
= 12793 13
= 12792 1
* 5 12808
* 17 12811
= 13293 1
+ 5 13161
spec 10206 13161 10207
* 5 1369
+ 10867 13297
* 17 4909
+ 10870 13299
= 13300 1
+ 5 13297
+ 17 13299
= 13303 25
= 13299 1
* 64 17
spec 11787 17 11788
* 59 17
* 69 117
= 13309 1048
refl 13308
law 13311
subst 13310 59 64 12891 13312
= 1 13309
spec 84 17 12896
subst 13314 13308 13297 13315 13312
subst 13305 13308 13306 13313 13316
subst 13305 13306 13161 13307 13317
refl 13302
law 13319
subst 13304 13297 13161 13318 13320
+ 1 13299
= 13300 13322
refl 13298
law 13324
subst 13323 10867 5 5544 13325
subst 13301 13302 13295 13321 13326
spec 10899 1369 10900
subst 13294 13298 13295 13327 13328
subst 13294 13295 13162 13296 13329
= 12792 70
refl 480
law 13332
subst 13331 479 12808 13036 13333
subst 13291 13292 13162 13330 13334
refl 481
law 13336
subst 13290 480 13162 13335 13337
subst 13255 13256 13163 13289 13338
refl 482
law 13340
subst 13254 481 13163 13339 13341
subst 13160 13164 12801 13253 13342
refl 483
law 13344
subst 13159 482 12801 13343 13345
subst 12796 13141 13078 13158 13346
subst 12796 13078 12802 13140 13347
subst 12796 12802 485 13077 13348
gen 13349
gen 13350
gen 13351
mp 489 12790 13352
intro 13353
* 7508 5
* 8132 1
s 13356
= 13355 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
= 58 272
imp 13365 89
all 13366
spec 8910 198 1968
spec 313 1 1968
mp 313 13368 13369
= 118 132
imp 13371 89
all 13372
imp 13373 89
imp 712 191
imp 8761 13375
spec 12448 17 12449
spec 13376 117 13377
+ 198 5
= 13379 17
spec 498 5 1968
+ 6 17
= 13382 1
+ 51 13
+ 173 5
= 1 13385
= 13385 1
+ 5794 5
= 13388 1
+ 51 18
= 13390 309
refl 12302
law 13392
subst 13391 8 13 11072 13393
+ 5794 1
+ 51 25
= 13395 13396
spec 12846 5 12847
spec 13397 1 13398
subst 13389 12302 13384 13394 13399
= 13385 13
= 173 1
+ 5 51
spec 10206 51 10207
= 1 5822
= 5822 1
+ 5 0
s 13407
= 5830 198
add0 5
law 13410
refl 13408
law 13412
subst 13409 13407 5 13411 13413
addS 5 0
law 13415
subst 13406 13408 6 13414 13416
refl 13403
law 13418
subst 13405 13403 6 13417 13419
subst 13402 13403 11030 13404 13420
refl 7
law 13422
subst 13401 6 11030 13421 13423
subst 13387 12844 13384 13400 13424
subst 13386 7 13384 13425 13423
+ 309 5
spec 12846 1 12847
spec 12845 5 13428
= 13382 42
= 6 1
+ 1 51
spec 15 1 1968
spec 14 51 13433
= 1 13403
= 13403 1
+ 1 0
s 13437
= 13408 198
add0 1
law 13440
refl 13438
law 13442
subst 13439 13437 1 13441 13443
addS 1 0
law 13445
subst 13436 13438 198 13444 13446
refl 13432
law 13448
subst 13435 13432 198 13447 13449
subst 13431 13432 309 13434 13450
refl 13379
law 13452
subst 13430 198 309 13451 13453
subst 13383 13427 13384 13429 13454
subst 13383 13384 7 13426 13455
subst 13383 7 17 1968 13456
mp 13380 13381 13457
intro 13458
mp 500 13378 13459
mp 13374 13460 1968
mp 10228 13370 13461
* 9060 5
s 12713
= 13463 13464
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
* 7508 1
* 7507 7507
* 7507 13473
s 13474
= 13472 13475
imp 13476 89
all 13477
= 309 7507
imp 13479 89
all 13480
imp 13481 89
spec 424 457 1968
= 309 645
imp 13484 89
all 13485
imp 13486 89
imp 322 13487
imp 10390 13488
spec 329 173 1968
spec 13489 272 13490
mp 10386 13491 10421
mp 8957 13492 1968
mp 13482 13483 13493
* 640 767
s 13495
* 13496 5
s 12698
= 13497 13498
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
* 638 17
* 638 9059
* 13506 13507
+ 13508 5
* 9060 13509
= 13510 13464
imp 13511 89
all 13512
imp 13513 89
* 376 7507
* 5126 13515
+ 13516 1
spec 13503 13517 1968
* 7508 13517
* 8132 13516
s 13520
= 13519 13521
spec 13512 13516 1968
= 13510 1
* 7508 13516
+ 13525 13472
* 9060 13508
+ 13527 13463
= 13528 1
+ 13525 13475
* 9059 9059
* 9059 13531
s 13532
+ 13527 13533
= 13534 1
* 590 13516
s 13536
+ 13525 13537
* 8070 13508
s 13539
+ 13527 13540
= 13541 1
+ 7508 590
* 13543 13516
s 13544
+ 9060 8070
* 13546 13508
s 13547
* 1 13508
s 13549
= 13548 13550
= 1 8161
= 8161 1
+ 376 173
* 13554 589
s 13555
+ 638 376
* 13557 596
s 13558
= 13559 1
+ 7507 590
s 13561
= 1 13546
+ 9060 1
+ 9059 1
s 13565
= 13564 13566
spec 11 7507 1968
spec 13567 590 13568
refl 13543
law 13570
subst 13563 13543 13562 13569 13571
= 13559 198
* 13557 1
+ 648 381
= 13574 13575
+ 640 5
* 13577 1
+ 9660 59
= 13578 13579
all 13580
spec 80 376 1968
spec 13581 173 13582
spec 13576 589 13583
refl 13556
law 13585
subst 13573 13555 13561 13584 13586
subst 13560 13562 13543 13572 13587
s 5626
= 8161 13589
+ 376 17
s 13591
= 1 13557
addS 376 17
law 13594
refl 13554
law 13596
subst 13593 13554 13592 13595 13597
= 640 198
+ 638 117
= 1 13600
refl 13591
law 13602
subst 13601 13591 132 1968 13603
refl 638
law 13605
subst 13599 132 13591 13604 13606
subst 11041 13592 13554 13598 13607
refl 8132
law 13609
subst 13590 638 13554 13608 13610
subst 13553 13556 13543 13588 13611
subst 13552 8132 13543 13612 13610
refl 13545
law 13614
subst 13551 13543 8132 13613 13615
+ 13525 13536
s 13617
+ 13527 13539
s 13619
= 13620 198
= 1 13547
* 13546 1
* 9060 1
* 8070 1
+ 13624 13625
= 13623 13626
+ 13496 5
* 13628 1
* 13496 1
+ 13630 59
= 13629 13631
all 13632
spec 80 7508 1968
spec 13633 590 13634
spec 13627 13516 13635
refl 13544
law 13637
subst 13622 13544 13617 13636 13638
refl 13618
law 13640
subst 13621 13617 13544 13639 13641
addS 13525 13536
law 13643
subst 13542 13618 13545 13642 13644
subst 13542 13545 13521 13616 13645
+ 13527 198
= 13534 13647
= 1 13539
= 13539 1
* 173 5126
* 589 13515
* 13651 13652
* 596 13507
* 1 13654
= 13655 13532
* 376 13506
= 1 13657
= 13657 1
* 173 5
* 376 13660
* 376 17
* 638 13662
= 13663 648
refl 13661
law 13665
subst 13664 13660 589 1968 13666
+ 13165 4909
+ 4003 13668
+ 5 13669
= 1 13663
= 13663 1
+ 5 4003
* 5796 13673
* 5852 11479
= 13675 1
+ 13673 13668
+ 11479 1
+ 17 12863
= 13678 13679
spec 10774 4003 10775
spec 13680 13668 13681
* 51 13673
* 117 13673
+ 13683 13684
* 51 11479
* 132 11479
+ 13686 13687
= 13688 1
+ 13673 13684
+ 11479 13687
= 13691 13678
= 13687 1
+ 4909 13165
+ 1 4889
= 12831 13695
spec 15 4909 1968
spec 13696 13165 13697
* 117 4003
+ 153 13699
* 132 4227
+ 151 13701
= 13702 1
+ 4909 13699
+ 4889 13701
= 13705 12831
= 13701 1
* 5 426
* 17 4887
= 13709 70
refl 13708
law 13711
subst 13710 426 4227 11874 13712
* 4909 17
spec 4913 17 4919
* 153 17
* 151 117
= 13717 1048
refl 13716
law 13719
subst 13718 153 4909 4925 13720
= 1 13717
spec 4931 17 4938
subst 13722 13716 13699 13723 13720
subst 13707 13716 13714 13721 13724
subst 13707 13714 13708 13715 13725
subst 13707 13708 13165 13713 13726
refl 13704
law 13728
subst 13706 13699 13165 13727 13729
+ 1 13701
= 13702 13731
refl 13700
law 13733
subst 13732 153 4909 4925 13734
subst 13703 13704 13694 13730 13735
* 132 25
+ 151 1418
= 13737 13738
* 272 8
+ 4932 1273
= 13740 13741
all 13742
spec 74 117 1968
spec 13743 5 13744
spec 13739 4003 13745
subst 13693 13700 13694 13736 13746
subst 13693 13694 13668 13698 13747
refl 13690
law 13749
subst 13692 13684 13668 13748 13750
+ 1 13687
= 13688 13752
= 13686 1
* 51 4003
+ 238 13755
+ 6519 12246
= 13757 1
+ 5 13755
+ 17 12246
= 13760 25
spec 56 4003 1968
refl 13759
law 13763
subst 13761 13755 4003 13762 13764
+ 1 12246
= 13757 13766
refl 13756
law 13768
subst 13767 238 5 12260 13769
subst 13758 13759 13673 13765 13770
spec 12267 4003 12273
subst 13754 13756 13673 13771 13772
refl 13685
law 13774
subst 13753 13683 13673 13773 13775
subst 13689 13690 13677 13751 13776
spec 12367 13673 12368
subst 13676 13685 13677 13777 13778
subst 13676 13677 13670 13682 13779
* 5796 13660
* 5852 13662
= 13782 12365
= 13662 1
* 5794 5
* 5796 17
= 13786 1
+ 238 69
+ 6519 426
= 13789 1
+ 5 69
+ 17 426
= 13792 25
refl 13791
law 13794
subst 13793 69 4003 13066 13795
= 13789 13190
refl 13788
law 13798
subst 13797 238 5 12260 13799
subst 13790 13791 13673 13796 13800
= 12347 12350
spec 11034 17 11035
spec 13802 5 13803
subst 13787 13788 13673 13801 13804
= 13662 1369
refl 13660
law 13807
subst 13806 173 5794 5842 13808
subst 13784 13785 13673 13805 13809
refl 13781
law 13811
subst 13783 13660 13673 13810 13812
* 1 13662
= 13663 13814
subst 13815 376 5796 11848 13666
subst 13672 13781 13674 13813 13816
subst 13672 13674 13670 13780 13817
subst 13671 13661 13670 13818 13666
+ 5 4909
* 5794 13820
+ 17 4889
* 5796 13822
= 13823 1
+ 4003 13165
+ 13820 13825
+ 4227 13263
+ 13822 13827
= 13828 1
+ 4909 13825
+ 5 13830
+ 4889 13827
+ 17 13832
= 13833 25
= 13832 1
+ 4003 13694
+ 4889 13263
+ 4227 13837
= 13838 12863
refl 13836
law 13840
subst 13839 13694 13668 13698 13841
+ 4889 12863
+ 4227 12831
= 13843 13844
+ 874 8
+ 874 1
+ 5 13847
= 13846 13848
all 13849
spec 34 4909 1968
spec 13850 4003 13851
spec 13845 13165 13852
subst 13835 13836 13669 13842 13853
refl 13831
law 13855
subst 13834 13830 13669 13854 13856
+ 13822 1
+ 17 12831
= 13858 13859
spec 10774 4909 10775
spec 13860 13825 13861
subst 13829 13831 13670 13857 13862
* 51 13820
* 17 13820
+ 13864 13865
* 51 13822
* 117 13822
+ 13867 13868
= 13869 1
+ 13820 13865
+ 13822 13868
= 13872 13858
= 13868 1
+ 69 13299
* 117 4889
+ 426 13876
= 13877 1
+ 4003 13299
+ 4227 13876
= 13880 12863
= 13876 1
* 4003 117
spec 12932 117 12933
* 426 132
= 13885 2665
refl 13309
law 13887
subst 13886 69 4003 13066 13888
= 1 13885
spec 13207 117 13208
subst 13890 13309 13299 13891 13888
subst 13882 13309 13883 13889 13892
subst 13882 13883 13165 13884 13893
refl 13879
law 13895
subst 13881 13299 13165 13894 13896
+ 1 13876
= 13877 13898
refl 13875
law 13900
subst 13899 69 4003 13066 13901
subst 13878 13879 13825 13897 13902
* 117 25
+ 426 331
= 13904 13905
spec 11687 5 11688
spec 13906 4909 13907
subst 13874 13875 13825 13903 13908
refl 13871
law 13910
subst 13873 13865 13825 13909 13911
+ 1 13868
= 13869 13913
= 13867 1
+ 238 12968
* 51 4889
+ 6519 13917
= 13918 1
+ 5 12968
+ 17 13917
= 13921 25
spec 56 4909 1968
refl 13920
law 13924
subst 13922 12968 4909 13923 13925
+ 1 13917
= 13918 13927
refl 13916
law 13929
subst 13928 238 5 12260 13930
subst 13919 13920 13820 13926 13931
spec 12267 4909 12273
subst 13915 13916 13820 13932 13933
refl 13866
law 13935
subst 13914 13864 13820 13934 13936
subst 13870 13871 13826 13912 13937
spec 13802 13820 13803
subst 13824 13866 13826 13938 13939
subst 13824 13826 13670 13863 13940
* 5794 5126
* 5796 13506
= 13943 12347
= 13506 1
* 5796 5
* 5852 17
= 13947 1
+ 238 153
+ 6519 151
= 13950 1
+ 5 153
+ 17 151
= 13953 25
refl 13952
law 13955
subst 13954 153 4909 4925 13956
+ 1 151
= 13950 13958
refl 13949
law 13960
subst 13959 238 5 12260 13961
subst 13951 13952 13820 13957 13962
spec 12367 5 12368
subst 13948 13949 13820 13963 13964
= 13506 1369
refl 5126
law 13967
subst 13966 376 5796 11848 13968
subst 13945 13946 13820 13965 13969
refl 13942
law 13971
subst 13944 5126 13820 13970 13972
* 1 13506
= 13657 13974
refl 13651
law 13976
subst 13975 173 5794 5842 13977
subst 13659 13942 13821 13973 13978
subst 13659 13821 13670 13941 13979
subst 13659 13670 13661 13819 13980
subst 13659 13661 7507 13667 13981
subst 13658 13651 7507 13982 13977
* 9059 1
= 13984 13532
= 1 13654
= 13654 1
* 589 376
* 13988 7507
* 596 638
* 13990 9059
* 1 9059
= 13991 13992
= 1862 5626
spec 66 589 1968
spec 13994 376 13995
refl 13989
law 13997
subst 13993 13988 7507 13996 13998
= 1 13991
* 13990 1
* 596 648
= 14001 14002
* 767 5
* 14004 1
* 767 59
= 14005 14006
all 14007
spec 86 589 1968
spec 14008 376 14009
spec 14003 7507 14010
subst 14000 13989 13652 14011 13998
subst 13987 13989 13473 13999 14012
refl 13652
law 14014
subst 13986 13652 13473 14013 14015
refl 13474
law 14017
subst 13985 13473 13652 14016 14018
subst 13656 7507 13651 13983 14019
* 13506 1
* 8070 14021
* 13657 1862
= 14022 14023
* 8116 59
* 645 1943
= 14025 14026
all 14027
* 6433 59
* 1021 70
= 14029 14030
all 14031
all 14032
spec 432 173 1968
spec 14033 589 14034
spec 14028 5126 14035
spec 14024 13515 14036
subst 13650 13653 13474 14020 14037
refl 13536
law 14039
subst 13649 13536 13474 14038 14040
refl 13530
law 14042
subst 13648 13474 13536 14041 14043
subst 13535 13538 13521 13646 14044
+ 13527 1
= 13528 14046
refl 13526
law 14048
subst 14047 13472 13475 1968 14049
subst 13529 13530 13521 14045 14050
+ 13508 1
* 9060 14052
+ 13527 13624
= 14053 14054
* 13496 8
+ 13497 13630
= 14056 14057
all 14058
spec 74 7508 1968
spec 14059 13516 14060
spec 14055 1 14061
subst 13524 13526 13521 14051 14062
mp 13522 13523 14063
intro 14064
mp 13514 13518 14065
intro 14066
mp 13505 1968 14067
intro 14068
gen 14069
mp 13478 13494 14070
intro 14071
dne 14072
mp 13471 1968 14073
intro 14074
gen 14075
mp 13367 13462 14076
intro 14077
dne 14078
mp 13364 1968 14079
intro 14080
gen 14081
mp 455 1968 14082
intro 14083
dne 14084
intro 14085
intro 14086
intro 14087
intro 14088
gen 14089
gen 14090
gen 14091
gen 14092
mp 478 13354 14093
intro 14094
* 4887 69
= 14096 1
* 117 83
* 117 69
* 132 14099
= 14100 1
* 117 11786
* 151 153
= 1 14103
spec 4931 70 4938
refl 428
law 14106
subst 14104 428 14102 14105 14107
= 14100 1418
= 14099 1
* 17 153
= 1 14111
= 14111 1
= 14111 70
refl 11786
law 14115
subst 14114 70 1369 12918 14116
subst 14113 13297 13161 13318 14117
subst 14112 11786 13161 14118 14116
* 17 64
= 13699 1
* 1 69
= 13708 59
refl 14122
law 14124
subst 14123 69 4003 13066 14125
* 1369 5
spec 12910 5 12911
* 70 5
= 13716 1369
refl 14129
law 14131
subst 14130 70 1369 12918 14132
= 1 13716
spec 4916 5 12923
subst 14134 14129 14120 14135 14132
subst 14121 14129 14127 14133 14136
subst 14121 14127 14122 14128 14137
subst 14121 14122 13161 14126 14138
= 14099 331
refl 83
law 14141
subst 14140 59 64 12891 14142
subst 14110 14120 13161 14139 14143
subst 14110 13161 11786 14119 14144
refl 14098
law 14146
subst 14109 83 11786 14145 14147
subst 14101 14102 428 14108 14148
spec 12182 59 12183
subst 14097 14098 428 14149 14150
gen 14151
gen 14152
gen 14153
gen 14154
mp 433 14095 14155
intro 14156
spec 415 1 1968
mp 322 14158 1968
* 173 1
* 17 12797
s 14161
= 14160 14162
imp 14163 89
all 14164
imp 14165 89
s 59
* 6 14167
= 14168 419
spec 14164 14167 1968
s 64
* 198 14171
* 1 1
* 1 14173
s 14174
= 14172 14175
subst 1612 5 198 1968 2457
* 6 5
s 14178
* 7749 14179
= 14180 1
+ 14173 14174
+ 14173 14182
+ 14173 14183
+ 1 14184
+ 1 14185
+ 1 14186
+ 51 14187
+ 51 14188
* 198 198
* 198 14190
s 14191
* 6 6
* 6 14193
s 14194
= 1 14195
= 14195 1
+ 14188 51
+ 417 418
+ 417 14199
+ 417 14200
+ 5 14201
+ 5 14202
+ 5 14203
+ 51 14204
+ 14205 51
= 14206 1
+ 14187 51
+ 51 14208
+ 14204 51
+ 51 14210
= 14211 309
= 14210 1
+ 51 14186
+ 1 14214
spec 12303 14186 12305
+ 14186 51
+ 1 14217
+ 14203 51
+ 5 14219
= 14220 8
= 14219 1
+ 51 14185
+ 1 14223
spec 12303 14185 12305
+ 14185 51
+ 1 14226
+ 14202 51
+ 5 14228
= 14229 8
= 14228 1
+ 51 14184
+ 1 14232
spec 12303 14184 12305
+ 14184 51
+ 1 14235
+ 14201 51
+ 5 14237
= 14238 8
= 14237 1
+ 51 14183
+ 14173 14241
+ 417 309
+ 417 1
+ 51 14244
= 14243 14245
+ 12797 8
+ 12797 1
+ 5 14248
= 14247 14249
all 14250
spec 34 14173 1968
spec 14251 51 14252
spec 14246 14183 14253
+ 14183 51
+ 14173 14255
+ 14200 51
+ 417 14257
= 14258 14244
= 14257 1
+ 51 14182
+ 14173 14261
spec 14246 14182 14253
+ 14182 51
+ 14173 14264
+ 14199 51
+ 417 14266
= 14267 14244
= 14266 1
+ 51 14174
+ 14173 14270
spec 14246 14174 14253
+ 14174 51
+ 14173 14273
+ 418 51
+ 417 14275
= 14276 14244
+ 418 1
+ 1 418
= 14278 14279
spec 15 14174 1968
spec 14280 51 14281
refl 14274
law 14283
subst 14277 14273 14270 14282 14284
+ 14199 1
+ 417 14278
= 14286 14287
+ 12797 5
+ 14289 1
= 14290 14247
all 14291
spec 23 14173 1968
spec 14292 14174 14293
spec 14288 51 14294
subst 14269 14274 14271 14285 14295
subst 14269 14271 14261 14272 14296
refl 14265
law 14298
subst 14268 14264 14261 14297 14299
+ 14200 1
+ 417 14286
= 14301 14302
spec 14292 14182 14293
spec 14303 51 14304
subst 14260 14265 14262 14300 14305
subst 14260 14262 14241 14263 14306
refl 14256
law 14308
subst 14259 14255 14241 14307 14309
+ 14201 1
+ 417 14301
= 14311 14312
spec 14292 14183 14293
spec 14313 51 14314
subst 14240 14256 14242 14310 14315
subst 14240 14242 14232 14254 14316
refl 14236
law 14318
subst 14239 14235 14232 14317 14319
+ 14202 1
+ 5 14311
= 14321 14322
spec 22 14184 10816
spec 14323 51 14324
subst 14231 14236 14233 14320 14325
subst 14231 14233 14223 14234 14326
refl 14227
law 14328
subst 14230 14226 14223 14327 14329
+ 14203 1
+ 5 14321
= 14331 14332
spec 22 14185 10816
spec 14333 51 14334
subst 14222 14227 14224 14330 14335
subst 14222 14224 14214 14225 14336
refl 14218
law 14338
subst 14221 14217 14214 14337 14339
+ 14204 1
+ 5 14331
= 14341 14342
spec 22 14186 10816
spec 14343 51 14344
subst 14213 14218 14215 14340 14345
subst 14213 14215 14188 14216 14346
refl 14209
law 14348
subst 14212 14208 14188 14347 14349
+ 14205 1
+ 51 14341
= 14351 14352
spec 12846 14187 12847
spec 14353 51 14354
subst 14207 14209 14189 14350 14355
s 14188
= 1 14206
+ 14188 0
s 14359
+ 14205 0
s 14361
= 14362 198
add0 14188
law 14364
refl 14360
law 14366
subst 14363 14359 14188 14365 14367
addS 14188 0
law 14369
subst 14207 14360 14357 14368 14370
refl 14198
law 14372
subst 14358 14198 14357 14371 14373
= 14195 198
= 14194 1
+ 1 14173
+ 1 14377
+ 51 14378
* 309 14379
+ 5 417
+ 5 14381
+ 51 14382
* 11030 14383
= 14384 1
+ 1 14183
+ 14379 14386
+ 5 14200
+ 14383 14388
= 14389 1
+ 14378 14386
+ 51 14391
+ 14382 14388
+ 51 14393
= 14394 309
= 14393 1
+ 14377 14386
+ 1 14397
+ 14381 14388
+ 5 14399
= 14400 8
= 14399 1
+ 14173 14386
+ 1 14403
+ 417 14388
+ 5 14405
= 14406 8
+ 417 8
+ 5 14244
= 14408 14409
spec 14251 1 14252
spec 14410 14183 14411
refl 14404
law 14413
subst 14407 14403 14185 14412 14414
+ 14381 1
= 14416 14409
spec 22 14173 10816
spec 14417 14386 14418
subst 14402 14404 14186 14415 14419
refl 14398
law 14421
subst 14401 14397 14186 14420 14422
+ 14382 1
+ 5 14416
= 14424 14425
spec 22 14377 10816
spec 14426 14386 14427
subst 14396 14398 14187 14423 14428
refl 14392
law 14430
subst 14395 14391 14187 14429 14431
+ 14383 1
+ 51 14424
= 14433 14434
spec 12846 14378 12847
spec 14435 14386 14436
subst 14390 14392 14188 14432 14437
* 51 14379
* 1 14379
+ 14439 14440
* 51 14383
* 5 14383
+ 14442 14443
= 14444 1
+ 14379 14440
+ 14383 14443
= 14447 14433
= 14443 1
* 1 14378
+ 52 14450
* 5 14382
+ 10867 14452
= 14453 1
+ 1 14450
+ 5 14452
= 14456 8
= 14452 1
* 1 14377
+ 14173 14459
* 5 14381
+ 417 14461
= 14462 14244
* 5 8
+ 417 59
= 14464 14465
spec 73 1 10920
spec 14466 14173 14467
refl 14460
law 14469
subst 14463 14459 14182 14468 14470
spec 14466 14377 14467
subst 14458 14460 14183 14471 14472
refl 14455
law 14474
subst 14457 14450 14183 14473 14475
+ 1 14452
= 14453 14477
refl 14451
law 14479
subst 14478 52 1 2390 14480
subst 14454 14455 14386 14476 14481
spec 10934 14378 10935
subst 14449 14451 14386 14482 14483
refl 14446
law 14485
subst 14448 14440 14386 14484 14486
+ 1 14443
= 14444 14488
= 14442 1
* 51 14378
+ 12965 14491
* 51 14382
+ 12965 14493
= 14494 1
+ 51 14491
+ 51 14493
= 14497 309
= 14493 1
* 51 14377
+ 55 14500
* 51 14381
+ 238 14502
= 14503 1
+ 1 14500
+ 5 14502
= 14506 8
= 14502 1
* 51 14173
+ 55 14509
* 51 417
+ 238 14511
= 14512 1
+ 1 14509
+ 5 14511
= 14515 8
spec 56 14173 1968
refl 14514
law 14518
subst 14516 14509 14173 14517 14519
+ 1 14511
= 14512 14521
refl 14510
law 14523
subst 14522 55 1 11405 14524
subst 14513 14514 14377 14520 14525
spec 12271 1 12272
spec 12270 14173 14527
subst 14508 14510 14377 14526 14528
refl 14505
law 14530
subst 14507 14500 14377 14529 14531
+ 1 14502
= 14503 14533
refl 14501
law 14535
subst 14534 55 1 11405 14536
subst 14504 14505 14378 14532 14537
spec 12270 14377 14527
subst 14499 14501 14378 14538 14539
refl 14496
law 14541
subst 14498 14491 14378 14540 14542
+ 1 14493
= 14494 14544
refl 14492
law 14546
subst 14545 12965 51 12980 14547
subst 14495 14496 14379 14543 14548
spec 12987 14378 12988
subst 14490 14492 14379 14549 14550
refl 14441
law 14552
subst 14489 14439 14379 14551 14553
subst 14445 14446 14387 14487 14554
spec 11034 1 11035
spec 11033 14379 14556
subst 14385 14441 14387 14555 14557
subst 14385 14387 14188 14438 14558
* 309 14190
* 11030 14193
= 14561 11031
= 14193 1
* 309 309
* 11030 11030
= 14565 1
+ 309 14377
spec 12845 14377 13428
* 1 309
+ 12985 14569
* 51 11030
* 5 11030
+ 14571 14572
= 14573 1
+ 309 14569
+ 11030 14572
= 14576 12844
= 14572 1
+ 52 14173
+ 10867 417
+ 1 417
= 14580 14581
refl 14579
law 14583
subst 14582 52 1 2390 14584
spec 10934 1 10935
subst 14578 14579 14377 14585 14586
refl 14575
law 14588
subst 14577 14569 14377 14587 14589
+ 1 14572
= 14573 14591
= 14571 1
+ 12965 238
= 14594 1
+ 51 55
+ 51 238
= 14597 309
refl 14596
law 14599
subst 14598 55 1 11405 14600
+ 1 238
= 14594 14602
refl 12986
law 14604
subst 14603 12965 51 12980 14605
subst 14595 14596 309 14601 14606
spec 12987 1 12988
subst 14593 12986 309 14607 14608
refl 14570
law 14610
subst 14592 12985 309 14609 14611
subst 14574 14575 14567 14590 14612
spec 11033 309 14556
subst 14566 14570 14567 14613 14614
subst 14566 14567 14379 14568 14615
* 309 198
* 11030 6
= 14618 11031
refl 14617
law 14620
subst 14619 198 309 13451 14621
* 1 6
= 14193 14623
refl 14190
law 14625
subst 14624 198 309 13451 14626
subst 14563 14617 14564 14622 14627
subst 14563 14564 14379 14616 14628
refl 14560
law 14630
subst 14562 14190 14379 14629 14631
* 1 14193
= 14194 14633
refl 14191
law 14635
subst 14634 198 309 13451 14636
subst 14376 14560 14380 14632 14637
subst 14376 14380 14188 14559 14638
refl 14192
law 14640
subst 14375 14191 14188 14639 14641
subst 14197 14357 14198 14374 14642
subst 14197 14198 14189 14356 14643
subst 14196 14192 14189 14644 14641
+ 51 309
+ 51 14377
* 14646 14647
+ 51 11030
+ 51 14381
* 14649 14650
= 14651 1
+ 1 14386
+ 51 14653
+ 14647 14654
+ 5 14388
+ 51 14656
+ 14650 14657
= 14658 1
+ 14377 14654
+ 51 14660
+ 14381 14657
+ 51 14662
= 14663 309
= 14662 1
+ 14173 14654
+ 1 14666
+ 417 14657
+ 5 14668
= 14669 8
= 14668 1
+ 14173 14653
+ 51 14672
+ 417 14656
+ 51 14674
= 14675 309
= 14674 1
spec 14410 14386 14411
subst 14677 14404 14186 14415 14678
refl 14673
law 14680
subst 14676 14672 14186 14679 14681
spec 14246 14653 14253
subst 14671 14673 14214 14682 14683
refl 14667
law 14685
subst 14670 14666 14214 14684 14686
spec 14417 14654 14418
subst 14665 14667 14215 14687 14688
subst 14665 14215 14188 14216 14689
refl 14661
law 14691
subst 14664 14660 14188 14690 14692
+ 14650 1
+ 51 14416
= 14694 14695
spec 12846 14377 12847
spec 14696 14654 14697
subst 14659 14661 14189 14693 14698
* 51 14647
* 309 14647
+ 14700 14701
* 51 14650
* 11030 14650
+ 14703 14704
= 14705 1
+ 14647 14701
+ 14650 14704
= 14708 14694
= 14704 1
+ 1 14182
+ 14647 14711
+ 5 14199
+ 14650 14713
= 14714 1
+ 14377 14711
+ 51 14716
+ 14381 14713
+ 51 14718
= 14719 309
= 14718 1
+ 14173 14711
+ 1 14722
+ 417 14713
+ 5 14724
= 14725 8
spec 14410 14182 14411
refl 14723
law 14728
subst 14726 14722 14386 14727 14729
spec 14417 14711 14418
subst 14721 14723 14653 14730 14731
refl 14717
law 14733
subst 14720 14716 14653 14732 14734
spec 14696 14711 14697
subst 14715 14717 14654 14735 14736
* 1 14647
+ 14700 14738
* 5 14650
+ 14703 14740
= 14741 1
+ 14647 14738
+ 14650 14740
= 14744 14694
= 14740 1
+ 52 14459
+ 10867 14461
= 14748 1
+ 1 14459
+ 5 14461
= 14751 8
refl 14750
law 14753
subst 14752 14459 14182 14468 14754
+ 1 14461
= 14748 14756
refl 14747
law 14758
subst 14757 52 1 2390 14759
subst 14749 14750 14711 14755 14760
spec 10934 14377 10935
subst 14746 14747 14711 14761 14762
refl 14743
law 14764
subst 14745 14738 14711 14763 14765
+ 1 14740
= 14741 14767
= 14703 1
+ 12965 14500
+ 12965 14502
= 14771 1
+ 51 14500
+ 51 14502
= 14774 309
refl 14773
law 14776
subst 14775 14500 14377 14529 14777
= 14771 14533
refl 14770
law 14780
subst 14779 12965 51 12980 14781
subst 14772 14773 14647 14778 14782
spec 12987 14377 12988
subst 14769 14770 14647 14783 14784
refl 14739
law 14786
subst 14768 14700 14647 14785 14787
subst 14742 14743 14712 14766 14788
spec 11033 14647 14556
subst 14710 14739 14712 14789 14790
subst 14710 14712 14654 14737 14791
refl 14707
law 14793
subst 14709 14701 14654 14792 14794
+ 1 14704
= 14705 14796
refl 14702
law 14798
subst 14797 14700 14647 14785 14799
subst 14706 14707 14655 14795 14800
* 14649 1
+ 55 11031
= 14802 14803
spec 11034 309 11035
spec 14804 14647 14805
subst 14652 14702 14655 14801 14806
subst 14652 14655 14189 14699 14807
* 198 1
s 14809
* 14646 14810
* 14649 14179
= 14812 14802
= 14179 1
+ 14377 51
+ 14381 51
= 14816 1
+ 51 14173
+ 1 14818
spec 12303 14173 12305
+ 14173 51
+ 1 14821
+ 417 51
+ 5 14823
= 14824 8
= 14244 14581
spec 15 14173 1968
spec 14826 51 14827
refl 14822
law 14829
subst 14825 14821 14818 14828 14830
spec 14417 51 14418
subst 14817 14822 14819 14831 14832
subst 14817 14819 14647 14820 14833
s 14377
= 1 14816
+ 14377 0
s 14837
+ 14381 0
s 14839
= 14840 198
add0 14377
law 14842
refl 14838
law 14844
subst 14841 14837 14377 14843 14845
addS 14377 0
law 14847
subst 14817 14838 14835 14846 14848
refl 14815
law 14850
subst 14836 14815 14835 14849 14851
= 14179 198
= 14178 1
* 309 1
* 11030 5
= 14856 1
+ 55 14173
+ 238 417
= 14859 14581
refl 14858
law 14861
subst 14860 55 1 11405 14862
spec 11033 1 14556
subst 14857 14858 14377 14863 14864
= 14178 64
refl 14809
law 14867
subst 14866 198 309 13451 14868
subst 14854 14855 14377 14865 14869
refl 14810
law 14871
subst 14853 14809 14377 14870 14872
subst 14814 14835 14815 14852 14873
subst 14814 14815 14647 14834 14874
refl 14811
law 14876
subst 14813 14810 14647 14875 14877
* 1 14179
= 14180 14879
s 198
= 7749 1
+ 309 51
+ 11030 51
= 14884 1
+ 51 13432
+ 51 13403
= 14887 309
refl 14886
law 14889
subst 14888 13432 309 13434 14890
spec 12845 51 13428
subst 14885 14886 14646 14891 14892
s 309
= 1 14884
+ 309 0
s 14896
+ 11030 0
s 14898
= 14899 198
add0 309
law 14901
refl 14897
law 14903
subst 14900 14896 309 14902 14904
addS 309 0
law 14906
subst 14885 14897 14894 14905 14907
refl 14883
law 14909
subst 14895 14883 14894 14908 14910
= 7749 198
refl 14881
law 14913
subst 14912 198 309 13451 14914
subst 14882 14894 14883 14911 14915
subst 14882 14883 14646 14893 14916
* 14881 14810
refl 14918
law 14919
subst 14880 14881 14646 14917 14920
subst 14181 14811 14648 14878 14921
subst 14181 14648 14189 14808 14922
subst 14181 14189 14192 14645 14923
subst 14176 198 5 14177 14924
mp 14169 14170 14925
intro 14926
mp 14166 1968 14927
intro 14928
gen 14929
mp 201 14159 14930
intro 14931
dne 14932
intro 14933
gen 14934
mp 425 14157 14935
intro 14936
spec 203 1 1968
mp 322 2349 1968
mp 2345 14939 2377
intro 14940
mp 197 14938 14941
intro 14942
gen 14943
mp 416 14937 14944
intro 14945
imp 403 89
all 14947
= 9453 17
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
imp 693 14953
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
* 198 5
spec 393 14959 1968
spec 14958 17 14960
imp 701 89
all 14962
imp 14963 89
spec 14962 1 1968
imp 9460 701
* 458 1
+ 14967 5
= 14968 589
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
imp 7232 14973
imp 14974 89
imp 14975 7241
all 14976
= 396 596
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
imp 262 14982
imp 14983 89
= 596 264
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
imp 262 14989
imp 14990 89
imp 14984 14991
all 14992
all 14993
spec 407 117 1968
spec 14994 17 14995
spec 14977 5 14996
spec 14966 1 14997
mp 403 14998 1968
mp 271 14965 14999
intro 15000
mp 14964 1968 15001
intro 15002
gen 15003
mp 14948 14961 15004
intro 15005
dne 15006
gen 15007
gen 15008
gen 15009
mp 414 14946 15010
intro 15011
mp 402 1968 9599
intro 15013
dne 15014
mp 262 1968 15015
mp 400 1968 1968
intro 15017
intro 15018
mp 402 1968 15019
intro 15020
dne 15021
spec 541 1 1968
= 1 9612
subst 15024 396 132 1968 9622
subst 4251 396 264 9623 15025
mp 265 15023 15026
intro 15027
mp 543 1968 15028
intro 15029
gen 15030
mp 399 15022 15031
intro 15032
dne 15033
mp 268 15016 15034
intro 15035
intro 15036
gen 15037
gen 15038
gen 15039
gen 15040
mp 408 15012 15041
intro 15042
= 382 173
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 380 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 392 15053
all 15054
= 7 173
imp 15056 89
all 15057
imp 15058 89
+ 14160 5
= 15060 0
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
imp 15059 15065
imp 15066 89
imp 15067 89
all 15068
imp 15069 89
ind 392
+ 58 0
= 15072 0
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 313 15077
imp 15078 89
spec 15068 0 1968
mp 313 1968 13369
* 198 0
+ 15082 0
= 15083 0
spec 15074 0 1968
* 6 0
+ 15086 0
= 15087 1
mul0 198
law 15089
add0 15082
law 15091
subst 15088 15082 0 15090 15092
mp 15084 15085 15093
intro 15094
mp 15076 15081 15095
intro 15096
mp 15079 15080 15097
intro 15098
mp 15070 15071 15099
+ 648 5
= 15101 376
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
imp 12470 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
mp 386 1968 1968
intro 15112
intro 15113
mp 388 1968 15114
intro 15115
dne 15116
+ 9660 5
= 15118 638
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
imp 12557 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
= 6 376
imp 15129 89
= 7446 638
imp 15131 89
all 15132
imp 15133 89
+ 648 173
= 15135 376
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
imp 15134 15140
imp 15141 89
spec 15126 6 1968
imp 13402 89
= 7451 5
imp 15145 89
all 15146
imp 15147 89
imp 15144 15148
imp 6630 15149
spec 215 6 1968
spec 15150 376 15151
mp 8782 15152 1968
mp 15130 15153 1968
mp 15134 1968 15154
+ 381 6
= 15156 173
spec 15137 1 1968
+ 645 173
= 15159 1
s 382
s 9644
= 15162 198
refl 15161
law 15164
subst 15163 382 17 1968 15165
addS 381 5
law 15167
subst 15160 15161 173 15166 15168
mp 15157 15158 15169
intro 15170
mp 15139 15155 15171
intro 15172
mp 15142 15143 15173
intro 15174
mp 15128 1968 15175
intro 15176
+ 648 0
= 15178 376
imp 15179 89
all 15180
imp 15181 89
imp 15182 89
imp 10390 15183
imp 15184 89
spec 15126 0 1968
spec 313 117 1968
mp 10390 1968 15187
* 376 198
+ 15189 0
= 15190 173
spec 15180 198 1968
+ 10083 0
= 15193 1
+ 381 376
= 9924 1
+ 64 1
+ 64 173
= 15197 15198
= 1 638
= 1 173
refl 6
law 15202
subst 15201 6 376 1968 15203
refl 376
law 15205
subst 15200 376 6 15204 15206
+ 58 6
refl 15208
law 15209
subst 15199 6 376 15207 15210
subst 15196 15156 173 15169 15211
mulS 376 1
law 15213
add0 15189
law 15215
subst 15194 15189 15195 15214 15216
subst 15194 15195 173 15212 15217
mp 15191 15192 15218
intro 15219
mp 15182 15188 15220
intro 15221
mp 15185 15186 15222
intro 15223
mp 15128 1968 15224
intro 15225
mp 15130 15177 15226
intro 15227
dne 15228
mp 15128 1968 15229
intro 15230
gen 15231
mp 385 15117 15232
intro 15233
dne 15234
intro 15235
mp 388 1968 9814
intro 15237
dne 15238
mp 380 15236 15239
mp 15111 1968 15240
intro 15241
gen 15242
mp 391 1968 15243
intro 15244
dne 15245
intro 15246
gen 15247
mp 15055 15100 15248
gen 15249
mp 394 15043 15250
intro 15251
= 8 376
imp 15253 89
all 15254
imp 15255 89
imp 15256 361
imp 322 15257
all 15258
imp 15259 365
imp 15260 89
imp 15261 89
imp 322 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 373 15267
all 15268
imp 221 89
all 15270
imp 15271 89
imp 15272 361
imp 322 15273
all 15274
imp 15275 205
imp 15276 89
imp 15277 89
imp 322 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
ind 373
= 59 173
imp 15285 89
all 15286
imp 15287 89
imp 15272 15288
imp 322 15289
all 15290
imp 107 89
imp 15291 15292
imp 15293 89
imp 15294 89
imp 313 15295
imp 15296 89
spec 15281 198 1968
= 309 0
imp 15299 89
all 15300
imp 15301 89
spec 186 0 1968
spec 2362 1 2363
spec 2361 0 15304
mp 322 15305 1968
mp 15272 15306 1968
mp 15302 15303 15307
intro 15308
dne 15309
intro 15310
intro 15311
gen 15312
mp 15291 1968 15313
mp 107 15314 9435
intro 15315
mp 15294 15081 15316
intro 15317
mp 15297 15298 15318
intro 15319
mp 15283 15284 15320
= 8 638
imp 15322 89
all 15323
imp 15324 89
imp 15325 361
imp 322 15326
all 15327
imp 712 89
imp 15328 15329
imp 15330 89
imp 15331 89
imp 322 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
* 5 173
= 309 15338
imp 15339 89
all 15340
imp 15341 89
* 17 376
= 59 15343
imp 15344 89
all 15345
imp 15346 89
imp 15256 15347
imp 322 15348
all 15349
= 118 15338
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
imp 15350 15355
imp 15356 89
imp 15357 89
imp 15342 15358
imp 15359 89
spec 15335 14623 1968
= 309 173
imp 15362 89
all 15363
imp 15364 89
spec 328 6 2709
mp 322 15366 1968
spec 313 5 1968
mp 15365 15367 15368
mp 15342 1968 15369
imp 15201 89
= 70 117
imp 15372 89
all 15373
imp 15374 89
= 70 153
imp 15376 89
all 15377
imp 15378 89
imp 15375 15379
spec 342 1 1968
spec 341 5 15381
spec 15380 173 15382
imp 441 493
imp 322 15384
spec 15385 1 1968
mp 322 15386 1968
spec 344 17 12679
spec 214 173 10180
mp 15256 15389 1968
mp 15371 15390 1968
mp 380 15388 15391
mp 357 15387 15392
mp 361 15383 15393
mp 15347 1968 15394
intro 15395
= 64 15338
spec 15345 5 1968
= 1369 15343
subst 2374 1 173 1968 2376
* 1 376
= 381 15401
spec 66 173 1968
spec 15402 5 15403
subst 15399 173 1 15400 15404
mp 15397 15398 15405
intro 15406
mp 15347 1968 15407
intro 15408
mp 15371 15396 15409
intro 15410
dne 15411
intro 15412
intro 15413
gen 15414
mp 15350 1968 15415
= 8 15338
imp 15417 89
all 15418
imp 15419 89
spec 2540 1 2541
spec 10335 14623 15421
mp 126 15422 1968
spec 352 1 1968
spec 351 6 15424
mp 15365 15425 15368
mp 15420 15423 15426
mp 15354 15416 15427
intro 15428
mp 15357 15370 15429
intro 15430
mp 15360 15361 15431
intro 15432
intro 15433
mp 126 1968 1968
intro 15435
intro 15436
mp 366 1968 15437
intro 15438
dne 15439
mp 126 15434 15440
intro 15441
mp 364 1968 1968
intro 15443
intro 15444
mp 366 1968 15445
intro 15446
dne 15447
mp 364 15442 15448
intro 15449
mp 367 1968 1968
intro 15451
intro 15452
mp 369 1968 15453
intro 15454
dne 15455
mp 367 15450 15456
intro 15457
mp 369 1968 8739
intro 15459
dne 15460
mp 322 15458 15461
intro 15462
mp 370 15463 1968
mp 15337 1968 15464
intro 15465
gen 15466
mp 372 1968 15467
intro 15468
dne 15469
intro 15470
gen 15471
mp 15269 15321 15472
gen 15473
mp 375 15252 15474
intro 15475
+ 10870 1
= 15477 69
imp 15478 89
all 15479
imp 15480 89
= 25 10870
imp 15482 89
all 15483
imp 15484 89
= 118 11674
imp 15486 89
all 15487
imp 15488 89
+ 11674 1
= 15490 5
imp 15491 89
all 15492
imp 15493 89
imp 15494 126
imp 15489 15495
spec 10336 10867 10337
spec 15496 59 15497
= 5 10867
spec 10187 10867 10188
= 1 10870
refl 10867
law 15502
subst 15501 10867 5 5544 15503
mp 15499 15500 15504
mp 15485 15498 15505
= 15490 153
imp 15507 89
all 15508
imp 15509 89
imp 322 15510
imp 12492 15511
= 152 2544
imp 15513 89
all 15514
imp 15515 89
imp 113 15516
imp 10382 15517
all 15518
+ 4944 1
= 15520 153
imp 15521 89
all 15522
imp 15523 89
imp 113 15524
imp 3235 15525
all 15526
all 15527
spec 162 5 1968
spec 15528 5 15529
spec 15519 51 15530
spec 15512 1 15531
mp 8774 15532 8776
mp 322 15533 1968
mp 15481 15506 15534
intro 15535
gen 15536
gen 15537
mp 353 15476 15538
intro 15539
+ 5822 1
= 15541 13403
imp 15542 89
all 15543
imp 15544 89
= 5877 18
imp 15546 89
all 15547
imp 15548 89
imp 15549 1319
all 15550
spec 171 5 1968
spec 15551 1 15552
spec 169 51 15553
= 174 13403
imp 15555 89
all 15556
imp 15557 89
= 15541 173
imp 15559 89
all 15560
imp 15561 89
+ 5827 1
= 15563 376
imp 15564 89
all 15565
imp 15566 89
= 15563 5
imp 15568 89
all 15569
imp 15570 89
imp 6630 15571
imp 15567 15572
+ 5864 1
= 15574 17
imp 15575 89
all 15576
imp 15577 89
= 15574 5
imp 15579 89
all 15580
imp 15581 89
imp 113 15582
imp 15578 15583
all 15584
spec 130 13403 1968
spec 15585 6 15586
spec 15573 13432 15587
= 13403 6
imp 13406 15571
spec 115 13403 1968
spec 15590 6 15591
subst 15201 6 11030 13421 15203
subst 13406 11030 6 15593 13404
mp 15589 15592 15594
mp 15562 15588 15595
= 7 13403
imp 15597 89
all 15598
imp 15599 89
= 742 173
imp 15601 89
all 15602
imp 15603 89
imp 191 6630
imp 15604 15605
spec 6643 198 6644
spec 15606 13432 15607
mp 178 15608 1968
= 198 13432
imp 13431 191
spec 115 198 1968
spec 15611 13432 15612
subst 13435 13432 309 13434 13449
subst 13431 309 13432 15614 13451
mp 15610 15613 15615
mp 15600 15609 15616
mp 15558 15596 15617
mp 15545 15554 15618
intro 15619
gen 15620
gen 15621
mp 346 15540 15622
intro 15623
= 1418 426
imp 15625 89
all 15626
imp 15627 89
* 117 64
= 15629 69
spec 15626 64 1968
* 132 4003
= 15632 1
* 331 5
* 2544 17
= 15635 1369
refl 15634
law 15637
subst 15636 331 17 1968 15638
= 1 15635
spec 5744 5 5745
subst 15640 15634 15629 15641 15638
subst 15633 15634 69 15639 15642
mp 15630 15631 15643
intro 15644
mp 15628 1968 15645
intro 15646
gen 15647
mp 334 1968 15648
intro 15649
dne 15650
intro 15651
gen 15652
gen 15653
gen 15654
mp 343 15624 15655
intro 15656
+ 12965 1
= 15658 69
imp 15659 89
all 15660
imp 15661 89
= 309 12965
imp 15663 89
all 15664
imp 15665 89
= 15658 5
imp 15667 89
all 15668
imp 15669 89
imp 15670 322
imp 15666 15671
spec 2362 12965 2363
spec 15672 59 15673
= 51 12965
imp 2398 322
spec 115 51 1968
spec 15676 12965 15677
= 1 12965
refl 12965
law 15680
subst 15679 12965 51 12980 15681
mp 15675 15678 15682
mp 15666 15674 15683
= 15658 153
imp 15685 89
all 15686
imp 15687 89
imp 322 15688
imp 570 15689
= 10401 2544
imp 15691 89
all 15692
imp 15693 89
imp 113 15694
imp 437 15695
all 15696
spec 10416 5 10417
spec 15697 51 15698
spec 15690 1 15699
mp 318 15700 1968
mp 322 15701 1968
mp 15662 15684 15702
intro 15703
intro 15704
gen 15705
gen 15706
mp 330 15657 15707
intro 15708
imp 102 313
spec 180 0 1968
spec 15710 1 15711
mp 102 15712 2556
gen 15713
mp 314 15709 15714
intro 15715
= 51 245
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
imp 243 15721
imp 15722 89
= 51 264
imp 15724 89
all 15725
imp 15726 89
imp 15727 89
imp 262 15728
imp 15729 89
s 4904
+ 15731 1
= 15732 278
imp 15733 89
all 15734
imp 15735 89
+ 283 4904
= 51 15737
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
imp 15736 15742
imp 15743 89
imp 15730 15744
imp 256 15745
all 15746
all 15747
imp 15723 89
imp 15748 15749
imp 15750 89
imp 15751 89
imp 15723 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
spec 305 51 1968
s 12965
= 237 15759
imp 15760 89
all 15761
imp 15762 89
* 1 15759
+ 15764 51
= 51 15765
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
imp 15763 15770
imp 15771 89
* 173 51
s 15773
= 7 15774
imp 15775 89
all 15776
imp 15777 89
* 1 15774
+ 15779 5
= 51 15780
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
imp 15778 15785
imp 15786 89
s 4909
+ 15788 1
* 276 51
s 15790
= 15789 15791
imp 15792 89
all 15793
imp 15794 89
* 1 15791
+ 15796 4909
= 51 15797
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
imp 15795 15802
imp 15803 89
imp 15787 15804
imp 256 15805
all 15806
all 15807
imp 15772 89
imp 15808 15809
imp 15810 89
imp 15811 89
imp 15772 15812
imp 15813 89
spec 15755 51 1968
+ 236 0
= 15816 15759
spec 15761 0 1968
= 15816 1
+ 51 51
= 1 15759
= 15759 1
= 1 15820
= 15820 1
+ 51 0
s 15825
= 15826 198
add0 51
law 15828
refl 15826
law 15830
subst 15827 15825 51 15829 15831
addS 51 0
law 15833
subst 15824 15826 236 15832 15834
refl 15820
law 15836
subst 15823 15820 236 15835 15837
= 15759 198
refl 15759
law 15840
subst 15839 12965 51 12980 15841
subst 15822 236 15820 15838 15842
subst 15821 15759 15820 15843 15841
+ 15820 0
add0 15820
law 15846
= 15816 13437
refl 15816
law 15849
subst 15848 236 15820 15838 15850
subst 15819 15845 15820 15847 15851
subst 15819 15820 15759 15844 15852
mp 15817 15818 15853
intro 15854
mp 15763 1968 15855
* 0 15759
+ 15857 51
= 51 15858
spec 15767 0 1968
= 1 15858
= 15858 1
+ 0 51
spec 3 51 1968
= 15858 13432
= 15857 1
* 0 15820
spec 49 15820 1968
= 15857 48
refl 15857
law 15870
subst 15869 15759 15820 15843 15871
subst 15866 15867 0 15868 15872
refl 15858
law 15874
subst 15865 15857 0 15873 15875
subst 15862 15863 51 15864 15876
subst 15861 15858 51 15877 15875
mp 15859 15860 15878
intro 15879
mp 15769 15856 15880
intro 15881
mp 15772 1968 15882
mp 15808 1968 8838
mp 15772 15884 15882
intro 15885
mp 15811 15883 15886
intro 15887
mp 15814 15815 15888
intro 15889
mp 15757 15758 15890
intro 15891
gen 15892
mp 308 15716 15893
intro 15894
imp 122 89
= 226 225
= 225 4872
= 17 117
imp 15898 15899
imp 13374 15900
= 4872 226
imp 15902 1600
imp 1319 15903
all 15904
spec 231 5 1968
spec 15905 17 15906
spec 15901 1 15907
imp 15329 441
spec 211 17 1968
spec 15909 5 15910
mp 15896 15911 1968
mp 452 15908 15912
* 117 6
= 1 15914
refl 225
law 15916
subst 15915 225 226 1968 15917
mp 15897 15913 15918
subst 1612 5 17 15919 2457
mp 37 1968 15920
intro 15921
= 4872 225
imp 15923 6322
imp 137 15924
* 132 198
= 15926 226
imp 15927 2957
imp 2533 15928
all 15929
spec 231 17 1968
spec 15930 5 15931
spec 15925 1 15932
mp 122 15933 1968
mp 227 15934 1968
mp 37 1968 15935
intro 15936
mp 15896 15922 15937
intro 15938
dne 15939
intro 15940
gen 15941
gen 15942
gen 15943
mp 235 15895 15944
intro 15945
= 14623 0
= 132 133
= 1 11044
refl 5577
law 15950
subst 15949 5577 117 11838 15951
subst 15948 0 1 2377 15952
subst 3211 118 17 1968 15953
intro 15954
= 15197 0
= 11511 0
imp 15957 196
spec 223 64 1968
spec 15958 1 15959
+ 4003 5
= 15961 1
= 1 15338
mulS 1 5
law 15964
refl 14623
law 15966
subst 15963 14623 15197 15965 15967
subst 15962 14623 0 1968 15968
mp 15956 15960 15969
mp 196 15955 15970
intro 15971
+ 15914 14623
+ 15914 0
= 15973 15974
+ 1 15338
= 15976 13437
= 15338 0
imp 15977 15978
+ 1 15343
= 15980 13
= 15343 5
imp 15981 15982
all 15983
spec 46 14623 1968
spec 15984 0 15985
spec 15979 15914 15986
* 132 173
+ 15988 15338
= 15989 1
* 118 6
* 5876 173
= 15992 1
* 17 6
* 117 173
= 15995 1
+ 15988 0
= 1 15997
add0 15914
law 15999
refl 15974
law 16001
subst 15998 15974 15914 16000 16002
= 1 15988
refl 15914
law 16005
subst 16004 15914 15994 1968 16006
subst 15996 15914 15974 16003 16007
* 1 173
= 15992 16009
refl 15991
law 16011
subst 16010 118 17 1968 16012
subst 15993 15994 15974 16008 16013
+ 4909 117
+ 64 16015
+ 1 16016
= 1 15992
* 5823 11030
+ 5 132
* 16020 5794
= 16021 1
+ 1 64
+ 16023 16015
+ 13673 1
+ 5 11511
= 16025 16026
spec 22 64 10816
spec 16027 16015 16028
* 1 11030
* 117 11030
+ 16030 16031
* 5 5794
* 132 5794
+ 16033 16034
= 16035 1
+ 16023 16031
+ 13673 16034
= 16038 16025
= 16034 1
+ 117 4909
spec 11260 4909 11261
+ 11674 153
* 132 51
+ 16044 151
= 16045 1
+ 117 153
+ 132 151
= 16048 133
refl 16047
law 16050
subst 16049 153 4909 4925 16051
= 16045 13958
spec 53 117 1968
refl 16043
law 16055
subst 16053 11674 117 16054 16056
subst 16046 16047 16041 16052 16057
* 132 309
+ 16044 1418
= 16059 16060
spec 13743 51 13744
spec 16061 5 16062
subst 16040 16043 16041 16058 16063
subst 16040 16041 16015 16042 16064
refl 16037
law 16066
subst 16039 16031 16015 16065 16067
+ 1 16034
= 16035 16069
= 16033 1
+ 52 64
+ 10867 4003
+ 1 4003
= 16073 16074
refl 16072
law 16076
subst 16075 52 1 2390 16077
spec 10934 5 10935
subst 16071 16072 16023 16078 16079
refl 16032
law 16081
subst 16070 16030 16023 16080 16082
subst 16036 16037 16024 16068 16083
* 16020 1
+ 59 1418
= 16085 16086
spec 79 117 10945
spec 16087 11030 16088
subst 16022 16032 16024 16084 16089
subst 16022 16024 16017 16029 16090
* 5823 6
* 16020 173
= 16093 16085
refl 16092
law 16095
subst 16094 6 11030 13421 16096
spec 11260 1 11261
subst 16010 118 5823 16098 16012
subst 15993 16092 16019 16097 16099
subst 15993 16019 16017 16091 16100
subst 16018 15991 16017 16101 16012
+ 16015 16023
+ 4889 132
+ 16104 13673
= 16105 1
+ 64 117
+ 1 16107
+ 4909 16108
+ 4003 132
+ 5 16110
+ 4889 16111
= 16112 1
+ 4909 16107
+ 1 16114
+ 4889 16110
+ 5 16116
= 16117 8
+ 4889 11511
+ 4003 12831
= 16119 16120
spec 13850 64 13851
spec 16121 117 16122
refl 16115
law 16124
subst 16118 16114 16016 16123 16125
spec 13850 1 13851
spec 12833 16107 16127
subst 16113 16115 16017 16126 16128
+ 117 16023
+ 4909 16130
+ 132 13673
+ 4889 16132
= 16133 12831
= 16132 1
+ 117 64
+ 1 16136
+ 132 4003
+ 5 16138
= 16139 8
spec 11260 64 11261
refl 16137
law 16142
subst 16140 16136 16107 16141 16143
spec 5859 64 11280
subst 16135 16137 16108 16144 16145
refl 16131
law 16147
subst 16134 16130 16108 16146 16148
+ 16104 1
+ 4889 133
= 16150 16151
+ 874 5
+ 16153 1
= 16154 13846
all 16155
spec 23 4909 1968
spec 16156 117 16157
spec 16152 16023 16158
subst 16106 16131 16109 16149 16159
subst 16106 16109 16017 16129 16160
+ 16015 14623
+ 16104 15338
= 16163 16150
= 15338 1
= 15338 59
subst 16166 6 11030 13421 15967
subst 16165 16030 16023 16080 16167
refl 16162
law 16169
subst 16164 14623 16023 16168 16170
= 15989 15976
= 15988 1
= 15988 1418
subst 16174 6 11030 13421 16006
subst 16173 16031 16015 16065 16175
refl 15973
law 16177
subst 16172 15914 16015 16176 16178
subst 15990 16162 16103 16171 16179
subst 15990 16103 16017 16161 16180
subst 15990 16017 15991 16102 16181
subst 15990 15991 15974 16014 16182
mp 15975 15987 16183
mp 15947 15972 16184
mp 6322 1968 16185
intro 16186
gen 16187
mp 121 1968 16188
intro 16189
dne 16190
intro 16191
intro 16192
gen 16193
gen 16194
gen 16195
mp 232 15946 16196
intro 16197
+ 5 198
= 16199 0
= 198 0
imp 16200 16201
imp 222 16202
all 16203
= 13437 0
imp 16205 1458
ind 222
intro 2559
mp 16206 16207 16208
= 9 0
nz 8
law 16211
s 18
= 16213 1
+ 17 6
= 1 16215
addS 5 1
law 16217
refl 16199
law 16219
subst 16216 16199 9 16218 16220
subst 16214 16199 0 1968 16221
mp 16210 16212 16222
intro 16223
dne 16224
intro 16225
intro 16226
gen 16227
mp 16204 16209 16228
gen 16229
mp 224 16198 16230
intro 16231
spec 6643 1 6644
spec 12447 5 16233
spec 7730 1 7731
mp 113 16235 1968
mp 192 16236 1968
mp 191 16234 16237
mp 209 16238 1968
mp 8819 8820 16239
intro 16240
dne 16241
intro 16242
intro 16243
gen 16244
gen 16245
mp 220 16232 16246
intro 16247
mp 197 14938 1968
= 639 117
imp 16250 89
all 16251
imp 16252 89
spec 16251 1 1968
+ 638 5
= 16255 1
= 1 138
refl 140
law 16258
subst 16257 140 17 1968 16259
subst 1789 17 140 16260 2405
= 16255 133
+ 51 5823
+ 117 198
+ 132 6
= 1 16265
= 16265 1
+ 132 11030
= 16268 1
+ 51 5876
= 16270 309
refl 5855
law 16272
subst 16271 118 5823 16098 16273
+ 132 309
+ 51 133
= 16275 16276
spec 11272 51 11273
spec 16277 1 16278
subst 16269 5855 16263 16274 16279
= 16265 133
refl 16264
law 16282
subst 16281 198 309 13451 16283
subst 16267 5854 16263 16280 16284
subst 16266 16264 16263 16285 16283
+ 5796 1
+ 5852 5
= 16288 1
+ 5852 1
= 16290 16276
spec 12846 117 12847
spec 16291 1 16292
subst 16289 5855 16263 16274 16293
= 16255 13
refl 742
law 16296
subst 16295 376 5796 11848 16297
subst 16256 16287 16263 16294 16298
subst 16256 16263 16264 16286 16299
subst 16262 198 5 14177 16300
subst 16256 140 17 16261 16301
mp 12442 16254 16302
intro 16303
mp 16253 1968 16304
intro 16305
gen 16306
mp 201 16249 16307
intro 16308
dne 16309
mp 12445 1968 16310
intro 16311
= 117 118
subst 16313 0 1 2377 5583
subst 6925 25 5 1968 16314
mp 37 1968 16315
intro 16316
dne 16317
mp 12445 1968 16318
intro 16319
mp 197 16312 16320
intro 16321
dne 16322
mp 12445 1968 16323
intro 16324
gen 16325
mp 112 1968 16326
intro 16327
dne 16328
intro 16329
intro 16330
gen 16331
gen 16332
mp 216 16248 16333
intro 16334
imp 191 89
= 8 173
imp 16337 89
all 16338
imp 16339 89
imp 16336 16340
all 16341
imp 211 16342
all 16343
imp 102 89
imp 16345 15272
all 16346
ind 211
mp 102 1968 2556
intro 16349
dne 16350
intro 16351
gen 16352
mp 16347 16348 16353
= 25 376
imp 16355 89
all 16356
imp 16357 89
spec 180 1 1968
spec 179 17 16359
spec 15909 1 1968
= 639 6
imp 16362 89
all 16363
imp 16364 89
imp 712 16365
spec 180 17 1968
spec 16366 1 16367
mp 126 16368 1968
subst 6640 198 5 14177 16369
mp 12445 1968 16370
intro 16371
mp 365 16361 16372
mp 357 16360 16373
subst 15325 198 5 14177 16374
mp 16358 1968 16375
intro 16376
gen 16377
mp 201 16249 16378
intro 16379
dne 16380
mp 16340 1968 16381
intro 16382
spec 102 6 1968
subst 15256 0 1 2377 16384
mp 16340 1968 16385
intro 16386
mp 197 16383 16387
intro 16388
dne 16389
intro 16390
gen 16391
intro 16392
gen 16393
mp 16344 16354 16394
mp 212 16335 16395
intro 16396
imp 16201 89
= 6 198
imp 16399 89
all 16400
imp 16401 89
imp 16398 16402
imp 203 16403
all 16404
= 0 198
imp 16406 89
all 16407
imp 16408 89
imp 1471 16409
ind 203
dne 3793
intro 16412
mp 16410 16411 16413
= 198 198
spec 16400 1 1968
refl 198
law 16417
mp 16415 16416 16418
intro 16419
intro 16420
intro 16421
gen 16422
mp 16405 16414 16423
mp 204 16397 16424
intro 16425
mp 191 16234 1968
spec 115 1 1968
spec 114 5 16428
subst 1612 5 1 1968 2457
mp 2374 16429 16430
mp 209 16427 16431
mp 8819 8820 16432
intro 16433
intro 16434
gen 16435
gen 16436
mp 195 16426 16437
intro 16438
nz 1
law 16440
= 16199 13407
+ 1 6
= 16443 13437
= 6 0
imp 16444 16445
+ 1 173
= 16447 13
= 173 5
imp 16448 16449
all 16450
spec 46 198 1968
spec 16451 0 16452
spec 16446 5 16453
= 16215 1
= 1 5576
refl 13407
law 16457
subst 16456 13407 5 13411 16458
subst 13387 5 13407 16459 1968
+ 17 11030
= 16461 1
+ 17 309
= 16463 13396
spec 11114 51 11115
spec 16464 1 16465
subst 16462 12302 13384 13394 16466
= 16215 25
subst 16468 198 309 13451 16220
subst 16455 12301 13384 16467 16469
subst 16455 13384 7 13426 16470
subst 16455 7 13407 16460 16471
mp 16442 16454 16472
mp 16201 16441 16473
mp 89 1968 16474
intro 16475
gen 16476
mp 184 1968 16477
intro 16478
dne 16479
intro 16480
gen 16481
mp 187 16439 16482
intro 16483
spec 15602 1 1968
+ 376 5
= 16486 198
= 1 140
refl 25
law 16489
subst 16488 25 5 1968 16490
subst 1612 5 25 16491 2457
= 16486 1
+ 51 42
s 25
s 140
= 1 16496
= 16496 1
+ 42 51
+ 5 117
+ 16500 51
= 16501 1
+ 1 5794
spec 12303 17 12305
+ 1 5822
+ 5 5827
= 16506 8
refl 16505
law 16508
subst 16507 5822 5794 5826 16509
+ 16500 1
= 16511 11112
spec 22 17 10816
spec 16512 51 16513
subst 16502 16505 16503 16510 16514
subst 16502 16503 16494 16504 16515
s 42
= 1 16501
+ 42 0
s 16519
+ 16500 0
s 16521
= 16522 198
add0 42
law 16524
refl 16520
law 16526
subst 16523 16519 42 16525 16527
addS 42 0
law 16529
subst 16502 16520 16517 16528 16530
refl 16499
law 16532
subst 16518 16499 16517 16531 16533
= 16496 198
spec 5824 1 5825
refl 16495
law 16537
subst 16535 25 42 16536 16538
subst 16498 16517 16499 16534 16539
subst 16498 16499 16494 16516 16540
subst 16497 16495 16494 16541 16538
+ 5796 5
= 16543 1
+ 51 140
= 16545 309
refl 13396
law 16547
subst 16546 25 42 16536 16548
= 16287 5855
spec 12846 17 12847
spec 16550 1 16551
subst 16544 13396 16494 16549 16552
= 16486 13
refl 174
law 16555
subst 16554 173 5794 5842 16556
subst 16493 13395 16494 16553 16557
subst 16493 16494 16495 16542 16558
subst 16487 25 5 16492 16559
mp 175 16485 16560
intro 16561
mp 15604 1968 16562
intro 16563
gen 16564
mp 112 1968 16565
intro 16566
dne 16567
intro 16568
gen 16569
gen 16570
mp 181 16484 16571
intro 16572
spec 135 1 1968
+ 118 5
= 16575 18
= 5877 118
= 5876 117
imp 16577 16578
= 8286 8
= 8285 5
imp 16580 16581
all 16582
spec 40 118 1968
spec 16583 17 16584
spec 16579 5 16585
+ 5876 17
= 16587 1
+ 1 16500
+ 138 5
= 1 16590
= 16590 1
+ 5789 5
= 16593 1
+ 5 5823
spec 32 117 11130
+ 17 5876
= 16597 25
refl 11112
law 16599
subst 16598 118 5823 16098 16600
+ 5789 1
+ 17 133
= 16602 16603
spec 10774 117 10775
spec 16604 1 16605
subst 16594 11112 16595 16601 16606
subst 16594 16595 16589 16596 16607
= 16590 13
spec 11260 5 11261
refl 164
law 16611
subst 16609 140 16500 16610 16612
subst 16592 16511 16589 16608 16613
subst 16591 164 16589 16614 16612
+ 5823 5
+ 16020 17
= 16617 1
+ 1 140
+ 5 138
= 16620 8
refl 16619
law 16622
subst 16621 140 16500 16610 16623
+ 16020 1
= 16625 5858
spec 22 117 10816
spec 16626 5 16627
subst 16618 16619 16589 16624 16628
= 16587 42
refl 16575
law 16631
subst 16630 118 5823 16098 16632
subst 16588 16616 16589 16629 16633
subst 16588 16589 164 16615 16634
subst 16588 164 18 1968 16635
mp 16576 16586 16636
mp 119 16574 16637
intro 16638
mp 137 1968 16639
intro 16640
gen 16641
mp 167 1968 16642
intro 16643
dne 16644
intro 16645
gen 16646
gen 16647
gen 16648
mp 172 16573 16649
intro 16650
+ 1128 1
= 16652 151
imp 16653 89
all 16654
imp 16655 89
+ 5648 1
= 16657 1128
imp 16658 89
all 16659
imp 16660 89
+ 4909 1418
+ 1128 16662
= 16663 151
spec 16659 16662 1968
+ 4889 64
+ 5648 16666
= 16667 1048
= 1 10662
refl 552
law 16670
subst 16669 552 132 1968 16671
subst 1997 132 552 16672 9615
* 10662 5
+ 4889 16674
+ 5648 16675
* 10662 1
= 16676 16677
= 1 5876
refl 118
law 16680
subst 16679 118 17 1968 16681
subst 1789 17 118 16682 2405
= 16676 1
+ 4909 874
+ 2688 16685
+ 64 16686
* 552 118
* 10662 5876
= 1 16689
= 16689 1
+ 5 272
* 16692 5823
+ 17 589
* 16694 16020
= 16695 1
+ 64 4909
+ 2688 874
+ 16697 16698
+ 4003 4889
+ 927 7175
+ 16700 16701
= 16702 1
+ 4909 16698
+ 64 16704
+ 4889 16701
+ 4003 16706
= 16707 11511
+ 4889 10744
+ 927 12831
= 16709 16710
spec 13850 2688 13851
spec 16711 874 16712
refl 16705
law 16714
subst 16708 16704 16686 16713 16715
+ 16700 1
= 16717 16120
spec 11621 4909 11622
spec 16718 16698 16719
subst 16703 16705 16687 16716 16720
* 5 5823
* 272 5823
+ 16722 16723
* 17 16020
* 589 16020
+ 16725 16726
= 16727 1
+ 16697 16723
+ 16700 16726
= 16730 16717
= 16726 1
+ 1273 1128
+ 7051 5648
= 16734 1
+ 2688 1128
+ 927 5648
= 16737 10744
spec 11341 117 11342
refl 16736
law 16740
subst 16738 1128 874 16739 16741
+ 1 5648
= 16734 16743
refl 16733
law 16745
subst 16744 1273 2688 11343 16746
subst 16735 16736 16698 16742 16747
* 589 8
+ 7051 1544
= 16749 16750
* 596 8
* 596 5
+ 16753 1862
= 16752 16754
all 16755
spec 74 272 1968
spec 16756 1 16757
spec 16751 117 16758
subst 16732 16733 16698 16748 16759
refl 16729
law 16761
subst 16731 16723 16698 16760 16762
+ 1 16726
= 16727 16764
= 16725 1
+ 59 4909
+ 69 4889
= 16768 13695
refl 16767
law 16770
subst 16769 59 64 12891 16771
spec 10884 1 10885
spec 72 117 16773
subst 16766 16767 16697 16772 16774
refl 16724
law 16776
subst 16765 16722 16697 16775 16777
subst 16728 16729 16699 16763 16778
* 16694 1
+ 70 1544
= 16780 16781
* 140 1
+ 331 59
= 16783 16784
all 16785
spec 80 5 1968
spec 16786 272 16787
spec 16782 5823 16788
subst 16696 16724 16699 16779 16789
subst 16696 16699 16687 16721 16790
* 16692 118
* 16694 5876
= 16793 16780
refl 16792
law 16795
subst 16794 118 5823 16098 16796
* 1 5876
= 16689 16798
spec 10975 5 10976
refl 16688
law 16801
subst 16799 552 16692 16800 16802
subst 16691 16792 16693 16797 16803
subst 16691 16693 16687 16791 16804
subst 16690 16688 16687 16805 16802
+ 2688 4909
+ 64 16807
+ 874 16808
+ 927 4889
+ 4003 16810
+ 7175 16811
= 16812 1
+ 874 16807
+ 64 16814
+ 7175 16810
+ 4003 16816
= 16817 11511
= 16816 1
+ 874 4909
+ 2688 16820
+ 7175 4889
+ 927 16822
= 16823 10744
+ 7175 1
+ 1 7175
= 16825 16826
spec 15 874 1968
spec 16827 4909 16828
refl 16821
law 16830
subst 16824 16820 16685 16829 16831
+ 7175 10744
+ 927 16825
= 16833 16834
+ 7202 8
+ 7202 1
+ 5 16837
= 16836 16838
all 16839
spec 34 874 1968
spec 16840 2688 16841
spec 16835 4909 16842
subst 16819 16821 16686 16832 16843
refl 16815
law 16845
subst 16818 16814 16686 16844 16846
+ 7175 11511
+ 4003 16825
= 16848 16849
spec 16840 64 16841
spec 16850 16807 16851
subst 16813 16815 16687 16847 16852
* 552 1
+ 4909 16854
+ 874 16855
+ 7175 16675
= 16857 16825
= 16675 1
+ 64 2688
+ 4909 16860
+ 4003 927
+ 4889 16862
= 16863 1
+ 4909 2688
+ 64 16865
+ 4889 927
+ 4003 16867
= 16868 11511
spec 13696 2688 13697
refl 16866
law 16871
subst 16869 16865 16807 16870 16872
spec 16121 2688 16122
subst 16864 16866 16808 16873 16874
= 16675 12831
= 16674 1
* 16692 1
* 16694 5
= 16879 1
+ 59 1273
+ 69 7051
= 16882 1
+ 64 1273
+ 4003 7051
= 16885 11511
refl 16884
law 16887
subst 16886 1273 2688 11343 16888
= 16882 11347
refl 16881
law 16891
subst 16890 59 64 12891 16892
subst 16883 16884 16860 16889 16893
spec 16782 1 16788
subst 16880 16881 16860 16894 16895
= 16674 64
refl 16854
law 16898
subst 16897 552 16692 16800 16899
subst 16877 16878 16860 16896 16900
refl 16855
law 16902
subst 16876 16854 16860 16901 16903
subst 16859 16861 16808 16875 16904
refl 16856
law 16906
subst 16858 16855 16808 16905 16907
+ 1 16675
= 16676 16909
+ 1128 16855
refl 16911
law 16912
subst 16910 1128 874 16739 16913
subst 16684 16856 16809 16908 16914
subst 16684 16809 16687 16853 16915
subst 16684 16687 16688 16806 16916
subst 16678 118 17 16683 16917
subst 16668 552 132 16673 16918
mp 16664 16665 16919
intro 16920
mp 16661 1968 16921
intro 16922
gen 16923
mp 121 1968 16924
intro 16925
dne 16926
mp 16656 1968 16927
intro 16928
gen 16929
mp 136 1968 16930
intro 16931
dne 16932
intro 16933
intro 16934
gen 16935
gen 16936
gen 16937
gen 16938
mp 163 16651 16939
intro 16940
+ 5786 1
= 16942 138
imp 16943 89
all 16944
imp 16945 89
+ 1131 1
= 16947 5786
imp 16948 89
all 16949
imp 16950 89
+ 5786 8
= 16952 138
spec 16949 8 1968
+ 1131 18
= 16955 5823
+ 10662 1
= 16955 16957
= 16955 1
+ 5 5849
+ 1 16960
+ 552 118
+ 10662 5876
= 1 16963
= 16963 1
+ 16692 5823
+ 16694 16020
= 16967 1
+ 1 5849
+ 5 16969
spec 32 5849 11130
+ 272 5823
+ 5 16972
+ 589 16020
+ 17 16974
= 16975 25
= 16974 1
+ 1 5786
+ 5 1131
= 16979 8
spec 10975 117 10976
refl 16978
law 16982
subst 16980 5786 5849 16981 16983
+ 596 8
+ 5 1816
= 16985 16986
all 16987
spec 34 272 1968
spec 16988 1 16989
spec 5814 117 16990
subst 16977 16978 16969 16984 16991
refl 16973
law 16993
subst 16976 16972 16969 16992 16994
+ 16694 1
+ 17 1493
= 16996 16997
spec 10774 272 10775
spec 16998 5823 16999
subst 16968 16973 16970 16995 17000
subst 16968 16970 16961 16971 17001
+ 16692 118
+ 16694 5876
= 17004 16996
refl 17003
law 17006
subst 17005 118 5823 16098 17007
+ 1 5876
= 16963 17009
refl 16962
law 17011
subst 17010 552 16692 16800 17012
subst 16965 17003 16966 17008 17013
subst 16965 16966 16961 17002 17014
subst 16964 16962 16961 17015 17012
+ 5849 13
+ 132 589
+ 17018 10825
= 17019 1
+ 1 16692
+ 117 17021
+ 5 16694
+ 132 17023
= 17024 1
+ 117 16692
+ 1 17026
+ 132 16694
+ 5 17028
= 17029 8
+ 132 25
= 17031 16603
spec 11272 5 11273
spec 17032 272 17033
refl 17027
law 17035
subst 17030 17026 16960 17034 17036
spec 5859 16692 11280
subst 17025 17027 16961 17037 17038
+ 272 13
+ 117 17040
+ 589 10825
+ 132 17042
= 17043 133
= 17042 1
+ 1 552
+ 5 10662
= 17047 8
refl 17046
law 17049
subst 17048 552 16692 16800 17050
spec 5814 5 16990
subst 17045 17046 17021 17051 17052
refl 17041
law 17054
subst 17044 17040 17021 17053 17055
+ 17018 1
+ 132 1493
= 17057 17058
+ 552 1
= 17060 11269
all 17061
spec 23 117 1968
spec 17062 272 17063
spec 17059 13 17064
subst 17020 17041 17022 17056 17065
subst 17020 17022 16961 17039 17066
+ 5849 8
+ 17018 18
= 17069 17057
refl 17068
law 17071
subst 17070 8 13 11072 17072
+ 1 18
= 16955 17074
refl 16952
law 17076
subst 17075 5786 5849 16981 17077
subst 16959 17068 17017 17073 17078
subst 16959 17017 16961 17067 17079
subst 16959 16961 16962 17016 17080
subst 16958 118 17 16683 17081
subst 16956 552 132 16673 17082
mp 16953 16954 17083
intro 17084
mp 16951 1968 17085
intro 17086
gen 17087
mp 121 1968 17088
intro 17089
dne 17090
mp 16946 1968 17091
intro 17092
gen 17093
mp 136 1968 17094
intro 17095
dne 17096
intro 17097
intro 17098
gen 17099
gen 17100
gen 17101
gen 17102
mp 150 16941 17103
intro 17104
= 5857 17
spec 3233 8 1968
+ 272 18
= 17108 1
= 17108 13
= 1 8285
subst 17111 5876 117 1968 8407
refl 117
law 17113
subst 1882 117 5876 17112 17114
+ 1 16020
+ 8285 5
= 1 17117
= 17117 1
+ 8575 5
= 17120 1
+ 5 9646
spec 32 132 11130
+ 17 552
= 17124 25
spec 5803 1 5804
refl 5858
law 17127
subst 17125 133 9646 17126 17128
+ 8575 1
+ 17 1334
= 17130 17131
spec 10774 132 10775
spec 17132 1 17133
subst 17121 5858 17122 17129 17134
subst 17121 17122 17116 17123 17135
= 17117 13
spec 5803 5 5804
refl 5877
law 17139
subst 17137 5876 16020 17138 17140
subst 17119 16625 17116 17136 17141
subst 17118 5877 17116 17142 17140
+ 132 13
+ 272 10825
= 17145 1
+ 5 8285
= 17147 8
refl 17009
law 17149
subst 17148 5876 16020 17138 17150
spec 5815 1 5816
spec 11271 5 17152
subst 17146 17009 17116 17151 17153
= 17108 1334
refl 5857
law 17156
subst 17155 8 13 11072 17157
subst 17109 17144 17116 17154 17158
subst 17109 17116 5877 17143 17159
subst 17110 5876 117 17115 17160
subst 17109 118 17 16683 17161
mp 17106 17107 17162
intro 17163
mp 3235 1968 17164
intro 17165
gen 17166
mp 121 1968 17167
intro 17168
dne 17169
mp 1319 1968 17170
intro 17171
gen 17172
mp 121 1968 17173
intro 17174
dne 17175
intro 17176
intro 17177
gen 17178
gen 17179
gen 17180
mp 131 17105 17181
intro 17182
= 13407 1
spec 111 0 1968
= 5576 1
subst 17186 5 1 1968 13411
mp 17184 17185 17187
intro 17188
intro 17189
gen 17190
gen 17191
mp 116 17183 17192
intro 17193
= 13432 198
spec 105 51 1968
= 1 6
subst 17197 198 309 13451 16418
subst 13436 309 198 17198 13434
mp 17195 17196 17199
intro 17200
gen 17201
mp 108 17194 17202
intro 17203
spec 100 1 1968
spec 3 1 1968
mp 3 17205 17206
intro 17207
gen 17208
mp 103 17204 17209
intro 17210
= 13437 1
spec 95 0 1968
mp 17212 17213 13441
intro 17214
gen 17215
mp 98 17211 17216
intro 17217
spec 90 1 1968
mp 56 17219 11405
intro 17220
gen 17221
mp 93 17218 17222
intro 17223
* 69 198
* 17 226
= 17225 17226
imp 84 17227
all 17228
* 59 0
* 1 0
* 5 17231
= 17230 17232
ind 84
* 69 0
= 17235 1
* 5 0
= 2573 70
= 1 17237
mul0 1
law 17240
refl 17231
law 17242
subst 17239 17231 0 17241 17243
refl 17237
law 17245
subst 17238 0 17231 17244 17246
= 1 2573
mul0 5
law 17249
subst 17248 17237 0 17250 17246
subst 2345 17237 17232 17247 17251
mul0 59
law 17253
subst 17236 0 17232 17252 17254
mp 17233 17234 17255
* 426 6
= 17257 1
+ 82 69
* 426 5
+ 17260 426
= 17261 1
+ 83 69
+ 14099 426
= 17264 1
+ 59 5
* 17 17266
+ 69 17
* 117 17268
= 17269 331
= 1 15994
mulS 5 1
law 17272
refl 226
law 17274
subst 17271 226 17266 17273 17275
refl 17267
law 17277
subst 17270 17266 226 17276 17278
= 1 17269
+ 69 1
* 117 17281
+ 14099 331
= 17282 17283
spec 11687 59 11688
spec 17284 5 17285
subst 17280 17267 17263 17286 17278
subst 17265 17267 17226 17279 17287
= 17261 13190
refl 17259
law 17290
subst 17289 82 83 1968 17291
subst 17262 17263 17226 17288 17292
mulS 69 1
law 17294
subst 17258 17259 17226 17293 17295
intro 17296
gen 17297
mp 17229 17256 17298
gen 17299
gen 17300
mp 87 17224 17301
intro 17302
+ 117 17
* 17304 5
= 17305 1
* 1 18
* 5 17304
= 17308 1
+ 1369 64
+ 4909 4003
= 17311 1
+ 70 64
+ 153 4003
= 17314 2511
spec 66 1 1968
spec 65 5 17316
refl 17313
law 17318
subst 17315 64 59 17317 17319
= 17311 16074
spec 65 17 17316
refl 17310
law 17323
subst 17321 1369 70 17322 17324
subst 17312 17313 77 17320 17325
* 5 118
+ 4909 59
= 17327 17328
spec 73 17 10920
spec 17329 5 17330
subst 17309 17310 77 17326 17331
* 17304 1
* 1 17304
= 17333 17334
spec 66 18 1968
spec 17335 1 17336
subst 17306 17307 77 17332 17337
gen 17338
gen 17339
gen 17340
mp 81 17303 17341
intro 17342
* 17 16199
+ 69 225
= 17344 17345
imp 72 17346
all 17347
* 5 13437
+ 59 17237
= 17349 17350
ind 72
* 17 13407
= 17353 1
= 69 1
+ 59 0
+ 69 0
= 17357 17281
refl 17356
law 17359
subst 17358 0 17237 17251 17360
= 1 17357
add0 59
law 17363
subst 17362 17356 59 17364 17360
subst 17355 17356 17350 17361 17365
= 17353 70
refl 17349
law 17368
subst 17367 13437 1 13441 17369
subst 17354 59 17350 17366 17370
mp 17351 17352 17371
* 117 16215
= 17373 1
* 17 9
* 117 16213
= 17376 1
+ 68 17
* 117 18
+ 17379 117
= 17380 1
+ 71 17
+ 426 153
+ 17383 117
= 17384 1
+ 70 17
+ 69 17386
+ 153 117
+ 426 17388
+ 426 1
= 17389 17390
mulS 17 1
law 17392
subst 15915 225 17386 17393 15917
refl 17387
law 17395
subst 17391 17386 225 17394 17396
+ 17383 1
+ 426 2511
= 17398 17399
+ 4887 5
+ 17401 1
+ 4887 8
= 17402 17403
all 17404
spec 23 69 1968
spec 17405 70 17406
spec 17400 17 17407
subst 17385 17387 17345 17397 17408
= 17380 5823
refl 17378
law 17411
subst 17410 68 71 1968 17412
subst 17381 17382 17345 17409 17413
mulS 17 8
law 17415
subst 17377 17378 17345 17414 17416
= 17373 331
refl 17344
law 17419
subst 17418 16199 9 16218 17420
subst 17374 17375 17345 17417 17421
intro 17422
gen 17423
mp 17348 17372 17424
gen 17425
gen 17426
mp 75 17343 17427
intro 17428
= 226 14959
imp 65 17430
all 17431
= 17231 48
ind 65
= 17237 1
subst 2496 48 0 2494 2498
subst 17435 0 48 17436 17241
mp 17433 17434 17437
= 15994 1
= 17268 1
+ 64 5
* 6 17
= 1 17442
spec 62 1 1968
spec 61 5 17444
refl 14959
law 17446
subst 17443 14959 17441 17445 17447
= 17268 42
refl 17266
law 17450
subst 17449 59 64 1968 17451
subst 17440 17441 14959 17448 17452
subst 17439 17266 14959 17453 17273
intro 17454
gen 17455
mp 17432 17438 17456
gen 17457
mp 67 17429 17458
intro 17459
* 6 198
+ 226 198
= 17461 17462
imp 61 17463
all 17464
+ 17231 0
= 15082 17466
ind 61
= 15086 1
+ 17237 0
= 1 17470
add0 17231
law 17472
refl 17466
law 17474
subst 17471 17466 17231 17473 17475
subst 2345 17231 17466 17476 17244
subst 17469 0 17466 17477 15090
mp 17467 17468 17478
* 173 6
= 17480 1
+ 13660 173
= 17482 1
+ 60 6
+ 69 5
+ 17485 173
= 17486 1
+ 60 5
s 17488
+ 17485 17
s 17490
= 17491 1
+ 17266 1
s 17493
+ 17268 5
s 17495
= 17496 1
+ 17266 198
+ 17268 6
= 17499 16443
refl 17498
law 17501
subst 17500 17266 226 17276 17502
= 1 17499
addS 17266 1
law 17505
subst 17504 17498 17494 17506 17502
subst 17497 17498 17462 17503 17507
= 17491 198
+ 17485 1
+ 17281 5
= 17510 17511
+ 522 1
+ 17390 5
= 17513 17514
all 17515
spec 29 59 1968
spec 17516 1 17517
spec 17512 5 17518
refl 17489
law 17520
subst 17509 17488 17493 17519 17521
subst 17492 17494 17462 17508 17522
addS 60 5
law 17524
subst 17487 17489 17462 17523 17525
= 17482 16447
subst 17527 58 60 1968 15210
subst 17483 17484 17462 17526 17528
mulS 6 1
law 17530
subst 17481 15208 17462 17529 17531
intro 17532
gen 17533
mp 17465 17479 17534
gen 17535
mp 63 17460 17536
intro 17537
* 51 198
= 17539 198
imp 56 17540
all 17541
* 51 0
= 17543 0
ind 56
mul0 51
law 17546
mp 17544 17545 17547
* 51 6
= 17549 1
+ 55 51
+ 238 51
= 17552 1
+ 55 0
s 17554
+ 238 0
s 17556
= 17557 1
s 55
= 239 198
refl 17559
law 17561
subst 17560 55 1 1968 17562
= 17557 198
add0 55
law 17565
refl 17555
law 17567
subst 17564 17554 55 17566 17568
subst 17558 17559 198 17563 17569
addS 55 0
law 17571
subst 17553 17555 198 17570 17572
mulS 51 1
law 17574
subst 17550 17551 198 17573 17575
intro 17576
gen 17577
mp 17542 17548 17578
mp 57 17538 17579
intro 17580
= 10867 1
+ 17231 1
+ 17237 5
= 17584 1
= 17584 13
refl 17583
law 17587
subst 17586 17231 0 17241 17588
subst 17585 2 1 17206 17589
mulS 1 0
law 17591
subst 17582 17583 1 17590 17592
gen 17593
mp 54 17581 17594
intro 17595
* 0 198
= 17597 0
imp 49 17598
all 17599
* 0 0
= 17601 0
ind 49
mul0 0
law 17604
mp 17602 17603 17605
* 0 6
= 17607 1
+ 48 0
+ 2495 0
= 17610 1
add0 48
law 17612
subst 17611 48 0 1968 17613
mulS 0 1
law 17615
subst 17608 17609 0 17614 17616
intro 17617
gen 17618
mp 17600 17606 17619
mp 50 17596 17620
intro 17621
= 118 25
imp 17623 6322
= 133 8
imp 17625 2957
all 17626
spec 40 17 1968
spec 17627 5 17628
spec 17624 1 17629
= 140 1
= 16500 1
spec 14 5 13433
subst 17632 13 8 17633 1968
subst 17631 42 8 17634 16536
mp 36 17630 17635
intro 17636
gen 17637
gen 17638
gen 17639
mp 47 17622 17640
intro 17641
+ 17 198
= 17643 16199
imp 17644 37
imp 38 17645
all 17646
= 13407 13437
imp 17648 109
ind 38
subst 17186 13437 1 13441 1968
subst 2437 13407 1 17651 16459
intro 17652
mp 17649 17650 17653
= 16495 9
inj 25 8
law 17656
+ 117 6
= 17658 1
subst 17659 16199 9 16218 1968
= 1 17658
addS 17 1
law 17662
refl 17643
law 17664
subst 17661 17643 16495 17663 17665
subst 16498 17643 9 17660 17666
mp 17655 17657 17667
mp 36 1968 17668
intro 17669
intro 17670
gen 17671
mp 17647 17654 17672
gen 17673
gen 17674
mp 41 17642 17675
intro 17676
+ 117 18
= 17678 1
+ 17304 5
= 17680 1
+ 10825 1
+ 17 117
+ 17683 1
= 17684 11538
spec 10774 17 10775
spec 17685 1 17686
= 17680 13
spec 5824 5 5825
refl 19
law 17690
subst 17688 18 10825 17689 17691
subst 17681 17682 31 17687 17692
= 1 17680
+ 17304 1
= 17695 11537
spec 5879 5 5880
spec 17696 1 17697
subst 17694 19 20 17698 17691
subst 17679 19 31 17693 17699
gen 17700
gen 17701
gen 17702
mp 35 17677 17703
intro 17704
+ 17 13
+ 140 17
= 1 17707
spec 5879 1 5880
spec 10773 5 17709
refl 26
law 17711
subst 17708 26 17706 17710 17712
= 17678 118
refl 20
law 17715
subst 17714 8 13 11072 17716
subst 17679 17706 26 17713 17717
subst 17681 20 26 17718 17698
gen 17719
gen 17720
gen 17721
mp 30 17705 17722
intro 17723
+ 18 198
+ 17 16199
= 17725 17726
imp 21 17727
all 17728
+ 8 0
+ 5 13437
= 17730 17731
ind 21
+ 18 0
= 17734 1
= 18 25
= 1 13407
refl 13437
law 17738
subst 17737 13437 1 13441 17739
refl 8
law 17741
subst 17736 1 13437 17740 17742
add0 8
law 17744
subst 17735 8 17731 17743 17745
mp 17732 17733 17746
+ 17304 6
= 17748 1
s 19
s 17680
= 17751 1
s 20
s 17678
= 17754 1
+ 17 9
+ 117 16213
= 17757 118
refl 17756
law 17759
subst 17758 9 16199 16221 17760
= 1 17757
addS 17 8
law 17763
subst 17762 17756 17753 17764 17760
subst 17755 17756 17726 17761 17765
= 17751 198
refl 17750
law 17768
subst 17767 19 20 1968 17769
subst 17752 17753 17726 17766 17770
addS 18 1
law 17772
subst 17749 17750 17726 17771 17773
intro 17774
gen 17775
mp 17729 17747 17776
gen 17777
gen 17778
mp 24 17724 17779
intro 17780
= 16199 13379
imp 14 17782
all 17783
= 13437 2
ind 14
+ 0 5
= 1 17787
refl 2
law 17789
subst 17788 2 1 17206 17790
subst 17184 1 2 17791 13441
mp 17785 17786 17792
s 13
= 1 13382
spec 11 1 1968
spec 10 5 17796
subst 17795 13379 17794 17797 13453
= 16213 198
refl 9
law 17800
subst 17799 8 13 1968 17801
subst 16214 17794 13379 17798 17802
subst 16455 9 13379 17803 16218
intro 17804
gen 17805
mp 17784 17793 17806
gen 17807
mp 16 17781 17808
intro 17809
+ 6 198
s 16199
= 17811 17812
imp 10 17813
all 17814
+ 198 0
= 17816 13438
ind 10
+ 6 0
= 17819 1
subst 16399 1 13437 17740 16418
add0 198
law 17822
subst 17820 198 13438 17821 17823
mp 17817 17818 17824
+ 173 6
= 17826 1
s 7
s 13385
= 17829 1
s 9
s 16213
= 17832 198
refl 17831
law 17834
subst 17833 9 16199 16221 17835
= 17829 198
refl 17828
law 17838
subst 17837 7 9 1968 17839
subst 17830 17831 17812 17836 17840
addS 6 1
law 17842
subst 17827 17828 17812 17841 17843
intro 17844
gen 17845
mp 17815 17825 17846
gen 17847
mp 12 17810 17848
intro 17849
+ 0 198
= 17851 198
imp 3 17852
all 17853
+ 0 0
= 17855 0
ind 3
add0 0
law 17858
mp 17856 17857 17859
+ 0 6
= 17861 1
s 2
s 17787
= 17864 198
refl 17863
law 17866
subst 17865 2 1 1968 17867
addS 0 1
law 17869
subst 17862 17863 198 17868 17870
intro 17871
gen 17872
mp 17854 17860 17873
mp 4 17850 17874"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 10 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → False) → (n3 = 0))) → (n3 = n1)))))))) :=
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
