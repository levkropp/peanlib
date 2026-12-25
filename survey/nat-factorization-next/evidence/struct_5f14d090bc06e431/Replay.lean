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
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n5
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
v n3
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
v n2
* 3 38
+ 44 1
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
s 43
+ 53 3
v n9
= 54 55
imp 56 7
all 57
imp 58 7
s 11
+ 60 3
* 53 32
s 62
= 61 63
imp 64 7
all 65
imp 66 7
* 3 63
+ 68 11
= 5 69
imp 70 7
all 71
imp 72 7
imp 73 7
imp 67 74
imp 75 7
v n10
* 11 77
s 78
+ 79 3
s 53
* 81 32
s 82
= 80 83
imp 84 7
all 85
imp 86 7
* 3 83
+ 88 78
= 5 89
imp 90 7
all 91
imp 92 7
imp 93 7
imp 87 94
imp 95 7
imp 76 96
imp 59 97
all 98
all 99
s 32
+ 101 3
v n7
s 103
* 104 11
s 105
= 102 106
imp 107 7
all 108
imp 109 7
* 3 106
+ 111 32
= 43 112
imp 113 7
all 114
imp 115 7
imp 116 7
imp 110 117
imp 118 7
imp 119 7
imp 100 120
imp 121 7
imp 122 7
imp 52 123
imp 124 7
imp 125 7
all 126
imp 127 7
imp 128 7
all 129
imp 130 7
* 3 11
v n6
= 132 133
imp 134 7
imp 131 135
imp 136 7
imp 137 7
all 138
imp 139 7
= 4 13
imp 141 7
all 142
imp 143 7
imp 35 7
* 13 3
= 146 11
imp 147 7
all 148
imp 149 7
imp 150 7
imp 145 151
imp 144 152
imp 153 7
imp 140 154
imp 155 7
imp 156 7
imp 36 157
imp 158 7
imp 159 7
imp 34 160
imp 161 7
imp 162 7
all 163
imp 164 7
imp 26 165
imp 26 7
= 43 0
imp 167 168
imp 169 7
imp 166 170
imp 171 7
= 54 103
imp 173 7
all 174
imp 175 7
v n8
* 11 177
s 178
+ 179 3
= 180 83
imp 181 7
all 182
imp 183 7
+ 88 178
= 5 185
imp 186 7
all 187
imp 188 7
imp 189 7
imp 184 190
imp 191 7
imp 76 192
imp 176 193
all 194
all 195
s 5
+ 197 3
s 13
* 199 11
s 200
= 198 201
imp 202 7
all 203
imp 204 7
* 3 201
+ 206 5
= 43 207
imp 208 7
all 209
imp 210 7
imp 211 7
imp 205 212
imp 213 7
imp 214 7
imp 196 215
imp 216 7
imp 217 7
imp 52 218
imp 219 7
imp 220 7
all 221
imp 222 7
imp 223 7
all 224
imp 225 7
= 11 0
= 3 0
imp 227 228
+ 1 3
= 230 43
imp 231 7
all 232
imp 233 7
= 61 32
imp 235 7
all 236
imp 237 7
* 43 11
+ 239 3
= 240 13
imp 241 7
imp 238 242
imp 243 7
imp 244 7
all 245
imp 246 7
imp 234 247
imp 248 7
imp 229 249
imp 250 7
imp 251 17
imp 226 252
imp 172 253
all 254
all 255
all 256
all 257
all 258"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 52 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
s 17
+ 155 1
= 156 6
imp 157 80
all 158
imp 159 80
imp 104 160
all 161
all 162
= 7 5
imp 164 80
all 165
imp 166 80
imp 167 80
all 168
= 156 5
imp 170 80
all 171
imp 172 80
imp 100 80
imp 173 174
all 175
all 176
= 1 0
imp 178 80
s 1
= 5 180
imp 181 80
all 182
imp 183 80
imp 179 184
all 185
imp 104 80
= 8 17
imp 188 80
all 189
imp 190 80
imp 187 191
all 192
all 193
imp 174 173
imp 104 195
all 196
all 197
imp 191 100
imp 104 199
all 200
all 201
= 7 17
imp 203 80
all 204
imp 205 80
imp 187 206
all 207
all 208
s 123
+ 210 1
v n5
s 212
= 211 213
imp 214 80
all 215
imp 216 80
* 210 5
+ 218 108
= 219 212
* 210 1
+ 221 17
= 222 212
imp 223 191
imp 220 224
imp 217 225
all 226
all 227
all 228
all 229
all 230
all 231
s 108
= 156 233
imp 234 80
all 235
imp 236 80
* 233 1
+ 238 17
= 239 123
imp 240 80
all 241
imp 242 80
imp 243 80
imp 237 244
imp 245 80
= 7 233
imp 247 80
all 248
imp 249 80
+ 238 5
= 251 123
imp 252 80
all 253
imp 254 80
imp 255 80
imp 250 256
imp 257 80
imp 258 100
imp 246 259
all 260
all 261
all 262
all 263
* 155 108
s 265
= 7 266
imp 267 80
all 268
imp 269 80
* 1 266
+ 271 5
= 123 272
imp 273 80
all 274
imp 275 80
imp 276 80
imp 270 277
imp 278 80
* 266 1
+ 280 5
= 281 123
imp 282 80
all 283
imp 284 80
imp 285 80
imp 270 286
imp 287 80
imp 279 288
all 289
all 290
all 291
all 292
* 233 123
s 294
= 156 295
imp 296 80
all 297
imp 298 80
* 1 295
+ 300 17
= 212 301
imp 302 80
all 303
imp 304 80
imp 305 80
imp 299 306
imp 307 80
= 7 295
imp 309 80
all 310
imp 311 80
+ 300 5
= 212 313
imp 314 80
all 315
imp 316 80
imp 317 80
imp 312 318
imp 319 80
imp 320 100
imp 308 321
all 322
all 323
all 324
all 325
all 326
s 51
+ 328 1
* 51 5
s 330
= 329 331
imp 332 80
all 333
imp 334 80
* 1 331
+ 336 51
= 17 337
imp 338 80
all 339
imp 340 80
imp 341 80
imp 335 342
imp 343 80
= 156 0
imp 345 80
all 346
imp 347 80
v n6
* 5 349
s 350
+ 351 1
s 155
* 353 108
s 354
= 352 355
imp 356 80
all 357
imp 358 80
* 1 355
+ 360 350
= 123 361
imp 362 80
all 363
imp 364 80
imp 365 80
imp 359 366
imp 367 80
imp 279 368
imp 348 369
all 370
all 371
+ 233 1
= 373 331
imp 374 80
all 375
imp 376 80
+ 336 108
= 17 378
imp 379 80
all 380
imp 381 80
imp 382 80
imp 377 383
imp 384 80
imp 385 80
imp 372 386
imp 387 80
imp 388 80
imp 344 389
imp 390 80
imp 391 80
all 392
imp 393 80
imp 394 80
all 395
imp 396 80
= 1 51
imp 397 398
all 399
all 400
+ 51 1
= 402 6
imp 403 80
all 404
imp 405 80
all 406
= 251 17
imp 408 80
all 409
imp 410 80
imp 411 80
imp 250 412
imp 413 80
imp 414 80
all 415
imp 416 80
all 417
all 418
imp 288 279
all 420
all 421
all 422
all 423
imp 279 80
all 425
imp 426 80
all 427
all 428
all 429
s 349
= 156 431
imp 432 80
all 433
imp 434 80
v n7
* 5 436
s 437
+ 438 1
= 439 355
imp 440 80
all 441
imp 442 80
+ 360 437
= 123 444
imp 445 80
all 446
imp 447 80
imp 448 80
imp 443 449
imp 450 80
imp 279 451
imp 435 452
all 453
all 454
s 210
* 456 5
s 457
= 373 458
imp 459 80
all 460
imp 461 80
* 1 458
+ 463 108
= 17 464
imp 465 80
all 466
imp 467 80
imp 468 80
imp 462 469
imp 470 80
imp 471 80
imp 455 472
imp 473 80
imp 474 80
imp 344 475
imp 476 80
imp 477 80
all 478
imp 479 80
imp 480 80
all 481
imp 482 80
= 156 436
imp 484 80
all 485
imp 486 80
v n8
* 5 488
s 489
+ 490 1
= 491 355
imp 492 80
all 493
imp 494 80
+ 360 489
= 123 496
imp 497 80
all 498
imp 499 80
imp 500 80
imp 495 501
imp 502 80
imp 279 503
imp 487 504
all 505
all 506
* 213 5
s 508
= 373 509
imp 510 80
all 511
imp 512 80
* 1 509
+ 514 108
= 17 515
imp 516 80
all 517
imp 518 80
imp 519 80
imp 513 520
imp 521 80
imp 522 80
imp 507 523
imp 524 80
imp 525 80
imp 344 526
imp 527 80
imp 528 80
all 529
imp 530 80
imp 531 80
all 532
imp 533 80
* 1 108
= 5 535
imp 536 80
imp 534 537
imp 538 80
imp 539 80
all 540
imp 541 80
imp 483 542
all 543
all 544
all 545
= 211 509
imp 547 80
all 548
imp 549 80
+ 514 123
= 17 551
imp 552 80
all 553
imp 554 80
imp 555 80
imp 550 556
imp 557 80
imp 558 80
imp 507 559
imp 560 80
imp 561 80
imp 344 562
imp 563 80
imp 564 80
all 565
imp 566 80
imp 567 80
all 568
imp 569 80
imp 534 100
imp 570 571
all 572
all 573
all 574
all 575
+ 212 1
= 577 51
imp 578 80
all 579
imp 580 80
= 17 0
imp 581 582
= 108 0
imp 584 582
= 156 488
imp 586 80
all 587
imp 588 80
v n10
* 5 590
s 591
+ 592 1
= 593 355
imp 594 80
all 595
imp 596 80
+ 360 591
= 123 598
imp 599 80
all 600
imp 601 80
imp 602 80
imp 597 603
imp 604 80
imp 279 605
imp 589 606
all 607
all 608
* 431 5
s 610
= 373 611
imp 612 80
all 613
imp 614 80
* 1 611
+ 616 108
= 17 617
imp 618 80
all 619
imp 620 80
imp 621 80
imp 615 622
imp 623 80
imp 624 80
imp 609 625
imp 626 80
imp 627 80
imp 344 628
imp 629 80
imp 630 80
all 631
imp 632 80
imp 633 80
all 634
imp 635 80
* 1 17
= 637 123
imp 638 80
imp 636 639
imp 640 80
imp 641 80
all 642
imp 643 80
= 329 212
imp 645 80
all 646
imp 647 80
imp 584 80
* 212 1
= 650 17
imp 651 80
all 652
imp 653 80
imp 654 80
imp 649 655
imp 648 656
imp 657 80
imp 644 658
imp 659 80
imp 660 80
imp 585 661
imp 662 80
imp 663 80
imp 583 664
imp 665 80
v n9
* 5 667
s 668
+ 669 1
= 670 355
imp 671 80
all 672
imp 673 80
+ 360 668
= 123 675
imp 676 80
all 677
imp 678 80
imp 679 80
imp 674 680
imp 681 80
imp 279 682
imp 487 683
all 684
all 685
imp 686 523
imp 687 80
imp 688 80
imp 344 689
imp 690 80
imp 691 80
all 692
imp 693 80
imp 694 80
all 695
imp 696 80
= 61 108
imp 697 698
imp 666 699
all 700
all 701
all 702
all 703
all 704
= 329 108
imp 706 80
all 707
imp 708 80
= 56 123
imp 710 80
all 711
imp 712 80
imp 398 80
= 1 108
imp 714 715
imp 713 716
all 717
imp 718 80
imp 709 719
imp 720 80
= 124 51
imp 722 80
all 723
imp 724 80
imp 725 582
= 123 0
imp 727 582
imp 589 683
all 729
all 730
imp 731 625
imp 732 80
imp 733 80
imp 344 734
imp 735 80
imp 736 80
all 737
imp 738 80
imp 739 80
all 740
imp 741 80
= 61 212
imp 743 80
imp 742 744
imp 745 80
imp 746 80
all 747
imp 748 80
= 329 123
imp 750 80
all 751
imp 752 80
imp 727 80
* 123 1
= 755 5
imp 756 80
all 757
imp 758 80
imp 759 80
imp 754 760
imp 753 761
imp 762 80
imp 749 763
imp 764 80
imp 765 80
imp 728 766
imp 767 80
imp 768 80
imp 726 769
imp 770 80
imp 771 80
all 772
imp 773 80
imp 721 774
imp 721 80
= 5 0
imp 776 777
imp 778 80
imp 775 779
imp 780 80
= 156 349
imp 782 80
all 783
imp 784 80
imp 785 452
all 786
all 787
s 218
= 373 789
imp 790 80
all 791
imp 792 80
* 1 789
+ 794 108
= 17 795
imp 796 80
all 797
imp 798 80
imp 799 80
imp 793 800
imp 801 80
imp 802 80
imp 788 803
imp 804 80
imp 805 80
imp 344 806
imp 807 80
imp 808 80
all 809
imp 810 80
imp 811 80
all 812
imp 813 80
imp 814 713
imp 781 815
all 816
all 817
all 818
all 819
= 402 5
imp 821 80
all 822
imp 823 80
imp 824 184
all 825
= 373 212
imp 827 80
all 828
imp 829 80
* 123 108
+ 831 17
= 832 212
imp 833 80
imp 830 834
imp 835 80
= 7 212
imp 837 80
all 838
imp 839 80
* 123 5
+ 841 1
= 842 212
imp 843 80
imp 840 844
imp 845 80
= 108 5
= 17 1
imp 848 80
imp 847 849
imp 850 80
imp 846 851
imp 836 852
all 853
all 854
all 855
all 856
all 857
all 858
imp 582 777
= 402 108
imp 861 80
all 862
imp 863 80
= 7 123
imp 865 80
all 866
imp 867 80
* 108 17
+ 869 1
= 870 123
imp 871 80
imp 868 872
imp 873 80
imp 874 80
all 875
imp 876 80
imp 864 877
imp 878 80
imp 860 879
imp 880 80
imp 582 178
+ 144 1
= 883 123
imp 884 80
imp 868 885
imp 886 80
imp 887 80
all 888
imp 889 80
imp 864 890
imp 891 80
imp 882 892
imp 893 80
imp 894 100
imp 881 895
all 896
all 897
all 898
all 899
= 7 108
imp 901 80
all 902
imp 903 80
+ 66 1
= 905 108
imp 906 80
imp 904 907
imp 908 80
imp 909 881
all 910
all 911
all 912
all 913
= 402 17
imp 915 80
all 916
imp 917 80
= 402 66
imp 919 80
all 920
imp 921 80
imp 824 922
imp 918 923
all 924
all 925
imp 814 824
all 927
all 928
imp 824 929
all 930
imp 781 927
all 932
all 933
all 934
all 935
= 56 212
imp 937 80
all 938
imp 939 80
= 1 123
imp 714 941
imp 940 942
all 943
imp 944 80
imp 753 945
imp 946 80
imp 581 584
= 212 0
imp 949 584
= 156 667
imp 951 80
all 952
imp 953 80
imp 954 606
all 955
all 956
s 436
* 958 5
s 959
= 373 960
imp 961 80
all 962
imp 963 80
* 1 960
+ 965 108
= 17 966
imp 967 80
all 968
imp 969 80
imp 970 80
imp 964 971
imp 972 80
imp 973 80
imp 957 974
imp 975 80
imp 976 80
imp 344 977
imp 978 80
imp 979 80
all 980
imp 981 80
imp 982 80
all 983
imp 984 80
= 61 349
imp 986 80
imp 985 987
imp 988 80
imp 989 80
all 990
imp 991 80
imp 949 80
= 650 5
imp 994 80
all 995
imp 996 80
imp 997 80
imp 993 998
imp 648 999
imp 1000 80
imp 992 1001
imp 1002 80
imp 1003 80
imp 950 1004
imp 1005 80
imp 1006 80
imp 948 1007
imp 1008 80
imp 1009 80
all 1010
imp 1011 80
imp 947 1012
imp 947 80
imp 1014 582
imp 1015 80
imp 1013 1016
imp 1017 80
imp 777 178
= 905 212
imp 1020 80
imp 904 1021
imp 1022 80
imp 1023 80
all 1024
imp 1025 80
imp 918 1026
imp 1027 80
imp 1019 1028
imp 1029 80
imp 1030 710
imp 570 1031
imp 1018 1032
all 1033
all 1034
all 1035
all 1036
all 1037
= 61 123
hyp
spec 938 5 1040
* 5 17
= 1042 1
= 56 349
imp 1044 80
all 1045
imp 1046 80
= 1 212
imp 714 1048
imp 1047 1049
all 1050
imp 1051 80
imp 648 1052
imp 1053 80
+ 349 1
= 1055 51
imp 1056 80
all 1057
imp 1058 80
imp 1059 727
= 349 0
imp 1061 727
= 156 590
imp 1063 80
all 1064
imp 1065 80
v n11
* 5 1067
s 1068
+ 1069 1
= 1070 355
imp 1071 80
all 1072
imp 1073 80
+ 360 1068
= 123 1075
imp 1076 80
all 1077
imp 1078 80
imp 1079 80
imp 1074 1080
imp 1081 80
imp 279 1082
imp 1066 1083
all 1084
all 1085
s 488
* 1087 5
s 1088
= 373 1089
imp 1090 80
all 1091
imp 1092 80
* 1 1089
+ 1094 108
= 17 1095
imp 1096 80
all 1097
imp 1098 80
imp 1099 80
imp 1093 1100
imp 1101 80
imp 1102 80
imp 1086 1103
imp 1104 80
imp 1105 80
imp 344 1106
imp 1107 80
imp 1108 80
all 1109
imp 1110 80
imp 1111 80
all 1112
imp 1113 80
= 61 436
imp 1115 80
imp 1114 1116
imp 1117 80
imp 1118 80
all 1119
imp 1120 80
= 329 349
imp 1122 80
all 1123
imp 1124 80
imp 1061 80
* 349 1
= 1127 5
imp 1128 80
all 1129
imp 1130 80
imp 1131 80
imp 1126 1132
imp 1125 1133
imp 1134 80
imp 1121 1135
imp 1136 80
imp 1137 80
imp 1062 1138
imp 1139 80
imp 1140 80
imp 1060 1141
imp 1142 80
imp 1143 80
all 1144
imp 1145 80
imp 1054 1146
imp 1054 80
imp 1148 584
imp 1149 80
imp 1147 1150
imp 1151 80
+ 213 1
= 1153 611
imp 1154 80
all 1155
imp 1156 80
+ 616 212
= 17 1158
imp 1159 80
all 1160
imp 1161 80
imp 1162 80
imp 1157 1163
imp 1164 80
imp 1165 80
imp 731 1166
imp 1167 80
imp 1168 80
imp 344 1169
imp 1170 80
imp 1171 80
all 1172
imp 1173 80
imp 1174 80
all 1175
imp 1176 80
= 883 349
imp 1178 80
imp 868 1179
imp 1180 80
imp 1181 80
all 1182
imp 1183 80
imp 864 1184
imp 1185 80
imp 882 1186
imp 1187 80
= 67 212
imp 1188 1189
imp 1177 1190
imp 1152 1191
= 56 436
imp 1193 80
all 1194
imp 1195 80
= 1 349
imp 714 1197
imp 1196 1198
all 1199
imp 1200 80
imp 1125 1201
imp 1202 80
+ 436 1
= 1204 51
imp 1205 80
all 1206
imp 1207 80
imp 1208 949
= 436 0
imp 1210 949
= 156 1067
imp 1212 80
all 1213
imp 1214 80
v n12
* 5 1216
s 1217
+ 1218 1
= 1219 355
imp 1220 80
all 1221
imp 1222 80
+ 360 1217
= 123 1224
imp 1225 80
all 1226
imp 1227 80
imp 1228 80
imp 1223 1229
imp 1230 80
imp 279 1231
imp 1215 1232
all 1233
all 1234
s 667
* 1236 5
s 1237
= 373 1238
imp 1239 80
all 1240
imp 1241 80
* 1 1238
+ 1243 108
= 17 1244
imp 1245 80
all 1246
imp 1247 80
imp 1248 80
imp 1242 1249
imp 1250 80
imp 1251 80
imp 1235 1252
imp 1253 80
imp 1254 80
imp 344 1255
imp 1256 80
imp 1257 80
all 1258
imp 1259 80
imp 1260 80
all 1261
imp 1262 80
= 61 488
imp 1264 80
imp 1263 1265
imp 1266 80
imp 1267 80
all 1268
imp 1269 80
= 329 436
imp 1271 80
all 1272
imp 1273 80
imp 1210 80
* 436 1
= 1276 5
imp 1277 80
all 1278
imp 1279 80
imp 1280 80
imp 1275 1281
imp 1274 1282
imp 1283 80
imp 1270 1284
imp 1285 80
imp 1286 80
imp 1211 1287
imp 1288 80
imp 1289 80
imp 1209 1290
imp 1291 80
imp 1292 80
all 1293
imp 1294 80
imp 1203 1295
imp 1203 80
imp 1297 727
imp 1298 80
imp 1296 1299
imp 1300 80
= 211 960
imp 1302 80
all 1303
imp 1304 80
+ 965 123
= 17 1306
imp 1307 80
all 1308
imp 1309 80
imp 1310 80
imp 1305 1311
imp 1312 80
imp 1313 80
imp 957 1314
imp 1315 80
imp 1316 80
imp 344 1317
imp 1318 80
imp 1319 80
all 1320
imp 1321 80
imp 1322 80
all 1323
imp 1324 80
= 905 436
imp 1326 80
imp 904 1327
imp 1328 80
imp 1329 80
all 1330
imp 1331 80
imp 918 1332
imp 1333 80
imp 1019 1334
imp 1335 80
imp 1336 1044
imp 1325 1337
imp 1301 1338
all 1339
= 56 488
imp 1341 80
all 1342
imp 1343 80
= 1 436
imp 714 1345
imp 1344 1346
all 1347
imp 1348 80
imp 1274 1349
imp 1350 80
+ 488 1
= 1352 51
imp 1353 80
all 1354
imp 1355 80
imp 1356 584
= 488 0
imp 1358 584
v n13
* 5 1360
s 1361
+ 1362 1
= 1363 355
imp 1364 80
all 1365
imp 1366 80
+ 360 1361
= 123 1368
imp 1369 80
all 1370
imp 1371 80
imp 1372 80
imp 1367 1373
imp 1374 80
imp 279 1375
imp 954 1376
all 1377
all 1378
imp 1379 974
imp 1380 80
imp 1381 80
imp 344 1382
imp 1383 80
imp 1384 80
all 1385
imp 1386 80
imp 1387 80
all 1388
imp 1389 80
= 61 667
imp 1391 80
imp 1390 1392
imp 1393 80
imp 1394 80
all 1395
imp 1396 80
= 329 488
imp 1398 80
all 1399
imp 1400 80
imp 1358 80
* 488 1
= 1403 5
imp 1404 80
all 1405
imp 1406 80
imp 1407 80
imp 1402 1408
imp 1401 1409
imp 1410 80
imp 1397 1411
imp 1412 80
imp 1413 80
imp 1359 1414
imp 1415 80
imp 1416 80
imp 1357 1417
imp 1418 80
imp 1419 80
all 1420
imp 1421 80
imp 1351 1422
imp 1351 80
imp 1424 582
imp 1425 80
imp 1423 1426
imp 1427 80
imp 487 1083
all 1429
all 1430
imp 1431 559
imp 1432 80
imp 1433 80
imp 344 1434
imp 1435 80
imp 1436 80
all 1437
imp 1438 80
imp 1439 80
all 1440
imp 1441 80
= 905 488
imp 1443 80
imp 904 1444
imp 1445 80
imp 1446 80
all 1447
imp 1448 80
imp 918 1449
imp 1450 80
imp 1019 1451
imp 1452 80
imp 1453 1193
imp 1442 1454
imp 1428 1455
all 1456
all 1457
= 667 0
imp 1459 584
= 61 590
imp 1461 80
imp 985 1462
imp 1463 80
imp 1464 80
all 1465
imp 1466 80
imp 1459 80
imp 1468 998
imp 648 1469
imp 1470 80
imp 1467 1471
imp 1472 80
imp 1473 80
imp 1460 1474
imp 1475 80
imp 1476 80
imp 948 1477
imp 1478 80
imp 1479 80
all 1480
imp 1481 80
imp 947 1482
imp 1483 1016
imp 1484 80
= 905 667
imp 1486 80
imp 904 1487
imp 1488 80
imp 1489 80
all 1490
imp 1491 80
imp 918 1492
imp 1493 80
imp 1019 1494
imp 1495 80
imp 1496 1341
imp 570 1497
imp 1485 1498
all 1499
all 1500
all 1501
spec 1037 123 1040
spec 1502 108 1503
spec 1458 17 1504
spec 1340 5 1505
spec 1192 1 1506
mp 1018 1507 1040
mp 570 1508 1040
mp 1030 1509 1040
= 1 66
= 67 637
spec 63 5 1040
spec 1512 1 1513
refl 56
law 1515
subst 1511 56 61 1514 1516
subst 1043 56 123 1510 1517
mp 1039 1041 1518
intro 1519
intro 1520
intro 1521
intro 1522
gen 1523
gen 1524
gen 1525
gen 1526
gen 1527
intro 1528
imp 1189 80
all 1530
imp 742 1047
imp 1152 1532
imp 1208 582
imp 1210 582
imp 589 1232
all 1536
all 1537
imp 1538 625
imp 1539 80
imp 1540 80
imp 344 1541
imp 1542 80
imp 1543 80
all 1544
imp 1545 80
imp 1546 80
all 1547
imp 1548 80
imp 1549 1265
imp 1550 80
imp 1551 80
all 1552
imp 1553 80
imp 1554 1284
imp 1555 80
imp 1556 80
imp 1535 1557
imp 1558 80
imp 1559 80
imp 1534 1560
imp 1561 80
imp 1562 80
all 1563
imp 1564 80
imp 1203 1565
imp 1297 777
imp 1567 80
imp 1566 1568
imp 1569 80
imp 785 606
all 1571
all 1572
imp 1573 803
imp 1574 80
imp 1575 80
imp 344 1576
imp 1577 80
imp 1578 80
all 1579
imp 1580 80
imp 1581 80
all 1582
imp 1583 80
imp 1584 1196
imp 1570 1585
all 1586
imp 1358 582
imp 742 1392
imp 1589 80
imp 1590 80
all 1591
imp 1592 80
imp 1402 760
imp 753 1594
imp 1595 80
imp 1593 1596
imp 1597 80
imp 1598 80
imp 1588 1599
imp 1600 80
imp 1601 80
imp 726 1602
imp 1603 80
imp 1604 80
all 1605
imp 1606 80
imp 721 1607
imp 1608 779
imp 1609 80
imp 814 1344
imp 1610 1611
all 1612
all 1613
spec 819 123 1040
spec 1614 108 1615
spec 1587 17 1616
spec 1533 5 1617
mp 1018 1618 1040
mp 570 1619 1040
= 66 212
* 108 1
= 1622 349
= 1 17
= 870 349
imp 1625 80
imp 868 1626
imp 1627 80
imp 1628 80
all 1629
imp 1630 80
imp 864 1631
imp 1632 80
imp 860 1633
imp 1634 80
= 402 123
imp 1636 80
all 1637
imp 1638 80
+ 831 1
= 1640 436
imp 1641 80
imp 840 1642
imp 1643 80
imp 1644 80
all 1645
imp 1646 80
imp 1639 1647
imp 1648 80
imp 585 1649
imp 1650 80
imp 584 178
= 842 436
imp 1653 80
imp 840 1654
imp 1655 80
imp 1656 80
all 1657
imp 1658 80
imp 1639 1659
imp 1660 80
imp 1652 1661
imp 1662 80
imp 1663 848
imp 1651 1664
imp 727 777
= 402 212
imp 1667 80
all 1668
imp 1669 80
= 7 349
imp 1671 80
all 1672
imp 1673 80
* 212 17
+ 1675 1
= 1676 488
imp 1677 80
imp 1674 1678
imp 1679 80
imp 1680 80
all 1681
imp 1682 80
imp 1670 1683
imp 1684 80
imp 1666 1685
imp 1686 80
imp 727 178
* 212 5
+ 1689 1
= 1690 488
imp 1691 80
imp 1674 1692
imp 1693 80
imp 1694 80
all 1695
imp 1696 80
imp 1670 1697
imp 1698 80
imp 1688 1699
imp 1700 80
imp 1701 100
imp 1687 1702
all 1703
= 870 667
imp 1705 80
imp 868 1706
imp 1707 80
imp 1708 80
all 1709
imp 1710 80
imp 864 1711
imp 1712 80
imp 860 1713
imp 1714 80
= 883 667
imp 1716 80
imp 868 1717
imp 1718 80
imp 1719 80
all 1720
imp 1721 80
imp 864 1722
imp 1723 80
imp 882 1724
imp 1725 80
imp 1726 100
imp 1715 1727
all 1728
all 1729
spec 899 212 1040
spec 1730 17 1731
spec 1704 5 1732
spec 1665 1 1733
mp 1635 1734 1040
+ 67 0
= 1736 212
imp 1737 80
imp 864 1738
imp 1739 80
imp 584 777
= 143 436
imp 1742 80
imp 840 1743
imp 1744 80
imp 1745 80
all 1746
imp 1747 80
imp 1639 1748
imp 1749 80
imp 1741 1750
imp 1751 80
imp 1181 1752
imp 1656 1687
all 1754
imp 1446 1715
all 1756
all 1757
spec 913 212 1040
spec 1758 17 1759
spec 1755 1 1760
spec 1753 0 1761
imp 985 824
imp 1301 1763
imp 1356 582
imp 589 1376
all 1766
all 1767
imp 1768 625
imp 1769 80
imp 1770 80
imp 344 1771
imp 1772 80
imp 1773 80
all 1774
imp 1775 80
imp 1776 80
all 1777
imp 1778 80
imp 1779 1392
imp 1780 80
imp 1781 80
all 1782
imp 1783 80
imp 1784 1411
imp 1785 80
imp 1786 80
imp 1588 1787
imp 1788 80
imp 1789 80
imp 1765 1790
imp 1791 80
imp 1792 80
all 1793
imp 1794 80
imp 1351 1795
imp 1424 777
imp 1797 80
imp 1796 1798
imp 1799 80
imp 785 1083
all 1801
all 1802
imp 1803 803
imp 1804 80
imp 1805 80
imp 344 1806
imp 1807 80
imp 1808 80
all 1809
imp 1810 80
imp 1811 80
all 1812
imp 1813 80
imp 1814 824
imp 1800 1815
all 1816
imp 1459 582
imp 742 1462
imp 1819 80
imp 1820 80
all 1821
imp 1822 80
imp 1468 760
imp 753 1824
imp 1825 80
imp 1823 1826
imp 1827 80
imp 1828 80
imp 1818 1829
imp 1830 80
imp 1831 80
imp 726 1832
imp 1833 80
imp 1834 80
all 1835
imp 1836 80
imp 721 1837
imp 1838 779
imp 1839 80
imp 1840 927
all 1841
all 1842
spec 935 212 1040
spec 1843 123 1844
spec 1817 108 1845
spec 1764 17 1846
mp 1152 1847 1040
mp 1177 1848 1040
mp 864 1040 1849
+ 144 0
= 1851 1
= 1 144
= 1622 535
spec 63 17 1040
spec 1854 1 1855
refl 67
law 1857
subst 1853 67 637 1856 1858
+ 637 0
add0 637
law 1861
+ 1 0
= 1851 1863
refl 1736
law 1865
subst 1864 67 637 1856 1866
subst 1852 1860 637 1862 1867
subst 1852 637 67 1859 1868
subst 1852 67 212 1040 1869
mp 1737 1850 1870
intro 1871
mp 1740 1762 1872
mp 1188 1735 1873
refl 5
law 1875
subst 1624 5 1 1874 1876
subst 1623 1 5 1877 1040
mp 1621 1040 1878
intro 1879
gen 1880
mp 1531 1620 1881
intro 1882
dne 1883
intro 1884
intro 1885
intro 1886
gen 1887
gen 1888
gen 1889
gen 1890
gen 1891
mp 1038 1529 1892
intro 1893
= 1 5
imp 348 452
all 1896
all 1897
imp 1898 386
imp 1899 80
imp 1900 80
imp 344 1901
imp 1902 80
imp 1903 80
all 1904
imp 1905 80
imp 1906 80
all 1907
imp 1908 80
imp 348 504
all 1910
all 1911
imp 1912 386
imp 1913 80
imp 1914 80
imp 344 1915
imp 1916 80
imp 1917 80
all 1918
imp 1919 80
imp 1920 80
all 1921
imp 1922 80
imp 1923 398
spec 400 17 1040
spec 1924 1 1925
= 156 212
imp 1927 80
all 1928
imp 1929 80
imp 1930 504
all 1931
all 1932
* 233 5
s 1934
= 211 1935
imp 1936 80
all 1937
imp 1938 80
* 1 1935
+ 1940 123
= 17 1941
imp 1942 80
all 1943
imp 1944 80
imp 1945 80
imp 1939 1946
imp 1947 80
imp 1948 80
imp 1933 1949
imp 1950 80
imp 1951 80
imp 344 1952
imp 1953 80
imp 1954 80
all 1955
imp 1956 80
imp 1957 80
all 1958
imp 1959 80
mp 778 1040 1040
intro 1961
intro 1962
mp 780 1040 1963
intro 1964
dne 1965
mp 776 1966 1040
subst 1960 5 0 1967 1040
mp 1909 1926 1968
refl 1
law 1970
subst 1895 1 51 1969 1971
spec 406 0 1040
subst 824 51 1 1972 1973
mp 824 1040 1974
intro 1975
imp 534 824
imp 785 683
all 1978
all 1979
imp 1980 803
imp 1981 80
imp 1982 80
imp 344 1983
imp 1984 80
imp 1985 80
all 1986
imp 1987 80
imp 1988 80
all 1989
imp 1990 80
imp 1991 824
all 1992
spec 930 17 1040
= 402 328
imp 1995 80
all 1996
imp 1997 80
= 329 5
imp 1999 80
all 2000
imp 2001 80
imp 2002 824
imp 1998 2003
imp 104 824
imp 918 2005
all 2006
spec 121 51 1040
spec 2007 328 2008
spec 2004 17 2009
spec 98 51 1040
mp 1998 2010 2011
mp 709 1040 1040
intro 2013
intro 2014
mp 720 1040 2015
intro 2016
dne 2017
mp 709 2012 2018
mp 864 1994 2019
spec 1993 5 2020
spec 1977 1 2021
mp 814 2022 1040
mp 824 1040 2023
intro 2024
mp 776 1976 2025
intro 2026
dne 2027
intro 2028
intro 2029
gen 2030
gen 2031
gen 2032
gen 2033
mp 936 1894 2034
intro 2035
imp 483 824
all 2037
imp 928 2038
all 2039
imp 397 824
all 2041
ind 928
imp 1909 398
spec 400 5 1040
spec 2044 1 2045
mp 397 2046 1040
subst 1895 1 51 2047 1971
spec 88 51 1040
subst 824 51 1 2048 2049
intro 2050
gen 2051
mp 2042 2043 2052
= 156 958
imp 2054 80
all 2055
imp 2056 80
imp 2057 504
all 2058
all 2059
s 213
* 2061 5
s 2062
= 373 2063
imp 2064 80
all 2065
imp 2066 80
* 1 2063
+ 2068 108
= 17 2069
imp 2070 80
all 2071
imp 2072 80
imp 2073 80
imp 2067 2074
imp 2075 80
imp 2076 80
imp 2060 2077
imp 2078 80
imp 2079 80
imp 344 2080
imp 2081 80
imp 2082 80
all 2083
imp 2084 80
imp 2085 80
all 2086
imp 2087 80
* 1 123
= 5 2089
imp 2090 80
imp 742 2091
imp 2092 80
imp 2093 80
all 2094
imp 2095 80
imp 2088 2096
imp 435 683
all 2098
all 2099
imp 2100 472
imp 2101 80
imp 2102 80
imp 344 2103
imp 2104 80
imp 2105 80
all 2106
imp 2107 80
imp 2108 80
all 2109
imp 2110 80
imp 487 606
all 2112
all 2113
imp 2114 523
imp 2115 80
imp 2116 80
imp 344 2117
imp 2118 80
imp 2119 80
all 2120
imp 2121 80
imp 2122 80
all 2123
imp 2124 80
* 1 212
= 5 2126
imp 2127 80
imp 2125 2128
imp 2129 80
imp 2130 80
all 2131
imp 2132 80
imp 2111 2133
all 2134
spec 545 17 1040
spec 2135 5 2136
spec 2097 1 2137
mp 483 2138 1040
mp 536 1040 1040
intro 2140
intro 2141
mp 538 1040 2142
intro 2143
dne 2144
subst 1624 5 535 2145 1876
spec 925 1 1040
spec 924 108 2147
imp 742 824
spec 2149 1 1040
mp 534 1040 1040
intro 2151
intro 2152
mp 538 1040 2153
intro 2154
dne 2155
mp 534 2150 2156
mp 824 2148 2157
mp 1639 2158 1040
subst 824 535 5 2146 2159
mp 918 1040 2160
intro 2161
gen 2162
mp 541 2139 2163
intro 2164
dne 2165
intro 2166
gen 2167
intro 2168
gen 2169
mp 2040 2053 2170
intro 2171
gen 2172
mp 931 2036 2173
intro 2174
* 51 51
+ 2176 1
= 2177 66
imp 2178 80
all 2179
imp 2180 80
= 402 2176
imp 2182 80
all 2183
imp 2184 80
= 2177 5
imp 2186 80
all 2187
imp 2188 80
imp 2189 824
imp 2185 2190
spec 2007 2176 2008
spec 2191 56 2192
= 51 2176
= 51 1
imp 2195 824
spec 106 51 1040
spec 2196 2176 2197
= 1 2176
spec 53 51 1040
refl 2176
law 2201
subst 2199 2176 51 2200 2202
mp 2194 2198 2203
mp 2185 2193 2204
= 2177 144
imp 2206 80
all 2207
imp 2208 80
imp 824 2209
imp 864 2210
* 51 17
+ 2212 1
= 2213 841
imp 2214 80
all 2215
imp 2216 80
imp 104 2217
imp 1639 2218
all 2219
= 2213 144
imp 2221 80
all 2222
imp 2223 80
imp 104 2224
imp 864 2225
all 2226
all 2227
spec 153 51 1040
spec 2228 5 2229
spec 2220 51 2230
spec 2211 1 2231
mp 918 2232 1040
mp 824 2233 1040
mp 2181 2205 2234
intro 2235
intro 2236
gen 2237
gen 2238
mp 926 2175 2239
intro 2240
= 0 17
= 0 1
imp 2243 80
imp 824 2244
spec 176 0 1040
spec 2245 17 2246
= 402 155
imp 2248 80
all 2249
imp 2250 80
imp 173 824
imp 2251 2252
spec 2007 180 2008
spec 2253 17 2254
imp 93 406
spec 162 0 1040
spec 2256 1 2257
spec 93 1 1040
mp 93 2258 2259
mp 406 2255 2260
mp 904 1040 1040
intro 2262
intro 2263
mp 908 1040 2264
intro 2265
dne 2266
mp 904 2261 2267
mp 864 2247 2268
refl 17
law 2270
subst 715 17 0 1040 2271
mp 2242 2269 2272
intro 2273
dne 2274
intro 2275
mp 860 1040 2276
spec 875 1 1040
mp 909 2278 1040
intro 2279
intro 2280
mp 878 2277 2281
intro 2282
intro 2283
gen 2284
gen 2285
gen 2286
gen 2287
mp 914 2241 2288
intro 2289
imp 582 80
mp 878 1040 1040
intro 2292
intro 2293
mp 880 1040 2294
intro 2295
dne 2296
imp 2242 80
= 2 108
imp 2299 80
all 2300
imp 2301 80
imp 2244 824
imp 93 2303
spec 197 0 1040
spec 2304 17 2305
spec 93 17 1040
mp 2302 2306 2307
refl 0
law 2309
subst 178 0 17 1040 2310
mp 582 1040 2311
intro 2312
mp 2298 2308 2313
mp 864 2297 2314
= 143 212
imp 2316 80
imp 840 2317
imp 2318 80
imp 2319 80
all 2320
imp 2321 80
imp 1639 2322
imp 2323 80
imp 1741 2324
mp 2323 1040 1040
intro 2326
intro 2327
mp 2325 1040 2328
intro 2329
dne 2330
= 0 108
imp 2332 80
= 2 123
imp 2334 80
all 2335
imp 2336 80
spec 2304 108 2305
spec 93 108 1040
mp 2337 2338 2339
subst 178 0 108 1040 2310
mp 584 1040 2341
intro 2342
mp 2333 2340 2343
mp 1639 2331 2344
= 108 17
imp 2346 174
+ 831 5
= 2348 212
imp 2349 80
imp 1930 2350
imp 2351 80
= 373 349
imp 2353 80
all 2354
imp 2355 80
* 212 123
+ 2357 17
= 2358 349
imp 2359 80
imp 2356 2360
imp 2361 80
* 212 108
+ 2363 1
= 2364 349
imp 2365 80
imp 1674 2366
imp 2367 80
= 123 108
imp 2369 849
imp 2370 80
imp 2368 2371
imp 2362 2372
= 211 436
imp 2374 80
all 2375
imp 2376 80
* 349 212
+ 2378 108
= 2379 436
imp 2380 80
imp 2377 2381
imp 2382 80
= 7 436
imp 2384 80
all 2385
imp 2386 80
* 349 5
+ 2388 1
= 2389 436
imp 2390 80
imp 2387 2391
imp 2392 80
= 212 5
= 108 1
imp 2395 80
imp 2394 2396
imp 2397 80
imp 2393 2398
imp 2383 2399
all 2400
= 373 488
imp 2402 80
all 2403
imp 2404 80
* 436 349
+ 2406 17
= 2407 488
imp 2408 80
imp 2405 2409
imp 2410 80
= 7 488
imp 2412 80
all 2413
imp 2414 80
* 436 5
+ 2416 1
= 2417 488
imp 2418 80
imp 2415 2419
imp 2420 80
= 349 5
imp 2422 849
imp 2423 80
imp 2421 2424
imp 2411 2425
all 2426
all 2427
= 373 667
imp 2429 80
all 2430
imp 2431 80
* 488 108
+ 2433 17
= 2434 667
imp 2435 80
imp 2432 2436
imp 2437 80
= 7 667
imp 2439 80
all 2440
imp 2441 80
* 488 5
+ 2443 1
= 2444 667
imp 2445 80
imp 2442 2446
imp 2447 80
imp 2448 851
imp 2438 2449
all 2450
all 2451
all 2452
= 832 590
imp 2454 80
imp 830 2455
imp 2456 80
= 842 590
imp 2458 80
imp 840 2459
imp 2460 80
imp 2461 851
imp 2457 2462
all 2463
all 2464
all 2465
all 2466
spec 858 212 1040
spec 2467 123 2468
spec 2453 108 2469
spec 2428 5 2470
spec 2401 17 2471
spec 2373 1 2472
mp 2352 2473 1040
mp 2319 2474 1040
mp 2346 1040 1040
intro 2476
intro 2477
mp 2347 2475 2478
intro 2479
dne 2480
intro 2481
mp 2316 1040 1040
intro 2483
intro 2484
mp 2318 1040 2485
intro 2486
dne 2487
mp 2316 2482 2488
intro 2489
mp 840 1040 1040
intro 2491
intro 2492
mp 2318 1040 2493
intro 2494
dne 2495
mp 840 2490 2496
intro 2497
mp 2319 2498 1040
mp 2346 1040 2499
intro 2500
gen 2501
mp 2321 2345 2502
intro 2503
dne 2504
intro 2505
mp 871 1040 1040
intro 2507
intro 2508
mp 873 1040 2509
intro 2510
dne 2511
mp 871 2506 2512
intro 2513
mp 868 1040 1040
intro 2515
intro 2516
mp 873 1040 2517
intro 2518
dne 2519
mp 868 2514 2520
intro 2521
mp 874 2522 1040
mp 37 1040 2523
intro 2524
gen 2525
mp 876 2315 2526
intro 2527
dne 2528
mp 100 1040 2529
intro 2530
mp 882 1040 1040
intro 2532
intro 2533
mp 893 1040 2534
intro 2535
dne 2536
mp 582 2537 1040
subst 1895 1 0 2538 1971
mp 860 1040 1040
intro 2540
intro 2541
mp 880 1040 2542
intro 2543
dne 2544
mp 582 2545 1040
subst 848 0 1 2539 2546
mp 100 1040 2547
intro 2548
mp 2291 2531 2549
intro 2550
dne 2551
intro 2552
intro 2553
gen 2554
gen 2555
gen 2556
gen 2557
mp 900 2290 2558
intro 2559
= 212 180
imp 2561 80
all 2562
spec 825 123 1040
= 402 233
imp 2565 80
all 2566
imp 2567 80
= 402 210
imp 2569 80
all 2570
imp 2571 80
= 211 5
imp 2573 80
all 2574
imp 2575 80
imp 2576 824
imp 2572 2577
spec 2007 155 2008
spec 2578 123 2579
spec 2256 17 2257
mp 2302 2581 2307
mp 2568 2580 2582
mp 830 1040 1040
intro 2584
intro 2585
mp 835 1040 2586
intro 2587
dne 2588
mp 830 2583 2589
mp 1670 2564 2590
= 123 17
imp 847 80
imp 2592 2593
imp 2594 80
= 211 6
imp 2596 80
all 2597
imp 2598 80
* 180 123
+ 2600 108
= 2601 349
imp 2602 80
imp 2599 2603
imp 2604 80
* 180 17
+ 2606 5
= 2607 349
imp 2608 80
imp 160 2609
imp 2610 80
= 109 212
imp 2612 80
all 2613
imp 2614 80
= 577 108
imp 2616 80
all 2617
imp 2618 80
= 1055 5
imp 2620 80
all 2621
imp 2622 80
= 8 349
imp 2624 80
all 2625
imp 2626 80
= 212 1
imp 2627 2628
imp 2623 2629
spec 201 123 1040
spec 2630 17 2631
= 373 155
imp 2633 80
all 2634
imp 2635 80
* 6 108
+ 2637 17
= 2638 436
+ 55 123
= 2640 436
= 8 123
imp 2642 80
all 2643
imp 2644 80
imp 2641 2645
imp 2639 2646
imp 2636 2647
= 211 233
imp 2649 80
all 2650
imp 2651 80
* 155 5
+ 2653 108
= 2654 488
* 155 1
+ 2656 212
= 2657 488
imp 2658 191
imp 2655 2659
imp 2652 2660
all 2661
= 1153 210
imp 2663 80
all 2664
imp 2665 80
+ 1934 123
= 2667 667
= 239 667
imp 2669 191
imp 2668 2670
imp 2666 2671
all 2672
all 2673
= 219 590
= 222 590
imp 2676 191
imp 2675 2677
imp 217 2678
all 2679
all 2680
all 2681
= 219 1067
= 222 1067
imp 2684 191
imp 2683 2685
imp 217 2686
all 2687
all 2688
all 2689
all 2690
spec 231 349 1040
spec 2691 1 2692
spec 2682 5 2693
spec 2674 108 2694
spec 2662 17 2695
spec 2648 123 2696
mp 160 2697 1040
mp 2608 2698 1040
mp 2602 2699 1040
mp 2619 2632 2700
= 1153 155
imp 2702 80
all 2703
imp 2704 80
* 6 212
+ 2706 123
= 2707 436
+ 55 17
= 2709 436
imp 2710 2627
imp 2708 2711
imp 2705 2712
+ 431 1
= 2714 233
imp 2715 80
all 2716
imp 2717 80
+ 2653 212
= 2719 488
+ 2656 108
= 2721 488
imp 2722 191
imp 2720 2723
imp 2718 2724
all 2725
+ 958 1
= 2727 210
imp 2728 80
all 2729
imp 2730 80
+ 1934 349
= 2732 667
imp 2733 2670
imp 2731 2734
all 2735
all 2736
spec 2682 108 2693
spec 2737 5 2738
spec 2726 123 2739
spec 2713 17 2740
mp 2599 2741 1040
mp 2602 2742 1040
mp 2608 2743 1040
mp 2615 2701 2744
mp 2592 1040 2745
+ 2600 5
= 2601 2747
+ 1 123
= 2749 42
imp 2750 2592
+ 1 212
= 2752 13
imp 2753 2394
all 2754
spec 46 108 1040
spec 2755 5 2756
spec 2751 2600 2757
= 2707 1
= 436 1
= 2638 2709
refl 123
law 2762
subst 1048 123 17 2745 2763
refl 2607
law 2765
subst 2761 17 123 2764 2766
= 1 2638
subst 2768 2607 349 1040 2766
subst 2760 2607 2747 2767 2769
subst 2759 349 2747 2770 1040
mp 2748 2758 2771
mp 847 2746 2772
intro 2773
intro 2774
mp 2608 1040 1040
intro 2776
intro 2777
mp 2610 1040 2778
intro 2779
dne 2780
mp 2608 2775 2781
intro 2782
mp 160 1040 1040
intro 2784
intro 2785
mp 2610 1040 2786
intro 2787
dne 2788
mp 160 2783 2789
intro 2790
= 373 5
imp 2792 80
all 2793
imp 2794 80
+ 535 17
= 2796 436
imp 2797 80
imp 2795 2798
imp 2799 80
subst 2800 212 180 1040 1040
mp 2611 2791 2801
intro 2802
mp 2602 1040 1040
intro 2804
intro 2805
mp 2604 1040 2806
intro 2807
dne 2808
mp 2602 2803 2809
intro 2810
mp 2599 1040 1040
intro 2812
intro 2813
mp 2604 1040 2814
intro 2815
dne 2816
mp 2599 2811 2817
intro 2818
= 1153 5
imp 2820 80
all 2821
imp 2822 80
+ 2126 123
= 2824 436
imp 2825 80
imp 2823 2826
imp 2827 80
subst 2828 212 180 1040 1040
mp 2605 2819 2829
mp 2595 1040 2830
intro 2831
gen 2832
mp 2563 2591 2833
intro 2834
dne 2835
intro 2836
intro 2837
gen 2838
gen 2839
gen 2840
gen 2841
gen 2842
gen 2843
mp 859 2560 2844
intro 2845
spec 185 1 1040
spec 2245 1 2246
mp 824 2848 1040
subst 1895 1 0 1040 1971
mp 2243 2849 2850
intro 2851
mp 179 2847 2852
intro 2853
gen 2854
mp 826 2846 2855
intro 2856
spec 83 108 1040
subst 940 51 1 1972 2858
mp 713 1040 2859
intro 2860
mp 775 1040 1040
intro 2862
intro 2863
mp 780 1040 2864
intro 2865
dne 2866
mp 721 2867 1040
imp 1531 80
spec 1530 1 1040
= 637 349
imp 2871 80
imp 985 2872
imp 2873 80
imp 2874 80
all 2875
imp 2876 80
imp 993 655
imp 648 2878
imp 2879 80
imp 2877 2880
imp 2881 80
imp 2882 80
imp 950 2883
imp 2884 80
imp 2885 80
imp 948 2886
imp 2887 80
imp 742 743
imp 2888 2889
= 637 436
imp 2891 80
imp 1114 2892
imp 2893 80
imp 2894 80
all 2895
imp 2896 80
= 1127 17
imp 2898 80
all 2899
imp 2900 80
imp 2901 80
imp 1126 2902
imp 1125 2903
imp 2904 80
imp 2897 2905
imp 2906 80
imp 2907 80
imp 1062 2908
imp 2909 80
imp 2910 80
imp 1060 2911
imp 2912 80
imp 985 986
imp 2913 2914
all 2915
= 637 488
imp 2917 80
imp 1549 2918
imp 2919 80
imp 2920 80
all 2921
imp 2922 80
= 1276 17
imp 2924 80
all 2925
imp 2926 80
imp 2927 80
imp 1275 2928
imp 1274 2929
imp 2930 80
imp 2923 2931
imp 2932 80
imp 2933 80
imp 1535 2934
imp 2935 80
imp 2936 80
imp 1534 2937
imp 2938 80
imp 1431 523
imp 2940 80
imp 2941 80
imp 344 2942
imp 2943 80
imp 2944 80
all 2945
imp 2946 80
imp 2947 80
all 2948
imp 2949 80
imp 2950 1115
imp 2939 2951
all 2952
all 2953
imp 1779 639
imp 2955 80
imp 2956 80
all 2957
imp 2958 80
= 1403 17
imp 2960 80
all 2961
imp 2962 80
imp 2963 80
imp 649 2964
imp 1401 2965
imp 2966 80
imp 2959 2967
imp 2968 80
imp 2969 80
imp 585 2970
imp 2971 80
imp 2972 80
imp 1765 2973
imp 2974 80
imp 487 1232
all 2976
all 2977
imp 2978 523
imp 2979 80
imp 2980 80
imp 344 2981
imp 2982 80
imp 2983 80
all 2984
imp 2985 80
imp 2986 80
all 2987
imp 2988 80
imp 2989 698
imp 2975 2990
all 2991
all 2992
all 2993
spec 704 108 1040
spec 2994 123 2995
spec 2954 17 2996
spec 2916 1 2997
spec 2890 5 2998
mp 771 2999 1040
mp 570 3000 1040
mp 710 2870 3001
intro 3002
mp 2869 1040 3003
intro 3004
gen 3005
mp 773 2868 3006
intro 3007
dne 3008
mp 713 1040 3009
intro 3010
mp 776 2861 3011
intro 3012
dne 3013
intro 3014
intro 3015
gen 3016
gen 3017
gen 3018
gen 3019
mp 820 2857 3020
intro 3021
= 1042 123
= 535 212
= 211 611
imp 3025 80
all 3026
imp 3027 80
+ 616 123
= 17 3029
imp 3030 80
all 3031
imp 3032 80
imp 3033 80
imp 3028 3034
imp 3035 80
imp 3036 80
imp 609 3037
imp 3038 80
imp 3039 80
imp 344 3040
imp 3041 80
imp 3042 80
all 3043
imp 3044 80
imp 3045 80
all 3046
imp 3047 80
imp 954 1083
all 3049
all 3050
imp 3051 1314
imp 3052 80
imp 3053 80
imp 344 3054
imp 3055 80
imp 3056 80
all 3057
imp 3058 80
imp 3059 80
all 3060
imp 3061 80
imp 3051 974
imp 3063 80
imp 3064 80
imp 344 3065
imp 3066 80
imp 3067 80
all 3068
imp 3069 80
imp 3070 80
all 3071
imp 3072 80
imp 3073 100
imp 3062 3074
imp 1066 1232
all 3076
all 3077
= 211 1089
imp 3079 80
all 3080
imp 3081 80
+ 1094 123
= 17 3083
imp 3084 80
all 3085
imp 3086 80
imp 3087 80
imp 3082 3088
imp 3089 80
imp 3090 80
imp 3078 3091
imp 3092 80
imp 3093 80
imp 344 3094
imp 3095 80
imp 3096 80
all 3097
imp 3098 80
imp 3099 80
all 3100
imp 3101 80
imp 3078 1103
imp 3103 80
imp 3104 80
imp 344 3105
imp 3106 80
imp 3107 80
all 3108
imp 3109 80
imp 3110 80
all 3111
imp 3112 80
imp 3113 100
imp 3102 3114
all 3115
imp 487 1376
all 3117
all 3118
imp 3119 559
imp 3120 80
imp 3121 80
imp 344 3122
imp 3123 80
imp 3124 80
all 3125
imp 3126 80
imp 3127 80
all 3128
imp 3129 80
imp 3119 523
imp 3131 80
imp 3132 80
imp 344 3133
imp 3134 80
imp 3135 80
all 3136
imp 3137 80
imp 3138 80
all 3139
imp 3140 80
imp 3141 100
imp 3130 3142
all 3143
all 3144
spec 575 212 1040
spec 3145 108 3146
spec 3116 1 3147
spec 3075 5 3148
mp 636 3149 1040
mp 3048 3150 1040
subst 3024 1 5 3151 1040
intro 3152
mp 638 1040 1040
intro 3154
intro 3155
mp 640 1040 3156
intro 3157
dne 3158
mp 638 3153 3159
intro 3160
mp 636 1040 1040
intro 3162
intro 3163
mp 640 1040 3164
intro 3165
dne 3166
mp 636 3161 3167
intro 3168
mp 641 3169 1040
mp 3023 1040 3170
intro 3171
gen 3172
mp 643 1040 3173
intro 3174
dne 3175
intro 3176
mp 657 1040 1040
intro 3178
intro 3179
mp 659 1040 3180
intro 3181
dne 3182
mp 657 3177 3183
intro 3184
mp 644 1040 1040
intro 3186
intro 3187
mp 659 1040 3188
intro 3189
dne 3190
mp 644 3185 3191
intro 3192
mp 660 1040 1040
intro 3194
intro 3195
mp 662 1040 3196
intro 3197
dne 3198
mp 660 3193 3199
intro 3200
mp 585 1040 1040
intro 3202
intro 3203
mp 662 1040 3204
intro 3205
dne 3206
mp 585 3201 3207
intro 3208
mp 663 1040 1040
intro 3210
intro 3211
mp 665 1040 3212
intro 3213
dne 3214
mp 663 3209 3215
intro 3216
mp 583 1040 1040
intro 3218
intro 3219
mp 665 1040 3220
intro 3221
dne 3222
mp 583 3217 3223
intro 3224
mp 666 3225 1040
intro 3226
intro 3227
gen 3228
gen 3229
gen 3230
gen 3231
gen 3232
mp 705 3022 3233
intro 3234
= 211 2063
imp 3236 80
all 3237
imp 3238 80
+ 2068 123
= 17 3240
imp 3241 80
all 3242
imp 3243 80
imp 3244 80
imp 3239 3245
imp 3246 80
imp 3247 80
imp 2060 3248
imp 3249 80
imp 3250 80
imp 344 3251
imp 3252 80
imp 3253 80
all 3254
imp 3255 80
imp 3256 80
all 3257
imp 3258 80
imp 2088 100
imp 3259 3260
all 3261
all 3262
imp 574 3263
all 3264
= 211 331
imp 3266 80
all 3267
imp 3268 80
+ 336 123
= 17 3270
imp 3271 80
all 3272
imp 3273 80
imp 3274 80
imp 3269 3275
imp 3276 80
imp 3277 80
imp 1898 3278
imp 3279 80
imp 3280 80
imp 344 3281
imp 3282 80
imp 3283 80
all 3284
imp 3285 80
imp 3286 80
all 3287
imp 3288 80
imp 1909 100
imp 3289 3290
all 3291
all 3292
ind 574
mp 1909 1926 1040
subst 1895 1 51 3295 1971
spec 1924 5 1925
mp 3289 3297 1040
subst 848 51 1 3296 3298
intro 3299
intro 3300
gen 3301
gen 3302
mp 3293 3294 3303
= 17 2089
imp 3305 80
imp 742 3306
imp 3307 80
imp 3308 80
all 3309
= 156 1087
imp 3311 80
all 3312
imp 3313 80
imp 3314 683
all 3315
all 3316
s 431
* 3318 5
s 3319
= 373 3320
imp 3321 80
all 3322
imp 3323 80
* 1 3320
+ 3325 108
= 17 3326
imp 3327 80
all 3328
imp 3329 80
imp 3330 80
imp 3324 3331
imp 3332 80
imp 3333 80
imp 3317 3334
imp 3335 80
imp 3336 80
imp 344 3337
imp 3338 80
imp 3339 80
all 3340
imp 3341 80
imp 3342 80
all 3343
imp 3344 80
imp 985 2128
imp 3346 80
imp 3347 80
all 3348
imp 3349 80
imp 3345 3350
imp 435 606
all 3352
all 3353
imp 3354 472
imp 3355 80
imp 3356 80
imp 344 3357
imp 3358 80
imp 3359 80
all 3360
imp 3361 80
imp 3362 80
all 3363
imp 3364 80
* 1 349
= 5 3366
imp 3367 80
imp 2950 3368
imp 3369 80
imp 3370 80
all 3371
imp 3372 80
imp 3365 3373
all 3374
spec 545 108 1040
spec 3375 17 3376
spec 3351 5 3377
mp 3259 3378 1040
= 17 2126
imp 3380 80
imp 985 3381
imp 3382 80
imp 3383 80
all 3384
= 211 3320
imp 3386 80
all 3387
imp 3388 80
+ 3325 123
= 17 3390
imp 3391 80
all 3392
imp 3393 80
imp 3394 80
imp 3389 3395
imp 3396 80
imp 3397 80
imp 3317 3398
imp 3399 80
imp 3400 80
imp 344 3401
imp 3402 80
imp 3403 80
all 3404
imp 3405 80
imp 3406 80
all 3407
imp 3408 80
= 156 1236
imp 3410 80
all 3411
imp 3412 80
imp 3413 606
all 3414
all 3415
s 958
* 3417 5
s 3418
= 373 3419
imp 3420 80
all 3421
imp 3422 80
* 1 3419
+ 3424 108
= 17 3425
imp 3426 80
all 3427
imp 3428 80
imp 3429 80
imp 3423 3430
imp 3431 80
imp 3432 80
imp 3416 3433
imp 3434 80
imp 3435 80
imp 344 3436
imp 3437 80
imp 3438 80
all 3439
imp 3440 80
imp 3441 80
all 3442
imp 3443 80
imp 1114 3368
imp 3445 80
imp 3446 80
all 3447
imp 3448 80
imp 3444 3449
imp 435 1083
all 3451
all 3452
imp 3453 472
imp 3454 80
imp 3455 80
imp 344 3456
imp 3457 80
imp 3458 80
all 3459
imp 3460 80
imp 3461 80
all 3462
imp 3463 80
* 1 436
= 5 3465
imp 3466 80
imp 2989 3467
imp 3468 80
imp 3469 80
all 3470
imp 3471 80
imp 3464 3472
all 3473
spec 545 123 1040
spec 3474 108 3475
spec 3450 5 3476
mp 3409 3477 1040
= 123 1
* 5 212
* 17 349
= 3481 1
mp 3380 1040 1040
intro 3483
intro 3484
mp 3382 1040 3485
intro 3486
dne 3487
subst 715 17 2126 3488 2271
= 3481 3366
= 1153 1089
imp 3491 80
all 3492
imp 3493 80
+ 1094 212
= 17 3495
imp 3496 80
all 3497
imp 3498 80
imp 3499 80
imp 3494 3500
imp 3501 80
imp 3502 80
imp 1086 3503
imp 3504 80
imp 3505 80
imp 344 3506
imp 3507 80
imp 3508 80
all 3509
imp 3510 80
imp 3511 80
all 3512
imp 3513 80
imp 1114 848
imp 3514 3515
= 211 1238
imp 3517 80
all 3518
imp 3519 80
+ 1243 123
= 17 3521
imp 3522 80
all 3523
imp 3524 80
imp 3525 80
imp 3520 3526
imp 3527 80
imp 3528 80
imp 1235 3529
imp 3530 80
imp 3531 80
imp 344 3532
imp 3533 80
imp 3534 80
all 3535
imp 3536 80
imp 3537 80
all 3538
imp 3539 80
imp 1263 100
imp 3540 3541
all 3542
spec 3543 5 1040
spec 3516 1 3544
= 108 3480
imp 3546 80
imp 1325 3547
mp 1325 1040 1040
intro 3549
intro 3550
mp 3548 1040 3551
intro 3552
dne 3553
mp 1325 3545 3554
mp 985 1040 1040
intro 3556
intro 3557
mp 3382 1040 3558
intro 3559
dne 3560
mp 985 3555 3561
refl 3480
law 3563
subst 3490 5 1 3562 3564
subst 3482 2126 17 3489 3565
mp 3546 1040 1040
intro 3567
intro 3568
mp 3548 1040 3569
intro 3570
dne 3571
subst 3479 3480 17 3566 3572
mp 2346 1040 3573
intro 3574
gen 3575
mp 3385 3478 3576
intro 3577
dne 3578
mp 37 1040 3579
intro 3580
gen 3581
mp 3310 3379 3582
intro 3583
dne 3584
intro 3585
intro 3586
gen 3587
gen 3588
intro 3589
gen 3590
mp 3265 3304 3591
gen 3592
mp 576 3235 3593
intro 3594
imp 3310 80
= 108 2126
imp 3597 80
imp 985 3598
imp 3599 80
imp 3600 80
all 3601
imp 3602 80
* 213 17
s 3604
= 7 3605
imp 3606 80
all 3607
imp 3608 80
* 1 3605
+ 3610 5
= 108 3611
imp 3612 80
all 3613
imp 3614 80
imp 3615 80
imp 3609 3616
imp 3617 80
imp 3618 80
all 3619
= 212 272
imp 3621 80
all 3622
imp 3623 80
imp 3624 80
imp 270 3625
imp 3626 80
imp 3627 80
all 3628
imp 3629 80
all 3630
spec 429 5 1040
spec 3631 1 3632
spec 427 108 3633
= 123 3366
imp 3635 80
imp 1114 3636
imp 3637 80
imp 3638 80
all 3639
imp 3640 80
spec 3639 1 1040
= 123 337
imp 3643 80
all 3644
imp 3645 80
imp 3646 80
imp 335 3647
imp 3648 80
= 349 272
imp 3650 80
all 3651
imp 3652 80
imp 3653 80
imp 270 3654
imp 3655 80
= 349 675
imp 3657 80
all 3658
imp 3659 80
imp 3660 80
imp 674 3661
imp 3662 80
imp 3656 3663
imp 589 3664
all 3665
all 3666
= 156 611
imp 3668 80
all 3669
imp 3670 80
+ 616 17
= 123 3672
imp 3673 80
all 3674
imp 3675 80
imp 3676 80
imp 3671 3677
imp 3678 80
imp 3679 80
imp 3667 3680
imp 3681 80
imp 3682 80
imp 3649 3683
imp 3684 80
imp 3685 80
all 3686
imp 3687 80
spec 983 17 1040
s 2212
= 329 3690
imp 3691 80
all 3692
imp 3693 80
* 1 3690
+ 3695 51
= 108 3696
imp 3697 80
all 3698
imp 3699 80
imp 3700 80
imp 3694 3701
imp 3702 80
* 155 123
s 3704
= 7 3705
imp 3706 80
all 3707
imp 3708 80
* 1 3705
+ 3710 5
= 212 3711
imp 3712 80
all 3713
imp 3714 80
imp 3715 80
imp 3709 3716
imp 3717 80
* 353 123
s 3719
= 491 3720
imp 3721 80
all 3722
imp 3723 80
* 1 3720
+ 3725 489
= 212 3726
imp 3727 80
all 3728
imp 3729 80
imp 3730 80
imp 3724 3731
imp 3732 80
imp 3718 3733
imp 487 3734
all 3735
all 3736
imp 3737 3619
imp 3738 80
imp 3739 80
imp 3703 3740
imp 3741 80
spec 3686 5 1040
mp 3703 1040 1040
= 373 1087
imp 3745 80
all 3746
imp 3747 80
* 233 212
s 3749
= 7 3750
imp 3751 80
all 3752
imp 3753 80
* 1 3750
+ 3755 5
= 349 3756
imp 3757 80
all 3758
imp 3759 80
imp 3760 80
imp 3754 3761
imp 3762 80
s 233
* 3764 212
s 3765
= 670 3766
imp 3767 80
all 3768
imp 3769 80
* 1 3766
+ 3771 668
= 349 3772
imp 3773 80
all 3774
imp 3775 80
imp 3776 80
imp 3770 3777
imp 3778 80
imp 3763 3779
imp 3748 3780
* 155 349
s 3782
= 7 3783
imp 3784 80
all 3785
imp 3786 80
* 1 3783
+ 3788 5
= 436 3789
imp 3790 80
all 3791
imp 3792 80
imp 3793 80
imp 3787 3794
imp 3795 80
* 353 349
s 3797
= 593 3798
imp 3799 80
all 3800
imp 3801 80
* 1 3798
+ 3803 591
= 436 3804
imp 3805 80
all 3806
imp 3807 80
imp 3808 80
imp 3802 3809
imp 3810 80
imp 3796 3811
imp 3413 3812
all 3813
spec 3814 5 1040
spec 3781 1 3815
= 1204 958
imp 3817 80
all 3818
imp 3819 80
= 1352 5
imp 3821 80
all 3822
imp 3823 80
imp 3824 2795
imp 2405 3825
= 211 17
imp 3827 80
all 3828
imp 3829 80
imp 104 2576
imp 3830 3831
all 3832
spec 121 6 1040
spec 3833 349 3834
spec 3826 431 3835
mp 487 3836 1040
spec 98 349 1040
mp 3820 3837 3838
mp 2057 3816 3839
mp 3718 3840 1040
intro 3841
intro 3842
gen 3843
gen 3844
mp 3737 1040 3845
mp 3618 3846 1040
intro 3847
mp 3739 3744 3848
intro 3849
mp 3742 3743 3850
intro 3851
mp 3688 3689 3852
intro 3853
mp 985 1040 3854
* 2061 17
s 3856
= 352 3857
imp 3858 80
all 3859
imp 3860 80
* 1 3857
+ 3862 350
= 108 3863
imp 3864 80
all 3865
imp 3866 80
imp 3867 80
imp 3861 3868
imp 3869 80
= 211 3857
imp 3871 80
all 3872
imp 3873 80
+ 3862 123
= 108 3875
imp 3876 80
all 3877
imp 3878 80
imp 3879 80
imp 3874 3880
imp 3881 80
* 3318 108
s 3883
= 1153 3884
imp 3885 80
all 3886
imp 3887 80
* 1 3884
+ 3889 212
= 123 3890
imp 3891 80
all 3892
imp 3893 80
imp 3894 80
imp 3888 3895
imp 3896 80
= 7 3884
imp 3898 80
all 3899
imp 3900 80
+ 3889 5
= 123 3902
imp 3903 80
all 3904
imp 3905 80
imp 3906 80
imp 3901 3907
imp 3908 80
imp 3909 3479
imp 3897 3910
* 3417 123
s 3912
= 156 3913
imp 3914 80
all 3915
imp 3916 80
* 1 3913
+ 3918 17
= 212 3919
imp 3920 80
all 3921
imp 3922 80
imp 3923 80
imp 3917 3924
imp 3925 80
= 7 3913
imp 3927 80
all 3928
imp 3929 80
+ 3918 5
= 212 3931
imp 3932 80
all 3933
imp 3934 80
imp 3935 80
imp 3930 3936
imp 3937 80
imp 3938 100
imp 3926 3939
all 3940
= 156 3750
imp 3942 80
all 3943
imp 3944 80
+ 3755 17
= 349 3946
imp 3947 80
all 3948
imp 3949 80
imp 3950 80
imp 3945 3951
imp 3952 80
imp 3763 100
imp 3953 3954
all 3955
all 3956
= 436 301
imp 3958 80
all 3959
imp 3960 80
imp 3961 80
imp 299 3962
imp 3963 80
= 436 313
imp 3965 80
all 3966
imp 3967 80
imp 3968 80
imp 312 3969
imp 3970 80
imp 3971 100
imp 3964 3972
all 3973
all 3974
all 3975
spec 326 17 1040
spec 3976 5 3977
spec 3957 210 3978
spec 3941 108 3979
spec 3911 2126 3980
mp 3882 3981 1040
= 1153 213
imp 3983 80
all 3984
imp 3985 80
= 2714 431
imp 3987 80
all 3988
imp 3989 80
* 431 108
s 3991
= 7 3992
imp 3993 80
all 3994
imp 3995 80
* 1 3992
+ 3997 5
= 123 3998
imp 3999 80
all 4000
imp 4001 80
imp 4002 80
imp 3996 4003
imp 4004 80
= 439 3884
imp 4006 80
all 4007
imp 4008 80
+ 3889 437
= 123 4010
imp 4011 80
all 4012
imp 4013 80
imp 4014 80
imp 4009 4015
imp 4016 80
imp 4005 4017
imp 3990 4018
imp 2057 3734
all 4020
spec 4021 123 1040
spec 4019 1 4022
spec 88 210 1040
mp 3986 4023 4024
mp 3618 4025 1040
mp 3870 3982 4026
mp 3597 3855 4027
intro 4028
mp 3600 3642 4029
intro 4030
mp 3641 1040 4031
intro 4032
gen 4033
mp 3620 3634 4034
intro 4035
dne 4036
intro 4037
mp 471 1040 1040
intro 4039
intro 4040
mp 473 1040 4041
intro 4042
dne 4043
mp 471 4038 4044
intro 4045
mp 455 1040 1040
intro 4047
intro 4048
mp 473 1040 4049
intro 4050
dne 4051
mp 455 4046 4052
intro 4053
mp 474 1040 1040
intro 4055
intro 4056
mp 476 1040 4057
intro 4058
dne 4059
mp 474 4054 4060
intro 4061
mp 344 1040 1040
intro 4063
intro 4064
mp 476 1040 4065
intro 4066
dne 4067
mp 344 4062 4068
intro 4069
mp 477 4070 1040
mp 3603 1040 4071
intro 4072
gen 4073
mp 479 1040 4074
intro 4075
dne 4076
mp 3596 1040 4077
intro 4078
gen 4079
mp 482 1040 4080
intro 4081
dne 4082
intro 4083
gen 4084
gen 4085
gen 4086
mp 546 3595 4087
intro 4088
imp 288 80
all 4090
* 295 1
+ 4092 5
= 4093 17
imp 4094 80
all 4095
imp 4096 80
imp 4097 80
imp 312 4098
imp 4099 80
imp 4100 80
all 4101
imp 4102 80
* 180 5
spec 418 4104 1040
spec 4103 17 4105
imp 320 80
all 4107
imp 4108 80
spec 4107 1 1040
= 4093 212
imp 4111 80
all 4112
imp 4113 80
imp 4114 80
imp 312 4115
imp 4116 80
imp 4117 320
* 155 212
s 4119
= 7 4120
imp 4121 80
all 4122
imp 4123 80
* 4120 1
+ 4125 5
= 4126 349
imp 4127 80
all 4128
imp 4129 80
imp 4130 80
imp 4124 4131
imp 4132 80
* 1 4120
+ 4134 5
= 349 4135
imp 4136 80
all 4137
imp 4138 80
imp 4139 80
imp 4124 4140
imp 4141 80
imp 4133 4142
all 4143
= 281 436
imp 4145 80
all 4146
imp 4147 80
imp 4148 80
imp 270 4149
imp 4150 80
= 436 272
imp 4152 80
all 4153
imp 4154 80
imp 4155 80
imp 270 4156
imp 4157 80
imp 4151 4158
all 4159
all 4160
spec 423 108 1040
spec 4161 17 4162
spec 4144 5 4163
spec 4118 1 4164
mp 288 4165 1040
mp 279 4110 4166
intro 4167
mp 4109 1040 4168
intro 4169
gen 4170
mp 4091 4106 4171
intro 4172
dne 4173
gen 4174
gen 4175
gen 4176
mp 430 4089 4177
intro 4178
mp 270 1040 1040
intro 4180
intro 4181
mp 287 1040 4182
intro 4183
dne 4184
mp 270 1040 4185
mp 285 1040 1040
intro 4187
intro 4188
mp 287 1040 4189
intro 4190
dne 4191
spec 303 1 1040
* 295 5
+ 4194 17
= 4195 42
= 4092 300
spec 63 266 1040
spec 4197 1 4198
refl 281
law 4200
subst 4196 280 271 4199 4201
= 1 4195
subst 4203 281 123 1040 4201
subst 2628 281 272 4202 4204
mp 273 4193 4205
intro 4206
mp 305 1040 4207
intro 4208
gen 4209
mp 284 4192 4210
intro 4211
dne 4212
mp 276 4186 4213
intro 4214
intro 4215
gen 4216
gen 4217
gen 4218
gen 4219
mp 424 4179 4220
intro 4221
= 251 155
imp 4223 80
all 4224
imp 4225 80
imp 4226 80
imp 250 4227
imp 4228 80
imp 4229 80
all 4230
imp 4231 80
imp 417 4232
all 4233
= 7 155
imp 4235 80
all 4236
imp 4237 80
+ 2656 5
= 4239 0
imp 4240 80
all 4241
imp 4242 80
imp 4243 80
imp 4238 4244
imp 4245 80
imp 4246 80
all 4247
imp 4248 80
ind 417
+ 55 0
= 4251 0
imp 4252 80
all 4253
imp 4254 80
imp 4255 80
imp 406 4256
imp 4257 80
spec 4247 0 1040
spec 406 1 1040
mp 406 1040 4260
* 180 0
+ 4262 0
= 4263 0
spec 4253 0 1040
* 6 0
+ 4266 0
= 4267 1
mul0 180
law 4269
add0 4262
law 4271
subst 4268 4262 0 4270 4272
mp 4264 4265 4273
intro 4274
mp 4255 4261 4275
intro 4276
mp 4258 4259 4277
intro 4278
mp 4249 4250 4279
= 7 210
imp 4281 80
all 4282
imp 4283 80
+ 221 5
= 4285 233
imp 4286 80
all 4287
imp 4288 80
imp 4289 80
imp 4284 4290
imp 4291 80
imp 4292 80
all 4293
imp 4294 80
mp 411 1040 1040
intro 4296
intro 4297
mp 413 1040 4298
intro 4299
dne 4300
= 7 213
imp 4302 80
all 4303
imp 4304 80
* 213 1
+ 4306 5
= 4307 210
imp 4308 80
all 4309
imp 4310 80
imp 4311 80
imp 4305 4312
imp 4313 80
imp 4314 80
all 4315
imp 4316 80
= 6 233
imp 4318 80
+ 353 1
= 4320 210
imp 4321 80
all 4322
imp 4323 80
+ 221 155
= 4325 233
imp 4326 80
all 4327
imp 4328 80
imp 4329 80
imp 4324 4330
imp 4331 80
spec 4315 6 1040
= 156 210
imp 4334 80
all 4335
imp 4336 80
= 155 1
imp 4338 80
+ 3764 1
= 4340 5
imp 4341 80
all 4342
imp 4343 80
imp 4339 4344
imp 2795 4345
spec 197 6 1040
spec 4346 233 4347
mp 4337 4348 1040
mp 4319 4349 1040
mp 4324 1040 4350
+ 238 6
= 4352 155
spec 4327 1 1040
+ 218 155
= 4355 1
s 251
+ 218 17
s 4358
= 4359 180
refl 4357
law 4361
subst 4360 251 17 1040 4362
addS 238 5
law 4364
subst 4356 4357 155 4363 4365
mp 4353 4354 4366
intro 4367
mp 4329 4351 4368
intro 4369
mp 4332 4333 4370
intro 4371
mp 4317 1040 4372
intro 4373
+ 221 0
= 4375 233
imp 4376 80
all 4377
imp 4378 80
imp 4379 80
imp 2572 4380
imp 4381 80
spec 4315 0 1040
spec 406 108 1040
mp 2572 1040 4384
* 233 180
+ 4386 0
= 4387 155
spec 4377 180 1040
* 210 6
+ 4390 0
= 4391 1
+ 238 233
+ 218 210
= 4394 1
+ 61 1
+ 61 155
= 4396 4397
= 1 210
= 1 155
refl 6
law 4401
subst 4400 6 233 1040 4402
refl 233
law 4404
subst 4399 233 6 4403 4405
+ 55 6
refl 4407
law 4408
subst 4398 6 233 4406 4409
subst 4395 4352 155 4366 4410
mulS 233 1
law 4412
add0 4386
law 4414
subst 4392 4386 4393 4413 4415
subst 4392 4393 155 4411 4416
mp 4388 4389 4417
intro 4418
mp 4379 4385 4419
intro 4420
mp 4382 4383 4421
intro 4422
mp 4317 1040 4423
intro 4424
mp 4319 4374 4425
intro 4426
dne 4427
mp 4317 1040 4428
intro 4429
gen 4430
mp 410 4301 4431
intro 4432
dne 4433
intro 4434
mp 250 1040 1040
intro 4436
intro 4437
mp 413 1040 4438
intro 4439
dne 4440
mp 250 4435 4441
mp 4295 1040 4442
intro 4443
gen 4444
mp 416 1040 4445
intro 4446
dne 4447
intro 4448
gen 4449
mp 4234 4280 4450
gen 4451
mp 419 4222 4452
intro 4453
gen 2260
mp 407 4454 4455
intro 4456
= 5 51
= 17 51
= 211 3690
imp 4460 80
all 4461
imp 4462 80
+ 3695 123
= 108 4464
imp 4465 80
all 4466
imp 4467 80
imp 4468 80
imp 4463 4469
imp 4470 80
= 7 3690
imp 4472 80
all 4473
imp 4474 80
+ 3695 5
= 108 4476
imp 4477 80
all 4478
imp 4479 80
imp 4480 80
imp 4475 4481
imp 4482 80
imp 4483 2395
imp 4471 4484
* 51 108
s 4486
= 156 4487
imp 4488 80
all 4489
imp 4490 80
* 1 4487
+ 4492 17
= 123 4493
imp 4494 80
all 4495
imp 4496 80
imp 4497 80
imp 4491 4498
imp 4499 80
= 7 4487
imp 4501 80
all 4502
imp 4503 80
+ 4492 5
= 123 4505
imp 4506 80
all 4507
imp 4508 80
imp 4509 80
imp 4504 4510
imp 4511 80
imp 4512 100
imp 4500 4513
all 4514
= 349 301
imp 4516 80
all 4517
imp 4518 80
imp 4519 80
imp 299 4520
imp 4521 80
= 349 313
imp 4523 80
all 4524
imp 4525 80
imp 4526 80
imp 312 4527
imp 4528 80
imp 4529 100
imp 4522 4530
all 4531
all 4532
all 4533
spec 326 5 1040
spec 4534 1 4535
spec 324 0 4536
spec 4515 17 4537
spec 4485 51 4538
mp 385 4539 1040
mp 344 4540 1040
intro 4541
mp 385 1040 1040
intro 4543
intro 4544
mp 387 1040 4545
intro 4546
dne 4547
mp 385 4542 4548
intro 4549
mp 372 1040 1040
intro 4551
intro 4552
mp 387 1040 4553
intro 4554
dne 4555
mp 372 4550 4556
intro 4557
mp 388 1040 1040
intro 4559
intro 4560
mp 390 1040 4561
intro 4562
dne 4563
mp 388 4558 4564
intro 4565
mp 390 1040 4065
intro 4567
dne 4568
mp 344 4566 4569
intro 4570
mp 391 4571 1040
mp 4459 1040 4572
intro 4573
gen 4574
mp 393 1040 4575
intro 4576
dne 4577
mp 4458 1040 4578
intro 4579
gen 4580
mp 396 1040 4581
intro 4582
dne 4583
intro 4584
gen 4585
gen 4586
mp 401 4457 4587
intro 4588
+ 4092 17
= 4590 212
imp 4591 80
all 4592
imp 4593 80
imp 4594 80
imp 299 4595
imp 4596 80
* 210 212
s 4598
= 373 4599
imp 4600 80
all 4601
imp 4602 80
* 4599 1
+ 4604 108
= 4605 349
imp 4606 80
all 4607
imp 4608 80
imp 4609 80
imp 4603 4610
imp 4611 80
= 7 4599
imp 4613 80
all 4614
imp 4615 80
+ 4604 5
= 4617 349
imp 4618 80
all 4619
imp 4620 80
imp 4621 80
imp 4616 4622
imp 4623 80
imp 4624 848
imp 4612 4625
* 213 349
s 4627
= 156 4628
imp 4629 80
all 4630
imp 4631 80
* 4628 1
+ 4633 17
= 4634 436
imp 4635 80
all 4636
imp 4637 80
imp 4638 80
imp 4632 4639
imp 4640 80
= 7 4628
imp 4642 80
all 4643
imp 4644 80
+ 4633 5
= 4646 436
imp 4647 80
all 4648
imp 4649 80
imp 4650 80
imp 4645 4651
imp 4652 80
imp 4653 100
imp 4641 4654
all 4655
= 239 488
imp 4657 80
all 4658
imp 4659 80
imp 4660 80
imp 237 4661
imp 4662 80
= 251 488
imp 4664 80
all 4665
imp 4666 80
imp 4667 80
imp 250 4668
imp 4669 80
imp 4670 100
imp 4663 4671
all 4672
all 4673
spec 263 123 1040
spec 4674 265 4675
spec 4656 5 4676
spec 4626 1 4677
* 1 4599
+ 4679 5
= 349 4680
imp 4681 80
all 4682
imp 4683 80
imp 4684 80
imp 4616 4685
imp 4686 80
imp 4687 4624
* 3783 1
+ 4689 5
= 4690 436
imp 4691 80
all 4692
imp 4693 80
imp 4694 80
imp 3787 4695
imp 4696 80
imp 3796 4697
all 4698
= 488 272
imp 4700 80
all 4701
imp 4702 80
imp 4703 80
imp 270 4704
imp 4705 80
= 281 488
imp 4707 80
all 4708
imp 4709 80
imp 4710 80
imp 270 4711
imp 4712 80
imp 4706 4713
all 4714
all 4715
spec 292 123 1040
spec 4716 108 4717
spec 4699 17 4718
spec 4688 5 4719
mp 308 4720 1040
mp 4597 4678 4721
spec 4688 1 4719
mp 320 4723 1040
mp 4117 4722 4724
intro 4725
intro 4726
gen 4727
gen 4728
gen 4729
gen 4730
gen 4731
mp 327 4589 4732
intro 4733
mp 278 1040 4182
intro 4735
dne 4736
mp 270 1040 4737
mp 276 1040 1040
intro 4739
intro 4740
mp 278 1040 4741
intro 4742
dne 4743
spec 4592 1 1040
= 4195 1
subst 1048 123 272 1040 2763
subst 4746 272 123 4747 4202
mp 282 4745 4748
intro 4749
mp 4594 1040 4750
intro 4751
gen 4752
mp 275 4744 4753
intro 4754
dne 4755
mp 285 4738 4756
intro 4757
intro 4758
gen 4759
gen 4760
gen 4761
gen 4762
mp 293 4734 4763
intro 4764
imp 223 80
all 4766
= 219 4358
+ 1 108
= 2749 4769
imp 4770 2369
spec 2755 17 2756
spec 4771 218 4772
+ 3604 123
= 4774 1
= 349 1
+ 4306 108
+ 3604 108
= 4777 4778
= 8 108
imp 4780 80
all 4781
imp 4782 80
imp 4783 848
imp 117 4784
spec 201 5 1040
spec 4785 1 4786
= 373 213
imp 4788 80
all 4789
imp 4790 80
= 211 431
imp 4792 80
all 4793
imp 4794 80
+ 508 108
= 4796 349
+ 4306 123
= 4798 349
imp 4799 191
imp 4797 4800
imp 4795 4801
= 1153 958
imp 4803 80
all 4804
imp 4805 80
+ 610 123
= 4807 436
* 431 1
+ 4809 212
= 4810 436
imp 4811 191
imp 4808 4812
imp 4806 4813
all 4814
= 2714 1087
imp 4816 80
all 4817
imp 4818 80
+ 959 212
= 4820 488
* 958 1
+ 4822 17
= 4823 488
imp 4824 191
imp 4821 4825
imp 4819 4826
all 4827
all 4828
= 211 1236
imp 4830 80
all 4831
imp 4832 80
+ 1088 108
= 4834 667
* 1087 1
+ 4836 17
= 4837 667
imp 4838 191
imp 4835 4839
imp 4833 4840
all 4841
all 4842
all 4843
all 2682
spec 231 212 1040
spec 4845 123 4846
spec 4844 17 4847
spec 4829 108 4848
spec 4815 1 4849
spec 4802 5 4850
mp 4791 4851 1040
mp 223 4852 1040
mp 220 4853 1040
mp 104 4787 4854
= 1153 431
imp 4856 80
all 4857
imp 4858 80
= 4774 349
= 4777 349
imp 4861 4783
imp 4860 4862
imp 4859 4863
= 2714 958
imp 4865 80
all 4866
imp 4867 80
+ 610 212
= 4869 436
+ 4809 123
= 4871 436
imp 4872 191
imp 4870 4873
imp 4868 4874
all 4875
= 2727 1087
imp 4877 80
all 4878
imp 4879 80
+ 959 349
= 4881 488
imp 4882 4825
imp 4880 4883
all 4884
all 4885
spec 4844 108 4847
spec 4886 17 4887
spec 4876 5 4888
spec 4864 1 4889
mp 217 4890 1040
mp 220 4891 1040
mp 223 4892 1040
mp 191 4855 4893
subst 1624 5 1 4894 1876
subst 1895 1 5 4895 1971
refl 4358
law 4897
subst 4779 5 1 4896 4898
= 1 4796
refl 222
law 4901
subst 4900 222 212 1040 4902
subst 4776 222 4358 4899 4903
subst 4775 212 4358 4904 1040
mp 4768 4773 4905
mp 2346 1040 4906
intro 4907
gen 4908
mp 4767 1040 4909
intro 4910
dne 4911
mp 37 1040 4912
intro 4913
gen 4914
mp 242 1040 4915
intro 4916
dne 4917
intro 4918
mp 255 1040 1040
intro 4920
intro 4921
mp 257 1040 4922
intro 4923
dne 4924
mp 255 4919 4925
intro 4926
mp 257 1040 4438
intro 4928
dne 4929
mp 250 4927 4930
intro 4931
mp 258 4932 1040
intro 4933
mp 243 1040 1040
intro 4935
intro 4936
mp 245 1040 4937
intro 4938
dne 4939
mp 243 4934 4940
intro 4941
mp 237 1040 1040
intro 4943
intro 4944
mp 245 1040 4945
intro 4946
dne 4947
mp 237 4942 4948
intro 4949
mp 246 4950 1040
intro 4951
intro 4952
gen 4953
gen 4954
gen 4955
gen 4956
mp 264 4765 4957
intro 4958
s 4774
+ 4960 1
= 4961 4774
imp 4962 80
all 4963
imp 4964 80
spec 168 219 1040
+ 4796 1
= 4967 4774
imp 4968 80
all 4969
imp 4970 80
= 4961 4796
imp 4972 80
all 4973
imp 4974 80
+ 3991 212
s 4976
+ 4977 1
* 431 17
+ 4979 123
= 4978 4980
imp 4981 80
all 4982
imp 4983 80
+ 4980 1
= 4985 5
imp 4986 80
all 4987
imp 4988 80
= 4978 5
imp 4990 80
all 4991
imp 4992 80
imp 4989 4993
imp 4984 4994
* 958 123
+ 4996 349
s 4997
+ 4998 1
= 4999 17
imp 5000 80
all 5001
imp 5002 80
= 4999 5
imp 5004 80
all 5005
imp 5006 80
imp 104 5007
imp 5003 5008
all 5009
s 219
spec 121 5011 1040
spec 5010 222 5012
spec 4995 219 5013
+ 3604 213
+ 5015 1
= 5016 4796
imp 5017 80
all 5018
imp 5019 80
= 4961 5015
imp 5021 80
all 5022
imp 5023 80
+ 3991 431
= 4978 5025
imp 5026 80
all 5027
imp 5028 80
+ 5025 1
= 5030 5
imp 5031 80
all 5032
imp 5033 80
imp 5034 4993
imp 5029 5035
spec 5010 4394 5012
spec 5036 222 5037
+ 3604 210
+ 5039 1
= 5040 5015
imp 5041 80
all 5042
imp 5043 80
= 4961 5039
imp 5045 80
all 5046
imp 5047 80
+ 3991 213
= 4978 5049
imp 5050 80
all 5051
imp 5052 80
+ 5049 1
= 5054 5
imp 5055 80
all 5056
imp 5057 80
imp 5058 4993
imp 5053 5059
+ 218 233
spec 5010 5061 5012
spec 5060 4394 5062
= 5011 5061
= 4960 1
imp 5065 4993
spec 106 5011 1040
spec 5066 5061 5067
= 1 5039
addS 218 108
law 5070
refl 5061
law 5072
subst 5069 5061 5011 5071 5073
mp 5064 5068 5074
mp 5048 5063 5075
+ 3604 1
= 5077 3604
imp 5078 80
all 5079
imp 5080 80
+ 3991 1
= 5082 3991
imp 5083 80
all 5084
imp 5085 80
+ 3991 5
= 5054 5087
imp 5088 80
all 5089
imp 5090 80
imp 2823 5091
imp 5086 5092
+ 4996 1
= 5094 4996
imp 5095 80
all 5096
imp 5097 80
+ 4996 17
+ 5099 1
+ 4996 5
= 5100 5101
imp 5102 80
all 5103
imp 5104 80
imp 104 5105
imp 5098 5106
all 5107
* 1087 212
+ 5109 1
= 5110 108
imp 5111 80
all 5112
imp 5113 80
+ 5109 17
+ 5115 1
= 5116 131
imp 5117 80
all 5118
imp 5119 80
imp 104 5120
imp 5114 5121
all 5122
all 5123
spec 140 218 1040
spec 5124 218 5125
spec 5108 233 5126
spec 5093 210 5127
spec 88 218 1040
mp 5081 5128 5129
mp 217 5130 1040
mp 5044 5076 5131
mp 5024 5038 5132
+ 508 1
= 5134 4796
imp 5135 80
all 5136
imp 5137 80
= 5016 508
imp 5139 80
all 5140
imp 5141 80
= 5030 4979
imp 5143 80
all 5144
imp 5145 80
+ 4979 1
= 5147 5
imp 5148 80
all 5149
imp 5150 80
imp 5151 5034
imp 5146 5152
+ 4996 958
+ 5154 1
= 5155 17
imp 5156 80
all 5157
imp 5158 80
= 5155 5
imp 5160 80
all 5161
imp 5162 80
imp 104 5163
imp 5159 5164
all 5165
spec 121 4394 1040
spec 5166 221 5167
spec 5153 222 5168
* 213 155
+ 5170 1
= 5171 508
imp 5172 80
all 5173
imp 5174 80
= 5016 5170
imp 5176 80
all 5177
imp 5178 80
* 431 233
= 5030 5180
imp 5181 80
all 5182
imp 5183 80
+ 5180 1
= 5185 5
imp 5186 80
all 5187
imp 5188 80
imp 5189 5034
imp 5184 5190
spec 5166 4390 5167
spec 5191 221 5192
= 4394 4390
= 5015 1
imp 5195 5034
spec 106 4394 1040
spec 5196 4390 5197
= 1 5170
mulS 210 5
law 5200
refl 4390
law 5202
subst 5199 4390 4394 5201 5203
mp 5194 5198 5204
mp 5179 5193 5205
= 5185 610
imp 5207 80
all 5208
imp 5209 80
imp 2795 5210
imp 3990 5211
= 2727 958
imp 5213 80
all 5214
imp 5215 80
* 958 17
+ 5217 1
= 5218 959
imp 5219 80
all 5220
imp 5221 80
imp 104 5222
imp 5216 5223
all 5224
+ 1087 1
= 5226 108
imp 5227 80
all 5228
imp 5229 80
* 1087 17
+ 5231 1
= 5232 144
imp 5233 80
all 5234
imp 5235 80
imp 104 5236
imp 5230 5237
all 5238
all 5239
spec 153 210 1040
spec 5240 210 5241
spec 5225 6 5242
spec 5212 1 5243
mp 3986 5244 4024
mp 173 5245 1040
mp 5175 5206 5246
mp 5142 5169 5247
= 222 222
spec 5136 17 1040
mp 5249 5250 4902
intro 5251
mp 5138 5248 5252
mp 5020 5133 5253
mp 4975 5014 5254
= 222 219
= 4796 1
imp 5257 4989
spec 106 222 1040
spec 5258 219 5259
= 1 4774
refl 219
law 5262
subst 5261 219 212 1040 5263
subst 5257 212 219 5264 1040
mp 5256 5260 5265
mp 4971 5255 5266
mp 4965 4966 5267
intro 5268
imp 191 80
spec 208 1 1040
spec 207 5 5271
mp 5270 5272 1040
mp 173 5269 5273
intro 5274
dne 5275
intro 5276
intro 5277
intro 5278
gen 5279
gen 5280
gen 5281
gen 5282
gen 5283
gen 5284
mp 232 4959 5285
intro 5286
imp 1895 80
spec 197 1 1040
spec 196 5 5289
imp 117 80
imp 5291 4783
spec 193 5 1040
spec 5292 1 5293
mp 187 5294 1040
mp 191 5290 5295
imp 848 117
spec 106 5 1040
spec 5297 1 5298
subst 1895 1 5 1040 1971
mp 100 5299 5300
mp 104 1040 5301
intro 5302
mp 5288 5296 5303
intro 5304
gen 5305
gen 5306
mp 209 5287 5307
intro 5308
= 156 17
imp 5310 80
all 5311
imp 5312 80
spec 168 5 1040
= 373 17
imp 5315 80
all 5316
imp 5317 80
imp 104 2795
imp 5318 5319
spec 3833 1 3834
spec 5320 5 5321
imp 849 2795
imp 117 5323
spec 197 5 1040
spec 5324 1 5325
mp 104 5326 1040
mp 174 5327 1040
mp 173 5322 5328
mp 191 5329 1040
mp 5313 5314 5330
intro 5331
dne 5332
intro 5333
intro 5334
gen 5335
gen 5336
mp 202 5309 5337
intro 5338
mp 179 2847 1040
= 211 108
imp 5341 80
all 5342
imp 5343 80
spec 5342 1 1040
+ 210 5
= 5346 1
= 1 129
refl 131
law 5349
subst 5348 131 17 1040 5350
subst 715 17 131 5351 2271
= 5346 124
subst 1624 5 180 1040 1876
+ 51 4769
+ 108 180
+ 123 6
= 1 5357
= 5357 1
+ 108 402
+ 51 5
+ 123 5361
= 5362 1
+ 51 109
+ 123 5
+ 51 5365
= 5366 402
= 124 2749
spec 15 108 1040
spec 5368 1 5369
refl 5364
law 5371
subst 5367 109 4769 5370 5372
+ 123 402
+ 51 124
= 5374 5375
+ 212 8
+ 5 577
= 5377 5378
all 5379
spec 34 108 1040
spec 5380 51 5381
spec 5376 1 5382
subst 5363 5364 5355 5373 5383
= 5357 124
= 6 1
+ 1 51
spec 15 1 1040
spec 14 51 5388
+ 5 51
= 1 5390
= 5390 1
s 1863
+ 5 0
s 5394
= 5395 180
add0 1
law 5397
refl 5393
law 5399
subst 5396 1863 1 5398 5400
addS 1 0
law 5402
subst 5392 5393 180 5401 5403
refl 5387
law 5405
subst 5391 5387 180 5404 5406
subst 5386 5387 402 5389 5407
refl 5356
law 5409
subst 5385 180 402 5408 5410
subst 5359 5360 5355 5384 5411
subst 5358 5356 5355 5412 5410
+ 51 108
+ 5414 1
+ 51 123
+ 5416 5
= 5417 1
+ 5416 1
= 5419 5375
+ 5361 1
+ 51 8
= 5421 5422
all 5423
spec 23 51 1040
spec 5424 108 5425
spec 5420 1 5426
subst 5418 5364 5355 5373 5427
= 5346 13
= 210 1
+ 108 51
spec 5368 51 5369
+ 123 51
= 1 5433
= 5433 1
+ 108 0
s 5436
+ 123 0
s 5438
= 5439 180
add0 108
law 5441
refl 5437
law 5443
subst 5440 5436 108 5442 5444
addS 108 0
law 5446
subst 5435 5437 233 5445 5447
refl 5431
law 5449
subst 5434 5431 233 5448 5450
subst 5430 5431 5414 5432 5451
refl 373
law 5453
subst 5429 233 5414 5452 5454
subst 5347 5415 5355 5428 5455
subst 5347 5355 5356 5413 5456
subst 5353 180 5 5354 5457
subst 5347 131 17 5352 5458
mp 5315 5345 5459
intro 5460
mp 5344 1040 5461
intro 5462
gen 5463
mp 183 5340 5464
intro 5465
dne 5466
mp 5318 1040 5467
intro 5468
= 108 109
= 1 5436
+ 17 0
add0 17
law 5473
refl 5472
law 5475
subst 5471 5472 17 5474 5476
subst 5470 0 1 2850 5477
subst 2395 25 5 1040 5478
mp 37 1040 5479
intro 5480
dne 5481
mp 5318 1040 5482
intro 5483
mp 179 5469 5484
intro 5485
dne 5486
mp 5318 1040 5487
intro 5488
gen 5489
mp 103 1040 5490
intro 5491
dne 5492
intro 5493
intro 5494
gen 5495
gen 5496
mp 198 5339 5497
intro 5498
imp 173 80
= 8 155
imp 5501 80
all 5502
imp 5503 80
imp 5500 5504
all 5505
imp 193 5506
all 5507
imp 93 80
= 8 0
imp 5510 80
all 5511
imp 5512 80
imp 5509 5513
all 5514
ind 193
mp 93 1040 2259
intro 5517
dne 5518
intro 5519
gen 5520
mp 5515 5516 5521
= 25 233
imp 5523 80
all 5524
imp 5525 80
= 8 210
imp 5527 80
all 5528
imp 5529 80
spec 162 1 1040
spec 161 17 5531
= 124 5
imp 5533 80
all 5534
imp 5535 80
imp 5536 80
imp 5537 2645
spec 5538 1 1040
imp 5536 2599
spec 162 17 1040
spec 5540 1 5541
mp 117 5542 1040
subst 2576 180 5 5354 5543
mp 5318 1040 5544
intro 5545
mp 5291 5539 5546
mp 4783 5532 5547
subst 5530 180 5 5354 5548
mp 5526 1040 5549
intro 5550
gen 5551
mp 183 5340 5552
intro 5553
dne 5554
mp 5504 1040 5555
intro 5556
= 8 233
imp 5558 80
all 5559
imp 5560 80
spec 93 6 1040
subst 5561 0 1 2850 5562
mp 5504 1040 5563
intro 5564
mp 179 5557 5565
intro 5566
dne 5567
intro 5568
gen 5569
intro 5570
gen 5571
mp 5508 5522 5572
mp 194 5499 5573
intro 5574
= 180 0
imp 5576 80
= 6 180
imp 5578 80
all 5579
imp 5580 80
imp 5577 5581
imp 185 5582
all 5583
= 0 0
imp 5585 80
= 0 180
imp 5587 80
all 5588
imp 5589 80
imp 5586 5590
ind 185
mp 5585 1040 2310
intro 5593
dne 5594
intro 5595
mp 5591 5592 5596
= 180 180
spec 5579 1 1040
refl 180
law 5600
mp 5598 5599 5601
intro 5602
intro 5603
intro 5604
gen 5605
mp 5584 5597 5606
mp 186 5575 5607
intro 5608
mp 173 5322 1040
spec 106 1 1040
spec 105 5 5611
subst 1624 5 1 1040 1876
mp 1895 5612 5613
mp 191 5610 5614
mp 5313 5314 5615
intro 5616
intro 5617
gen 5618
gen 5619
mp 177 5609 5620
intro 5621
nz 1
law 5623
+ 5 180
= 5625 5394
+ 1 6
= 5627 1863
= 6 0
imp 5628 5629
+ 1 155
= 5631 13
= 155 5
imp 5632 5633
all 5634
spec 46 180 1040
spec 5635 0 5636
spec 5630 5 5637
+ 17 6
= 5639 1
+ 155 5
= 5641 1
= 1 5472
add0 5
law 5644
refl 5394
law 5646
subst 5643 5394 5 5645 5647
subst 5642 5 5394 5648 1040
+ 51 13
= 1 5641
+ 51 17
+ 5652 5
= 5653 1
+ 51 18
= 5655 402
= 25 42
spec 15 5 1040
spec 5657 1 5658
refl 5422
law 5660
subst 5656 8 13 5659 5661
+ 5652 1
+ 51 25
= 5663 5664
spec 5424 5 5425
spec 5665 1 5666
subst 5654 5422 5650 5662 5667
= 5641 13
spec 5657 51 5658
+ 17 51
= 1 5671
= 5671 1
s 5472
= 5674 180
refl 5395
law 5676
subst 5675 5394 5 5645 5677
addS 5 0
law 5679
subst 5673 5395 6 5678 5680
refl 5390
law 5682
subst 5672 5390 6 5681 5683
subst 4338 5390 5361 5670 5684
refl 7
law 5686
subst 5669 6 5361 5685 5687
subst 5642 5421 5650 5668 5688
subst 5651 7 5650 5689 5687
+ 5 402
+ 17 5361
= 5692 1
+ 17 402
= 5694 5664
+ 108 8
+ 5 109
= 5696 5697
all 5698
spec 34 5 1040
spec 5699 51 5700
spec 5695 1 5701
subst 5693 5422 5650 5662 5702
= 5639 25
refl 5625
law 5705
subst 5704 180 402 5408 5706
subst 5640 5691 5650 5703 5707
subst 5640 5650 7 5690 5708
subst 5640 7 5394 5649 5709
mp 5626 5638 5710
mp 5576 5624 5711
mp 80 1040 5712
intro 5713
gen 5714
mp 166 1040 5715
intro 5716
dne 5717
intro 5718
gen 5719
mp 169 5622 5720
intro 5721
spec 2634 1 1040
+ 233 5
= 5724 180
= 1 131
refl 25
law 5727
subst 5726 25 5 1040 5728
subst 1624 5 25 5729 1876
= 5724 1
+ 51 42
s 25
s 131
= 1 5734
= 5734 1
+ 42 51
+ 5 108
+ 5738 51
= 5739 1
+ 1 5652
= 5691 5422
spec 34 1 1040
spec 33 51 5743
spec 5742 17 5744
+ 1 5671
+ 5 5431
= 5747 8
= 109 4769
spec 15 17 1040
spec 5749 51 5750
refl 5746
law 5752
subst 5748 5671 5652 5751 5753
+ 5738 1
= 5755 5697
spec 23 1 1040
spec 22 17 5757
spec 5756 51 5758
subst 5740 5746 5741 5754 5759
subst 5740 5741 5732 5745 5760
s 42
= 1 5739
+ 42 0
s 5764
+ 5738 0
s 5766
= 5767 180
add0 42
law 5769
refl 5765
law 5771
subst 5768 5764 42 5770 5772
addS 42 0
law 5774
subst 5740 5765 5762 5773 5775
refl 5737
law 5777
subst 5763 5737 5762 5776 5778
= 5734 180
spec 5749 1 5750
refl 5733
law 5782
subst 5780 25 42 5781 5783
subst 5736 5762 5737 5779 5784
subst 5736 5737 5732 5761 5785
subst 5735 5733 5732 5786 5783
+ 5414 5
= 5788 1
+ 51 131
= 5790 402
refl 5664
law 5792
subst 5791 25 42 5781 5793
= 5415 5364
spec 5424 17 5425
spec 5795 1 5796
subst 5789 5664 5732 5794 5797
= 5724 13
= 233 1
= 1 5431
= 5431 1
= 5437 180
refl 5674
law 5804
subst 5803 5472 17 5474 5805
addS 17 0
law 5807
subst 5802 5674 155 5806 5808
refl 5671
law 5810
subst 5801 5671 155 5809 5811
subst 5800 5671 5652 5751 5812
refl 156
law 5814
subst 5799 155 5652 5813 5815
subst 5731 5663 5732 5798 5816
subst 5731 5732 5733 5787 5817
subst 5725 25 5 5730 5818
mp 157 5723 5819
intro 5820
mp 2636 1040 5821
intro 5822
gen 5823
mp 103 1040 5824
intro 5825
dne 5826
intro 5827
gen 5828
gen 5829
mp 163 5722 5830
intro 5831
= 2364 142
imp 5833 80
all 5834
imp 5835 80
* 349 123
+ 5837 1
= 5838 2363
imp 5839 80
all 5840
imp 5841 80
* 5 108
+ 5843 755
+ 2363 5844
= 5845 142
spec 5840 5844 1040
* 17 123
+ 5848 61
+ 5837 5849
= 5850 535
+ 212 5
+ 349 17
= 1 5853
refl 5852
law 5855
subst 5854 5852 123 1040 5856
subst 1048 123 5852 5857 2763
* 5853 5
+ 5848 5859
+ 5837 5860
* 5853 1
= 5861 5862
= 1 5365
refl 109
law 5865
subst 5864 109 17 1040 5866
subst 715 17 109 5867 2271
= 5861 1
* 108 212
+ 5843 5870
+ 2126 5871
+ 61 5872
* 5852 109
* 5853 5365
= 1 5875
= 5875 1
+ 5 212
* 5878 4769
+ 17 349
+ 5 123
* 5880 5881
= 5882 1
+ 61 5843
+ 2126 5870
+ 5884 5885
+ 1042 5848
* 123 349
+ 350 5888
+ 5887 5889
= 5890 1
+ 5843 5885
+ 61 5892
+ 5848 5889
+ 1042 5894
+ 1042 1
= 5895 5896
+ 350 1
+ 5848 5898
+ 5848 1
+ 350 5900
= 5899 5901
+ 5870 8
+ 5870 1
+ 5 5904
= 5903 5905
all 5906
spec 34 5843 1040
spec 5907 2126 5908
spec 5902 5870 5909
refl 5893
law 5911
subst 5897 5892 5872 5910 5912
+ 5887 1
+ 1042 5900
= 5914 5915
* 17 108
+ 5917 5
+ 5918 1
+ 5917 8
= 5919 5920
all 5921
spec 23 61 1040
spec 5922 5843 5923
spec 5916 5885 5924
subst 5891 5893 5873 5913 5925
* 5 4769
* 212 4769
+ 5927 5928
* 17 5881
* 349 5881
+ 5930 5931
= 5932 1
+ 5884 5928
+ 5887 5931
= 5935 5914
= 5931 1
+ 650 2363
+ 2388 5837
= 5939 1
+ 2126 2363
+ 350 5837
= 5942 5898
= 1127 3366
spec 63 212 1040
spec 5944 108 5945
refl 5941
law 5947
subst 5943 2363 5870 5946 5948
+ 1 5837
= 5939 5950
spec 5944 1 5945
refl 5938
law 5953
subst 5951 650 2126 5952 5954
subst 5940 5941 5885 5949 5955
* 349 8
+ 2388 1127
= 5957 5958
* 436 8
+ 2416 1276
= 5960 5961
all 5962
spec 71 212 1040
spec 5963 1 5964
spec 5959 108 5965
subst 5937 5938 5885 5956 5966
refl 5934
law 5968
subst 5936 5928 5885 5967 5969
+ 1 5931
= 5932 5971
= 5930 1
+ 56 5843
+ 66 5848
+ 1 5848
= 5975 5976
refl 5974
law 5978
subst 5977 56 61 1514 5979
* 108 8
+ 144 1622
= 5981 5982
all 5983
spec 71 5 1040
spec 5984 1 5985
spec 69 108 5986
subst 5973 5974 5884 5980 5987
refl 5929
law 5989
subst 5972 5927 5884 5988 5990
subst 5933 5934 5886 5970 5991
* 5880 1
+ 67 1127
= 5993 5994
* 131 1
+ 1622 56
= 5996 5997
all 5998
spec 77 5 1040
spec 5999 212 6000
spec 5995 4769 6001
subst 5883 5929 5886 5992 6002
subst 5883 5886 5873 5926 6003
* 5878 109
* 5880 5365
= 6006 5993
refl 6005
law 6008
subst 6007 109 4769 5370 6009
* 1 5365
= 5875 6011
+ 1 349
= 1055 6013
spec 15 212 1040
spec 6014 5 6015
refl 5874
law 6017
subst 6012 5852 5878 6016 6018
subst 5877 6005 5879 6010 6019
subst 5877 5879 5873 6004 6020
subst 5876 5874 5873 6021 6018
+ 2126 5843
+ 61 6023
+ 5870 6024
+ 350 5848
+ 1042 6026
+ 5888 6027
= 6028 1
+ 5870 6023
+ 61 6030
+ 5888 6026
+ 1042 6032
= 6033 5896
= 6032 1
+ 5870 5843
+ 2126 6036
+ 5888 5848
+ 350 6038
= 6039 5898
+ 5888 1
+ 1 5888
= 6041 6042
spec 15 5870 1040
spec 6043 5843 6044
refl 6037
law 6046
subst 6040 6036 5871 6045 6047
+ 5888 5898
+ 350 6041
= 6049 6050
* 212 436
+ 6052 8
+ 6052 1
+ 5 6054
= 6053 6055
all 6056
spec 34 5870 1040
spec 6057 2126 6058
spec 6051 5843 6059
subst 6035 6037 5872 6048 6060
refl 6031
law 6062
subst 6034 6030 5872 6061 6063
+ 5888 5896
+ 1042 6041
= 6065 6066
spec 6057 61 6058
spec 6067 6023 6068
subst 6029 6031 5873 6064 6069
* 5852 1
+ 5843 6071
+ 5870 6072
+ 5888 5860
= 6074 6041
= 5860 1
+ 61 2126
+ 5843 6077
+ 1042 350
+ 5848 6079
= 6080 1
+ 5843 2126
+ 61 6082
+ 5848 350
+ 1042 6084
= 6085 5896
= 5900 5976
spec 15 5843 1040
spec 6087 2126 6088
refl 6083
law 6090
subst 6086 6082 6023 6089 6091
+ 5848 5896
= 6093 5915
spec 5907 61 5908
spec 6094 2126 6095
subst 6081 6083 6024 6092 6096
= 5860 5900
= 5859 1
* 5878 1
* 5880 5
= 6101 1
+ 56 650
+ 66 2388
= 6104 1
+ 61 650
+ 1042 2388
= 6107 5896
refl 6106
law 6109
subst 6108 650 2126 5952 6110
+ 1 2388
= 6104 6112
refl 6103
law 6114
subst 6113 56 61 1514 6115
subst 6105 6106 6077 6111 6116
spec 5995 1 6001
subst 6102 6103 6077 6117 6118
= 5859 61
refl 6071
law 6121
subst 6120 5852 5878 6016 6122
subst 6099 6100 6077 6119 6123
refl 6072
law 6125
subst 6098 6071 6077 6124 6126
subst 6076 6078 6024 6097 6127
refl 6073
law 6129
subst 6075 6072 6024 6128 6130
+ 1 5860
= 5861 6132
+ 2363 6072
refl 6134
law 6135
subst 6133 2363 5870 5946 6136
subst 5869 6073 6025 6131 6137
subst 5869 6025 5873 6070 6138
subst 5869 5873 5874 6022 6139
subst 5863 109 17 5868 6140
subst 5851 5852 123 5858 6141
mp 5846 5847 6142
intro 6143
mp 5842 1040 6144
intro 6145
gen 6146
mp 112 1040 6147
intro 6148
dne 6149
mp 5836 1040 6150
intro 6151
gen 6152
mp 127 1040 6153
intro 6154
dne 6155
intro 6156
intro 6157
gen 6158
gen 6159
gen 6160
gen 6161
mp 154 5832 6162
intro 6163
+ 212 108
+ 6165 1
= 6166 129
imp 6167 80
all 6168
imp 6169 80
+ 349 123
+ 6171 1
= 6172 6165
imp 6173 80
all 6174
imp 6175 80
+ 6165 8
= 6177 129
spec 6174 8 1040
+ 6171 18
= 6180 4769
+ 5853 1
= 6180 6182
= 6180 1
+ 108 212
+ 5 6185
+ 1 6186
+ 5852 109
+ 5853 5365
= 1 6189
= 6189 1
+ 5878 4769
+ 5880 5881
= 6193 1
+ 1 6185
+ 5 6195
spec 5699 1 5700
spec 32 6185 6197
+ 212 4769
+ 5 6199
+ 349 5881
+ 17 6201
= 6202 25
= 6201 1
+ 1 6165
+ 5 6171
= 6206 8
spec 6014 108 6015
refl 6205
law 6209
subst 6207 6165 6185 6208 6210
+ 349 8
+ 5 1055
= 6212 6213
+ 436 8
+ 5 1204
= 6215 6216
all 6217
spec 34 212 1040
spec 6218 1 6219
spec 6214 108 6220
subst 6204 6205 6195 6211 6221
refl 6200
law 6223
subst 6203 6199 6195 6222 6224
+ 5880 1
+ 17 1055
= 6226 6227
+ 131 1
= 6229 5696
all 6230
spec 23 5 1040
spec 6231 212 6232
spec 6228 4769 6233
subst 6194 6200 6196 6225 6234
subst 6194 6196 6187 6198 6235
+ 5878 109
+ 5880 5365
= 6238 6226
refl 6237
law 6240
subst 6239 109 4769 5370 6241
+ 1 5365
= 6189 6243
refl 6188
law 6245
subst 6244 5852 5878 6016 6246
subst 6191 6237 6192 6242 6247
subst 6191 6192 6187 6236 6248
subst 6190 6188 6187 6249 6246
+ 6185 13
+ 123 349
+ 5 17
+ 6252 6253
= 6254 1
+ 1 5878
+ 108 6256
+ 5 5880
+ 123 6258
= 6259 1
+ 108 5878
+ 1 6261
+ 123 5880
+ 5 6263
= 6264 8
+ 123 25
+ 17 124
= 6266 6267
spec 5380 5 5381
spec 6268 212 6269
refl 6262
law 6271
subst 6265 6261 6186 6270 6272
+ 123 8
+ 5 124
= 6274 6275
spec 5380 1 5381
spec 6276 5878 6277
subst 6260 6262 6187 6273 6278
+ 212 13
+ 108 6280
+ 349 6253
+ 123 6282
= 6283 124
= 6282 1
+ 1 5852
+ 5 5853
= 6287 8
refl 6286
law 6289
subst 6288 5852 5878 6016 6290
spec 6214 5 6220
subst 6285 6286 6256 6291 6292
refl 6281
law 6294
subst 6284 6280 6256 6293 6295
+ 6252 1
+ 123 1055
= 6297 6298
+ 5852 1
= 6300 5377
all 6301
spec 23 108 1040
spec 6302 212 6303
spec 6299 13 6304
subst 6255 6281 6257 6296 6305
subst 6255 6257 6187 6279 6306
+ 6185 8
+ 6252 18
= 6309 6297
refl 6308
law 6311
subst 6310 8 13 5659 6312
+ 1 18
= 6180 6314
refl 6177
law 6316
subst 6315 6165 6185 6208 6317
subst 6184 6308 6251 6313 6318
subst 6184 6251 6187 6307 6319
subst 6184 6187 6188 6250 6320
subst 6183 109 17 5868 6321
subst 6181 5852 123 5858 6322
mp 6178 6179 6323
intro 6324
mp 6176 1040 6325
intro 6326
gen 6327
mp 112 1040 6328
intro 6329
dne 6330
mp 6170 1040 6331
intro 6332
gen 6333
mp 127 1040 6334
intro 6335
dne 6336
intro 6337
intro 6338
gen 6339
gen 6340
gen 6341
gen 6342
mp 141 6164 6343
intro 6344
= 124 17
imp 6346 80
all 6347
imp 6348 80
= 6274 17
spec 2617 8 1040
+ 212 18
= 6352 1
= 6352 13
+ 212 17
= 1 6355
refl 5365
law 6357
subst 6356 5365 108 1040 6358
refl 108
law 6360
subst 941 108 5365 6359 6361
+ 1 5881
+ 5365 1
+ 6355 5
= 1 6365
= 6365 1
+ 5881 1
+ 17 212
+ 6369 5
= 6370 1
+ 5 2749
spec 32 123 6197
+ 17 5852
= 6374 25
= 577 2752
spec 15 123 1040
spec 6376 1 6377
refl 6275
law 6379
subst 6375 124 2749 6378 6380
+ 6369 1
+ 17 577
= 6382 6383
spec 6231 123 6232
spec 6384 1 6385
subst 6371 6275 6372 6381 6386
subst 6371 6372 6363 6373 6387
= 6365 13
spec 6376 5 6377
refl 6364
law 6391
subst 6389 5365 5881 6390 6392
subst 6367 6368 6363 6388 6393
subst 6366 6364 6363 6394 6392
+ 123 13
+ 212 6253
= 6397 1
+ 5 6355
= 6399 8
refl 6243
law 6401
subst 6400 5365 5881 6390 6402
all 6214
spec 34 123 1040
spec 6404 1 6405
spec 5379 5 6406
subst 6398 6243 6363 6403 6407
= 6352 577
refl 6274
law 6410
subst 6409 8 13 5659 6411
subst 6353 6396 6363 6408 6412
subst 6353 6363 6364 6395 6413
subst 6354 5365 108 6362 6414
subst 6353 109 17 5868 6415
mp 6350 6351 6416
intro 6417
mp 2619 1040 6418
intro 6419
gen 6420
mp 112 1040 6421
intro 6422
dne 6423
mp 6349 1040 6424
intro 6425
gen 6426
mp 112 1040 6427
intro 6428
dne 6429
intro 6430
intro 6431
gen 6432
gen 6433
gen 6434
mp 122 6345 6435
intro 6436
= 5394 1
spec 102 0 1040
= 5472 1
subst 6440 5 1 1040 5645
mp 6438 6439 6441
intro 6442
intro 6443
gen 6444
gen 6445
mp 107 6437 6446
intro 6447
= 5387 180
spec 96 51 1040
= 1 6
subst 6451 180 402 5408 5601
subst 5392 402 180 6452 5389
mp 6449 6450 6453
intro 6454
gen 6455
mp 99 6448 6456
intro 6457
spec 91 1 1040
spec 3 1 1040
mp 3 6459 6460
intro 6461
gen 6462
mp 94 6458 6463
intro 6464
= 1863 1
spec 86 0 1040
mp 6466 6467 5398
intro 6468
gen 6469
mp 89 6465 6470
intro 6471
spec 81 1 1040
spec 53 1 1040
mp 53 6473 6474
intro 6475
gen 6476
mp 84 6472 6477
intro 6478
+ 108 17
* 6480 5
= 6481 1
* 1 18
* 5 6480
= 6484 1
+ 637 61
+ 5843 1042
= 6487 1
+ 67 61
+ 144 1042
= 6490 883
spec 63 1 1040
spec 62 5 6492
refl 6489
law 6494
subst 6491 61 56 6493 6495
+ 1 1042
= 6487 6497
spec 62 17 6492
refl 6486
law 6500
subst 6498 637 67 6499 6501
subst 6488 6489 74 6496 6502
* 5 109
+ 5843 56
= 6504 6505
spec 71 1 1040
spec 70 17 6507
spec 6506 5 6508
subst 6485 6486 74 6503 6509
* 6480 1
* 1 6480
= 6511 6512
spec 63 18 1040
spec 6513 1 6514
subst 6482 6483 74 6510 6515
gen 6516
gen 6517
gen 6518
mp 78 6479 6519
intro 6520
* 17 5625
* 17 180
+ 66 6523
= 6522 6524
imp 69 6525
all 6526
* 5 1863
* 5 0
+ 56 6529
= 6528 6530
ind 69
* 17 5394
= 6533 1
= 66 1
+ 56 0
+ 66 0
= 6537 905
* 17 0
= 1 6539
mul0 5
law 6541
refl 6529
law 6543
subst 6540 6529 0 6542 6544
refl 6536
law 6546
subst 6538 0 6529 6545 6547
= 1 6537
add0 56
law 6550
subst 6549 6536 56 6551 6547
subst 6535 6536 6530 6548 6552
= 6533 67
refl 6528
law 6555
subst 6554 1863 1 5398 6556
subst 6534 56 6530 6553 6557
mp 6531 6532 6558
* 108 5639
= 6560 1
* 17 9
s 18
* 108 6563
= 6564 1
+ 65 17
* 108 18
+ 6567 108
= 6568 1
+ 68 17
+ 869 144
+ 6571 108
= 6572 1
+ 67 17
+ 66 6574
+ 144 108
+ 869 6576
= 6577 870
* 108 6
= 1 6579
mulS 17 1
law 6581
refl 6523
law 6583
subst 6580 6523 6574 6582 6584
refl 6575
law 6586
subst 6578 6574 6523 6585 6587
+ 6571 1
+ 869 883
= 6589 6590
+ 2348 1
+ 831 8
= 6592 6593
all 6594
spec 23 66 1040
spec 6595 67 6596
spec 6591 17 6597
subst 6573 6575 6524 6588 6598
= 6568 4769
refl 6566
law 6601
subst 6600 65 68 1040 6602
subst 6569 6570 6524 6599 6603
mulS 17 8
law 6605
subst 6565 6566 6524 6604 6606
= 6560 1622
addS 5 1
law 6609
refl 6522
law 6611
subst 6608 5625 9 6610 6612
subst 6561 6562 6524 6607 6613
intro 6614
gen 6615
mp 6527 6559 6616
gen 6617
gen 6618
mp 72 6521 6619
intro 6620
* 5 180
= 6622 4104
imp 62 6623
all 6624
* 1 0
= 6626 48
ind 62
= 6529 1
* 0 5
= 1 6630
spec 49 1 1040
refl 48
law 6633
subst 6631 48 0 6632 6634
mul0 1
law 6636
subst 6629 0 48 6635 6637
mp 6627 6628 6638
* 17 6
= 6640 1
+ 56 5
+ 66 17
= 6643 1
+ 61 5
* 6 17
= 1 6646
spec 59 1 1040
spec 58 5 6648
refl 4104
law 6650
subst 6647 4104 6645 6649 6651
= 6643 42
refl 6642
law 6654
subst 6653 56 61 1040 6655
subst 6644 6645 4104 6652 6656
mulS 5 1
law 6658
subst 6641 6642 4104 6657 6659
intro 6660
gen 6661
mp 6625 6639 6662
gen 6663
mp 64 6621 6664
intro 6665
* 6 180
+ 6622 180
= 6667 6668
imp 58 6669
all 6670
+ 6626 0
= 4262 6672
ind 58
= 4266 1
+ 6529 0
= 1 6676
add0 6626
law 6678
refl 6672
law 6680
subst 6677 6672 6626 6679 6681
= 1 6529
refl 6626
law 6684
subst 6683 6626 0 6637 6685
subst 2243 6626 6672 6682 6686
subst 6675 0 6672 6687 4270
mp 6673 6674 6688
* 155 6
= 6690 1
+ 2653 155
= 6692 1
+ 57 6
+ 66 5
+ 6695 155
= 6696 1
+ 57 5
s 6698
+ 6695 17
s 6700
= 6701 1
+ 6642 1
s 6703
+ 6643 5
s 6705
= 6706 1
+ 6642 180
+ 6643 6
= 6709 5627
= 1 6640
refl 6622
law 6712
subst 6711 6622 6642 6659 6713
refl 6708
law 6715
subst 6710 6642 6622 6714 6716
= 1 6709
addS 6642 1
law 6719
subst 6718 6708 6704 6720 6716
subst 6707 6708 6668 6717 6721
= 6701 180
+ 6695 1
+ 905 5
= 6724 6725
+ 869 5
+ 6727 1
+ 870 5
= 6728 6729
all 6730
spec 29 56 1040
spec 6731 1 6732
spec 6726 5 6733
refl 6699
law 6735
subst 6723 6698 6703 6734 6736
subst 6702 6704 6668 6722 6737
addS 57 5
law 6739
subst 6697 6699 6668 6738 6740
= 6692 5631
subst 6742 55 57 1040 4409
subst 6693 6694 6668 6741 6743
mulS 6 1
law 6745
subst 6691 4407 6668 6744 6746
intro 6747
gen 6748
mp 6671 6689 6749
gen 6750
mp 60 6666 6751
intro 6752
* 51 180
= 6754 180
imp 53 6755
all 6756
* 51 0
= 6758 0
ind 53
mul0 51
law 6761
mp 6759 6760 6762
* 51 6
= 6764 1
+ 52 51
+ 330 51
= 6767 1
+ 52 0
s 6769
+ 330 0
s 6771
= 6772 1
s 52
= 331 180
refl 6774
law 6776
subst 6775 52 1 1040 6777
= 6772 180
add0 52
law 6780
refl 6770
law 6782
subst 6779 6769 52 6781 6783
subst 6773 6774 180 6778 6784
addS 52 0
law 6786
subst 6768 6770 180 6785 6787
mulS 51 1
law 6789
subst 6765 6766 180 6788 6790
intro 6791
gen 6792
mp 6757 6763 6793
mp 54 6753 6794
intro 6795
* 0 180
= 6797 0
imp 49 6798
all 6799
* 0 0
= 6801 0
ind 49
mul0 0
law 6804
mp 6802 6803 6805
* 0 6
= 6807 1
+ 48 0
+ 6630 0
= 6810 1
add0 48
law 6812
subst 6811 48 0 1040 6813
mulS 0 1
law 6815
subst 6808 6809 0 6814 6816
intro 6817
gen 6818
mp 6800 6806 6819
mp 50 6796 6820
intro 6821
= 109 25
imp 6823 2346
= 124 8
= 123 5
imp 6825 6826
all 6827
spec 40 17 1040
spec 6828 5 6829
spec 6824 1 6830
= 131 1
= 5738 1
spec 14 5 5388
subst 6833 13 8 6834 1040
subst 6832 42 8 6835 5781
mp 36 6831 6836
intro 6837
gen 6838
gen 6839
gen 6840
mp 47 6822 6841
intro 6842
+ 17 180
= 6844 5625
imp 6845 37
imp 38 6846
all 6847
= 5394 1863
imp 6849 100
ind 38
subst 6440 1863 1 5398 1040
subst 848 5394 1 6852 5648
intro 6853
mp 6850 6851 6854
= 5733 9
inj 25 8
law 6857
+ 108 6
= 6859 1
subst 6860 5625 9 6610 1040
= 1 6859
addS 17 1
law 6863
refl 6844
law 6865
subst 6862 6844 5733 6864 6866
subst 5736 6844 9 6861 6867
mp 6856 6858 6868
mp 36 1040 6869
intro 6870
intro 6871
gen 6872
mp 6848 6855 6873
gen 6874
gen 6875
mp 41 6843 6876
intro 6877
+ 108 18
= 6879 1
+ 6480 5
= 6881 1
+ 6253 1
+ 17 108
+ 6884 1
+ 17 109
= 6885 6886
spec 6231 17 6232
spec 6887 1 6888
= 6881 13
spec 5749 5 5750
refl 19
law 6892
subst 6890 18 6253 6891 6893
subst 6882 6883 31 6889 6894
= 1 6881
+ 6480 1
+ 108 25
= 6897 6898
= 6364 6274
all 6900
spec 23 17 1040
spec 6901 5 6902
spec 6899 1 6903
subst 6896 19 20 6904 6893
subst 6880 19 31 6895 6905
gen 6906
gen 6907
gen 6908
mp 35 6878 6909
intro 6910
+ 17 13
+ 131 17
= 1 6913
spec 6901 1 6902
spec 6230 5 6915
refl 26
law 6917
subst 6914 26 6912 6916 6918
= 6879 109
refl 20
law 6921
subst 6920 8 13 5659 6922
subst 6880 6912 26 6919 6923
subst 6882 20 26 6924 6904
gen 6925
gen 6926
gen 6927
mp 30 6911 6928
intro 6929
+ 18 180
+ 17 5625
= 6931 6932
imp 21 6933
all 6934
+ 8 0
+ 5 1863
= 6936 6937
ind 21
+ 18 0
= 6940 1
= 18 25
= 1 5394
refl 1863
law 6944
subst 6943 1863 1 5398 6945
refl 8
law 6947
subst 6942 1 1863 6946 6948
add0 8
law 6950
subst 6941 8 6937 6949 6951
mp 6938 6939 6952
+ 6480 6
= 6954 1
s 19
s 6881
= 6957 1
s 20
s 6879
= 6960 1
+ 17 9
+ 108 6563
= 6963 109
= 1 5639
subst 6965 5625 9 6610 5706
refl 6962
law 6967
subst 6964 9 5625 6966 6968
= 1 6963
addS 17 8
law 6971
subst 6970 6962 6959 6972 6968
subst 6961 6962 6932 6969 6973
= 6957 180
refl 6956
law 6976
subst 6975 19 20 1040 6977
subst 6958 6959 6932 6974 6978
addS 18 1
law 6980
subst 6955 6956 6932 6979 6981
intro 6982
gen 6983
mp 6935 6953 6984
gen 6985
gen 6986
mp 24 6930 6987
intro 6988
+ 180 5
= 5625 6990
imp 14 6991
all 6992
= 1863 2
ind 14
+ 0 5
= 1 6996
refl 2
law 6998
subst 6997 2 1 6460 6999
subst 6438 1 2 7000 5398
mp 6994 6995 7001
= 6563 1
s 13
+ 6 17
= 1 7005
spec 11 1 1040
spec 10 5 7007
refl 6990
law 7009
subst 7006 6990 7004 7008 7010
= 6563 180
refl 9
law 7013
subst 7012 8 13 1040 7014
subst 7003 7004 6990 7011 7015
subst 5640 9 6990 7016 6610
intro 7017
gen 7018
mp 6993 7002 7019
gen 7020
mp 16 6989 7021
intro 7022
+ 6 180
s 5625
= 7024 7025
imp 10 7026
all 7027
+ 180 0
= 7029 5393
ind 10
+ 6 0
= 7032 1
subst 5578 1 1863 6946 5601
add0 180
law 7035
subst 7033 180 5393 7034 7036
mp 7030 7031 7037
+ 155 6
= 7039 1
s 7
s 5641
= 7042 1
s 9
s 6563
= 7045 180
refl 7044
law 7047
subst 7046 9 5625 6966 7048
= 7042 180
refl 7041
law 7051
subst 7050 7 9 1040 7052
subst 7043 7044 7025 7049 7053
addS 6 1
law 7055
subst 7040 7041 7025 7054 7056
intro 7057
gen 7058
mp 7028 7038 7059
gen 7060
mp 12 7023 7061
intro 7062
+ 0 180
= 7064 180
imp 3 7065
all 7066
+ 0 0
= 7068 0
ind 3
add0 0
law 7071
mp 7069 7070 7072
+ 0 6
= 7074 1
s 2
s 6996
= 7077 180
refl 7076
law 7079
subst 7078 2 1 1040 7080
addS 0 1
law 7082
subst 7075 7076 180 7081 7083
intro 7084
gen 7085
mp 7067 7073 7086
mp 4 7063 7087"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 7 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n1 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → False) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n0))))) → (∃ n5 : Nat, ((n4 * n5) = n0)))))))))) :=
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
