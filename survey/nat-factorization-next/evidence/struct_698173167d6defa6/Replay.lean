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
z
= 3 9
imp 10 5
= 1 9
imp 12 5
s 9
s 14
+ 15 1
v n5
= 16 17
imp 18 5
all 19
imp 20 5
* 3 1
v n6
= 22 23
imp 24 5
all 25
imp 26 5
= 1 14
imp 28 5
= 1 17
imp 29 30
imp 27 31
all 32
imp 33 5
imp 21 34
imp 35 5
+ 23 1
= 37 14
imp 38 5
all 39
imp 40 5
= 0 9
imp 41 42
v n4
= 44 9
imp 45 42
* 14 3
s 47
= 16 48
imp 49 5
all 50
imp 51 5
* 1 48
+ 53 14
= 0 54
imp 55 5
all 56
imp 57 5
imp 58 5
imp 52 59
imp 60 5
s 0
+ 62 1
v n8
= 63 64
imp 65 5
all 66
imp 67 5
s 3
+ 69 1
v n3
* 62 71
s 72
= 70 73
imp 74 5
all 75
imp 76 5
* 1 73
+ 78 3
= 44 79
imp 80 5
all 81
imp 82 5
imp 83 5
imp 77 84
imp 85 5
v n11
* 3 87
s 88
+ 89 1
s 62
* 91 71
s 92
= 90 93
imp 94 5
all 95
imp 96 5
* 1 93
+ 98 88
= 44 99
imp 100 5
all 101
imp 102 5
imp 103 5
imp 97 104
imp 105 5
imp 86 106
imp 68 107
all 108
all 109
s 71
+ 111 1
s 23
* 113 3
s 114
= 112 115
imp 116 5
all 117
imp 118 5
* 1 115
+ 120 71
= 0 121
imp 122 5
all 123
imp 124 5
imp 125 5
imp 119 126
imp 127 5
imp 128 5
imp 110 129
imp 130 5
imp 131 5
imp 61 132
imp 133 5
imp 134 5
all 135
imp 136 5
imp 137 5
all 138
imp 139 5
* 1 3
= 141 17
imp 142 5
imp 140 143
imp 144 5
imp 145 5
all 146
imp 147 5
= 16 23
imp 149 5
all 150
imp 151 5
imp 45 5
* 23 1
= 154 3
imp 155 5
all 156
imp 157 5
imp 158 5
imp 153 159
imp 152 160
imp 161 5
imp 148 162
imp 163 5
imp 164 5
imp 46 165
imp 166 5
imp 167 5
imp 43 168
imp 169 5
imp 170 5
all 171
imp 172 5
imp 36 173
imp 36 5
imp 175 10
imp 176 5
imp 174 177
imp 178 5
imp 41 10
= 71 9
imp 181 10
v n7
= 63 183
imp 184 5
all 185
imp 186 5
imp 187 107
all 188
all 189
s 17
* 191 3
s 192
= 112 193
imp 194 5
all 195
imp 196 5
* 1 193
+ 198 71
= 0 199
imp 200 5
all 201
imp 202 5
imp 203 5
imp 197 204
imp 205 5
imp 206 5
imp 190 207
imp 208 5
imp 209 5
imp 61 210
imp 211 5
imp 212 5
all 213
imp 214 5
imp 215 5
all 216
imp 217 5
= 141 44
imp 219 5
imp 218 220
imp 221 5
imp 222 5
all 223
imp 224 5
imp 181 5
imp 226 159
imp 152 227
imp 228 5
imp 225 229
imp 230 5
imp 231 5
imp 182 232
imp 233 5
imp 234 5
imp 180 235
imp 236 5
imp 237 5
all 238
imp 239 5
imp 36 240
imp 175 12
imp 242 5
imp 241 243
imp 244 5
+ 0 1
= 246 3
imp 247 5
all 248
imp 249 5
imp 245 250
imp 179 251
all 252
all 253
imp 13 254
imp 11 255
imp 8 256
all 257
all 258
all 259"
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
= 59 589
imp 1565 89
all 1566
imp 1567 89
= 1 272
imp 1509 1569
imp 1568 1570
all 1571
imp 1572 89
imp 1238 1573
imp 1574 89
imp 1575 89
hyp
= 17 1
imp 1578 126
spec 115 5 1577
spec 1579 1 1580
= 1 5
+ 589 1
= 1583 51
imp 1584 89
all 1585
imp 1586 89
imp 1587 1405
imp 1340 1405
v n11
* 5 1590
s 1591
+ 1592 1
= 1593 278
imp 1594 89
all 1595
imp 1596 89
+ 283 1591
= 132 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1597 1603
imp 1604 89
imp 271 1605
imp 1001 1606
all 1607
all 1608
imp 1609 1036
imp 1610 89
imp 1611 89
imp 252 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
= 64 132
imp 1621 89
imp 1620 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
= 237 589
imp 1628 89
all 1629
imp 1630 89
* 589 1
= 1632 5
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1377 1637
imp 1631 1638
imp 1639 89
imp 1627 1640
imp 1641 89
imp 1642 89
imp 1589 1643
imp 1644 89
imp 1645 89
imp 1588 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1575 1651
imp 1576 196
imp 1653 89
imp 1652 1654
mp 1653 1577 1577
intro 1656
intro 1657
mp 1655 1577 1658
intro 1659
dne 1660
mp 1576 1661 1577
refl 1
law 1663
subst 1582 1 0 1662 1664
imp 1587 1223
imp 1170 1606
all 1667
all 1668
imp 1669 1357
imp 1670 89
imp 1671 89
imp 252 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 1532
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1538 1637
imp 1631 1686
imp 1687 89
imp 1685 1688
imp 1689 89
imp 1690 89
imp 1519 1691
imp 1692 89
imp 1693 89
imp 1666 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1575 1699
imp 1576 1405
imp 1701 89
imp 1700 1702
mp 1701 1577 1577
intro 1704
intro 1705
mp 1703 1577 1706
intro 1707
dne 1708
mp 1576 1709 1577
subst 1578 0 1 1665 1710
mp 109 1581 1711
mp 113 1577 1712
intro 1713
+ 596 1
= 1715 51
imp 1716 89
all 1717
imp 1718 89
imp 1719 1405
imp 1518 1405
v n12
* 5 1722
s 1723
+ 1724 1
= 1725 278
imp 1726 89
all 1727
imp 1728 89
+ 283 1723
= 132 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1729 1735
imp 1736 89
imp 271 1737
imp 1001 1738
all 1739
all 1740
imp 1741 1036
imp 1742 89
imp 1743 89
imp 252 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 1532
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
= 237 596
imp 1758 89
all 1759
imp 1760 89
* 596 1
= 1762 5
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
imp 1538 1767
imp 1761 1768
imp 1769 89
imp 1757 1770
imp 1771 89
imp 1772 89
imp 1721 1773
imp 1774 89
imp 1775 89
imp 1720 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 126
imp 1269 574
all 1783
all 1782
imp 1784 1785
imp 1785 1784
imp 1787 89
imp 1786 1788
imp 1680 361
all 1790
+ 767 1
= 1792 51
imp 1793 89
all 1794
imp 1795 89
imp 1796 1405
v n13
* 5 1798
s 1799
+ 1800 1
= 1801 278
imp 1802 89
all 1803
imp 1804 89
+ 283 1799
= 132 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1812 89
imp 271 1813
imp 1001 1814
all 1815
all 1816
imp 1817 1036
imp 1818 89
imp 1819 89
imp 252 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 1408
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
= 237 767
imp 1834 89
all 1835
imp 1836 89
* 767 1
= 1838 5
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1224 1843
imp 1837 1844
imp 1845 89
imp 1833 1846
imp 1847 89
imp 1848 89
imp 1407 1849
imp 1850 89
imp 1851 89
imp 1797 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 712
all 1858
imp 1791 1859
imp 1859 1791
imp 1861 89
imp 1860 1862
imp 1863 89
imp 197 1864
imp 1631 1865
imp 1752 361
all 1867
+ 800 1
= 1869 51
imp 1870 89
all 1871
imp 1872 89
imp 1873 1405
v n14
* 5 1875
s 1876
+ 1877 1
= 1878 278
imp 1879 89
all 1880
imp 1881 89
+ 283 1876
= 132 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
imp 271 1890
imp 1001 1891
all 1892
all 1893
imp 1894 1036
imp 1895 89
imp 1896 89
imp 252 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 1408
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
= 237 800
imp 1911 89
all 1912
imp 1913 89
* 800 1
= 1915 5
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 1224 1920
imp 1914 1921
imp 1922 89
imp 1910 1923
imp 1924 89
imp 1925 89
imp 1407 1926
imp 1927 89
imp 1928 89
imp 1874 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 126
all 1935
imp 1868 1936
imp 1936 1868
imp 1938 89
imp 1937 1939
imp 1940 89
imp 197 1941
imp 1761 1942
all 1943
spec 1507 132 1577
spec 1944 5 1945
spec 1866 17 1946
mp 1238 1577 1577
intro 1948
intro 1949
mp 1574 1577 1950
intro 1951
dne 1952
mp 1238 1947 1953
mp 1224 1954 1577
mp 1786 1577 1577
intro 1956
intro 1957
mp 1789 1955 1958
intro 1959
dne 1960
= 1273 132
imp 1962 89
all 1963
imp 1964 89
= 70 589
imp 1966 89
all 1967
imp 1968 89
imp 1636 917
imp 1969 1970
spec 925 1 1577
spec 924 132 1972
spec 1971 117 1973
= 59 596
imp 1975 89
all 1976
imp 1977 89
= 1 589
imp 1509 1979
imp 1978 1980
all 1981
imp 1982 89
imp 1631 1983
imp 1984 89
imp 1719 1340
= 272 0
imp 1987 1340
imp 1282 1738
all 1989
all 1990
imp 1991 1302
imp 1992 89
imp 1993 89
imp 252 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
= 64 589
imp 2003 89
imp 2002 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 1987 89
imp 2010 1767
imp 1761 2011
imp 2012 89
imp 2009 2013
imp 2014 89
imp 2015 89
imp 1988 2016
imp 2017 89
imp 2018 89
imp 1986 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 1985 2024
imp 1985 89
imp 2026 1223
imp 2027 89
imp 2025 2028
imp 2029 89
= 59 767
imp 2031 89
all 2032
imp 2033 89
= 1 596
imp 1509 2035
imp 2034 2036
all 2037
imp 2038 89
imp 1761 2039
imp 2040 89
imp 1796 1518
= 589 0
imp 2043 1518
= 174 1239
imp 2045 89
all 2046
imp 2047 89
imp 2048 1814
all 2049
all 2050
s 767
* 2052 5
s 2053
= 742 2054
imp 2055 89
all 2056
imp 2057 89
* 1 2054
+ 2059 117
= 17 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2058 2065
imp 2066 89
imp 2067 89
imp 2051 2068
imp 2069 89
imp 2070 89
imp 252 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
= 64 596
imp 2080 89
imp 2079 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2043 89
imp 2087 1843
imp 1837 2088
imp 2089 89
imp 2086 2090
imp 2091 89
imp 2092 89
imp 2044 2093
imp 2094 89
imp 2095 89
imp 2042 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2041 2101
imp 2041 89
imp 2103 1340
imp 2104 89
imp 2102 2105
imp 2106 89
imp 1680 1568
imp 2107 2108
= 59 800
imp 2110 89
all 2111
imp 2112 89
= 1 767
imp 1509 2114
imp 2113 2115
all 2116
imp 2117 89
imp 1837 2118
imp 2119 89
imp 1873 1223
= 596 0
imp 2122 1223
imp 1170 1891
all 2124
all 2125
imp 2126 1357
imp 2127 89
imp 2128 89
imp 252 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
= 64 767
imp 2138 89
imp 2137 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2122 89
imp 2145 1920
imp 1914 2146
imp 2147 89
imp 2144 2148
imp 2149 89
imp 2150 89
imp 2123 2151
imp 2152 89
imp 2153 89
imp 2121 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2120 2159
imp 2120 89
imp 2161 1405
imp 2162 89
imp 2160 2163
imp 2164 89
imp 760 1738
all 2166
all 2167
imp 2168 854
imp 2169 89
imp 2170 89
imp 252 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 1978
imp 2165 2180
all 2181
= 767 0
imp 2183 1223
= 64 800
imp 2185 89
imp 1530 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2183 89
imp 2192 1423
imp 1417 2193
imp 2194 89
imp 2191 2195
imp 2196 89
imp 2197 89
imp 2184 2198
imp 2199 89
imp 2200 89
imp 1517 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 1516 2206
imp 2207 1556
imp 2208 89
imp 865 2034
imp 2209 2210
all 2211
all 2212
spec 1563 132 1577
spec 2213 272 2214
spec 2182 17 2215
spec 2109 1 2216
mp 2030 2217 1577
mp 1269 2218 1577
mp 445 1974 2219
mp 1965 2220 1577
intro 2221
gen 2222
mp 1784 1961 2223
spec 1782 1 2224
mp 1652 1577 1577
intro 2226
intro 2227
mp 1655 1577 2228
intro 2229
dne 2230
mp 1575 2231 1577
mp 1651 2225 2232
mp 113 1577 2233
intro 2234
mp 1576 1714 2235
intro 2236
dne 2237
intro 2238
intro 2239
gen 2240
gen 2241
intro 2242
intro 2243
intro 2244
gen 2245
gen 2246
gen 2247
intro 2248
imp 256 850
all 2250
all 2251
imp 2252 958
imp 2253 89
imp 2254 89
imp 252 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 256 1017
all 2264
all 2265
imp 2266 958
imp 2267 89
imp 2268 89
imp 252 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 970
spec 972 17 1577
spec 2278 1 2279
imp 588 1017
all 2281
all 2282
* 376 5
s 2284
= 639 2285
imp 2286 89
all 2287
imp 2288 89
* 1 2285
+ 2290 132
= 17 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2289 2296
imp 2297 89
imp 2298 89
imp 2283 2299
imp 2300 89
imp 2301 89
imp 252 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
mp 1555 1577 1577
intro 2311
intro 2312
mp 1557 1577 2313
intro 2314
dne 2315
mp 1554 2316 1577
subst 2310 5 0 2317 1577
mp 2263 2280 2318
subst 1582 1 51 2319 1664
spec 92 117 1577
subst 445 51 1 2320 2321
mp 574 1577 2322
intro 2323
mp 1553 1577 1577
intro 2325
intro 2326
mp 1557 1577 2327
intro 2328
dne 2329
mp 1516 2330 1577
= 70 272
imp 2332 89
all 2333
imp 2334 89
spec 2333 1 1577
imp 1338 1340
= 1369 589
imp 2338 89
imp 1313 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2010 1382
imp 1238 2345
imp 2346 89
imp 2344 2347
imp 2348 89
imp 2349 89
imp 1988 2350
imp 2351 89
imp 2352 89
imp 2337 2353
imp 2354 89
imp 1530 1531
imp 2355 2356
imp 1587 1518
imp 2048 1606
all 2359
all 2360
imp 2361 2068
imp 2362 89
imp 2363 89
imp 252 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
= 1369 596
imp 2373 89
imp 2372 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
= 1632 17
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2087 2384
imp 1631 2385
imp 2386 89
imp 2379 2387
imp 2388 89
imp 2389 89
imp 2044 2390
imp 2391 89
imp 2392 89
imp 2358 2393
imp 2394 89
imp 1313 2003
imp 2395 2396
all 2397
imp 1719 1223
imp 1170 1738
all 2400
all 2401
imp 2402 1357
imp 2403 89
imp 2404 89
imp 252 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
= 1369 767
imp 2414 89
imp 2413 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
= 1762 17
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2145 2425
imp 1761 2426
imp 2427 89
imp 2420 2428
imp 2429 89
imp 2430 89
imp 2123 2431
imp 2432 89
imp 2433 89
imp 2399 2434
imp 2435 89
imp 1620 2080
imp 2436 2437
all 2438
all 2439
imp 1796 1223
imp 1170 1814
all 2442
all 2443
imp 2444 1357
imp 2445 89
imp 2446 89
imp 252 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 1371
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
= 1838 17
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 1377 2465
imp 1837 2466
imp 2467 89
imp 2460 2468
imp 2469 89
imp 2470 89
imp 1341 2471
imp 2472 89
imp 2473 89
imp 2441 2474
imp 2475 89
imp 1752 1270
imp 2476 2477
all 2478
all 2479
all 2480
spec 1399 117 1577
spec 2481 132 2482
spec 2440 17 2483
spec 2398 1 2484
spec 2357 5 2485
mp 1549 2486 1577
mp 1083 2487 1577
mp 571 2336 2488
intro 2489
mp 2335 1577 2490
intro 2491
gen 2492
mp 1551 2331 2493
intro 2494
dne 2495
mp 574 1577 2496
intro 2497
mp 1554 2324 2498
intro 2499
dne 2500
intro 2501
intro 2502
gen 2503
gen 2504
gen 2505
gen 2506
mp 1564 2249 2507
intro 2508
imp 1680 1621
all 2510
imp 2372 445
all 2512
= 1334 117
imp 2514 89
all 2515
imp 2516 89
imp 2513 2517
imp 2517 2513
imp 2519 89
imp 2518 2520
imp 2521 89
imp 1637 2522
imp 2511 2523
imp 1377 2524
imp 1631 2525
imp 1752 1531
all 2527
= 174 1590
imp 2529 89
all 2530
imp 2531 89
imp 2532 1738
all 2533
all 2534
s 800
* 2536 5
s 2537
= 742 2538
imp 2539 89
all 2540
imp 2541 89
* 1 2538
+ 2543 117
= 17 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2542 2549
imp 2550 89
imp 2551 89
imp 2535 2552
imp 2553 89
imp 2554 89
imp 252 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 1568
all 2564
= 1583 17
imp 2566 89
all 2567
imp 2568 89
imp 2565 2569
imp 2569 2565
imp 2571 89
imp 2570 2572
imp 2573 89
imp 1767 2574
imp 2528 2575
imp 1538 2576
imp 1761 2577
all 2578
imp 1828 1270
all 2580
= 174 1722
imp 2582 89
all 2583
imp 2584 89
imp 2585 1814
all 2586
all 2587
s 1239
* 2589 5
s 2590
= 742 2591
imp 2592 89
all 2593
imp 2594 89
* 1 2591
+ 2596 117
= 17 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2595 2602
imp 2603 89
imp 2604 89
imp 2588 2605
imp 2606 89
imp 2607 89
imp 252 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 574
all 2617
= 1715 17
imp 2619 89
all 2620
imp 2621 89
imp 2618 2622
imp 2622 2618
imp 2624 89
imp 2623 2625
imp 2626 89
imp 1843 2627
imp 2581 2628
imp 1224 2629
imp 1837 2630
all 2631
all 2632
imp 1905 1270
all 2634
imp 1282 1891
all 2636
all 2637
imp 2638 1302
imp 2639 89
imp 2640 89
imp 252 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 574
all 2650
imp 2651 1319
imp 1319 2651
imp 2653 89
imp 2652 2654
imp 2655 89
imp 1920 2656
imp 2635 2657
imp 1224 2658
imp 1914 2659
all 2660
all 2661
all 2662
spec 1332 132 1577
spec 2663 117 2664
spec 2633 17 2665
spec 2579 5 2666
spec 2526 1 2667
mp 1238 2668 1577
mp 1224 2669 1577
imp 1680 1622
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 1640
imp 2676 89
imp 2677 89
imp 1341 2678
imp 2679 89
imp 2680 89
imp 1666 2681
imp 2682 89
imp 2683 2511
imp 1778 2528
all 2685
imp 1854 2581
all 2687
all 2688
spec 1439 132 1577
spec 2689 17 2690
spec 2686 5 2691
spec 2684 1 2692
mp 1493 2693 1577
mp 1272 2670 2694
imp 2683 1639
imp 1778 1769
all 2697
imp 1854 1845
all 2699
all 2700
spec 1444 132 1577
spec 2701 17 2702
spec 2698 5 2703
spec 2696 1 2704
mp 1493 2705 1577
mp 1238 2706 1577
mp 1224 2707 1577
mp 1278 2695 2708
mp 1320 1577 1577
intro 2710
intro 2711
mp 1323 2709 2712
intro 2713
dne 2714
mp 1315 2715 1577
mp 1319 1577 2716
intro 2717
gen 2718
mp 1495 1577 2719
intro 2720
dne 2721
intro 2722
gen 2723
intro 2724
mp 1499 1577 2725
imp 1496 89
all 2727
imp 1620 1408
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 1224 1637
imp 1631 2734
imp 2735 89
imp 2733 2736
imp 2737 89
imp 2738 89
imp 1407 2739
imp 2740 89
imp 2741 89
imp 1588 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
spec 1469 17 1577
spec 2750 1 2751
imp 1530 493
all 2753
mp 1321 1577 1577
intro 2755
intro 2756
mp 1323 2709 2757
intro 2758
dne 2759
imp 2683 89
all 2761
imp 2762 89
= 1334 5
imp 2764 89
all 2765
imp 2766 89
imp 1781 2767
spec 2768 5 1577
spec 2761 1 1577
mp 1493 2770 1577
intro 2771
mp 2763 2769 2772
mp 1319 2760 2773
mp 1315 1577 2774
intro 2775
gen 2776
mp 1495 1577 2777
intro 2778
dne 2779
mp 2754 1577 2780
intro 2781
gen 2782
mp 2728 2752 2783
intro 2784
dne 2785
intro 2786
mp 1500 2726 2787
intro 2788
intro 2789
intro 2790
gen 2791
gen 2792
gen 2793
mp 1508 2509 2794
intro 2795
imp 2728 89
imp 456 2797
all 2798
all 2799
= 7 6
imp 2801 89
all 2802
imp 2803 89
= 7 173
imp 2805 89
all 2806
imp 2807 89
imp 2808 2797
imp 456 2750
all 2810
spec 2811 198 1577
spec 2809 1 2812
spec 97 198 1577
mp 2804 2813 2814
gen 2815
intro 2816
all 2809
imp 2799 2818
all 2819
= 7 0
imp 2821 89
all 2822
imp 2823 89
imp 2824 1468
all 2825
ind 2799
spec 186 1 1577
imp 102 191
imp 256 2829
= 742 17
imp 2831 89
all 2832
imp 2833 89
= 742 5
imp 2835 89
all 2836
imp 2837 89
imp 113 2838
imp 2834 2839
all 2840
spec 130 198 1577
spec 2841 0 2842
spec 2830 1 2843
mp 2824 2844 1577
spec 102 1 1577
mp 102 2845 2846
mp 185 2828 2847
intro 2848
dne 2849
intro 2850
gen 2851
mp 2826 2827 2852
= 118 51
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 921 89
= 0 0
imp 1404 2860
imp 1405 2860
imp 256 1105
all 2863
all 2864
imp 2865 958
imp 2866 89
imp 2867 89
imp 252 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
= 64 17
imp 2877 89
imp 2876 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 1405 89
imp 2884 1423
imp 1417 2885
imp 2886 89
imp 2883 2887
imp 2888 89
imp 2889 89
imp 2862 2890
imp 2891 89
imp 2892 89
imp 2861 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
spec 2727 0 1577
imp 2857 2860
imp 196 2860
= 64 5
imp 2902 89
imp 2277 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 197 2859
imp 1474 2909
imp 2910 89
imp 2908 2911
imp 2912 89
imp 2913 89
imp 2901 2914
imp 2915 89
imp 2916 89
imp 2900 2917
imp 2918 89
spec 2896 1 1577
refl 0
law 2921
intro 2922
mp 2900 1577 2923
mp 2901 1577 2923
imp 2252 296
imp 2926 89
imp 2927 89
imp 252 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 56 89
imp 2936 2937
imp 2938 89
spec 2906 51 1577
spec 307 17 1577
mp 2936 1577 2941
spec 56 1 1577
mp 56 2942 2943
intro 2944
mp 2939 2940 2945
intro 2946
mp 2908 1577 2947
intro 1577
intro 2949
mp 2910 2948 2950
intro 2951
mp 2913 2925 2952
intro 2953
mp 2916 2924 2954
intro 2955
mp 2919 2920 2956
intro 2957
mp 2898 2899 2958
intro 2959
mp 2797 1577 2960
intro 2961
imp 1651 89
all 2963
imp 2964 89
imp 1752 1408
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 1224 1767
imp 1761 2971
imp 2972 89
imp 2970 2973
imp 2974 89
imp 2975 89
imp 1407 2976
imp 2977 89
imp 2978 89
imp 1720 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 500 2987
spec 2988 1 1577
+ 239 1
= 2990 17
imp 2991 89
all 2992
imp 2993 89
= 7 239
imp 2995 89
all 2996
imp 2997 89
* 51 17
s 2999
= 174 3000
imp 3001 89
all 3002
imp 3003 89
+ 3000 1
= 3005 5
imp 3006 89
all 3007
imp 3008 89
imp 3009 191
imp 3004 3010
s 55
spec 2841 3012 2842
spec 3011 5 3013
= 198 3012
= 6 1
imp 3016 191
spec 115 198 1577
spec 3017 3012 3018
= 1 239
= 239 1
+ 1 51
spec 15 1 1577
spec 14 51 3023
+ 5 51
= 1 3025
= 3025 1
+ 1 0
s 3028
+ 5 0
s 3030
= 3031 198
add0 1
law 3033
refl 3029
law 3035
subst 3032 3028 1 3034 3036
addS 1 0
law 3038
subst 3027 3029 198 3037 3039
refl 3022
law 3041
subst 3026 3022 198 3040 3042
= 239 198
refl 3012
law 3045
subst 3044 55 1 2943 3046
subst 3021 198 3022 3043 3047
subst 3021 3022 309 3024 3048
subst 3020 3012 309 3049 3046
subst 3016 3022 309 3024 3043
subst 3016 309 3012 3050 3051
mp 3015 3019 3052
mp 2998 3014 3053
* 132 5
+ 3055 1
= 3056 17
imp 3057 89
all 3058
imp 3059 89
= 2990 3055
imp 3061 89
all 3062
imp 3063 89
* 272 17
= 3005 3065
imp 3066 89
all 3067
imp 3068 89
+ 3065 1
= 3070 5
imp 3071 89
all 3072
imp 3073 89
imp 3074 3009
imp 3069 3075
* 51 117
s 3077
+ 3078 1
= 3079 17
imp 3080 89
all 3081
imp 3082 89
= 3079 5
imp 3084 89
all 3085
imp 3086 89
imp 113 3087
imp 3083 3088
all 3089
spec 130 3012 1577
spec 3090 331 3091
spec 3076 5 3092
* 272 5
= 3005 3094
imp 3095 89
all 3096
imp 3097 89
imp 113 3098
imp 318 3099
imp 1238 3100
* 589 5
= 3005 3102
imp 3103 89
all 3104
imp 3105 89
imp 113 3106
imp 318 3107
imp 1631 3108
all 3109
= 3005 153
imp 3111 89
all 3112
imp 3113 89
imp 113 3114
imp 318 3115
imp 1474 3116
all 3117
all 3118
spec 1461 51 1577
spec 3119 117 3120
spec 3110 1 3121
spec 3101 1 3122
imp 1404 89
imp 2767 89
= 7 272
imp 3126 89
all 3127
imp 3128 89
imp 3125 3129
spec 636 117 1577
spec 3130 51 3131
mp 3124 3132 1577
mp 1417 3123 3133
= 0 1
imp 3135 89
imp 3136 322
imp 102 3137
spec 215 0 1577
spec 3138 1 3139
mp 102 3140 2846
= 1418 0
subst 1582 1 0 1577 1664
mul0 117
law 3144
subst 3142 0 1 3143 3145
= 1 3055
refl 331
law 3148
subst 3147 331 5 1577 3149
subst 1578 331 0 3146 3150
mp 1405 1577 3151
intro 3152
subst 196 0 1 1577 2922
mp 196 3153 3154
intro 3155
mp 3136 3141 3156
mp 322 3134 3157
spec 97 1 1577
mp 97 3158 3159
mp 3064 3093 3160
= 3055 1
imp 3162 3074
spec 115 331 1577
spec 3163 5 3164
mp 918 3165 1577
mp 3060 3161 3166
mp 2994 3054 3167
mp 456 2989 3168
imp 1781 89
all 3170
imp 3171 89
imp 1987 1405
imp 1828 2004
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 2010 1843
imp 1837 3179
imp 3180 89
imp 3178 3181
imp 3182 89
imp 3183 89
imp 3173 3184
imp 3185 89
imp 3186 89
imp 1797 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 2043 1405
imp 1905 2081
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 2087 1920
imp 1914 3202
imp 3203 89
imp 3201 3204
imp 3205 89
imp 3206 89
imp 3196 3207
imp 3208 89
imp 3209 89
imp 1874 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
= 376 0
imp 1796 3219
imp 1987 3219
= 174 2536
imp 3222 89
all 3223
imp 3224 89
imp 3225 1814
all 3226
all 3227
s 1286
* 3229 5
s 3230
= 742 3231
imp 3232 89
all 3233
imp 3234 89
* 1 3231
+ 3236 117
= 17 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3235 3242
imp 3243 89
imp 3244 89
imp 3228 3245
imp 3246 89
imp 3247 89
imp 252 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 2004
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 3181
imp 3262 89
imp 3263 89
imp 3221 3264
imp 3265 89
imp 3266 89
imp 3220 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
spec 3216 173 1577
= 173 0
imp 1719 3274
imp 1518 3274
= 174 2052
imp 3277 89
all 3278
imp 3279 89
imp 3280 1738
all 3281
all 3282
s 866
* 3284 5
s 3285
= 742 3286
imp 3287 89
all 3288
imp 3289 89
* 1 3286
+ 3291 117
= 17 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3290 3297
imp 3298 89
imp 3299 89
imp 3283 3300
imp 3301 89
imp 3302 89
imp 252 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
= 1369 272
imp 3312 89
imp 3311 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 1538 2425
imp 1761 3319
imp 3320 89
imp 3318 3321
imp 3322 89
imp 3323 89
imp 3276 3324
imp 3325 89
imp 3326 89
imp 3275 3327
imp 3328 89
spec 3270 5 1577
mp 1719 1577 1577
intro 3331
dne 3332
intro 3333
mp 3275 1577 3334
mp 1518 1577 1577
intro 3336
dne 3337
intro 3338
mp 3276 1577 3339
= 174 1286
imp 3341 89
all 3342
imp 3343 89
imp 3344 1606
all 3345
all 3346
* 117 800
s 3348
+ 3349 1
s 640
* 3351 5
s 3352
= 3350 3353
imp 3354 89
all 3355
imp 3356 89
* 1 3353
+ 3358 3348
= 17 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3357 3364
imp 3365 89
imp 3366 89
imp 3347 3367
imp 3368 89
imp 3369 89
imp 252 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
* 1 589
* 3379 5
= 3380 132
imp 3381 89
imp 3378 3382
imp 3383 89
spec 3316 3379 1577
* 117 1239
s 3386
+ 3387 1
= 3388 3286
imp 3389 89
all 3390
imp 3391 89
+ 3291 3386
= 17 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3392 3398
imp 3399 89
imp 3400 89
imp 3283 3401
imp 3402 89
imp 3403 89
imp 252 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 2413 3412
imp 760 1814
all 3414
all 3415
imp 3416 854
imp 3417 89
imp 3418 89
imp 252 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 870 1814
all 3428
all 3429
* 117 1590
s 3431
+ 3432 1
= 3433 879
imp 3434 89
all 3435
imp 3436 89
+ 884 3431
= 17 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3437 3443
imp 3444 89
imp 3445 89
imp 3430 3446
imp 3447 89
imp 3448 89
imp 252 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3427 3457
all 3458
spec 907 589 1577
spec 3459 17 3460
spec 3413 1 3461
mp 1620 3462 1577
mp 3378 1577 3463
* 835 17
= 3465 1
* 589 64
* 5 17
* 596 3468
= 3469 1
* 589 117
= 3469 1762
refl 3467
law 3473
subst 3472 64 117 1577 3474
subst 3470 3471 132 1577 3475
* 1 927
= 1 3469
* 1 3102
* 596 17
* 5 3480
= 3481 59
* 1 596
= 1762 3483
spec 66 589 1577
spec 3484 5 3485
refl 3479
law 3487
subst 3482 3102 927 3486 3488
* 835 1
* 5 1762
= 3490 3491
spec 86 1 1577
spec 85 589 3493
spec 3492 5 3494
* 1632 5
* 596 5
* 3497 17
= 3498 1369
spec 3484 1 3485
refl 3496
law 3501
subst 3499 1632 3379 3500 3502
= 1 3498
* 3497 1
* 596 59
= 3505 3506
* 767 5
* 3508 1
* 767 59
= 3509 3510
all 3511
spec 86 589 1577
spec 3512 1 3513
spec 3507 5 3514
subst 3504 3496 3467 3515 3502
subst 3470 3496 3380 3503 3516
subst 3470 3380 3479 3495 3517
subst 3470 3479 3477 3489 3518
subst 3478 3467 3477 3519 3474
subst 3466 3479 3477 3489 3495
subst 3466 3477 3467 3520 3521
subst 3466 3467 132 3476 3522
mp 3381 3464 3523
intro 3524
mp 3384 3385 3525
intro 3526
mp 3318 1577 3527
mp 1761 1577 1577
= 272 1
= 1762 0
= 1 132
refl 117
law 3533
subst 3532 117 0 1577 3534
mul0 589
law 3536
subst 3531 0 117 3535 3537
* 596 132
= 1 3539
refl 3471
law 3541
subst 3540 3471 132 1577 3542
subst 3530 3471 0 3538 3543
mp 1518 1577 3544
intro 3545
mp 1377 3529 3546
intro 3547
intro 3548
mp 3320 3528 3549
intro 3550
mp 3323 3340 3551
intro 3552
mp 3326 3335 3553
intro 3554
mp 3329 3330 3555
intro 3556
mp 3272 3273 3557
intro 3558
intro 3559
mp 1270 1577 1577
intro 3561
intro 3562
mp 2729 1577 3563
intro 3564
dne 3565
mp 1270 3560 3566
intro 3567
mp 1620 1577 1577
intro 3569
intro 3570
mp 2729 1577 3571
intro 3572
dne 3573
mp 1620 3568 3574
intro 3575
mp 2730 3576 1577
mp 3218 1577 3577
intro 3578
gen 3579
mp 2732 1577 3580
intro 3581
dne 3582
intro 3583
mp 2735 1577 1577
intro 3585
intro 3586
mp 2737 1577 3587
intro 3588
dne 3589
mp 2735 3584 3590
intro 3591
mp 2733 1577 1577
intro 3593
intro 3594
mp 2737 1577 3595
intro 3596
dne 3597
mp 2733 3592 3598
intro 3599
mp 2738 1577 1577
intro 3601
intro 3602
mp 2740 1577 3603
intro 3604
dne 3605
mp 2738 3600 3606
intro 3607
mp 1407 1577 1577
intro 3609
intro 3610
mp 2740 1577 3611
intro 3612
dne 3613
mp 1407 3608 3614
intro 3615
mp 2741 1577 1577
intro 3617
intro 3618
mp 2743 1577 3619
intro 3620
dne 3621
mp 2741 3616 3622
intro 3623
mp 1588 1577 1577
intro 3625
intro 3626
mp 2743 1577 3627
intro 3628
dne 3629
mp 1588 3624 3630
intro 3631
mp 2744 3632 1577
mp 3195 1577 3633
intro 3634
gen 3635
mp 2746 1577 3636
intro 3637
dne 3638
mp 3172 1577 3639
intro 3640
gen 3641
mp 2749 3169 3642
intro 3643
dne 3644
mp 2965 1577 3645
intro 3646
gen 3647
mp 920 1577 3648
intro 3649
dne 3650
mp 2797 1577 3651
intro 3652
mp 2859 2962 3653
intro 3654
dne 3655
mp 2797 1577 3656
intro 3657
mp 196 1577 1577
intro 3659
dne 3660
intro 3661
intro 3662
mp 2910 2948 3663
intro 3664
mp 2913 2925 3665
intro 3666
mp 2916 2924 3667
intro 3668
mp 2919 2920 3669
intro 3670
mp 2898 2899 3671
intro 3672
mp 2797 1577 3673
intro 3674
mp 197 3658 3675
intro 3676
dne 3677
mp 2797 1577 3678
intro 3679
= 237 51
imp 3681 89
all 3682
imp 3683 89
spec 186 51 1577
= 237 5
imp 3686 89
all 3687
imp 3688 89
imp 712 3689
imp 1417 3690
= 237 17
imp 3692 89
all 3693
imp 3694 89
imp 113 3689
imp 3695 3696
all 3697
spec 130 236 1577
spec 3698 17 3699
spec 3691 51 3700
mp 1474 3701 1577
mp 2857 3702 1577
mp 3684 3685 3703
intro 3704
dne 3705
intro 3706
intro 3707
mp 2910 2948 3708
intro 3709
mp 2913 2925 3710
intro 3711
mp 2916 2924 3712
intro 3713
mp 2919 2920 3714
intro 3715
mp 2898 2899 3716
intro 3717
mp 2797 1577 3718
intro 3719
mp 2858 3680 3720
intro 3721
dne 3722
intro 3723
= 7 132
imp 3725 89
all 3726
imp 3727 89
imp 3728 2987
spec 3729 1 1577
imp 126 191
imp 817 3731
spec 2841 5 2842
spec 3732 17 3733
mp 456 3734 1577
= 742 6
imp 3736 89
all 3737
imp 3738 89
imp 3739 126
spec 345 5 1577
spec 3740 17 3741
mp 663 3742 1577
mp 452 3735 3743
mp 500 3730 3744
intro 3745
gen 3746
mp 2811 3724 3747
intro 3748
gen 3749
intro 3750
gen 3751
mp 2820 2853 3752
mp 2800 2817 3753
gen 3754
mp 1470 2796 3755
intro 3756
* 638 17
+ 3758 1
= 3759 153
imp 3760 89
all 3761
imp 3762 89
= 1451 3758
imp 3764 89
all 3765
imp 3766 89
* 640 117
= 1130 3768
imp 3769 89
all 3770
imp 3771 89
+ 3768 1
= 3773 5
imp 3774 89
all 3775
imp 3776 89
= 1130 5
imp 3778 89
all 3779
imp 3780 89
imp 3777 3781
imp 3772 3782
* 589 132
s 3784
+ 3785 1
= 3786 17
imp 3787 89
all 3788
imp 3789 89
= 3786 5
imp 3791 89
all 3792
imp 3793 89
imp 113 3794
imp 3790 3795
all 3796
s 153
spec 130 3798 1577
spec 3797 2284 3799
spec 3783 70 3800
+ 151 51
+ 3802 1
= 3803 3758
imp 3804 89
all 3805
imp 3806 89
= 1451 3802
imp 3808 89
all 3809
imp 3810 89
+ 1128 51
= 1130 3812
imp 3813 89
all 3814
imp 3815 89
+ 3812 1
= 3817 5
imp 3818 89
all 3819
imp 3820 89
imp 3821 3781
imp 3816 3822
+ 153 51
spec 3797 3824 3799
spec 3823 2284 3825
= 3798 3824
= 1450 1
imp 3828 3781
spec 115 3798 1577
spec 3829 3824 3830
* 5 117
+ 51 3832
= 1 3802
= 3802 1
+ 3832 51
* 17 132
+ 3837 1
+ 1 3837
= 3838 3839
spec 15 3832 1577
spec 3840 51 3841
= 3802 3022
* 1 132
= 1418 3844
spec 66 117 1577
spec 3845 5 3846
refl 3824
law 3848
subst 3843 153 3832 3847 3849
subst 3835 3836 3833 3842 3850
subst 3834 3824 3833 3851 3849
s 3832
+ 3837 51
= 1 3854
= 3854 1
+ 3832 0
s 3857
+ 3837 0
s 3859
= 3860 198
add0 3832
law 3862
refl 3858
law 3864
subst 3861 3857 3832 3863 3865
addS 3832 0
law 3867
subst 3856 3858 3853 3866 3868
refl 3836
law 3870
subst 3855 3836 3853 3869 3871
= 1450 198
refl 3798
law 3874
subst 3873 153 3832 3847 3875
subst 3828 3853 3836 3872 3876
subst 3828 3836 3833 3842 3877
subst 3828 3833 3824 3852 3878
mp 3827 3831 3879
mp 3811 3826 3880
+ 151 17
+ 3882 1
= 3883 3758
imp 3884 89
all 3885
imp 3886 89
= 3803 3882
imp 3888 89
all 3889
imp 3890 89
+ 1128 117
= 3817 3892
imp 3893 89
all 3894
imp 3895 89
+ 3892 1
= 3897 5
imp 3898 89
all 3899
imp 3900 89
imp 3901 3821
imp 3896 3902
+ 3784 51
+ 3904 1
= 3905 17
imp 3906 89
all 3907
imp 3908 89
= 3905 5
imp 3910 89
all 3911
imp 3912 89
imp 113 3913
imp 3909 3914
all 3915
+ 153 5
spec 130 3824 1577
spec 3916 3917 3918
spec 3903 2284 3919
= 152 151
imp 3921 89
all 3922
imp 3923 89
+ 1128 1
= 3925 1128
imp 3926 89
all 3927
imp 3928 89
+ 1128 5
= 3817 3930
imp 3931 89
all 3932
imp 3933 89
imp 322 3934
imp 3929 3935
+ 3784 1
= 3937 3784
imp 3938 89
all 3939
imp 3940 89
+ 3784 17
+ 3942 1
+ 3784 5
= 3943 3944
imp 3945 89
all 3946
imp 3947 89
imp 113 3948
imp 3941 3949
all 3950
* 596 272
+ 3952 1
= 3953 117
imp 3954 89
all 3955
imp 3956 89
+ 3952 17
+ 3958 1
= 3959 140
imp 3960 89
all 3961
imp 3962 89
imp 113 3963
imp 3957 3964
all 3965
all 3966
spec 149 153 1577
spec 3967 153 3968
spec 3951 51 3969
spec 3936 5 3970
spec 97 153 1577
mp 3924 3971 3972
mp 318 3973 1577
mp 3891 3920 3974
= 3917 2284
= 3882 1
imp 3977 3901
spec 115 3917 1577
spec 3978 2284 3979
+ 5 3832
= 1 3758
= 3758 1
+ 51 117
* 3984 5
+ 51 132
* 3986 17
= 3987 1
+ 238 153
+ 2999 151
= 3990 1
+ 5 153
+ 17 151
= 3993 25
refl 3992
law 3995
subst 3994 153 3832 3847 3996
+ 1 151
= 3990 3998
spec 56 5 1577
refl 3989
law 4001
subst 3999 238 5 4000 4002
subst 3991 3992 3981 3997 4003
* 3986 1
+ 55 1418
= 4005 4006
+ 51 5
* 4008 1
+ 55 59
= 4009 4010
all 4011
spec 80 51 1577
spec 4012 117 4013
spec 4007 5 4014
subst 3988 3989 3981 4004 4015
= 3758 1369
= 638 1
+ 117 51
+ 1 132
= 133 4020
spec 15 117 1577
spec 4021 51 4022
+ 132 51
= 1 4024
= 4024 1
+ 117 0
s 4027
+ 132 0
s 4029
= 4030 198
add0 117
law 4032
refl 4028
law 4034
subst 4031 4027 117 4033 4035
addS 117 0
law 4037
subst 4026 4028 376 4036 4038
refl 4019
law 4040
subst 4025 4019 376 4039 4041
subst 4018 4019 3984 4023 4042
refl 2284
law 4044
subst 4017 376 3984 4043 4045
subst 3983 3985 3981 4016 4046
subst 3982 2284 3981 4047 4045
+ 3832 5
spec 3840 5 3841
= 3882 42
refl 3917
law 4052
subst 4051 153 3832 3847 4053
subst 3977 4049 3981 4050 4054
subst 3977 3981 2284 4048 4055
mp 3976 3980 4056
mp 3887 3975 4057
mp 3807 3881 4058
mp 3767 3801 4059
+ 640 1
= 4061 132
imp 4062 89
all 4063
imp 4064 89
= 3773 3055
imp 4066 89
all 4067
imp 4068 89
imp 126 4069
imp 4065 4070
+ 866 1
= 4072 272
imp 4073 89
all 4074
imp 4075 89
* 866 17
+ 4077 1
= 4078 3094
imp 4079 89
all 4080
imp 4081 89
imp 113 4082
imp 4076 4083
all 4084
+ 1286 1
= 4086 117
imp 4087 89
all 4088
imp 4089 89
* 1286 17
+ 4091 1
= 4092 153
imp 4093 89
all 4094
imp 4095 89
imp 113 4096
imp 4090 4097
all 4098
all 4099
spec 162 376 1577
spec 4100 17 4101
spec 4085 5 4102
spec 4071 1 4103
mp 1449 4104 1577
mp 113 4105 1577
mp 3763 4060 4106
intro 4107
intro 4108
intro 4109
gen 4110
gen 4111
gen 4112
gen 4113
mp 1462 3757 4114
intro 4115
mp 1417 1577 1577
mp 1224 4117 1577
intro 4118
mp 1425 1577 1577
intro 4120
intro 4121
mp 1427 1577 4122
intro 4123
dne 4124
mp 1425 4119 4125
intro 4126
mp 1413 1577 1577
intro 4128
intro 4129
mp 1427 1577 4130
intro 4131
dne 4132
mp 1413 4127 4133
intro 4134
mp 1428 1577 1577
intro 4136
intro 4137
mp 1430 1577 4138
intro 4139
dne 4140
mp 1428 4135 4141
intro 4142
mp 1430 1577 3611
intro 4144
dne 4145
mp 1407 4143 4146
intro 4147
mp 1431 1577 1577
intro 4149
intro 4150
mp 1433 1577 4151
intro 4152
dne 4153
mp 1431 4148 4154
intro 4155
mp 1406 1577 1577
intro 4157
intro 4158
mp 1433 1577 4159
intro 4160
dne 4161
mp 1406 4156 4162
intro 4163
mp 1434 4164 1577
intro 4165
intro 4166
intro 4167
gen 4168
gen 4169
gen 4170
gen 4171
mp 1445 4116 4172
intro 4173
imp 1587 1340
imp 1518 1340
imp 1282 1606
all 4177
all 4178
imp 4179 1302
imp 4180 89
imp 4181 89
imp 252 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
= 1048 272
imp 4191 89
imp 4190 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
= 1632 117
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 1538 4202
imp 1631 4203
imp 4204 89
imp 4197 4205
imp 4206 89
imp 4207 89
imp 4176 4208
imp 4209 89
imp 4210 89
imp 4175 4211
imp 4212 89
imp 1368 1370
imp 4213 4214
imp 1719 1518
imp 1987 1518
imp 2048 1738
all 4218
all 4219
imp 4220 2068
imp 4221 89
imp 4222 89
imp 252 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 2339
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 2010 2425
imp 1761 4237
imp 4238 89
imp 4236 4239
imp 4240 89
imp 4241 89
imp 4217 4242
imp 4243 89
imp 4244 89
imp 4216 4245
imp 4246 89
imp 4190 1531
imp 4247 4248
all 4249
imp 2043 1223
imp 2455 2374
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 2087 2465
imp 1837 4257
imp 4258 89
imp 4256 4259
imp 4260 89
imp 4261 89
imp 4251 4262
imp 4263 89
imp 4264 89
imp 2441 4265
imp 4266 89
imp 1752 2003
imp 4267 4268
all 4269
all 4270
imp 2137 1371
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
= 1915 17
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 1377 4281
imp 1914 4282
imp 4283 89
imp 4276 4284
imp 4285 89
imp 4286 89
imp 1341 4287
imp 4288 89
imp 4289 89
imp 2121 4290
imp 4291 89
imp 4292 2580
all 4293
all 4294
all 4295
spec 1399 132 1577
spec 4296 117 4297
spec 4271 17 4298
spec 4250 5 4299
spec 4215 1 4300
mp 1393 4301 1577
mp 1214 4302 1577
intro 4303
gen 4304
intro 4305
gen 4306
gen 4307
gen 4308
gen 4309
mp 1440 4174 4310
intro 4311
= 3468 132
imp 1344 1189
imp 4314 89
imp 4315 89
imp 252 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
= 639 1288
imp 4325 89
all 4326
imp 4327 89
+ 1293 132
= 17 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4328 4334
imp 4335 89
imp 4336 89
imp 4179 4337
imp 4338 89
imp 4339 89
imp 252 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4190 109
imp 4348 4349
= 639 2054
imp 4351 89
all 4352
imp 4353 89
+ 2059 132
= 17 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 4362 89
imp 4220 4363
imp 4364 89
imp 4365 89
imp 252 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4231 109
imp 4374 4375
all 4376
imp 1817 1072
imp 4378 89
imp 4379 89
imp 252 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 1828 109
imp 4388 4389
all 4390
all 4391
spec 1088 272 1577
spec 4392 117 4393
spec 4377 1 4394
spec 4350 5 4395
mp 1368 4396 1577
mp 4324 4397 1577
subst 4191 1 5 4398 1577
intro 4399
mp 1370 1577 1577
intro 4401
intro 4402
mp 1372 1577 4403
intro 4404
dne 4405
mp 1370 4400 4406
intro 4407
mp 1368 1577 1577
intro 4409
intro 4410
mp 1372 1577 4411
intro 4412
dne 4413
mp 1368 4408 4414
intro 4415
mp 1373 4416 1577
mp 4313 1577 4417
intro 4418
gen 4419
mp 1375 1577 4420
intro 4421
dne 4422
intro 4423
mp 1384 1577 1577
intro 4425
intro 4426
mp 1386 1577 4427
intro 4428
dne 4429
mp 1384 4424 4430
intro 4431
mp 1376 1577 1577
intro 4433
intro 4434
mp 1386 1577 4435
intro 4436
dne 4437
mp 1376 4432 4438
intro 4439
mp 1387 1577 1577
intro 4441
intro 4442
mp 1389 1577 4443
intro 4444
dne 4445
mp 1387 4440 4446
intro 4447
mp 1341 1577 1577
intro 4449
intro 4450
mp 1389 1577 4451
intro 4452
dne 4453
mp 1341 4448 4454
intro 4455
mp 1390 1577 1577
intro 4457
intro 4458
mp 1392 1577 4459
intro 4460
dne 4461
mp 1390 4456 4462
intro 4463
mp 1339 1577 1577
intro 4465
intro 4466
mp 1392 1577 4467
intro 4468
dne 4469
mp 1339 4464 4470
intro 4471
mp 1393 4472 1577
intro 4473
intro 4474
gen 4475
gen 4476
gen 4477
gen 4478
gen 4479
mp 1400 4312 4480
intro 4481
imp 1269 89
all 4483
imp 760 1606
all 4485
all 4486
imp 4487 854
imp 4488 89
imp 4489 89
imp 252 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
spec 912 132 1577
spec 4501 5 4502
imp 2372 89
all 4504
imp 2179 89
all 4506
imp 4507 89
spec 912 272 1577
spec 4508 132 4509
* 17 596
* 4511 1
= 4512 272
imp 4513 89
all 4514
imp 4515 89
= 1762 117
imp 4517 89
all 4518
imp 4519 89
* 17 117
= 4512 4521
imp 4522 89
all 4523
imp 4524 89
* 117 767
* 4526 1
= 4527 153
imp 4528 89
all 4529
imp 4530 89
imp 4531 1842
imp 1224 4532
* 151 1
= 4534 3055
imp 4535 89
all 4536
imp 4537 89
imp 4538 917
imp 1377 4539
all 4540
spec 1233 5 1577
spec 4541 589 4542
spec 4533 17 4543
= 1048 0
= 1 17
refl 5
law 4547
subst 4546 5 0 1577 4548
spec 49 17 1577
subst 4545 0 5 4549 4550
= 1 4521
refl 3468
law 4553
subst 4552 3468 132 1577 4554
subst 3530 3468 0 4551 4555
mp 1518 1577 4556
intro 4557
mp 2884 4544 4558
= 4527 5
imp 4560 89
all 4561
imp 4562 89
subst 4563 132 3468 4555 1577
mp 4525 4559 4564
mp 4520 1577 4565
intro 4566
= 4512 5
imp 4568 89
all 4569
imp 4570 89
= 4527 17
imp 4572 89
all 4573
imp 4574 89
imp 917 4563
imp 4575 4576
* 132 800
* 4578 1
= 4579 17
imp 4580 89
all 4581
imp 4582 89
= 4579 5
imp 4584 89
all 4585
imp 4586 89
imp 917 4587
imp 4583 4588
all 4589
spec 925 927 1577
spec 4590 1 4591
spec 4577 132 4592
imp 3280 1606
all 4594
all 4595
s 4578
+ 4597 1
= 4598 3286
imp 4599 89
all 4600
imp 4601 89
+ 3291 4578
= 17 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4602 4608
imp 4609 89
imp 4610 89
imp 4596 4611
imp 4612 89
imp 4613 89
imp 252 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
= 639 589
imp 4623 89
all 4624
imp 4625 89
= 4061 596
imp 4627 89
all 4628
imp 4629 89
imp 3225 1738
all 4631
all 4632
* 272 1239
s 4634
+ 4635 1
= 4636 3231
imp 4637 89
all 4638
imp 4639 89
+ 3236 4634
= 17 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4640 4646
imp 4647 89
imp 4648 89
imp 4633 4649
imp 4650 89
imp 4651 89
imp 252 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 2563 4563
imp 4660 4661
imp 4630 4662
= 4072 767
imp 4664 89
all 4665
imp 4666 89
= 174 2589
imp 4668 89
all 4669
imp 4670 89
imp 4671 1814
all 4672
all 4673
s 2052
* 4675 5
s 4676
= 639 4677
imp 4678 89
all 4679
imp 4680 89
* 1 4677
+ 4682 132
= 17 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4681 4688
imp 4689 89
imp 4690 89
imp 4674 4691
imp 4692 89
imp 4693 89
imp 252 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 2616 917
imp 4702 4703
imp 4667 4704
all 4705
s 1590
= 174 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 1891
all 4712
all 4713
s 2536
* 4715 5
s 4716
= 639 4717
imp 4718 89
all 4719
imp 4720 89
* 1 4717
+ 4722 132
= 17 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4721 4728
imp 4729 89
imp 4730 89
imp 4714 4731
imp 4732 89
imp 4733 89
imp 252 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 1905 917
imp 4742 4743
imp 4090 4744
all 4745
all 4746
v n15
* 5 4748
s 4749
+ 4750 1
= 4751 278
imp 4752 89
all 4753
imp 4754 89
+ 283 4749
= 132 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4755 4761
imp 4762 89
imp 271 4763
imp 1170 4764
all 4765
all 4766
imp 4767 1189
imp 4768 89
imp 4769 89
imp 252 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 1001 4764
all 4779
all 4780
imp 4781 1036
imp 4782 89
imp 4783 89
imp 252 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 917
imp 4778 4793
imp 137 4794
all 4795
all 4796
all 4797
spec 1221 589 1577
spec 4798 376 4799
spec 4747 272 4800
spec 4706 927 4801
spec 4663 1 4802
= 1583 132
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
= 1715 5
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
= 7 596
imp 4814 89
all 4815
imp 4816 89
imp 4813 4817
spec 636 272 1577
spec 4818 117 4819
mp 4808 4820 1577
mp 4626 4803 4821
imp 1669 1189
imp 4823 89
imp 4824 89
imp 252 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
= 3388 3231
imp 4834 89
all 4835
imp 4836 89
+ 3236 3386
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4837 4843
imp 4844 89
imp 4845 89
imp 4633 4846
imp 4847 89
imp 4848 89
imp 252 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 2002 4857
spec 3459 117 3460
spec 4858 5 4859
mp 4833 4860 1577
mp 4622 4822 4861
mp 2372 4862 1577
mp 4571 4593 4863
spec 2564 1 1577
mp 2372 4865 1577
mp 445 4864 4866
mp 4516 4567 4867
intro 4868
imp 2002 4191
spec 4870 5 1577
mp 4833 4871 1577
mp 4313 4869 4872
mp 89 1577 4873
intro 4874
gen 4875
mp 4505 4510 4876
intro 4877
dne 4878
mp 89 1577 4879
intro 4880
gen 4881
mp 4484 4503 4882
intro 4883
dne 4884
intro 4885
dne 4886
intro 4887
mp 1320 1577 4888
imp 1680 89
all 4890
spec 4508 17 4509
= 1418 17
imp 4893 89
all 4894
imp 4895 89
imp 917 1422
imp 4896 4897
all 4898
spec 925 5 1577
spec 4899 1 4900
spec 923 132 4901
imp 2361 4363
imp 4903 89
imp 4904 89
imp 252 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
= 1715 272
imp 4914 89
all 4915
imp 4916 89
= 4061 2538
imp 4918 89
all 4919
imp 4920 89
+ 2543 272
= 17 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4921 4927
imp 4928 89
imp 4929 89
imp 2535 4930
imp 4931 89
imp 4932 89
imp 252 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 2002 921
imp 4941 4942
imp 4917 4943
= 1792 589
imp 4945 89
all 4946
imp 4947 89
= 639 2591
imp 4949 89
all 4950
imp 4951 89
+ 2596 132
= 17 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4952 4958
imp 4959 89
imp 4960 89
imp 2588 4961
imp 4962 89
imp 4963 89
imp 252 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 2079 917
imp 4972 4973
imp 4948 4974
all 4975
= 1869 117
imp 4977 89
all 4978
imp 4979 89
= 174 1798
imp 4981 89
all 4982
imp 4983 89
imp 4984 1891
all 4985
all 4986
* 4707 5
s 4988
= 639 4989
imp 4990 89
all 4991
imp 4992 89
* 1 4989
+ 4994 132
= 17 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4993 5000
imp 5001 89
imp 5002 89
imp 4987 5003
imp 5004 89
imp 5005 89
imp 252 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 4743
imp 4980 5015
all 5016
all 5017
spec 4798 272 4799
spec 5018 117 5019
spec 4976 5 5020
spec 4944 1 5021
mp 4807 5022 1577
mp 4913 5023 1577
mp 1680 5024 1577
mp 917 4902 5025
spec 443 17 1577
spec 4870 1 1577
mp 1680 5028 1577
mp 1370 5027 5029
intro 5030
mp 445 5026 5031
mp 2335 1577 5032
intro 5033
gen 5034
mp 4891 4892 5035
intro 5036
dne 5037
intro 5038
gen 5039
intro 5040
mp 1321 4889 5041
intro 5042
intro 5043
intro 5044
intro 5045
intro 5046
gen 5047
gen 5048
gen 5049
gen 5050
gen 5051
mp 1333 4482 5052
intro 5053
spec 333 1 1577
= 132 198
imp 5056 89
all 5057
spec 203 117 1577
mp 1377 5059 1577
= 153 17
* 153 198
= 5062 225
* 151 198
* 117 198
= 5064 5065
= 151 117
imp 5066 5067
* 1128 198
= 5069 226
= 1128 5
imp 5070 5071
all 5072
spec 234 153 1577
spec 5073 17 5074
spec 5068 1 5075
= 4534 331
* 151 272
= 5078 1
* 132 117
* 5080 5
* 272 132
* 5082 17
= 5083 1
* 1 272
= 1273 5085
spec 66 132 1577
spec 5086 17 5087
subst 5084 151 3837 5088 1577
* 117 132
* 5 5090
= 1 5083
* 5090 5
* 132 272
* 5094 17
= 5095 1
* 5 132
* 117 5097
* 17 272
* 132 5099
= 5100 1
* 3832 132
* 3837 1
* 17 1418
= 5103 5104
* 153 1
* 117 59
= 5106 5107
all 5108
spec 86 5 1577
spec 5109 117 5110
spec 5105 132 5111
* 153 132
= 5078 5085
refl 5113
law 5115
subst 5114 153 3832 3847 5116
= 1 5078
* 132 70
= 4534 5119
* 3094 1
* 272 59
= 5121 5122
all 5123
spec 86 117 1577
spec 5124 5 5125
spec 5120 132 5126
subst 5118 5113 5098 5127 5116
subst 5101 5113 5102 5117 5128
subst 5101 5102 5091 5112 5129
* 117 3055
* 132 3065
= 5132 1418
spec 5086 5 5087
refl 5131
law 5135
subst 5133 3055 5097 5134 5136
* 5094 1
* 132 1273
= 5138 5139
spec 5124 132 5125
spec 5140 5 5141
subst 5096 5131 5098 5137 5142
subst 5096 5098 5091 5130 5143
= 5083 1369
spec 5086 117 5087
refl 5081
law 5147
subst 5145 5080 5090 5146 5148
subst 5084 5093 5091 5144 5149
subst 5092 5081 5091 5150 5148
subst 5079 5102 5091 5112 5117
subst 5079 5091 5081 5151 5152
subst 5079 5081 3837 5089 5153
subst 5077 132 198 1577 5154
mp 5063 5076 5155
mp 5061 1577 5156
intro 5157
gen 5158
mp 5058 5060 5159
intro 5160
dne 5161
mp 914 5055 5162
intro 5163
mp 335 1577 5164
intro 5165
gen 5166
mp 1228 1577 5167
intro 5168
dne 5169
intro 5170
intro 5171
gen 5172
gen 5173
gen 5174
mp 1234 5054 5175
intro 5176
spec 4508 1 4509
= 1418 117
imp 5179 89
all 5180
imp 5181 89
= 4061 1288
imp 5183 89
all 5184
imp 5185 89
+ 1293 272
= 17 5187
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 5186 5192
imp 5193 89
imp 5194 89
imp 4179 5195
imp 5196 89
imp 5197 89
imp 252 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
s 3471
+ 5207 1
= 5208 1288
imp 5209 89
all 5210
imp 5211 89
+ 1293 3471
= 17 5213
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 5212 5218
imp 5219 89
imp 5220 89
imp 4179 5221
imp 5222 89
imp 5223 89
imp 252 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
s 3539
+ 5233 1
= 5234 2054
imp 5235 89
all 5236
imp 5237 89
+ 2059 3539
= 17 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5238 5244
imp 5245 89
imp 5246 89
imp 4220 5247
imp 5248 89
imp 5249 89
imp 252 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 4231 3162
imp 5258 5259
imp 2532 1814
all 5261
all 5262
= 639 2538
imp 5264 89
all 5265
imp 5266 89
+ 2543 132
= 17 5268
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 5267 5273
imp 5274 89
imp 5275 89
imp 5263 5276
imp 5277 89
imp 5278 89
imp 252 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5263 2552
imp 5288 89
imp 5289 89
imp 252 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 109
imp 5287 5299
all 5300
imp 1894 1072
imp 5302 89
imp 5303 89
imp 252 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 1905 109
imp 5312 5313
all 5314
all 5315
spec 1088 589 1577
spec 5316 132 5317
spec 5301 331 5318
spec 5260 17 5319
imp 588 1738
all 5321
all 5322
= 5234 2285
imp 5324 89
all 5325
imp 5326 89
+ 2290 3539
= 17 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5327 5333
imp 5334 89
imp 5335 89
imp 5323 5336
imp 5337 89
imp 5338 89
imp 252 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
+ 1590 596
= 174 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 1738
all 5353
all 5354
* 596 117
s 5356
+ 5357 1
+ 800 272
s 5359
* 5360 5
s 5361
= 5358 5362
imp 5363 89
all 5364
imp 5365 89
* 1 5362
+ 5367 5356
= 17 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5366 5373
imp 5374 89
imp 5375 89
imp 5355 5376
imp 5377 89
imp 5378 89
imp 252 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 1752 5387
+ 1722 589
= 174 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 1814
all 5394
all 5395
* 767 117
s 5397
+ 5398 1
+ 1239 132
s 5400
* 5401 5
s 5402
= 5399 5403
imp 5404 89
all 5405
imp 5406 89
* 1 5403
+ 5408 5397
= 17 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 5407 5414
imp 5415 89
imp 5416 89
imp 5396 5417
imp 5418 89
imp 5419 89
imp 252 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 3427 5428
all 5429
= 4072 2054
imp 5431 89
all 5432
imp 5433 89
+ 2059 589
= 17 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5434 5440
imp 5441 89
imp 5442 89
imp 2361 5443
imp 5444 89
imp 5445 89
imp 252 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 760 1891
all 5455
all 5456
imp 5457 854
imp 5458 89
imp 5459 89
imp 252 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
+ 1798 589
= 174 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 1891
all 5474
all 5475
+ 1590 132
s 5477
* 5478 5
s 5479
= 1130 5480
imp 5481 89
all 5482
imp 5483 89
* 1 5480
+ 5485 1128
= 17 5486
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 5484 5491
imp 5492 89
imp 5493 89
imp 5476 5494
imp 5495 89
imp 5496 89
imp 252 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5468 5505
all 5506
all 5507
imp 2563 5508
imp 760 4764
all 5510
all 5511
imp 5512 854
imp 5513 89
imp 5514 89
imp 252 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 1124 4764
all 5524
all 5525
imp 5526 1148
imp 5527 89
imp 5528 89
imp 252 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5523 5537
all 5538
all 5539
imp 3427 5540
all 5541
spec 1165 589 1577
spec 5542 272 5543
spec 5509 117 5544
mp 5454 5545 1577
spec 5430 5 5546
spec 5388 1 5547
mp 4498 5548 1577
subst 5347 552 132 1577 5549
mp 5232 5320 5550
mp 5206 5551 1577
= 331 331
= 1418 3055
imp 5554 89
spec 5555 1 1577
mp 5553 5556 3149
intro 5557
subst 1277 331 17 5552 5558
mp 5182 1577 5559
intro 5560
gen 5561
mp 4500 5178 5562
intro 5563
dne 5564
mp 335 1577 5565
intro 5566
gen 5567
mp 136 1577 5568
intro 5569
dne 5570
intro 5571
intro 5572
intro 5573
gen 5574
gen 5575
gen 5576
gen 5577
gen 5578
mp 1222 5177 5579
intro 5580
imp 870 1105
all 5582
all 5583
imp 5584 986
imp 5585 89
imp 5586 89
imp 252 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
+ 767 866
= 174 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 1105
all 5601
all 5602
+ 589 638
s 5604
* 5605 5
s 5606
= 1130 5607
imp 5608 89
all 5609
imp 5610 89
* 1 5607
+ 5612 1128
= 17 5613
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 5611 5618
imp 5619 89
imp 5620 89
imp 5603 5621
imp 5622 89
imp 5623 89
imp 252 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5595 5632
all 5633
imp 1161 5634
all 5635
+ 596 0
= 174 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 1017
all 5642
all 5643
s 5080
+ 5645 1
+ 272 0
s 5647
* 5648 5
s 5649
= 5646 5650
imp 5651 89
all 5652
imp 5653 89
* 1 5650
+ 5655 5080
= 17 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
imp 5663 89
imp 5644 5664
imp 5665 89
imp 5666 89
imp 252 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 2277 5675
all 5676
ind 1161
+ 767 0
= 174 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 1105
all 5684
all 5685
+ 589 0
s 5687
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
imp 5686 5704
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
= 1 69
= 70 17
imp 2876 970
spec 972 117 1577
spec 5718 1 5719
mp 2277 5720 1577
subst 1582 1 51 5721 1664
spec 53 5 1577
subst 5717 51 1 5722 5723
refl 59
law 5725
subst 5716 59 5 5724 5726
imp 588 1105
all 5728
all 5729
= 4061 2285
imp 5731 89
all 5732
imp 5733 89
+ 2290 272
= 17 5735
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
imp 5734 5740
imp 5741 89
imp 5742 89
imp 5730 5743
imp 5744 89
imp 5745 89
imp 252 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
+ 17 0
= 1 4027
add0 17
law 5757
refl 5755
law 5759
subst 5756 5755 17 5758 5760
subst 5754 17 5755 5761 1577
subst 5715 5 59 5727 5762
intro 5763
gen 5764
mp 5677 5678 5765
= 5 5085
imp 5767 89
imp 1269 5768
imp 5769 89
imp 5770 89
all 5771
imp 3344 1255
all 5773
all 5774
= 742 3353
imp 5776 89
all 5777
imp 5778 89
+ 3358 117
= 17 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5779 5785
imp 5786 89
imp 5787 89
imp 5775 5788
imp 5789 89
imp 5790 89
imp 252 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
= 5 3379
imp 5800 89
imp 1680 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5799 5806
imp 870 1606
all 5808
all 5809
imp 5810 986
imp 5811 89
imp 5812 89
imp 252 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
= 5 3483
imp 5822 89
imp 1752 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5821 5828
all 5829
spec 1058 132 1577
spec 5830 5 5831
spec 5807 1 5832
mp 5595 5833 1577
+ 800 1286
= 174 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 1255
all 5840
all 5841
+ 596 640
s 5843
* 5844 5
s 5845
= 3786 5846
imp 5847 89
all 5848
imp 5849 89
* 1 5846
+ 5851 3784
= 17 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5850 5857
imp 5858 89
imp 5859 89
imp 5842 5860
imp 5861 89
imp 5862 89
imp 252 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
+ 1239 2052
= 174 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 1606
all 5877
all 5878
s 5596
* 5880 5
s 5881
= 742 5882
imp 5883 89
all 5884
imp 5885 89
* 1 5882
+ 5887 117
= 17 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5886 5893
imp 5894 89
imp 5895 89
imp 5879 5896
imp 5897 89
imp 5898 89
imp 252 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
* 331 272
* 3055 589
= 5909 1
* 117 5085
* 132 927
= 5912 1418
subst 4546 5 5085 1577 4548
refl 5911
law 5915
subst 5913 5085 5 5914 5916
* 1 874
= 1 5912
= 5912 1
* 1048 272
* 5097 1
* 5 1418
= 5922 5923
spec 85 117 3493
spec 5924 272 5925
= 5909 3379
spec 3845 1 3846
refl 5908
law 5929
subst 5927 331 1048 5928 5930
= 1 5909
* 3055 1
* 132 59
= 5933 5934
spec 5124 1 5125
spec 5935 272 5936
subst 5932 5908 5911 5937 5930
subst 5920 5908 5921 5931 5938
subst 5920 5921 5918 5926 5939
subst 5919 5911 5918 5940 5916
subst 5910 5921 5918 5926 5931
subst 5910 5918 5911 5941 5942
subst 5910 5911 153 5917 5943
imp 588 1606
all 5945
all 5946
* 3539 800
s 5948
+ 5949 1
= 5950 2285
imp 5951 89
all 5952
imp 5953 89
+ 2290 5948
= 17 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5954 5960
imp 5961 89
imp 5962 89
imp 5947 5963
imp 5964 89
imp 5965 89
imp 252 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
s 138
+ 132 173
+ 272 117
s 5977
= 5978 1
+ 17 132
+ 51 5980
+ 272 376
= 1 5982
= 5982 1
+ 51 17
+ 132 5985
+ 272 3984
= 5987 1
+ 51 138
+ 51 5977
= 5990 309
+ 1 272
= 1334 5992
spec 15 132 1577
spec 5993 17 5994
refl 5989
law 5996
subst 5991 138 5980 5995 5997
+ 272 309
+ 51 1334
= 5999 6000
+ 589 8
+ 5 1583
= 6002 6003
all 6004
spec 34 132 1577
spec 6005 51 6006
spec 6001 17 6007
subst 5988 5989 5981 5998 6008
= 5982 1334
= 376 1
+ 17 51
+ 1 117
= 118 6013
spec 15 17 1577
spec 6014 51 6015
= 1 4019
= 4019 1
s 5755
= 4028 198
refl 6019
law 6021
subst 6020 5755 17 5758 6022
addS 17 0
law 6024
subst 6018 6019 173 6023 6025
refl 6012
law 6027
subst 6017 6012 173 6026 6028
subst 6011 6012 5985 6016 6029
refl 5976
law 6031
subst 6010 173 5985 6030 6032
subst 5984 5986 5981 6009 6033
subst 5983 5976 5981 6034 6032
+ 5980 51
+ 117 272
+ 6037 51
= 6038 1
+ 17 3986
+ 117 309
+ 51 118
= 6041 6042
+ 132 8
+ 5 133
= 6044 6045
all 6046
spec 34 17 1577
spec 6047 51 6048
spec 6043 132 6049
+ 17 4024
+ 272 51
+ 117 6052
= 6053 118
spec 5993 51 5994
refl 6051
law 6056
subst 6054 4024 3986 6055 6057
+ 6037 1
+ 117 1334
= 6059 6060
+ 132 5
+ 6062 1
= 6063 6044
all 6064
spec 23 17 1577
spec 6065 132 6066
spec 6061 51 6067
subst 6039 6051 6040 6058 6068
subst 6039 6040 5981 6050 6069
s 5980
= 1 6038
+ 5980 0
s 6073
+ 6037 0
s 6075
= 6076 198
add0 5980
law 6078
refl 6074
law 6080
subst 6077 6073 5980 6079 6081
addS 5980 0
law 6083
subst 6039 6074 6071 6082 6084
refl 6036
law 6086
subst 6072 6036 6071 6085 6087
= 5978 198
refl 5975
law 6090
subst 6089 138 5980 5995 6091
subst 5979 6071 6036 6088 6092
subst 5979 6036 5981 6070 6093
subst 5979 5981 5976 6035 6094
+ 800 596
= 174 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 1255
all 6101
all 6102
+ 596 272
s 6104
* 6105 5
s 6106
= 5208 6107
imp 6108 89
all 6109
imp 6110 89
* 1 6107
+ 6112 3471
= 17 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6111 6118
imp 6119 89
imp 6120 89
imp 6103 6121
imp 6122 89
imp 6123 89
imp 252 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
+ 1239 767
= 174 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 1606
all 6138
all 6139
s 1120
* 6141 5
s 6142
= 742 6143
imp 6144 89
all 6145
imp 6146 89
* 1 6143
+ 6148 117
= 17 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6147 6154
imp 6155 89
imp 6156 89
imp 6140 6157
imp 6158 89
imp 6159 89
imp 252 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
s 6133
= 174 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 1606
all 6174
all 6175
s 6141
* 6177 5
s 6178
= 3350 6179
imp 6180 89
all 6181
imp 6182 89
* 1 6179
+ 6184 3348
= 17 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6183 6190
imp 6191 89
imp 6192 89
imp 6176 6193
imp 6194 89
imp 6195 89
imp 252 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6168 6204
imp 870 1738
all 6206
all 6207
= 3388 879
imp 6209 89
all 6210
imp 6211 89
+ 884 3386
= 17 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 6212 6218
imp 6219 89
imp 6220 89
imp 6208 6221
imp 6222 89
imp 6223 89
imp 252 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 2179 6232
all 6233
spec 907 272 1577
spec 6234 138 6235
spec 6205 331 6236
= 5358 6143
imp 6238 89
all 6239
imp 6240 89
+ 6148 5356
= 17 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6241 6247
imp 6248 89
imp 6249 89
imp 6140 6250
imp 6251 89
imp 6252 89
imp 252 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 1680 6261
spec 6262 1 1577
mp 1269 6263 1577
mp 6132 6237 6264
subst 5974 5975 5976 6095 6265
subst 5907 5908 153 5944 6266
intro 6267
mp 5767 1577 1577
intro 6269
intro 6270
mp 5769 1577 6271
intro 6272
dne 6273
mp 5767 6268 6274
intro 6275
mp 1269 1577 1577
intro 6277
intro 6278
mp 5769 1577 6279
intro 6280
dne 6281
mp 1269 6276 6282
intro 6283
mp 5770 6284 1577
mp 5871 1577 6285
intro 6286
gen 6287
mp 5772 5834 6288
intro 6289
dne 6290
intro 6291
gen 6292
intro 6293
gen 6294
mp 5636 5766 6295
intro 6296
gen 6297
gen 6298
gen 6299
mp 1166 5581 6300
intro 6301
imp 3344 1017
all 6303
all 6304
= 639 3353
imp 6306 89
all 6307
imp 6308 89
+ 3358 132
= 17 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6309 6315
imp 6316 89
imp 6317 89
imp 6305 6318
imp 6319 89
imp 6320 89
imp 252 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6305 5788
imp 6330 89
imp 6331 89
imp 252 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 109
imp 6329 6341
all 6342
all 6343
imp 1087 6344
all 6345
= 639 239
imp 6347 89
all 6348
imp 6349 89
+ 244 132
= 17 6351
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 6350 6356
imp 6357 89
imp 6358 89
imp 2252 6359
imp 6360 89
imp 6361 89
imp 252 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 2263 109
imp 6370 6371
all 6372
all 6373
ind 1087
mp 2263 2280 1577
subst 1582 1 51 6376 1664
spec 2278 5 2279
mp 6370 6378 1577
subst 1578 51 1 6377 6379
intro 6380
intro 6381
gen 6382
gen 6383
mp 6374 6375 6384
= 17 3844
imp 6386 89
imp 1530 6387
imp 6388 89
imp 6389 89
all 6390
imp 3280 1105
all 6392
all 6393
imp 6394 3300
imp 6395 89
imp 6396 89
imp 252 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 1313 5768
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6405 6410
imp 870 1255
all 6412
all 6413
imp 6414 986
imp 6415 89
imp 6416 89
imp 252 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 1620 5801
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6425 6430
all 6431
spec 1058 117 1577
spec 6432 17 6433
spec 6411 5 6434
mp 6329 6435 1577
= 17 5085
imp 6437 89
imp 1313 6438
imp 6439 89
imp 6440 89
all 6441
= 639 3286
imp 6443 89
all 6444
imp 6445 89
+ 3291 132
= 17 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
imp 6446 6452
imp 6453 89
imp 6454 89
imp 6394 6455
imp 6456 89
imp 6457 89
imp 252 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 3225 1255
all 6467
all 6468
imp 6469 3245
imp 6470 89
imp 6471 89
imp 252 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 2372 5801
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6480 6485
spec 5830 117 5831
spec 6486 5 6487
mp 6466 6488 1577
= 117 17
= 132 1
* 17 589
= 6492 1
mp 6437 1577 1577
intro 6494
intro 6495
mp 6439 1577 6496
intro 6497
dne 6498
refl 17
law 6500
subst 1510 17 5085 6499 6501
= 6492 3379
imp 1285 4337
imp 6504 89
imp 6505 89
imp 252 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
= 4061 2054
imp 6515 89
all 6516
imp 6517 89
+ 2059 272
= 17 6519
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6518 6524
imp 6525 89
imp 6526 89
imp 2361 6527
imp 6528 89
imp 6529 89
imp 252 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 2372 1578
imp 6538 6539
imp 2535 5276
imp 6541 89
imp 6542 89
imp 252 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 2563 109
imp 6551 6552
all 6553
spec 6554 5 1577
spec 6540 1 6555
= 117 273
imp 6557 89
imp 6514 6558
mp 6514 1577 1577
intro 6560
intro 6561
mp 6559 1577 6562
intro 6563
dne 6564
mp 6514 6556 6565
mp 1313 1577 1577
intro 6567
intro 6568
mp 6439 1577 6569
intro 6570
dne 6571
mp 1313 6566 6572
refl 273
law 6574
subst 6503 5 1 6573 6575
subst 6493 5085 17 6502 6576
mp 6557 1577 1577
intro 6578
intro 6579
mp 6559 1577 6580
intro 6581
dne 6582
subst 6491 273 17 6577 6583
mp 6490 1577 6584
intro 6585
gen 6586
mp 6442 6489 6587
intro 6588
dne 6589
mp 37 1577 6590
intro 6591
gen 6592
mp 6391 6436 6593
intro 6594
dne 6595
intro 6596
intro 6597
gen 6598
gen 6599
intro 6600
gen 6601
mp 6346 6385 6602
gen 6603
mp 1089 6302 6604
intro 6605
imp 6391 89
= 117 5085
imp 6608 89
imp 1313 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
* 640 17
s 6615
= 7 6616
imp 6617 89
all 6618
imp 6619 89
* 1 6616
+ 6621 5
= 117 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6620 6627
imp 6628 89
imp 6629 89
all 6630
= 272 264
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 262 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
all 6641
spec 413 5 1577
spec 6642 1 6643
spec 411 117 6644
= 132 3379
imp 6646 89
imp 2372 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
spec 6650 1 1577
= 132 245
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 243 6658
imp 6659 89
= 589 264
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 262 6665
imp 6666 89
= 589 1097
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 1096 6672
imp 6673 89
imp 6667 6674
imp 1170 6675
all 6676
all 6677
= 174 1175
imp 6679 89
all 6680
imp 6681 89
+ 1180 17
= 132 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6682 6688
imp 6689 89
imp 6690 89
imp 6678 6691
imp 6692 89
imp 6693 89
imp 6660 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
spec 1311 17 1577
= 237 3000
imp 6701 89
all 6702
imp 6703 89
* 1 3000
+ 6705 51
= 117 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 6704 6711
imp 6712 89
* 276 132
s 6714
= 1004 6715
imp 6716 89
all 6717
imp 6718 89
* 1 6715
+ 6720 1002
= 272 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6719 6726
imp 6727 89
imp 824 6728
imp 1001 6729
all 6730
all 6731
imp 6732 6630
imp 6733 89
imp 6734 89
imp 6713 6735
imp 6736 89
spec 6697 5 1577
mp 6713 1577 1577
= 742 2052
imp 6740 89
all 6741
imp 6742 89
= 7 461
imp 6744 89
all 6745
imp 6746 89
* 1 461
+ 6748 5
= 589 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6747 6754
imp 6755 89
s 376
* 6757 272
s 6758
= 1092 6759
imp 6760 89
all 6761
imp 6762 89
* 1 6759
+ 6764 1090
= 589 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6763 6770
imp 6771 89
imp 6756 6772
imp 6743 6773
* 276 589
s 6775
= 1242 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 1240
= 596 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
imp 605 6789
imp 3225 6790
all 6791
spec 6792 5 1577
spec 6774 1 6793
= 1715 1286
imp 6795 89
all 6796
imp 6797 89
= 742 767
imp 6799 89
all 6800
imp 6801 89
= 1792 5
imp 6803 89
all 6804
imp 6805 89
imp 6806 2838
imp 6802 6807
= 639 17
imp 6809 89
all 6810
imp 6811 89
= 639 5
imp 6813 89
all 6814
imp 6815 89
imp 113 6816
imp 6812 6817
all 6818
spec 130 6 1577
spec 6819 589 6820
spec 6808 866 6821
mp 1001 6822 1577
spec 107 589 1577
mp 6798 6823 6824
mp 3344 6794 6825
mp 824 6826 1577
intro 6827
intro 6828
gen 6829
gen 6830
mp 6732 1577 6831
mp 6629 6832 1577
intro 6833
mp 6734 6739 6834
intro 6835
mp 6737 6738 6836
intro 6837
mp 6699 6700 6838
intro 6839
mp 1313 1577 6840
* 3351 17
s 6842
= 929 6843
imp 6844 89
all 6845
imp 6846 89
* 1 6843
+ 6848 927
= 117 6849
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 6847 6854
imp 6855 89
= 639 6843
imp 6857 89
all 6858
imp 6859 89
+ 6848 132
= 117 6861
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6860 6866
imp 6867 89
* 3284 117
s 6869
= 4061 6870
imp 6871 89
all 6872
imp 6873 89
* 1 6870
+ 6875 272
= 132 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 6874 6881
imp 6882 89
= 7 6870
imp 6884 89
all 6885
imp 6886 89
+ 6875 5
= 132 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6887 6893
imp 6894 89
imp 6895 6491
imp 6883 6896
* 3229 132
s 6898
= 174 6899
imp 6900 89
all 6901
imp 6902 89
* 1 6899
+ 6904 17
= 272 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6903 6910
imp 6911 89
= 7 6899
imp 6913 89
all 6914
imp 6915 89
+ 6904 5
= 272 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6916 6922
imp 6923 89
imp 6924 109
imp 6912 6925
all 6926
= 174 461
imp 6928 89
all 6929
imp 6930 89
+ 6748 17
= 589 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6931 6937
imp 6938 89
imp 6756 109
imp 6939 6940
all 6941
all 6942
= 596 539
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 537 6948
imp 6949 89
= 596 694
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 693 6955
imp 6956 89
imp 6957 109
imp 6950 6958
all 6959
all 6960
all 6961
spec 707 17 1577
spec 6962 5 6963
spec 6943 638 6964
spec 6927 117 6965
spec 6897 5085 6966
mp 6868 6967 1577
= 4061 640
imp 6969 89
all 6970
imp 6971 89
= 4072 866
imp 6973 89
all 6974
imp 6975 89
* 866 117
s 6977
= 7 6978
imp 6979 89
all 6980
imp 6981 89
* 1 6978
+ 6983 5
= 132 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6982 6989
imp 6990 89
= 837 6870
imp 6992 89
all 6993
imp 6994 89
+ 6875 835
= 132 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6995 7001
imp 7002 89
imp 6991 7003
imp 6976 7004
imp 3344 6729
all 7006
spec 7007 132 1577
spec 7005 1 7008
spec 97 638 1577
mp 6972 7009 7010
mp 6629 7011 1577
mp 6856 6968 7012
mp 6608 6841 7013
intro 7014
mp 6611 6653 7015
intro 7016
mp 6652 1577 7017
intro 7018
gen 7019
mp 6631 6645 7020
intro 7021
dne 7022
intro 7023
mp 985 1577 1577
intro 7025
intro 7026
mp 987 1577 7027
intro 7028
dne 7029
mp 985 7024 7030
intro 7031
mp 873 1577 1577
intro 7033
intro 7034
mp 987 1577 7035
intro 7036
dne 7037
mp 873 7032 7038
intro 7039
mp 988 1577 1577
intro 7041
intro 7042
mp 990 1577 7043
intro 7044
dne 7045
mp 988 7040 7046
intro 7047
mp 252 1577 1577
intro 7049
intro 7050
mp 990 1577 7051
intro 7052
dne 7053
mp 252 7048 7054
intro 7055
mp 991 7056 1577
mp 6614 1577 7057
intro 7058
gen 7059
mp 993 1577 7060
intro 7061
dne 7062
mp 6607 1577 7063
intro 7064
gen 7065
mp 996 1577 7066
intro 7067
dne 7068
intro 7069
gen 7070
gen 7071
gen 7072
mp 1059 6606 7073
intro 7074
= 5 51
= 17 51
= 639 3000
imp 7078 89
all 7079
imp 7080 89
+ 6705 132
= 117 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7081 7087
imp 7088 89
= 7 3000
imp 7090 89
all 7091
imp 7092 89
+ 6705 5
= 117 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7093 7099
imp 7100 89
= 117 1
imp 7101 7102
imp 7089 7103
= 174 3078
imp 7105 89
all 7106
imp 7107 89
* 1 3078
+ 7109 17
= 132 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 7108 7115
imp 7116 89
= 7 3078
imp 7118 89
all 7119
imp 7120 89
+ 7109 5
= 132 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 7121 7127
imp 7128 89
imp 7129 109
imp 7117 7130
all 7131
= 589 539
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 537 7137
imp 7138 89
= 589 694
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 693 7144
imp 7145 89
imp 7146 109
imp 7139 7147
all 7148
all 7149
all 7150
spec 707 5 1577
spec 7151 1 7152
spec 705 0 7153
spec 7132 17 7154
spec 7104 51 7155
mp 957 7156 1577
mp 252 7157 1577
intro 7158
mp 957 1577 1577
intro 7160
intro 7161
mp 959 1577 7162
intro 7163
dne 7164
mp 957 7159 7165
intro 7166
mp 945 1577 1577
intro 7168
intro 7169
mp 959 1577 7170
intro 7171
dne 7172
mp 945 7167 7173
intro 7174
mp 960 1577 1577
intro 7176
intro 7177
mp 962 1577 7178
intro 7179
dne 7180
mp 960 7175 7181
intro 7182
mp 962 1577 7051
intro 7184
dne 7185
mp 252 7183 7186
intro 7187
mp 963 7188 1577
mp 7077 1577 7189
intro 7190
gen 7191
mp 965 1577 7192
intro 7193
dne 7194
mp 7076 1577 7195
intro 7196
gen 7197
mp 968 1577 7198
intro 7199
dne 7200
intro 7201
gen 7202
gen 7203
mp 973 7075 7204
intro 7205
= 1273 117
imp 7207 89
all 7208
imp 7209 89
= 5934 17
spec 7208 59 1577
* 272 69
= 7213 1
* 3065 5
= 7215 1
= 7215 64
refl 5933
law 7218
subst 7217 3055 117 1577 7219
subst 7216 331 17 1577 7220
= 1 7215
* 3065 1
* 272 70
= 7223 7224
* 3102 1
* 589 59
= 7226 7227
all 7228
spec 86 132 1577
spec 7229 5 7230
spec 7225 1 7231
subst 7222 5933 5934 7232 7219
subst 7214 5933 17 7221 7233
mp 7211 7212 7234
intro 7235
mp 7210 1577 7236
intro 7237
gen 7238
mp 334 1577 7239
intro 7240
dne 7241
mp 4896 1577 7242
intro 7243
gen 7244
mp 334 1577 7245
intro 7246
dne 7247
intro 7248
intro 7249
gen 7250
gen 7251
gen 7252
mp 926 7206 7253
intro 7254
imp 997 89
all 7256
imp 7257 89
imp 911 7258
all 7259
imp 969 89
all 7261
imp 7262 89
ind 911
spec 7261 51 1577
spec 307 1 1577
mp 307 7265 7266
intro 7267
mp 7263 7264 7268
imp 6340 89
all 7270
imp 7271 89
spec 7270 1369 1577
* 117 589
s 7274
+ 7275 1
= 7276 3353
imp 7277 89
all 7278
imp 7279 89
+ 3358 7274
= 17 7281
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 7280 7286
imp 7287 89
imp 7288 89
imp 6305 7289
imp 7290 89
imp 7291 89
imp 252 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 1047 7300
* 117 596
s 7302
+ 7303 1
= 7304 879
imp 7305 89
all 7306
imp 7307 89
+ 884 7302
= 17 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7308 7314
imp 7315 89
imp 7316 89
imp 5584 7317
imp 7318 89
imp 7319 89
imp 252 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 1119 7328
all 7329
spec 907 17 1577
spec 7330 5 7331
spec 7301 1 7332
mp 865 7333 1577
mp 904 7273 7334
intro 7335
mp 7272 1577 7336
intro 7337
gen 7338
mp 910 1577 7339
intro 7340
dne 7341
intro 7342
gen 7343
mp 7260 7269 7344
gen 7345
mp 913 7255 7346
intro 7347
* 132 589
s 7349
+ 7350 1
= 7351 3353
imp 7352 89
all 7353
imp 7354 89
+ 3358 7349
= 17 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
imp 7355 7361
imp 7362 89
imp 7363 89
imp 6305 7364
imp 7365 89
imp 7366 89
imp 252 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
* 272 596
s 7376
+ 7377 1
= 7378 3286
imp 7379 89
all 7380
imp 7381 89
+ 3291 7376
= 17 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 7382 7388
imp 7389 89
imp 7390 89
imp 6394 7391
imp 7392 89
imp 7393 89
imp 252 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
= 7 458
imp 7403 89
all 7404
imp 7405 89
* 1 458
+ 7407 5
= 589 7408
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 7406 7413
imp 7414 89
imp 7415 271
imp 3280 7416
all 7417
all 7418
imp 7419 89
imp 7390 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
all 7426
imp 605 271
imp 3225 7428
all 7429
all 7430
imp 7431 89
imp 3244 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
= 800 769
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 766 7445
imp 7446 89
imp 7447 271
imp 760 7448
all 7449
all 7450
imp 7451 89
imp 756 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
all 7460
all 7461
spec 792 5 1577
spec 7462 1 7463
spec 790 376 7464
spec 7440 3837 7465
* 589 767
s 7467
+ 7468 1
= 7469 3231
imp 7470 89
all 7471
imp 7472 89
+ 3236 7467
= 17 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 7473 7479
imp 7480 89
imp 7481 89
imp 6469 7482
imp 7483 89
imp 7484 89
imp 252 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 4671 1606
all 7494
all 7495
* 596 800
s 7497
+ 7498 1
= 7499 4677
imp 7500 89
all 7501
imp 7502 89
+ 4682 7497
= 17 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7503 7509
imp 7510 89
imp 7511 89
imp 7496 7512
imp 7513 89
imp 7514 89
imp 252 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
= 117 245
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 243 7528
imp 7529 89
= 272 1247
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 1246 7535
imp 7536 89
imp 6638 7537
imp 3225 7538
all 7539
all 7540
= 117 7474
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 7473 7546
imp 7547 89
imp 7548 89
imp 7541 7549
imp 7550 89
imp 7551 89
imp 7530 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
spec 7521 5 1577
spec 7555 1 1577
= 237 3078
imp 7560 89
all 7561
imp 7562 89
+ 7109 51
= 132 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7563 7569
imp 7570 89
= 309 866
imp 7572 89
all 7573
imp 7574 89
= 309 1286
imp 7576 89
all 7577
imp 7578 89
* 51 132
s 7580
= 7 7581
imp 7582 89
all 7583
imp 7584 89
* 1 7581
+ 7586 5
= 272 7587
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 7585 7592
imp 7593 89
imp 7594 7101
imp 7579 7595
spec 7418 0 1577
spec 7596 51 7597
spec 313 272 1577
mp 7575 7598 7599
mp 7571 7600 1577
mp 252 1577 7601
= 5 596
imp 7603 89
* 276 272
s 7605
= 1092 7606
imp 7607 89
all 7608
imp 7609 89
* 1 7606
+ 7611 1090
= 589 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 7610 7617
imp 7618 89
+ 276 1
= 7620 2052
imp 7621 89
all 7622
imp 7623 89
+ 6757 1
= 7625 2536
imp 7626 89
all 7627
imp 7628 89
* 6757 589
s 7630
= 7 7631
imp 7632 89
all 7633
imp 7634 89
* 1 7631
+ 7636 5
= 596 7637
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 7635 7642
imp 7643 89
* 6757 132
s 7645
= 7 7646
imp 7647 89
all 7648
imp 7649 89
* 1 7646
+ 7651 5
= 272 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 7650 7657
imp 7658 89
imp 7644 7659
imp 7629 7660
* 1 767
imp 776 7415
imp 4671 7663
all 7664
spec 7665 6 1577
spec 7661 7662 7666
= 7625 6
imp 7668 89
all 7669
imp 7670 89
imp 2838 7671
spec 180 6 1577
spec 7672 596 7673
mp 1170 7674 1577
mp 7624 7667 7675
= 742 800
imp 7677 89
all 7678
imp 7679 89
* 376 589
s 7681
= 7 7682
imp 7683 89
all 7684
imp 7685 89
* 1 7682
+ 7687 5
= 596 7688
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 7686 7693
imp 7694 89
= 1242 7631
imp 7696 89
all 7697
imp 7698 89
+ 7636 1240
= 596 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7699 7705
imp 7706 89
imp 7695 7707
imp 7680 7708
* 276 596
s 7710
= 1593 7711
imp 7712 89
all 7713
imp 7714 89
* 1 7711
+ 7716 1591
= 767 7717
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 7715 7722
imp 7723 89
imp 776 7724
imp 2048 7725
all 7726
spec 7727 5 1577
spec 7709 1 7728
mp 1170 7729 1577
all 7665
imp 4711 810
all 7732
all 7733
= 742 2536
imp 7735 89
all 7736
imp 7737 89
imp 701 7695
imp 7738 7739
imp 7734 7740
s 1722
= 174 7742
imp 7743 89
all 7744
imp 7745 89
* 173 800
s 7747
= 7 7748
imp 7749 89
all 7750
imp 7751 89
* 1 7748
+ 7753 5
= 1239 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7752 7759
imp 7760 89
imp 7761 776
imp 7746 7762
all 7763
all 7764
imp 7415 776
imp 4671 7766
imp 7765 7767
all 7768
* 173 1239
s 7770
= 7 7771
imp 7772 89
all 7773
imp 7774 89
* 1 7771
+ 7776 5
= 1590 7777
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 7775 7782
imp 7783 89
imp 7784 809
imp 588 7785
all 7786
all 7787
imp 605 809
imp 817 7789
imp 7788 7790
all 7791
all 7792
* 173 1590
s 7794
= 7 7795
imp 7796 89
all 7797
imp 7798 89
* 1 7795
+ 7800 5
= 1722 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7799 7806
imp 7807 89
= 1239 598
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 595 7813
imp 7814 89
imp 7808 7815
imp 588 7816
all 7817
all 7818
= 767 720
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 718 7824
imp 7825 89
imp 7826 7761
imp 817 7827
imp 7819 7828
all 7829
all 7830
all 7831
* 173 1722
s 7833
= 7 7834
imp 7835 89
all 7836
imp 7837 89
* 1 7834
+ 7839 5
= 1798 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 7838 7845
imp 7846 89
imp 7847 605
imp 588 7848
all 7849
all 7850
imp 824 7784
imp 817 7852
imp 7851 7853
all 7854
all 7855
all 7856
all 7857
= 1875 802
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 799 7863
imp 7864 89
imp 7865 605
imp 588 7866
all 7867
all 7868
= 1722 598
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 595 7874
imp 7875 89
imp 824 7876
imp 817 7877
imp 7869 7878
all 7879
all 7880
all 7881
all 7882
all 7883
spec 833 272 1577
spec 7884 132 7885
spec 7858 117 7886
spec 7832 17 7887
spec 7793 1286 7888
spec 7769 5 7889
spec 7741 1 7890
mp 7731 7891 1577
mp 3280 7892 1577
mp 271 7893 1577
mp 7415 7730 7894
mp 7619 7676 7895
intro 7896
= 25 767
imp 7898 89
all 7899
imp 7900 89
imp 1578 89
imp 7902 2838
imp 126 7903
spec 215 5 1577
spec 7904 596 7905
spec 3740 596 3741
mp 3280 7907 1577
mp 7901 7906 7908
mp 7604 7909 1577
mp 1170 7897 7910
mp 1104 1577 7911
intro 7912
* 17 1239
s 7914
+ 7915 1
s 6
* 7917 132
s 7918
= 7916 7919
imp 7920 89
all 7921
imp 7922 89
* 1 7919
+ 7924 7914
= 272 7925
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 7923 7930
imp 7931 89
subst 4546 5 596 1577 4548
* 4715 132
s 7934
= 1242 7935
imp 7936 89
all 7937
imp 7938 89
* 1 7935
+ 7940 1240
= 272 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7939 7946
imp 7947 89
* 2052 117
s 7949
= 7 7950
imp 7951 89
all 7952
imp 7953 89
* 1 7950
+ 7955 5
= 132 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7954 7961
imp 7962 89
= 4086 7950
imp 7964 89
all 7965
imp 7966 89
+ 7955 596
= 132 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7967 7973
imp 7974 89
+ 2052 1
* 2536 132
s 7977
= 7976 7978
imp 7979 89
all 7980
imp 7981 89
* 1 7978
+ 7983 767
= 272 7984
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 7982 7989
imp 7990 89
= 7 7978
imp 7992 89
all 7993
imp 7994 89
+ 7983 5
= 272 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 7995 8001
imp 8002 89
= 596 1
imp 8003 8004
imp 7991 8005
* 2589 272
s 8007
= 174 8008
imp 8009 89
all 8010
imp 8011 89
* 1 8008
+ 8013 17
= 589 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8012 8019
imp 8020 89
= 7 8008
imp 8022 89
all 8023
imp 8024 89
+ 8013 5
= 589 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 8025 8031
imp 8032 89
imp 8033 109
imp 8021 8034
all 8035
= 174 7682
imp 8037 89
all 8038
imp 8039 89
+ 7687 17
= 596 8041
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 8040 8046
imp 8047 89
imp 7695 109
imp 8048 8049
all 8050
all 8051
= 767 539
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 537 8057
imp 8058 89
= 767 694
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 693 8064
imp 8065 89
imp 8066 109
imp 8059 8067
all 8068
all 8069
all 8070
spec 707 117 1577
spec 8071 17 8072
spec 8052 596 8073
spec 8036 589 8074
spec 8006 1 8075
* 2052 272
s 8077
= 4086 8078
imp 8079 89
all 8080
imp 8081 89
* 1 8078
+ 8083 596
= 589 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8082 8089
imp 8090 89
= 7976 2052
imp 8092 89
all 8093
imp 8094 89
+ 2536 1
= 8096 2536
imp 8097 89
all 8098
imp 8099 89
* 2536 589
s 8101
= 7 8102
imp 8103 89
all 8104
imp 8105 89
* 1 8102
+ 8107 5
= 596 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 8106 8113
imp 8114 89
imp 8115 8003
imp 8100 8116
spec 7665 596 1577
spec 8117 589 8118
spec 97 1286 1577
mp 8095 8119 8120
mp 8091 8121 1577
mp 7975 8076 8122
= 174 502
imp 8124 89
all 8125
imp 8126 89
* 1 502
+ 8128 17
= 272 8129
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
imp 8127 8134
imp 8135 89
subst 8136 5 596 1577 1577
mp 7963 8123 8137
subst 7948 589 1 8138 1577
subst 7932 596 5 7933 8139
mp 1104 1577 8140
intro 8141
mp 7604 7913 8142
intro 8143
dne 8144
intro 8145
intro 8146
gen 8147
gen 8148
mp 6394 1577 8149
mp 7390 8150 1577
intro 8151
mp 7393 7602 8152
intro 8153
mp 7396 7559 8154
intro 8155
mp 7557 7558 8156
intro 8157
intro 8158
mp 7419 1577 1577
intro 8160
intro 8161
mp 7421 1577 8162
intro 8163
dne 8164
mp 7419 8159 8165
intro 8166
mp 7390 1577 1577
intro 8168
intro 8169
mp 7421 1577 8170
intro 8171
dne 8172
mp 7390 8167 8173
intro 8174
mp 7422 8175 1577
mp 7523 1577 8176
intro 8177
gen 8178
mp 7424 1577 8179
intro 8180
dne 8181
mp 7493 1577 8182
intro 8183
gen 8184
mp 7427 7466 8185
intro 8186
dne 8187
intro 8188
mp 756 1577 1577
intro 8190
intro 8191
mp 855 1577 8192
intro 8193
dne 8194
mp 756 8189 8195
intro 8196
mp 853 1577 1577
intro 8198
intro 8199
mp 855 1577 8200
intro 8201
dne 8202
mp 853 8197 8203
intro 8204
mp 856 1577 1577
intro 8206
intro 8207
mp 858 1577 8208
intro 8209
dne 8210
mp 856 8205 8211
intro 8212
mp 858 1577 7051
intro 8214
dne 8215
mp 252 8213 8216
intro 8217
mp 859 8218 1577
mp 7402 1577 8219
intro 8220
gen 8221
mp 861 1577 8222
intro 8223
dne 8224
mp 7375 1577 8225
intro 8226
gen 8227
mp 864 1577 8228
intro 8229
dne 8230
intro 8231
gen 8232
gen 8233
gen 8234
mp 908 7348 8235
intro 8236
* 376 596
s 8238
= 7 8239
imp 8240 89
all 8241
imp 8242 89
* 1 8239
+ 8244 5
= 767 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8243 8250
imp 8251 89
imp 8252 89
all 8253
imp 809 89
all 8255
imp 8256 89
= 1239 264
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 262 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
all 8267
spec 413 589 1577
spec 8268 272 8269
spec 8257 5 8270
= 174 8239
imp 8272 89
all 8273
imp 8274 89
+ 8244 17
= 767 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8275 8281
imp 8282 89
* 638 767
s 8284
= 7 8285
imp 8286 89
all 8287
imp 8288 89
* 1 8285
+ 8290 5
= 800 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8289 8296
imp 8297 89
* 638 589
s 8299
= 174 8300
imp 8301 89
all 8302
imp 8303 89
* 1 8300
+ 8305 17
= 596 8306
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 8304 8311
imp 8312 89
= 7 8300
imp 8314 89
all 8315
imp 8316 89
+ 8305 5
= 596 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 8317 8323
imp 8324 89
imp 8325 109
imp 8313 8326
* 640 596
s 8328
= 174 8329
imp 8330 89
all 8331
imp 8332 89
* 1 8329
+ 8334 17
= 767 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 8333 8340
imp 8341 89
= 7 8329
imp 8343 89
all 8344
imp 8345 89
+ 8334 5
= 767 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8346 8352
imp 8353 89
imp 8354 109
imp 8342 8355
all 8356
* 376 767
s 8358
= 174 8359
imp 8360 89
all 8361
imp 8362 89
* 1 8359
+ 8364 17
= 800 8365
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
imp 8363 8370
imp 8371 89
= 7 8359
imp 8373 89
all 8374
imp 8375 89
+ 8364 5
= 800 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8376 8382
imp 8383 89
imp 8384 109
imp 8372 8385
all 8386
all 8387
= 1239 539
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 537 8393
imp 8394 89
= 1239 694
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 693 8400
imp 8401 89
imp 8402 109
imp 8395 8403
all 8404
all 8405
all 8406
spec 707 272 1577
spec 8407 132 8408
spec 8388 17 8409
spec 8357 1 8410
spec 8327 5 8411
= 742 132
imp 8413 89
all 8414
imp 8415 89
= 639 272
imp 8417 89
all 8418
imp 8419 89
imp 8298 8325
imp 8420 8421
imp 760 7762
all 8423
spec 8424 17 1577
spec 8422 1 8425
mp 8416 8426 1577
mp 8252 8427 1577
mp 6756 8412 8428
mp 6939 8429 1577
subst 8298 1 5 8430 1577
mp 8283 1577 8431
intro 8432
gen 8433
mp 8254 8271 8434
intro 8435
dne 8436
intro 8437
intro 8438
intro 8439
gen 8440
gen 8441
gen 8442
gen 8443
gen 8444
gen 8445
gen 8446
mp 834 8237 8447
intro 8448
imp 441 361
imp 322 8450
all 8451
+ 272 17
+ 8453 1
= 8454 5
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 8452 8459
imp 8460 89
imp 8461 89
imp 322 8462
imp 8463 89
imp 8464 89
all 8465
+ 589 117
+ 8467 1
= 8468 5
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 364 8473
imp 8474 89
imp 8475 89
imp 322 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
spec 374 118 1577
spec 8481 5 8482
imp 809 271
imp 1001 8484
all 8485
all 8486
imp 8487 89
imp 1071 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 776 727
imp 760 8497
all 8498
all 8499
imp 8500 89
all 8501
= 8 272
imp 8503 89
all 8504
imp 8505 89
imp 8506 361
imp 322 8507
all 8508
= 1583 5
imp 8510 89
all 8511
imp 8512 89
imp 809 727
imp 1001 8514
all 8515
all 8516
imp 8517 89
all 8518
imp 8519 89
imp 8513 8520
imp 8509 8521
imp 322 8522
imp 7761 727
imp 588 8524
all 8525
all 8526
imp 8527 89
all 8528
imp 8529 89
imp 4812 8530
imp 364 8531
imp 322 8532
all 8533
= 1590 598
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 595 8539
imp 8540 89
imp 8541 727
imp 588 8542
all 8543
all 8544
imp 8545 89
all 8546
imp 8547 89
imp 6806 8548
imp 364 8549
imp 322 8550
all 8551
all 8552
spec 740 132 1577
spec 8553 117 8554
spec 8534 17 8555
spec 8523 1 8556
mp 322 8557 1577
mp 8452 8558 1577
= 1334 8453
imp 8560 89
all 8561
imp 8562 89
= 1583 8467
imp 8564 89
all 8565
imp 8566 89
imp 8472 8513
imp 8567 8568
imp 113 4812
imp 2622 8570
all 8571
spec 130 132 1577
spec 8572 6062 8573
spec 8569 1 8574
= 6062 6062
spec 8561 5 1577
refl 6062
law 8578
mp 8576 8577 8579
intro 8580
mp 8563 8575 8581
mp 8458 8582 1577
mp 2767 8559 8583
= 4061 1175
imp 8585 89
all 8586
imp 8587 89
+ 1180 272
= 17 8589
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
imp 8588 8594
imp 8595 89
imp 7761 271
imp 1170 8597
all 8598
all 8599
imp 8600 89
imp 8596 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
s 3768
= 639 8610
imp 8611 89
all 8612
imp 8613 89
* 1 8610
+ 8615 132
= 5 8616
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 8614 8621
imp 8622 89
= 132 7408
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 7406 8628
imp 8629 89
= 117 7408
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
imp 7406 8635
imp 8636 89
imp 8630 8637
imp 1001 8638
all 8639
all 8640
imp 8641 89
imp 8623 8642
imp 8643 89
imp 8644 89
all 8645
imp 8506 493
imp 322 8647
all 8648
= 8 589
imp 8650 89
all 8651
imp 8652 89
imp 8653 574
imp 322 8654
all 8655
* 866 132
s 8657
= 174 8658
imp 8659 89
all 8660
imp 8661 89
* 1 8658
+ 8663 17
= 5 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
imp 8662 8669
imp 8670 89
= 272 598
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
imp 595 8676
imp 8677 89
imp 8678 612
imp 1170 8679
all 8680
all 8681
imp 8682 89
imp 8671 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 357 8688
imp 8656 8689
imp 570 8690
imp 357 445
imp 322 8692
all 8693
= 5 6932
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
imp 6931 8699
imp 8700 89
= 589 769
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 766 8706
imp 8707 89
= 117 769
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
imp 766 8713
imp 8714 89
imp 8708 8715
imp 588 8716
all 8717
all 8718
imp 8719 89
imp 8701 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 441 8725
imp 8694 8726
imp 437 8727
all 8728
spec 628 1 1577
spec 627 5 8730
spec 8729 117 8731
spec 8691 17 8732
mp 318 8733 1577
mp 8649 8734 1577
= 8468 17
imp 8736 89
all 8737
imp 8738 89
= 118 8467
imp 8740 89
all 8741
imp 8742 89
+ 596 132
= 133 8744
imp 8745 89
all 8746
imp 8747 89
+ 8744 1
= 8749 5
imp 8750 89
all 8751
imp 8752 89
imp 8753 712
imp 8748 8754
= 1334 17
imp 8756 89
all 8757
imp 8758 89
imp 113 2767
imp 8759 8760
all 8761
spec 130 17 1577
spec 8762 8453 8763
spec 8755 5 8764
+ 17 272
= 8766 8453
spec 8741 272 1577
spec 6014 272 6015
mp 8767 8768 8769
intro 8770
mp 8743 8765 8771
mp 8739 8772 1577
mp 122 8735 8773
= 4072 1288
imp 8775 89
all 8776
imp 8777 89
+ 1293 589
= 17 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 8778 8784
imp 8785 89
imp 7784 271
imp 1282 8787
all 8788
all 8789
imp 8790 89
imp 8786 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
spec 8797 1 1577
imp 809 8637
imp 1001 8801
all 8802
all 8803
imp 8804 89
imp 8623 8805
imp 8806 89
spec 8604 17 1577
mp 8623 1577 1577
= 272 7688
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
imp 7686 8814
imp 8815 89
= 132 7688
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
imp 7686 8821
imp 8822 89
imp 8816 8823
imp 6802 8824
= 272 769
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 766 8830
imp 8831 89
imp 8708 8832
imp 1282 8833
all 8834
spec 8835 5 1577
spec 8825 1 8836
mp 1001 8837 1577
* 376 800
s 8839
= 7 8840
imp 8841 89
all 8842
imp 8843 89
* 1 8840
+ 8845 5
= 1239 8846
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
imp 8844 8851
imp 8852 89
imp 8853 8816
imp 6802 8854
imp 7784 8708
imp 1282 8856
all 8857
spec 8858 5 1577
spec 8855 1 8859
mp 1001 8860 1577
mp 809 8861 1577
mp 8630 8838 8862
intro 8863
intro 8864
gen 8865
gen 8866
mp 8804 8809 8867
intro 8868
mp 8807 8808 8869
intro 8870
mp 8606 8800 8871
intro 8872
intro 8873
mp 8641 1577 1577
intro 8875
intro 8876
mp 8643 1577 8877
intro 8878
dne 8879
mp 8641 8874 8880
intro 8881
intro 8809
intro 8883
mp 8643 1577 8884
intro 8885
dne 8886
mp 8623 8882 8887
intro 8888
mp 8644 8889 1577
mp 8799 1577 8890
intro 8891
gen 8892
mp 8646 8774 8893
intro 8894
dne 8895
mp 8609 1577 8896
intro 8897
gen 8898
mp 8502 8584 8899
intro 8900
dne 8901
intro 8902
mp 8458 1577 1577
intro 8904
intro 8905
mp 8460 1577 8906
intro 8907
dne 8908
mp 8458 8903 8909
intro 8910
mp 8452 1577 1577
intro 8912
intro 8913
mp 8460 1577 8914
intro 8915
dne 8916
mp 8452 8911 8917
intro 8918
mp 8461 1577 1577
intro 8920
intro 8921
mp 8463 1577 8922
intro 8923
dne 8924
mp 8461 8919 8925
intro 8926
mp 322 1577 1577
intro 8928
intro 8929
mp 8463 1577 8930
intro 8931
dne 8932
mp 322 8927 8933
intro 8934
mp 8464 8935 1577
mp 8496 1577 8936
intro 8937
gen 8938
mp 8466 8483 8939
intro 8940
dne 8941
gen 8942
gen 8943
gen 8944
gen 8945
mp 793 8449 8946
intro 8947
= 174 132
imp 8949 89
all 8950
imp 8951 89
imp 776 8637
imp 8952 8953
all 8954
all 8955
imp 8956 89
all 8957
imp 8958 89
imp 357 8959
all 8960
= 25 17
imp 8962 89
all 8963
imp 8964 89
spec 8960 5 1577
spec 97 5 1577
mp 8965 8966 8967
intro 8968
= 174 638
imp 8970 89
all 8971
imp 8972 89
imp 8973 8953
all 8974
all 8975
imp 8976 89
all 8977
imp 8978 89
imp 500 8979
imp 8960 8980
all 8981
= 2 17
imp 8983 89
all 8984
imp 8985 89
imp 256 728
all 8987
all 8988
imp 8989 89
all 8990
imp 8991 89
imp 8986 8992
ind 8960
= 0 264
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 262 8999
imp 9000 89
imp 7415 9001
imp 256 9002
all 9003
all 9004
spec 8990 0 1577
= 174 17
imp 9007 89
all 9008
imp 9009 89
spec 186 5 1577
= 742 0
imp 9012 89
all 9013
imp 9014 89
imp 102 2838
imp 9015 9016
spec 6819 0 6820
spec 9017 5 9018
mp 256 9019 1577
spec 102 5 1577
mp 8986 9020 9021
mp 9010 9011 9022
intro 9023
dne 9024
intro 9025
intro 9026
gen 9027
gen 9028
mp 9005 9006 9029
intro 9030
intro 9031
mp 8993 8994 9032
mp 357 1577 1577
= 174 640
imp 9035 89
all 9036
imp 9037 89
imp 809 612
imp 9038 9039
all 9040
all 9041
imp 9042 89
all 9043
imp 9044 89
imp 7695 89
all 9046
imp 776 89
all 9048
imp 9049 89
= 800 264
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 262 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
all 9060
spec 413 272 1577
spec 9061 132 9062
spec 9050 5 9063
imp 7761 8715
imp 870 9065
all 9066
all 9067
imp 9068 89
all 9069
imp 9070 89
* 638 272
s 9072
= 174 9073
imp 9074 89
all 9075
imp 9076 89
* 1 9073
+ 9078 17
= 5 9079
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 9077 9084
imp 9085 89
imp 8832 8715
imp 760 9087
all 9088
all 9089
imp 9090 89
imp 9086 9091
imp 9092 89
imp 9093 89
all 9094
= 309 272
imp 9096 89
all 9097
imp 9098 89
imp 8506 1568
imp 322 9100
all 9101
* 640 589
s 9103
= 174 9104
imp 9105 89
all 9106
imp 9107 89
* 1 9104
+ 9109 17
= 5 9110
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
imp 9108 9115
imp 9116 89
= 589 802
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
imp 799 9122
imp 9123 89
= 117 802
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
imp 799 9129
imp 9130 89
imp 9124 9131
imp 1001 9132
all 9133
all 9134
imp 9135 89
imp 9117 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 8506 9141
imp 9102 9142
imp 9099 9143
= 309 589
imp 9145 89
all 9146
imp 9147 89
imp 357 1978
imp 322 9149
all 9150
= 5 8276
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 8275 9156
imp 9157 89
= 596 7754
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 7752 9163
imp 9164 89
= 117 7754
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 7752 9170
imp 9171 89
imp 9165 9172
imp 588 9173
all 9174
all 9175
imp 9176 89
imp 9158 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 8653 9182
imp 9151 9183
imp 9148 9184
all 9185
= 767 598
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 595 9191
imp 9192 89
imp 9193 612
imp 588 9194
all 9195
all 9196
imp 9197 89
imp 584 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 357 9203
imp 577 9204
imp 570 9205
all 9206
all 9207
spec 628 5 1577
spec 9208 117 9209
spec 9186 17 9210
spec 9144 1 9211
mp 437 9212 1577
= 8 596
imp 9214 89
all 9215
imp 9216 89
imp 9217 1568
imp 322 9218
spec 9219 1 1577
mp 322 9220 1577
= 133 589
imp 9222 89
all 9223
imp 9224 89
= 25 272
imp 9226 89
all 9227
imp 9228 89
imp 2767 113
imp 9229 9230
spec 130 1 1577
spec 129 117 9232
spec 9231 272 9233
mp 441 9234 1577
mp 9225 9235 1577
mp 8653 9221 9236
intro 9237
intro 9238
gen 9239
mp 448 9213 9240
= 1715 132
imp 9242 89
all 9243
imp 9244 89
imp 6806 113
imp 7901 9246
spec 129 589 9232
spec 9247 117 9248
* 638 596
s 9250
= 7 9251
imp 9252 89
all 9253
imp 9254 89
* 1 9251
+ 9256 5
= 767 9257
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 9255 9262
imp 9263 89
= 8 767
imp 9265 89
all 9266
imp 9267 89
imp 9264 9268
= 8 800
imp 9270 89
all 9271
imp 9272 89
imp 809 9273
all 9274
= 8 1239
imp 9276 89
all 9277
imp 9278 89
imp 8264 9279
all 9280
all 9281
spec 633 589 1577
spec 9282 272 9283
spec 9275 17 9284
spec 9269 1 9285
mp 7695 9286 1577
mp 9217 9249 9287
mp 9245 9288 1577
mp 441 9241 9289
imp 7784 9131
imp 3344 9291
all 9292
all 9293
imp 9294 89
all 9295
imp 9296 89
spec 9295 1 1577
= 5 272
imp 9299 89
= 742 596
imp 9301 89
all 9302
imp 9303 89
= 589 8377
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 8376 9309
imp 9310 89
= 132 8377
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 8376 9316
imp 9317 89
imp 9311 9318
imp 9304 9319
= 272 7754
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
imp 7752 9325
imp 9326 89
imp 9165 9327
imp 1170 9328
all 9329
spec 9330 5 1577
spec 9320 1 9331
mp 760 9332 1577
* 376 1239
s 9334
= 7 9335
imp 9336 89
all 9337
imp 9338 89
* 1 9335
+ 9340 5
= 1590 9341
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
imp 9339 9346
imp 9347 89
imp 9348 9311
imp 9304 9349
imp 7808 9165
imp 1170 9351
all 9352
spec 9353 5 1577
spec 9350 1 9354
mp 760 9355 1577
mp 7761 9356 1577
mp 8832 9333 9357
intro 9358
= 25 589
imp 9360 89
all 9361
imp 9362 89
spec 7904 272 7905
spec 3740 272 3741
mp 870 9365 1577
mp 9363 9364 9366
mp 9300 9367 1577
mp 760 9359 9368
mp 8715 1577 9369
intro 9370
* 6 767
s 9372
= 174 9373
imp 9374 89
all 9375
imp 9376 89
* 1 9373
+ 9378 17
= 132 9379
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 9377 9384
imp 9385 89
subst 4546 5 272 1577 4548
* 866 800
s 9388
= 7 9389
imp 9390 89
all 9391
imp 9392 89
* 1 9389
+ 9394 5
= 1239 9395
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 9393 9400
imp 9401 89
* 1286 767
s 9403
= 7 9404
imp 9405 89
all 9406
imp 9407 89
* 1 9404
+ 9409 5
= 132 9410
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 9408 9415
imp 9416 89
= 639 9389
imp 9418 89
all 9419
imp 9420 89
+ 9394 132
= 1239 9422
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 9421 9427
imp 9428 89
* 1286 1239
s 9430
= 4061 9431
imp 9432 89
all 9433
imp 9434 89
* 1 9431
+ 9436 272
= 1590 9437
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
imp 9435 9442
imp 9443 89
= 7 9431
imp 9445 89
all 9446
imp 9447 89
+ 9436 5
= 1590 9449
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
imp 9448 9454
imp 9455 89
imp 9456 6491
imp 9444 9457
* 2052 1590
s 9459
= 174 9460
imp 9461 89
all 9462
imp 9463 89
* 1 9460
+ 9465 17
= 1722 9466
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9464 9471
imp 9472 89
= 7 9460
imp 9474 89
all 9475
imp 9476 89
+ 9465 5
= 1722 9478
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
imp 9477 9483
imp 9484 89
imp 9485 109
imp 9473 9486
all 9487
* 376 1722
s 9489
= 174 9490
imp 9491 89
all 9492
imp 9493 89
* 1 9490
+ 9495 17
= 1798 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 9494 9501
imp 9502 89
= 7 9490
imp 9504 89
all 9505
imp 9506 89
+ 9495 5
= 1798 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9507 9513
imp 9514 89
imp 9515 109
imp 9503 9516
all 9517
all 9518
= 1875 539
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 537 9524
imp 9525 89
= 1875 694
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 693 9531
imp 9532 89
imp 9533 109
imp 9526 9534
all 9535
all 9536
all 9537
spec 707 800 1577
spec 9538 767 9539
spec 9519 272 9540
spec 9488 117 9541
spec 9458 1 9542
mp 9429 9543 1577
mp 9402 9544 1577
subst 9417 117 1 9545 1577
intro 9546
* 6 1239
s 9548
= 174 9549
imp 9550 89
all 9551
imp 9552 89
* 1 9549
+ 9554 17
= 1590 9555
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 9553 9560
imp 9561 89
refl 272
law 9563
subst 1979 272 5 9387 9564
subst 9562 5 272 9565 1577
mp 9402 9547 9566
subst 9386 272 5 9387 9567
mp 8715 1577 9568
intro 9569
mp 9300 9371 9570
intro 9571
dne 9572
intro 9573
intro 9574
gen 9575
gen 9576
mp 9068 9298 9577
intro 9578
intro 9579
mp 9090 1577 1577
intro 9581
intro 9582
mp 9092 1577 9583
intro 9584
dne 9585
mp 9090 9580 9586
intro 9587
mp 9086 1577 1577
intro 9589
intro 9590
mp 9092 1577 9591
intro 9592
dne 9593
mp 9086 9588 9594
intro 9595
mp 9093 9596 1577
mp 9297 1577 9597
intro 9598
gen 9599
mp 9095 9290 9600
intro 9601
dne 9602
mp 9071 1577 9603
intro 9604
gen 9605
mp 9047 9064 9606
intro 9607
dne 9608
mp 9045 1577 9609
intro 9610
gen 9611
mp 8958 9034 9612
intro 9613
dne 9614
intro 9615
= 25 173
imp 9617 89
all 9618
imp 9619 89
imp 191 113
imp 9620 9621
spec 129 198 9232
spec 9622 17 9623
spec 107 1 1577
mp 107 9624 9625
mp 500 9626 1577
mp 357 9616 9627
intro 9628
intro 9629
gen 9630
mp 8982 9033 9631
mp 8961 8969 9632
intro 9633
intro 9634
intro 9635
gen 9636
gen 9637
gen 9638
gen 9639
mp 741 8948 9640
intro 9641
+ 547 5
= 9643 272
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 693 9648
imp 9649 89
+ 547 17
= 9651 272
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 537 9656
imp 9657 89
= 742 9073
imp 9659 89
all 9660
imp 9661 89
* 9073 1
+ 9663 117
= 9664 589
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
imp 9662 9669
imp 9670 89
= 7 9073
imp 9672 89
all 9673
imp 9674 89
+ 9663 5
= 9676 589
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
imp 9675 9681
imp 9682 89
imp 9683 1578
imp 9671 9684
* 9104 1
+ 9686 17
= 9687 596
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
imp 9108 9692
imp 9693 89
= 7 9104
imp 9695 89
all 9696
imp 9697 89
+ 9686 5
= 9699 596
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 9698 9704
imp 9705 89
imp 9706 109
imp 9694 9707
all 9708
= 664 767
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 663 9714
imp 9715 89
= 382 767
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 380 9721
imp 9722 89
imp 9723 109
imp 9716 9724
all 9725
all 9726
spec 683 132 1577
spec 9727 257 9728
spec 9709 5 9729
spec 9685 1 9730
+ 9078 5
= 589 9732
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
imp 9675 9737
imp 9738 89
imp 9739 9683
* 591 1
+ 9741 5
= 9742 596
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 595 9747
imp 9748 89
imp 605 9749
all 9750
= 767 264
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
imp 262 9756
imp 9757 89
= 396 767
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 262 9763
imp 9764 89
imp 9758 9765
all 9766
all 9767
spec 688 132 1577
spec 9768 117 9769
spec 9751 17 9770
spec 9740 5 9771
mp 546 9772 1577
mp 9658 9731 9773
spec 9740 1 9771
mp 701 9775 1577
mp 9650 9774 9776
intro 9777
intro 9778
gen 9779
gen 9780
gen 9781
gen 9782
gen 9783
mp 708 9642 9784
intro 9785
mp 262 1577 1577
intro 9787
intro 9788
mp 270 1577 9789
intro 9790
dne 9791
mp 262 1577 9792
mp 268 1577 1577
intro 9794
intro 9795
mp 270 1577 9796
intro 9797
dne 9798
spec 9653 1 1577
* 505 5
+ 9801 17
= 9802 1
refl 132
law 9804
subst 1569 132 264 1577 9805
= 9802 42
= 547 538
spec 66 258 1577
spec 9808 1 9809
refl 396
law 9811
subst 9807 395 263 9810 9812
subst 9803 264 132 9806 9813
mp 397 9800 9814
intro 9815
mp 9655 1577 9816
intro 9817
gen 9818
mp 267 9799 9819
intro 9820
dne 9821
mp 400 9793 9822
intro 9823
intro 9824
gen 9825
gen 9826
gen 9827
gen 9828
mp 689 9786 9829
intro 9830
imp 650 89
all 9832
+ 645 17
= 646 9834
= 4020 6013
= 132 117
imp 9836 9837
= 5992 13
= 272 5
imp 9839 9840
all 9841
spec 46 117 1577
spec 9842 17 9843
spec 9838 645 9844
+ 6615 132
= 9846 1
= 589 1
* 640 1
+ 9849 117
+ 6615 117
= 9850 9851
imp 357 1578
imp 126 9853
spec 219 5 1577
spec 9854 1 9855
= 742 640
imp 9857 89
all 9858
imp 9859 89
= 639 866
imp 9861 89
all 9862
imp 9863 89
+ 1021 117
= 9865 589
+ 9849 132
= 9867 589
imp 9868 209
imp 9866 9869
imp 9864 9870
= 4061 1286
imp 9872 89
all 9873
imp 9874 89
+ 1174 132
= 9876 596
* 866 1
+ 9878 272
= 9879 596
imp 9880 209
imp 9877 9881
imp 9875 9882
all 9883
= 4072 2052
imp 9885 89
all 9886
imp 9887 89
+ 1287 272
= 9889 767
* 1286 1
+ 9891 17
= 9892 767
imp 9893 209
imp 9890 9894
imp 9888 9895
all 9896
all 9897
= 639 2536
imp 9899 89
all 9900
imp 9901 89
+ 2053 117
= 9903 800
* 2052 1
+ 9905 17
= 9906 800
imp 9907 209
imp 9904 9908
imp 9902 9909
all 9910
all 9911
all 9912
= 646 1239
= 649 1239
imp 9915 209
imp 9914 9916
imp 644 9917
all 9918
all 9919
all 9920
all 9921
spec 658 272 1577
spec 9922 132 9923
spec 9913 17 9924
spec 9898 117 9925
spec 9884 1 9926
spec 9871 5 9927
mp 9860 9928 1577
mp 650 9929 1577
mp 647 9930 1577
mp 113 9856 9931
= 4061 866
imp 9933 89
all 9934
imp 9935 89
= 9846 589
= 9850 589
imp 9938 357
imp 9937 9939
imp 9936 9940
= 4072 1286
imp 9942 89
all 9943
imp 9944 89
+ 1174 272
= 9946 596
+ 9878 132
= 9948 596
imp 9949 209
imp 9947 9950
imp 9945 9951
all 9952
= 4086 2052
imp 9954 89
all 9955
imp 9956 89
+ 1287 589
= 9958 767
imp 9959 9894
imp 9957 9960
all 9961
all 9962
spec 9913 117 9924
spec 9963 17 9964
spec 9953 5 9965
spec 9941 1 9966
mp 644 9967 1577
mp 647 9968 1577
mp 650 9969 1577
mp 209 9932 9970
subst 4546 5 1 9971 4548
subst 1582 1 5 9972 1664
refl 9834
law 9974
subst 9852 5 1 9973 9975
= 1 9865
refl 649
law 9978
subst 9977 649 272 1577 9979
subst 9848 649 9834 9976 9980
subst 9847 272 9834 9981 1577
mp 9835 9845 9982
mp 6490 1577 9983
intro 9984
gen 9985
mp 9833 1577 9986
intro 9987
dne 9988
mp 37 1577 9989
intro 9990
gen 9991
mp 667 1577 9992
intro 9993
dne 9994
intro 9995
mp 675 1577 1577
intro 9997
intro 9998
mp 677 1577 9999
intro 10000
dne 10001
mp 675 9996 10002
intro 10003
mp 380 1577 1577
intro 10005
intro 10006
mp 677 1577 10007
intro 10008
dne 10009
mp 380 10004 10010
intro 10011
mp 678 10012 1577
intro 10013
mp 668 1577 1577
intro 10015
intro 10016
mp 670 1577 10017
intro 10018
dne 10019
mp 668 10014 10020
intro 10021
mp 663 1577 1577
intro 10023
intro 10024
mp 670 1577 10025
intro 10026
dne 10027
mp 663 10022 10028
intro 10029
mp 671 10030 1577
intro 10031
intro 10032
gen 10033
gen 10034
gen 10035
gen 10036
mp 684 9831 10037
intro 10038
s 9846
+ 10040 1
= 10041 9846
imp 10042 89
all 10043
imp 10044 89
spec 186 646 1577
+ 9865 1
= 10047 9846
imp 10048 89
all 10049
imp 10050 89
= 10041 9865
imp 10052 89
all 10053
imp 10054 89
+ 6977 272
s 10056
+ 10057 1
+ 4077 132
= 10058 10059
imp 10060 89
all 10061
imp 10062 89
+ 10059 1
= 10064 5
imp 10065 89
all 10066
imp 10067 89
= 10058 5
imp 10069 89
all 10070
imp 10071 89
imp 10068 10072
imp 10063 10073
* 1286 132
+ 10075 589
s 10076
+ 10077 1
= 10078 17
imp 10079 89
all 10080
imp 10081 89
= 10078 5
imp 10083 89
all 10084
imp 10085 89
imp 113 10086
imp 10082 10087
all 10088
s 646
spec 130 10090 1577
spec 10089 649 10091
spec 10074 646 10092
+ 6615 640
+ 10094 1
= 10095 9865
imp 10096 89
all 10097
imp 10098 89
= 10041 10094
imp 10100 89
all 10101
imp 10102 89
+ 6977 866
= 10058 10104
imp 10105 89
all 10106
imp 10107 89
+ 10104 1
= 10109 5
imp 10110 89
all 10111
imp 10112 89
imp 10113 10072
imp 10108 10114
+ 645 638
spec 10089 10116 10091
spec 10115 649 10117
+ 6615 638
+ 10119 1
= 10120 10094
imp 10121 89
all 10122
imp 10123 89
= 10041 10119
imp 10125 89
all 10126
imp 10127 89
+ 6977 640
= 10058 10129
imp 10130 89
all 10131
imp 10132 89
+ 10129 1
= 10134 5
imp 10135 89
all 10136
imp 10137 89
imp 10138 10072
imp 10133 10139
+ 645 376
spec 10089 10141 10091
spec 10140 10116 10142
= 10090 10141
= 10040 1
imp 10145 10072
spec 115 10090 1577
spec 10146 10141 10147
= 1 10119
addS 645 117
law 10150
refl 10141
law 10152
subst 10149 10141 10090 10151 10153
mp 10144 10148 10154
mp 10128 10143 10155
+ 6615 1
= 10157 6615
imp 10158 89
all 10159
imp 10160 89
+ 6977 1
= 10162 6977
imp 10163 89
all 10164
imp 10165 89
= 4061 5
imp 10167 89
all 10168
imp 10169 89
+ 6977 5
= 10134 10171
imp 10172 89
all 10173
imp 10174 89
imp 10170 10175
imp 10166 10176
+ 10075 1
= 10178 10075
imp 10179 89
all 10180
imp 10181 89
+ 10075 17
+ 10183 1
+ 10075 5
= 10184 10185
imp 10186 89
all 10187
imp 10188 89
imp 113 10189
imp 10182 10190
all 10191
+ 8077 1
= 10193 117
imp 10194 89
all 10195
imp 10196 89
+ 8077 17
+ 10198 1
= 10199 140
imp 10200 89
all 10201
imp 10202 89
imp 113 10203
imp 10197 10204
all 10205
all 10206
spec 149 645 1577
spec 10207 645 10208
spec 10192 376 10209
spec 10177 638 10210
spec 97 645 1577
mp 10161 10211 10212
mp 644 10213 1577
mp 10124 10156 10214
mp 10103 10118 10215
+ 1021 1
= 10217 9865
imp 10218 89
all 10219
imp 10220 89
= 10095 1021
imp 10222 89
all 10223
imp 10224 89
= 10109 4077
imp 10226 89
all 10227
imp 10228 89
= 4078 5
imp 10230 89
all 10231
imp 10232 89
imp 10233 10113
imp 10229 10234
+ 10075 1286
+ 10236 1
= 10237 17
imp 10238 89
all 10239
imp 10240 89
= 10237 5
imp 10242 89
all 10243
imp 10244 89
imp 113 10245
imp 10241 10246
all 10247
spec 130 10116 1577
spec 10248 648 10249
spec 10235 649 10250
* 640 173
+ 10252 1
= 10253 1021
imp 10254 89
all 10255
imp 10256 89
= 10095 10252
imp 10258 89
all 10259
imp 10260 89
* 866 376
= 10109 10262
imp 10263 89
all 10264
imp 10265 89
+ 10262 1
= 10267 5
imp 10268 89
all 10269
imp 10270 89
imp 10271 10113
imp 10266 10272
* 638 6
spec 10248 10274 10249
spec 10273 648 10275
= 10116 10274
= 10094 1
imp 10278 10113
spec 115 10116 1577
spec 10279 10274 10280
= 1 10252
mulS 638 5
law 10283
refl 10274
law 10285
subst 10282 10274 10116 10284 10286
mp 10277 10281 10287
mp 10261 10276 10288
= 10267 1174
imp 10290 89
all 10291
imp 10292 89
imp 2838 10293
imp 6976 10294
= 4086 1286
imp 10296 89
all 10297
imp 10298 89
= 4092 1287
imp 10300 89
all 10301
imp 10302 89
imp 113 10303
imp 10299 10304
all 10305
= 7976 117
imp 10307 89
all 10308
imp 10309 89
* 2052 17
+ 10311 1
= 10312 153
imp 10313 89
all 10314
imp 10315 89
imp 113 10316
imp 10310 10317
all 10318
all 10319
spec 162 638 1577
spec 10320 638 10321
spec 10306 6 10322
spec 10295 1 10323
mp 6972 10324 7010
mp 191 10325 1577
mp 10257 10289 10326
mp 10225 10251 10327
= 649 649
spec 10219 17 1577
mp 10329 10330 9979
intro 10331
mp 10221 10328 10332
mp 10099 10216 10333
mp 10055 10093 10334
= 649 646
= 9865 1
imp 10337 10068
spec 115 649 1577
spec 10338 646 10339
= 1 9846
refl 646
law 10342
subst 10341 646 272 1577 10343
subst 10337 272 646 10344 1577
mp 10336 10340 10345
mp 10051 10335 10346
mp 10045 10046 10347
intro 10348
imp 209 89
spec 636 1 1577
spec 635 5 10351
mp 10350 10352 1577
mp 191 10349 10353
intro 10354
dne 10355
intro 10356
intro 10357
intro 10358
gen 10359
gen 10360
gen 10361
gen 10362
gen 10363
gen 10364
mp 659 10039 10365
intro 10366
imp 1582 89
spec 215 1 1577
spec 214 5 10369
imp 365 357
spec 211 5 1577
spec 10371 1 10372
mp 205 10373 1577
mp 209 10370 10374
subst 1582 1 5 1577 1664
mp 109 1581 10376
mp 113 1577 10377
intro 10378
mp 10368 10375 10379
intro 10380
gen 10381
gen 10382
mp 637 10367 10383
intro 10384
+ 5 263
= 10386 132
spec 9227 263 1577
* 5 505
+ 17 10389
= 10390 1
= 25 42
spec 15 5 1577
spec 10392 263 10393
subst 10391 264 132 9806 10394
mp 10387 10388 10395
intro 10396
mp 9229 1577 10397
intro 10398
gen 10399
mp 267 9799 10400
intro 10401
dne 10402
intro 10403
gen 10404
gen 10405
gen 10406
gen 10407
mp 634 10385 10408
intro 10409
* 6 272
s 10411
* 10412 1
* 9073 17
s 10414
= 10413 10415
imp 10416 89
all 10417
imp 10418 89
imp 3728 10419
all 10420
imp 10421 89
all 10422
imp 209 445
imp 322 10424
all 10425
* 6 589
s 10427
* 10428 1
* 7682 17
s 10430
= 10429 10431
imp 10432 89
all 10433
imp 10434 89
imp 500 10435
all 10436
imp 10437 89
all 10438
imp 10439 89
imp 10426 10440
imp 437 10441
spec 519 17 1577
spec 10442 5 10443
mp 570 10444 1577
mp 577 10445 1577
+ 9078 117
= 5 10447
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 9662 10452
imp 10453 89
imp 776 8715
imp 760 10455
all 10456
all 10457
imp 10458 89
imp 10454 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
s 9801
* 504 272
+ 10466 17
* 10465 10467
+ 272 10468
= 10469 539
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 537 10474
imp 10475 89
* 9104 117
s 10477
* 9103 596
+ 10479 132
* 10478 10480
+ 596 10481
= 10482 598
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 595 10487
imp 10488 89
imp 605 10489
imp 588 10490
all 10491
all 10492
imp 10493 89
imp 10476 10494
imp 10495 89
s 395
* 257 132
+ 10498 5
* 10497 10499
+ 132 10500
spec 10462 10501 1577
= 25 504
imp 10503 89
all 10504
imp 10505 89
imp 126 3739
spec 180 5 1577
spec 10507 257 10508
= 133 504
imp 10510 89
all 10511
imp 10512 89
= 25 132
imp 10514 89
all 10515
imp 10516 89
= 118 272
imp 10518 89
all 10519
imp 10520 89
imp 2767 126
imp 10521 10522
imp 113 712
imp 1319 10524
all 10525
spec 130 5 1577
spec 10526 117 10527
spec 10523 257 10528
mp 10517 10529 1577
+ 7580 1
= 10531 504
imp 10532 89
all 10533
imp 10534 89
= 133 7580
imp 10536 89
all 10537
imp 10538 89
* 51 272
= 1334 10540
imp 10541 89
all 10542
imp 10543 89
+ 10540 1
= 10545 5
imp 10546 89
all 10547
imp 10548 89
imp 10549 2767
imp 10544 10550
imp 113 8513
imp 2569 10552
all 10553
spec 130 117 1577
spec 10554 3077 10555
spec 10551 257 10556
= 117 3077
imp 6491 2767
spec 115 117 1577
spec 10559 3077 10560
= 1 7580
spec 56 117 1577
refl 3077
law 10564
subst 10562 3077 117 10563 10565
mp 10558 10561 10566
mp 10539 10557 10567
= 133 132
imp 10569 89
all 10570
imp 10571 89
= 309 376
imp 10573 89
all 10574
imp 10575 89
= 309 638
imp 10577 89
all 10578
imp 10579 89
= 10545 645
imp 10581 89
all 10582
imp 10583 89
imp 2767 10584
imp 10580 10585
= 309 640
imp 10587 89
all 10588
imp 10589 89
+ 2999 1
= 10591 1021
imp 10592 89
all 10593
imp 10594 89
imp 113 10595
imp 10590 10596
all 10597
= 10591 153
imp 10599 89
all 10600
imp 10601 89
imp 113 10602
imp 570 10603
all 10604
all 10605
spec 162 51 1577
spec 10606 173 10607
spec 10598 117 10608
spec 10586 117 10609
spec 313 17 1577
mp 10576 10610 10611
spec 97 117 1577
mp 10572 10612 10613
mp 10535 10568 10614
mp 10513 10530 10615
mp 10506 10509 10616
mp 537 1577 10617
* 1 10499
+ 10619 132
* 10620 258
+ 10621 5
= 10501 10622
spec 10471 10620 1577
s 547
* 10625 10467
+ 272 10626
* 1 10467
+ 10628 272
* 10629 505
+ 10630 17
= 10627 10631
s 9663
* 9072 589
+ 10634 5
* 10633 10635
+ 589 10636
* 1 10635
+ 10638 589
* 10639 9073
+ 10640 5
= 10637 10641
all 10642
s 9686
* 9103 17
+ 10645 5
* 10644 10646
+ 17 10647
* 1 10646
+ 10649 17
* 10650 9104
+ 10651 5
= 10648 10652
all 10653
all 10654
spec 532 257 1577
spec 10655 132 10656
spec 10643 5 10657
spec 10632 1 10658
mp 10623 10624 10659
intro 10660
mp 10473 10618 10661
intro 10662
mp 10476 1577 10663
= 9741 10481
imp 10665 89
all 10666
imp 10667 89
* 8239 1
= 10669 5
imp 10670 89
all 10671
imp 10672 89
+ 767 5
= 10674 8276
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 8275 10679
imp 10680 89
imp 10673 10681
imp 8283 10682
+ 10634 117
* 10415 10684
= 174 8285
imp 10686 89
all 10687
imp 10688 89
+ 8290 17
= 800 10690
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10689 10695
imp 10696 89
* 8285 1
= 10698 5
imp 10699 89
all 10700
imp 10701 89
+ 800 5
= 10703 10690
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 10689 10708
imp 10709 89
imp 10702 10710
imp 10697 10711
all 10712
= 174 8840
imp 10714 89
all 10715
imp 10716 89
+ 8845 17
= 1239 10718
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
imp 10717 10723
imp 10724 89
* 8840 1
= 10726 5
imp 10727 89
all 10728
imp 10729 89
+ 1239 5
= 10731 10718
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
imp 10717 10736
imp 10737 89
imp 10730 10738
imp 10725 10739
all 10740
all 10741
= 1590 539
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
imp 537 10747
imp 10748 89
+ 1590 5
= 10750 539
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
imp 537 10755
imp 10756 89
imp 551 10757
imp 10749 10758
all 10759
all 10760
all 10761
spec 565 589 1577
spec 10762 272 10763
spec 10742 5 10764
spec 10713 1 10765
spec 10683 10685 10766
mp 605 10767 1577
= 9741 10478
imp 10769 89
all 10770
imp 10771 89
* 866 596
s 10773
* 10774 132
s 10775
= 10669 10776
imp 10777 89
all 10778
imp 10779 89
* 10776 5
= 10669 10781
imp 10782 89
all 10783
imp 10784 89
imp 10780 10785
= 10698 17
imp 10787 89
all 10788
imp 10789 89
= 10698 69
imp 10791 89
all 10792
imp 10793 89
imp 10790 10794
all 10795
spec 342 10412 1577
spec 10796 10415 10797
spec 10786 10684 10798
= 7 589
imp 10800 89
all 10801
imp 10802 89
* 6 596
s 10804
* 10805 1
= 10806 10776
imp 10807 89
all 10808
imp 10809 89
imp 10803 10810
spec 10811 5 1577
mp 588 10812 1577
mp 10772 10799 10813
mp 10668 10768 10814
intro 10815
intro 10816
gen 10817
gen 10818
mp 10493 10664 10819
intro 10820
mp 10496 10502 10821
intro 10822
mp 10464 1577 10823
intro 10824
gen 10825
mp 10423 10446 10826
intro 10827
dne 10828
intro 10829
intro 10830
intro 10831
gen 10832
gen 10833
gen 10834
gen 10835
mp 629 10410 10836
intro 10837
mp 537 1577 1577
intro 10839
intro 10840
mp 545 1577 10841
intro 10842
dne 10843
mp 537 1577 10844
mp 543 1577 1577
intro 10846
intro 10847
mp 545 1577 10848
intro 10849
dne 10850
+ 589 17
= 10852 10447
imp 10853 89
all 10854
imp 10855 89
= 9663 17
imp 10857 89
all 10858
+ 596 117
+ 9109 132
= 10860 10861
imp 10862 89
all 10863
imp 10864 89
* 8 9073
+ 10866 117
= 10852 10867
spec 10863 8 1577
* 18 9104
+ 10870 132
= 6013 10871
* 5 9073
+ 10873 117
refl 589
law 10875
subst 2035 589 10874 1577 10876
* 17 9104
+ 10878 132
+ 10879 1
= 10880 10871
* 9104 5
= 1 10882
refl 9663
law 10884
subst 10883 9663 17 1577 10885
subst 1510 17 9663 10886 6501
+ 10879 10882
= 10888 1
* 1 5094
* 5 5094
+ 273 117
+ 10891 10892
+ 5 10893
+ 5085 10894
+ 10890 10895
+ 1 10896
= 1 10871
= 10871 1
+ 10891 273
+ 5 10900
+ 5085 10901
+ 10890 10902
+ 1 10903
+ 10904 117
* 272 589
* 5 10906
* 17 10906
+ 10908 6492
+ 17 10909
+ 927 10910
+ 10907 10911
+ 5 10912
+ 10913 132
= 10914 1
+ 10903 117
+ 1 10916
+ 10912 132
+ 5 10918
= 10919 8
= 10918 1
+ 10902 117
+ 10890 10922
+ 10911 132
+ 10907 10924
+ 10907 1
= 10925 10926
= 10924 1
+ 10901 117
+ 5085 10929
+ 10910 132
+ 927 10931
+ 927 1
= 10932 10933
= 10931 1
+ 10900 117
+ 5 10936
+ 10909 132
+ 17 10938
= 10939 25
+ 10909 1
+ 6492 1
+ 10908 10942
= 10941 10943
* 589 596
* 117 10945
+ 10946 5
+ 10947 1
+ 10946 8
= 10948 10949
all 10950
spec 23 10891 1577
spec 10951 273 10952
spec 10944 117 10953
refl 10937
law 10955
subst 10940 10936 10893 10954 10956
+ 10910 1
+ 17 10941
= 10958 10959
+ 117 8
= 164 10961
all 10962
spec 23 5 1577
spec 10963 10900 10964
spec 10960 117 10965
subst 10935 10937 10894 10957 10966
refl 10930
law 10968
subst 10934 10929 10894 10967 10969
+ 10911 1
+ 927 10958
= 10971 10972
+ 4511 5
+ 10974 1
+ 4511 8
= 10975 10976
all 10977
spec 23 5085 1577
spec 10978 10901 10979
spec 10973 117 10980
subst 10928 10930 10895 10970 10981
refl 10923
law 10983
subst 10927 10922 10895 10982 10984
+ 10912 1
+ 10907 10971
= 10986 10987
* 17 10945
+ 10989 5
+ 10990 1
+ 10989 8
= 10991 10992
all 10993
spec 23 10890 1577
spec 10994 10902 10995
spec 10988 117 10996
subst 10921 10923 10896 10985 10997
refl 10917
law 10999
subst 10920 10916 10896 10998 11000
+ 10913 1
+ 5 10986
= 11002 11003
spec 23 1 1577
spec 22 10903 11005
spec 11004 117 11006
subst 10915 10917 10897 11001 11007
= 10871 4020
= 10870 1
+ 5094 272
+ 51 11011
* 13 11012
+ 5 17
+ 10906 589
+ 51 11015
* 11014 11016
= 11017 1
+ 10890 5085
+ 1 11019
+ 11020 10901
+ 10907 927
+ 5 11022
+ 11023 10910
= 11024 1
+ 11019 10901
+ 1 11026
+ 11022 10910
+ 5 11028
= 11029 8
+ 11022 1
+ 10907 10933
= 11031 11032
spec 10994 5085 10995
spec 11033 10901 11034
refl 11027
law 11036
subst 11030 11026 10903 11035 11037
+ 11023 1
+ 5 11031
= 11039 11040
spec 22 11019 11005
spec 11041 10901 11042
subst 11025 11027 10904 11038 11043
* 1 11012
* 5 11012
+ 11045 11046
* 5 11016
* 17 11016
+ 11048 11049
= 11050 1
+ 11020 11046
+ 11023 11049
= 11053 11039
= 11049 1
* 5 51
* 5 11011
+ 11056 11057
* 17 51
* 17 11015
+ 11059 11060
= 11061 1
+ 5 11057
+ 17 11060
= 11064 25
+ 10906 1
* 17 11066
+ 10908 70
= 11067 11068
* 117 8
+ 153 331
= 11070 11071
all 11072
spec 74 5 1577
spec 11073 5094 11074
spec 11069 272 11075
refl 11063
law 11077
subst 11065 11057 10900 11076 11078
+ 1 11060
= 11061 11080
refl 11058
law 11082
subst 11081 11056 5 5723 11083
subst 11062 11063 10901 11079 11084
* 17 309
+ 11059 70
= 11086 11087
spec 11073 51 11074
spec 11088 11011 11089
subst 11055 11058 10901 11085 11090
refl 11052
law 11092
subst 11054 11046 10901 11091 11093
+ 1 11049
= 11050 11095
= 11048 1
* 1 11011
+ 52 11098
* 5 11015
+ 11056 11100
= 11101 1
+ 1 11098
+ 5 11100
= 11104 8
* 5 11066
+ 10907 59
= 11106 11107
spec 74 1 1577
spec 73 5094 11109
spec 11108 272 11110
refl 11103
law 11112
subst 11105 11098 11019 11111 11113
+ 1 11100
= 11101 11115
spec 53 1 1577
refl 11099
law 11118
subst 11116 52 1 11117 11119
subst 11102 11103 11020 11114 11120
* 5 309
+ 11056 59
= 11122 11123
spec 73 51 11109
spec 11124 11011 11125
subst 11097 11099 11020 11121 11126
refl 11047
law 11128
subst 11096 11045 11020 11127 11129
subst 11051 11052 11021 11094 11130
* 11014 1
+ 59 70
= 11132 11133
spec 80 1 1577
spec 79 5 11135
spec 11134 11012 11136
subst 11018 11047 11021 11131 11137
subst 11018 11021 10904 11044 11138
* 13 9073
* 11014 9104
= 11141 11132
= 9104 1
+ 11011 51
+ 11015 51
= 11145 1
+ 51 272
+ 5094 11147
+ 10906 309
+ 51 11066
= 11149 11150
+ 10945 8
+ 10945 1
+ 5 11153
= 11152 11154
all 11155
spec 34 5094 1577
spec 11156 51 11157
spec 11151 272 11158
+ 5094 6052
+ 589 51
+ 10906 11161
= 11162 11066
+ 1 589
= 1583 11164
spec 15 272 1577
spec 11165 51 11166
refl 11160
law 11168
subst 11163 6052 11147 11167 11169
+ 11015 1
+ 10906 1583
= 11171 11172
+ 10945 5
+ 11174 1
= 11175 11152
all 11176
spec 23 5094 1577
spec 11177 272 11178
spec 11173 51 11179
subst 11146 11160 11148 11170 11180
subst 11146 11148 11012 11159 11181
s 11011
= 1 11145
+ 11011 0
s 11185
+ 11015 0
s 11187
= 11188 198
add0 11011
law 11190
refl 11186
law 11192
subst 11189 11185 11011 11191 11193
addS 11011 0
law 11195
subst 11146 11186 11183 11194 11196
refl 11144
law 11198
subst 11184 11144 11183 11197 11199
= 9104 198
= 9103 1
* 3986 272
* 11147 589
= 11204 1
+ 272 5094
spec 11165 5094 11166
+ 10540 5094
* 51 589
+ 11209 10906
+ 1 10906
= 11210 11211
spec 56 272 1577
refl 11208
law 11214
subst 11212 10540 272 11213 11215
* 11147 1
+ 55 1273
= 11217 11218
spec 4012 132 4013
spec 11219 272 11220
subst 11205 11208 11206 11216 11221
subst 11205 11206 11011 11207 11222
= 9103 3379
= 640 1
= 1 6052
= 6052 1
= 5648 198
add0 132
law 11229
refl 4030
law 11231
subst 11228 4029 132 11230 11232
addS 132 0
law 11234
subst 11227 4030 638 11233 11235
refl 4024
law 11237
subst 11226 4024 638 11236 11238
subst 11225 4024 3986 6055 11239
refl 9072
law 11241
subst 11224 638 3986 11240 11242
subst 11202 11203 11011 11223 11243
refl 9073
law 11245
subst 11201 9072 11011 11244 11246
subst 11143 11183 11144 11200 11247
subst 11143 11144 11012 11182 11248
refl 11140
law 11250
subst 11142 9073 11012 11249 11251
= 10870 9109
spec 10392 1 10393
refl 10866
law 11255
subst 11253 8 13 11254 11256
subst 11010 11140 11013 11252 11257
subst 11010 11013 10904 11139 11258
refl 10867
law 11260
subst 11009 10866 10904 11259 11261
subst 10899 10905 10897 11008 11262
subst 10898 10867 10897 11263 11261
+ 10894 11020
+ 6492 132
+ 10908 11266
+ 17 11267
+ 11268 11023
= 11269 1
+ 5085 10893
+ 10890 11271
+ 1 11272
+ 5 11273
+ 927 11267
+ 10907 11275
+ 5 11276
+ 17 11277
= 11278 1
+ 5 11272
+ 1 11280
+ 17 11276
+ 5 11282
= 11283 8
= 11282 1
+ 5 11271
+ 10890 11286
+ 17 11275
+ 10907 11288
= 11289 10926
+ 17 10933
+ 927 25
= 11291 11292
+ 5 118
= 10961 11294
all 11295
spec 34 5 1577
spec 11296 5085 11297
spec 11293 10893 11298
refl 11287
law 11300
subst 11290 11286 10895 11299 11301
+ 17 10926
+ 10907 25
= 11303 11304
spec 11296 10890 11297
spec 11305 11271 11306
subst 11285 11287 10896 11302 11307
refl 11281
law 11309
subst 11284 11280 10896 11308 11310
spec 11296 1 11297
spec 32 11272 11312
subst 11279 11281 10897 11311 11313
+ 10893 11020
+ 5 11315
+ 11267 11023
+ 17 11317
= 11318 25
= 11317 1
+ 5085 10892
+ 10890 11321
+ 1 11322
+ 10891 11323
+ 927 11266
+ 10907 11325
+ 5 11326
+ 10908 11327
= 11328 1
+ 10891 11322
+ 1 11330
+ 10908 11326
+ 5 11332
= 11333 8
= 11332 1
+ 10891 11321
+ 10890 11336
+ 10908 11325
+ 10907 11338
= 11339 10926
+ 10908 10933
+ 10908 1
+ 927 11342
= 11341 11343
+ 10946 1
+ 5 11345
= 10949 11346
all 11347
spec 34 10891 1577
spec 11348 5085 11349
spec 11344 10892 11350
refl 11337
law 11352
subst 11340 11336 11271 11351 11353
+ 10908 10926
+ 10907 11342
= 11355 11356
spec 11348 10890 11349
spec 11357 11321 11358
subst 11335 11337 11272 11354 11359
refl 11331
law 11361
subst 11334 11330 11272 11360 11362
+ 10908 8
+ 5 11342
= 11364 11365
spec 11348 1 11349
spec 11366 11322 11367
subst 11329 11331 11273 11363 11368
+ 10892 11020
+ 10891 11370
+ 11266 11023
+ 10908 11372
= 11373 11342
= 11372 1
+ 5085 117
+ 10890 11376
+ 1 11377
+ 273 11378
+ 927 132
+ 10907 11380
+ 5 11381
+ 6492 11382
= 11383 1
+ 273 11377
+ 1 11385
+ 6492 11381
+ 5 11387
= 11388 8
= 11387 1
+ 273 11376
+ 10890 11391
+ 6492 11380
+ 10907 11393
= 11394 10926
+ 6492 10933
+ 927 10942
= 11396 11397
+ 7302 8
+ 7302 1
+ 5 11400
= 11399 11401
all 11402
spec 34 273 1577
spec 11403 5085 11404
spec 11398 117 11405
refl 11392
law 11407
subst 11395 11391 11321 11406 11408
+ 6492 10926
+ 10907 10942
= 11410 11411
spec 11403 10890 11404
spec 11412 11376 11413
subst 11390 11392 11322 11409 11414
refl 11386
law 11416
subst 11389 11385 11322 11415 11417
+ 6492 8
+ 5 10942
= 11419 11420
spec 11403 1 11404
spec 11421 11377 11422
subst 11384 11386 11323 11418 11423
+ 117 11020
+ 273 11425
+ 132 11023
+ 6492 11427
= 11428 10942
= 11427 1
+ 117 11019
+ 1 11431
+ 132 11022
+ 5 11433
= 11434 8
= 11433 1
+ 117 5085
+ 10890 11437
+ 132 927
+ 10907 11439
= 11440 10926
spec 4021 5085 4022
refl 11438
law 11443
subst 11441 11437 11376 11442 11444
+ 132 10926
+ 10907 133
= 11446 11447
+ 272 8
+ 5 1334
= 11449 11450
all 11451
spec 34 117 1577
spec 11452 10890 11453
spec 11448 5085 11454
subst 11436 11438 11377 11445 11455
refl 11432
law 11457
subst 11435 11431 11377 11456 11458
spec 11452 1 11453
spec 6046 11019 11460
subst 11430 11432 11378 11459 11461
refl 11426
law 11463
subst 11429 11425 11378 11462 11464
+ 11266 1
+ 6492 133
= 11466 11467
+ 7302 5
+ 11469 1
= 11470 11399
all 11471
spec 23 273 1577
spec 11472 117 11473
spec 11468 11020 11474
subst 11375 11426 11379 11465 11475
subst 11375 11379 11323 11424 11476
refl 11371
law 11478
subst 11374 11370 11323 11477 11479
+ 11267 1
+ 10908 11466
= 11481 11482
spec 10951 10892 10952
spec 11483 11020 11484
subst 11320 11371 11324 11480 11485
subst 11320 11324 11273 11369 11486
refl 11316
law 11488
subst 11319 11315 11273 11487 11489
+ 11268 1
+ 17 11481
= 11491 11492
spec 10963 10893 10964
spec 11493 11020 11494
subst 11270 11316 11274 11490 11495
subst 11270 11274 10897 11314 11496
+ 10894 9663
+ 11268 10882
= 11499 11491
= 10882 1
* 11012 1
* 11016 5
= 11503 1
* 11011 1
+ 55 11505
* 11015 5
+ 238 11507
= 11508 1
+ 1 11505
+ 5 11507
= 11511 8
= 11507 1
+ 5138 1273
* 10906 5
+ 11515 3102
= 11516 1
+ 10890 1273
+ 10907 3102
= 11519 10926
= 1632 3379
spec 66 272 1577
spec 11521 1 11522
refl 11518
law 11524
subst 11520 1273 5085 11523 11525
+ 1 3102
= 11516 11527
= 11515 1
* 132 5085
* 272 927
= 11531 1
* 3844 272
* 273 1
* 5 1273
= 11534 11535
spec 85 132 3493
spec 11536 272 11537
* 1418 272
* 3094 589
= 11540 3379
spec 5086 1 5087
refl 11539
law 11543
subst 11541 1418 3844 11542 11544
= 1 11540
spec 7229 1 7230
spec 5123 272 11547
subst 11546 11539 11530 11548 11544
subst 11532 11539 11533 11545 11549
subst 11532 11533 10890 11538 11550
* 272 3102
= 11552 1273
refl 5139
law 11554
subst 11553 1273 5085 11523 11555
* 10906 1
* 272 1632
= 11557 11558
spec 7229 272 7230
spec 11559 1 11560
subst 11529 5139 11530 11556 11561
subst 11529 11530 10890 11551 11562
refl 11514
law 11564
subst 11528 5138 10890 11563 11565
subst 11517 11518 11019 11526 11566
* 11015 1
+ 11557 1632
= 11568 11569
* 11174 1
* 10945 1
+ 11572 59
= 11571 11573
all 11574
spec 80 5094 1577
spec 11575 272 11576
spec 11570 1 11577
subst 11513 11514 11019 11567 11578
refl 11510
law 11580
subst 11512 11505 11019 11579 11581
+ 1 11507
= 11508 11583
refl 11506
law 11585
subst 11584 55 1 2943 11586
subst 11509 11510 11020 11582 11587
* 11016 1
+ 55 11568
= 11589 11590
spec 4012 11011 4013
spec 11591 1 11592
subst 11504 11506 11020 11588 11593
= 10882 64
subst 11595 9073 11012 11249 10885
subst 11501 11502 11020 11594 11596
refl 11498
law 11598
subst 11500 9663 11020 11597 11599
+ 1 10882
= 10888 11601
= 10879 1
= 10879 4020
= 10878 1
= 10878 70
refl 10873
law 11607
subst 11606 9073 11012 11249 11608
subst 11605 11046 10901 11091 11609
refl 10874
law 11611
subst 11604 10873 10901 11610 11612
subst 11603 10929 10894 10967 11613
+ 10874 9663
refl 11615
law 11616
subst 11602 10874 10894 11614 11617
subst 10889 11498 11265 11600 11618
subst 10889 11265 10897 11497 11619
subst 10889 10897 10867 11264 11620
subst 10881 9663 17 10887 11621
subst 10872 10874 589 10877 11622
mp 10868 10869 11623
intro 11624
mp 10865 1577 11625
intro 11626
gen 11627
mp 10859 1577 11628
intro 11629
dne 11630
mp 10856 1577 11631
intro 11632
gen 11633
mp 542 10851 11634
intro 11635
dne 11636
mp 556 10845 11637
intro 11638
intro 11639
intro 11640
gen 11641
gen 11642
gen 11643
gen 11644
gen 11645
mp 566 10838 11646
intro 11647
+ 5080 17
* 743 11649
+ 117 11650
= 11651 1
* 1 3832
* 1 4521
* 117 117
* 17 11655
* 1 11656
+ 17 4521
+ 5 11658
+ 11657 11659
+ 11654 11660
+ 11653 11661
+ 64 11662
* 5 11649
+ 11664 117
* 11665 638
+ 11666 17
= 1 11667
= 11667 1
+ 11657 11658
+ 11654 11670
+ 11653 11671
+ 64 11672
+ 11673 5
* 5 3837
* 132 132
* 117 11676
* 5 11677
+ 117 5090
+ 11678 11679
+ 5091 11680
+ 11675 11681
+ 3468 11682
+ 11683 17
= 11684 1
+ 11672 5
+ 64 11686
+ 11682 17
+ 3468 11688
+ 3468 1
= 11689 11690
= 11688 1
+ 11671 5
+ 11653 11693
+ 11681 17
+ 11675 11695
+ 11675 1
= 11696 11697
= 11695 1
+ 11670 5
+ 11654 11700
+ 11680 17
+ 5091 11702
+ 5091 1
= 11703 11704
= 11702 1
+ 11658 5
+ 11657 11707
+ 11679 17
+ 11678 11709
+ 11678 1
= 11710 11711
= 11709 1
+ 5 4521
+ 17 11714
+ 117 25
+ 17 118
= 11716 11717
spec 6047 5 6048
spec 11718 4521 11719
+ 4521 5
+ 17 11721
+ 5090 17
+ 117 11723
= 11724 118
+ 5090 1
+ 1 5090
= 11726 11727
spec 15 4521 1577
spec 11728 5 11729
refl 11722
law 11731
subst 11725 11721 11714 11730 11732
+ 11679 1
+ 117 11726
= 11734 11735
spec 6065 4521 6066
spec 11736 5 11737
subst 11713 11722 11715 11733 11738
subst 11713 11715 11659 11720 11739
refl 11708
law 11741
subst 11712 11707 11659 11740 11742
+ 11680 1
+ 11678 11734
= 11744 11745
* 272 272
* 132 11747
* 17 11748
+ 11749 5
+ 11750 1
+ 11749 8
= 11751 11752
all 11753
spec 23 11657 1577
spec 11754 11658 11755
spec 11746 5 11756
subst 11706 11708 11660 11743 11757
refl 11701
law 11759
subst 11705 11700 11660 11758 11760
+ 11681 1
+ 5091 11744
= 11762 11763
* 17 5094
+ 11765 5
+ 11766 1
+ 11765 8
= 11767 11768
all 11769
spec 23 11654 1577
spec 11770 11670 11771
spec 11764 5 11772
subst 11699 11701 11661 11761 11773
refl 11694
law 11775
subst 11698 11693 11661 11774 11776
+ 11682 1
+ 11675 11762
= 11778 11779
* 17 874
+ 11781 5
+ 11782 1
+ 11781 8
= 11783 11784
all 11785
spec 23 11653 1577
spec 11786 11671 11787
spec 11780 5 11788
subst 11692 11694 11662 11777 11789
refl 11687
law 11791
subst 11691 11686 11662 11790 11792
+ 11683 1
+ 3468 11778
= 11794 11795
+ 11721 1
+ 4521 8
= 11797 11798
all 11799
spec 23 64 1577
spec 11800 11672 11801
spec 11796 5 11802
subst 11685 11687 11663 11793 11803
= 11667 42
= 11666 1
+ 11654 17
+ 64 11807
* 11808 3984
+ 5091 117
+ 3468 11810
* 11811 3986
= 11812 1
+ 64 11653
+ 11814 11671
+ 3468 11675
+ 11816 1
+ 3468 11697
= 11817 11818
spec 11800 11653 11801
spec 11819 11671 11820
* 64 3984
* 11807 3984
+ 11822 11823
* 3468 3986
* 11810 3986
+ 11825 11826
= 11827 1
+ 11814 11823
+ 11816 11826
= 11830 11817
= 11826 1
+ 11654 11657
+ 11833 11658
+ 5091 11678
+ 11835 1
+ 5091 11711
= 11836 11837
spec 11770 11657 11771
spec 11838 11658 11839
* 11654 3984
* 17 3984
+ 11841 11842
* 5091 3986
* 117 3986
+ 11844 11845
= 11846 1
+ 11833 11842
+ 11835 11845
= 11849 11836
= 11845 1
+ 11059 4521
* 117 51
+ 11853 5090
= 11854 11727
spec 53 17 1577
refl 11852
law 11857
subst 11855 11059 17 11856 11858
* 117 309
+ 11853 331
= 11860 11861
* 132 8
+ 3055 1418
= 11863 11864
all 11865
spec 74 17 1577
spec 11866 51 11867
spec 11862 117 11868
subst 11851 11852 11658 11859 11869
refl 11848
law 11871
subst 11850 11842 11658 11870 11872
+ 1 11845
= 11846 11874
= 11844 1
* 11654 51
* 11654 117
+ 11877 11878
* 5091 51
* 5091 132
+ 11880 11881
= 11882 1
+ 11654 11878
+ 5091 11881
= 11885 11704
= 11881 1
* 4521 117
* 1 11888
* 5090 132
* 5 11890
= 11891 59
* 5090 1
* 117 1418
= 11893 11894
all 5935
spec 86 17 1577
spec 11896 117 11897
spec 11895 117 11898
refl 11889
law 11900
subst 11892 11888 11656 11899 11901
* 5091 1
* 5 11893
= 11903 11904
spec 85 4521 3493
spec 11905 117 11906
subst 11887 11889 11657 11902 11907
refl 11884
law 11909
subst 11886 11878 11657 11908 11910
+ 1 11881
= 11882 11912
spec 53 11654 1577
refl 11879
law 11915
subst 11913 11877 11654 11914 11916
subst 11883 11884 11833 11911 11917
* 5091 309
+ 11880 11903
= 11919 11920
* 11765 8
* 11765 5
* 11765 1
+ 11923 11924
= 11922 11925
all 11926
spec 74 11654 1577
spec 11927 51 11928
spec 11921 117 11929
subst 11876 11879 11833 11918 11930
refl 11843
law 11932
subst 11875 11841 11833 11931 11933
subst 11847 11848 11834 11873 11934
* 11810 1
+ 11903 331
= 11936 11937
* 11766 1
+ 11924 59
= 11939 11940
all 11941
spec 80 11654 1577
spec 11942 17 11943
spec 11938 3984 11944
subst 11832 11843 11834 11935 11945
subst 11832 11834 11671 11840 11946
refl 11829
law 11948
subst 11831 11823 11671 11947 11949
+ 1 11826
= 11827 11951
= 11825 1
* 64 51
* 64 117
+ 11954 11955
* 3468 51
* 3468 132
+ 11957 11958
= 11959 1
+ 64 11955
+ 3468 11958
= 11962 11690
* 3468 1
* 5 70
= 11964 11965
spec 85 5 3493
spec 11966 117 11967
refl 11961
law 11969
subst 11963 11955 11653 11968 11970
+ 1 11958
= 11959 11972
spec 53 64 1577
refl 11956
law 11975
subst 11973 11954 64 11974 11976
subst 11960 11961 11814 11971 11977
* 3468 309
+ 11957 11964
= 11979 11980
* 4521 8
* 4521 5
* 4521 1
+ 11983 11984
= 11982 11985
all 11986
spec 74 64 1577
spec 11987 51 11988
spec 11981 117 11989
subst 11953 11956 11814 11978 11990
refl 11824
law 11992
subst 11952 11822 11814 11991 11993
subst 11828 11829 11815 11950 11994
* 11811 1
+ 11964 11936
= 11996 11997
* 11721 1
+ 11984 59
= 11999 12000
all 12001
spec 80 64 1577
spec 12002 11807 12003
spec 11998 3984 12004
subst 11813 11824 11815 11995 12005
subst 11813 11815 11673 11821 12006
* 11808 376
* 11811 638
= 12009 11996
refl 12008
law 12011
subst 12010 376 3984 4043 12012
* 1 638
= 11666 12014
= 11665 1
+ 64 11654
+ 12017 17
+ 3468 5091
+ 12019 1
+ 3468 11704
= 12020 12021
spec 11800 11654 11801
spec 12022 17 12023
= 11665 6013
= 11664 1
* 1 11714
* 5 25
+ 3468 59
= 12028 12029
spec 73 5 11109
spec 12030 4521 12031
= 11664 59
= 11649 1
= 11649 42
spec 3845 17 3846
refl 522
law 12037
subst 12035 426 4521 12036 12038
subst 12034 11721 11714 11730 12039
refl 525
law 12041
subst 12033 522 11714 12040 12042
subst 12026 12027 12017 12032 12043
refl 526
law 12045
subst 12025 525 12017 12044 12046
subst 12016 12018 11808 12024 12047
refl 527
law 12049
subst 12015 526 11808 12048 12050
subst 11806 12008 11809 12013 12051
subst 11806 11809 11673 12007 12052
refl 528
law 12054
subst 11805 527 11673 12053 12055
subst 11669 11674 11663 11804 12056
subst 11668 528 11663 12057 12055
+ 11657 11714
+ 11654 12059
+ 11653 12060
+ 64 12061
+ 17 12062
+ 17 5090
+ 11678 12064
+ 5091 12065
+ 11675 12066
+ 3468 12067
+ 117 12068
= 12069 1
+ 17 12061
+ 64 12071
+ 117 12067
+ 3468 12073
= 12074 11690
= 12073 1
+ 17 12060
+ 11653 12077
+ 117 12066
+ 11675 12079
= 12080 11697
= 12079 1
+ 17 12059
+ 11654 12083
+ 117 12065
+ 5091 12085
= 12086 11704
= 12085 1
+ 11657 11715
+ 117 12064
+ 11678 12090
= 12091 11711
refl 12089
law 12093
subst 12092 11715 11659 11720 12094
+ 117 11711
+ 11678 118
= 12096 12097
spec 6047 11657 6048
spec 12098 11714 12099
subst 12088 12089 11660 12095 12100
refl 12084
law 12102
subst 12087 12083 11660 12101 12103
+ 117 11704
+ 5091 118
= 12105 12106
spec 6047 11654 6048
spec 12107 12059 12108
subst 12082 12084 11661 12104 12109
refl 12078
law 12111
subst 12081 12077 11661 12110 12112
+ 117 11697
+ 11675 118
= 12114 12115
spec 6047 11653 6048
spec 12116 12060 12117
subst 12076 12078 11662 12113 12118
refl 12072
law 12120
subst 12075 12071 11662 12119 12121
+ 117 11690
+ 3468 118
= 12123 12124
spec 6047 64 6048
spec 12125 12061 12126
subst 12070 12072 11663 12122 12127
= 11651 118
= 11650 1
+ 1 1048
+ 51 12131
* 12132 11714
+ 5 5097
+ 51 12134
* 12135 12064
= 12136 1
+ 11653 11833
+ 64 12138
+ 11714 12139
+ 11675 11835
+ 3468 12141
+ 12064 12142
= 12143 1
+ 11657 4521
+ 11654 12145
+ 11653 12146
+ 64 12147
+ 5 12148
+ 11678 5090
+ 5091 12150
+ 11675 12151
+ 3468 12152
+ 17 12153
= 12154 1
+ 5 12147
+ 64 12156
+ 17 12152
+ 3468 12158
= 12159 11690
= 12158 1
+ 5 12146
+ 11653 12162
+ 17 12151
+ 11675 12164
= 12165 11697
= 12164 1
+ 5 12145
+ 11654 12168
+ 17 12150
+ 5091 12170
= 12171 11704
+ 17 11711
+ 11678 25
= 12173 12174
spec 11296 11657 11297
spec 12175 4521 12176
refl 12169
law 12178
subst 12172 12168 12059 12177 12179
+ 17 11704
+ 5091 25
= 12181 12182
spec 11296 11654 11297
spec 12183 12145 12184
subst 12167 12169 12060 12180 12185
refl 12163
law 12187
subst 12166 12162 12060 12186 12188
+ 17 11697
+ 11675 25
= 12190 12191
spec 11296 11653 11297
spec 12192 12146 12193
subst 12161 12163 12061 12189 12194
refl 12157
law 12196
subst 12160 12156 12061 12195 12197
+ 17 11690
+ 3468 25
= 12199 12200
spec 11296 64 11297
spec 12201 12147 12202
subst 12155 12157 12062 12198 12203
+ 4521 12139
+ 5 12205
+ 5090 12142
+ 17 12207
= 12208 25
= 12207 1
+ 4521 12138
+ 64 12211
+ 5090 12141
+ 3468 12213
= 12214 11690
= 12213 1
+ 4521 11833
+ 11653 12217
+ 5090 11835
+ 11675 12219
= 12220 11697
= 12219 1
+ 4521 11657
+ 11654 12223
+ 5090 11678
+ 5091 12225
= 12226 11704
spec 11728 11657 11729
refl 12224
law 12229
subst 12227 12223 12145 12228 12230
+ 5090 11704
+ 5091 11726
= 12232 12233
+ 5094 8
+ 5094 1
+ 5 12236
= 12235 12237
all 12238
spec 34 4521 1577
spec 12239 11654 12240
spec 12234 11657 12241
subst 12222 12224 12146 12231 12242
refl 12218
law 12244
subst 12221 12217 12146 12243 12245
+ 5090 11697
+ 11675 11726
= 12247 12248
spec 12239 11653 12240
spec 12249 11833 12250
subst 12216 12218 12147 12246 12251
refl 12212
law 12253
subst 12215 12211 12147 12252 12254
+ 5090 11690
+ 3468 11726
= 12256 12257
spec 12239 64 12240
spec 12258 12138 12259
subst 12210 12212 12148 12255 12260
refl 12206
law 12262
subst 12209 12205 12148 12261 12263
+ 12064 1
+ 17 11726
= 12265 12266
spec 10963 4521 10964
spec 12267 12139 12268
subst 12144 12206 12149 12264 12269
subst 12144 12149 12062 12204 12270
* 51 11714
* 12131 11714
+ 12272 12273
* 51 12064
* 12134 12064
+ 12275 12276
= 12277 1
+ 11714 12273
+ 12064 12276
= 12280 12265
= 12276 1
+ 11653 11657
+ 12017 12283
+ 11675 11678
+ 12019 12285
= 12286 1
+ 11654 12283
+ 64 12288
+ 5091 12285
+ 3468 12290
= 12291 11690
+ 5091 11697
+ 11675 11704
= 12293 12294
+ 11765 1
+ 5 12296
= 11768 12297
all 12298
spec 34 11654 1577
spec 12299 11653 12300
spec 12295 11657 12301
refl 12289
law 12303
subst 12292 12288 12138 12302 12304
spec 12022 12283 12023
subst 12287 12289 12139 12305 12306
* 1048 11714
+ 12027 12308
* 5 12064
* 5097 12064
+ 12310 12311
= 12312 1
+ 12017 12308
+ 12019 12311
= 12315 12020
= 12311 1
* 1048 5
* 1048 4521
+ 12318 12319
* 5097 17
* 5097 5090
+ 12321 12322
= 12323 1
+ 11653 12319
+ 11675 12322
= 12326 11697
= 12322 1
* 117 4521
* 1 12329
* 132 5090
* 5 12331
= 12332 59
= 12331 1
* 426 117
* 5080 132
= 12336 3844
refl 12335
law 12338
subst 12337 426 4521 12036 12339
= 1 12336
* 5080 1
* 132 331
= 12342 12343
spec 5124 17 5125
spec 12344 117 12345
subst 12341 12335 12329 12346 12339
subst 12334 12335 11888 12340 12347
subst 12334 11888 11656 11899 12348
refl 12330
law 12350
subst 12333 12329 11656 12349 12351
spec 5924 4521 5925
subst 12328 12330 11657 12352 12353
refl 12325
law 12355
subst 12327 12319 11657 12354 12356
+ 1 12322
= 12323 12358
= 12321 1
* 1 153
* 5 151
= 12362 59
refl 12361
law 12364
subst 12363 153 3832 3847 12365
spec 5924 5 5925
subst 12360 12361 11653 12366 12367
refl 12320
law 12369
subst 12359 12318 11653 12368 12370
subst 12324 12325 12283 12357 12371
* 5097 25
+ 12321 5922
= 12373 12374
* 5099 8
* 5099 5
* 5099 1
+ 12377 12378
= 12376 12379
all 12380
spec 74 1048 1577
spec 12381 5 12382
spec 12375 4521 12383
subst 12317 12320 12283 12372 12384
refl 12314
law 12386
subst 12316 12308 12283 12385 12387
+ 1 12311
= 12312 12389
refl 12309
law 12391
subst 12390 12027 12017 12032 12392
subst 12313 12314 12284 12388 12393
* 12134 1
+ 59 5922
= 12395 12396
spec 79 1048 11135
spec 12397 11714 12398
subst 12282 12309 12284 12394 12399
subst 12282 12284 12139 12307 12400
refl 12279
law 12402
subst 12281 12273 12139 12401 12403
+ 1 12276
= 12277 12405
= 12275 1
* 51 4521
+ 238 12408
* 51 5090
+ 2999 12410
= 12411 1
+ 5 12408
+ 17 12410
= 12414 25
spec 56 4521 1577
refl 12413
law 12417
subst 12415 12408 4521 12416 12418
+ 1 12410
= 12411 12420
refl 12409
law 12422
subst 12421 238 5 4000 12423
subst 12412 12413 11714 12419 12424
* 51 25
+ 2999 55
= 12426 12427
* 51 8
+ 238 55
= 12429 12430
all 12431
spec 74 51 1577
spec 12432 5 12433
spec 12428 4521 12434
subst 12407 12409 11714 12425 12435
refl 12274
law 12437
subst 12406 12272 11714 12436 12438
subst 12278 12279 12140 12404 12439
* 12135 1
+ 55 12395
= 12441 12442
spec 4012 12131 4013
spec 12443 11714 12444
subst 12137 12274 12140 12440 12445
subst 12137 12140 12062 12271 12446
* 12132 522
* 12135 11649
= 12449 12441
refl 12448
law 12451
subst 12450 522 11714 12040 12452
* 1 11649
= 11650 12454
= 743 1
+ 12131 51
+ 12134 51
= 12458 1
+ 51 1048
+ 1 12460
+ 5 309
+ 51 8
= 12462 12463
spec 34 1 1577
spec 33 51 12465
spec 12464 1048 12466
+ 1048 51
+ 1 12468
+ 5097 51
+ 5 12470
= 12471 8
+ 5097 1
+ 1 5097
= 12473 12474
spec 15 1048 1577
spec 12475 51 12476
refl 12469
law 12478
subst 12472 12468 12460 12477 12479
+ 12134 1
+ 5 12473
= 12481 12482
spec 22 1048 11005
spec 12483 51 12484
subst 12459 12469 12461 12480 12485
subst 12459 12461 12132 12467 12486
s 12131
= 1 12458
+ 12131 0
s 12490
+ 12134 0
s 12492
= 12493 198
add0 12131
law 12495
refl 12491
law 12497
subst 12494 12490 12131 12496 12498
addS 12131 0
law 12500
subst 12459 12491 12488 12499 12501
refl 12457
law 12503
subst 12489 12457 12488 12502 12504
= 743 198
= 645 1
* 3984 1
* 3986 5
= 12509 1
+ 55 331
+ 238 3055
= 12512 1
+ 1 331
+ 5 3055
= 12515 8
refl 12514
law 12517
subst 12516 331 1048 5928 12518
+ 1 3055
= 12512 12520
refl 12511
law 12522
subst 12521 55 1 2943 12523
subst 12513 12514 12131 12519 12524
spec 4007 1 4014
subst 12510 12511 12131 12525 12526
= 645 64
refl 381
law 12529
subst 12528 376 3984 4043 12530
subst 12507 12508 12131 12527 12531
refl 521
law 12533
subst 12506 381 12131 12532 12534
subst 12456 12488 12457 12505 12535
subst 12456 12457 12132 12487 12536
refl 523
law 12538
subst 12455 521 12132 12537 12539
subst 12130 12448 12133 12453 12540
subst 12130 12133 12062 12447 12541
refl 524
law 12543
subst 12129 523 12062 12542 12544
subst 11652 12063 11663 12128 12545
subst 11652 11663 528 12058 12546
gen 12547
gen 12548
gen 12549
gen 12550
mp 533 11648 12551
intro 12552
imp 500 10419
all 12554
imp 12555 89
all 12556
imp 12557 89
imp 209 12558
all 12559
spec 12559 1 1577
mp 97 12561 3159
intro 12562
imp 380 10419
all 12564
imp 12565 89
all 12566
imp 12567 89
imp 456 12568
imp 12559 12569
all 12570
imp 2824 511
all 12572
imp 12573 89
all 12574
imp 12575 89
imp 102 12576
ind 12559
* 6 117
s 12579
* 12580 1
* 258 0
s 12582
= 12581 12583
imp 12584 89
all 12585
imp 12586 89
imp 2824 12587
all 12588
spec 12574 0 1577
mp 12589 12590 2852
intro 12591
intro 12592
mp 12577 12578 12593
spec 9622 5 9623
mp 107 12595 9625
mp 456 12596 1577
mp 209 1577 12597
= 7 638
imp 12599 89
all 12600
imp 12601 89
* 9104 17
s 12603
= 10429 12604
imp 12605 89
all 12606
imp 12607 89
imp 12602 12608
all 12609
imp 12610 89
all 12611
imp 12612 89
* 461 5
= 12614 10633
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
all 12619
= 118 117
imp 12621 89
all 12622
imp 12623 89
* 591 5
= 12625 10644
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 3728 12632
imp 10572 12633
imp 9102 12634
imp 9099 12635
imp 8653 1978
imp 322 12637
all 12638
* 762 5
s 10669
= 12640 12641
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 456 12648
imp 9229 12649
imp 12639 12650
imp 9148 12651
all 12652
= 309 596
imp 12654 89
all 12655
imp 12656 89
imp 441 2034
imp 322 12658
all 12659
* 795 5
* 8359 1
s 12662
= 12661 12663
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 456 12670
imp 452 12671
imp 12660 12672
imp 12657 12673
all 12674
all 12675
spec 477 117 1577
spec 12676 17 12677
spec 12653 17 12678
spec 12636 5 12679
mp 437 12680 1577
mp 448 12681 1577
spec 97 17 1577
mp 12624 12682 12683
mp 817 12684 1577
= 7 640
imp 12686 89
all 12687
imp 12688 89
* 10774 17
s 12690
= 10806 12691
imp 12692 89
all 12693
imp 12694 89
imp 12689 12695
all 12696
imp 12697 89
all 12698
imp 12699 89
= 7 866
imp 12701 89
all 12702
imp 12703 89
* 9373 1
* 9404 17
s 12706
= 12705 12707
imp 12708 89
all 12709
imp 12710 89
imp 12704 12711
all 12712
imp 12713 89
all 12714
imp 12715 89
* 132 12691
+ 12717 17
* 10774 12718
s 12719
= 10806 12720
imp 12721 89
all 12722
imp 12723 89
imp 12689 12724
all 12725
* 17 10633
+ 12727 1
spec 12714 12728 1577
* 795 1
= 12730 5
imp 12731 89
all 12732
imp 12733 89
s 10882
* 10478 12735
* 117 12735
+ 12737 5
* 9104 12738
s 12739
= 1 12720
* 10774 1
s 12742
* 132 12743
+ 12744 1
* 10774 12745
s 12746
* 10776 12743
= 12747 12748
* 9404 1
s 12750
* 5 12751
+ 12752 1
* 9404 12753
s 12754
* 9404 5
s 12756
* 12757 12751
= 12755 12758
all 12759
spec 488 9104 1577
spec 12760 117 12761
spec 12749 5 12762
refl 12740
law 12764
subst 12741 12740 12736 12763 12765
imp 3532 89
* 10776 12691
= 10806 12768
imp 12769 89
all 12770
imp 12771 89
* 9404 272
s 12773
= 12730 12774
imp 12775 89
all 12776
imp 12777 89
* 12774 5
= 12730 12779
imp 12780 89
all 12781
imp 12782 89
imp 12778 12783
= 10726 17
imp 12785 89
all 12786
imp 12787 89
= 10726 69
imp 12789 89
all 12790
imp 12791 89
imp 12788 12792
all 12793
* 198 589
s 12795
spec 342 12796 1577
spec 12794 10478 12797
spec 12784 12735 12798
= 12705 12774
imp 12800 89
all 12801
imp 12802 89
imp 10803 12803
spec 12804 1 1577
spec 214 132 10369
spec 345 1 1577
spec 344 132 12807
mp 12689 12808 1577
mp 8506 12806 12809
mp 12767 12810 1577
mp 3129 12805 12811
mp 10810 12799 12812
mp 12772 1577 12813
intro 12814
* 9404 117
s 12816
* 12774 12817
= 12705 12818
imp 12819 89
all 12820
imp 12821 89
subst 1582 1 132 1577 1664
* 866 767
s 12824
* 12825 1
= 12826 5
imp 12827 89
all 12828
imp 12829 89
* 12735 10478
= 1 12768
* 10776 1
* 1 10776
= 12833 12834
spec 66 10478 1577
spec 12835 12735 12836
refl 12736
law 12838
subst 12832 12736 12831 12837 12839
* 8329 1
= 12841 12691
imp 12842 89
all 12843
imp 12844 89
= 12826 12817
imp 12846 89
all 12847
imp 12848 89
* 12817 5
= 12826 12850
imp 12851 89
all 12852
imp 12853 89
imp 12849 12854
* 1286 800
s 12856
* 12857 1
= 12858 17
imp 12859 89
all 12860
imp 12861 89
= 12858 69
imp 12863 89
all 12864
imp 12865 89
imp 12862 12866
all 12867
spec 342 8300 1577
spec 12868 12735 12869
spec 12855 10478 12870
* 8300 17
= 12872 12735
spec 12843 17 1577
mp 12873 12874 1577
intro 12875
mp 12845 12871 12876
subst 12830 12831 12736 12840 12877
subst 12822 132 1 12823 12878
mp 12772 1577 12879
intro 12880
mp 12767 12815 12881
intro 12882
dne 12883
subst 12734 12736 12740 12766 12884
intro 12885
gen 12886
mp 12726 12729 12887
intro 12888
mp 12716 1577 12889
intro 12890
gen 12891
mp 12617 1577 12892
intro 12893
dne 12894
mp 12700 1577 12895
intro 12896
gen 12897
mp 12620 12685 12898
intro 12899
dne 12900
mp 12613 1577 12901
intro 12902
gen 12903
mp 12557 12598 12904
intro 12905
dne 12906
intro 12907
intro 12908
gen 12909
mp 12571 12594 12910
mp 12560 12563 12911
intro 12912
intro 12913
gen 12914
gen 12915
mp 520 12553 12916
intro 12917
* 17 3798
+ 12919 5
* 117 12920
s 12921
= 12922 1
* 17 17
* 5 12924
* 1 12925
+ 1369 3468
+ 12926 12927
+ 51 12928
s 426
* 12930 3798
= 1 12931
= 12931 1
+ 51 3468
+ 51 1369
* 12934 12935
+ 51 4521
* 12937 3833
= 12938 1
+ 12926 3468
+ 12935 12940
* 5 11656
+ 12942 4521
+ 3833 12943
= 12944 1
+ 1369 12940
+ 51 12946
+ 3832 12943
+ 51 12948
= 12949 309
+ 12942 1
+ 3832 12951
+ 3832 1
+ 12942 12953
= 12952 12954
+ 3837 8
+ 5 3838
= 12956 12957
all 12958
spec 34 1369 1577
spec 12959 12926 12960
spec 12955 3468 12961
refl 12947
law 12963
subst 12950 12946 12928 12962 12964
+ 3833 1
+ 51 12953
= 12966 12967
+ 4008 1
= 12969 12463
all 12970
spec 23 51 1577
spec 12971 1369 12972
spec 12968 12940 12973
subst 12945 12947 12929 12965 12974
* 51 12935
* 3468 12935
+ 12976 12977
* 51 3833
* 4521 3833
+ 12979 12980
= 12981 1
+ 12935 12977
+ 3833 12980
= 12984 12966
= 12980 1
+ 3468 12926
+ 4521 1
+ 1 4521
= 12988 12989
spec 15 3468 1577
spec 12990 12926 12991
* 3468 1369
+ 11957 12993
* 4521 51
* 4521 3832
+ 12995 12996
= 12997 1
+ 3468 12993
+ 4521 12996
= 13000 12988
= 12996 1
* 1 12924
* 5 13003
* 5 11655
* 17 13005
= 13006 1
* 64 12924
spec 11966 12924 11967
* 59 12924
* 69 11655
* 1 11655
= 13011 13012
= 70 1369
spec 66 5 1577
spec 13014 1 13015
refl 13010
law 13017
subst 13013 59 64 13016 13018
= 1 13011
spec 5109 1 5110
spec 84 12924 13021
subst 13020 13010 13004 13022 13018
subst 13007 13010 13008 13019 13023
subst 13007 13008 12926 13009 13024
* 17 1369
* 5 13026
* 117 3832
* 17 13028
= 13029 70
= 13028 1
* 1369 17
* 3832 1
* 5 331
= 13033 13034
spec 85 17 3493
spec 13035 17 13036
* 70 17
* 153 117
= 13039 1048
= 331 1048
spec 66 17 1577
spec 13041 1 13042
refl 13038
law 13044
subst 13040 70 1369 13043 13045
= 1 13039
spec 11896 1 11897
spec 5108 17 13048
subst 13047 13038 13026 13049 13045
subst 13031 13038 13032 13046 13050
subst 13031 13032 13003 13037 13051
refl 13027
law 13053
subst 13030 13026 13003 13052 13054
* 17 331
= 11984 13056
spec 5109 17 5110
spec 13057 1369 13058
subst 13002 13027 13004 13055 13059
subst 13002 13004 12926 13025 13060
refl 12999
law 13062
subst 13001 12993 12926 13061 13063
+ 1 12996
= 12997 13065
spec 53 3468 1577
refl 12994
law 13068
subst 13066 11957 3468 13067 13069
subst 12998 12999 12987 13064 13070
* 4521 309
+ 12995 11984
= 13072 13073
* 5090 8
+ 5093 11893
= 13075 13076
all 13077
spec 74 3468 1577
spec 13078 51 13079
spec 13074 1369 13080
subst 12986 12994 12987 13071 13081
subst 12986 12987 12940 12992 13082
refl 12983
law 13084
subst 12985 12977 12940 13083 13085
+ 1 12980
= 12981 13087
= 12979 1
* 51 51
* 51 1369
+ 13090 13091
* 51 3832
+ 13090 13093
= 13094 1
+ 51 13091
+ 51 13093
= 13097 309
spec 56 1369 1577
refl 13096
law 13100
subst 13098 13091 1369 13099 13101
+ 1 13093
= 13094 13103
spec 56 51 1577
refl 13092
law 13106
subst 13104 13090 51 13105 13107
subst 13095 13096 12935 13102 13108
* 51 309
+ 13090 55
= 13110 13111
spec 12432 51 12433
spec 13112 1369 13113
subst 13089 13092 12935 13109 13114
refl 12978
law 13116
subst 13088 12976 12935 13115 13117
subst 12982 12983 12941 13086 13118
* 12937 1
+ 55 11984
= 13120 13121
spec 4012 3468 4013
spec 13122 12935 13123
subst 12939 12978 12941 13119 13124
subst 12939 12941 12929 12975 13125
* 12934 479
* 12937 3798
= 13128 13120
= 3798 1
+ 1369 51
+ 1 3832
= 12953 13132
spec 15 1369 1577
spec 13133 51 13134
s 1369
= 1 3836
= 3836 1
+ 1369 0
s 13139
= 3858 198
add0 1369
law 13142
refl 13140
law 13144
subst 13141 13139 1369 13143 13145
addS 1369 0
law 13147
subst 13138 13140 13136 13146 13148
refl 13131
law 13150
subst 13137 13131 13136 13149 13151
= 3798 198
refl 479
law 13154
subst 13153 70 1369 13043 13155
subst 13130 13136 13131 13152 13156
subst 13130 13131 12935 13135 13157
refl 13127
law 13159
subst 13129 479 12935 13158 13160
* 1 3798
= 12931 13162
= 12930 1
+ 3468 51
spec 12990 51 12991
s 3468
+ 4521 51
= 1 13168
= 13168 1
+ 3468 0
s 13171
+ 4521 0
s 13173
= 13174 198
add0 3468
law 13176
refl 13172
law 13178
subst 13175 13171 3468 13177 13179
addS 3468 0
law 13181
subst 13170 13172 13167 13180 13182
refl 13165
law 13184
subst 13169 13165 13167 13183 13185
= 12930 198
spec 13041 5 13042
refl 484
law 13189
subst 13187 69 3468 13188 13190
subst 13164 13167 13165 13186 13191
subst 13164 13165 12934 13166 13192
refl 485
law 13194
subst 13163 484 12934 13193 13195
subst 12933 13127 12936 13161 13196
subst 12933 12936 12929 13126 13197
subst 12932 485 12929 13198 13195
+ 12928 51
+ 3832 4521
+ 12942 13201
+ 13202 51
= 13203 1
+ 51 12927
+ 12926 13205
+ 12942 309
+ 51 12951
= 13207 13208
* 17 11677
+ 13210 8
+ 13210 1
+ 5 13212
= 13211 13213
all 13214
spec 34 12926 1577
spec 13215 51 13216
spec 13209 12927 13217
+ 12927 51
+ 12926 13219
+ 13201 51
+ 12942 13221
= 13222 12951
= 13221 1
+ 1369 12934
+ 3832 309
= 13226 12967
spec 12959 51 12960
spec 13227 3468 13228
+ 1369 13165
+ 3832 13168
= 13231 12953
refl 13230
law 13233
subst 13232 13165 12934 13166 13234
+ 13201 1
+ 3832 12988
= 13236 13237
+ 3837 5
+ 13239 1
= 13240 12956
all 13241
spec 23 1369 1577
spec 13242 3468 13243
spec 13238 51 13244
subst 13224 13230 13225 13235 13245
subst 13224 13225 13205 13229 13246
refl 13220
law 13248
subst 13223 13219 13205 13247 13249
+ 13202 1
+ 12942 13236
= 13251 13252
+ 13210 5
+ 13254 1
= 13255 13211
all 13256
spec 23 12926 1577
spec 13257 12927 13258
spec 13253 51 13259
subst 13204 13220 13206 13250 13260
subst 13204 13206 12929 13218 13261
s 12928
= 1 13203
+ 12928 0
s 13265
+ 13202 0
s 13267
= 13268 198
add0 12928
law 13270
refl 13266
law 13272
subst 13269 13265 12928 13271 13273
addS 12928 0
law 13275
subst 13204 13266 13263 13274 13276
refl 13200
law 13278
subst 13264 13200 13263 13277 13279
= 12922 198
= 12921 1
* 1 3468
+ 13283 5
+ 1 13284
* 17 13285
* 5 4521
+ 13287 17
+ 5 13288
* 117 13289
= 13290 1
* 17 13284
+ 70 13292
* 117 13288
+ 153 13294
= 13295 1
+ 1369 13292
+ 3832 13294
= 13298 12953
= 13294 1
* 17 13283
+ 13301 69
* 117 13287
+ 13303 426
= 13304 1
+ 12926 69
+ 12942 426
= 13307 12951
refl 13306
law 13309
subst 13308 69 3468 13188 13310
+ 1 426
= 13304 13312
= 13303 1
* 17 3468
* 1 13315
* 5 12329
= 13317 59
= 12329 1
* 3468 17
spec 13057 17 13058
* 69 17
= 12335 1048
refl 13322
law 13324
subst 13323 69 3468 13188 13325
= 1 12335
* 117 70
= 1225 13328
spec 11896 5 11897
spec 13329 17 13330
subst 13327 13322 13315 13331 13325
subst 13319 13322 13320 13326 13332
subst 13319 13320 12925 13321 13333
refl 13316
law 13335
subst 13318 13315 12925 13334 13336
* 1369 3468
spec 13035 3468 13036
* 70 3468
* 153 4521
= 13341 11654
refl 13340
law 13343
subst 13342 70 1369 13043 13344
= 1 13341
spec 5108 3468 13048
subst 13346 13340 13301 13347 13344
subst 13314 13340 13338 13345 13348
subst 13314 13338 13316 13339 13349
subst 13314 13316 12926 13337 13350
refl 13302
law 13352
subst 13313 13301 12926 13351 13353
subst 13305 13306 12940 13311 13354
+ 13287 1
* 117 13356
+ 13303 331
= 13357 13358
spec 11866 13283 11867
spec 13359 5 13360
subst 13300 13302 12940 13355 13361
refl 13297
law 13363
subst 13299 13292 12940 13362 13364
+ 1 13294
= 13295 13366
refl 13293
law 13368
subst 13367 70 1369 13043 13369
subst 13296 13297 12946 13365 13370
spec 11866 1 11867
spec 11072 13284 13372
subst 13291 13293 12946 13371 13373
subst 13291 12946 12928 12962 13374
= 12921 331
= 12920 1
+ 13284 1
+ 13288 5
= 13379 1
+ 13283 13
+ 13287 8
+ 5 13356
= 13382 13383
* 17 5090
+ 13385 8
+ 13385 1
+ 5 13387
= 13386 13388
all 13389
spec 34 13283 1577
spec 13390 1 13391
spec 13384 5 13392
+ 13283 8
+ 13287 18
= 13395 13356
refl 13394
law 13397
subst 13396 8 13 11254 13398
+ 13288 1
+ 13287 25
= 13400 13401
+ 13385 5
+ 13403 1
= 13404 13386
all 13405
spec 23 13283 1577
spec 13406 5 13407
spec 13402 1 13408
subst 13380 13394 13381 13399 13409
subst 13380 13381 13285 13393 13410
= 12920 13
= 12919 1
* 5 12935
* 17 3833
= 13415 1
+ 5 13283
spec 10392 13283 10393
* 5 1369
+ 11056 13419
* 17 3832
+ 11059 13421
= 13422 1
+ 5 13419
+ 17 13421
= 13425 25
= 13421 1
* 64 17
spec 11966 17 11967
* 59 17
* 69 117
= 13431 1048
refl 13430
law 13433
subst 13432 59 64 13016 13434
= 1 13431
spec 84 17 13021
subst 13436 13430 13419 13437 13434
subst 13427 13430 13428 13435 13438
subst 13427 13428 13283 13429 13439
refl 13424
law 13441
subst 13426 13419 13283 13440 13442
+ 1 13421
= 13422 13444
refl 13420
law 13446
subst 13445 11056 5 5723 13447
subst 13423 13424 13417 13443 13448
spec 11088 1369 11089
subst 13416 13420 13417 13449 13450
subst 13416 13417 13284 13418 13451
= 12919 70
refl 480
law 13454
subst 13453 479 12935 13158 13455
subst 13413 13414 13284 13452 13456
refl 481
law 13458
subst 13412 480 13284 13457 13459
subst 13377 13378 13285 13411 13460
refl 482
law 13462
subst 13376 481 13285 13461 13463
subst 13282 13286 12928 13375 13464
refl 483
law 13466
subst 13281 482 12928 13465 13467
subst 12923 13263 13200 13280 13468
subst 12923 13200 12929 13262 13469
subst 12923 12929 485 13199 13470
gen 13471
gen 13472
gen 13473
mp 489 12918 13474
intro 13475
* 7682 5
* 8300 1
s 13478
= 13477 13479
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
all 13484
imp 13485 89
= 58 272
imp 13487 89
all 13488
spec 9101 198 1577
spec 313 1 1577
mp 313 13490 13491
= 118 132
imp 13493 89
all 13494
imp 13495 89
imp 712 191
imp 8952 13497
spec 2841 17 2842
spec 13498 117 13499
+ 198 5
= 13501 17
spec 498 5 1577
+ 6 17
= 13504 1
+ 51 13
+ 173 5
= 1 13507
= 13507 1
+ 5985 5
= 13510 1
+ 51 18
= 13512 309
refl 12463
law 13514
subst 13513 8 13 11254 13515
+ 5985 1
+ 51 25
= 13517 13518
spec 12971 5 12972
spec 13519 1 13520
subst 13511 12463 13506 13516 13521
= 13507 13
= 173 1
spec 10392 51 10393
= 1 6012
= 6012 1
= 6019 198
add0 5
law 13529
refl 3031
law 13531
subst 13528 3030 5 13530 13532
addS 5 0
law 13534
subst 13527 3031 6 13533 13535
refl 3025
law 13537
subst 13526 3025 6 13536 13538
subst 13524 3025 4008 13525 13539
refl 7
law 13541
subst 13523 6 4008 13540 13542
subst 13509 12969 13506 13522 13543
subst 13508 7 13506 13544 13542
+ 309 5
spec 12971 1 12972
spec 12970 5 13547
= 13504 42
refl 13501
law 13550
subst 13549 198 309 3051 13551
subst 13505 13546 13506 13548 13552
subst 13505 13506 7 13545 13553
subst 13505 7 17 1577 13554
mp 13502 13503 13555
intro 13556
mp 500 13500 13557
mp 13496 13558 1577
mp 3728 13492 13559
* 9251 5
s 12841
= 13561 13562
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
* 7682 1
* 7681 7681
* 7681 13571
s 13572
= 13570 13573
imp 13574 89
all 13575
= 309 7681
imp 13577 89
all 13578
imp 13579 89
spec 424 457 1577
= 309 645
imp 13582 89
all 13583
imp 13584 89
imp 322 13585
imp 10580 13586
spec 329 173 1577
spec 13587 272 13588
mp 10576 13589 10611
mp 9148 13590 1577
mp 13580 13581 13591
* 640 767
s 13593
* 13594 5
s 12826
= 13595 13596
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
* 638 9250
* 3758 13604
+ 13605 5
* 9251 13606
= 13607 13562
imp 13608 89
all 13609
imp 13610 89
* 376 7681
* 2284 13612
+ 13613 1
spec 13601 13614 1577
* 7682 13614
* 8300 13613
s 13617
= 13616 13618
spec 13609 13613 1577
= 13607 1
* 7682 13613
+ 13622 13570
* 9251 13605
+ 13624 13561
= 13625 1
+ 13622 13573
* 9250 9250
* 9250 13628
s 13629
+ 13624 13630
= 13631 1
* 590 13613
s 13633
+ 13622 13634
* 8238 13605
s 13636
+ 13624 13637
= 13638 1
+ 7682 590
* 13640 13613
s 13641
+ 9251 8238
* 13643 13605
s 13644
* 1 13605
s 13646
= 13645 13647
= 1 8329
= 8329 1
+ 376 173
* 13651 589
s 13652
+ 638 376
* 13654 596
s 13655
= 13656 1
+ 7681 590
s 13658
= 1 13643
+ 9251 1
+ 9250 1
s 13662
= 13661 13663
spec 11 7681 1577
spec 13664 590 13665
refl 13640
law 13667
subst 13660 13640 13659 13666 13668
= 13656 198
* 13654 1
+ 648 381
= 13671 13672
+ 640 5
* 13674 1
+ 9849 59
= 13675 13676
all 13677
spec 80 376 1577
spec 13678 173 13679
spec 13673 589 13680
refl 13653
law 13682
subst 13670 13652 13658 13681 13683
subst 13657 13659 13640 13669 13684
s 3483
= 8329 13686
+ 376 17
s 13688
= 1 13654
addS 376 17
law 13691
refl 13651
law 13693
subst 13690 13651 13689 13692 13694
= 640 198
+ 638 117
= 1 13697
refl 13688
law 13699
subst 13698 13688 132 1577 13700
refl 638
law 13702
subst 13696 132 13688 13701 13703
subst 11225 13689 13651 13695 13704
refl 8300
law 13706
subst 13687 638 13651 13705 13707
subst 13650 13653 13640 13685 13708
subst 13649 8300 13640 13709 13707
refl 13642
law 13711
subst 13648 13640 8300 13710 13712
+ 13622 13633
s 13714
+ 13624 13636
s 13716
= 13717 198
= 1 13644
* 13643 1
* 9251 1
* 8238 1
+ 13721 13722
= 13720 13723
+ 13594 5
* 13725 1
* 13594 1
+ 13727 59
= 13726 13728
all 13729
spec 80 7682 1577
spec 13730 590 13731
spec 13724 13613 13732
refl 13641
law 13734
subst 13719 13641 13714 13733 13735
refl 13715
law 13737
subst 13718 13714 13641 13736 13738
addS 13622 13633
law 13740
subst 13639 13715 13642 13739 13741
subst 13639 13642 13618 13713 13742
+ 13624 198
= 13631 13744
= 1 13636
= 13636 1
* 173 2284
* 589 13612
* 13748 13749
* 596 13604
* 1 13751
= 13752 13629
* 376 3758
= 1 13754
= 13754 1
* 173 5
* 376 13757
* 376 17
* 638 13759
= 13760 648
refl 13758
law 13762
subst 13761 13757 589 1577 13763
+ 13287 3832
+ 3468 13765
+ 5 13766
= 1 13760
= 13760 1
+ 5 3468
* 3984 13770
* 3986 11658
= 13772 1
+ 13770 13765
+ 11658 1
+ 17 12988
= 13775 13776
spec 10963 3468 10964
spec 13777 13765 13778
* 51 13770
* 117 13770
+ 13780 13781
* 51 11658
* 132 11658
+ 13783 13784
= 13785 1
+ 13770 13781
+ 11658 13784
= 13788 13775
= 13784 1
+ 3832 13287
spec 3840 13287 3841
* 117 3468
+ 153 13793
* 132 4521
+ 151 13795
= 13796 1
+ 3832 13793
+ 3837 13795
= 13799 3838
= 13795 1
* 5 426
* 17 5080
= 13803 70
refl 13802
law 13805
subst 13804 426 4521 12036 13806
* 3832 17
spec 5105 17 5111
* 153 17
* 151 117
= 13811 1048
refl 13810
law 13813
subst 13812 153 3832 3847 13814
= 1 13811
spec 5120 17 5126
subst 13816 13810 13793 13817 13814
subst 13801 13810 13808 13815 13818
subst 13801 13808 13802 13809 13819
subst 13801 13802 13287 13807 13820
refl 13798
law 13822
subst 13800 13793 13287 13821 13823
+ 1 13795
= 13796 13825
refl 13794
law 13827
subst 13826 153 3832 3847 13828
subst 13797 13798 13791 13824 13829
* 132 25
+ 151 1418
= 13831 13832
* 272 8
+ 3094 1273
= 13834 13835
all 13836
spec 74 117 1577
spec 13837 5 13838
spec 13833 3468 13839
subst 13790 13794 13791 13830 13840
subst 13790 13791 13765 13792 13841
refl 13787
law 13843
subst 13789 13781 13765 13842 13844
+ 1 13784
= 13785 13846
= 13783 1
* 51 3468
+ 238 13849
+ 2999 12408
= 13851 1
+ 5 13849
+ 17 12408
= 13854 25
spec 56 3468 1577
refl 13853
law 13857
subst 13855 13849 3468 13856 13858
+ 1 12408
= 13851 13860
refl 13850
law 13862
subst 13861 238 5 4000 13863
subst 13852 13853 13770 13859 13864
spec 12428 3468 12434
subst 13848 13850 13770 13865 13866
refl 13782
law 13868
subst 13847 13780 13770 13867 13869
subst 13786 13787 13774 13845 13870
spec 4007 13770 4014
subst 13773 13782 13774 13871 13872
subst 13773 13774 13767 13779 13873
* 3984 13757
* 3986 13759
= 13876 4005
= 13759 1
* 5985 5
* 3984 17
= 13880 1
+ 238 69
+ 2999 426
= 13883 1
+ 5 69
+ 17 426
= 13886 25
refl 13885
law 13888
subst 13887 69 3468 13188 13889
= 13883 13312
refl 13882
law 13892
subst 13891 238 5 4000 13893
subst 13884 13885 13770 13890 13894
= 12508 12511
spec 4012 17 4013
spec 13896 5 13897
subst 13881 13882 13770 13895 13898
= 13759 1369
refl 13757
law 13901
subst 13900 173 5985 6030 13902
subst 13878 13879 13770 13899 13903
refl 13875
law 13905
subst 13877 13757 13770 13904 13906
* 1 13759
= 13760 13908
subst 13909 376 3984 4043 13763
subst 13769 13875 13771 13907 13910
subst 13769 13771 13767 13874 13911
subst 13768 13758 13767 13912 13763
* 5985 3981
+ 17 3837
* 3984 13915
= 13916 1
+ 3468 13287
+ 3981 13918
+ 4521 13385
+ 13915 13920
= 13921 1
+ 3832 13918
+ 5 13923
+ 3837 13920
+ 17 13925
= 13926 25
= 13925 1
+ 3468 13791
+ 3837 13385
+ 4521 13930
= 13931 12988
refl 13929
law 13933
subst 13932 13791 13765 13792 13934
+ 3837 12988
+ 4521 3838
= 13936 13937
+ 874 8
+ 874 1
+ 5 13940
= 13939 13941
all 13942
spec 34 3832 1577
spec 13943 3468 13944
spec 13938 13287 13945
subst 13928 13929 13766 13935 13946
refl 13924
law 13948
subst 13927 13923 13766 13947 13949
+ 13915 1
+ 17 3838
= 13951 13952
spec 10963 3832 10964
spec 13953 13918 13954
subst 13922 13924 13767 13950 13955
* 51 3981
* 17 3981
+ 13957 13958
* 51 13915
* 117 13915
+ 13960 13961
= 13962 1
+ 3981 13958
+ 13915 13961
= 13965 13951
= 13961 1
+ 69 13421
* 117 3837
+ 426 13969
= 13970 1
+ 3468 13421
+ 4521 13969
= 13973 12988
= 13969 1
* 3468 117
spec 13057 117 13058
* 426 132
= 13978 3844
refl 13431
law 13980
subst 13979 69 3468 13188 13981
= 1 13978
spec 13329 117 13330
subst 13983 13431 13421 13984 13981
subst 13975 13431 13976 13982 13985
subst 13975 13976 13287 13977 13986
refl 13972
law 13988
subst 13974 13421 13287 13987 13989
+ 1 13969
= 13970 13991
refl 13968
law 13993
subst 13992 69 3468 13188 13994
subst 13971 13972 13918 13990 13995
* 117 25
+ 426 331
= 13997 13998
spec 11866 5 11867
spec 13999 3832 14000
subst 13967 13968 13918 13996 14001
refl 13964
law 14003
subst 13966 13958 13918 14002 14004
+ 1 13961
= 13962 14006
= 13960 1
+ 238 13093
* 51 3837
+ 2999 14010
= 14011 1
+ 5 13093
+ 17 14010
= 14014 25
spec 56 3832 1577
refl 14013
law 14017
subst 14015 13093 3832 14016 14018
+ 1 14010
= 14011 14020
refl 14009
law 14022
subst 14021 238 5 4000 14023
subst 14012 14013 3981 14019 14024
spec 12428 3832 12434
subst 14008 14009 3981 14025 14026
refl 13959
law 14028
subst 14007 13957 3981 14027 14029
subst 13963 13964 13919 14005 14030
spec 13896 3981 13897
subst 13917 13959 13919 14031 14032
subst 13917 13919 13767 13956 14033
* 5985 2284
* 3984 3758
= 14036 12508
refl 14035
law 14038
subst 14037 2284 3981 4047 14039
* 1 3758
= 13754 14041
refl 13748
law 14043
subst 14042 173 5985 6030 14044
subst 13756 14035 13914 14040 14045
subst 13756 13914 13767 14034 14046
subst 13756 13767 13758 13913 14047
subst 13756 13758 7681 13764 14048
subst 13755 13748 7681 14049 14044
* 9250 1
= 14051 13629
= 1 13751
= 13751 1
* 589 376
* 14055 7681
* 596 638
* 14057 9250
* 1 9250
= 14058 14059
spec 3484 376 3485
refl 14056
law 14062
subst 14060 14055 7681 14061 14063
= 1 14058
* 14057 1
* 596 648
= 14066 14067
spec 3512 376 3513
spec 14068 7681 14069
subst 14065 14056 13749 14070 14063
subst 14054 14056 13571 14064 14071
refl 13749
law 14073
subst 14053 13749 13571 14072 14074
refl 13572
law 14076
subst 14052 13571 13749 14075 14077
subst 13753 7681 13748 14050 14078
* 3758 1
* 8238 14080
* 13754 1762
= 14081 14082
* 8284 59
* 645 1838
= 14084 14085
all 14086
* 6615 59
* 1021 70
= 14088 14089
all 14090
all 14091
spec 432 173 1577
spec 14092 589 14093
spec 14087 2284 14094
spec 14083 13612 14095
subst 13747 13750 13572 14079 14096
refl 13633
law 14098
subst 13746 13633 13572 14097 14099
refl 13627
law 14101
subst 13745 13572 13633 14100 14102
subst 13632 13635 13618 13743 14103
+ 13624 1
= 13625 14105
refl 13623
law 14107
subst 14106 13570 13573 1577 14108
subst 13626 13627 13618 14104 14109
+ 13605 1
* 9251 14111
+ 13624 13721
= 14112 14113
* 13594 8
+ 13595 13727
= 14115 14116
all 14117
spec 74 7682 1577
spec 14118 13613 14119
spec 14114 1 14120
subst 13621 13623 13618 14110 14121
mp 13619 13620 14122
intro 14123
mp 13611 13615 14124
intro 14125
mp 13603 1577 14126
intro 14127
gen 14128
mp 13576 13592 14129
intro 14130
dne 14131
mp 13569 1577 14132
intro 14133
gen 14134
mp 13489 13560 14135
intro 14136
dne 14137
mp 13486 1577 14138
intro 14139
gen 14140
mp 455 1577 14141
intro 14142
dne 14143
intro 14144
intro 14145
intro 14146
intro 14147
gen 14148
gen 14149
gen 14150
gen 14151
mp 478 13476 14152
intro 14153
* 5080 69
= 14155 1
* 117 83
* 117 69
* 132 14158
= 14159 1
* 117 11965
* 151 153
= 1 14162
spec 5120 70 5126
refl 428
law 14165
subst 14163 428 14161 14164 14166
= 14159 1418
= 14158 1
* 17 153
= 1 14170
= 14170 1
= 14170 70
refl 11965
law 14174
subst 14173 70 1369 13043 14175
subst 14172 13419 13283 13440 14176
subst 14171 11965 13283 14177 14175
* 17 64
= 13793 1
* 1 69
= 13802 59
refl 14181
law 14183
subst 14182 69 3468 13188 14184
* 1369 5
spec 13035 5 13036
* 70 5
= 13810 1369
refl 14188
law 14190
subst 14189 70 1369 13043 14191
= 1 13810
spec 5108 5 13048
subst 14193 14188 14179 14194 14191
subst 14180 14188 14186 14192 14195
subst 14180 14186 14181 14187 14196
subst 14180 14181 13283 14185 14197
= 14158 331
refl 83
law 14200
subst 14199 59 64 13016 14201
subst 14169 14179 13283 14198 14202
subst 14169 13283 11965 14178 14203
refl 14157
law 14205
subst 14168 83 11965 14204 14206
subst 14160 14161 428 14167 14207
spec 12344 59 12345
subst 14156 14157 428 14208 14209
gen 14210
gen 14211
gen 14212
gen 14213
mp 433 14154 14214
intro 14215
spec 415 1 1577
mp 322 14217 1577
* 173 1
* 17 12924
s 14220
= 14219 14221
imp 14222 89
all 14223
imp 14224 89
s 59
* 6 14226
= 14227 419
spec 14223 14226 1577
s 64
* 198 14230
* 1 1
* 1 14232
s 14233
= 14231 14234
subst 4546 5 198 1577 4548
* 6 5
s 14237
* 7917 14238
= 14239 1
+ 14232 14233
+ 14232 14241
+ 14232 14242
+ 1 14243
+ 1 14244
+ 1 14245
+ 51 14246
+ 51 14247
* 198 198
* 198 14249
s 14250
* 6 6
* 6 14252
s 14253
= 1 14254
= 14254 1
+ 14247 51
+ 417 418
+ 417 14258
+ 417 14259
+ 5 14260
+ 5 14261
+ 5 14262
+ 51 14263
+ 14264 51
= 14265 1
+ 14246 51
+ 51 14267
+ 14263 51
+ 51 14269
= 14270 309
= 14269 1
+ 51 14245
+ 1 14273
spec 12464 14245 12466
+ 14245 51
+ 1 14276
+ 14262 51
+ 5 14278
= 14279 8
= 14278 1
+ 51 14244
+ 1 14282
spec 12464 14244 12466
+ 14244 51
+ 1 14285
+ 14261 51
+ 5 14287
= 14288 8
= 14287 1
+ 51 14243
+ 1 14291
spec 12464 14243 12466
+ 14243 51
+ 1 14294
+ 14260 51
+ 5 14296
= 14297 8
= 14296 1
+ 51 14242
+ 14232 14300
+ 417 309
+ 417 1
+ 51 14303
= 14302 14304
+ 12924 8
+ 12924 1
+ 5 14307
= 14306 14308
all 14309
spec 34 14232 1577
spec 14310 51 14311
spec 14305 14242 14312
+ 14242 51
+ 14232 14314
+ 14259 51
+ 417 14316
= 14317 14303
= 14316 1
+ 51 14241
+ 14232 14320
spec 14305 14241 14312
+ 14241 51
+ 14232 14323
+ 14258 51
+ 417 14325
= 14326 14303
= 14325 1
+ 51 14233
+ 14232 14329
spec 14305 14233 14312
+ 14233 51
+ 14232 14332
+ 418 51
+ 417 14334
= 14335 14303
+ 418 1
+ 1 418
= 14337 14338
spec 15 14233 1577
spec 14339 51 14340
refl 14333
law 14342
subst 14336 14332 14329 14341 14343
+ 14258 1
+ 417 14337
= 14345 14346
+ 12924 5
+ 14348 1
= 14349 14306
all 14350
spec 23 14232 1577
spec 14351 14233 14352
spec 14347 51 14353
subst 14328 14333 14330 14344 14354
subst 14328 14330 14320 14331 14355
refl 14324
law 14357
subst 14327 14323 14320 14356 14358
+ 14259 1
+ 417 14345
= 14360 14361
spec 14351 14241 14352
spec 14362 51 14363
subst 14319 14324 14321 14359 14364
subst 14319 14321 14300 14322 14365
refl 14315
law 14367
subst 14318 14314 14300 14366 14368
+ 14260 1
+ 417 14360
= 14370 14371
spec 14351 14242 14352
spec 14372 51 14373
subst 14299 14315 14301 14369 14374
subst 14299 14301 14291 14313 14375
refl 14295
law 14377
subst 14298 14294 14291 14376 14378
+ 14261 1
+ 5 14370
= 14380 14381
spec 22 14243 11005
spec 14382 51 14383
subst 14290 14295 14292 14379 14384
subst 14290 14292 14282 14293 14385
refl 14286
law 14387
subst 14289 14285 14282 14386 14388
+ 14262 1
+ 5 14380
= 14390 14391
spec 22 14244 11005
spec 14392 51 14393
subst 14281 14286 14283 14389 14394
subst 14281 14283 14273 14284 14395
refl 14277
law 14397
subst 14280 14276 14273 14396 14398
+ 14263 1
+ 5 14390
= 14400 14401
spec 22 14245 11005
spec 14402 51 14403
subst 14272 14277 14274 14399 14404
subst 14272 14274 14247 14275 14405
refl 14268
law 14407
subst 14271 14267 14247 14406 14408
+ 14264 1
+ 51 14400
= 14410 14411
spec 12971 14246 12972
spec 14412 51 14413
subst 14266 14268 14248 14409 14414
s 14247
= 1 14265
+ 14247 0
s 14418
+ 14264 0
s 14420
= 14421 198
add0 14247
law 14423
refl 14419
law 14425
subst 14422 14418 14247 14424 14426
addS 14247 0
law 14428
subst 14266 14419 14416 14427 14429
refl 14257
law 14431
subst 14417 14257 14416 14430 14432
= 14254 198
= 14253 1
+ 1 14232
+ 1 14436
+ 51 14437
* 309 14438
+ 5 417
+ 5 14440
+ 51 14441
* 4008 14442
= 14443 1
+ 1 14242
+ 14438 14445
+ 5 14259
+ 14442 14447
= 14448 1
+ 14437 14445
+ 51 14450
+ 14441 14447
+ 51 14452
= 14453 309
= 14452 1
+ 14436 14445
+ 1 14456
+ 14440 14447
+ 5 14458
= 14459 8
= 14458 1
+ 14232 14445
+ 1 14462
+ 417 14447
+ 5 14464
= 14465 8
+ 417 8
+ 5 14303
= 14467 14468
spec 14310 1 14311
spec 14469 14242 14470
refl 14463
law 14472
subst 14466 14462 14244 14471 14473
+ 14440 1
= 14475 14468
spec 22 14232 11005
spec 14476 14445 14477
subst 14461 14463 14245 14474 14478
refl 14457
law 14480
subst 14460 14456 14245 14479 14481
+ 14441 1
+ 5 14475
= 14483 14484
spec 22 14436 11005
spec 14485 14445 14486
subst 14455 14457 14246 14482 14487
refl 14451
law 14489
subst 14454 14450 14246 14488 14490
+ 14442 1
+ 51 14483
= 14492 14493
spec 12971 14437 12972
spec 14494 14445 14495
subst 14449 14451 14247 14491 14496
* 51 14438
* 1 14438
+ 14498 14499
* 51 14442
* 5 14442
+ 14501 14502
= 14503 1
+ 14438 14499
+ 14442 14502
= 14506 14492
= 14502 1
* 1 14437
+ 52 14509
* 5 14441
+ 11056 14511
= 14512 1
+ 1 14509
+ 5 14511
= 14515 8
= 14511 1
* 1 14436
+ 14232 14518
* 5 14440
+ 417 14520
= 14521 14303
* 5 8
+ 417 59
= 14523 14524
spec 73 1 11109
spec 14525 14232 14526
refl 14519
law 14528
subst 14522 14518 14241 14527 14529
spec 14525 14436 14526
subst 14517 14519 14242 14530 14531
refl 14514
law 14533
subst 14516 14509 14242 14532 14534
+ 1 14511
= 14512 14536
refl 14510
law 14538
subst 14537 52 1 11117 14539
subst 14513 14514 14445 14535 14540
spec 11124 14437 11125
subst 14508 14510 14445 14541 14542
refl 14505
law 14544
subst 14507 14499 14445 14543 14545
+ 1 14502
= 14503 14547
= 14501 1
* 51 14437
+ 13090 14550
* 51 14441
+ 13090 14552
= 14553 1
+ 51 14550
+ 51 14552
= 14556 309
= 14552 1
* 51 14436
+ 55 14559
* 51 14440
+ 238 14561
= 14562 1
+ 1 14559
+ 5 14561
= 14565 8
= 14561 1
* 51 14232
+ 55 14568
* 51 417
+ 238 14570
= 14571 1
+ 1 14568
+ 5 14570
= 14574 8
spec 56 14232 1577
refl 14573
law 14577
subst 14575 14568 14232 14576 14578
+ 1 14570
= 14571 14580
refl 14569
law 14582
subst 14581 55 1 2943 14583
subst 14572 14573 14436 14579 14584
spec 12432 1 12433
spec 12431 14232 14586
subst 14567 14569 14436 14585 14587
refl 14564
law 14589
subst 14566 14559 14436 14588 14590
+ 1 14561
= 14562 14592
refl 14560
law 14594
subst 14593 55 1 2943 14595
subst 14563 14564 14437 14591 14596
spec 12431 14436 14586
subst 14558 14560 14437 14597 14598
refl 14555
law 14600
subst 14557 14550 14437 14599 14601
+ 1 14552
= 14553 14603
refl 14551
law 14605
subst 14604 13090 51 13105 14606
subst 14554 14555 14438 14602 14607
spec 13112 14437 13113
subst 14549 14551 14438 14608 14609
refl 14500
law 14611
subst 14548 14498 14438 14610 14612
subst 14504 14505 14446 14546 14613
spec 4012 1 4013
spec 4011 14438 14615
subst 14444 14500 14446 14614 14616
subst 14444 14446 14247 14497 14617
* 309 14249
* 4008 14252
= 14620 4009
= 14252 1
* 309 309
* 4008 4008
= 14624 1
+ 309 14436
spec 12970 14436 13547
* 1 309
+ 13110 14628
* 51 4008
* 5 4008
+ 14630 14631
= 14632 1
+ 309 14628
+ 4008 14631
= 14635 12969
= 14631 1
+ 52 14232
+ 11056 417
+ 1 417
= 14639 14640
refl 14638
law 14642
subst 14641 52 1 11117 14643
spec 11124 1 11125
subst 14637 14638 14436 14644 14645
refl 14634
law 14647
subst 14636 14628 14436 14646 14648
+ 1 14631
= 14632 14650
= 14630 1
+ 13090 238
= 14653 1
+ 51 55
+ 51 238
= 14656 309
refl 14655
law 14658
subst 14657 55 1 2943 14659
+ 1 238
= 14653 14661
refl 13111
law 14663
subst 14662 13090 51 13105 14664
subst 14654 14655 309 14660 14665
spec 13112 1 13113
subst 14652 13111 309 14666 14667
refl 14629
law 14669
subst 14651 13110 309 14668 14670
subst 14633 14634 14626 14649 14671
spec 4011 309 14615
subst 14625 14629 14626 14672 14673
subst 14625 14626 14438 14627 14674
* 309 198
* 4008 6
= 14677 4009
refl 14676
law 14679
subst 14678 198 309 3051 14680
* 1 6
= 14252 14682
refl 14249
law 14684
subst 14683 198 309 3051 14685
subst 14622 14676 14623 14681 14686
subst 14622 14623 14438 14675 14687
refl 14619
law 14689
subst 14621 14249 14438 14688 14690
* 1 14252
= 14253 14692
refl 14250
law 14694
subst 14693 198 309 3051 14695
subst 14435 14619 14439 14691 14696
subst 14435 14439 14247 14618 14697
refl 14251
law 14699
subst 14434 14250 14247 14698 14700
subst 14256 14416 14257 14433 14701
subst 14256 14257 14248 14415 14702
subst 14255 14251 14248 14703 14700
+ 51 309
+ 51 14436
* 14705 14706
+ 51 4008
+ 51 14440
* 14708 14709
= 14710 1
+ 1 14445
+ 51 14712
+ 14706 14713
+ 5 14447
+ 51 14715
+ 14709 14716
= 14717 1
+ 14436 14713
+ 51 14719
+ 14440 14716
+ 51 14721
= 14722 309
= 14721 1
+ 14232 14713
+ 1 14725
+ 417 14716
+ 5 14727
= 14728 8
= 14727 1
+ 14232 14712
+ 51 14731
+ 417 14715
+ 51 14733
= 14734 309
= 14733 1
spec 14469 14445 14470
subst 14736 14463 14245 14474 14737
refl 14732
law 14739
subst 14735 14731 14245 14738 14740
spec 14305 14712 14312
subst 14730 14732 14273 14741 14742
refl 14726
law 14744
subst 14729 14725 14273 14743 14745
spec 14476 14713 14477
subst 14724 14726 14274 14746 14747
subst 14724 14274 14247 14275 14748
refl 14720
law 14750
subst 14723 14719 14247 14749 14751
+ 14709 1
+ 51 14475
= 14753 14754
spec 12971 14436 12972
spec 14755 14713 14756
subst 14718 14720 14248 14752 14757
* 51 14706
* 309 14706
+ 14759 14760
* 51 14709
* 4008 14709
+ 14762 14763
= 14764 1
+ 14706 14760
+ 14709 14763
= 14767 14753
= 14763 1
+ 1 14241
+ 14706 14770
+ 5 14258
+ 14709 14772
= 14773 1
+ 14436 14770
+ 51 14775
+ 14440 14772
+ 51 14777
= 14778 309
= 14777 1
+ 14232 14770
+ 1 14781
+ 417 14772
+ 5 14783
= 14784 8
spec 14469 14241 14470
refl 14782
law 14787
subst 14785 14781 14445 14786 14788
spec 14476 14770 14477
subst 14780 14782 14712 14789 14790
refl 14776
law 14792
subst 14779 14775 14712 14791 14793
spec 14755 14770 14756
subst 14774 14776 14713 14794 14795
* 1 14706
+ 14759 14797
* 5 14709
+ 14762 14799
= 14800 1
+ 14706 14797
+ 14709 14799
= 14803 14753
= 14799 1
+ 52 14518
+ 11056 14520
= 14807 1
+ 1 14518
+ 5 14520
= 14810 8
refl 14809
law 14812
subst 14811 14518 14241 14527 14813
+ 1 14520
= 14807 14815
refl 14806
law 14817
subst 14816 52 1 11117 14818
subst 14808 14809 14770 14814 14819
spec 11124 14436 11125
subst 14805 14806 14770 14820 14821
refl 14802
law 14823
subst 14804 14797 14770 14822 14824
+ 1 14799
= 14800 14826
= 14762 1
+ 13090 14559
+ 13090 14561
= 14830 1
+ 51 14559
+ 51 14561
= 14833 309
refl 14832
law 14835
subst 14834 14559 14436 14588 14836
= 14830 14592
refl 14829
law 14839
subst 14838 13090 51 13105 14840
subst 14831 14832 14706 14837 14841
spec 13112 14436 13113
subst 14828 14829 14706 14842 14843
refl 14798
law 14845
subst 14827 14759 14706 14844 14846
subst 14801 14802 14771 14825 14847
spec 4011 14706 14615
subst 14769 14798 14771 14848 14849
subst 14769 14771 14713 14796 14850
refl 14766
law 14852
subst 14768 14760 14713 14851 14853
+ 1 14763
= 14764 14855
refl 14761
law 14857
subst 14856 14759 14706 14844 14858
subst 14765 14766 14714 14854 14859
* 14708 1
+ 55 4009
= 14861 14862
spec 4012 309 4013
spec 14863 14706 14864
subst 14711 14761 14714 14860 14865
subst 14711 14714 14248 14758 14866
* 198 1
s 14868
* 14705 14869
* 14708 14238
= 14871 14861
= 14238 1
+ 14436 51
+ 14440 51
= 14875 1
+ 51 14232
+ 1 14877
spec 12464 14232 12466
+ 14232 51
+ 1 14880
+ 417 51
+ 5 14882
= 14883 8
= 14303 14640
spec 15 14232 1577
spec 14885 51 14886
refl 14881
law 14888
subst 14884 14880 14877 14887 14889
spec 14476 51 14477
subst 14876 14881 14878 14890 14891
subst 14876 14878 14706 14879 14892
s 14436
= 1 14875
+ 14436 0
s 14896
+ 14440 0
s 14898
= 14899 198
add0 14436
law 14901
refl 14897
law 14903
subst 14900 14896 14436 14902 14904
addS 14436 0
law 14906
subst 14876 14897 14894 14905 14907
refl 14874
law 14909
subst 14895 14874 14894 14908 14910
= 14238 198
= 14237 1
* 309 1
* 4008 5
= 14915 1
+ 55 14232
+ 238 417
= 14918 14640
refl 14917
law 14920
subst 14919 55 1 2943 14921
spec 4011 1 14615
subst 14916 14917 14436 14922 14923
= 14237 64
refl 14868
law 14926
subst 14925 198 309 3051 14927
subst 14913 14914 14436 14924 14928
refl 14869
law 14930
subst 14912 14868 14436 14929 14931
subst 14873 14894 14874 14911 14932
subst 14873 14874 14706 14893 14933
refl 14870
law 14935
subst 14872 14869 14706 14934 14936
* 1 14238
= 14239 14938
s 198
= 7917 1
+ 309 51
+ 4008 51
= 14943 1
+ 51 3022
+ 51 3025
= 14946 309
refl 14945
law 14948
subst 14947 3022 309 3024 14949
spec 12970 51 13547
subst 14944 14945 14705 14950 14951
s 309
= 1 14943
+ 309 0
s 14955
+ 4008 0
s 14957
= 14958 198
add0 309
law 14960
refl 14956
law 14962
subst 14959 14955 309 14961 14963
addS 309 0
law 14965
subst 14944 14956 14953 14964 14966
refl 14942
law 14968
subst 14954 14942 14953 14967 14969
= 7917 198
refl 14940
law 14972
subst 14971 198 309 3051 14973
subst 14941 14953 14942 14970 14974
subst 14941 14942 14705 14952 14975
* 14940 14869
refl 14977
law 14978
subst 14939 14940 14705 14976 14979
subst 14240 14870 14707 14937 14980
subst 14240 14707 14248 14867 14981
subst 14240 14248 14251 14704 14982
subst 14235 198 5 14236 14983
mp 14228 14229 14984
intro 14985
mp 14225 1577 14986
intro 14987
gen 14988
mp 201 14218 14989
intro 14990
dne 14991
intro 14992
gen 14993
mp 425 14216 14994
intro 14995
spec 203 1 1577
imp 322 3136
spec 194 0 1577
spec 14998 1 14999
mp 322 15000 1577
mp 3135 15001 3143
intro 15002
mp 197 14997 15003
intro 15004
gen 15005
mp 416 14996 15006
intro 15007
imp 403 89
all 15009
= 9643 17
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 693 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
* 198 5
spec 393 15021 1577
spec 15020 17 15022
imp 701 89
all 15024
imp 15025 89
spec 15024 1 1577
imp 9650 701
* 458 1
+ 15029 5
= 15030 589
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
imp 7406 15035
imp 15036 89
imp 15037 7415
all 15038
= 396 596
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
imp 262 15044
imp 15045 89
= 596 264
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 262 15051
imp 15052 89
imp 15046 15053
all 15054
all 15055
spec 407 117 1577
spec 15056 17 15057
spec 15039 5 15058
spec 15028 1 15059
mp 403 15060 1577
mp 271 15027 15061
intro 15062
mp 15026 1577 15063
intro 15064
gen 15065
mp 15010 15023 15066
intro 15067
dne 15068
gen 15069
gen 15070
gen 15071
mp 414 15008 15072
intro 15073
mp 402 1577 9789
intro 15075
dne 15076
mp 262 1577 15077
mp 400 1577 1577
intro 15079
intro 15080
mp 402 1577 15081
intro 15082
dne 15083
spec 541 1 1577
= 1 9802
subst 15086 396 132 1577 9812
subst 3530 396 264 9813 15087
mp 265 15085 15088
intro 15089
mp 543 1577 15090
intro 15091
gen 15092
mp 399 15084 15093
intro 15094
dne 15095
mp 268 15078 15096
intro 15097
intro 15098
gen 15099
gen 15100
gen 15101
gen 15102
mp 408 15074 15103
intro 15104
= 382 173
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
imp 380 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
imp 392 15115
all 15116
+ 14219 5
= 15118 0
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
imp 2808 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
ind 392
+ 58 0
= 15130 0
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
imp 313 15135
imp 15136 89
spec 15126 0 1577
mp 313 1577 13491
* 198 0
+ 15140 0
= 15141 0
spec 15132 0 1577
* 6 0
+ 15144 0
= 15145 1
mul0 198
law 15147
add0 15140
law 15149
subst 15146 15140 0 15148 15150
mp 15142 15143 15151
intro 15152
mp 15134 15139 15153
intro 15154
mp 15137 15138 15155
intro 15156
mp 15128 15129 15157
+ 648 5
= 15159 376
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
imp 12602 15164
imp 15165 89
imp 15166 89
all 15167
imp 15168 89
mp 386 1577 1577
intro 15170
intro 15171
mp 388 1577 15172
intro 15173
dne 15174
+ 9849 5
= 15176 638
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
imp 12689 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
= 6 376
imp 15187 89
= 7620 638
imp 15189 89
all 15190
imp 15191 89
+ 648 173
= 15193 376
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
imp 15192 15198
imp 15199 89
spec 15184 6 1577
imp 13524 89
= 7625 5
imp 15203 89
all 15204
imp 15205 89
imp 15202 15206
imp 2838 15207
spec 215 6 1577
spec 15208 376 15209
mp 8973 15210 1577
mp 15188 15211 1577
mp 15192 1577 15212
+ 381 6
= 15214 173
spec 15195 1 1577
+ 645 173
= 15217 1
s 382
s 9834
= 15220 198
refl 15219
law 15222
subst 15221 382 17 1577 15223
addS 381 5
law 15225
subst 15218 15219 173 15224 15226
mp 15215 15216 15227
intro 15228
mp 15197 15213 15229
intro 15230
mp 15200 15201 15231
intro 15232
mp 15186 1577 15233
intro 15234
+ 648 0
= 15236 376
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
imp 10580 15241
imp 15242 89
spec 15184 0 1577
spec 313 117 1577
mp 10580 1577 15245
* 376 198
+ 15247 0
= 15248 173
spec 15238 198 1577
+ 10274 0
= 15251 1
+ 381 376
= 10116 1
+ 64 1
+ 64 173
= 15255 15256
= 1 638
= 1 173
refl 6
law 15260
subst 15259 6 376 1577 15261
refl 376
law 15263
subst 15258 376 6 15262 15264
+ 58 6
refl 15266
law 15267
subst 15257 6 376 15265 15268
subst 15254 15214 173 15227 15269
mulS 376 1
law 15271
add0 15247
law 15273
subst 15252 15247 15253 15272 15274
subst 15252 15253 173 15270 15275
mp 15249 15250 15276
intro 15277
mp 15240 15246 15278
intro 15279
mp 15243 15244 15280
intro 15281
mp 15186 1577 15282
intro 15283
mp 15188 15235 15284
intro 15285
dne 15286
mp 15186 1577 15287
intro 15288
gen 15289
mp 385 15175 15290
intro 15291
dne 15292
intro 15293
mp 388 1577 10007
intro 15295
dne 15296
mp 380 15294 15297
mp 15169 1577 15298
intro 15299
gen 15300
mp 391 1577 15301
intro 15302
dne 15303
intro 15304
gen 15305
mp 15117 15158 15306
gen 15307
mp 394 15105 15308
intro 15309
= 8 376
imp 15311 89
all 15312
imp 15313 89
imp 15314 361
imp 322 15315
all 15316
imp 15317 365
imp 15318 89
imp 15319 89
imp 322 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
imp 373 15325
all 15326
imp 221 89
all 15328
imp 15329 89
imp 15330 361
imp 322 15331
all 15332
imp 15333 205
imp 15334 89
imp 15335 89
imp 322 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
ind 373
= 59 173
imp 15343 89
all 15344
imp 15345 89
imp 15330 15346
imp 322 15347
all 15348
imp 107 89
imp 15349 15350
imp 15351 89
imp 15352 89
imp 313 15353
imp 15354 89
spec 15339 198 1577
= 309 0
imp 15357 89
all 15358
imp 15359 89
spec 186 0 1577
imp 113 322
imp 318 15362
all 15363
spec 130 51 1577
spec 15364 1 15365
spec 15363 0 15366
mp 322 15367 1577
mp 15330 15368 1577
mp 15360 15361 15369
intro 15370
dne 15371
intro 15372
intro 15373
gen 15374
mp 15349 1577 15375
mp 107 15376 9625
intro 15377
mp 15352 15139 15378
intro 15379
mp 15355 15356 15380
intro 15381
mp 15341 15342 15382
= 8 638
imp 15384 89
all 15385
imp 15386 89
imp 15387 361
imp 322 15388
all 15389
imp 712 89
imp 15390 15391
imp 15392 89
imp 15393 89
imp 322 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
* 5 173
= 309 15400
imp 15401 89
all 15402
imp 15403 89
* 17 376
= 59 15405
imp 15406 89
all 15407
imp 15408 89
imp 15314 15409
imp 322 15410
all 15411
= 118 15400
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 15412 15417
imp 15418 89
imp 15419 89
imp 15404 15420
imp 15421 89
spec 15397 14682 1577
= 309 173
imp 15424 89
all 15425
imp 15426 89
spec 329 1 1577
spec 328 6 15428
mp 322 15429 1577
spec 313 5 1577
mp 15427 15430 15431
mp 15404 1577 15432
imp 15259 89
= 70 117
imp 15435 89
all 15436
imp 15437 89
= 70 153
imp 15439 89
all 15440
imp 15441 89
imp 15438 15442
spec 342 1 1577
spec 341 5 15444
spec 15443 173 15445
imp 441 493
imp 322 15447
spec 15448 1 1577
mp 322 15449 1577
spec 344 17 12807
spec 214 173 10369
mp 15314 15452 1577
mp 15434 15453 1577
mp 380 15451 15454
mp 357 15450 15455
mp 361 15446 15456
mp 15409 1577 15457
intro 15458
= 64 15400
spec 15407 5 1577
= 1369 15405
subst 1582 1 173 1577 1664
* 1 376
= 381 15464
spec 66 173 1577
spec 15465 5 15466
subst 15462 173 1 15463 15467
mp 15460 15461 15468
intro 15469
mp 15409 1577 15470
intro 15471
mp 15434 15459 15472
intro 15473
dne 15474
intro 15475
intro 15476
gen 15477
mp 15412 1577 15478
= 8 15400
imp 15480 89
all 15481
imp 15482 89
spec 8762 1 8763
spec 10525 14682 15484
mp 126 15485 1577
spec 352 1 1577
spec 351 6 15487
mp 15427 15488 15431
mp 15483 15486 15489
mp 15416 15479 15490
intro 15491
mp 15419 15433 15492
intro 15493
mp 15422 15423 15494
intro 15495
intro 15496
mp 126 1577 1577
intro 15498
intro 15499
mp 366 1577 15500
intro 15501
dne 15502
mp 126 15497 15503
intro 15504
mp 364 1577 1577
intro 15506
intro 15507
mp 366 1577 15508
intro 15509
dne 15510
mp 364 15505 15511
intro 15512
mp 367 1577 1577
intro 15514
intro 15515
mp 369 1577 15516
intro 15517
dne 15518
mp 367 15513 15519
intro 15520
mp 369 1577 8930
intro 15522
dne 15523
mp 322 15521 15524
intro 15525
mp 370 15526 1577
mp 15399 1577 15527
intro 15528
gen 15529
mp 372 1577 15530
intro 15531
dne 15532
intro 15533
gen 15534
mp 15327 15383 15535
gen 15536
mp 375 15310 15537
intro 15538
+ 11059 1
= 15540 69
imp 15541 89
all 15542
imp 15543 89
= 25 11059
imp 15545 89
all 15546
imp 15547 89
= 118 11853
imp 15549 89
all 15550
imp 15551 89
+ 11853 1
= 15553 5
imp 15554 89
all 15555
imp 15556 89
imp 15557 126
imp 15552 15558
spec 10526 11056 10527
spec 15559 59 15560
= 5 11056
spec 1579 11056 1580
= 1 11059
refl 11056
law 15565
subst 15564 11056 5 5723 15566
mp 15562 15563 15567
mp 15548 15561 15568
= 15553 153
imp 15570 89
all 15571
imp 15572 89
imp 322 15573
imp 12624 15574
= 152 3055
imp 15576 89
all 15577
imp 15578 89
imp 113 15579
imp 10572 15580
all 15581
= 3070 153
imp 15583 89
all 15584
imp 15585 89
imp 113 15586
imp 2517 15587
all 15588
all 15589
spec 162 5 1577
spec 15590 5 15591
spec 15582 51 15592
spec 15575 1 15593
mp 8965 15594 8967
mp 322 15595 1577
mp 15544 15569 15596
intro 15597
gen 15598
gen 15599
mp 353 15539 15600
intro 15601
+ 6012 1
= 15603 3025
imp 15604 89
all 15605
imp 15606 89
= 6063 18
imp 15608 89
all 15609
imp 15610 89
imp 15611 1319
all 15612
spec 171 5 1577
spec 15613 1 15614
spec 169 51 15615
= 174 3025
imp 15617 89
all 15618
imp 15619 89
= 15603 173
imp 15621 89
all 15622
imp 15623 89
+ 4019 1
= 15625 376
imp 15626 89
all 15627
imp 15628 89
= 15625 5
imp 15630 89
all 15631
imp 15632 89
imp 2838 15633
imp 15629 15634
+ 4024 1
= 15636 17
imp 15637 89
all 15638
imp 15639 89
= 15636 5
imp 15641 89
all 15642
imp 15643 89
imp 113 15644
imp 15640 15645
all 15646
spec 130 3025 1577
spec 15647 6 15648
spec 15635 3022 15649
= 3025 6
imp 13527 15633
spec 115 3025 1577
spec 15652 6 15653
subst 15259 6 4008 13540 15261
subst 13527 4008 6 15655 13525
mp 15651 15654 15656
mp 15624 15650 15657
= 7 3025
imp 15659 89
all 15660
imp 15661 89
= 742 173
imp 15663 89
all 15664
imp 15665 89
imp 191 2838
imp 15666 15667
spec 6819 198 6820
spec 15668 3022 15669
mp 178 15670 1577
= 198 3022
spec 3017 3022 3018
subst 3026 3022 309 3024 3042
subst 3016 309 3022 15674 3051
mp 15672 15673 15675
mp 15662 15671 15676
mp 15620 15658 15677
mp 15607 15616 15678
intro 15679
gen 15680
gen 15681
mp 346 15602 15682
intro 15683
= 1418 426
imp 15685 89
all 15686
imp 15687 89
* 117 64
= 15689 69
spec 15686 64 1577
* 132 3468
= 15692 1
* 331 5
* 3055 17
= 15695 1369
refl 15694
law 15697
subst 15696 331 17 1577 15698
= 1 15695
spec 5935 5 5936
subst 15700 15694 15689 15701 15698
subst 15693 15694 69 15699 15702
mp 15690 15691 15703
intro 15704
mp 15688 1577 15705
intro 15706
gen 15707
mp 334 1577 15708
intro 15709
dne 15710
intro 15711
gen 15712
gen 15713
gen 15714
mp 343 15684 15715
intro 15716
+ 13090 1
= 15718 69
imp 15719 89
all 15720
imp 15721 89
= 309 13090
imp 15723 89
all 15724
imp 15725 89
= 15718 5
imp 15727 89
all 15728
imp 15729 89
imp 15730 322
imp 15726 15731
spec 15364 13090 15365
spec 15732 59 15733
= 51 13090
= 51 1
imp 15736 322
spec 115 51 1577
spec 15737 13090 15738
= 1 13090
refl 13090
law 15741
subst 15740 13090 51 13105 15742
mp 15735 15739 15743
mp 15726 15734 15744
= 15718 153
imp 15746 89
all 15747
imp 15748 89
imp 322 15749
imp 570 15750
= 10591 3055
imp 15752 89
all 15753
imp 15754 89
imp 113 15755
imp 437 15756
all 15757
spec 10606 5 10607
spec 15758 51 15759
spec 15751 1 15760
mp 318 15761 1577
mp 322 15762 1577
mp 15722 15745 15763
intro 15764
intro 15765
gen 15766
gen 15767
mp 330 15717 15768
intro 15769
imp 102 313
spec 180 0 1577
spec 15771 1 15772
mp 102 15773 2846
gen 15774
mp 314 15770 15775
intro 15776
= 51 245
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
imp 243 15782
imp 15783 89
= 51 264
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
imp 262 15789
imp 15790 89
s 5097
+ 15792 1
= 15793 278
imp 15794 89
all 15795
imp 15796 89
+ 283 5097
= 51 15798
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 15797 15803
imp 15804 89
imp 15791 15805
imp 256 15806
all 15807
all 15808
imp 15784 89
imp 15809 15810
imp 15811 89
imp 15812 89
imp 15784 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
spec 305 51 1577
s 13090
= 237 15820
imp 15821 89
all 15822
imp 15823 89
* 1 15820
+ 15825 51
= 51 15826
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
imp 15824 15831
imp 15832 89
* 173 51
s 15834
= 7 15835
imp 15836 89
all 15837
imp 15838 89
* 1 15835
+ 15840 5
= 51 15841
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
imp 15839 15846
imp 15847 89
+ 3853 1
* 276 51
s 15850
= 15849 15851
imp 15852 89
all 15853
imp 15854 89
* 1 15851
+ 15856 3832
= 51 15857
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
imp 15855 15862
imp 15863 89
imp 15848 15864
imp 256 15865
all 15866
all 15867
imp 15833 89
imp 15868 15869
imp 15870 89
imp 15871 89
imp 15833 15872
imp 15873 89
spec 15816 51 1577
+ 236 0
= 15876 15820
spec 15822 0 1577
= 15876 1
+ 51 51
= 1 15820
= 15820 1
= 1 15880
= 15880 1
+ 51 0
s 15885
= 15886 198
add0 51
law 15888
refl 15886
law 15890
subst 15887 15885 51 15889 15891
addS 51 0
law 15893
subst 15884 15886 236 15892 15894
refl 15880
law 15896
subst 15883 15880 236 15895 15897
= 15820 198
refl 15820
law 15900
subst 15899 13090 51 13105 15901
subst 15882 236 15880 15898 15902
subst 15881 15820 15880 15903 15901
+ 15880 0
add0 15880
law 15906
= 15876 3028
refl 15876
law 15909
subst 15908 236 15880 15898 15910
subst 15879 15905 15880 15907 15911
subst 15879 15880 15820 15904 15912
mp 15877 15878 15913
intro 15914
mp 15824 1577 15915
* 0 15820
+ 15917 51
= 51 15918
spec 15828 0 1577
= 1 15918
= 15918 1
+ 0 51
spec 3 51 1577
= 15918 3022
= 15917 1
* 0 15880
spec 49 15880 1577
= 15917 48
refl 15917
law 15930
subst 15929 15820 15880 15903 15931
subst 15926 15927 0 15928 15932
refl 15918
law 15934
subst 15925 15917 0 15933 15935
subst 15922 15923 51 15924 15936
subst 15921 15918 51 15937 15935
mp 15919 15920 15938
intro 15939
mp 15830 15916 15940
intro 15941
mp 15833 1577 15942
mp 15868 1577 9029
mp 15833 15944 15942
intro 15945
mp 15871 15943 15946
intro 15947
mp 15874 15875 15948
intro 15949
mp 15818 15819 15950
intro 15951
gen 15952
mp 308 15777 15953
intro 15954
imp 122 89
= 226 225
= 225 5065
= 17 117
imp 15958 15959
imp 13496 15960
= 5065 226
= 117 5
imp 15962 15963
imp 1319 15964
all 15965
spec 231 5 1577
spec 15966 17 15967
spec 15961 1 15968
imp 15391 441
spec 211 17 1577
spec 15970 5 15971
mp 15956 15972 1577
mp 452 15969 15973
* 117 6
= 1 15975
refl 225
law 15977
subst 15976 225 226 1577 15978
mp 15957 15974 15979
subst 4546 5 17 15980 4548
mp 37 1577 15981
intro 15982
= 5065 225
imp 15984 6490
imp 137 15985
* 132 198
= 15987 226
= 132 5
imp 15988 15989
imp 8759 15990
all 15991
spec 231 17 1577
spec 15992 5 15993
spec 15986 1 15994
mp 122 15995 1577
mp 227 15996 1577
mp 37 1577 15997
intro 15998
mp 15956 15983 15999
intro 16000
dne 16001
intro 16002
gen 16003
gen 16004
gen 16005
mp 235 15955 16006
intro 16007
= 14682 0
= 132 133
= 1 4029
refl 4027
law 16012
subst 16011 4027 117 4033 16013
subst 16010 0 1 3143 16014
subst 6491 118 17 1577 16015
intro 16016
= 15255 0
= 11690 0
imp 16019 196
spec 223 64 1577
spec 16020 1 16021
+ 3468 5
= 16023 1
= 1 15400
mulS 1 5
law 16026
refl 14682
law 16028
subst 16025 14682 15255 16027 16029
subst 16024 14682 0 1577 16030
mp 16018 16022 16031
mp 196 16017 16032
intro 16033
+ 15975 14682
+ 15975 0
= 16035 16036
+ 1 15400
= 16038 3028
= 15400 0
imp 16039 16040
+ 1 15405
= 16042 13
= 15405 5
imp 16043 16044
all 16045
spec 46 14682 1577
spec 16046 0 16047
spec 16041 15975 16048
* 132 173
+ 16050 15400
= 16051 1
* 118 6
* 6062 173
= 16054 1
* 17 6
* 117 173
= 16057 1
+ 16050 0
= 1 16059
add0 15975
law 16061
refl 16036
law 16063
subst 16060 16036 15975 16062 16064
= 1 16050
refl 15975
law 16067
subst 16066 15975 16056 1577 16068
subst 16058 15975 16036 16065 16069
* 1 173
= 16054 16071
refl 16053
law 16073
subst 16072 118 17 1577 16074
subst 16055 16056 16036 16070 16075
+ 3832 117
+ 64 16077
+ 1 16078
= 1 16054
* 6013 4008
+ 5 132
* 16082 5985
= 16083 1
+ 1 64
+ 16085 16077
+ 13770 1
+ 5 11690
= 16087 16088
spec 22 64 11005
spec 16089 16077 16090
* 1 4008
* 117 4008
+ 16092 16093
* 5 5985
* 132 5985
+ 16095 16096
= 16097 1
+ 16085 16093
+ 13770 16096
= 16100 16087
= 16096 1
+ 117 3832
spec 4021 3832 4022
+ 11853 153
* 132 51
+ 16106 151
= 16107 1
+ 117 153
+ 132 151
= 16110 133
refl 16109
law 16112
subst 16111 153 3832 3847 16113
= 16107 3998
spec 53 117 1577
refl 16105
law 16117
subst 16115 11853 117 16116 16118
subst 16108 16109 16103 16114 16119
* 132 309
+ 16106 1418
= 16121 16122
spec 13837 51 13838
spec 16123 5 16124
subst 16102 16105 16103 16120 16125
subst 16102 16103 16077 16104 16126
refl 16099
law 16128
subst 16101 16093 16077 16127 16129
+ 1 16096
= 16097 16131
= 16095 1
+ 52 64
+ 11056 3468
+ 1 3468
= 16135 16136
refl 16134
law 16138
subst 16137 52 1 11117 16139
spec 11124 5 11125
subst 16133 16134 16085 16140 16141
refl 16094
law 16143
subst 16132 16092 16085 16142 16144
subst 16098 16099 16086 16130 16145
* 16082 1
+ 59 1418
= 16147 16148
spec 79 117 11135
spec 16149 4008 16150
subst 16084 16094 16086 16146 16151
subst 16084 16086 16079 16091 16152
* 6013 6
* 16082 173
= 16155 16147
refl 16154
law 16157
subst 16156 6 4008 13540 16158
spec 4021 1 4022
subst 16072 118 6013 16160 16074
subst 16055 16154 16081 16159 16161
subst 16055 16081 16079 16153 16162
subst 16080 16053 16079 16163 16074
+ 16077 16085
+ 3837 132
+ 16166 13770
= 16167 1
+ 64 117
+ 1 16169
+ 3832 16170
+ 3468 132
+ 5 16172
+ 3837 16173
= 16174 1
+ 3832 16169
+ 1 16176
+ 3837 16172
+ 5 16178
= 16179 8
+ 3837 11690
+ 3468 3838
= 16181 16182
spec 13943 64 13944
spec 16183 117 16184
refl 16177
law 16186
subst 16180 16176 16078 16185 16187
spec 13943 1 13944
spec 12958 16169 16189
subst 16175 16177 16079 16188 16190
+ 117 16085
+ 3832 16192
+ 132 13770
+ 3837 16194
= 16195 3838
= 16194 1
+ 117 64
+ 1 16198
+ 132 3468
+ 5 16200
= 16201 8
spec 4021 64 4022
refl 16199
law 16204
subst 16202 16198 16169 16203 16205
spec 6046 64 11460
subst 16197 16199 16170 16206 16207
refl 16193
law 16209
subst 16196 16192 16170 16208 16210
+ 16166 1
+ 3837 133
= 16212 16213
+ 874 5
+ 16215 1
= 16216 13939
all 16217
spec 23 3832 1577
spec 16218 117 16219
spec 16214 16085 16220
subst 16168 16193 16171 16211 16221
subst 16168 16171 16079 16191 16222
+ 16077 14682
+ 16166 15400
= 16225 16212
= 15400 1
= 15400 59
subst 16228 6 4008 13540 16029
subst 16227 16092 16085 16142 16229
refl 16224
law 16231
subst 16226 14682 16085 16230 16232
= 16051 16038
= 16050 1
= 16050 1418
subst 16236 6 4008 13540 16068
subst 16235 16093 16077 16127 16237
refl 16035
law 16239
subst 16234 15975 16077 16238 16240
subst 16052 16224 16165 16233 16241
subst 16052 16165 16079 16223 16242
subst 16052 16079 16053 16164 16243
subst 16052 16053 16036 16076 16244
mp 16037 16049 16245
mp 16009 16034 16246
mp 6490 1577 16247
intro 16248
gen 16249
mp 121 1577 16250
intro 16251
dne 16252
intro 16253
intro 16254
gen 16255
gen 16256
gen 16257
mp 232 16008 16258
intro 16259
+ 5 198
= 16261 0
= 198 0
imp 16262 16263
imp 222 16264
all 16265
= 3028 0
imp 16267 2860
ind 222
mp 16268 16269 2923
= 9 0
nz 8
law 16272
s 18
= 16274 1
+ 17 6
= 1 16276
addS 5 1
law 16278
refl 16261
law 16280
subst 16277 16261 9 16279 16281
subst 16275 16261 0 1577 16282
mp 16271 16273 16283
intro 16284
dne 16285
intro 16286
intro 16287
gen 16288
mp 16266 16270 16289
gen 16290
mp 224 16260 16291
intro 16292
spec 6819 1 6820
spec 2840 5 16294
spec 7904 1 7905
mp 113 16296 1577
mp 192 16297 1577
mp 191 16295 16298
mp 209 16299 1577
mp 9010 9011 16300
intro 16301
dne 16302
intro 16303
intro 16304
gen 16305
gen 16306
mp 220 16293 16307
intro 16308
mp 197 14997 1577
spec 1447 1 1577
+ 638 5
= 16312 1
= 1 138
refl 140
law 16315
subst 16314 140 17 1577 16316
subst 1510 17 140 16317 6501
= 16312 133
+ 51 6013
+ 117 198
+ 132 6
= 1 16322
= 16322 1
+ 132 4008
= 16325 1
+ 51 6062
= 16327 309
refl 6042
law 16329
subst 16328 118 6013 16160 16330
+ 132 309
+ 51 133
= 16332 16333
spec 11452 51 11453
spec 16334 1 16335
subst 16326 6042 16320 16331 16336
= 16322 133
refl 16321
law 16339
subst 16338 198 309 3051 16340
subst 16324 6041 16320 16337 16341
subst 16323 16321 16320 16342 16340
+ 3984 1
+ 3986 5
= 16345 1
+ 3986 1
= 16347 16333
spec 12971 117 12972
spec 16348 1 16349
subst 16346 6042 16320 16331 16350
= 16312 13
refl 742
law 16353
subst 16352 376 3984 4043 16354
subst 16313 16344 16320 16351 16355
subst 16313 16320 16321 16343 16356
subst 16319 198 5 14236 16357
subst 16313 140 17 16318 16358
mp 2831 16311 16359
intro 16360
mp 1449 1577 16361
intro 16362
gen 16363
mp 201 16310 16364
intro 16365
dne 16366
mp 2834 1577 16367
intro 16368
= 117 118
subst 16370 0 1 3143 5761
subst 7102 25 5 1577 16371
mp 37 1577 16372
intro 16373
dne 16374
mp 2834 1577 16375
intro 16376
mp 197 16369 16377
intro 16378
dne 16379
mp 2834 1577 16380
intro 16381
gen 16382
mp 112 1577 16383
intro 16384
dne 16385
intro 16386
intro 16387
gen 16388
gen 16389
mp 216 16309 16390
intro 16391
imp 191 89
= 8 173
imp 16394 89
all 16395
imp 16396 89
imp 16393 16397
all 16398
imp 211 16399
all 16400
imp 102 89
imp 16402 15330
all 16403
ind 211
mp 102 1577 2846
intro 16406
dne 16407
intro 16408
gen 16409
mp 16404 16405 16410
= 25 376
imp 16412 89
all 16413
imp 16414 89
spec 180 1 1577
spec 179 17 16416
spec 15970 1 1577
= 639 6
imp 16419 89
all 16420
imp 16421 89
imp 712 16422
spec 180 17 1577
spec 16423 1 16424
mp 126 16425 1577
subst 6816 198 5 14236 16426
mp 2834 1577 16427
intro 16428
mp 365 16418 16429
mp 357 16417 16430
subst 15387 198 5 14236 16431
mp 16415 1577 16432
intro 16433
gen 16434
mp 201 16310 16435
intro 16436
dne 16437
mp 16397 1577 16438
intro 16439
spec 102 6 1577
subst 15314 0 1 3143 16441
mp 16397 1577 16442
intro 16443
mp 197 16440 16444
intro 16445
dne 16446
intro 16447
gen 16448
intro 16449
gen 16450
mp 16401 16411 16451
mp 212 16392 16452
intro 16453
imp 16263 89
= 6 198
imp 16456 89
all 16457
imp 16458 89
imp 16455 16459
imp 203 16460
all 16461
imp 2860 89
= 0 198
imp 16464 89
all 16465
imp 16466 89
imp 16463 16467
ind 203
mp 2860 1577 2922
intro 16470
dne 16471
intro 16472
mp 16468 16469 16473
= 198 198
spec 16457 1 1577
refl 198
law 16477
mp 16475 16476 16478
intro 16479
intro 16480
intro 16481
gen 16482
mp 16462 16474 16483
mp 204 16454 16484
intro 16485
mp 191 16295 1577
spec 115 1 1577
spec 114 5 16488
subst 4546 5 1 1577 4548
mp 1582 16489 16490
mp 209 16487 16491
mp 9010 9011 16492
intro 16493
intro 16494
gen 16495
gen 16496
mp 195 16486 16497
intro 16498
nz 1
law 16500
= 16261 3030
+ 1 6
= 16503 3028
= 6 0
imp 16504 16505
+ 1 173
= 16507 13
= 173 5
imp 16508 16509
all 16510
spec 46 198 1577
spec 16511 0 16512
spec 16506 5 16513
= 16276 1
= 1 5755
refl 3030
law 16517
subst 16516 3030 5 13530 16518
subst 13509 5 3030 16519 1577
+ 17 4008
= 16521 1
+ 17 309
= 16523 13518
spec 11296 51 11297
spec 16524 1 16525
subst 16522 12463 13506 13516 16526
= 16276 25
subst 16528 198 309 3051 16281
subst 16515 12462 13506 16527 16529
subst 16515 13506 7 13545 16530
subst 16515 7 3030 16520 16531
mp 16502 16514 16532
mp 16263 16501 16533
mp 89 1577 16534
intro 16535
gen 16536
mp 184 1577 16537
intro 16538
dne 16539
intro 16540
gen 16541
mp 187 16499 16542
intro 16543
spec 15664 1 1577
+ 376 5
= 16546 198
= 1 140
refl 25
law 16549
subst 16548 25 5 1577 16550
subst 4546 5 25 16551 4548
= 16546 1
+ 51 42
s 25
s 140
= 1 16556
= 16556 1
+ 42 51
+ 5 117
+ 16560 51
= 16561 1
+ 1 5985
spec 12464 17 12466
+ 1 6012
+ 5 4019
= 16566 8
refl 16565
law 16568
subst 16567 6012 5985 6016 16569
+ 16560 1
= 16571 11294
spec 22 17 11005
spec 16572 51 16573
subst 16562 16565 16563 16570 16574
subst 16562 16563 16554 16564 16575
s 42
= 1 16561
+ 42 0
s 16579
+ 16560 0
s 16581
= 16582 198
add0 42
law 16584
refl 16580
law 16586
subst 16583 16579 42 16585 16587
addS 42 0
law 16589
subst 16562 16580 16577 16588 16590
refl 16559
law 16592
subst 16578 16559 16577 16591 16593
= 16556 198
spec 6014 1 6015
refl 16555
law 16597
subst 16595 25 42 16596 16598
subst 16558 16577 16559 16594 16599
subst 16558 16559 16554 16576 16600
subst 16557 16555 16554 16601 16598
+ 3984 5
= 16603 1
+ 51 140
= 16605 309
refl 13518
law 16607
subst 16606 25 42 16596 16608
= 16344 6042
spec 12971 17 12972
spec 16610 1 16611
subst 16604 13518 16554 16609 16612
= 16546 13
refl 174
law 16615
subst 16614 173 5985 6030 16616
subst 16553 13517 16554 16613 16617
subst 16553 16554 16555 16602 16618
subst 16547 25 5 16552 16619
mp 175 16545 16620
intro 16621
mp 15666 1577 16622
intro 16623
gen 16624
mp 112 1577 16625
intro 16626
dne 16627
intro 16628
gen 16629
gen 16630
mp 181 16544 16631
intro 16632
spec 135 1 1577
+ 118 5
= 16635 18
= 6063 118
= 6062 117
imp 16637 16638
= 8454 8
= 8453 5
imp 16640 16641
all 16642
spec 40 118 1577
spec 16643 17 16644
spec 16639 5 16645
+ 6062 17
= 16647 1
+ 1 16560
+ 138 5
= 1 16650
= 16650 1
+ 5980 5
= 16653 1
+ 5 6013
spec 32 117 11312
+ 17 6062
= 16657 25
refl 11294
law 16659
subst 16658 118 6013 16160 16660
+ 5980 1
+ 17 133
= 16662 16663
spec 10963 117 10964
spec 16664 1 16665
subst 16654 11294 16655 16661 16666
subst 16654 16655 16649 16656 16667
= 16650 13
spec 4021 5 4022
refl 164
law 16671
subst 16669 140 16560 16670 16672
subst 16652 16571 16649 16668 16673
subst 16651 164 16649 16674 16672
+ 6013 5
+ 16082 17
= 16677 1
+ 1 140
+ 5 138
= 16680 8
refl 16679
law 16682
subst 16681 140 16560 16670 16683
+ 16082 1
= 16685 6045
spec 22 117 11005
spec 16686 5 16687
subst 16678 16679 16649 16684 16688
= 16647 42
refl 16635
law 16691
subst 16690 118 6013 16160 16692
subst 16648 16676 16649 16689 16693
subst 16648 16649 164 16675 16694
subst 16648 164 18 1577 16695
mp 16636 16646 16696
mp 119 16634 16697
intro 16698
mp 137 1577 16699
intro 16700
gen 16701
mp 167 1577 16702
intro 16703
dne 16704
intro 16705
gen 16706
gen 16707
gen 16708
mp 172 16633 16709
intro 16710
= 3925 151
imp 16712 89
all 16713
imp 16714 89
= 3937 1128
imp 16716 89
all 16717
imp 16718 89
+ 3832 1418
+ 1128 16720
= 16721 151
spec 16717 16720 1577
+ 3837 64
+ 3784 16724
= 16725 1048
= 1 10852
refl 552
law 16728
subst 16727 552 132 1577 16729
subst 1569 132 552 16730 9805
* 10852 5
+ 3837 16732
+ 3784 16733
* 10852 1
= 16734 16735
= 1 6062
refl 118
law 16738
subst 16737 118 17 1577 16739
subst 1510 17 118 16740 6501
= 16734 1
+ 3832 874
+ 5085 16743
+ 64 16744
* 552 118
* 10852 6062
= 1 16747
= 16747 1
+ 5 272
* 16750 6013
+ 17 589
* 16752 16082
= 16753 1
+ 64 3832
+ 5085 874
+ 16755 16756
+ 3468 3837
+ 927 7349
+ 16758 16759
= 16760 1
+ 3832 16756
+ 64 16762
+ 3837 16759
+ 3468 16764
= 16765 11690
+ 3837 10933
+ 927 3838
= 16767 16768
spec 13943 5085 13944
spec 16769 874 16770
refl 16763
law 16772
subst 16766 16762 16744 16771 16773
+ 16758 1
= 16775 16182
spec 11800 3832 11801
spec 16776 16756 16777
subst 16761 16763 16745 16774 16778
* 5 6013
* 272 6013
+ 16780 16781
* 17 16082
* 589 16082
+ 16783 16784
= 16785 1
+ 16755 16781
+ 16758 16784
= 16788 16775
= 16784 1
+ 1273 1128
+ 3102 3784
= 16792 1
+ 5085 1128
+ 927 3784
= 16795 10933
spec 11521 117 11522
refl 16794
law 16798
subst 16796 1128 874 16797 16799
+ 1 3784
= 16792 16801
refl 16791
law 16803
subst 16802 1273 5085 11523 16804
subst 16793 16794 16756 16800 16805
* 589 8
+ 3102 1632
= 16807 16808
* 596 8
+ 3497 1762
= 16810 16811
all 16812
spec 74 272 1577
spec 16813 1 16814
spec 16809 117 16815
subst 16790 16791 16756 16806 16816
refl 16787
law 16818
subst 16789 16781 16756 16817 16819
+ 1 16784
= 16785 16821
= 16783 1
+ 59 3832
+ 69 3837
= 16825 3839
refl 16824
law 16827
subst 16826 59 64 13016 16828
spec 11073 1 11074
spec 72 117 16830
subst 16823 16824 16755 16829 16831
refl 16782
law 16833
subst 16822 16780 16755 16832 16834
subst 16786 16787 16757 16820 16835
* 16752 1
+ 70 1632
= 16837 16838
* 140 1
+ 331 59
= 16840 16841
all 16842
spec 80 5 1577
spec 16843 272 16844
spec 16839 6013 16845
subst 16754 16782 16757 16836 16846
subst 16754 16757 16745 16779 16847
* 16750 118
* 16752 6062
= 16850 16837
refl 16849
law 16852
subst 16851 118 6013 16160 16853
* 1 6062
= 16747 16855
spec 11165 5 11166
refl 16746
law 16858
subst 16856 552 16750 16857 16859
subst 16749 16849 16751 16854 16860
subst 16749 16751 16745 16848 16861
subst 16748 16746 16745 16862 16859
+ 5085 3832
+ 64 16864
+ 874 16865
+ 927 3837
+ 3468 16867
+ 7349 16868
= 16869 1
+ 874 16864
+ 64 16871
+ 7349 16867
+ 3468 16873
= 16874 11690
= 16873 1
+ 874 3832
+ 5085 16877
+ 7349 3837
+ 927 16879
= 16880 10933
+ 7349 1
+ 1 7349
= 16882 16883
spec 15 874 1577
spec 16884 3832 16885
refl 16878
law 16887
subst 16881 16877 16743 16886 16888
+ 7349 10933
+ 927 16882
= 16890 16891
+ 7376 8
+ 7376 1
+ 5 16894
= 16893 16895
all 16896
spec 34 874 1577
spec 16897 5085 16898
spec 16892 3832 16899
subst 16876 16878 16744 16889 16900
refl 16872
law 16902
subst 16875 16871 16744 16901 16903
+ 7349 11690
+ 3468 16882
= 16905 16906
spec 16897 64 16898
spec 16907 16864 16908
subst 16870 16872 16745 16904 16909
* 552 1
+ 3832 16911
+ 874 16912
+ 7349 16733
= 16914 16882
= 16733 1
+ 64 5085
+ 3832 16917
+ 3468 927
+ 3837 16919
= 16920 1
+ 3832 5085
+ 64 16922
+ 3837 927
+ 3468 16924
= 16925 11690
spec 3840 5085 3841
refl 16923
law 16928
subst 16926 16922 16864 16927 16929
spec 16183 5085 16184
subst 16921 16923 16865 16930 16931
= 16733 3838
= 16732 1
* 16750 1
* 16752 5
= 16936 1
+ 59 1273
+ 69 3102
= 16939 1
+ 64 1273
+ 3468 3102
= 16942 11690
refl 16941
law 16944
subst 16943 1273 5085 11523 16945
= 16939 11527
refl 16938
law 16948
subst 16947 59 64 13016 16949
subst 16940 16941 16917 16946 16950
spec 16839 1 16845
subst 16937 16938 16917 16951 16952
= 16732 64
refl 16911
law 16955
subst 16954 552 16750 16857 16956
subst 16934 16935 16917 16953 16957
refl 16912
law 16959
subst 16933 16911 16917 16958 16960
subst 16916 16918 16865 16932 16961
refl 16913
law 16963
subst 16915 16912 16865 16962 16964
+ 1 16733
= 16734 16966
+ 1128 16912
refl 16968
law 16969
subst 16967 1128 874 16797 16970
subst 16742 16913 16866 16965 16971
subst 16742 16866 16745 16910 16972
subst 16742 16745 16746 16863 16973
subst 16736 118 17 16741 16974
subst 16726 552 132 16731 16975
mp 16722 16723 16976
intro 16977
mp 16719 1577 16978
intro 16979
gen 16980
mp 121 1577 16981
intro 16982
dne 16983
mp 16715 1577 16984
intro 16985
gen 16986
mp 136 1577 16987
intro 16988
dne 16989
intro 16990
intro 16991
gen 16992
gen 16993
gen 16994
gen 16995
mp 163 16711 16996
intro 16997
+ 5977 1
= 16999 138
imp 17000 89
all 17001
imp 17002 89
+ 1131 1
= 17004 5977
imp 17005 89
all 17006
imp 17007 89
+ 5977 8
= 17009 138
spec 17006 8 1577
+ 1131 18
= 17012 6013
+ 10852 1
= 17012 17014
= 17012 1
+ 5 6037
+ 1 17017
+ 552 118
+ 10852 6062
= 1 17020
= 17020 1
+ 16750 6013
+ 16752 16082
= 17024 1
+ 1 6037
+ 5 17026
spec 32 6037 11312
+ 272 6013
+ 5 17029
+ 589 16082
+ 17 17031
= 17032 25
= 17031 1
+ 1 5977
+ 5 1131
= 17036 8
spec 11165 117 11166
refl 17035
law 17039
subst 17037 5977 6037 17038 17040
+ 596 8
+ 5 1715
= 17042 17043
all 17044
spec 34 272 1577
spec 17045 1 17046
spec 6004 117 17047
subst 17034 17035 17026 17041 17048
refl 17030
law 17050
subst 17033 17029 17026 17049 17051
+ 16752 1
+ 17 1583
= 17053 17054
spec 10963 272 10964
spec 17055 6013 17056
subst 17025 17030 17027 17052 17057
subst 17025 17027 17018 17028 17058
+ 16750 118
+ 16752 6062
= 17061 17053
refl 17060
law 17063
subst 17062 118 6013 16160 17064
+ 1 6062
= 17020 17066
refl 17019
law 17068
subst 17067 552 16750 16857 17069
subst 17022 17060 17023 17065 17070
subst 17022 17023 17018 17059 17071
subst 17021 17019 17018 17072 17069
+ 6037 13
+ 132 589
+ 17075 11014
= 17076 1
+ 1 16750
+ 117 17078
+ 5 16752
+ 132 17080
= 17081 1
+ 117 16750
+ 1 17083
+ 132 16752
+ 5 17085
= 17086 8
+ 132 25
= 17088 16663
spec 11452 5 11453
spec 17089 272 17090
refl 17084
law 17092
subst 17087 17083 17017 17091 17093
spec 6046 16750 11460
subst 17082 17084 17018 17094 17095
+ 272 13
+ 117 17097
+ 589 11014
+ 132 17099
= 17100 133
= 17099 1
+ 1 552
+ 5 10852
= 17104 8
refl 17103
law 17106
subst 17105 552 16750 16857 17107
spec 6004 5 17047
subst 17102 17103 17078 17108 17109
refl 17098
law 17111
subst 17101 17097 17078 17110 17112
+ 17075 1
+ 132 1583
= 17114 17115
+ 552 1
= 17117 11449
all 17118
spec 23 117 1577
spec 17119 272 17120
spec 17116 13 17121
subst 17077 17098 17079 17113 17122
subst 17077 17079 17018 17096 17123
+ 6037 8
+ 17075 18
= 17126 17114
refl 17125
law 17128
subst 17127 8 13 11254 17129
+ 1 18
= 17012 17131
refl 17009
law 17133
subst 17132 5977 6037 17038 17134
subst 17016 17125 17074 17130 17135
subst 17016 17074 17018 17124 17136
subst 17016 17018 17019 17073 17137
subst 17015 118 17 16741 17138
subst 17013 552 132 16731 17139
mp 17010 17011 17140
intro 17141
mp 17008 1577 17142
intro 17143
gen 17144
mp 121 1577 17145
intro 17146
dne 17147
mp 17003 1577 17148
intro 17149
gen 17150
mp 136 1577 17151
intro 17152
dne 17153
intro 17154
intro 17155
gen 17156
gen 17157
gen 17158
gen 17159
mp 150 16998 17160
intro 17161
= 6044 17
spec 2515 8 1577
+ 272 18
= 17165 1
= 17165 13
= 1 8453
subst 17168 6062 117 1577 8579
subst 3532 117 6062 17169 3534
+ 1 16082
+ 8453 5
= 1 17172
= 17172 1
+ 8766 5
= 17175 1
+ 5 4020
spec 32 132 11312
+ 17 552
= 17179 25
spec 5993 1 5994
refl 6045
law 17182
subst 17180 133 4020 17181 17183
+ 8766 1
+ 17 1334
= 17185 17186
spec 10963 132 10964
spec 17187 1 17188
subst 17176 6045 17177 17184 17189
subst 17176 17177 17171 17178 17190
= 17172 13
spec 5993 5 5994
refl 6063
law 17194
subst 17192 6062 16082 17193 17195
subst 17174 16685 17171 17191 17196
subst 17173 6063 17171 17197 17195
+ 132 13
+ 272 11014
= 17200 1
+ 5 8453
= 17202 8
refl 17066
law 17204
subst 17203 6062 16082 17193 17205
spec 6005 1 6006
spec 11451 5 17207
subst 17201 17066 17171 17206 17208
= 17165 1334
refl 6044
law 17211
subst 17210 8 13 11254 17212
subst 17166 17199 17171 17209 17213
subst 17166 17171 6063 17198 17214
subst 17167 6062 117 17170 17215
subst 17166 118 17 16741 17216
mp 17163 17164 17217
intro 17218
mp 2517 1577 17219
intro 17220
gen 17221
mp 121 1577 17222
intro 17223
dne 17224
mp 1319 1577 17225
intro 17226
gen 17227
mp 121 1577 17228
intro 17229
dne 17230
intro 17231
intro 17232
gen 17233
gen 17234
gen 17235
mp 131 17162 17236
intro 17237
= 3030 1
spec 111 0 1577
= 5755 1
subst 17241 5 1 1577 13530
mp 17239 17240 17242
intro 17243
intro 17244
gen 17245
gen 17246
mp 116 17238 17247
intro 17248
= 3022 198
spec 105 51 1577
= 1 6
subst 17252 198 309 3051 16478
subst 3027 309 198 17253 3024
mp 17250 17251 17254
intro 17255
gen 17256
mp 108 17249 17257
intro 17258
spec 100 1 1577
spec 3 1 1577
mp 3 17260 17261
intro 17262
gen 17263
mp 103 17259 17264
intro 17265
= 3028 1
spec 95 0 1577
mp 17267 17268 3034
intro 17269
gen 17270
mp 98 17266 17271
intro 17272
spec 90 1 1577
mp 56 17274 2943
intro 17275
gen 17276
mp 93 17273 17277
intro 17278
* 69 198
* 17 226
= 17280 17281
imp 84 17282
all 17283
* 59 0
* 1 0
* 5 17286
= 17285 17287
ind 84
* 69 0
= 17290 1
* 5 0
* 17 0
= 17293 70
= 1 17292
mul0 1
law 17296
refl 17286
law 17298
subst 17295 17286 0 17297 17299
refl 17292
law 17301
subst 17294 0 17286 17300 17302
= 1 17293
mul0 5
law 17305
subst 17304 17292 0 17306 17302
subst 3135 17292 17287 17303 17307
mul0 59
law 17309
subst 17291 0 17287 17308 17310
mp 17288 17289 17311
* 426 6
= 17313 1
+ 82 69
* 426 5
+ 17316 426
= 17317 1
+ 83 69
+ 14158 426
= 17320 1
+ 59 5
* 17 17322
+ 69 17
* 117 17324
= 17325 331
= 1 16056
mulS 5 1
law 17328
refl 226
law 17330
subst 17327 226 17322 17329 17331
refl 17323
law 17333
subst 17326 17322 226 17332 17334
= 1 17325
+ 69 1
* 117 17337
+ 14158 331
= 17338 17339
spec 11866 59 11867
spec 17340 5 17341
subst 17336 17323 17319 17342 17334
subst 17321 17323 17281 17335 17343
= 17317 13312
refl 17315
law 17346
subst 17345 82 83 1577 17347
subst 17318 17319 17281 17344 17348
mulS 69 1
law 17350
subst 17314 17315 17281 17349 17351
intro 17352
gen 17353
mp 17284 17312 17354
gen 17355
gen 17356
mp 87 17279 17357
intro 17358
+ 117 17
* 17360 5
= 17361 1
* 1 18
* 5 17360
= 17364 1
+ 1369 64
+ 3832 3468
= 17367 1
+ 70 64
+ 153 3468
+ 153 1
= 17370 17371
spec 66 1 1577
spec 65 5 17373
refl 17369
law 17375
subst 17372 64 59 17374 17376
= 17367 16136
spec 65 17 17373
refl 17366
law 17380
subst 17378 1369 70 17379 17381
subst 17368 17369 77 17377 17382
* 5 118
+ 3832 59
= 17384 17385
spec 73 17 11109
spec 17386 5 17387
subst 17365 17366 77 17383 17388
* 17360 1
* 1 17360
= 17390 17391
spec 66 18 1577
spec 17392 1 17393
subst 17362 17363 77 17389 17394
gen 17395
gen 17396
gen 17397
mp 81 17359 17398
intro 17399
* 17 16261
+ 69 225
= 17401 17402
imp 72 17403
all 17404
* 5 3028
+ 59 17292
= 17406 17407
ind 72
* 17 3030
= 17410 1
= 69 1
+ 59 0
+ 69 0
= 17414 17337
refl 17413
law 17416
subst 17415 0 17292 17307 17417
= 1 17414
add0 59
law 17420
subst 17419 17413 59 17421 17417
subst 17412 17413 17407 17418 17422
= 17410 70
refl 17406
law 17425
subst 17424 3028 1 3034 17426
subst 17411 59 17407 17423 17427
mp 17408 17409 17428
* 117 16276
= 17430 1
* 17 9
* 117 16274
= 17433 1
+ 68 17
* 117 18
+ 17436 117
= 17437 1
+ 71 17
+ 426 153
+ 17440 117
= 17441 1
+ 70 17
+ 69 17443
+ 153 117
+ 426 17445
+ 426 1
= 17446 17447
mulS 17 1
law 17449
subst 15976 225 17443 17450 15978
refl 17444
law 17452
subst 17448 17443 225 17451 17453
+ 17440 1
+ 426 17371
= 17455 17456
+ 5080 5
+ 17458 1
+ 5080 8
= 17459 17460
all 17461
spec 23 69 1577
spec 17462 70 17463
spec 17457 17 17464
subst 17442 17444 17402 17454 17465
= 17437 6013
refl 17435
law 17468
subst 17467 68 71 1577 17469
subst 17438 17439 17402 17466 17470
mulS 17 8
law 17472
subst 17434 17435 17402 17471 17473
= 17430 331
refl 17401
law 17476
subst 17475 16261 9 16279 17477
subst 17431 17432 17402 17474 17478
intro 17479
gen 17480
mp 17405 17429 17481
gen 17482
gen 17483
mp 75 17400 17484
intro 17485
= 226 15021
imp 65 17487
all 17488
= 17286 48
ind 65
= 17292 1
* 0 5
= 1 17493
spec 49 1 1577
refl 48
law 17496
subst 17494 48 0 17495 17497
subst 17492 0 48 17498 17297
mp 17490 17491 17499
= 16056 1
= 17324 1
+ 64 5
* 6 17
= 1 17504
spec 62 1 1577
spec 61 5 17506
refl 15021
law 17508
subst 17505 15021 17503 17507 17509
= 17324 42
refl 17322
law 17512
subst 17511 59 64 1577 17513
subst 17502 17503 15021 17510 17514
subst 17501 17322 15021 17515 17329
intro 17516
gen 17517
mp 17489 17500 17518
gen 17519
mp 67 17486 17520
intro 17521
* 6 198
+ 226 198
= 17523 17524
imp 61 17525
all 17526
+ 17286 0
= 15140 17528
ind 61
= 15144 1
+ 17292 0
= 1 17532
add0 17286
law 17534
refl 17528
law 17536
subst 17533 17528 17286 17535 17537
subst 3135 17286 17528 17538 17300
subst 17531 0 17528 17539 15148
mp 17529 17530 17540
* 173 6
= 17542 1
+ 13757 173
= 17544 1
+ 60 6
+ 69 5
+ 17547 173
= 17548 1
+ 60 5
s 17550
+ 17547 17
s 17552
= 17553 1
+ 17322 1
s 17555
+ 17324 5
s 17557
= 17558 1
+ 17322 198
+ 17324 6
= 17561 16503
refl 17560
law 17563
subst 17562 17322 226 17332 17564
= 1 17561
addS 17322 1
law 17567
subst 17566 17560 17556 17568 17564
subst 17559 17560 17524 17565 17569
= 17553 198
+ 17547 1
+ 17337 5
= 17572 17573
+ 522 1
+ 17447 5
= 17575 17576
all 17577
spec 29 59 1577
spec 17578 1 17579
spec 17574 5 17580
refl 17551
law 17582
subst 17571 17550 17555 17581 17583
subst 17554 17556 17524 17570 17584
addS 60 5
law 17586
subst 17549 17551 17524 17585 17587
= 17544 16507
subst 17589 58 60 1577 15268
subst 17545 17546 17524 17588 17590
mulS 6 1
law 17592
subst 17543 15266 17524 17591 17593
intro 17594
gen 17595
mp 17527 17541 17596
gen 17597
mp 63 17522 17598
intro 17599
* 51 198
= 17601 198
imp 56 17602
all 17603
* 51 0
= 17605 0
ind 56
mul0 51
law 17608
mp 17606 17607 17609
* 51 6
= 17611 1
+ 55 51
+ 238 51
= 17614 1
+ 55 0
s 17616
+ 238 0
s 17618
= 17619 1
subst 3044 55 1 1577 3046
= 17619 198
add0 55
law 17623
refl 17617
law 17625
subst 17622 17616 55 17624 17626
subst 17620 3012 198 17621 17627
addS 55 0
law 17629
subst 17615 17617 198 17628 17630
mulS 51 1
law 17632
subst 17612 17613 198 17631 17633
intro 17634
gen 17635
mp 17604 17610 17636
mp 57 17600 17637
intro 17638
= 11056 1
+ 17286 1
+ 17292 5
= 17642 1
= 17642 13
refl 17641
law 17645
subst 17644 17286 0 17297 17646
subst 17643 2 1 17261 17647
mulS 1 0
law 17649
subst 17640 17641 1 17648 17650
gen 17651
mp 54 17639 17652
intro 17653
* 0 198
= 17655 0
imp 49 17656
all 17657
* 0 0
= 17659 0
ind 49
mul0 0
law 17662
mp 17660 17661 17663
* 0 6
= 17665 1
+ 48 0
+ 17493 0
= 17668 1
add0 48
law 17670
subst 17669 48 0 1577 17671
mulS 0 1
law 17673
subst 17666 17667 0 17672 17674
intro 17675
gen 17676
mp 17658 17664 17677
mp 50 17654 17678
intro 17679
= 118 25
imp 17681 6490
= 133 8
imp 17683 15989
all 17684
spec 40 17 1577
spec 17685 5 17686
spec 17682 1 17687
= 140 1
= 16560 1
spec 14 5 3023
subst 17690 13 8 17691 1577
subst 17689 42 8 17692 16596
mp 36 17688 17693
intro 17694
gen 17695
gen 17696
gen 17697
mp 47 17680 17698
intro 17699
+ 17 198
= 17701 16261
imp 17702 37
imp 38 17703
all 17704
= 3030 3028
imp 17706 109
ind 38
subst 17241 3028 1 3034 1577
subst 1578 3030 1 17709 16519
intro 17710
mp 17707 17708 17711
= 16555 9
inj 25 8
law 17714
+ 117 6
= 17716 1
subst 17717 16261 9 16279 1577
= 1 17716
addS 17 1
law 17720
refl 17701
law 17722
subst 17719 17701 16555 17721 17723
subst 16558 17701 9 17718 17724
mp 17713 17715 17725
mp 36 1577 17726
intro 17727
intro 17728
gen 17729
mp 17705 17712 17730
gen 17731
gen 17732
mp 41 17700 17733
intro 17734
+ 117 18
= 17736 1
+ 17360 5
= 17738 1
+ 11014 1
+ 17 117
+ 17741 1
= 17742 11717
spec 10963 17 10964
spec 17743 1 17744
= 17738 13
spec 6014 5 6015
refl 19
law 17748
subst 17746 18 11014 17747 17749
subst 17739 17740 31 17745 17750
= 1 17738
+ 17360 1
= 17753 11716
spec 6065 5 6066
spec 17754 1 17755
subst 17752 19 20 17756 17749
subst 17737 19 31 17751 17757
gen 17758
gen 17759
gen 17760
mp 35 17735 17761
intro 17762
+ 17 13
+ 140 17
= 1 17765
spec 6065 1 6066
spec 10962 5 17767
refl 26
law 17769
subst 17766 26 17764 17768 17770
= 17736 118
refl 20
law 17773
subst 17772 8 13 11254 17774
subst 17737 17764 26 17771 17775
subst 17739 20 26 17776 17756
gen 17777
gen 17778
gen 17779
mp 30 17763 17780
intro 17781
+ 18 198
+ 17 16261
= 17783 17784
imp 21 17785
all 17786
+ 8 0
+ 5 3028
= 17788 17789
ind 21
+ 18 0
= 17792 1
= 18 25
= 1 3030
refl 3028
law 17796
subst 17795 3028 1 3034 17797
refl 8
law 17799
subst 17794 1 3028 17798 17800
add0 8
law 17802
subst 17793 8 17789 17801 17803
mp 17790 17791 17804
+ 17360 6
= 17806 1
s 19
s 17738
= 17809 1
s 20
s 17736
= 17812 1
+ 17 9
+ 117 16274
= 17815 118
refl 17814
law 17817
subst 17816 9 16261 16282 17818
= 1 17815
addS 17 8
law 17821
subst 17820 17814 17811 17822 17818
subst 17813 17814 17784 17819 17823
= 17809 198
refl 17808
law 17826
subst 17825 19 20 1577 17827
subst 17810 17811 17784 17824 17828
addS 18 1
law 17830
subst 17807 17808 17784 17829 17831
intro 17832
gen 17833
mp 17787 17805 17834
gen 17835
gen 17836
mp 24 17782 17837
intro 17838
= 16261 13501
imp 14 17840
all 17841
= 3028 2
ind 14
+ 0 5
= 1 17845
refl 2
law 17847
subst 17846 2 1 17261 17848
subst 17239 1 2 17849 3034
mp 17843 17844 17850
s 13
= 1 13504
spec 11 1 1577
spec 10 5 17854
subst 17853 13501 17852 17855 13551
= 16274 198
refl 9
law 17858
subst 17857 8 13 1577 17859
subst 16275 17852 13501 17856 17860
subst 16515 9 13501 17861 16279
intro 17862
gen 17863
mp 17842 17851 17864
gen 17865
mp 16 17839 17866
intro 17867
+ 6 198
s 16261
= 17869 17870
imp 10 17871
all 17872
+ 198 0
= 17874 3029
ind 10
+ 6 0
= 17877 1
subst 16456 1 3028 17798 16478
add0 198
law 17880
subst 17878 198 3029 17879 17881
mp 17875 17876 17882
+ 173 6
= 17884 1
s 7
s 13507
= 17887 1
s 9
s 16274
= 17890 198
refl 17889
law 17892
subst 17891 9 16261 16282 17893
= 17887 198
refl 17886
law 17896
subst 17895 7 9 1577 17897
subst 17888 17889 17870 17894 17898
addS 6 1
law 17900
subst 17885 17886 17870 17899 17901
intro 17902
gen 17903
mp 17873 17883 17904
gen 17905
mp 12 17868 17906
intro 17907
+ 0 198
= 17909 198
imp 3 17910
all 17911
+ 0 0
= 17913 0
ind 3
add0 0
law 17916
mp 17914 17915 17917
+ 0 6
= 17919 1
s 2
s 17845
= 17922 198
refl 17921
law 17924
subst 17923 2 1 1577 17925
addS 0 1
law 17927
subst 17920 17921 198 17926 17928
intro 17929
gen 17930
mp 17912 17918 17931
mp 4 17908 17932"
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
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 3 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n2) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 * n3) = n2)) → (((n1 = 0) → False) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → False) → (n3 = 0))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n2))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n2 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → False) → (n4 = 0))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))))) :=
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
