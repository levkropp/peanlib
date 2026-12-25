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
+ 11 3
= 252 13
imp 253 7
all 254
imp 255 7
imp 251 256
imp 226 257
imp 172 258
all 259
all 260
all 261
all 262
all 263"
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
= 402 17
imp 547 80
all 548
imp 549 80
= 402 5
imp 551 80
all 552
imp 553 80
= 402 66
imp 555 80
all 556
imp 557 80
imp 554 558
imp 550 559
all 560
all 561
= 156 349
imp 563 80
all 564
imp 565 80
imp 566 452
all 567
all 568
s 218
= 373 570
imp 571 80
all 572
imp 573 80
* 1 570
+ 575 108
= 17 576
imp 577 80
all 578
imp 579 80
imp 580 80
imp 574 581
imp 582 80
imp 583 80
imp 569 584
imp 585 80
imp 586 80
imp 344 587
imp 588 80
imp 589 80
all 590
imp 591 80
imp 592 80
all 593
imp 594 80
imp 595 554
all 596
all 597
imp 554 598
all 599
= 329 108
imp 601 80
all 602
imp 603 80
= 56 123
imp 605 80
all 606
imp 607 80
imp 398 80
= 1 108
imp 609 610
imp 608 611
all 612
imp 613 80
imp 604 614
imp 615 80
= 124 51
imp 617 80
all 618
imp 619 80
= 17 0
imp 620 621
= 123 0
imp 623 621
= 156 488
imp 625 80
all 626
imp 627 80
v n9
* 5 629
s 630
+ 631 1
= 632 355
imp 633 80
all 634
imp 635 80
+ 360 630
= 123 637
imp 638 80
all 639
imp 640 80
imp 641 80
imp 636 642
imp 643 80
imp 279 644
imp 628 645
all 646
all 647
* 431 5
s 649
= 373 650
imp 651 80
all 652
imp 653 80
* 1 650
+ 655 108
= 17 656
imp 657 80
all 658
imp 659 80
imp 660 80
imp 654 661
imp 662 80
imp 663 80
imp 648 664
imp 665 80
imp 666 80
imp 344 667
imp 668 80
imp 669 80
all 670
imp 671 80
imp 672 80
all 673
imp 674 80
= 61 212
imp 676 80
imp 675 677
imp 678 80
imp 679 80
all 680
imp 681 80
= 329 123
imp 683 80
all 684
imp 685 80
imp 623 80
* 123 1
= 688 5
imp 689 80
all 690
imp 691 80
imp 692 80
imp 687 693
imp 686 694
imp 695 80
imp 682 696
imp 697 80
imp 698 80
imp 624 699
imp 700 80
imp 701 80
imp 622 702
imp 703 80
imp 704 80
all 705
imp 706 80
imp 616 707
imp 616 80
= 5 0
imp 709 710
imp 711 80
imp 708 712
imp 713 80
imp 714 596
all 715
all 716
all 717
all 718
= 211 509
imp 720 80
all 721
imp 722 80
+ 514 123
= 17 724
imp 725 80
all 726
imp 727 80
imp 728 80
imp 723 729
imp 730 80
imp 731 80
imp 507 732
imp 733 80
imp 734 80
imp 344 735
imp 736 80
imp 737 80
all 738
imp 739 80
imp 740 80
all 741
imp 742 80
imp 534 100
imp 743 744
all 745
all 746
all 747
all 748
+ 212 1
= 750 51
imp 751 80
all 752
imp 753 80
imp 754 621
= 108 0
imp 756 621
v n10
* 5 758
s 759
+ 760 1
= 761 355
imp 762 80
all 763
imp 764 80
+ 360 759
= 123 766
imp 767 80
all 768
imp 769 80
imp 770 80
imp 765 771
imp 772 80
imp 279 773
imp 628 774
all 775
all 776
imp 777 664
imp 778 80
imp 779 80
imp 344 780
imp 781 80
imp 782 80
all 783
imp 784 80
imp 785 80
all 786
imp 787 80
* 1 17
= 789 123
imp 790 80
imp 788 791
imp 792 80
imp 793 80
all 794
imp 795 80
= 329 212
imp 797 80
all 798
imp 799 80
imp 756 80
* 212 1
= 802 17
imp 803 80
all 804
imp 805 80
imp 806 80
imp 801 807
imp 800 808
imp 809 80
imp 796 810
imp 811 80
imp 812 80
imp 757 813
imp 814 80
imp 815 80
imp 755 816
imp 817 80
imp 487 645
all 819
all 820
imp 821 523
imp 822 80
imp 823 80
imp 344 824
imp 825 80
imp 826 80
all 827
imp 828 80
imp 829 80
all 830
imp 831 80
= 61 108
imp 832 833
imp 818 834
all 835
all 836
all 837
all 838
all 839
imp 595 608
imp 714 841
all 842
all 843
all 844
all 845
imp 554 184
all 847
= 373 212
imp 849 80
all 850
imp 851 80
* 123 108
+ 853 17
= 854 212
imp 855 80
imp 852 856
imp 857 80
= 7 212
imp 859 80
all 860
imp 861 80
* 123 5
+ 863 1
= 864 212
imp 865 80
imp 862 866
imp 867 80
= 108 5
= 17 1
imp 870 80
imp 869 871
imp 872 80
imp 868 873
imp 858 874
all 875
all 876
all 877
all 878
all 879
all 880
imp 621 710
= 402 108
imp 883 80
all 884
imp 885 80
= 7 123
imp 887 80
all 888
imp 889 80
* 108 17
+ 891 1
= 892 123
imp 893 80
imp 890 894
imp 895 80
imp 896 80
all 897
imp 898 80
imp 886 899
imp 900 80
imp 882 901
imp 902 80
imp 621 178
+ 144 1
= 905 123
imp 906 80
imp 890 907
imp 908 80
imp 909 80
all 910
imp 911 80
imp 886 912
imp 913 80
imp 904 914
imp 915 80
imp 916 100
imp 903 917
all 918
all 919
all 920
all 921
= 7 108
imp 923 80
all 924
imp 925 80
+ 66 1
= 927 108
imp 928 80
imp 926 929
imp 930 80
imp 931 903
all 932
all 933
all 934
all 935
= 56 212
imp 937 80
all 938
imp 939 80
= 1 123
imp 609 941
imp 940 942
all 943
imp 944 80
imp 686 945
imp 946 80
imp 754 756
= 212 0
imp 949 756
= 156 629
imp 951 80
all 952
imp 953 80
imp 954 774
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
= 802 5
imp 994 80
all 995
imp 996 80
imp 997 80
imp 993 998
imp 800 999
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
imp 1014 621
imp 1015 80
imp 1013 1016
imp 1017 80
imp 710 178
= 927 212
imp 1020 80
imp 926 1021
imp 1022 80
imp 1023 80
all 1024
imp 1025 80
imp 550 1026
imp 1027 80
imp 1019 1028
imp 1029 80
imp 1030 605
imp 743 1031
imp 1018 1032
all 1033
all 1034
all 1035
all 1036
all 1037
+ 330 1
= 1039 212
imp 1040 80
all 1041
imp 1042 80
= 8 330
imp 1044 80
all 1045
imp 1046 80
* 51 17
= 25 1048
imp 1049 80
all 1050
imp 1051 80
+ 1048 1
= 1053 5
imp 1054 80
all 1055
imp 1056 80
imp 1057 104
imp 1052 1058
hyp
spec 121 1 1060
spec 120 52 1061
spec 1059 123 1062
= 1 52
spec 106 1 1060
spec 105 52 1065
= 1 330
spec 53 1 1060
refl 52
law 1069
subst 1067 52 1 1068 1070
mp 1064 1066 1071
mp 1047 1063 1072
all 1021
imp 1074 80
= 1039 66
imp 1076 80
all 1077
imp 1078 80
= 1053 891
imp 1080 80
all 1081
imp 1082 80
= 892 5
imp 1084 80
all 1085
imp 1086 80
imp 1087 1057
imp 1083 1088
* 51 108
+ 1090 1
= 1091 17
imp 1092 80
all 1093
imp 1094 80
= 1091 5
imp 1096 80
all 1097
imp 1098 80
imp 104 1099
imp 1095 1100
all 1101
spec 121 52 1060
spec 1102 56 1103
spec 1089 123 1104
= 1053 144
imp 1106 80
all 1107
imp 1108 80
imp 104 1109
imp 886 1110
= 402 123
imp 1112 80
all 1113
imp 1114 80
= 1053 863
imp 1116 80
all 1117
imp 1118 80
imp 104 1119
imp 1115 1120
all 1121
all 1111
all 1123
spec 153 51 1060
spec 1124 5 1125
spec 1122 1 1126
spec 1111 1 1127
= 56 349
imp 1129 80
all 1130
imp 1131 80
= 1 212
imp 609 1133
imp 1132 1134
all 1135
imp 1136 80
imp 800 1137
imp 1138 80
+ 349 1
= 1140 51
imp 1141 80
all 1142
imp 1143 80
imp 1144 623
= 349 0
imp 1146 623
= 156 758
imp 1148 80
all 1149
imp 1150 80
v n11
* 5 1152
s 1153
+ 1154 1
= 1155 355
imp 1156 80
all 1157
imp 1158 80
+ 360 1153
= 123 1160
imp 1161 80
all 1162
imp 1163 80
imp 1164 80
imp 1159 1165
imp 1166 80
imp 279 1167
imp 1151 1168
all 1169
all 1170
s 488
* 1172 5
s 1173
= 373 1174
imp 1175 80
all 1176
imp 1177 80
* 1 1174
+ 1179 108
= 17 1180
imp 1181 80
all 1182
imp 1183 80
imp 1184 80
imp 1178 1185
imp 1186 80
imp 1187 80
imp 1171 1188
imp 1189 80
imp 1190 80
imp 344 1191
imp 1192 80
imp 1193 80
all 1194
imp 1195 80
imp 1196 80
all 1197
imp 1198 80
= 61 436
imp 1200 80
imp 1199 1201
imp 1202 80
imp 1203 80
all 1204
imp 1205 80
= 329 349
imp 1207 80
all 1208
imp 1209 80
imp 1146 80
* 349 1
= 1212 5
imp 1213 80
all 1214
imp 1215 80
imp 1216 80
imp 1211 1217
imp 1210 1218
imp 1219 80
imp 1206 1220
imp 1221 80
imp 1222 80
imp 1147 1223
imp 1224 80
imp 1225 80
imp 1145 1226
imp 1227 80
imp 1228 80
all 1229
imp 1230 80
imp 1139 1231
imp 1139 80
imp 1233 756
imp 1234 80
imp 1232 1235
imp 1236 80
imp 675 554
imp 1237 1238
= 56 436
imp 1240 80
all 1241
imp 1242 80
= 1 349
imp 609 1244
imp 1243 1245
all 1246
imp 1247 80
imp 1210 1248
imp 1249 80
+ 436 1
= 1251 51
imp 1252 80
all 1253
imp 1254 80
imp 1255 621
= 436 0
imp 1257 621
v n12
* 5 1259
s 1260
+ 1261 1
= 1262 355
imp 1263 80
all 1264
imp 1265 80
+ 360 1260
= 123 1267
imp 1268 80
all 1269
imp 1270 80
imp 1271 80
imp 1266 1272
imp 1273 80
imp 279 1274
imp 628 1275
all 1276
all 1277
imp 1278 664
imp 1279 80
imp 1280 80
imp 344 1281
imp 1282 80
imp 1283 80
all 1284
imp 1285 80
imp 1286 80
all 1287
imp 1288 80
= 61 488
imp 1290 80
imp 1289 1291
imp 1292 80
imp 1293 80
all 1294
imp 1295 80
= 329 436
imp 1297 80
all 1298
imp 1299 80
imp 1257 80
* 436 1
= 1302 5
imp 1303 80
all 1304
imp 1305 80
imp 1306 80
imp 1301 1307
imp 1300 1308
imp 1309 80
imp 1296 1310
imp 1311 80
imp 1312 80
imp 1258 1313
imp 1314 80
imp 1315 80
imp 1256 1316
imp 1317 80
imp 1318 80
all 1319
imp 1320 80
imp 1250 1321
imp 1250 80
imp 1323 710
imp 1324 80
imp 1322 1325
imp 1326 80
imp 566 774
all 1328
all 1329
imp 1330 584
imp 1331 80
imp 1332 80
imp 344 1333
imp 1334 80
imp 1335 80
all 1336
imp 1337 80
imp 1338 80
all 1339
imp 1340 80
imp 1341 554
imp 1327 1342
all 1343
= 488 0
imp 1345 621
= 61 629
imp 1347 80
imp 675 1348
imp 1349 80
imp 1350 80
all 1351
imp 1352 80
imp 1345 80
imp 1354 693
imp 686 1355
imp 1356 80
imp 1353 1357
imp 1358 80
imp 1359 80
imp 1346 1360
imp 1361 80
imp 1362 80
imp 622 1363
imp 1364 80
imp 1365 80
all 1366
imp 1367 80
imp 616 1368
imp 1369 712
imp 1370 80
imp 1371 596
all 1372
all 1373
spec 718 123 1060
spec 1374 108 1375
spec 1344 17 1376
spec 1239 5 1377
mp 1018 1378 1060
mp 743 1379 1060
mp 550 1128 1380
spec 88 1 1060
mp 88 1381 1382
mp 1079 1105 1383
= 66 1
imp 1385 1087
spec 106 56 1060
spec 1386 123 1387
+ 213 1
= 1389 650
imp 1390 80
all 1391
imp 1392 80
+ 655 212
= 17 1394
imp 1395 80
all 1396
imp 1397 80
imp 1398 80
imp 1393 1399
imp 1400 80
imp 1401 80
imp 648 1402
imp 1403 80
imp 1404 80
imp 344 1405
imp 1406 80
imp 1407 80
all 1408
imp 1409 80
imp 1410 80
all 1411
imp 1412 80
= 905 349
imp 1414 80
imp 890 1415
imp 1416 80
imp 1417 80
all 1418
imp 1419 80
imp 886 1420
imp 1421 80
imp 904 1422
imp 1423 80
= 67 212
imp 1424 1425
imp 1413 1426
imp 1237 1427
imp 1255 949
imp 1257 949
= 156 1152
imp 1431 80
all 1432
imp 1433 80
imp 1434 1275
all 1435
all 1436
s 629
* 1438 5
s 1439
= 373 1440
imp 1441 80
all 1442
imp 1443 80
* 1 1440
+ 1445 108
= 17 1446
imp 1447 80
all 1448
imp 1449 80
imp 1450 80
imp 1444 1451
imp 1452 80
imp 1453 80
imp 1437 1454
imp 1455 80
imp 1456 80
imp 344 1457
imp 1458 80
imp 1459 80
all 1460
imp 1461 80
imp 1462 80
all 1463
imp 1464 80
imp 1465 1291
imp 1466 80
imp 1467 80
all 1468
imp 1469 80
imp 1470 1310
imp 1471 80
imp 1472 80
imp 1430 1473
imp 1474 80
imp 1475 80
imp 1429 1476
imp 1477 80
imp 1478 80
all 1479
imp 1480 80
imp 1250 1481
imp 1323 623
imp 1483 80
imp 1482 1484
imp 1485 80
= 211 960
imp 1487 80
all 1488
imp 1489 80
+ 965 123
= 17 1491
imp 1492 80
all 1493
imp 1494 80
imp 1495 80
imp 1490 1496
imp 1497 80
imp 1498 80
imp 957 1499
imp 1500 80
imp 1501 80
imp 344 1502
imp 1503 80
imp 1504 80
all 1505
imp 1506 80
imp 1507 80
all 1508
imp 1509 80
= 927 436
imp 1511 80
imp 926 1512
imp 1513 80
imp 1514 80
all 1515
imp 1516 80
imp 550 1517
imp 1518 80
imp 1019 1519
imp 1520 80
imp 1521 1129
imp 1510 1522
imp 1486 1523
all 1524
= 56 488
imp 1526 80
all 1527
imp 1528 80
= 1 436
imp 609 1530
imp 1529 1531
all 1532
imp 1533 80
imp 1300 1534
imp 1535 80
+ 488 1
= 1537 51
imp 1538 80
all 1539
imp 1540 80
imp 1541 756
imp 1345 756
v n13
* 5 1544
s 1545
+ 1546 1
= 1547 355
imp 1548 80
all 1549
imp 1550 80
+ 360 1545
= 123 1552
imp 1553 80
all 1554
imp 1555 80
imp 1556 80
imp 1551 1557
imp 1558 80
imp 279 1559
imp 954 1560
all 1561
all 1562
imp 1563 974
imp 1564 80
imp 1565 80
imp 344 1566
imp 1567 80
imp 1568 80
all 1569
imp 1570 80
imp 1571 80
all 1572
imp 1573 80
imp 1574 1348
imp 1575 80
imp 1576 80
all 1577
imp 1578 80
= 329 488
imp 1580 80
all 1581
imp 1582 80
* 488 1
= 1584 5
imp 1585 80
all 1586
imp 1587 80
imp 1588 80
imp 1354 1589
imp 1583 1590
imp 1591 80
imp 1579 1592
imp 1593 80
imp 1594 80
imp 1543 1595
imp 1596 80
imp 1597 80
imp 1542 1598
imp 1599 80
imp 1600 80
all 1601
imp 1602 80
imp 1536 1603
imp 1536 80
imp 1605 621
imp 1606 80
imp 1604 1607
imp 1608 80
imp 487 1168
all 1610
all 1611
imp 1612 732
imp 1613 80
imp 1614 80
imp 344 1615
imp 1616 80
imp 1617 80
all 1618
imp 1619 80
imp 1620 80
all 1621
imp 1622 80
= 927 488
imp 1624 80
imp 926 1625
imp 1626 80
imp 1627 80
all 1628
imp 1629 80
imp 550 1630
imp 1631 80
imp 1019 1632
imp 1633 80
imp 1634 1240
imp 1623 1635
imp 1609 1636
all 1637
all 1638
= 629 0
imp 1640 756
= 61 758
imp 1642 80
imp 985 1643
imp 1644 80
imp 1645 80
all 1646
imp 1647 80
imp 1640 80
imp 1649 998
imp 800 1650
imp 1651 80
imp 1648 1652
imp 1653 80
imp 1654 80
imp 1641 1655
imp 1656 80
imp 1657 80
imp 948 1658
imp 1659 80
imp 1660 80
all 1661
imp 1662 80
imp 947 1663
imp 1664 1016
imp 1665 80
= 927 629
imp 1667 80
imp 926 1668
imp 1669 80
imp 1670 80
all 1671
imp 1672 80
imp 550 1673
imp 1674 80
imp 1019 1675
imp 1676 80
imp 1677 1526
imp 743 1678
imp 1666 1679
all 1680
all 1681
all 1682
spec 1037 123 1060
spec 1683 108 1684
spec 1639 17 1685
spec 1525 5 1686
spec 1428 1 1687
mp 1018 1688 1060
mp 743 1689 1060
mp 1030 1690 1060
mp 605 1388 1691
mp 1075 1384 1692
mp 1043 1073 1693
intro 1694
intro 1695
intro 1696
gen 1697
gen 1698
gen 1699
gen 1700
gen 1701
intro 1702
imp 1425 80
all 1704
imp 675 1132
imp 1237 1706
imp 1341 1243
imp 1327 1708
all 1709
imp 595 1529
imp 1371 1711
all 1712
all 1713
spec 845 123 1060
spec 1714 108 1715
spec 1710 17 1716
spec 1707 5 1717
mp 1018 1718 1060
mp 743 1719 1060
= 66 212
* 108 1
= 1722 349
= 1 17
= 892 349
imp 1725 80
imp 890 1726
imp 1727 80
imp 1728 80
all 1729
imp 1730 80
imp 886 1731
imp 1732 80
imp 882 1733
imp 1734 80
+ 853 1
= 1736 436
imp 1737 80
imp 862 1738
imp 1739 80
imp 1740 80
all 1741
imp 1742 80
imp 1115 1743
imp 1744 80
imp 757 1745
imp 1746 80
imp 756 178
= 864 436
imp 1749 80
imp 862 1750
imp 1751 80
imp 1752 80
all 1753
imp 1754 80
imp 1115 1755
imp 1756 80
imp 1748 1757
imp 1758 80
imp 1759 870
imp 1747 1760
imp 623 710
= 402 212
imp 1763 80
all 1764
imp 1765 80
= 7 349
imp 1767 80
all 1768
imp 1769 80
* 212 17
+ 1771 1
= 1772 488
imp 1773 80
imp 1770 1774
imp 1775 80
imp 1776 80
all 1777
imp 1778 80
imp 1766 1779
imp 1780 80
imp 1762 1781
imp 1782 80
imp 623 178
* 212 5
+ 1785 1
= 1786 488
imp 1787 80
imp 1770 1788
imp 1789 80
imp 1790 80
all 1791
imp 1792 80
imp 1766 1793
imp 1794 80
imp 1784 1795
imp 1796 80
imp 1797 100
imp 1783 1798
all 1799
= 892 629
imp 1801 80
imp 890 1802
imp 1803 80
imp 1804 80
all 1805
imp 1806 80
imp 886 1807
imp 1808 80
imp 882 1809
imp 1810 80
= 905 629
imp 1812 80
imp 890 1813
imp 1814 80
imp 1815 80
all 1816
imp 1817 80
imp 886 1818
imp 1819 80
imp 904 1820
imp 1821 80
imp 1822 100
imp 1811 1823
all 1824
all 1825
spec 921 212 1060
spec 1826 17 1827
spec 1800 5 1828
spec 1761 1 1829
mp 1735 1830 1060
+ 67 0
= 1832 212
imp 1833 80
imp 886 1834
imp 1835 80
imp 756 710
= 143 436
imp 1838 80
imp 862 1839
imp 1840 80
imp 1841 80
all 1842
imp 1843 80
imp 1115 1844
imp 1845 80
imp 1837 1846
imp 1847 80
imp 1417 1848
imp 1752 1783
all 1850
imp 1627 1811
all 1852
all 1853
spec 935 212 1060
spec 1854 17 1855
spec 1851 1 1856
spec 1849 0 1857
imp 985 554
imp 1486 1859
imp 1541 621
imp 628 1560
all 1862
all 1863
imp 1864 664
imp 1865 80
imp 1866 80
imp 344 1867
imp 1868 80
imp 1869 80
all 1870
imp 1871 80
imp 1872 80
all 1873
imp 1874 80
imp 1875 1348
imp 1876 80
imp 1877 80
all 1878
imp 1879 80
imp 1880 1592
imp 1881 80
imp 1882 80
imp 1346 1883
imp 1884 80
imp 1885 80
imp 1861 1886
imp 1887 80
imp 1888 80
all 1889
imp 1890 80
imp 1536 1891
imp 1605 710
imp 1893 80
imp 1892 1894
imp 1895 80
imp 566 1168
all 1897
all 1898
imp 1899 584
imp 1900 80
imp 1901 80
imp 344 1902
imp 1903 80
imp 1904 80
all 1905
imp 1906 80
imp 1907 80
all 1908
imp 1909 80
imp 1910 554
imp 1896 1911
all 1912
imp 1640 621
imp 675 1643
imp 1915 80
imp 1916 80
all 1917
imp 1918 80
imp 1649 693
imp 686 1920
imp 1921 80
imp 1919 1922
imp 1923 80
imp 1924 80
imp 1914 1925
imp 1926 80
imp 1927 80
imp 622 1928
imp 1929 80
imp 1930 80
all 1931
imp 1932 80
imp 616 1933
imp 1934 712
imp 1935 80
imp 1936 596
all 1937
all 1938
spec 718 212 1060
spec 1939 123 1940
spec 1913 108 1941
spec 1860 17 1942
mp 1237 1943 1060
mp 1413 1944 1060
mp 886 1060 1945
+ 144 0
= 1947 1
= 1 144
= 1722 535
spec 63 17 1060
spec 1950 1 1951
refl 67
law 1953
subst 1949 67 789 1952 1954
+ 789 0
add0 789
law 1957
+ 1 0
= 1947 1959
refl 1832
law 1961
subst 1960 67 789 1952 1962
subst 1948 1956 789 1958 1963
subst 1948 789 67 1955 1964
subst 1948 67 212 1060 1965
mp 1833 1946 1966
intro 1967
mp 1836 1858 1968
mp 1424 1831 1969
refl 5
law 1971
subst 1724 5 1 1970 1972
subst 1723 1 5 1973 1060
mp 1721 1060 1974
intro 1975
gen 1976
mp 1705 1720 1977
intro 1978
dne 1979
intro 1980
intro 1981
intro 1982
gen 1983
gen 1984
gen 1985
gen 1986
gen 1987
mp 1038 1703 1988
intro 1989
= 0 17
= 0 1
imp 1992 80
imp 554 1993
spec 176 0 1060
spec 1994 17 1995
= 402 155
imp 1997 80
all 1998
imp 1999 80
imp 173 554
imp 2000 2001
imp 104 554
imp 550 2003
all 2004
spec 121 51 1060
spec 2005 180 2006
spec 2002 17 2007
imp 93 406
spec 162 0 1060
spec 2009 1 2010
spec 93 1 1060
mp 93 2011 2012
mp 406 2008 2013
mp 926 1060 1060
intro 2015
intro 2016
mp 930 1060 2017
intro 2018
dne 2019
mp 926 2014 2020
mp 886 1996 2021
refl 17
law 2023
subst 610 17 0 1060 2024
mp 1991 2022 2025
intro 2026
dne 2027
intro 2028
mp 882 1060 2029
spec 897 1 1060
mp 931 2031 1060
intro 2032
intro 2033
mp 900 2030 2034
intro 2035
intro 2036
gen 2037
gen 2038
gen 2039
gen 2040
mp 936 1990 2041
intro 2042
imp 621 80
mp 900 1060 1060
intro 2045
intro 2046
mp 902 1060 2047
intro 2048
dne 2049
imp 1991 80
= 2 108
imp 2052 80
all 2053
imp 2054 80
imp 1993 554
imp 93 2056
spec 197 0 1060
spec 2057 17 2058
spec 93 17 1060
mp 2055 2059 2060
refl 0
law 2062
subst 178 0 17 1060 2063
mp 621 1060 2064
intro 2065
mp 2051 2061 2066
mp 886 2050 2067
= 143 212
imp 2069 80
imp 862 2070
imp 2071 80
imp 2072 80
all 2073
imp 2074 80
imp 1115 2075
imp 2076 80
imp 1837 2077
mp 2076 1060 1060
intro 2079
intro 2080
mp 2078 1060 2081
intro 2082
dne 2083
= 0 108
imp 2085 80
= 2 123
imp 2087 80
all 2088
imp 2089 80
spec 2057 108 2058
spec 93 108 1060
mp 2090 2091 2092
subst 178 0 108 1060 2063
mp 756 1060 2094
intro 2095
mp 2086 2093 2096
mp 1115 2084 2097
= 108 17
imp 2099 174
= 156 212
imp 2101 80
all 2102
imp 2103 80
+ 853 5
= 2105 212
imp 2106 80
imp 2104 2107
imp 2108 80
= 373 349
imp 2110 80
all 2111
imp 2112 80
* 212 123
+ 2114 17
= 2115 349
imp 2116 80
imp 2113 2117
imp 2118 80
* 212 108
+ 2120 1
= 2121 349
imp 2122 80
imp 1770 2123
imp 2124 80
= 123 108
imp 2126 871
imp 2127 80
imp 2125 2128
imp 2119 2129
= 211 436
imp 2131 80
all 2132
imp 2133 80
* 349 212
+ 2135 108
= 2136 436
imp 2137 80
imp 2134 2138
imp 2139 80
= 7 436
imp 2141 80
all 2142
imp 2143 80
* 349 5
+ 2145 1
= 2146 436
imp 2147 80
imp 2144 2148
imp 2149 80
= 212 5
= 108 1
imp 2152 80
imp 2151 2153
imp 2154 80
imp 2150 2155
imp 2140 2156
all 2157
= 373 488
imp 2159 80
all 2160
imp 2161 80
* 436 349
+ 2163 17
= 2164 488
imp 2165 80
imp 2162 2166
imp 2167 80
= 7 488
imp 2169 80
all 2170
imp 2171 80
* 436 5
+ 2173 1
= 2174 488
imp 2175 80
imp 2172 2176
imp 2177 80
= 349 5
imp 2179 871
imp 2180 80
imp 2178 2181
imp 2168 2182
all 2183
all 2184
= 373 629
imp 2186 80
all 2187
imp 2188 80
* 488 108
+ 2190 17
= 2191 629
imp 2192 80
imp 2189 2193
imp 2194 80
= 7 629
imp 2196 80
all 2197
imp 2198 80
* 488 5
+ 2200 1
= 2201 629
imp 2202 80
imp 2199 2203
imp 2204 80
imp 2205 873
imp 2195 2206
all 2207
all 2208
all 2209
= 854 758
imp 2211 80
imp 852 2212
imp 2213 80
= 864 758
imp 2215 80
imp 862 2216
imp 2217 80
imp 2218 873
imp 2214 2219
all 2220
all 2221
all 2222
all 2223
spec 880 212 1060
spec 2224 123 2225
spec 2210 108 2226
spec 2185 5 2227
spec 2158 17 2228
spec 2130 1 2229
mp 2109 2230 1060
mp 2072 2231 1060
mp 2099 1060 1060
intro 2233
intro 2234
mp 2100 2232 2235
intro 2236
dne 2237
intro 2238
mp 2069 1060 1060
intro 2240
intro 2241
mp 2071 1060 2242
intro 2243
dne 2244
mp 2069 2239 2245
intro 2246
mp 862 1060 1060
intro 2248
intro 2249
mp 2071 1060 2250
intro 2251
dne 2252
mp 862 2247 2253
intro 2254
mp 2072 2255 1060
mp 2099 1060 2256
intro 2257
gen 2258
mp 2074 2098 2259
intro 2260
dne 2261
intro 2262
mp 893 1060 1060
intro 2264
intro 2265
mp 895 1060 2266
intro 2267
dne 2268
mp 893 2263 2269
intro 2270
mp 890 1060 1060
intro 2272
intro 2273
mp 895 1060 2274
intro 2275
dne 2276
mp 890 2271 2277
intro 2278
mp 896 2279 1060
mp 37 1060 2280
intro 2281
gen 2282
mp 898 2068 2283
intro 2284
dne 2285
mp 100 1060 2286
intro 2287
= 1 5
mp 904 1060 1060
intro 2290
intro 2291
mp 915 1060 2292
intro 2293
dne 2294
mp 621 2295 1060
refl 1
law 2297
subst 2289 1 0 2296 2298
mp 882 1060 1060
intro 2300
intro 2301
mp 902 1060 2302
intro 2303
dne 2304
mp 621 2305 1060
subst 870 0 1 2299 2306
mp 100 1060 2307
intro 2308
mp 2044 2288 2309
intro 2310
dne 2311
intro 2312
intro 2313
gen 2314
gen 2315
gen 2316
gen 2317
mp 922 2043 2318
intro 2319
= 212 180
imp 2321 80
all 2322
spec 847 123 1060
= 402 233
imp 2325 80
all 2326
imp 2327 80
= 402 210
imp 2329 80
all 2330
imp 2331 80
= 211 5
imp 2333 80
all 2334
imp 2335 80
imp 2336 554
imp 2332 2337
spec 2005 155 2006
spec 2338 123 2339
spec 2009 17 2010
mp 2055 2341 2060
mp 2328 2340 2342
mp 852 1060 1060
intro 2344
intro 2345
mp 857 1060 2346
intro 2347
dne 2348
mp 852 2343 2349
mp 1766 2324 2350
= 123 17
imp 869 80
imp 2352 2353
imp 2354 80
= 211 6
imp 2356 80
all 2357
imp 2358 80
* 180 123
+ 2360 108
= 2361 349
imp 2362 80
imp 2359 2363
imp 2364 80
* 180 17
+ 2366 5
= 2367 349
imp 2368 80
imp 160 2369
imp 2370 80
= 109 212
imp 2372 80
all 2373
imp 2374 80
= 750 108
imp 2376 80
all 2377
imp 2378 80
= 1140 5
imp 2380 80
all 2381
imp 2382 80
= 8 349
imp 2384 80
all 2385
imp 2386 80
= 212 1
imp 2387 2388
imp 2383 2389
spec 201 123 1060
spec 2390 17 2391
= 373 155
imp 2393 80
all 2394
imp 2395 80
* 6 108
+ 2397 17
= 2398 436
+ 55 123
= 2400 436
= 8 123
imp 2402 80
all 2403
imp 2404 80
imp 2401 2405
imp 2399 2406
imp 2396 2407
= 211 233
imp 2409 80
all 2410
imp 2411 80
* 155 5
+ 2413 108
= 2414 488
* 155 1
+ 2416 212
= 2417 488
imp 2418 191
imp 2415 2419
imp 2412 2420
all 2421
= 1389 210
imp 2423 80
all 2424
imp 2425 80
* 233 5
+ 2427 123
= 2428 629
= 239 629
imp 2430 191
imp 2429 2431
imp 2426 2432
all 2433
all 2434
= 219 758
= 222 758
imp 2437 191
imp 2436 2438
imp 217 2439
all 2440
all 2441
all 2442
= 219 1152
= 222 1152
imp 2445 191
imp 2444 2446
imp 217 2447
all 2448
all 2449
all 2450
all 2451
spec 231 349 1060
spec 2452 1 2453
spec 2443 5 2454
spec 2435 108 2455
spec 2422 17 2456
spec 2408 123 2457
mp 160 2458 1060
mp 2368 2459 1060
mp 2362 2460 1060
mp 2379 2392 2461
= 1389 155
imp 2463 80
all 2464
imp 2465 80
* 6 212
+ 2467 123
= 2468 436
+ 55 17
= 2470 436
imp 2471 2387
imp 2469 2472
imp 2466 2473
+ 431 1
= 2475 233
imp 2476 80
all 2477
imp 2478 80
+ 2413 212
= 2480 488
+ 2416 108
= 2482 488
imp 2483 191
imp 2481 2484
imp 2479 2485
all 2486
+ 958 1
= 2488 210
imp 2489 80
all 2490
imp 2491 80
+ 2427 349
= 2493 629
imp 2494 2431
imp 2492 2495
all 2496
all 2497
spec 2443 108 2454
spec 2498 5 2499
spec 2487 123 2500
spec 2474 17 2501
mp 2359 2502 1060
mp 2362 2503 1060
mp 2368 2504 1060
mp 2375 2462 2505
mp 2352 1060 2506
+ 2360 5
= 2361 2508
+ 1 123
= 2510 42
imp 2511 2352
+ 1 212
= 2513 13
imp 2514 2151
all 2515
spec 46 108 1060
spec 2516 5 2517
spec 2512 2360 2518
= 2468 1
= 436 1
= 2398 2470
refl 123
law 2523
subst 1133 123 17 2506 2524
refl 2367
law 2526
subst 2522 17 123 2525 2527
= 1 2398
subst 2529 2367 349 1060 2527
subst 2521 2367 2508 2528 2530
subst 2520 349 2508 2531 1060
mp 2509 2519 2532
mp 869 2507 2533
intro 2534
intro 2535
mp 2368 1060 1060
intro 2537
intro 2538
mp 2370 1060 2539
intro 2540
dne 2541
mp 2368 2536 2542
intro 2543
mp 160 1060 1060
intro 2545
intro 2546
mp 2370 1060 2547
intro 2548
dne 2549
mp 160 2544 2550
intro 2551
= 373 5
imp 2553 80
all 2554
imp 2555 80
+ 535 17
= 2557 436
imp 2558 80
imp 2556 2559
imp 2560 80
subst 2561 212 180 1060 1060
mp 2371 2552 2562
intro 2563
mp 2362 1060 1060
intro 2565
intro 2566
mp 2364 1060 2567
intro 2568
dne 2569
mp 2362 2564 2570
intro 2571
mp 2359 1060 1060
intro 2573
intro 2574
mp 2364 1060 2575
intro 2576
dne 2577
mp 2359 2572 2578
intro 2579
= 1389 5
imp 2581 80
all 2582
imp 2583 80
* 1 212
+ 2585 123
= 2586 436
imp 2587 80
imp 2584 2588
imp 2589 80
subst 2590 212 180 1060 1060
mp 2365 2580 2591
mp 2355 1060 2592
intro 2593
gen 2594
mp 2323 2351 2595
intro 2596
dne 2597
intro 2598
intro 2599
gen 2600
gen 2601
gen 2602
gen 2603
gen 2604
gen 2605
mp 881 2320 2606
intro 2607
spec 185 1 1060
spec 1994 1 1995
mp 554 2610 1060
subst 2289 1 0 1060 2298
mp 1992 2611 2612
intro 2613
mp 179 2609 2614
intro 2615
gen 2616
mp 848 2608 2617
intro 2618
imp 348 452
all 2620
all 2621
imp 2622 386
imp 2623 80
imp 2624 80
imp 344 2625
imp 2626 80
imp 2627 80
all 2628
imp 2629 80
imp 2630 80
all 2631
imp 2632 80
imp 348 504
all 2634
all 2635
imp 2636 386
imp 2637 80
imp 2638 80
imp 344 2639
imp 2640 80
imp 2641 80
all 2642
imp 2643 80
imp 2644 80
all 2645
imp 2646 80
imp 2647 398
spec 400 17 1060
spec 2648 1 2649
imp 2104 504
all 2651
all 2652
s 2427
= 211 2654
imp 2655 80
all 2656
imp 2657 80
* 1 2654
+ 2659 123
= 17 2660
imp 2661 80
all 2662
imp 2663 80
imp 2664 80
imp 2658 2665
imp 2666 80
imp 2667 80
imp 2653 2668
imp 2669 80
imp 2670 80
imp 344 2671
imp 2672 80
imp 2673 80
all 2674
imp 2675 80
imp 2676 80
all 2677
imp 2678 80
mp 711 1060 1060
intro 2680
intro 2681
mp 713 1060 2682
intro 2683
dne 2684
mp 709 2685 1060
subst 2679 5 0 2686 1060
mp 2633 2650 2687
subst 2289 1 51 2688 2298
spec 83 108 1060
subst 940 51 1 2689 2690
mp 608 1060 2691
intro 2692
mp 708 1060 1060
intro 2694
intro 2695
mp 713 1060 2696
intro 2697
dne 2698
mp 616 2699 1060
imp 1705 80
spec 1704 1 1060
= 789 349
imp 2703 80
imp 985 2704
imp 2705 80
imp 2706 80
all 2707
imp 2708 80
imp 993 807
imp 800 2710
imp 2711 80
imp 2709 2712
imp 2713 80
imp 2714 80
imp 950 2715
imp 2716 80
imp 2717 80
imp 948 2718
imp 2719 80
imp 675 676
imp 2720 2721
= 789 436
imp 2723 80
imp 1199 2724
imp 2725 80
imp 2726 80
all 2727
imp 2728 80
= 1212 17
imp 2730 80
all 2731
imp 2732 80
imp 2733 80
imp 1211 2734
imp 1210 2735
imp 2736 80
imp 2729 2737
imp 2738 80
imp 2739 80
imp 1147 2740
imp 2741 80
imp 2742 80
imp 1145 2743
imp 2744 80
imp 985 986
imp 2745 2746
all 2747
= 789 488
imp 2749 80
imp 1289 2750
imp 2751 80
imp 2752 80
all 2753
imp 2754 80
= 1302 17
imp 2756 80
all 2757
imp 2758 80
imp 2759 80
imp 1301 2760
imp 1300 2761
imp 2762 80
imp 2755 2763
imp 2764 80
imp 2765 80
imp 1258 2766
imp 2767 80
imp 2768 80
imp 1256 2769
imp 2770 80
imp 1612 523
imp 2772 80
imp 2773 80
imp 344 2774
imp 2775 80
imp 2776 80
all 2777
imp 2778 80
imp 2779 80
all 2780
imp 2781 80
imp 2782 1200
imp 2771 2783
all 2784
all 2785
imp 1875 791
imp 2787 80
imp 2788 80
all 2789
imp 2790 80
= 1584 17
imp 2792 80
all 2793
imp 2794 80
imp 2795 80
imp 801 2796
imp 1583 2797
imp 2798 80
imp 2791 2799
imp 2800 80
imp 2801 80
imp 757 2802
imp 2803 80
imp 2804 80
imp 1861 2805
imp 2806 80
imp 487 1275
all 2808
all 2809
imp 2810 523
imp 2811 80
imp 2812 80
imp 344 2813
imp 2814 80
imp 2815 80
all 2816
imp 2817 80
imp 2818 80
all 2819
imp 2820 80
imp 2821 833
imp 2807 2822
all 2823
all 2824
all 2825
spec 839 108 1060
spec 2826 123 2827
spec 2786 17 2828
spec 2748 1 2829
spec 2722 5 2830
mp 704 2831 1060
mp 743 2832 1060
mp 605 2702 2833
intro 2834
mp 2701 1060 2835
intro 2836
gen 2837
mp 706 2700 2838
intro 2839
dne 2840
mp 608 1060 2841
intro 2842
mp 709 2693 2843
intro 2844
dne 2845
intro 2846
intro 2847
gen 2848
gen 2849
gen 2850
gen 2851
mp 846 2619 2852
intro 2853
* 5 17
= 2855 123
= 535 212
= 211 650
imp 2858 80
all 2859
imp 2860 80
+ 655 123
= 17 2862
imp 2863 80
all 2864
imp 2865 80
imp 2866 80
imp 2861 2867
imp 2868 80
imp 2869 80
imp 777 2870
imp 2871 80
imp 2872 80
imp 344 2873
imp 2874 80
imp 2875 80
all 2876
imp 2877 80
imp 2878 80
all 2879
imp 2880 80
imp 954 1168
all 2882
all 2883
imp 2884 1499
imp 2885 80
imp 2886 80
imp 344 2887
imp 2888 80
imp 2889 80
all 2890
imp 2891 80
imp 2892 80
all 2893
imp 2894 80
imp 2884 974
imp 2896 80
imp 2897 80
imp 344 2898
imp 2899 80
imp 2900 80
all 2901
imp 2902 80
imp 2903 80
all 2904
imp 2905 80
imp 2906 100
imp 2895 2907
imp 1151 1275
all 2909
all 2910
= 211 1174
imp 2912 80
all 2913
imp 2914 80
+ 1179 123
= 17 2916
imp 2917 80
all 2918
imp 2919 80
imp 2920 80
imp 2915 2921
imp 2922 80
imp 2923 80
imp 2911 2924
imp 2925 80
imp 2926 80
imp 344 2927
imp 2928 80
imp 2929 80
all 2930
imp 2931 80
imp 2932 80
all 2933
imp 2934 80
imp 2911 1188
imp 2936 80
imp 2937 80
imp 344 2938
imp 2939 80
imp 2940 80
all 2941
imp 2942 80
imp 2943 80
all 2944
imp 2945 80
imp 2946 100
imp 2935 2947
all 2948
imp 487 1560
all 2950
all 2951
imp 2952 732
imp 2953 80
imp 2954 80
imp 344 2955
imp 2956 80
imp 2957 80
all 2958
imp 2959 80
imp 2960 80
all 2961
imp 2962 80
imp 2952 523
imp 2964 80
imp 2965 80
imp 344 2966
imp 2967 80
imp 2968 80
all 2969
imp 2970 80
imp 2971 80
all 2972
imp 2973 80
imp 2974 100
imp 2963 2975
all 2976
all 2977
spec 748 212 1060
spec 2978 108 2979
spec 2949 1 2980
spec 2908 5 2981
mp 788 2982 1060
mp 2881 2983 1060
subst 2857 1 5 2984 1060
intro 2985
mp 790 1060 1060
intro 2987
intro 2988
mp 792 1060 2989
intro 2990
dne 2991
mp 790 2986 2992
intro 2993
mp 788 1060 1060
intro 2995
intro 2996
mp 792 1060 2997
intro 2998
dne 2999
mp 788 2994 3000
intro 3001
mp 793 3002 1060
mp 2856 1060 3003
intro 3004
gen 3005
mp 795 1060 3006
intro 3007
dne 3008
intro 3009
mp 809 1060 1060
intro 3011
intro 3012
mp 811 1060 3013
intro 3014
dne 3015
mp 809 3010 3016
intro 3017
mp 796 1060 1060
intro 3019
intro 3020
mp 811 1060 3021
intro 3022
dne 3023
mp 796 3018 3024
intro 3025
mp 812 1060 1060
intro 3027
intro 3028
mp 814 1060 3029
intro 3030
dne 3031
mp 812 3026 3032
intro 3033
mp 757 1060 1060
intro 3035
intro 3036
mp 814 1060 3037
intro 3038
dne 3039
mp 757 3034 3040
intro 3041
mp 815 1060 1060
intro 3043
intro 3044
mp 817 1060 3045
intro 3046
dne 3047
mp 815 3042 3048
intro 3049
mp 755 1060 1060
intro 3051
intro 3052
mp 817 1060 3053
intro 3054
dne 3055
mp 755 3050 3056
intro 3057
mp 818 3058 1060
intro 3059
intro 3060
gen 3061
gen 3062
gen 3063
gen 3064
gen 3065
mp 840 2854 3066
intro 3067
= 156 958
imp 3069 80
all 3070
imp 3071 80
imp 3072 504
all 3073
all 3074
s 213
* 3076 5
s 3077
= 211 3078
imp 3079 80
all 3080
imp 3081 80
* 1 3078
+ 3083 123
= 17 3084
imp 3085 80
all 3086
imp 3087 80
imp 3088 80
imp 3082 3089
imp 3090 80
imp 3091 80
imp 3075 3092
imp 3093 80
imp 3094 80
imp 344 3095
imp 3096 80
imp 3097 80
all 3098
imp 3099 80
imp 3100 80
all 3101
imp 3102 80
= 373 3078
imp 3104 80
all 3105
imp 3106 80
+ 3083 108
= 17 3108
imp 3109 80
all 3110
imp 3111 80
imp 3112 80
imp 3107 3113
imp 3114 80
imp 3115 80
imp 3075 3116
imp 3117 80
imp 3118 80
imp 344 3119
imp 3120 80
imp 3121 80
all 3122
imp 3123 80
imp 3124 80
all 3125
imp 3126 80
imp 3127 100
imp 3103 3128
all 3129
all 3130
imp 747 3131
all 3132
= 211 331
imp 3134 80
all 3135
imp 3136 80
+ 336 123
= 17 3138
imp 3139 80
all 3140
imp 3141 80
imp 3142 80
imp 3137 3143
imp 3144 80
imp 3145 80
imp 2622 3146
imp 3147 80
imp 3148 80
imp 344 3149
imp 3150 80
imp 3151 80
all 3152
imp 3153 80
imp 3154 80
all 3155
imp 3156 80
imp 2633 100
imp 3157 3158
all 3159
all 3160
ind 747
mp 2633 2650 1060
subst 2289 1 51 3163 2298
spec 2648 5 2649
mp 3157 3165 1060
subst 870 51 1 3164 3166
intro 3167
intro 3168
gen 3169
gen 3170
mp 3161 3162 3171
* 1 123
= 17 3173
imp 3174 80
imp 675 3175
imp 3176 80
imp 3177 80
all 3178
= 156 1172
imp 3180 80
all 3181
imp 3182 80
imp 3183 645
all 3184
all 3185
s 431
* 3187 5
s 3188
= 373 3189
imp 3190 80
all 3191
imp 3192 80
* 1 3189
+ 3194 108
= 17 3195
imp 3196 80
all 3197
imp 3198 80
imp 3199 80
imp 3193 3200
imp 3201 80
imp 3202 80
imp 3186 3203
imp 3204 80
imp 3205 80
imp 344 3206
imp 3207 80
imp 3208 80
all 3209
imp 3210 80
imp 3211 80
all 3212
imp 3213 80
= 5 2585
imp 3215 80
imp 985 3216
imp 3217 80
imp 3218 80
all 3219
imp 3220 80
imp 3214 3221
imp 435 774
all 3223
all 3224
imp 3225 472
imp 3226 80
imp 3227 80
imp 344 3228
imp 3229 80
imp 3230 80
all 3231
imp 3232 80
imp 3233 80
all 3234
imp 3235 80
* 1 349
= 5 3237
imp 3238 80
imp 2782 3239
imp 3240 80
imp 3241 80
all 3242
imp 3243 80
imp 3236 3244
all 3245
spec 545 108 1060
spec 3246 17 3247
spec 3222 5 3248
mp 3103 3249 1060
= 17 2585
imp 3251 80
imp 985 3252
imp 3253 80
imp 3254 80
all 3255
= 211 3189
imp 3257 80
all 3258
imp 3259 80
+ 3194 123
= 17 3261
imp 3262 80
all 3263
imp 3264 80
imp 3265 80
imp 3260 3266
imp 3267 80
imp 3268 80
imp 3186 3269
imp 3270 80
imp 3271 80
imp 344 3272
imp 3273 80
imp 3274 80
all 3275
imp 3276 80
imp 3277 80
all 3278
imp 3279 80
= 156 1438
imp 3281 80
all 3282
imp 3283 80
imp 3284 774
all 3285
all 3286
s 958
* 3288 5
s 3289
= 373 3290
imp 3291 80
all 3292
imp 3293 80
* 1 3290
+ 3295 108
= 17 3296
imp 3297 80
all 3298
imp 3299 80
imp 3300 80
imp 3294 3301
imp 3302 80
imp 3303 80
imp 3287 3304
imp 3305 80
imp 3306 80
imp 344 3307
imp 3308 80
imp 3309 80
all 3310
imp 3311 80
imp 3312 80
all 3313
imp 3314 80
imp 1199 3239
imp 3316 80
imp 3317 80
all 3318
imp 3319 80
imp 3315 3320
imp 435 1168
all 3322
all 3323
imp 3324 472
imp 3325 80
imp 3326 80
imp 344 3327
imp 3328 80
imp 3329 80
all 3330
imp 3331 80
imp 3332 80
all 3333
imp 3334 80
* 1 436
= 5 3336
imp 3337 80
imp 2821 3338
imp 3339 80
imp 3340 80
all 3341
imp 3342 80
imp 3335 3343
all 3344
spec 545 123 1060
spec 3345 108 3346
spec 3321 5 3347
mp 3280 3348 1060
= 123 1
* 5 212
* 17 349
= 3352 1
mp 3251 1060 1060
intro 3354
intro 3355
mp 3253 1060 3356
intro 3357
dne 3358
subst 610 17 2585 3359 2024
= 3352 3237
= 1389 1174
imp 3362 80
all 3363
imp 3364 80
+ 1179 212
= 17 3366
imp 3367 80
all 3368
imp 3369 80
imp 3370 80
imp 3365 3371
imp 3372 80
imp 3373 80
imp 1171 3374
imp 3375 80
imp 3376 80
imp 344 3377
imp 3378 80
imp 3379 80
all 3380
imp 3381 80
imp 3382 80
all 3383
imp 3384 80
imp 1199 870
imp 3385 3386
= 211 1440
imp 3388 80
all 3389
imp 3390 80
+ 1445 123
= 17 3392
imp 3393 80
all 3394
imp 3395 80
imp 3396 80
imp 3391 3397
imp 3398 80
imp 3399 80
imp 1437 3400
imp 3401 80
imp 3402 80
imp 344 3403
imp 3404 80
imp 3405 80
all 3406
imp 3407 80
imp 3408 80
all 3409
imp 3410 80
imp 1465 100
imp 3411 3412
all 3413
spec 3414 5 1060
spec 3387 1 3415
= 108 3351
imp 3417 80
imp 1510 3418
mp 1510 1060 1060
intro 3420
intro 3421
mp 3419 1060 3422
intro 3423
dne 3424
mp 1510 3416 3425
mp 985 1060 1060
intro 3427
intro 3428
mp 3253 1060 3429
intro 3430
dne 3431
mp 985 3426 3432
refl 3351
law 3434
subst 3361 5 1 3433 3435
subst 3353 2585 17 3360 3436
mp 3417 1060 1060
intro 3438
intro 3439
mp 3419 1060 3440
intro 3441
dne 3442
subst 3350 3351 17 3437 3443
mp 2099 1060 3444
intro 3445
gen 3446
mp 3256 3349 3447
intro 3448
dne 3449
mp 37 1060 3450
intro 3451
gen 3452
mp 3179 3250 3453
intro 3454
dne 3455
intro 3456
intro 3457
gen 3458
gen 3459
intro 3460
gen 3461
mp 3133 3172 3462
gen 3463
mp 749 3068 3464
intro 3465
spec 406 0 1060
subst 554 51 1 2689 3467
mp 554 1060 3468
intro 3469
imp 534 554
imp 566 645
all 3472
all 3473
imp 3474 584
imp 3475 80
imp 3476 80
imp 344 3477
imp 3478 80
imp 3479 80
all 3480
imp 3481 80
imp 3482 80
all 3483
imp 3484 80
imp 3485 554
all 3486
spec 599 17 1060
= 402 328
imp 3489 80
all 3490
imp 3491 80
= 329 5
imp 3493 80
all 3494
imp 3495 80
imp 3496 554
imp 3492 3497
spec 2005 328 2006
spec 3498 17 3499
spec 98 51 1060
mp 3492 3500 3501
mp 604 1060 1060
intro 3503
intro 3504
mp 615 1060 3505
intro 3506
dne 3507
mp 604 3502 3508
mp 886 3488 3509
spec 3487 5 3510
spec 3471 1 3511
mp 595 3512 1060
mp 554 1060 3513
intro 3514
mp 709 3470 3515
intro 3516
dne 3517
intro 3518
intro 3519
gen 3520
gen 3521
gen 3522
gen 3523
mp 719 3466 3524
intro 3525
imp 483 554
all 3527
imp 597 3528
all 3529
imp 397 554
all 3531
ind 597
imp 2633 398
spec 400 5 1060
spec 3534 1 3535
mp 397 3536 1060
subst 2289 1 51 3537 2298
spec 88 51 1060
subst 554 51 1 3538 3539
intro 3540
gen 3541
mp 3532 3533 3542
= 5 3173
imp 3544 80
imp 675 3545
imp 3546 80
imp 3547 80
all 3548
imp 3549 80
imp 3127 3550
imp 435 645
all 3552
all 3553
imp 3554 472
imp 3555 80
imp 3556 80
imp 344 3557
imp 3558 80
imp 3559 80
all 3560
imp 3561 80
imp 3562 80
all 3563
imp 3564 80
imp 487 774
all 3566
all 3567
imp 3568 523
imp 3569 80
imp 3570 80
imp 344 3571
imp 3572 80
imp 3573 80
all 3574
imp 3575 80
imp 3576 80
all 3577
imp 3578 80
imp 3579 3216
imp 3580 80
imp 3581 80
all 3582
imp 3583 80
imp 3565 3584
all 3585
spec 545 17 1060
spec 3586 5 3587
spec 3551 1 3588
mp 483 3589 1060
mp 536 1060 1060
intro 3591
intro 3592
mp 538 1060 3593
intro 3594
dne 3595
subst 1724 5 535 3596 1972
spec 561 1 1060
spec 560 108 3598
spec 1238 1 1060
mp 534 1060 1060
intro 3601
intro 3602
mp 538 1060 3603
intro 3604
dne 3605
mp 534 3600 3606
mp 554 3599 3607
mp 1115 3608 1060
subst 554 535 5 3597 3609
mp 550 1060 3610
intro 3611
gen 3612
mp 541 3590 3613
intro 3614
dne 3615
intro 3616
gen 3617
intro 3618
gen 3619
mp 3530 3543 3620
intro 3621
gen 3622
mp 600 3526 3623
intro 3624
* 51 51
+ 3626 1
= 3627 66
imp 3628 80
all 3629
imp 3630 80
= 402 3626
imp 3632 80
all 3633
imp 3634 80
= 3627 5
imp 3636 80
all 3637
imp 3638 80
imp 3639 554
imp 3635 3640
spec 2005 3626 2006
spec 3641 56 3642
= 51 3626
= 51 1
imp 3645 554
spec 106 51 1060
spec 3646 3626 3647
= 1 3626
spec 53 51 1060
refl 3626
law 3651
subst 3649 3626 51 3650 3652
mp 3644 3648 3653
mp 3635 3643 3654
= 3627 144
imp 3656 80
all 3657
imp 3658 80
imp 554 3659
imp 886 3660
spec 1122 51 1126
spec 3661 1 3662
mp 550 3663 1060
mp 554 3664 1060
mp 3631 3655 3665
intro 3666
intro 3667
gen 3668
gen 3669
mp 562 3625 3670
intro 3671
imp 3179 80
= 108 2585
imp 3674 80
imp 985 3675
imp 3676 80
imp 3677 80
all 3678
imp 3679 80
* 213 17
s 3681
= 7 3682
imp 3683 80
all 3684
imp 3685 80
* 1 3682
+ 3687 5
= 108 3688
imp 3689 80
all 3690
imp 3691 80
imp 3692 80
imp 3686 3693
imp 3694 80
imp 3695 80
all 3696
= 212 272
imp 3698 80
all 3699
imp 3700 80
imp 3701 80
imp 270 3702
imp 3703 80
imp 3704 80
all 3705
imp 3706 80
all 3707
spec 429 5 1060
spec 3708 1 3709
spec 427 108 3710
= 123 3237
imp 3712 80
imp 1199 3713
imp 3714 80
imp 3715 80
all 3716
imp 3717 80
spec 3716 1 1060
= 123 337
imp 3720 80
all 3721
imp 3722 80
imp 3723 80
imp 335 3724
imp 3725 80
= 349 272
imp 3727 80
all 3728
imp 3729 80
imp 3730 80
imp 270 3731
imp 3732 80
= 349 637
imp 3734 80
all 3735
imp 3736 80
imp 3737 80
imp 636 3738
imp 3739 80
imp 3733 3740
imp 628 3741
all 3742
all 3743
= 156 650
imp 3745 80
all 3746
imp 3747 80
+ 655 17
= 123 3749
imp 3750 80
all 3751
imp 3752 80
imp 3753 80
imp 3748 3754
imp 3755 80
imp 3756 80
imp 3744 3757
imp 3758 80
imp 3759 80
imp 3726 3760
imp 3761 80
imp 3762 80
all 3763
imp 3764 80
spec 983 17 1060
s 1048
= 329 3767
imp 3768 80
all 3769
imp 3770 80
* 1 3767
+ 3772 51
= 108 3773
imp 3774 80
all 3775
imp 3776 80
imp 3777 80
imp 3771 3778
imp 3779 80
* 155 123
s 3781
= 7 3782
imp 3783 80
all 3784
imp 3785 80
* 1 3782
+ 3787 5
= 212 3788
imp 3789 80
all 3790
imp 3791 80
imp 3792 80
imp 3786 3793
imp 3794 80
* 353 123
s 3796
= 491 3797
imp 3798 80
all 3799
imp 3800 80
* 1 3797
+ 3802 489
= 212 3803
imp 3804 80
all 3805
imp 3806 80
imp 3807 80
imp 3801 3808
imp 3809 80
imp 3795 3810
imp 487 3811
all 3812
all 3813
imp 3814 3696
imp 3815 80
imp 3816 80
imp 3780 3817
imp 3818 80
spec 3763 5 1060
mp 3780 1060 1060
= 373 1172
imp 3822 80
all 3823
imp 3824 80
* 233 212
s 3826
= 7 3827
imp 3828 80
all 3829
imp 3830 80
* 1 3827
+ 3832 5
= 349 3833
imp 3834 80
all 3835
imp 3836 80
imp 3837 80
imp 3831 3838
imp 3839 80
s 233
* 3841 212
s 3842
= 632 3843
imp 3844 80
all 3845
imp 3846 80
* 1 3843
+ 3848 630
= 349 3849
imp 3850 80
all 3851
imp 3852 80
imp 3853 80
imp 3847 3854
imp 3855 80
imp 3840 3856
imp 3825 3857
* 155 349
s 3859
= 7 3860
imp 3861 80
all 3862
imp 3863 80
* 1 3860
+ 3865 5
= 436 3866
imp 3867 80
all 3868
imp 3869 80
imp 3870 80
imp 3864 3871
imp 3872 80
* 353 349
s 3874
= 761 3875
imp 3876 80
all 3877
imp 3878 80
* 1 3875
+ 3880 759
= 436 3881
imp 3882 80
all 3883
imp 3884 80
imp 3885 80
imp 3879 3886
imp 3887 80
imp 3873 3888
imp 3284 3889
all 3890
spec 3891 5 1060
spec 3858 1 3892
= 1251 958
imp 3894 80
all 3895
imp 3896 80
= 1537 5
imp 3898 80
all 3899
imp 3900 80
imp 3901 2556
imp 2162 3902
= 211 17
imp 3904 80
all 3905
imp 3906 80
imp 104 2336
imp 3907 3908
all 3909
spec 121 6 1060
spec 3910 349 3911
spec 3903 431 3912
mp 487 3913 1060
spec 98 349 1060
mp 3897 3914 3915
mp 3072 3893 3916
mp 3795 3917 1060
intro 3918
intro 3919
gen 3920
gen 3921
mp 3814 1060 3922
mp 3695 3923 1060
intro 3924
mp 3816 3821 3925
intro 3926
mp 3819 3820 3927
intro 3928
mp 3765 3766 3929
intro 3930
mp 985 1060 3931
* 3076 17
s 3933
= 352 3934
imp 3935 80
all 3936
imp 3937 80
* 1 3934
+ 3939 350
= 108 3940
imp 3941 80
all 3942
imp 3943 80
imp 3944 80
imp 3938 3945
imp 3946 80
= 211 3934
imp 3948 80
all 3949
imp 3950 80
+ 3939 123
= 108 3952
imp 3953 80
all 3954
imp 3955 80
imp 3956 80
imp 3951 3957
imp 3958 80
* 3187 108
s 3960
= 1389 3961
imp 3962 80
all 3963
imp 3964 80
* 1 3961
+ 3966 212
= 123 3967
imp 3968 80
all 3969
imp 3970 80
imp 3971 80
imp 3965 3972
imp 3973 80
= 7 3961
imp 3975 80
all 3976
imp 3977 80
+ 3966 5
= 123 3979
imp 3980 80
all 3981
imp 3982 80
imp 3983 80
imp 3978 3984
imp 3985 80
imp 3986 3350
imp 3974 3987
* 3288 123
s 3989
= 156 3990
imp 3991 80
all 3992
imp 3993 80
* 1 3990
+ 3995 17
= 212 3996
imp 3997 80
all 3998
imp 3999 80
imp 4000 80
imp 3994 4001
imp 4002 80
= 7 3990
imp 4004 80
all 4005
imp 4006 80
+ 3995 5
= 212 4008
imp 4009 80
all 4010
imp 4011 80
imp 4012 80
imp 4007 4013
imp 4014 80
imp 4015 100
imp 4003 4016
all 4017
= 156 3827
imp 4019 80
all 4020
imp 4021 80
+ 3832 17
= 349 4023
imp 4024 80
all 4025
imp 4026 80
imp 4027 80
imp 4022 4028
imp 4029 80
imp 3840 100
imp 4030 4031
all 4032
all 4033
= 436 301
imp 4035 80
all 4036
imp 4037 80
imp 4038 80
imp 299 4039
imp 4040 80
= 436 313
imp 4042 80
all 4043
imp 4044 80
imp 4045 80
imp 312 4046
imp 4047 80
imp 4048 100
imp 4041 4049
all 4050
all 4051
all 4052
spec 326 17 1060
spec 4053 5 4054
spec 4034 210 4055
spec 4018 108 4056
spec 3988 2585 4057
mp 3959 4058 1060
= 1389 213
imp 4060 80
all 4061
imp 4062 80
= 2475 431
imp 4064 80
all 4065
imp 4066 80
* 431 108
s 4068
= 7 4069
imp 4070 80
all 4071
imp 4072 80
* 1 4069
+ 4074 5
= 123 4075
imp 4076 80
all 4077
imp 4078 80
imp 4079 80
imp 4073 4080
imp 4081 80
= 439 3961
imp 4083 80
all 4084
imp 4085 80
+ 3966 437
= 123 4087
imp 4088 80
all 4089
imp 4090 80
imp 4091 80
imp 4086 4092
imp 4093 80
imp 4082 4094
imp 4067 4095
imp 3072 3811
all 4097
spec 4098 123 1060
spec 4096 1 4099
spec 88 210 1060
mp 4063 4100 4101
mp 3695 4102 1060
mp 3947 4059 4103
mp 3674 3932 4104
intro 4105
mp 3677 3719 4106
intro 4107
mp 3718 1060 4108
intro 4109
gen 4110
mp 3697 3711 4111
intro 4112
dne 4113
intro 4114
mp 471 1060 1060
intro 4116
intro 4117
mp 473 1060 4118
intro 4119
dne 4120
mp 471 4115 4121
intro 4122
mp 455 1060 1060
intro 4124
intro 4125
mp 473 1060 4126
intro 4127
dne 4128
mp 455 4123 4129
intro 4130
mp 474 1060 1060
intro 4132
intro 4133
mp 476 1060 4134
intro 4135
dne 4136
mp 474 4131 4137
intro 4138
mp 344 1060 1060
intro 4140
intro 4141
mp 476 1060 4142
intro 4143
dne 4144
mp 344 4139 4145
intro 4146
mp 477 4147 1060
mp 3680 1060 4148
intro 4149
gen 4150
mp 479 1060 4151
intro 4152
dne 4153
mp 3673 1060 4154
intro 4155
gen 4156
mp 482 1060 4157
intro 4158
dne 4159
intro 4160
gen 4161
gen 4162
gen 4163
mp 546 3672 4164
intro 4165
imp 288 80
all 4167
* 295 1
+ 4169 5
= 4170 17
imp 4171 80
all 4172
imp 4173 80
imp 4174 80
imp 312 4175
imp 4176 80
imp 4177 80
all 4178
imp 4179 80
* 180 5
spec 418 4181 1060
spec 4180 17 4182
imp 320 80
all 4184
imp 4185 80
spec 4184 1 1060
= 4170 212
imp 4188 80
all 4189
imp 4190 80
imp 4191 80
imp 312 4192
imp 4193 80
imp 4194 320
* 155 212
s 4196
= 7 4197
imp 4198 80
all 4199
imp 4200 80
* 4197 1
+ 4202 5
= 4203 349
imp 4204 80
all 4205
imp 4206 80
imp 4207 80
imp 4201 4208
imp 4209 80
* 1 4197
+ 4211 5
= 349 4212
imp 4213 80
all 4214
imp 4215 80
imp 4216 80
imp 4201 4217
imp 4218 80
imp 4210 4219
all 4220
= 281 436
imp 4222 80
all 4223
imp 4224 80
imp 4225 80
imp 270 4226
imp 4227 80
= 436 272
imp 4229 80
all 4230
imp 4231 80
imp 4232 80
imp 270 4233
imp 4234 80
imp 4228 4235
all 4236
all 4237
spec 423 108 1060
spec 4238 17 4239
spec 4221 5 4240
spec 4195 1 4241
mp 288 4242 1060
mp 279 4187 4243
intro 4244
mp 4186 1060 4245
intro 4246
gen 4247
mp 4168 4183 4248
intro 4249
dne 4250
gen 4251
gen 4252
gen 4253
mp 430 4166 4254
intro 4255
mp 270 1060 1060
intro 4257
intro 4258
mp 287 1060 4259
intro 4260
dne 4261
mp 270 1060 4262
mp 285 1060 1060
intro 4264
intro 4265
mp 287 1060 4266
intro 4267
dne 4268
spec 303 1 1060
* 295 5
+ 4271 17
= 4272 42
= 4169 300
spec 63 266 1060
spec 4274 1 4275
refl 281
law 4277
subst 4273 280 271 4276 4278
= 1 4272
subst 4280 281 123 1060 4278
subst 2388 281 272 4279 4281
mp 273 4270 4282
intro 4283
mp 305 1060 4284
intro 4285
gen 4286
mp 284 4269 4287
intro 4288
dne 4289
mp 276 4263 4290
intro 4291
intro 4292
gen 4293
gen 4294
gen 4295
gen 4296
mp 424 4256 4297
intro 4298
= 251 155
imp 4300 80
all 4301
imp 4302 80
imp 4303 80
imp 250 4304
imp 4305 80
imp 4306 80
all 4307
imp 4308 80
imp 417 4309
all 4310
= 7 155
imp 4312 80
all 4313
imp 4314 80
+ 2416 5
= 4316 0
imp 4317 80
all 4318
imp 4319 80
imp 4320 80
imp 4315 4321
imp 4322 80
imp 4323 80
all 4324
imp 4325 80
ind 417
+ 55 0
= 4328 0
imp 4329 80
all 4330
imp 4331 80
imp 4332 80
imp 406 4333
imp 4334 80
spec 4324 0 1060
spec 406 1 1060
mp 406 1060 4337
* 180 0
+ 4339 0
= 4340 0
spec 4330 0 1060
* 6 0
+ 4343 0
= 4344 1
mul0 180
law 4346
add0 4339
law 4348
subst 4345 4339 0 4347 4349
mp 4341 4342 4350
intro 4351
mp 4332 4338 4352
intro 4353
mp 4335 4336 4354
intro 4355
mp 4326 4327 4356
= 7 210
imp 4358 80
all 4359
imp 4360 80
+ 221 5
= 4362 233
imp 4363 80
all 4364
imp 4365 80
imp 4366 80
imp 4361 4367
imp 4368 80
imp 4369 80
all 4370
imp 4371 80
mp 411 1060 1060
intro 4373
intro 4374
mp 413 1060 4375
intro 4376
dne 4377
= 7 213
imp 4379 80
all 4380
imp 4381 80
* 213 1
+ 4383 5
= 4384 210
imp 4385 80
all 4386
imp 4387 80
imp 4388 80
imp 4382 4389
imp 4390 80
imp 4391 80
all 4392
imp 4393 80
= 6 233
imp 4395 80
+ 353 1
= 4397 210
imp 4398 80
all 4399
imp 4400 80
+ 221 155
= 4402 233
imp 4403 80
all 4404
imp 4405 80
imp 4406 80
imp 4401 4407
imp 4408 80
spec 4392 6 1060
= 156 210
imp 4411 80
all 4412
imp 4413 80
= 155 1
imp 4415 80
+ 3841 1
= 4417 5
imp 4418 80
all 4419
imp 4420 80
imp 4416 4421
imp 2556 4422
spec 197 6 1060
spec 4423 233 4424
mp 4414 4425 1060
mp 4396 4426 1060
mp 4401 1060 4427
+ 238 6
= 4429 155
spec 4404 1 1060
+ 218 155
= 4432 1
s 251
+ 218 17
s 4435
= 4436 180
refl 4434
law 4438
subst 4437 251 17 1060 4439
addS 238 5
law 4441
subst 4433 4434 155 4440 4442
mp 4430 4431 4443
intro 4444
mp 4406 4428 4445
intro 4446
mp 4409 4410 4447
intro 4448
mp 4394 1060 4449
intro 4450
+ 221 0
= 4452 233
imp 4453 80
all 4454
imp 4455 80
imp 4456 80
imp 2332 4457
imp 4458 80
spec 4392 0 1060
spec 406 108 1060
mp 2332 1060 4461
* 233 180
+ 4463 0
= 4464 155
spec 4454 180 1060
* 210 6
+ 4467 0
= 4468 1
+ 238 233
+ 218 210
= 4471 1
+ 61 1
+ 61 155
= 4473 4474
= 1 210
= 1 155
refl 6
law 4478
subst 4477 6 233 1060 4479
refl 233
law 4481
subst 4476 233 6 4480 4482
+ 55 6
refl 4484
law 4485
subst 4475 6 233 4483 4486
subst 4472 4429 155 4443 4487
mulS 233 1
law 4489
add0 4463
law 4491
subst 4469 4463 4470 4490 4492
subst 4469 4470 155 4488 4493
mp 4465 4466 4494
intro 4495
mp 4456 4462 4496
intro 4497
mp 4459 4460 4498
intro 4499
mp 4394 1060 4500
intro 4501
mp 4396 4451 4502
intro 4503
dne 4504
mp 4394 1060 4505
intro 4506
gen 4507
mp 410 4378 4508
intro 4509
dne 4510
intro 4511
mp 250 1060 1060
intro 4513
intro 4514
mp 413 1060 4515
intro 4516
dne 4517
mp 250 4512 4518
mp 4372 1060 4519
intro 4520
gen 4521
mp 416 1060 4522
intro 4523
dne 4524
intro 4525
gen 4526
mp 4311 4357 4527
gen 4528
mp 419 4299 4529
intro 4530
gen 2013
mp 407 4531 4532
intro 4533
= 5 51
= 17 51
= 211 3767
imp 4537 80
all 4538
imp 4539 80
+ 3772 123
= 108 4541
imp 4542 80
all 4543
imp 4544 80
imp 4545 80
imp 4540 4546
imp 4547 80
= 7 3767
imp 4549 80
all 4550
imp 4551 80
+ 3772 5
= 108 4553
imp 4554 80
all 4555
imp 4556 80
imp 4557 80
imp 4552 4558
imp 4559 80
imp 4560 2152
imp 4548 4561
s 1090
= 156 4563
imp 4564 80
all 4565
imp 4566 80
* 1 4563
+ 4568 17
= 123 4569
imp 4570 80
all 4571
imp 4572 80
imp 4573 80
imp 4567 4574
imp 4575 80
= 7 4563
imp 4577 80
all 4578
imp 4579 80
+ 4568 5
= 123 4581
imp 4582 80
all 4583
imp 4584 80
imp 4585 80
imp 4580 4586
imp 4587 80
imp 4588 100
imp 4576 4589
all 4590
= 349 301
imp 4592 80
all 4593
imp 4594 80
imp 4595 80
imp 299 4596
imp 4597 80
= 349 313
imp 4599 80
all 4600
imp 4601 80
imp 4602 80
imp 312 4603
imp 4604 80
imp 4605 100
imp 4598 4606
all 4607
all 4608
all 4609
spec 326 5 1060
spec 4610 1 4611
spec 324 0 4612
spec 4591 17 4613
spec 4562 51 4614
mp 385 4615 1060
mp 344 4616 1060
intro 4617
mp 385 1060 1060
intro 4619
intro 4620
mp 387 1060 4621
intro 4622
dne 4623
mp 385 4618 4624
intro 4625
mp 372 1060 1060
intro 4627
intro 4628
mp 387 1060 4629
intro 4630
dne 4631
mp 372 4626 4632
intro 4633
mp 388 1060 1060
intro 4635
intro 4636
mp 390 1060 4637
intro 4638
dne 4639
mp 388 4634 4640
intro 4641
mp 390 1060 4142
intro 4643
dne 4644
mp 344 4642 4645
intro 4646
mp 391 4647 1060
mp 4536 1060 4648
intro 4649
gen 4650
mp 393 1060 4651
intro 4652
dne 4653
mp 4535 1060 4654
intro 4655
gen 4656
mp 396 1060 4657
intro 4658
dne 4659
intro 4660
gen 4661
gen 4662
mp 401 4534 4663
intro 4664
+ 4169 17
= 4666 212
imp 4667 80
all 4668
imp 4669 80
imp 4670 80
imp 299 4671
imp 4672 80
* 210 212
s 4674
= 373 4675
imp 4676 80
all 4677
imp 4678 80
* 4675 1
+ 4680 108
= 4681 349
imp 4682 80
all 4683
imp 4684 80
imp 4685 80
imp 4679 4686
imp 4687 80
= 7 4675
imp 4689 80
all 4690
imp 4691 80
+ 4680 5
= 4693 349
imp 4694 80
all 4695
imp 4696 80
imp 4697 80
imp 4692 4698
imp 4699 80
imp 4700 870
imp 4688 4701
* 213 349
s 4703
= 156 4704
imp 4705 80
all 4706
imp 4707 80
* 4704 1
+ 4709 17
= 4710 436
imp 4711 80
all 4712
imp 4713 80
imp 4714 80
imp 4708 4715
imp 4716 80
= 7 4704
imp 4718 80
all 4719
imp 4720 80
+ 4709 5
= 4722 436
imp 4723 80
all 4724
imp 4725 80
imp 4726 80
imp 4721 4727
imp 4728 80
imp 4729 100
imp 4717 4730
all 4731
= 239 488
imp 4733 80
all 4734
imp 4735 80
imp 4736 80
imp 237 4737
imp 4738 80
= 251 488
imp 4740 80
all 4741
imp 4742 80
imp 4743 80
imp 250 4744
imp 4745 80
imp 4746 100
imp 4739 4747
all 4748
all 4749
spec 263 123 1060
spec 4750 265 4751
spec 4732 5 4752
spec 4702 1 4753
* 1 4675
+ 4755 5
= 349 4756
imp 4757 80
all 4758
imp 4759 80
imp 4760 80
imp 4692 4761
imp 4762 80
imp 4763 4700
* 3860 1
+ 4765 5
= 4766 436
imp 4767 80
all 4768
imp 4769 80
imp 4770 80
imp 3864 4771
imp 4772 80
imp 3873 4773
all 4774
= 488 272
imp 4776 80
all 4777
imp 4778 80
imp 4779 80
imp 270 4780
imp 4781 80
= 281 488
imp 4783 80
all 4784
imp 4785 80
imp 4786 80
imp 270 4787
imp 4788 80
imp 4782 4789
all 4790
all 4791
spec 292 123 1060
spec 4792 108 4793
spec 4775 17 4794
spec 4764 5 4795
mp 308 4796 1060
mp 4673 4754 4797
spec 4764 1 4795
mp 320 4799 1060
mp 4194 4798 4800
intro 4801
intro 4802
gen 4803
gen 4804
gen 4805
gen 4806
gen 4807
mp 327 4665 4808
intro 4809
mp 278 1060 4259
intro 4811
dne 4812
mp 270 1060 4813
mp 276 1060 1060
intro 4815
intro 4816
mp 278 1060 4817
intro 4818
dne 4819
spec 4668 1 1060
= 4272 1
subst 1133 123 272 1060 2524
subst 4822 272 123 4823 4279
mp 282 4821 4824
intro 4825
mp 4670 1060 4826
intro 4827
gen 4828
mp 275 4820 4829
intro 4830
dne 4831
mp 285 4814 4832
intro 4833
intro 4834
gen 4835
gen 4836
gen 4837
gen 4838
mp 293 4810 4839
intro 4840
imp 223 80
all 4842
= 219 4435
+ 1 108
= 2510 4845
imp 4846 2126
spec 2516 17 2517
spec 4847 218 4848
+ 3681 123
= 4850 1
= 349 1
+ 4383 108
+ 3681 108
= 4853 4854
= 8 108
imp 4856 80
all 4857
imp 4858 80
imp 4859 870
imp 117 4860
spec 201 5 1060
spec 4861 1 4862
= 373 213
imp 4864 80
all 4865
imp 4866 80
= 211 431
imp 4868 80
all 4869
imp 4870 80
+ 508 108
= 4872 349
+ 4383 123
= 4874 349
imp 4875 191
imp 4873 4876
imp 4871 4877
= 1389 958
imp 4879 80
all 4880
imp 4881 80
+ 649 123
= 4883 436
* 431 1
+ 4885 212
= 4886 436
imp 4887 191
imp 4884 4888
imp 4882 4889
all 4890
= 2475 1172
imp 4892 80
all 4893
imp 4894 80
+ 959 212
= 4896 488
* 958 1
+ 4898 17
= 4899 488
imp 4900 191
imp 4897 4901
imp 4895 4902
all 4903
all 4904
= 211 1438
imp 4906 80
all 4907
imp 4908 80
+ 1173 108
= 4910 629
* 1172 1
+ 4912 17
= 4913 629
imp 4914 191
imp 4911 4915
imp 4909 4916
all 4917
all 4918
all 4919
all 2443
spec 231 212 1060
spec 4921 123 4922
spec 4920 17 4923
spec 4905 108 4924
spec 4891 1 4925
spec 4878 5 4926
mp 4867 4927 1060
mp 223 4928 1060
mp 220 4929 1060
mp 104 4863 4930
= 1389 431
imp 4932 80
all 4933
imp 4934 80
= 4850 349
= 4853 349
imp 4937 4859
imp 4936 4938
imp 4935 4939
= 2475 958
imp 4941 80
all 4942
imp 4943 80
+ 649 212
= 4945 436
+ 4885 123
= 4947 436
imp 4948 191
imp 4946 4949
imp 4944 4950
all 4951
= 2488 1172
imp 4953 80
all 4954
imp 4955 80
+ 959 349
= 4957 488
imp 4958 4901
imp 4956 4959
all 4960
all 4961
spec 4920 108 4923
spec 4962 17 4963
spec 4952 5 4964
spec 4940 1 4965
mp 217 4966 1060
mp 220 4967 1060
mp 223 4968 1060
mp 191 4931 4969
subst 1724 5 1 4970 1972
subst 2289 1 5 4971 2298
refl 4435
law 4973
subst 4855 5 1 4972 4974
= 1 4872
refl 222
law 4977
subst 4976 222 212 1060 4978
subst 4852 222 4435 4975 4979
subst 4851 212 4435 4980 1060
mp 4844 4849 4981
mp 2099 1060 4982
intro 4983
gen 4984
mp 4843 1060 4985
intro 4986
dne 4987
mp 37 1060 4988
intro 4989
gen 4990
mp 242 1060 4991
intro 4992
dne 4993
intro 4994
mp 255 1060 1060
intro 4996
intro 4997
mp 257 1060 4998
intro 4999
dne 5000
mp 255 4995 5001
intro 5002
mp 257 1060 4515
intro 5004
dne 5005
mp 250 5003 5006
intro 5007
mp 258 5008 1060
intro 5009
mp 243 1060 1060
intro 5011
intro 5012
mp 245 1060 5013
intro 5014
dne 5015
mp 243 5010 5016
intro 5017
mp 237 1060 1060
intro 5019
intro 5020
mp 245 1060 5021
intro 5022
dne 5023
mp 237 5018 5024
intro 5025
mp 246 5026 1060
intro 5027
intro 5028
gen 5029
gen 5030
gen 5031
gen 5032
mp 264 4841 5033
intro 5034
s 4850
+ 5036 1
= 5037 4850
imp 5038 80
all 5039
imp 5040 80
spec 168 219 1060
+ 4872 1
= 5043 4850
imp 5044 80
all 5045
imp 5046 80
= 5037 4872
imp 5048 80
all 5049
imp 5050 80
+ 4068 212
s 5052
+ 5053 1
* 431 17
+ 5055 123
= 5054 5056
imp 5057 80
all 5058
imp 5059 80
+ 5056 1
= 5061 5
imp 5062 80
all 5063
imp 5064 80
= 5054 5
imp 5066 80
all 5067
imp 5068 80
imp 5065 5069
imp 5060 5070
* 958 123
+ 5072 349
s 5073
+ 5074 1
= 5075 17
imp 5076 80
all 5077
imp 5078 80
= 5075 5
imp 5080 80
all 5081
imp 5082 80
imp 104 5083
imp 5079 5084
all 5085
s 219
spec 121 5087 1060
spec 5086 222 5088
spec 5071 219 5089
+ 3681 213
+ 5091 1
= 5092 4872
imp 5093 80
all 5094
imp 5095 80
= 5037 5091
imp 5097 80
all 5098
imp 5099 80
+ 4068 431
= 5054 5101
imp 5102 80
all 5103
imp 5104 80
+ 5101 1
= 5106 5
imp 5107 80
all 5108
imp 5109 80
imp 5110 5069
imp 5105 5111
spec 5086 4471 5088
spec 5112 222 5113
+ 3681 210
+ 5115 1
= 5116 5091
imp 5117 80
all 5118
imp 5119 80
= 5037 5115
imp 5121 80
all 5122
imp 5123 80
+ 4068 213
= 5054 5125
imp 5126 80
all 5127
imp 5128 80
+ 5125 1
= 5130 5
imp 5131 80
all 5132
imp 5133 80
imp 5134 5069
imp 5129 5135
+ 218 233
spec 5086 5137 5088
spec 5136 4471 5138
= 5087 5137
= 5036 1
imp 5141 5069
spec 106 5087 1060
spec 5142 5137 5143
= 1 5115
addS 218 108
law 5146
refl 5137
law 5148
subst 5145 5137 5087 5147 5149
mp 5140 5144 5150
mp 5124 5139 5151
+ 3681 1
= 5153 3681
imp 5154 80
all 5155
imp 5156 80
+ 4068 1
= 5158 4068
imp 5159 80
all 5160
imp 5161 80
+ 4068 5
= 5130 5163
imp 5164 80
all 5165
imp 5166 80
imp 2584 5167
imp 5162 5168
+ 5072 1
= 5170 5072
imp 5171 80
all 5172
imp 5173 80
+ 5072 17
+ 5175 1
+ 5072 5
= 5176 5177
imp 5178 80
all 5179
imp 5180 80
imp 104 5181
imp 5174 5182
all 5183
* 1172 212
+ 5185 1
= 5186 108
imp 5187 80
all 5188
imp 5189 80
+ 5185 17
+ 5191 1
= 5192 131
imp 5193 80
all 5194
imp 5195 80
imp 104 5196
imp 5190 5197
all 5198
all 5199
spec 140 218 1060
spec 5200 218 5201
spec 5184 233 5202
spec 5169 210 5203
spec 88 218 1060
mp 5157 5204 5205
mp 217 5206 1060
mp 5120 5152 5207
mp 5100 5114 5208
+ 508 1
= 5210 4872
imp 5211 80
all 5212
imp 5213 80
= 5092 508
imp 5215 80
all 5216
imp 5217 80
= 5106 5055
imp 5219 80
all 5220
imp 5221 80
+ 5055 1
= 5223 5
imp 5224 80
all 5225
imp 5226 80
imp 5227 5110
imp 5222 5228
+ 5072 958
+ 5230 1
= 5231 17
imp 5232 80
all 5233
imp 5234 80
= 5231 5
imp 5236 80
all 5237
imp 5238 80
imp 104 5239
imp 5235 5240
all 5241
spec 121 4471 1060
spec 5242 221 5243
spec 5229 222 5244
* 213 155
+ 5246 1
= 5247 508
imp 5248 80
all 5249
imp 5250 80
= 5092 5246
imp 5252 80
all 5253
imp 5254 80
* 431 233
= 5106 5256
imp 5257 80
all 5258
imp 5259 80
+ 5256 1
= 5261 5
imp 5262 80
all 5263
imp 5264 80
imp 5265 5110
imp 5260 5266
spec 5242 4467 5243
spec 5267 221 5268
= 4471 4467
= 5091 1
imp 5271 5110
spec 106 4471 1060
spec 5272 4467 5273
= 1 5246
mulS 210 5
law 5276
refl 4467
law 5278
subst 5275 4467 4471 5277 5279
mp 5270 5274 5280
mp 5255 5269 5281
= 5261 649
imp 5283 80
all 5284
imp 5285 80
imp 2556 5286
imp 4067 5287
= 2488 958
imp 5289 80
all 5290
imp 5291 80
* 958 17
+ 5293 1
= 5294 959
imp 5295 80
all 5296
imp 5297 80
imp 104 5298
imp 5292 5299
all 5300
+ 1172 1
= 5302 108
imp 5303 80
all 5304
imp 5305 80
* 1172 17
+ 5307 1
= 5308 144
imp 5309 80
all 5310
imp 5311 80
imp 104 5312
imp 5306 5313
all 5314
all 5315
spec 153 210 1060
spec 5316 210 5317
spec 5301 6 5318
spec 5288 1 5319
mp 4063 5320 4101
mp 173 5321 1060
mp 5251 5282 5322
mp 5218 5245 5323
= 222 222
spec 5212 17 1060
mp 5325 5326 4978
intro 5327
mp 5214 5324 5328
mp 5096 5209 5329
mp 5051 5090 5330
= 222 219
= 4872 1
imp 5333 5065
spec 106 222 1060
spec 5334 219 5335
= 1 4850
refl 219
law 5338
subst 5337 219 212 1060 5339
subst 5333 212 219 5340 1060
mp 5332 5336 5341
mp 5047 5331 5342
mp 5041 5042 5343
intro 5344
imp 191 80
spec 208 1 1060
spec 207 5 5347
mp 5346 5348 1060
mp 173 5345 5349
intro 5350
dne 5351
intro 5352
intro 5353
intro 5354
gen 5355
gen 5356
gen 5357
gen 5358
gen 5359
gen 5360
mp 232 5035 5361
intro 5362
imp 2289 80
spec 197 1 1060
spec 196 5 5365
imp 117 80
imp 5367 4859
spec 193 5 1060
spec 5368 1 5369
mp 187 5370 1060
mp 191 5366 5371
imp 870 117
spec 106 5 1060
spec 5373 1 5374
subst 2289 1 5 1060 2298
mp 100 5375 5376
mp 104 1060 5377
intro 5378
mp 5364 5372 5379
intro 5380
gen 5381
gen 5382
mp 209 5363 5383
intro 5384
= 156 17
imp 5386 80
all 5387
imp 5388 80
spec 168 5 1060
= 373 17
imp 5391 80
all 5392
imp 5393 80
imp 104 2556
imp 5394 5395
spec 3910 1 3911
spec 5396 5 5397
imp 871 2556
imp 117 5399
spec 197 5 1060
spec 5400 1 5401
mp 104 5402 1060
mp 174 5403 1060
mp 173 5398 5404
mp 191 5405 1060
mp 5389 5390 5406
intro 5407
dne 5408
intro 5409
intro 5410
gen 5411
gen 5412
mp 202 5385 5413
intro 5414
mp 179 2609 1060
= 211 108
imp 5417 80
all 5418
imp 5419 80
spec 5418 1 1060
+ 210 5
= 5422 1
= 1 129
refl 131
law 5425
subst 5424 131 17 1060 5426
subst 610 17 131 5427 2024
= 5422 124
subst 1724 5 180 1060 1972
+ 51 4845
+ 108 180
+ 123 6
= 1 5433
= 5433 1
+ 108 402
+ 51 5
+ 123 5437
= 5438 1
+ 51 109
+ 123 5
+ 51 5441
= 5442 402
= 124 2510
spec 15 108 1060
spec 5444 1 5445
refl 5440
law 5447
subst 5443 109 4845 5446 5448
+ 123 402
+ 51 124
= 5450 5451
+ 212 8
+ 5 750
= 5453 5454
all 5455
spec 34 108 1060
spec 5456 51 5457
spec 5452 1 5458
subst 5439 5440 5431 5449 5459
= 5433 124
= 6 1
+ 1 51
spec 15 1 1060
spec 14 51 5464
+ 5 51
= 1 5466
= 5466 1
s 1959
+ 5 0
s 5470
= 5471 180
add0 1
law 5473
refl 5469
law 5475
subst 5472 1959 1 5474 5476
addS 1 0
law 5478
subst 5468 5469 180 5477 5479
refl 5463
law 5481
subst 5467 5463 180 5480 5482
subst 5462 5463 402 5465 5483
refl 5432
law 5485
subst 5461 180 402 5484 5486
subst 5435 5436 5431 5460 5487
subst 5434 5432 5431 5488 5486
+ 51 108
+ 5490 1
+ 51 123
+ 5492 5
= 5493 1
+ 5492 1
= 5495 5451
+ 5437 1
+ 51 8
= 5497 5498
all 5499
spec 23 51 1060
spec 5500 108 5501
spec 5496 1 5502
subst 5494 5440 5431 5449 5503
= 5422 13
= 210 1
+ 108 51
spec 5444 51 5445
+ 123 51
= 1 5509
= 5509 1
+ 108 0
s 5512
+ 123 0
s 5514
= 5515 180
add0 108
law 5517
refl 5513
law 5519
subst 5516 5512 108 5518 5520
addS 108 0
law 5522
subst 5511 5513 233 5521 5523
refl 5507
law 5525
subst 5510 5507 233 5524 5526
subst 5506 5507 5490 5508 5527
refl 373
law 5529
subst 5505 233 5490 5528 5530
subst 5423 5491 5431 5504 5531
subst 5423 5431 5432 5489 5532
subst 5429 180 5 5430 5533
subst 5423 131 17 5428 5534
mp 5391 5421 5535
intro 5536
mp 5420 1060 5537
intro 5538
gen 5539
mp 183 5416 5540
intro 5541
dne 5542
mp 5394 1060 5543
intro 5544
= 108 109
= 1 5512
+ 17 0
add0 17
law 5549
refl 5548
law 5551
subst 5547 5548 17 5550 5552
subst 5546 0 1 2612 5553
subst 2152 25 5 1060 5554
mp 37 1060 5555
intro 5556
dne 5557
mp 5394 1060 5558
intro 5559
mp 179 5545 5560
intro 5561
dne 5562
mp 5394 1060 5563
intro 5564
gen 5565
mp 103 1060 5566
intro 5567
dne 5568
intro 5569
intro 5570
gen 5571
gen 5572
mp 198 5415 5573
intro 5574
imp 173 80
= 8 155
imp 5577 80
all 5578
imp 5579 80
imp 5576 5580
all 5581
imp 193 5582
all 5583
imp 93 80
= 8 0
imp 5586 80
all 5587
imp 5588 80
imp 5585 5589
all 5590
ind 193
mp 93 1060 2012
intro 5593
dne 5594
intro 5595
gen 5596
mp 5591 5592 5597
= 25 233
imp 5599 80
all 5600
imp 5601 80
= 8 210
imp 5603 80
all 5604
imp 5605 80
spec 162 1 1060
spec 161 17 5607
= 124 5
imp 5609 80
all 5610
imp 5611 80
imp 5612 80
imp 5613 2405
spec 5614 1 1060
imp 5612 2359
spec 162 17 1060
spec 5616 1 5617
mp 117 5618 1060
subst 2336 180 5 5430 5619
mp 5394 1060 5620
intro 5621
mp 5367 5615 5622
mp 4859 5608 5623
subst 5606 180 5 5430 5624
mp 5602 1060 5625
intro 5626
gen 5627
mp 183 5416 5628
intro 5629
dne 5630
mp 5580 1060 5631
intro 5632
= 8 233
imp 5634 80
all 5635
imp 5636 80
spec 93 6 1060
subst 5637 0 1 2612 5638
mp 5580 1060 5639
intro 5640
mp 179 5633 5641
intro 5642
dne 5643
intro 5644
gen 5645
intro 5646
gen 5647
mp 5584 5598 5648
mp 194 5575 5649
intro 5650
= 180 0
imp 5652 80
= 6 180
imp 5654 80
all 5655
imp 5656 80
imp 5653 5657
imp 185 5658
all 5659
= 0 0
imp 5661 80
= 0 180
imp 5663 80
all 5664
imp 5665 80
imp 5662 5666
ind 185
mp 5661 1060 2063
intro 5669
dne 5670
intro 5671
mp 5667 5668 5672
= 180 180
spec 5655 1 1060
refl 180
law 5676
mp 5674 5675 5677
intro 5678
intro 5679
intro 5680
gen 5681
mp 5660 5673 5682
mp 186 5651 5683
intro 5684
mp 173 5398 1060
spec 105 5 1065
subst 1724 5 1 1060 1972
mp 2289 5687 5688
mp 191 5686 5689
mp 5389 5390 5690
intro 5691
intro 5692
gen 5693
gen 5694
mp 177 5685 5695
intro 5696
nz 1
law 5698
+ 5 180
= 5700 5470
+ 1 6
= 5702 1959
= 6 0
imp 5703 5704
+ 1 155
= 5706 13
= 155 5
imp 5707 5708
all 5709
spec 46 180 1060
spec 5710 0 5711
spec 5705 5 5712
+ 17 6
= 5714 1
+ 155 5
= 5716 1
= 1 5548
add0 5
law 5719
refl 5470
law 5721
subst 5718 5470 5 5720 5722
subst 5717 5 5470 5723 1060
+ 51 13
= 1 5716
+ 51 17
+ 5727 5
= 5728 1
+ 51 18
= 5730 402
= 25 42
spec 15 5 1060
spec 5732 1 5733
refl 5498
law 5735
subst 5731 8 13 5734 5736
+ 5727 1
+ 51 25
= 5738 5739
spec 5500 5 5501
spec 5740 1 5741
subst 5729 5498 5725 5737 5742
= 5716 13
spec 5732 51 5733
+ 17 51
= 1 5746
= 5746 1
s 5548
= 5749 180
refl 5471
law 5751
subst 5750 5470 5 5720 5752
addS 5 0
law 5754
subst 5748 5471 6 5753 5755
refl 5466
law 5757
subst 5747 5466 6 5756 5758
subst 4415 5466 5437 5745 5759
refl 7
law 5761
subst 5744 6 5437 5760 5762
subst 5717 5497 5725 5743 5763
subst 5726 7 5725 5764 5762
+ 5 402
+ 17 5437
= 5767 1
+ 17 402
= 5769 5739
+ 108 8
+ 5 109
= 5771 5772
all 5773
spec 34 5 1060
spec 5774 51 5775
spec 5770 1 5776
subst 5768 5498 5725 5737 5777
= 5714 25
refl 5700
law 5780
subst 5779 180 402 5484 5781
subst 5715 5766 5725 5778 5782
subst 5715 5725 7 5765 5783
subst 5715 7 5470 5724 5784
mp 5701 5713 5785
mp 5652 5699 5786
mp 80 1060 5787
intro 5788
gen 5789
mp 166 1060 5790
intro 5791
dne 5792
intro 5793
gen 5794
mp 169 5697 5795
intro 5796
spec 2394 1 1060
+ 233 5
= 5799 180
= 1 131
refl 25
law 5802
subst 5801 25 5 1060 5803
subst 1724 5 25 5804 1972
= 5799 1
+ 51 42
s 25
s 131
= 1 5809
= 5809 1
+ 42 51
+ 5 108
+ 5813 51
= 5814 1
+ 1 5727
= 5766 5498
spec 34 1 1060
spec 33 51 5818
spec 5817 17 5819
+ 1 5746
+ 5 5507
= 5822 8
= 109 4845
spec 15 17 1060
spec 5824 51 5825
refl 5821
law 5827
subst 5823 5746 5727 5826 5828
+ 5813 1
= 5830 5772
spec 23 1 1060
spec 22 17 5832
spec 5831 51 5833
subst 5815 5821 5816 5829 5834
subst 5815 5816 5807 5820 5835
s 42
= 1 5814
+ 42 0
s 5839
+ 5813 0
s 5841
= 5842 180
add0 42
law 5844
refl 5840
law 5846
subst 5843 5839 42 5845 5847
addS 42 0
law 5849
subst 5815 5840 5837 5848 5850
refl 5812
law 5852
subst 5838 5812 5837 5851 5853
= 5809 180
spec 5824 1 5825
refl 5808
law 5857
subst 5855 25 42 5856 5858
subst 5811 5837 5812 5854 5859
subst 5811 5812 5807 5836 5860
subst 5810 5808 5807 5861 5858
+ 5490 5
= 5863 1
+ 51 131
= 5865 402
refl 5739
law 5867
subst 5866 25 42 5856 5868
= 5491 5440
spec 5500 17 5501
spec 5870 1 5871
subst 5864 5739 5807 5869 5872
= 5799 13
= 233 1
= 1 5507
= 5507 1
= 5513 180
refl 5749
law 5879
subst 5878 5548 17 5550 5880
addS 17 0
law 5882
subst 5877 5749 155 5881 5883
refl 5746
law 5885
subst 5876 5746 155 5884 5886
subst 5875 5746 5727 5826 5887
refl 156
law 5889
subst 5874 155 5727 5888 5890
subst 5806 5738 5807 5873 5891
subst 5806 5807 5808 5862 5892
subst 5800 25 5 5805 5893
mp 157 5798 5894
intro 5895
mp 2396 1060 5896
intro 5897
gen 5898
mp 103 1060 5899
intro 5900
dne 5901
intro 5902
gen 5903
gen 5904
mp 163 5797 5905
intro 5906
= 2121 142
imp 5908 80
all 5909
imp 5910 80
* 349 123
+ 5912 1
= 5913 2120
imp 5914 80
all 5915
imp 5916 80
* 5 108
+ 5918 688
+ 2120 5919
= 5920 142
spec 5915 5919 1060
* 17 123
+ 5923 61
+ 5912 5924
= 5925 535
+ 212 5
+ 349 17
= 1 5928
refl 5927
law 5930
subst 5929 5927 123 1060 5931
subst 1133 123 5927 5932 2524
* 5928 5
+ 5923 5934
+ 5912 5935
* 5928 1
= 5936 5937
= 1 5441
refl 109
law 5940
subst 5939 109 17 1060 5941
subst 610 17 109 5942 2024
= 5936 1
* 108 212
+ 5918 5945
+ 2585 5946
+ 61 5947
* 5927 109
* 5928 5441
= 1 5950
= 5950 1
+ 5 212
* 5953 4845
+ 17 349
+ 5 123
* 5955 5956
= 5957 1
+ 61 5918
+ 2585 5945
+ 5959 5960
+ 2855 5923
* 123 349
+ 350 5963
+ 5962 5964
= 5965 1
+ 5918 5960
+ 61 5967
+ 5923 5964
+ 2855 5969
+ 2855 1
= 5970 5971
+ 350 1
+ 5923 5973
+ 5923 1
+ 350 5975
= 5974 5976
+ 5945 8
+ 5945 1
+ 5 5979
= 5978 5980
all 5981
spec 34 5918 1060
spec 5982 2585 5983
spec 5977 5945 5984
refl 5968
law 5986
subst 5972 5967 5947 5985 5987
+ 5962 1
+ 2855 5975
= 5989 5990
* 17 108
+ 5992 5
+ 5993 1
+ 5992 8
= 5994 5995
all 5996
spec 23 61 1060
spec 5997 5918 5998
spec 5991 5960 5999
subst 5966 5968 5948 5988 6000
* 5 4845
* 212 4845
+ 6002 6003
* 17 5956
* 349 5956
+ 6005 6006
= 6007 1
+ 5959 6003
+ 5962 6006
= 6010 5989
= 6006 1
+ 802 2120
+ 2145 5912
= 6014 1
+ 2585 2120
+ 350 5912
= 6017 5973
= 1212 3237
spec 63 212 1060
spec 6019 108 6020
refl 6016
law 6022
subst 6018 2120 5945 6021 6023
+ 1 5912
= 6014 6025
spec 6019 1 6020
refl 6013
law 6028
subst 6026 802 2585 6027 6029
subst 6015 6016 5960 6024 6030
* 349 8
+ 2145 1212
= 6032 6033
* 436 8
+ 2173 1302
= 6035 6036
all 6037
spec 71 212 1060
spec 6038 1 6039
spec 6034 108 6040
subst 6012 6013 5960 6031 6041
refl 6009
law 6043
subst 6011 6003 5960 6042 6044
+ 1 6006
= 6007 6046
= 6005 1
+ 56 5918
+ 66 5923
+ 1 5923
= 6050 6051
= 67 789
spec 63 5 1060
spec 6053 1 6054
refl 6049
law 6056
subst 6052 56 61 6055 6057
* 108 8
+ 144 1722
= 6059 6060
all 6061
spec 71 5 1060
spec 6062 1 6063
spec 69 108 6064
subst 6048 6049 5959 6058 6065
refl 6004
law 6067
subst 6047 6002 5959 6066 6068
subst 6008 6009 5961 6045 6069
* 5955 1
+ 67 1212
= 6071 6072
* 131 1
+ 1722 56
= 6074 6075
all 6076
spec 77 5 1060
spec 6077 212 6078
spec 6073 4845 6079
subst 5958 6004 5961 6070 6080
subst 5958 5961 5948 6001 6081
* 5953 109
* 5955 5441
= 6084 6071
refl 6083
law 6086
subst 6085 109 4845 5446 6087
* 1 5441
= 5950 6089
+ 1 349
= 1140 6091
spec 15 212 1060
spec 6092 5 6093
refl 5949
law 6095
subst 6090 5927 5953 6094 6096
subst 5952 6083 5954 6088 6097
subst 5952 5954 5948 6082 6098
subst 5951 5949 5948 6099 6096
+ 2585 5918
+ 61 6101
+ 5945 6102
+ 350 5923
+ 2855 6104
+ 5963 6105
= 6106 1
+ 5945 6101
+ 61 6108
+ 5963 6104
+ 2855 6110
= 6111 5971
= 6110 1
+ 5945 5918
+ 2585 6114
+ 5963 5923
+ 350 6116
= 6117 5973
+ 5963 1
+ 1 5963
= 6119 6120
spec 15 5945 1060
spec 6121 5918 6122
refl 6115
law 6124
subst 6118 6114 5946 6123 6125
+ 5963 5973
+ 350 6119
= 6127 6128
* 212 436
+ 6130 8
+ 6130 1
+ 5 6132
= 6131 6133
all 6134
spec 34 5945 1060
spec 6135 2585 6136
spec 6129 5918 6137
subst 6113 6115 5947 6126 6138
refl 6109
law 6140
subst 6112 6108 5947 6139 6141
+ 5963 5971
+ 2855 6119
= 6143 6144
spec 6135 61 6136
spec 6145 6101 6146
subst 6107 6109 5948 6142 6147
* 5927 1
+ 5918 6149
+ 5945 6150
+ 5963 5935
= 6152 6119
= 5935 1
+ 61 2585
+ 5918 6155
+ 2855 350
+ 5923 6157
= 6158 1
+ 5918 2585
+ 61 6160
+ 5923 350
+ 2855 6162
= 6163 5971
= 5975 6051
spec 15 5918 1060
spec 6165 2585 6166
refl 6161
law 6168
subst 6164 6160 6101 6167 6169
+ 5923 5971
= 6171 5990
spec 5982 61 5983
spec 6172 2585 6173
subst 6159 6161 6102 6170 6174
= 5935 5975
= 5934 1
* 5953 1
* 5955 5
= 6179 1
+ 56 802
+ 66 2145
= 6182 1
+ 61 802
+ 2855 2145
= 6185 5971
refl 6184
law 6187
subst 6186 802 2585 6027 6188
+ 1 2145
= 6182 6190
refl 6181
law 6192
subst 6191 56 61 6055 6193
subst 6183 6184 6155 6189 6194
spec 6073 1 6079
subst 6180 6181 6155 6195 6196
= 5934 61
refl 6149
law 6199
subst 6198 5927 5953 6094 6200
subst 6177 6178 6155 6197 6201
refl 6150
law 6203
subst 6176 6149 6155 6202 6204
subst 6154 6156 6102 6175 6205
refl 6151
law 6207
subst 6153 6150 6102 6206 6208
+ 1 5935
= 5936 6210
+ 2120 6150
refl 6212
law 6213
subst 6211 2120 5945 6021 6214
subst 5944 6151 6103 6209 6215
subst 5944 6103 5948 6148 6216
subst 5944 5948 5949 6100 6217
subst 5938 109 17 5943 6218
subst 5926 5927 123 5933 6219
mp 5921 5922 6220
intro 6221
mp 5917 1060 6222
intro 6223
gen 6224
mp 112 1060 6225
intro 6226
dne 6227
mp 5911 1060 6228
intro 6229
gen 6230
mp 127 1060 6231
intro 6232
dne 6233
intro 6234
intro 6235
gen 6236
gen 6237
gen 6238
gen 6239
mp 154 5907 6240
intro 6241
+ 212 108
+ 6243 1
= 6244 129
imp 6245 80
all 6246
imp 6247 80
+ 349 123
+ 6249 1
= 6250 6243
imp 6251 80
all 6252
imp 6253 80
+ 6243 8
= 6255 129
spec 6252 8 1060
+ 6249 18
= 6258 4845
+ 5928 1
= 6258 6260
= 6258 1
+ 108 212
+ 5 6263
+ 1 6264
+ 5927 109
+ 5928 5441
= 1 6267
= 6267 1
+ 5953 4845
+ 5955 5956
= 6271 1
+ 1 6263
+ 5 6273
spec 5774 1 5775
spec 32 6263 6275
+ 212 4845
+ 5 6277
+ 349 5956
+ 17 6279
= 6280 25
= 6279 1
+ 1 6243
+ 5 6249
= 6284 8
spec 6092 108 6093
refl 6283
law 6287
subst 6285 6243 6263 6286 6288
+ 349 8
+ 5 1140
= 6290 6291
+ 436 8
+ 5 1251
= 6293 6294
all 6295
spec 34 212 1060
spec 6296 1 6297
spec 6292 108 6298
subst 6282 6283 6273 6289 6299
refl 6278
law 6301
subst 6281 6277 6273 6300 6302
+ 5955 1
+ 17 1140
= 6304 6305
+ 131 1
= 6307 5771
all 6308
spec 23 5 1060
spec 6309 212 6310
spec 6306 4845 6311
subst 6272 6278 6274 6303 6312
subst 6272 6274 6265 6276 6313
+ 5953 109
+ 5955 5441
= 6316 6304
refl 6315
law 6318
subst 6317 109 4845 5446 6319
+ 1 5441
= 6267 6321
refl 6266
law 6323
subst 6322 5927 5953 6094 6324
subst 6269 6315 6270 6320 6325
subst 6269 6270 6265 6314 6326
subst 6268 6266 6265 6327 6324
+ 6263 13
+ 123 349
+ 5 17
+ 6330 6331
= 6332 1
+ 1 5953
+ 108 6334
+ 5 5955
+ 123 6336
= 6337 1
+ 108 5953
+ 1 6339
+ 123 5955
+ 5 6341
= 6342 8
+ 123 25
+ 17 124
= 6344 6345
spec 5456 5 5457
spec 6346 212 6347
refl 6340
law 6349
subst 6343 6339 6264 6348 6350
+ 123 8
+ 5 124
= 6352 6353
spec 5456 1 5457
spec 6354 5953 6355
subst 6338 6340 6265 6351 6356
+ 212 13
+ 108 6358
+ 349 6331
+ 123 6360
= 6361 124
= 6360 1
+ 1 5927
+ 5 5928
= 6365 8
refl 6364
law 6367
subst 6366 5927 5953 6094 6368
spec 6292 5 6298
subst 6363 6364 6334 6369 6370
refl 6359
law 6372
subst 6362 6358 6334 6371 6373
+ 6330 1
+ 123 1140
= 6375 6376
+ 5927 1
= 6378 5453
all 6379
spec 23 108 1060
spec 6380 212 6381
spec 6377 13 6382
subst 6333 6359 6335 6374 6383
subst 6333 6335 6265 6357 6384
+ 6263 8
+ 6330 18
= 6387 6375
refl 6386
law 6389
subst 6388 8 13 5734 6390
+ 1 18
= 6258 6392
refl 6255
law 6394
subst 6393 6243 6263 6286 6395
subst 6262 6386 6329 6391 6396
subst 6262 6329 6265 6385 6397
subst 6262 6265 6266 6328 6398
subst 6261 109 17 5943 6399
subst 6259 5927 123 5933 6400
mp 6256 6257 6401
intro 6402
mp 6254 1060 6403
intro 6404
gen 6405
mp 112 1060 6406
intro 6407
dne 6408
mp 6248 1060 6409
intro 6410
gen 6411
mp 127 1060 6412
intro 6413
dne 6414
intro 6415
intro 6416
gen 6417
gen 6418
gen 6419
gen 6420
mp 141 6242 6421
intro 6422
= 124 17
imp 6424 80
all 6425
imp 6426 80
= 6352 17
spec 2377 8 1060
+ 212 18
= 6430 1
= 6430 13
+ 212 17
= 1 6433
refl 5441
law 6435
subst 6434 5441 108 1060 6436
refl 108
law 6438
subst 941 108 5441 6437 6439
+ 1 5956
+ 5441 1
+ 6433 5
= 1 6443
= 6443 1
+ 5956 1
+ 17 212
+ 6447 5
= 6448 1
+ 5 2510
spec 32 123 6275
+ 17 5927
= 6452 25
= 750 2513
spec 15 123 1060
spec 6454 1 6455
refl 6353
law 6457
subst 6453 124 2510 6456 6458
+ 6447 1
+ 17 750
= 6460 6461
spec 6309 123 6310
spec 6462 1 6463
subst 6449 6353 6450 6459 6464
subst 6449 6450 6441 6451 6465
= 6443 13
spec 6454 5 6455
refl 6442
law 6469
subst 6467 5441 5956 6468 6470
subst 6445 6446 6441 6466 6471
subst 6444 6442 6441 6472 6470
+ 123 13
+ 212 6331
= 6475 1
+ 5 6433
= 6477 8
refl 6321
law 6479
subst 6478 5441 5956 6468 6480
all 6292
spec 34 123 1060
spec 6482 1 6483
spec 5455 5 6484
subst 6476 6321 6441 6481 6485
= 6430 750
refl 6352
law 6488
subst 6487 8 13 5734 6489
subst 6431 6474 6441 6486 6490
subst 6431 6441 6442 6473 6491
subst 6432 5441 108 6440 6492
subst 6431 109 17 5943 6493
mp 6428 6429 6494
intro 6495
mp 2379 1060 6496
intro 6497
gen 6498
mp 112 1060 6499
intro 6500
dne 6501
mp 6427 1060 6502
intro 6503
gen 6504
mp 112 1060 6505
intro 6506
dne 6507
intro 6508
intro 6509
gen 6510
gen 6511
gen 6512
mp 122 6423 6513
intro 6514
= 5470 1
spec 102 0 1060
= 5548 1
subst 6518 5 1 1060 5720
mp 6516 6517 6519
intro 6520
intro 6521
gen 6522
gen 6523
mp 107 6515 6524
intro 6525
= 5463 180
spec 96 51 1060
= 1 6
subst 6529 180 402 5484 5677
subst 5468 402 180 6530 5465
mp 6527 6528 6531
intro 6532
gen 6533
mp 99 6526 6534
intro 6535
spec 91 1 1060
spec 3 1 1060
mp 3 6537 6538
intro 6539
gen 6540
mp 94 6536 6541
intro 6542
= 1959 1
spec 86 0 1060
mp 6544 6545 5474
intro 6546
gen 6547
mp 89 6543 6548
intro 6549
spec 81 1 1060
mp 53 6551 1068
intro 6552
gen 6553
mp 84 6550 6554
intro 6555
+ 108 17
* 6557 5
= 6558 1
* 1 18
* 5 6557
= 6561 1
+ 789 61
+ 5918 2855
= 6564 1
+ 67 61
+ 144 2855
= 6567 905
spec 63 1 1060
spec 62 5 6569
refl 6566
law 6571
subst 6568 61 56 6570 6572
+ 1 2855
= 6564 6574
spec 62 17 6569
refl 6563
law 6577
subst 6575 789 67 6576 6578
subst 6565 6566 74 6573 6579
* 5 109
+ 5918 56
= 6581 6582
spec 71 1 1060
spec 70 17 6584
spec 6583 5 6585
subst 6562 6563 74 6580 6586
* 6557 1
* 1 6557
= 6588 6589
spec 63 18 1060
spec 6590 1 6591
subst 6559 6560 74 6587 6592
gen 6593
gen 6594
gen 6595
mp 78 6556 6596
intro 6597
* 17 5700
* 17 180
+ 66 6600
= 6599 6601
imp 69 6602
all 6603
* 5 1959
* 5 0
+ 56 6606
= 6605 6607
ind 69
* 17 5470
= 6610 1
+ 56 0
+ 66 0
= 6613 927
* 17 0
= 1 6615
mul0 5
law 6617
refl 6606
law 6619
subst 6616 6606 0 6618 6620
refl 6612
law 6622
subst 6614 0 6606 6621 6623
= 1 6613
add0 56
law 6626
subst 6625 6612 56 6627 6623
subst 1385 6612 6607 6624 6628
= 6610 67
refl 6605
law 6631
subst 6630 1959 1 5474 6632
subst 6611 56 6607 6629 6633
mp 6608 6609 6634
* 108 5714
= 6636 1
* 17 9
s 18
* 108 6639
= 6640 1
+ 65 17
* 108 18
+ 6643 108
= 6644 1
+ 68 17
+ 891 144
+ 6647 108
= 6648 1
+ 67 17
+ 66 6650
+ 144 108
+ 891 6652
= 6653 892
* 108 6
= 1 6655
mulS 17 1
law 6657
refl 6600
law 6659
subst 6656 6600 6650 6658 6660
refl 6651
law 6662
subst 6654 6650 6600 6661 6663
+ 6647 1
+ 891 905
= 6665 6666
+ 2105 1
+ 853 8
= 6668 6669
all 6670
spec 23 66 1060
spec 6671 67 6672
spec 6667 17 6673
subst 6649 6651 6601 6664 6674
= 6644 4845
refl 6642
law 6677
subst 6676 65 68 1060 6678
subst 6645 6646 6601 6675 6679
mulS 17 8
law 6681
subst 6641 6642 6601 6680 6682
= 6636 1722
addS 5 1
law 6685
refl 6599
law 6687
subst 6684 5700 9 6686 6688
subst 6637 6638 6601 6683 6689
intro 6690
gen 6691
mp 6604 6635 6692
gen 6693
gen 6694
mp 72 6598 6695
intro 6696
* 5 180
= 6698 4181
imp 62 6699
all 6700
* 1 0
= 6702 48
ind 62
= 6606 1
* 0 5
= 1 6706
spec 49 1 1060
refl 48
law 6709
subst 6707 48 0 6708 6710
mul0 1
law 6712
subst 6705 0 48 6711 6713
mp 6703 6704 6714
* 17 6
= 6716 1
+ 56 5
+ 66 17
= 6719 1
+ 61 5
* 6 17
= 1 6722
spec 59 1 1060
spec 58 5 6724
refl 4181
law 6726
subst 6723 4181 6721 6725 6727
= 6719 42
refl 6718
law 6730
subst 6729 56 61 1060 6731
subst 6720 6721 4181 6728 6732
mulS 5 1
law 6734
subst 6717 6718 4181 6733 6735
intro 6736
gen 6737
mp 6701 6715 6738
gen 6739
mp 64 6697 6740
intro 6741
* 6 180
+ 6698 180
= 6743 6744
imp 58 6745
all 6746
+ 6702 0
= 4339 6748
ind 58
= 4343 1
+ 6606 0
= 1 6752
add0 6702
law 6754
refl 6748
law 6756
subst 6753 6748 6702 6755 6757
= 1 6606
refl 6702
law 6760
subst 6759 6702 0 6713 6761
subst 1992 6702 6748 6758 6762
subst 6751 0 6748 6763 4347
mp 6749 6750 6764
* 155 6
= 6766 1
+ 2413 155
= 6768 1
+ 57 6
+ 66 5
+ 6771 155
= 6772 1
+ 57 5
s 6774
+ 6771 17
s 6776
= 6777 1
+ 6718 1
s 6779
+ 6719 5
s 6781
= 6782 1
+ 6718 180
+ 6719 6
= 6785 5702
= 1 6716
refl 6698
law 6788
subst 6787 6698 6718 6735 6789
refl 6784
law 6791
subst 6786 6718 6698 6790 6792
= 1 6785
addS 6718 1
law 6795
subst 6794 6784 6780 6796 6792
subst 6783 6784 6744 6793 6797
= 6777 180
+ 6771 1
+ 927 5
= 6800 6801
+ 891 5
+ 6803 1
+ 892 5
= 6804 6805
all 6806
spec 29 56 1060
spec 6807 1 6808
spec 6802 5 6809
refl 6775
law 6811
subst 6799 6774 6779 6810 6812
subst 6778 6780 6744 6798 6813
addS 57 5
law 6815
subst 6773 6775 6744 6814 6816
= 6768 5706
subst 6818 55 57 1060 4486
subst 6769 6770 6744 6817 6819
mulS 6 1
law 6821
subst 6767 4484 6744 6820 6822
intro 6823
gen 6824
mp 6747 6765 6825
gen 6826
mp 60 6742 6827
intro 6828
* 51 180
= 6830 180
imp 53 6831
all 6832
* 51 0
= 6834 0
ind 53
mul0 51
law 6837
mp 6835 6836 6838
* 51 6
= 6840 1
+ 52 51
+ 330 51
= 6843 1
+ 52 0
s 6845
+ 330 0
s 6847
= 6848 1
s 52
= 331 180
refl 6850
law 6852
subst 6851 52 1 1060 6853
= 6848 180
add0 52
law 6856
refl 6846
law 6858
subst 6855 6845 52 6857 6859
subst 6849 6850 180 6854 6860
addS 52 0
law 6862
subst 6844 6846 180 6861 6863
mulS 51 1
law 6865
subst 6841 6842 180 6864 6866
intro 6867
gen 6868
mp 6833 6839 6869
mp 54 6829 6870
intro 6871
* 0 180
= 6873 0
imp 49 6874
all 6875
* 0 0
= 6877 0
ind 49
mul0 0
law 6880
mp 6878 6879 6881
* 0 6
= 6883 1
+ 48 0
+ 6706 0
= 6886 1
add0 48
law 6888
subst 6887 48 0 1060 6889
mulS 0 1
law 6891
subst 6884 6885 0 6890 6892
intro 6893
gen 6894
mp 6876 6882 6895
mp 50 6872 6896
intro 6897
= 109 25
imp 6899 2099
= 124 8
= 123 5
imp 6901 6902
all 6903
spec 40 17 1060
spec 6904 5 6905
spec 6900 1 6906
= 131 1
= 5813 1
spec 14 5 5464
subst 6909 13 8 6910 1060
subst 6908 42 8 6911 5856
mp 36 6907 6912
intro 6913
gen 6914
gen 6915
gen 6916
mp 47 6898 6917
intro 6918
+ 17 180
= 6920 5700
imp 6921 37
imp 38 6922
all 6923
= 5470 1959
imp 6925 100
ind 38
subst 6518 1959 1 5474 1060
subst 870 5470 1 6928 5723
intro 6929
mp 6926 6927 6930
= 5808 9
inj 25 8
law 6933
+ 108 6
= 6935 1
subst 6936 5700 9 6686 1060
= 1 6935
addS 17 1
law 6939
refl 6920
law 6941
subst 6938 6920 5808 6940 6942
subst 5811 6920 9 6937 6943
mp 6932 6934 6944
mp 36 1060 6945
intro 6946
intro 6947
gen 6948
mp 6924 6931 6949
gen 6950
gen 6951
mp 41 6919 6952
intro 6953
+ 108 18
= 6955 1
+ 6557 5
= 6957 1
+ 6331 1
+ 17 108
+ 6960 1
+ 17 109
= 6961 6962
spec 6309 17 6310
spec 6963 1 6964
= 6957 13
spec 5824 5 5825
refl 19
law 6968
subst 6966 18 6331 6967 6969
subst 6958 6959 31 6965 6970
= 1 6957
+ 6557 1
+ 108 25
= 6973 6974
= 6442 6352
all 6976
spec 23 17 1060
spec 6977 5 6978
spec 6975 1 6979
subst 6972 19 20 6980 6969
subst 6956 19 31 6971 6981
gen 6982
gen 6983
gen 6984
mp 35 6954 6985
intro 6986
+ 17 13
+ 131 17
= 1 6989
spec 6977 1 6978
spec 6308 5 6991
refl 26
law 6993
subst 6990 26 6988 6992 6994
= 6955 109
refl 20
law 6997
subst 6996 8 13 5734 6998
subst 6956 6988 26 6995 6999
subst 6958 20 26 7000 6980
gen 7001
gen 7002
gen 7003
mp 30 6987 7004
intro 7005
+ 18 180
+ 17 5700
= 7007 7008
imp 21 7009
all 7010
+ 8 0
+ 5 1959
= 7012 7013
ind 21
+ 18 0
= 7016 1
= 18 25
= 1 5470
refl 1959
law 7020
subst 7019 1959 1 5474 7021
refl 8
law 7023
subst 7018 1 1959 7022 7024
add0 8
law 7026
subst 7017 8 7013 7025 7027
mp 7014 7015 7028
+ 6557 6
= 7030 1
s 19
s 6957
= 7033 1
s 20
s 6955
= 7036 1
+ 17 9
+ 108 6639
= 7039 109
= 1 5714
subst 7041 5700 9 6686 5781
refl 7038
law 7043
subst 7040 9 5700 7042 7044
= 1 7039
addS 17 8
law 7047
subst 7046 7038 7035 7048 7044
subst 7037 7038 7008 7045 7049
= 7033 180
refl 7032
law 7052
subst 7051 19 20 1060 7053
subst 7034 7035 7008 7050 7054
addS 18 1
law 7056
subst 7031 7032 7008 7055 7057
intro 7058
gen 7059
mp 7011 7029 7060
gen 7061
gen 7062
mp 24 7006 7063
intro 7064
+ 180 5
= 5700 7066
imp 14 7067
all 7068
= 1959 2
ind 14
+ 0 5
= 1 7072
refl 2
law 7074
subst 7073 2 1 6538 7075
subst 6516 1 2 7076 5474
mp 7070 7071 7077
= 6639 1
s 13
+ 6 17
= 1 7081
spec 11 1 1060
spec 10 5 7083
refl 7066
law 7085
subst 7082 7066 7080 7084 7086
= 6639 180
refl 9
law 7089
subst 7088 8 13 1060 7090
subst 7079 7080 7066 7087 7091
subst 5715 9 7066 7092 6686
intro 7093
gen 7094
mp 7069 7078 7095
gen 7096
mp 16 7065 7097
intro 7098
+ 6 180
s 5700
= 7100 7101
imp 10 7102
all 7103
+ 180 0
= 7105 5469
ind 10
+ 6 0
= 7108 1
subst 5654 1 1959 7022 5677
add0 180
law 7111
subst 7109 180 5469 7110 7112
mp 7106 7107 7113
+ 155 6
= 7115 1
s 7
s 5716
= 7118 1
s 9
s 6639
= 7121 180
refl 7120
law 7123
subst 7122 9 5700 7042 7124
= 7118 180
refl 7117
law 7127
subst 7126 7 9 1060 7128
subst 7119 7120 7101 7125 7129
addS 6 1
law 7131
subst 7116 7117 7101 7130 7132
intro 7133
gen 7134
mp 7104 7114 7135
gen 7136
mp 12 7099 7137
intro 7138
+ 0 180
= 7140 180
imp 3 7141
all 7142
+ 0 0
= 7144 0
ind 3
add0 0
law 7147
mp 7145 7146 7148
+ 0 6
= 7150 1
s 2
s 7072
= 7153 180
refl 7152
law 7155
subst 7154 2 1 1060 7156
addS 0 1
law 7158
subst 7151 7152 180 7157 7159
intro 7160
gen 7161
mp 7143 7149 7162
mp 4 7139 7163"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n1 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → False) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n0))))) → (∃ n5 : Nat, ((n4 + n5) = n0)))))))))) :=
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
