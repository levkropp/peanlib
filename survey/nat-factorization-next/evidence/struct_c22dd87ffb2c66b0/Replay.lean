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
= 3 0
imp 27 7
* 5 3
= 29 11
imp 30 7
all 31
imp 32 7
= 4 13
imp 34 7
all 35
imp 36 7
v n4
= 12 38
imp 39 7
all 40
imp 41 7
= 3 13
imp 19 43
imp 42 44
all 45
imp 46 7
imp 37 47
imp 48 7
+ 38 3
= 50 1
imp 51 7
all 52
imp 53 7
= 11 0
imp 54 55
= 5 0
imp 57 55
* 1 11
s 59
= 4 60
imp 61 7
all 62
imp 63 7
* 3 60
+ 65 1
= 5 66
imp 67 7
all 68
imp 69 7
imp 70 7
imp 64 71
imp 72 7
s 5
+ 74 3
v n7
= 75 76
imp 77 7
all 78
imp 79 7
s 11
+ 81 3
* 74 13
s 83
= 82 84
imp 85 7
all 86
imp 87 7
* 3 84
+ 89 11
= 38 90
imp 91 7
all 92
imp 93 7
imp 94 7
imp 88 95
imp 96 7
v n9
* 11 98
s 99
+ 100 3
s 74
* 102 13
s 103
= 101 104
imp 105 7
all 106
imp 107 7
* 3 104
+ 109 99
= 38 110
imp 111 7
all 112
imp 113 7
imp 114 7
imp 108 115
imp 116 7
imp 97 117
imp 80 118
all 119
all 120
s 13
+ 122 3
v n5
s 124
* 125 11
s 126
= 123 127
imp 128 7
all 129
imp 130 7
* 3 127
+ 132 13
= 5 133
imp 134 7
all 135
imp 136 7
imp 137 7
imp 131 138
imp 139 7
imp 140 7
imp 121 141
imp 142 7
imp 143 7
imp 73 144
imp 145 7
imp 146 7
all 147
imp 148 7
imp 149 7
all 150
imp 151 7
* 3 11
= 153 13
imp 154 7
imp 152 155
imp 156 7
imp 157 7
all 158
imp 159 7
= 4 38
imp 161 7
all 162
imp 163 7
imp 57 7
* 38 3
= 166 11
imp 167 7
all 168
imp 169 7
imp 170 7
imp 165 171
imp 164 172
imp 173 7
imp 160 174
imp 175 7
imp 176 7
imp 58 177
imp 178 7
imp 179 7
imp 56 180
imp 181 7
imp 182 7
all 183
imp 184 7
imp 49 185
imp 49 7
imp 187 27
imp 188 7
imp 186 189
imp 190 7
+ 1 3
= 192 11
imp 193 7
all 194
imp 195 7
imp 191 196
all 197
imp 33 198
imp 198 33
imp 200 7
imp 199 201
imp 202 7
imp 28 203
imp 26 204
all 205
all 206"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n5
* 5 267
s 268
+ 269 1
s 168
* 271 112
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 112
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 121 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 112
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 197
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 304 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 267
s 452
* 453 5
* 371 267
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 317 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 371 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 267 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 267 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 304 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 267
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 266
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 267 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 267
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 247 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
= 70 5
imp 909 89
all 910
imp 911 89
= 326 5
imp 913 89
all 914
imp 915 89
imp 912 916
imp 330 917
all 918
all 919
all 920
* 5 584
s 922
+ 923 1
= 924 273
imp 925 89
all 926
imp 927 89
+ 278 922
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 266 936
imp 251 937
all 938
all 939
= 737 234
imp 941 89
all 942
imp 943 89
+ 239 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 940 953
imp 954 89
imp 955 89
imp 247 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 1 51
imp 964 965
all 966
all 967
= 737 874
imp 969 89
all 970
imp 971 89
+ 879 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 868 981
imp 982 89
imp 983 89
imp 247 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 591
imp 993 89
all 994
imp 995 89
* 5 762
s 997
+ 998 1
= 999 273
imp 1000 89
all 1001
imp 1002 89
+ 278 997
= 127 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 266 1011
imp 996 1012
all 1013
all 1014
* 635 5
s 1016
= 737 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 112
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1015 1031
imp 1032 89
imp 1033 89
imp 247 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
* 1 112
= 5 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 992 1050
all 1051
all 1052
all 1053
= 634 1017
imp 1055 89
all 1056
imp 1057 89
+ 1022 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 1066 89
imp 1015 1067
imp 1068 89
imp 1069 89
imp 247 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1042 104
imp 1078 1079
all 1080
all 1081
all 1082
all 1083
* 5 795
s 1085
+ 1086 1
= 1087 273
imp 1088 89
all 1089
imp 1090 89
+ 278 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 266 1099
imp 755 1100
all 1101
all 1102
imp 1103 849
imp 1104 89
imp 1105 89
imp 247 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 762 584
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 267 112
s 1123
+ 1124 1
+ 584 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 247 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 860 1157
all 1158
all 1159
all 1160
= 169 762
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 861 5
s 1169
= 634 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 247 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 996 1100
all 1196
all 1197
imp 1198 1031
imp 1199 89
imp 1200 89
imp 247 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 912
imp 1195 1210
imp 132 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 17 0
imp 1218 89
* 421 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
imp 1224 912
imp 1219 1225
all 1226
all 1227
all 1228
= 232 267
imp 1230 89
all 1231
imp 1232 89
v n10
* 5 1234
s 1235
+ 1236 1
= 1237 273
imp 1238 89
all 1239
imp 1240 89
+ 278 1235
= 127 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 266 1249
imp 996 1250
all 1251
all 1252
imp 1253 1031
imp 1254 89
imp 1255 89
imp 247 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 64 112
imp 1264 1265
all 1266
* 267 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
= 169 795
imp 1274 89
all 1275
imp 1276 89
imp 1277 1250
all 1278
all 1279
s 591
* 1281 5
s 1282
= 737 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1280 1297
imp 1298 89
imp 1299 89
imp 247 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 569
all 1309
= 128 17
imp 1311 89
all 1312
imp 1313 89
imp 1310 1314
imp 1314 1310
imp 1316 89
imp 1315 1317
imp 1318 89
imp 1273 1319
imp 1267 1320
imp 1219 1321
imp 1233 1322
all 1323
all 1324
all 1325
all 1326
all 1327
+ 267 1
= 1329 51
imp 1330 89
all 1331
imp 1332 89
imp 1333 1218
= 112 0
imp 1335 1218
imp 1165 1250
all 1337
all 1338
= 737 1170
imp 1340 89
all 1341
imp 1342 89
+ 1175 112
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 1339 1352
imp 1353 89
imp 1354 89
imp 247 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
* 1 17
= 1364 127
imp 1365 89
imp 1363 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1335 89
= 1268 17
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1372 1377
imp 1233 1378
imp 1379 89
imp 1371 1380
imp 1381 89
imp 1382 89
imp 1336 1383
imp 1384 89
imp 1385 89
imp 1334 1386
imp 1387 89
imp 1209 1265
imp 1388 1389
all 1390
all 1391
all 1392
all 1393
all 1394
= 128 51
imp 1396 89
all 1397
imp 1398 89
= 5 0
imp 1399 1400
imp 1218 1400
imp 1265 89
imp 1209 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
= 232 127
imp 1409 89
all 1410
imp 1411 89
* 127 1
= 1413 5
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1219 1418
imp 1412 1419
imp 1420 89
imp 1408 1421
imp 1422 89
imp 1423 89
imp 1402 1424
imp 1425 89
imp 1426 89
imp 1401 1427
imp 1428 89
all 1389
imp 1429 1430
all 1431
all 1432
all 1433
all 1434
imp 1429 1420
all 1436
all 1437
all 1438
all 1439
= 634 112
imp 1441 89
all 1442
imp 1443 89
s 146
+ 1445 1
= 1446 148
imp 1447 89
all 1448
imp 1449 89
imp 108 1450
imp 313 1451
imp 1444 1452
all 1453
all 1454
all 1455
all 1456
imp 1429 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
all 1463
all 1464
= 232 112
imp 1466 89
all 1467
imp 1468 89
imp 1042 356
all 1470
imp 1333 1400
imp 1264 1403
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1219 1273
imp 1233 1478
imp 1479 89
imp 1477 1480
imp 1481 89
imp 1482 89
imp 1402 1483
imp 1484 89
imp 1485 89
imp 1472 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 121
all 1492
imp 1471 1493
imp 1493 1471
imp 1495 89
imp 1494 1496
imp 1497 89
imp 192 1498
imp 1469 1499
all 1500
all 1501
all 1502
= 232 17
imp 1504 89
all 1505
imp 1506 89
imp 965 89
= 1 17
imp 1508 1509
imp 488 1510
all 1511
imp 1512 89
imp 1507 1513
imp 1514 89
= 113 51
imp 1516 89
all 1517
imp 1518 89
imp 1519 1400
imp 1335 1400
= 64 127
imp 1522 89
imp 1042 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 916 89
imp 1372 1529
imp 1469 1530
imp 1531 89
imp 1528 1532
imp 1533 89
imp 1534 89
imp 1521 1535
imp 1536 89
imp 1537 89
imp 1520 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1515 1543
imp 1515 89
imp 1545 191
imp 1546 89
imp 1544 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
all 1552
all 1553
imp 1209 569
all 1555
imp 1429 1556
all 1557
all 1558
all 1559
all 1560
= 0 0
imp 1562 1400
= 64 0
imp 1564 89
imp 1042 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1562 89
imp 1571 1529
imp 1469 1572
imp 1573 89
imp 1570 1574
imp 1575 89
imp 1576 89
imp 1563 1577
imp 1578 89
imp 1579 89
imp 1520 1580
imp 1581 89
imp 1582 1400
all 1583
all 1584
all 1585
imp 1429 1401
all 1587
all 1588
all 1589
all 1590
+ 584 1
= 1592 51
imp 1593 89
all 1594
imp 1595 89
imp 1596 1335
= 127 0
imp 1598 1335
v n11
* 5 1600
s 1601
+ 1602 1
= 1603 273
imp 1604 89
all 1605
imp 1606 89
+ 278 1601
= 127 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1607 1613
imp 1614 89
imp 266 1615
imp 1277 1616
all 1617
all 1618
imp 1619 1297
imp 1620 89
imp 1621 89
imp 247 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
= 1043 267
imp 1631 89
imp 1630 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
= 232 584
imp 1638 89
all 1639
imp 1640 89
imp 1598 89
* 584 1
= 1643 112
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1642 1648
imp 1641 1649
imp 1650 89
imp 1637 1651
imp 1652 89
imp 1653 89
imp 1599 1654
imp 1655 89
imp 1656 89
imp 1597 1657
imp 1658 89
imp 1596 1400
imp 1598 1400
imp 996 1616
all 1662
all 1663
imp 1664 1031
imp 1665 89
imp 1666 89
imp 247 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
= 64 267
imp 1676 89
imp 1675 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
= 1643 5
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1642 1687
imp 1641 1688
imp 1689 89
imp 1682 1690
imp 1691 89
imp 1692 89
imp 1661 1693
imp 1694 89
imp 1695 89
imp 1660 1696
imp 1697 89
= 112 5
imp 1698 1699
imp 1659 1700
all 1701
all 1702
all 1703
all 1704
all 1705
all 1706
imp 1363 1523
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1372 1273
imp 1233 1713
imp 1714 89
imp 1712 1715
imp 1716 89
imp 1717 89
imp 1336 1718
imp 1719 89
imp 1720 89
imp 1334 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1264 1523
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 1715
imp 1732 89
imp 1733 89
imp 1521 1734
imp 1735 89
imp 1736 89
imp 1472 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 104
imp 1726 1743
all 1744
all 1745
all 1746
all 1747
= 1 112
imp 1508 1749
imp 569 1750
all 1751
imp 1752 89
imp 1469 1753
imp 1754 89
= 1 127
imp 1508 1756
imp 440 1757
all 1758
imp 1759 89
imp 1412 1760
imp 1761 89
imp 1762 1491
imp 1762 89
imp 1764 191
imp 1765 89
imp 1763 1766
imp 1767 89
imp 1768 121
all 1769
imp 1471 1770
imp 1770 1471
imp 1772 89
imp 1771 1773
imp 1774 89
imp 192 1775
imp 1755 1776
all 1777
all 1778
all 1779
= 169 51
imp 1781 89
all 1782
imp 1783 89
imp 1784 287
all 1785
all 1786
* 231 5
s 1788
= 737 1789
imp 1790 89
all 1791
imp 1792 89
* 1 1789
+ 1794 112
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1793 1800
imp 1801 89
imp 1802 89
imp 1787 1803
imp 1804 89
imp 1805 89
imp 247 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
all 1814
imp 1755 1460
imp 1755 89
imp 1817 191
imp 1818 89
imp 1816 1819
imp 1820 89
imp 1821 317
all 1822
imp 1823 912
imp 912 1823
hyp
imp 1784 845
all 1827
all 1828
imp 1829 1803
imp 1830 89
imp 1831 89
imp 247 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 356
all 1841
imp 1842 1823
imp 1823 1842
imp 1844 89
imp 1843 1845
imp 1784 1012
all 1847
all 1848
imp 1849 1803
imp 1850 89
imp 1851 89
imp 247 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 356
all 1861
imp 1768 317
all 1863
imp 1862 1864
imp 1864 1862
imp 1866 89
imp 1865 1867
imp 1868 89
imp 192 1869
imp 1755 1870
imp 1209 356
all 1872
= 59 584
imp 1874 89
all 1875
imp 1876 89
= 1 267
imp 1508 1878
imp 1877 1879
all 1880
imp 1881 89
imp 1233 1882
imp 1883 89
imp 1675 1403
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1219 1687
imp 1641 1890
imp 1891 89
imp 1889 1892
imp 1893 89
imp 1894 89
imp 1402 1895
imp 1896 89
imp 1897 89
imp 1660 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1884 1903
imp 1884 89
imp 1905 191
imp 1906 89
imp 1904 1907
imp 1908 89
imp 1909 121
all 1910
imp 1873 1911
imp 1911 1873
imp 1913 89
imp 1912 1914
imp 1915 89
imp 192 1916
imp 1762 1917
all 1918
spec 1779 5 1826
spec 1919 51 1920
spec 1871 1 1921
mp 1515 1922 1826
mp 192 1923 1826
mp 1843 1826 1826
intro 1925
intro 1926
mp 1846 1924 1927
intro 1928
dne 1929
= 1 5
+ 635 1
= 1932 1789
imp 1933 89
all 1934
imp 1935 89
+ 1794 267
= 17 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1936 1942
imp 1943 89
imp 1944 89
imp 1829 1945
imp 1946 89
imp 1947 89
imp 247 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
= 634 1789
imp 1957 89
all 1958
imp 1959 89
+ 1794 127
= 17 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1960 1966
imp 1967 89
imp 1968 89
imp 1849 1969
imp 1970 89
imp 1971 89
imp 247 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1860 104
imp 1980 1981
imp 1784 1100
all 1983
all 1984
imp 1985 1969
imp 1986 89
imp 1987 89
imp 247 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1985 1803
imp 1997 89
imp 1998 89
imp 247 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 104
imp 1996 2008
all 2009
imp 1253 1067
imp 2011 89
imp 2012 89
imp 247 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 1264 104
imp 2021 2022
all 2023
all 2024
spec 1083 17 1826
spec 2025 51 2026
spec 2010 1 2027
spec 1982 17 2028
mp 1840 2029 1826
spec 1814 17 1826
mp 1956 2030 2031
refl 1
law 2033
subst 1931 1 17 2032 2034
subst 488 17 1 2035 1826
intro 2036
gen 2037
mp 1842 1930 2038
intro 2039
mp 1825 1826 2040
imp 1784 937
all 2042
all 2043
imp 2044 1969
imp 2045 89
imp 2046 89
imp 247 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
mp 1844 1826 1826
intro 2056
intro 2057
mp 1846 1924 2058
intro 2059
dne 2060
mp 1823 2061 1826
spec 1841 5 2062
spec 1814 5 1826
mp 2055 2063 2064
intro 2065
mp 1824 2041 2066
intro 2067
intro 2068
intro 2069
gen 2070
gen 2071
intro 2072
imp 2044 1803
imp 2074 89
imp 2075 89
imp 247 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
spec 56 1 1826
* 112 127
s 2086
+ 2087 1
= 2088 1789
imp 2089 89
all 2090
imp 2091 89
+ 1794 2086
= 17 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2092 2098
imp 2099 89
imp 2100 89
imp 2044 2101
imp 2102 89
imp 2103 89
imp 247 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 964 2112
spec 902 1 1826
spec 901 0 2114
spec 2113 51 2115
spec 302 1 1826
mp 302 2116 2117
subst 2084 55 1 2085 2118
gen 2119
mp 1815 2073 2120
intro 2121
imp 1675 1523
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 1372 1687
imp 1641 2128
imp 2129 89
imp 2127 2130
imp 2131 89
imp 2132 89
imp 1521 2133
imp 2134 89
imp 2135 89
imp 1660 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 707
spec 2142 1 1826
mp 1763 1826 1826
intro 2144
intro 2145
mp 1767 1826 2146
intro 2147
dne 2148
mp 1762 2149 1826
mp 1491 2143 2150
intro 2151
gen 2152
intro 2153
imp 1168 1352
imp 2155 89
imp 2156 89
imp 247 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 356
all 2166
imp 1903 707
all 2168
imp 2167 2169
imp 2169 2167
imp 2171 89
imp 2170 2172
imp 2173 89
imp 192 2174
imp 1412 2175
imp 1264 356
all 2177
+ 591 1
= 2179 51
imp 2180 89
all 2181
imp 2182 89
imp 2183 1400
v n12
* 5 2185
s 2186
+ 2187 1
= 2188 273
imp 2189 89
all 2190
imp 2191 89
+ 278 2186
= 127 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2192 2198
imp 2199 89
imp 266 2200
imp 996 2201
all 2202
all 2203
imp 2204 1031
imp 2205 89
imp 2206 89
imp 247 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 1403
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
= 232 591
imp 2221 89
all 2222
imp 2223 89
* 591 1
= 2225 5
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 1219 2230
imp 2224 2231
imp 2232 89
imp 2220 2233
imp 2234 89
imp 2235 89
imp 1402 2236
imp 2237 89
imp 2238 89
imp 2184 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 121
all 2245
imp 2178 2246
imp 2246 2178
imp 2248 89
imp 2247 2249
imp 2250 89
imp 192 2251
imp 1233 2252
all 2253
spec 1502 17 1826
spec 2254 5 2255
spec 2176 1 2256
mp 1469 1826 1826
intro 2258
intro 2259
mp 1754 1826 2260
intro 2261
dne 2262
mp 1469 2257 2263
mp 192 2264 1826
mp 1494 1826 1826
intro 2266
intro 2267
mp 1497 2265 2268
intro 2269
dne 2270
mp 1471 2271 1826
mp 1493 2154 2272
intro 2273
mp 1771 1826 2274
mp 1495 1826 1826
intro 2276
intro 2277
mp 1497 2265 2278
intro 2279
dne 2280
imp 1884 2141
imp 2282 1907
imp 2283 89
imp 2284 89
all 2285
imp 1042 1677
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 1642 1529
imp 1469 2292
imp 2293 89
imp 2291 2294
imp 2295 89
imp 2296 89
imp 1661 2297
imp 2298 89
imp 2299 89
imp 1520 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 1515 2305
imp 2306 1547
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
spec 1553 5 1826
spec 2311 112 2312
= 1329 5
imp 2314 89
all 2315
imp 2316 89
imp 1596 1218
imp 1165 1616
all 2319
all 2320
imp 2321 1352
imp 2322 89
imp 2323 89
imp 247 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 1523
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 2130
imp 2338 89
imp 2339 89
imp 1336 2340
imp 2341 89
imp 2342 89
imp 2318 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2183 1218
imp 1598 1218
imp 1165 2201
all 2351
all 2352
imp 2353 1352
imp 2354 89
imp 2355 89
imp 247 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 1677
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 1642 2230
imp 2224 2370
imp 2371 89
imp 2369 2372
imp 2373 89
imp 2374 89
imp 2350 2375
imp 2376 89
imp 2377 89
imp 2349 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2215 1677
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 2372
imp 2389 89
imp 2390 89
imp 1661 2391
imp 2392 89
imp 2393 89
imp 2184 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 104
imp 2383 2400
+ 762 1
= 2402 51
imp 2403 89
all 2404
imp 2405 89
imp 2406 1218
= 267 0
imp 2408 1218
v n13
* 5 2410
s 2411
+ 2412 1
= 2413 273
imp 2414 89
all 2415
imp 2416 89
+ 278 2411
= 127 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 2417 2423
imp 2424 89
imp 266 2425
imp 1165 2426
all 2427
all 2428
imp 2429 1352
imp 2430 89
imp 2431 89
imp 247 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
= 64 584
imp 2441 89
imp 2440 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
= 232 762
imp 2448 89
all 2449
imp 2450 89
imp 2408 89
* 762 1
= 2453 5
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2451 2459
imp 2460 89
imp 2447 2461
imp 2462 89
imp 2463 89
imp 2409 2464
imp 2465 89
imp 2466 89
imp 2407 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2406 1400
imp 2408 1400
imp 996 2426
all 2475
all 2476
imp 2477 1031
imp 2478 89
imp 2479 89
imp 247 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 2442
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 2461
imp 2494 89
imp 2495 89
imp 2474 2496
imp 2497 89
imp 2498 89
imp 2473 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 104
imp 2472 2505
all 2506
+ 795 1
= 2508 51
imp 2509 89
all 2510
imp 2511 89
imp 2512 1218
v n14
* 5 2514
s 2515
+ 2516 1
= 2517 273
imp 2518 89
all 2519
imp 2520 89
+ 278 2515
= 127 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2521 2527
imp 2528 89
imp 266 2529
imp 1165 2530
all 2531
all 2532
imp 2533 1352
imp 2534 89
imp 2535 89
imp 247 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 1523
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
= 232 795
imp 2550 89
all 2551
imp 2552 89
* 795 1
= 2554 5
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 1372 2559
imp 2553 2560
imp 2561 89
imp 2549 2562
imp 2563 89
imp 2564 89
imp 1336 2565
imp 2566 89
imp 2567 89
imp 2513 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2512 1400
imp 996 2530
all 2575
all 2576
imp 2577 1031
imp 2578 89
imp 2579 89
imp 247 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 1523
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 2562
imp 2594 89
imp 2595 89
imp 1521 2596
imp 2597 89
imp 2598 89
imp 2574 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 104
imp 2573 2605
all 2606
all 2607
spec 1747 127 1826
spec 2608 17 2609
spec 2507 1 2610
spec 2401 5 2611
mp 2282 1826 1826
intro 2613
intro 2614
mp 2283 1826 2615
intro 2616
dne 2617
mp 1884 2618 1826
mp 2141 2612 2619
mp 2348 2620 1826
= 59 591
imp 2622 89
all 2623
imp 2624 89
= 1 584
imp 1508 2626
imp 2625 2627
all 2628
imp 2629 89
imp 1641 2630
imp 2631 89
imp 2632 2399
imp 2632 89
imp 2634 191
imp 2635 89
imp 2633 2636
imp 2637 89
imp 2638 2317
spec 2639 1 1826
mp 2284 2640 1826
subst 2317 1 5 2621 2641
mp 1314 1826 2642
intro 2643
gen 2644
mp 2286 2313 2645
intro 2646
dne 2647
intro 2648
gen 2649
mp 1493 2281 2650
intro 2651
mp 1772 2275 2652
intro 2653
intro 2654
intro 2655
gen 2656
gen 2657
gen 2658
mp 1780 2122 2659
intro 2660
imp 2332 1677
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 1690
imp 2667 89
imp 2668 89
imp 2350 2669
imp 2670 89
imp 2671 89
imp 2318 2672
imp 2673 89
imp 2674 89
all 2675
= 112 17
= 1364 267
imp 2678 89
imp 1630 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
= 1643 17
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 1642 2689
imp 1641 2690
imp 2691 89
imp 2684 2692
imp 2693 89
imp 2694 89
imp 1599 2695
imp 2696 89
imp 2697 89
imp 1597 2698
imp 2699 89
imp 2183 1598
imp 2408 1598
= 169 1234
imp 2703 89
all 2704
imp 2705 89
imp 2706 2201
all 2707
all 2708
s 762
* 2710 5
s 2711
= 737 2712
imp 2713 89
all 2714
imp 2715 89
* 1 2712
+ 2717 112
= 17 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2716 2723
imp 2724 89
imp 2725 89
imp 2709 2726
imp 2727 89
imp 2728 89
imp 247 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
= 1043 584
imp 2738 89
imp 2737 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
= 2225 112
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2452 2749
imp 2224 2750
imp 2751 89
imp 2744 2752
imp 2753 89
imp 2754 89
imp 2702 2755
imp 2756 89
imp 2757 89
imp 2701 2758
imp 2759 89
imp 2183 1335
imp 2408 1335
imp 1277 2201
all 2763
all 2764
imp 2765 1297
imp 2766 89
imp 2767 89
imp 247 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 2442
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2452 2230
imp 2224 2782
imp 2783 89
imp 2781 2784
imp 2785 89
imp 2786 89
imp 2762 2787
imp 2788 89
imp 2789 89
imp 2761 2790
imp 2791 89
= 127 112
imp 2792 2793
imp 2760 2794
imp 2406 2408
= 584 0
imp 2797 2408
= 169 1600
imp 2799 89
all 2800
imp 2801 89
imp 2802 2426
all 2803
all 2804
s 795
* 2806 5
s 2807
= 737 2808
imp 2809 89
all 2810
imp 2811 89
* 1 2808
+ 2813 112
= 17 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2812 2819
imp 2820 89
imp 2821 89
imp 2805 2822
imp 2823 89
imp 2824 89
imp 247 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
* 1 127
= 2834 591
imp 2835 89
imp 2833 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2797 89
= 2453 127
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2842 2847
imp 2451 2848
imp 2849 89
imp 2841 2850
imp 2851 89
imp 2852 89
imp 2798 2853
imp 2854 89
imp 2855 89
imp 2796 2856
imp 2857 89
imp 2797 1400
= 64 591
imp 2860 89
imp 2488 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2842 2458
imp 2451 2867
imp 2868 89
imp 2866 2869
imp 2870 89
imp 2871 89
imp 2859 2872
imp 2873 89
imp 2874 89
imp 2473 2875
imp 2876 89
= 267 5
imp 2877 2878
imp 2858 2879
all 2880
imp 2512 2797
= 591 0
imp 2883 2797
= 169 2185
imp 2885 89
all 2886
imp 2887 89
imp 2888 2530
all 2889
all 2890
s 1234
* 2892 5
s 2893
= 737 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 112
= 17 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
imp 2907 89
imp 2891 2908
imp 2909 89
imp 2910 89
imp 247 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
= 1043 762
imp 2920 89
imp 2919 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2883 89
= 2554 112
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2927 2932
imp 2553 2933
imp 2934 89
imp 2926 2935
imp 2936 89
imp 2937 89
imp 2884 2938
imp 2939 89
imp 2940 89
imp 2882 2941
imp 2942 89
imp 2883 1400
= 64 762
imp 2945 89
imp 2588 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2927 2559
imp 2553 2952
imp 2953 89
imp 2951 2954
imp 2955 89
imp 2956 89
imp 2944 2957
imp 2958 89
imp 2959 89
imp 2574 2960
imp 2961 89
= 584 5
imp 2962 2963
imp 2943 2964
all 2965
all 2966
+ 1234 1
= 2968 51
imp 2969 89
all 2970
imp 2971 89
imp 2972 1335
= 762 0
imp 2974 1335
v n15
* 5 2976
s 2977
+ 2978 1
= 2979 273
imp 2980 89
all 2981
imp 2982 89
+ 278 2977
= 127 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 2983 2989
imp 2990 89
imp 266 2991
imp 1277 2992
all 2993
all 2994
imp 2995 1297
imp 2996 89
imp 2997 89
imp 247 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
= 1043 795
imp 3007 89
imp 3006 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
= 232 1234
imp 3014 89
all 3015
imp 3016 89
imp 2974 89
* 1234 1
= 3019 112
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3018 3024
imp 3017 3025
imp 3026 89
imp 3013 3027
imp 3028 89
imp 3029 89
imp 2975 3030
imp 3031 89
imp 3032 89
imp 2973 3033
imp 3034 89
imp 2972 1400
imp 2974 1400
imp 996 2992
all 3038
all 3039
imp 3040 1031
imp 3041 89
imp 3042 89
imp 247 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
= 64 795
imp 3052 89
imp 3051 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
= 3019 5
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3018 3063
imp 3017 3064
imp 3065 89
imp 3058 3066
imp 3067 89
imp 3068 89
imp 3037 3069
imp 3070 89
imp 3071 89
imp 3036 3072
imp 3073 89
imp 3074 1699
imp 3035 3075
all 3076
all 3077
all 3078
+ 1600 1
= 3080 51
imp 3081 89
all 3082
imp 3083 89
imp 3084 1335
v n16
* 5 3086
s 3087
+ 3088 1
= 3089 273
imp 3090 89
all 3091
imp 3092 89
+ 278 3087
= 127 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3093 3099
imp 3100 89
imp 266 3101
imp 1277 3102
all 3103
all 3104
imp 3105 1297
imp 3106 89
imp 3107 89
imp 247 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 1632
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
= 232 1600
imp 3122 89
all 3123
imp 3124 89
* 1600 1
= 3126 112
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 1642 3131
imp 3125 3132
imp 3133 89
imp 3121 3134
imp 3135 89
imp 3136 89
imp 1599 3137
imp 3138 89
imp 3139 89
imp 3085 3140
imp 3141 89
imp 3084 1400
imp 996 3102
all 3144
all 3145
imp 3146 1031
imp 3147 89
imp 3148 89
imp 247 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 1677
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
= 3126 5
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 1642 3167
imp 3125 3168
imp 3169 89
imp 3162 3170
imp 3171 89
imp 3172 89
imp 1661 3173
imp 3174 89
imp 3175 89
imp 3143 3176
imp 3177 89
imp 3178 1699
imp 3142 3179
all 3180
all 3181
all 3182
all 3183
spec 1706 267 1826
spec 3184 127 3185
spec 3079 112 3186
spec 2967 5 3187
spec 2881 17 3188
spec 2795 1 3189
mp 2700 3190 1826
mp 2674 3191 1826
mp 2677 1826 3192
intro 3193
gen 3194
mp 2676 1826 3195
intro 3196
dne 3197
mp 37 1826 3198
intro 3199
gen 3200
mp 1725 1826 3201
intro 3202
dne 3203
intro 3204
intro 3205
gen 3206
gen 3207
gen 3208
gen 3209
mp 1748 2661 3210
intro 3211
imp 1596 89
= 25 127
imp 3214 89
all 3215
imp 3216 89
= 8 267
imp 3218 89
all 3219
imp 3220 89
= 127 1
imp 3221 3222
imp 2317 3223
spec 214 112 1826
spec 3224 5 3225
imp 1630 1877
all 3227
imp 3228 1314
imp 1314 3228
imp 3230 89
imp 3229 3231
imp 1675 1676
all 3233
imp 2364 2441
all 3235
imp 2737 2625
all 3237
= 1329 112
imp 3239 89
all 3240
imp 3241 89
imp 3238 3242
imp 3242 3238
imp 3244 89
imp 3243 3245
imp 3246 89
imp 2230 3247
imp 3236 3248
imp 2452 3249
imp 2224 3250
imp 2488 2860
all 3252
= 59 762
imp 3254 89
all 3255
imp 3256 89
imp 2833 3257
all 3258
= 1592 17
imp 3260 89
all 3261
imp 3262 89
imp 3259 3263
imp 3263 3259
imp 3265 89
imp 3264 3266
imp 3267 89
imp 2458 3268
imp 3253 3269
imp 2842 3270
imp 2451 3271
all 3272
imp 2588 1265
all 3274
imp 2919 569
all 3276
= 2179 17
imp 3278 89
all 3279
imp 3280 89
imp 3277 3281
imp 3281 3277
imp 3283 89
imp 3282 3284
imp 3285 89
imp 2559 3286
imp 3275 3287
imp 1219 3288
imp 2553 3289
all 3290
all 3291
imp 3051 1265
all 3293
imp 3006 569
all 3295
imp 3296 1314
imp 1314 3296
imp 3298 89
imp 3297 3299
imp 3300 89
imp 3063 3301
imp 3294 3302
imp 1219 3303
imp 3017 3304
all 3305
all 3306
all 3307
spec 1327 267 1826
spec 3308 112 3309
spec 3292 127 3310
spec 3273 5 3311
spec 3251 1 3312
= 2179 5
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
= 7 591
imp 3319 89
all 3320
imp 3321 89
imp 3318 3322
spec 631 267 1826
spec 3323 51 3324
mp 3213 3325 1826
mp 1641 3313 3326
mp 1642 3327 1826
imp 2364 2442
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 2784
imp 3334 89
imp 3335 89
imp 2409 3336
imp 3337 89
imp 3338 89
imp 2349 3339
imp 3340 89
imp 3341 3236
imp 2877 3253
all 3343
imp 2588 1403
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 1219 2559
imp 2553 3350
imp 3351 89
imp 3349 3352
imp 3353 89
imp 3354 89
imp 1402 3355
imp 3356 89
imp 3357 89
imp 2574 3358
imp 3359 89
imp 3360 3275
all 3361
all 3362
spec 1434 267 1826
spec 3363 127 3364
spec 3344 5 3365
spec 3342 1 3366
mp 1698 3367 1826
mp 3234 3328 3368
imp 3341 2783
imp 2877 2868
all 3371
imp 3360 3351
all 3373
all 3374
spec 1439 267 1826
spec 3375 127 3376
spec 3372 5 3377
spec 3370 1 3378
mp 1698 3379 1826
mp 1641 3380 3326
mp 1642 3381 1826
mp 1687 3369 3382
mp 3229 1826 1826
intro 3384
intro 3385
mp 3232 3383 3386
intro 3387
dne 3388
imp 2737 2442
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 2784
imp 3395 89
imp 3396 89
imp 2702 3397
imp 3398 89
imp 3399 89
imp 2701 3400
imp 3401 89
imp 3402 3238
imp 2488 3257
all 3404
imp 2877 3405
all 3406
imp 2588 569
all 3408
imp 3360 3409
all 3410
all 3411
spec 1560 267 1826
spec 3412 127 3413
spec 3407 112 3414
spec 3403 17 3415
mp 1659 3416 1826
mp 3228 3389 3417
mp 1314 3226 3418
imp 1675 1877
all 3420
imp 3421 3217
imp 3217 3421
imp 3423 89
imp 3422 3424
imp 1630 1631
all 3426
imp 2737 2441
all 3428
imp 2364 2625
all 3430
= 113 267
imp 3432 89
all 3433
imp 3434 89
imp 3431 3435
imp 3435 3431
imp 3437 89
imp 3436 3438
imp 3439 89
imp 2230 3440
imp 3429 3441
imp 2452 3442
imp 2224 3443
imp 1277 2426
all 3445
all 3446
imp 3447 1297
imp 3448 89
imp 3449 89
imp 247 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 3257
all 3459
imp 3460 1314
imp 1314 3460
imp 3462 89
imp 3461 3463
imp 3464 89
imp 2458 3465
imp 3253 3466
imp 2842 3467
imp 2451 3468
all 3469
imp 2706 2530
all 3471
all 3472
imp 3473 2726
imp 3474 89
imp 3475 89
imp 247 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 569
all 3485
= 1329 17
imp 3487 89
all 3488
imp 3489 89
imp 3486 3490
imp 3490 3486
imp 3492 89
imp 3491 3493
imp 3494 89
imp 2559 3495
imp 3275 3496
imp 1219 3497
imp 2553 3498
all 3499
all 3500
spec 3308 5 3309
spec 3501 127 3502
spec 3470 112 3503
spec 3444 17 3504
mp 1641 3505 3326
mp 1642 3506 1826
imp 3402 3429
spec 3344 112 3365
spec 3508 17 3509
mp 1659 3510 1826
mp 3427 3507 3511
imp 3402 2783
spec 3372 112 3377
spec 3513 17 3514
mp 1659 3515 1826
mp 1641 3516 3326
mp 1642 3517 1826
mp 1648 3512 3518
mp 3422 1826 1826
intro 3520
intro 3521
mp 3425 3519 3522
intro 3523
dne 3524
imp 3341 3431
spec 3407 5 3414
spec 3526 1 3527
mp 1698 3528 1826
mp 3421 3525 3529
mp 3217 3419 3530
mp 1699 1826 3531
intro 3532
imp 1675 1565
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 1571 1687
imp 1641 3539
imp 3540 89
imp 3538 3541
imp 3542 89
imp 3543 89
imp 1563 3544
imp 3545 89
imp 3546 89
imp 1660 3547
imp 3548 89
imp 1562 1218
imp 2364 1565
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 1571 2230
imp 2224 3556
imp 3557 89
imp 3555 3558
imp 3559 89
imp 3560 89
imp 3550 3561
imp 3562 89
imp 3563 89
imp 2349 3564
imp 3565 89
imp 3566 1218
imp 2488 1565
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 1571 2458
imp 2451 3573
imp 3574 89
imp 3572 3575
imp 3576 89
imp 3577 89
imp 1563 3578
imp 3579 89
imp 3580 89
imp 2473 3581
imp 3582 89
imp 3583 1400
all 3584
spec 1585 267 1826
spec 3585 5 3586
spec 3567 1 3587
imp 191 1218
= 1364 5
imp 3590 89
imp 2364 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
= 2225 17
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 192 3601
imp 2224 3602
imp 3603 89
imp 3596 3604
imp 3605 89
imp 3606 89
imp 3589 3607
imp 3608 89
imp 3609 89
imp 2349 3610
imp 3611 89
subst 3612 127 0 1826 1826
mp 3549 3588 3613
refl 5
law 3615
subst 1509 5 0 3614 3616
imp 1562 1335
= 1043 0
imp 3619 89
imp 1630 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 1571 1648
imp 1641 3626
imp 3627 89
imp 3625 3628
imp 3629 89
imp 3630 89
imp 3618 3631
imp 3632 89
imp 3633 89
imp 1597 3634
imp 3635 89
imp 1562 1598
imp 2737 1565
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 3558
imp 3643 89
imp 3644 89
imp 3637 3645
imp 3646 89
imp 3647 89
imp 2701 3648
imp 3649 89
imp 3650 1598
spec 3585 112 3586
spec 3651 17 3652
imp 191 1598
= 2834 5
imp 3655 89
imp 2737 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
= 2225 127
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 192 3666
imp 2224 3667
imp 3668 89
imp 3661 3669
imp 3670 89
imp 3671 89
imp 3654 3672
imp 3673 89
imp 3674 89
imp 2701 3675
imp 3676 89
subst 3677 127 0 1826 1826
mp 3636 3653 3678
subst 3222 0 5 3617 3679
mp 1699 1826 3680
intro 3681
mp 1642 3533 3682
intro 3683
dne 3684
mp 1699 1826 3685
intro 3686
imp 3341 2349
imp 2877 2473
all 3689
imp 3360 2574
all 3691
all 3692
spec 1590 267 1826
spec 3693 127 3694
spec 3690 5 3695
spec 3688 1 3696
mp 1698 3697 1826
mp 1596 3698 1826
subst 1509 5 0 3699 3616
imp 3402 2701
spec 3690 112 3695
spec 3701 17 3702
mp 1659 3703 1826
mp 1596 3704 1826
subst 3222 0 5 3700 3705
mp 1699 1826 3706
intro 3707
mp 3213 3687 3708
intro 3709
dne 3710
intro 3711
intro 3712
gen 3713
gen 3714
gen 3715
gen 3716
gen 3717
gen 3718
mp 1707 3212 3719
intro 3720
mp 1399 1826 1826
intro 3722
mp 1420 1826 1826
intro 3724
intro 3725
mp 1422 1826 3726
intro 3727
dne 3728
mp 1420 3723 3729
intro 3730
mp 1408 1826 1826
intro 3732
intro 3733
mp 1422 1826 3734
intro 3735
dne 3736
mp 1408 3731 3737
intro 3738
mp 1423 1826 1826
intro 3740
intro 3741
mp 1425 1826 3742
intro 3743
dne 3744
mp 1423 3739 3745
intro 3746
mp 1402 1826 1826
intro 3748
intro 3749
mp 1425 1826 3750
intro 3751
dne 3752
mp 1402 3747 3753
intro 3754
mp 1426 1826 1826
intro 3756
intro 3757
mp 1428 1826 3758
intro 3759
dne 3760
mp 1426 3755 3761
intro 3762
mp 1401 1826 1826
intro 3764
intro 3765
mp 1428 1826 3766
intro 3767
dne 3768
mp 1401 3763 3769
intro 3770
mp 1429 3771 1826
intro 3772
intro 3773
gen 3774
gen 3775
gen 3776
gen 3777
mp 1591 3721 3778
intro 3779
refl 0
law 3781
mp 1562 1826 3782
intro 3783
mp 1573 1826 1826
intro 3785
intro 3786
mp 1575 1826 3787
intro 3788
dne 3789
mp 1573 3784 3790
intro 3791
mp 1570 1826 1826
intro 3793
intro 3794
mp 1575 1826 3795
intro 3796
dne 3797
mp 1570 3792 3798
intro 3799
mp 1576 1826 1826
intro 3801
intro 3802
mp 1578 1826 3803
intro 3804
dne 3805
mp 1576 3800 3806
intro 3807
mp 1563 1826 1826
intro 3809
intro 3810
mp 1578 1826 3811
intro 3812
dne 3813
mp 1563 3808 3814
intro 3815
mp 1579 1826 1826
intro 3817
intro 3818
mp 1581 1826 3819
intro 3820
dne 3821
mp 1579 3816 3822
intro 3823
mp 1520 1826 1826
intro 3825
intro 3826
mp 1581 1826 3827
intro 3828
dne 3829
mp 1520 3824 3830
intro 3831
mp 1582 3832 1826
intro 3833
gen 3834
gen 3835
gen 3836
mp 1586 3780 3837
intro 3838
spec 567 5 1826
imp 1363 1365
imp 1659 3841
= 1364 584
imp 3843 89
imp 2737 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 2452 3601
imp 2224 3850
imp 3851 89
imp 3849 3852
imp 3853 89
imp 3854 89
imp 2702 3855
imp 3856 89
imp 3857 89
imp 2701 3858
imp 3859 89
imp 1630 1676
imp 3860 3861
all 3862
imp 2797 1218
= 1364 591
imp 3865 89
imp 2440 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
= 2453 17
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 2842 3876
imp 2451 3877
imp 3878 89
imp 3871 3879
imp 3880 89
imp 3881 89
imp 3864 3882
imp 3883 89
imp 3884 89
imp 2407 3885
imp 3886 89
imp 2215 2441
imp 3887 3888
all 3889
all 3890
imp 2544 1366
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
= 2554 17
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 1372 3901
imp 2553 3902
imp 3903 89
imp 3896 3904
imp 3905 89
imp 3906 89
imp 1336 3907
imp 3908 89
imp 3909 89
imp 2513 3910
imp 3911 89
imp 2488 1265
imp 3912 3913
all 3914
all 3915
all 3916
spec 1394 127 1826
spec 3917 112 3918
spec 3891 17 3919
spec 3863 5 3920
spec 3842 1 3921
mp 1388 3922 1826
mp 1209 3923 1826
mp 1265 3840 3924
intro 3925
intro 3926
gen 3927
intro 3928
gen 3929
gen 3930
gen 3931
gen 3932
mp 1561 3839 3933
intro 3934
= 232 5
imp 3936 89
all 3937
imp 3938 89
imp 1508 1931
imp 356 3940
all 3941
imp 3942 89
imp 3939 3943
imp 3944 89
imp 3945 89
= 25 51
imp 3947 89
all 3948
imp 3949 89
imp 3950 1562
imp 1218 1562
imp 251 845
all 3953
all 3954
imp 3955 953
imp 3956 89
imp 3957 89
imp 247 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 1403
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 912 89
imp 1219 3972
imp 1507 3973
imp 3974 89
imp 3971 3975
imp 3976 89
imp 3977 89
imp 3952 3978
imp 3979 89
imp 3980 89
imp 3951 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3945 3986
imp 3946 1562
imp 3988 89
imp 3987 3989
imp 3990 89
spec 1550 0 1826
mp 3945 1826 1826
intro 3993
dne 3994
intro 3995
mp 3987 1826 3996
intro 3782
mp 3988 3997 3998
intro 3999
mp 3991 3992 4000
intro 4001
mp 1552 1826 4002
intro 4003
imp 1543 89
all 4005
spec 1464 1 1826
spec 1463 5 4007
imp 1209 1677
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 1642 1418
imp 1412 4014
imp 4015 89
imp 4013 4016
imp 4017 89
imp 4018 89
imp 1661 4019
imp 4020 89
imp 4021 89
imp 1401 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 1755 4027
imp 4028 1819
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
spec 4031 1 1826
intro 1826
mp 1544 1826 4035
mp 1515 1826 1826
intro 4037
dne 4038
intro 4039
mp 1546 4036 4040
intro 4041
mp 1549 4034 4042
intro 4043
mp 4033 1826 4044
intro 4045
gen 4046
mp 4006 4008 4047
intro 4048
dne 4049
mp 1552 1826 4050
intro 4051
mp 3946 4004 4052
intro 4053
dne 4054
gen 4055
gen 4056
mp 1554 3935 4057
intro 4058
imp 1491 89
all 4060
imp 4061 89
spec 1464 5 1826
spec 4062 1 4063
imp 1742 89
all 4065
imp 4066 89
imp 1698 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
spec 4071 5 1826
spec 1724 1 1826
mp 1429 4075 1826
intro 4076
mp 1726 4074 4077
intro 4078
mp 4073 1826 4079
intro 4080
gen 4081
mp 1459 1826 4082
intro 4083
dne 4084
mp 4067 1826 4085
intro 4086
gen 4087
mp 1462 4064 4088
intro 4089
dne 4090
gen 4091
gen 4092
mp 1465 4059 4093
intro 4094
imp 2332 1522
all 4096
imp 2706 1616
all 4098
all 4099
imp 4100 2726
imp 4101 89
imp 4102 89
imp 247 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 440
all 4112
imp 4113 3242
imp 3242 4113
imp 4115 89
imp 4114 4116
imp 4117 89
imp 1687 4118
imp 4097 4119
imp 1372 4120
imp 1641 4121
imp 2215 1676
all 4123
imp 2802 2201
all 4125
all 4126
imp 4127 2822
imp 4128 89
imp 4129 89
imp 247 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 1877
all 4139
imp 4140 3263
imp 3263 4140
imp 4142 89
imp 4141 4143
imp 4144 89
imp 2230 4145
imp 4124 4146
imp 1642 4147
imp 2224 4148
all 4149
all 3913
imp 2888 2426
all 4152
all 4153
imp 4154 2908
imp 4155 89
imp 4156 89
imp 247 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 569
all 4166
imp 4167 3281
imp 3281 4167
imp 4169 89
imp 4168 4170
imp 4171 89
imp 2458 4172
imp 4151 4173
imp 1219 4174
imp 2451 4175
all 4176
all 4177
imp 1277 2530
all 4179
all 4180
imp 4181 1297
imp 4182 89
imp 4183 89
imp 247 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 569
all 4193
imp 4194 1314
imp 1314 4194
imp 4196 89
imp 4195 4197
imp 4198 89
imp 2559 4199
imp 3275 4200
imp 1219 4201
imp 2553 4202
all 4203
all 4204
all 4205
spec 1327 127 1826
spec 4206 112 4207
spec 4178 17 4208
spec 4150 5 4209
spec 4122 1 4210
mp 1233 4211 1826
mp 1219 4212 1826
imp 2345 4097
imp 2396 4124
all 4215
imp 2488 1403
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 1219 2458
imp 2451 4222
imp 4223 89
imp 4221 4224
imp 4225 89
imp 4226 89
imp 1402 4227
imp 4228 89
imp 4229 89
imp 2473 4230
imp 4231 89
imp 4232 4151
all 4233
all 4234
spec 1434 127 1826
spec 4235 17 4236
spec 4216 5 4237
spec 4214 1 4238
mp 1488 4239 1826
mp 1267 4213 4240
imp 2345 2129
imp 2396 2371
all 4243
imp 4232 4223
all 4245
all 4246
spec 1439 127 1826
spec 4247 17 4248
spec 4244 5 4249
spec 4242 1 4250
mp 1488 4251 1826
mp 1233 4252 1826
mp 1219 4253 1826
mp 1273 4241 4254
mp 1315 1826 1826
intro 4256
intro 4257
mp 1318 4255 4258
intro 4259
dne 4260
mp 1310 4261 1826
mp 1314 1826 4262
intro 4263
gen 4264
mp 1490 1826 4265
intro 4266
dne 4267
intro 4268
gen 4269
intro 4270
mp 1494 1826 4271
imp 1903 89
all 4273
imp 4274 89
spec 1464 17 1826
spec 4275 1 4276
imp 2165 488
all 4278
mp 1316 1826 1826
intro 4280
intro 4281
mp 1318 4255 4282
intro 4283
dne 4284
imp 2399 2317
spec 4286 5 1826
spec 2346 1 1826
mp 1488 4288 1826
intro 4289
mp 2348 4287 4290
mp 1314 4285 4291
mp 1310 1826 4292
intro 4293
gen 4294
mp 1490 1826 4295
intro 4296
dne 4297
mp 4279 1826 4298
intro 4299
gen 4300
mp 4061 4277 4301
intro 4302
dne 4303
intro 4304
mp 1495 4272 4305
intro 4306
intro 4307
intro 4308
gen 4309
gen 4310
gen 4311
mp 1503 4095 4312
intro 4313
imp 451 4062
all 4315
all 4316
= 7 6
imp 4318 89
all 4319
imp 4320 89
= 7 168
imp 4322 89
all 4323
imp 4324 89
imp 4325 4062
imp 451 4275
all 4327
spec 4328 193 1826
spec 4326 1 4329
spec 92 193 1826
mp 4321 4330 4331
gen 4332
intro 4333
all 4326
imp 4316 4335
all 4336
= 7 0
imp 4338 89
all 4339
imp 4340 89
imp 4341 1463
all 4342
ind 4316
spec 181 1 1826
imp 97 186
imp 251 4346
= 737 17
imp 4348 89
all 4349
imp 4350 89
= 737 5
imp 4352 89
all 4353
imp 4354 89
imp 108 4355
imp 4351 4356
all 4357
spec 125 193 1826
spec 4358 0 4359
spec 4347 1 4360
mp 4341 4361 1826
spec 97 1 1826
mp 97 4362 4363
mp 180 4345 4364
intro 4365
dne 4366
intro 4367
gen 4368
mp 4343 4344 4369
imp 1519 89
imp 1399 1562
imp 1400 1562
imp 251 1100
all 4374
all 4375
imp 4376 953
imp 4377 89
imp 4378 89
imp 247 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
= 64 17
imp 4388 89
imp 4387 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 1400 89
imp 4395 1418
imp 1412 4396
imp 4397 89
imp 4394 4398
imp 4399 89
imp 4400 89
imp 4373 4401
imp 4402 89
imp 4403 89
imp 4372 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
spec 4060 0 1826
imp 1519 1562
imp 191 1562
imp 251 1012
all 4413
all 4414
imp 4415 953
imp 4416 89
imp 4417 89
imp 247 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
= 64 5
imp 4427 89
imp 4426 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 192 1529
imp 1469 4434
imp 4435 89
imp 4433 4436
imp 4437 89
imp 4438 89
imp 4412 4439
imp 4440 89
imp 4441 89
imp 4411 4442
imp 4443 89
spec 4407 1 1826
mp 4411 1826 3998
mp 4412 1826 3998
imp 3955 291
imp 4448 89
imp 4449 89
imp 247 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 56 89
imp 4458 4459
imp 4460 89
spec 4431 51 1826
spec 302 17 1826
mp 4458 1826 4463
mp 56 4464 2085
intro 4465
mp 4461 4462 4466
intro 4467
mp 4433 1826 4468
intro 4035
mp 4435 4469 4470
intro 4471
mp 4438 4447 4472
intro 4473
mp 4441 4446 4474
intro 4475
mp 4444 4445 4476
intro 4477
mp 4409 4410 4478
intro 4479
mp 4062 1826 4480
intro 4481
imp 2141 89
all 4483
imp 4484 89
imp 2244 89
all 4486
imp 4487 89
imp 495 4488
spec 4489 1 1826
+ 234 1
= 4491 17
imp 4492 89
all 4493
imp 4494 89
= 7 234
imp 4496 89
all 4497
imp 4498 89
* 51 17
s 4500
= 169 4501
imp 4502 89
all 4503
imp 4504 89
+ 4501 1
= 4506 5
imp 4507 89
all 4508
imp 4509 89
imp 4510 186
imp 4505 4511
s 55
spec 4358 4513 4359
spec 4512 5 4514
= 193 4513
= 6 1
imp 4517 186
spec 110 193 1826
spec 4518 4513 4519
= 1 234
= 234 1
+ 1 51
spec 15 1 1826
spec 14 51 4524
+ 5 51
= 1 4526
= 4526 1
+ 1 0
s 4529
+ 5 0
s 4531
= 4532 193
add0 1
law 4534
refl 4530
law 4536
subst 4533 4529 1 4535 4537
addS 1 0
law 4539
subst 4528 4530 193 4538 4540
refl 4523
law 4542
subst 4527 4523 193 4541 4543
= 234 193
refl 4513
law 4546
subst 4545 55 1 2085 4547
subst 4522 193 4523 4544 4548
subst 4522 4523 304 4525 4549
subst 4521 4513 304 4550 4547
subst 4517 4523 304 4525 4544
subst 4517 304 4513 4551 4552
mp 4516 4520 4553
mp 4499 4515 4554
* 127 5
+ 4556 1
= 4557 17
imp 4558 89
all 4559
imp 4560 89
= 4491 4556
imp 4562 89
all 4563
imp 4564 89
* 267 17
= 4506 4566
imp 4567 89
all 4568
imp 4569 89
+ 4566 1
= 4571 5
imp 4572 89
all 4573
imp 4574 89
imp 4575 4510
imp 4570 4576
* 51 112
s 4578
+ 4579 1
= 4580 17
imp 4581 89
all 4582
imp 4583 89
= 4580 5
imp 4585 89
all 4586
imp 4587 89
imp 108 4588
imp 4584 4589
all 4590
spec 125 4513 1826
spec 4591 326 4592
spec 4577 5 4593
* 267 5
= 4506 4595
imp 4596 89
all 4597
imp 4598 89
imp 108 4599
imp 313 4600
imp 1233 4601
* 584 5
= 4506 4603
imp 4604 89
all 4605
imp 4606 89
imp 108 4607
imp 313 4608
imp 1641 4609
all 4610
= 4506 148
imp 4612 89
all 4613
imp 4614 89
imp 108 4615
imp 313 4616
imp 1469 4617
all 4618
all 4619
spec 1456 51 1826
spec 4620 112 4621
spec 4611 1 4622
spec 4602 1 4623
imp 1399 89
imp 2317 89
= 7 267
imp 4627 89
all 4628
imp 4629 89
imp 4626 4630
spec 631 112 1826
spec 4631 51 4632
mp 4625 4633 1826
mp 1412 4624 4634
= 0 1
imp 4636 89
imp 4637 317
imp 97 4638
spec 210 0 1826
spec 4639 1 4640
mp 97 4641 4363
= 17 1
= 1413 0
subst 1931 1 0 1826 2034
mul0 112
law 4646
subst 4644 0 1 4645 4647
= 1 4556
refl 326
law 4650
subst 4649 326 5 1826 4651
subst 4643 326 0 4648 4652
mp 1400 1826 4653
intro 4654
subst 191 0 1 1826 3782
mp 191 4655 4656
intro 4657
mp 4637 4642 4658
mp 317 4635 4659
spec 92 1 1826
mp 92 4660 4661
mp 4565 4594 4662
= 4556 1
imp 4664 4575
spec 110 326 1826
spec 4665 5 4666
mp 913 4667 1826
mp 4561 4663 4668
mp 4495 4555 4669
mp 451 4490 4670
imp 2399 89
all 4672
imp 4673 89
imp 2504 89
all 4675
imp 4676 89
imp 2588 2861
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 2842 2559
imp 2553 4683
imp 4684 89
imp 4682 4685
imp 4686 89
imp 4687 89
imp 2859 4688
imp 4689 89
imp 4690 89
imp 2574 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
= 371 0
imp 2406 4700
imp 2408 4700
= 169 2806
imp 4703 89
all 4704
imp 4705 89
imp 4706 2426
all 4707
all 4708
s 1281
* 4710 5
s 4711
= 737 4712
imp 4713 89
all 4714
imp 4715 89
* 1 4712
+ 4717 112
= 17 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4716 4723
imp 4724 89
imp 4725 89
imp 4709 4726
imp 4727 89
imp 4728 89
imp 247 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 2442
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 2461
imp 4743 89
imp 4744 89
imp 4702 4745
imp 4746 89
imp 4747 89
imp 4701 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
spec 4697 168 1826
= 168 0
imp 2183 4755
imp 1598 4755
= 169 2710
imp 4758 89
all 4759
imp 4760 89
imp 4761 2201
all 4762
all 4763
s 861
* 4765 5
s 4766
= 737 4767
imp 4768 89
all 4769
imp 4770 89
* 1 4767
+ 4772 112
= 17 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4771 4778
imp 4779 89
imp 4780 89
imp 4764 4781
imp 4782 89
imp 4783 89
imp 247 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 2679
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 1642 3601
imp 2224 4798
imp 4799 89
imp 4797 4800
imp 4801 89
imp 4802 89
imp 4757 4803
imp 4804 89
imp 4805 89
imp 4756 4806
imp 4807 89
spec 4751 5 1826
mp 2183 1826 1826
intro 4810
dne 4811
intro 4812
mp 4756 1826 4813
mp 1598 1826 1826
intro 4815
dne 4816
intro 4817
mp 4757 1826 4818
= 169 1281
imp 4820 89
all 4821
imp 4822 89
imp 4823 1616
all 4824
all 4825
* 112 795
s 4827
+ 4828 1
s 635
* 4830 5
s 4831
= 4829 4832
imp 4833 89
all 4834
imp 4835 89
* 1 4832
+ 4837 4827
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4836 4843
imp 4844 89
imp 4845 89
imp 4826 4846
imp 4847 89
imp 4848 89
imp 247 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
* 1 584
* 4858 5
= 4859 127
imp 4860 89
imp 4857 4861
imp 4862 89
spec 4795 4858 1826
* 112 1234
s 4865
+ 4866 1
= 4867 4767
imp 4868 89
all 4869
imp 4870 89
+ 4772 4865
= 17 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4871 4877
imp 4878 89
imp 4879 89
imp 4764 4880
imp 4881 89
imp 4882 89
imp 247 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 2364 4891
imp 755 2426
all 4893
all 4894
imp 4895 849
imp 4896 89
imp 4897 89
imp 247 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 865 2426
all 4907
all 4908
* 112 1600
s 4910
+ 4911 1
= 4912 874
imp 4913 89
all 4914
imp 4915 89
+ 879 4910
= 17 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 4916 4922
imp 4923 89
imp 4924 89
imp 4909 4925
imp 4926 89
imp 4927 89
imp 247 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4906 4936
all 4937
spec 902 584 1826
spec 4938 17 4939
spec 4892 1 4940
mp 1675 4941 1826
mp 4857 1826 4942
* 830 17
= 4944 1
* 584 64
* 5 17
* 591 4947
= 4948 1
* 584 112
= 4948 2225
refl 4946
law 4952
subst 4951 64 112 1826 4953
subst 4949 4950 127 1826 4954
* 1 922
= 1 4948
* 1 4603
* 591 17
* 5 4959
= 4960 59
* 1 591
= 2225 4962
spec 66 584 1826
spec 4963 5 4964
refl 4958
law 4966
subst 4961 4603 922 4965 4967
* 830 1
* 5 2225
= 4969 4970
spec 86 1 1826
spec 85 584 4972
spec 4971 5 4973
* 1643 5
* 591 5
* 4976 17
= 4977 1364
spec 4963 1 4964
refl 4975
law 4980
subst 4978 1643 4858 4979 4981
= 1 4977
* 4976 1
* 591 59
= 4984 4985
* 762 5
* 4987 1
* 762 59
= 4988 4989
all 4990
spec 86 584 1826
spec 4991 1 4992
spec 4986 5 4993
subst 4983 4975 4946 4994 4981
subst 4949 4975 4859 4982 4995
subst 4949 4859 4958 4974 4996
subst 4949 4958 4956 4968 4997
subst 4957 4946 4956 4998 4953
subst 4945 4958 4956 4968 4974
subst 4945 4956 4946 4999 5000
subst 4945 4946 127 4955 5001
mp 4860 4943 5002
intro 5003
mp 4863 4864 5004
intro 5005
mp 4797 1826 5006
mp 2224 1826 1826
= 267 1
= 2225 0
refl 112
law 5011
subst 1756 112 0 1826 5012
mul0 584
law 5014
subst 5010 0 112 5013 5015
* 591 127
= 1 5017
refl 4950
law 5019
subst 5018 4950 127 1826 5020
subst 5009 4950 0 5016 5021
mp 1598 1826 5022
intro 5023
mp 1372 5008 5024
intro 5025
intro 5026
mp 4799 5007 5027
intro 5028
mp 4802 4819 5029
intro 5030
mp 4805 4814 5031
intro 5032
mp 4808 4809 5033
intro 5034
mp 4753 4754 5035
intro 5036
intro 5037
mp 1265 1826 1826
intro 5039
intro 5040
mp 1885 1826 5041
intro 5042
dne 5043
mp 1265 5038 5044
intro 5045
mp 1675 1826 1826
intro 5047
intro 5048
mp 1885 1826 5049
intro 5050
dne 5051
mp 1675 5046 5052
intro 5053
mp 1886 5054 1826
mp 4699 1826 5055
intro 5056
gen 5057
mp 1888 1826 5058
intro 5059
dne 5060
intro 5061
mp 1891 1826 1826
intro 5063
intro 5064
mp 1893 1826 5065
intro 5066
dne 5067
mp 1891 5062 5068
intro 5069
mp 1889 1826 1826
intro 5071
intro 5072
mp 1893 1826 5073
intro 5074
dne 5075
mp 1889 5070 5076
intro 5077
mp 1894 1826 1826
intro 5079
intro 5080
mp 1896 1826 5081
intro 5082
dne 5083
mp 1894 5078 5084
intro 5085
mp 1896 1826 3750
intro 5087
dne 5088
mp 1402 5086 5089
intro 5090
mp 1897 1826 1826
intro 5092
intro 5093
mp 1899 1826 5094
intro 5095
dne 5096
mp 1897 5091 5097
intro 5098
mp 1660 1826 1826
intro 5100
intro 5101
mp 1899 1826 5102
intro 5103
dne 5104
mp 1660 5099 5105
intro 5106
mp 1900 5107 1826
mp 4677 1826 5108
intro 5109
gen 5110
mp 1902 1826 5111
intro 5112
dne 5113
mp 4674 1826 5114
intro 5115
gen 5116
mp 4274 4671 5117
intro 5118
dne 5119
mp 4485 1826 5120
intro 5121
gen 5122
mp 915 1826 5123
intro 5124
dne 5125
mp 4062 1826 5126
intro 5127
mp 1529 4482 5128
intro 5129
dne 5130
mp 4062 1826 5131
intro 5132
mp 191 1826 1826
intro 5134
dne 5135
intro 5136
intro 5137
mp 4435 4469 5138
intro 5139
mp 4438 4447 5140
intro 5141
mp 4441 4446 5142
intro 5143
mp 4444 4445 5144
intro 5145
mp 4409 4410 5146
intro 5147
mp 4062 1826 5148
intro 5149
mp 192 5133 5150
intro 5151
dne 5152
mp 4062 1826 5153
intro 5154
= 232 51
imp 5156 89
all 5157
imp 5158 89
spec 181 51 1826
imp 707 3939
imp 1412 5161
imp 108 3939
imp 1507 5163
all 5164
spec 125 231 1826
spec 5165 17 5166
spec 5162 51 5167
mp 1469 5168 1826
mp 1519 5169 1826
mp 5159 5160 5170
intro 5171
dne 5172
intro 5173
intro 5174
mp 4435 4469 5175
intro 5176
mp 4438 4447 5177
intro 5178
mp 4441 4446 5179
intro 5180
mp 4444 4445 5181
intro 5182
mp 4409 4410 5183
intro 5184
mp 4062 1826 5185
intro 5186
mp 4371 5155 5187
intro 5188
dne 5189
intro 5190
= 7 127
imp 5192 89
all 5193
imp 5194 89
imp 5195 4488
spec 5196 1 1826
imp 121 186
imp 812 5198
spec 4358 5 4359
spec 5199 17 5200
mp 451 5201 1826
= 737 6
imp 5203 89
all 5204
imp 5205 89
imp 5206 121
spec 340 5 1826
spec 5207 17 5208
mp 658 5209 1826
mp 447 5202 5210
mp 495 5197 5211
intro 5212
gen 5213
mp 4328 5191 5214
intro 5215
gen 5216
intro 5217
gen 5218
mp 4337 4370 5219
mp 4317 4334 5220
gen 5221
mp 1465 4314 5222
intro 5223
* 633 17
+ 5225 1
= 5226 148
imp 5227 89
all 5228
imp 5229 89
= 1446 5225
imp 5231 89
all 5232
imp 5233 89
* 635 112
= 1125 5235
imp 5236 89
all 5237
imp 5238 89
+ 5235 1
= 5240 5
imp 5241 89
all 5242
imp 5243 89
= 1125 5
imp 5245 89
all 5246
imp 5247 89
imp 5244 5248
imp 5239 5249
* 584 127
s 5251
+ 5252 1
= 5253 17
imp 5254 89
all 5255
imp 5256 89
= 5253 5
imp 5258 89
all 5259
imp 5260 89
imp 108 5261
imp 5257 5262
all 5263
* 371 5
s 148
spec 125 5266 1826
spec 5264 5265 5267
spec 5250 70 5268
+ 146 51
+ 5270 1
= 5271 5225
imp 5272 89
all 5273
imp 5274 89
= 1446 5270
imp 5276 89
all 5277
imp 5278 89
+ 1123 51
= 1125 5280
imp 5281 89
all 5282
imp 5283 89
+ 5280 1
= 5285 5
imp 5286 89
all 5287
imp 5288 89
imp 5289 5248
imp 5284 5290
+ 148 51
spec 5264 5292 5267
spec 5291 5265 5293
= 5266 5292
= 1445 1
imp 5296 5248
spec 110 5266 1826
spec 5297 5292 5298
* 5 112
+ 51 5300
= 1 5270
= 5270 1
+ 5300 51
* 17 127
+ 5305 1
+ 1 5305
= 5306 5307
spec 15 5300 1826
spec 5308 51 5309
= 5270 4523
= 1413 2834
spec 66 112 1826
spec 5312 5 5313
refl 5292
law 5315
subst 5311 148 5300 5314 5316
subst 5303 5304 5301 5310 5317
subst 5302 5292 5301 5318 5316
s 5300
+ 5305 51
= 1 5321
= 5321 1
+ 5300 0
s 5324
+ 5305 0
s 5326
= 5327 193
add0 5300
law 5329
refl 5325
law 5331
subst 5328 5324 5300 5330 5332
addS 5300 0
law 5334
subst 5323 5325 5320 5333 5335
refl 5304
law 5337
subst 5322 5304 5320 5336 5338
= 1445 193
refl 5266
law 5341
subst 5340 148 5300 5314 5342
subst 5296 5320 5304 5339 5343
subst 5296 5304 5301 5310 5344
subst 5296 5301 5292 5319 5345
mp 5295 5299 5346
mp 5279 5294 5347
+ 146 17
+ 5349 1
= 5350 5225
imp 5351 89
all 5352
imp 5353 89
= 5271 5349
imp 5355 89
all 5356
imp 5357 89
+ 1123 112
= 5285 5359
imp 5360 89
all 5361
imp 5362 89
+ 5359 1
= 5364 5
imp 5365 89
all 5366
imp 5367 89
imp 5368 5289
imp 5363 5369
+ 5251 51
+ 5371 1
= 5372 17
imp 5373 89
all 5374
imp 5375 89
= 5372 5
imp 5377 89
all 5378
imp 5379 89
imp 108 5380
imp 5376 5381
all 5382
+ 148 5
spec 125 5292 1826
spec 5383 5384 5385
spec 5370 5265 5386
= 147 146
imp 5388 89
all 5389
imp 5390 89
+ 1123 1
= 5392 1123
imp 5393 89
all 5394
imp 5395 89
+ 1123 5
= 5285 5397
imp 5398 89
all 5399
imp 5400 89
imp 317 5401
imp 5396 5402
+ 5251 1
= 5404 5251
imp 5405 89
all 5406
imp 5407 89
+ 5251 17
+ 5409 1
+ 5251 5
= 5410 5411
imp 5412 89
all 5413
imp 5414 89
imp 108 5415
imp 5408 5416
all 5417
* 591 267
+ 5419 1
= 5420 112
imp 5421 89
all 5422
imp 5423 89
+ 5419 17
+ 5425 1
= 5426 135
imp 5427 89
all 5428
imp 5429 89
imp 108 5430
imp 5424 5431
all 5432
all 5433
spec 144 148 1826
spec 5434 148 5435
spec 5418 51 5436
spec 5403 5 5437
spec 92 148 1826
mp 5391 5438 5439
mp 313 5440 1826
mp 5358 5387 5441
= 5384 5265
= 5349 1
imp 5444 5368
spec 110 5384 1826
spec 5445 5265 5446
+ 5 5300
= 1 5225
= 5225 1
+ 51 112
* 5451 5
+ 51 127
* 5453 17
= 5454 1
+ 233 148
+ 4500 146
= 5457 1
+ 5 148
+ 17 146
= 5460 25
refl 5459
law 5462
subst 5461 148 5300 5314 5463
+ 1 146
= 5457 5465
spec 56 5 1826
refl 5456
law 5468
subst 5466 233 5 5467 5469
subst 5458 5459 5448 5464 5470
* 5453 1
+ 55 1413
= 5472 5473
+ 51 5
* 5475 1
+ 55 59
= 5476 5477
all 5478
spec 80 51 1826
spec 5479 112 5480
spec 5474 5 5481
subst 5455 5456 5448 5471 5482
= 5225 1364
= 633 1
+ 112 51
+ 1 127
= 128 5487
spec 15 112 1826
spec 5488 51 5489
+ 127 51
= 1 5491
= 5491 1
+ 112 0
s 5494
+ 127 0
s 5496
= 5497 193
add0 112
law 5499
refl 5495
law 5501
subst 5498 5494 112 5500 5502
addS 112 0
law 5504
subst 5493 5495 371 5503 5505
refl 5486
law 5507
subst 5492 5486 371 5506 5508
subst 5485 5486 5451 5490 5509
refl 5265
law 5511
subst 5484 371 5451 5510 5512
subst 5450 5452 5448 5483 5513
subst 5449 5265 5448 5514 5512
+ 5300 5
spec 5308 5 5309
= 5349 42
refl 5384
law 5519
subst 5518 148 5300 5314 5520
subst 5444 5516 5448 5517 5521
subst 5444 5448 5265 5515 5522
mp 5443 5447 5523
mp 5354 5442 5524
mp 5275 5348 5525
mp 5234 5269 5526
= 1932 127
imp 5528 89
all 5529
imp 5530 89
= 5240 4556
imp 5532 89
all 5533
imp 5534 89
imp 121 5535
imp 5531 5536
+ 861 1
= 5538 267
imp 5539 89
all 5540
imp 5541 89
* 861 17
+ 5543 1
= 5544 4595
imp 5545 89
all 5546
imp 5547 89
imp 108 5548
imp 5542 5549
all 5550
+ 1281 1
= 5552 112
imp 5553 89
all 5554
imp 5555 89
* 1281 17
+ 5557 1
= 5558 148
imp 5559 89
all 5560
imp 5561 89
imp 108 5562
imp 5556 5563
all 5564
all 5565
spec 157 371 1826
spec 5566 17 5567
spec 5551 5 5568
spec 5537 1 5569
mp 1444 5570 1826
mp 108 5571 1826
mp 5230 5527 5572
intro 5573
intro 5574
intro 5575
gen 5576
gen 5577
gen 5578
gen 5579
mp 1457 5224 5580
intro 5581
mp 1412 1826 1826
mp 1219 5583 1826
intro 5584
mp 1420 5585 3729
intro 5586
mp 1408 5587 3737
intro 5588
mp 1423 5589 3745
intro 5590
mp 1402 5591 3753
intro 5592
mp 1426 5593 3761
intro 5594
mp 1401 5595 3769
intro 5596
mp 1429 5597 1826
intro 5598
intro 5599
intro 5600
gen 5601
gen 5602
gen 5603
gen 5604
mp 1440 5582 5605
intro 5606
intro 3924
gen 5608
intro 5609
gen 5610
gen 5611
gen 5612
gen 5613
mp 1435 5607 5614
intro 5615
= 4947 127
imp 1339 1184
imp 5618 89
imp 5619 89
imp 247 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
= 634 1283
imp 5629 89
all 5630
imp 5631 89
+ 1288 127
= 17 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5632 5638
imp 5639 89
imp 5640 89
imp 1619 5641
imp 5642 89
imp 5643 89
imp 247 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 1630 104
imp 5652 5653
= 634 2712
imp 5655 89
all 5656
imp 5657 89
+ 2717 127
= 17 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5658 5664
imp 5665 89
imp 5666 89
imp 2709 5667
imp 5668 89
imp 5669 89
imp 247 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 2737 104
imp 5678 5679
all 5680
imp 2477 1067
imp 5682 89
imp 5683 89
imp 247 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 2488 104
imp 5692 5693
all 5694
all 5695
spec 1083 267 1826
spec 5696 112 5697
spec 5681 1 5698
spec 5654 5 5699
mp 1363 5700 1826
mp 5628 5701 1826
subst 1631 1 5 5702 1826
intro 5703
mp 1365 1826 1826
intro 5705
intro 5706
mp 1367 1826 5707
intro 5708
dne 5709
mp 1365 5704 5710
intro 5711
mp 1363 1826 1826
intro 5713
intro 5714
mp 1367 1826 5715
intro 5716
dne 5717
mp 1363 5712 5718
intro 5719
mp 1368 5720 1826
mp 5617 1826 5721
intro 5722
gen 5723
mp 1370 1826 5724
intro 5725
dne 5726
intro 5727
mp 1379 1826 1826
intro 5729
intro 5730
mp 1381 1826 5731
intro 5732
dne 5733
mp 1379 5728 5734
intro 5735
mp 1371 1826 1826
intro 5737
intro 5738
mp 1381 1826 5739
intro 5740
dne 5741
mp 1371 5736 5742
intro 5743
mp 1382 1826 1826
intro 5745
intro 5746
mp 1384 1826 5747
intro 5748
dne 5749
mp 1382 5744 5750
intro 5751
mp 1336 1826 1826
intro 5753
intro 5754
mp 1384 1826 5755
intro 5756
dne 5757
mp 1336 5752 5758
intro 5759
mp 1385 1826 1826
intro 5761
intro 5762
mp 1387 1826 5763
intro 5764
dne 5765
mp 1385 5760 5766
intro 5767
mp 1334 1826 1826
intro 5769
intro 5770
mp 1387 1826 5771
intro 5772
dne 5773
mp 1334 5768 5774
intro 5775
mp 1388 5776 1826
intro 5777
intro 5778
gen 5779
gen 5780
gen 5781
gen 5782
gen 5783
mp 1395 5616 5784
intro 5785
imp 1264 89
all 5787
imp 755 1616
all 5789
all 5790
imp 5791 849
imp 5792 89
imp 5793 89
imp 247 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
spec 907 127 1826
spec 5805 5 5806
imp 4111 89
all 5808
imp 755 2201
all 5810
all 5811
imp 5812 849
imp 5813 89
imp 5814 89
imp 247 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
spec 907 267 1826
spec 5826 127 5827
* 17 591
* 5829 1
= 5830 267
imp 5831 89
all 5832
imp 5833 89
* 17 112
= 5830 5835
imp 5836 89
all 5837
imp 5838 89
* 112 762
* 5840 1
= 5841 148
imp 5842 89
all 5843
imp 5844 89
imp 5845 2457
imp 1219 5846
* 146 1
= 5848 4556
imp 5849 89
all 5850
imp 5851 89
imp 5852 912
imp 1372 5853
all 5854
spec 1228 5 1826
spec 5855 584 5856
spec 5847 17 5857
subst 1509 5 0 1826 3616
spec 49 17 1826
subst 3619 0 5 5859 5860
= 1 5835
refl 4947
law 5863
subst 5862 4947 127 1826 5864
subst 5009 4947 0 5861 5865
mp 1598 1826 5866
intro 5867
mp 4395 5858 5868
= 5841 5
imp 5870 89
all 5871
imp 5872 89
subst 5873 127 4947 5865 1826
mp 5839 5869 5874
mp 2748 1826 5875
intro 5876
= 5830 5
imp 5878 89
all 5879
imp 5880 89
= 5841 17
imp 5882 89
all 5883
imp 5884 89
imp 912 5873
imp 5885 5886
* 127 795
* 5888 1
= 5889 17
imp 5890 89
all 5891
imp 5892 89
= 5889 5
imp 5894 89
all 5895
imp 5896 89
imp 912 5897
imp 5893 5898
all 5899
spec 920 922 1826
spec 5900 1 5901
spec 5887 127 5902
imp 4761 1616
all 5904
all 5905
s 5888
+ 5907 1
= 5908 4767
imp 5909 89
all 5910
imp 5911 89
+ 4772 5888
= 17 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5912 5918
imp 5919 89
imp 5920 89
imp 5906 5921
imp 5922 89
imp 5923 89
imp 247 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
= 634 584
imp 5933 89
all 5934
imp 5935 89
= 1932 591
imp 5937 89
all 5938
imp 5939 89
imp 4706 2201
all 5941
all 5942
* 267 1234
s 5944
+ 5945 1
= 5946 4712
imp 5947 89
all 5948
imp 5949 89
+ 4717 5944
= 17 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5950 5956
imp 5957 89
imp 5958 89
imp 5943 5959
imp 5960 89
imp 5961 89
imp 247 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 4138 5873
imp 5970 5971
imp 5940 5972
= 5538 762
imp 5974 89
all 5975
imp 5976 89
= 169 2892
imp 5978 89
all 5979
imp 5980 89
imp 5981 2426
all 5982
all 5983
s 2710
* 5985 5
s 5986
= 634 5987
imp 5988 89
all 5989
imp 5990 89
* 1 5987
+ 5992 127
= 17 5993
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
imp 5991 5998
imp 5999 89
imp 6000 89
imp 5984 6001
imp 6002 89
imp 6003 89
imp 247 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 4165 912
imp 6012 6013
imp 5977 6014
all 6015
s 1600
= 169 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 2530
all 6022
all 6023
s 2806
* 6025 5
s 6026
= 634 6027
imp 6028 89
all 6029
imp 6030 89
* 1 6027
+ 6032 127
= 17 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6031 6038
imp 6039 89
imp 6040 89
imp 6024 6041
imp 6042 89
imp 6043 89
imp 247 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 2588 912
imp 6052 6053
imp 5556 6054
all 6055
all 6056
imp 1165 2992
all 6058
all 6059
imp 6060 1184
imp 6061 89
imp 6062 89
imp 247 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 3051 912
imp 6071 6072
imp 132 6073
all 6074
all 6075
all 6076
spec 1216 584 1826
spec 6077 371 6078
spec 6057 267 6079
spec 6016 922 6080
spec 5973 1 6081
= 1592 127
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
spec 3323 112 3324
mp 6087 6088 1826
mp 5936 6082 6089
imp 2321 1184
imp 6091 89
imp 6092 89
imp 247 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
= 4867 4712
imp 6102 89
all 6103
imp 6104 89
+ 4717 4865
= 17 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6105 6111
imp 6112 89
imp 6113 89
imp 5943 6114
imp 6115 89
imp 6116 89
imp 247 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 2776 6125
spec 4938 112 4939
spec 6126 5 6127
mp 6101 6128 1826
mp 5932 6090 6129
mp 4111 6130 1826
mp 5881 5903 6131
spec 4139 1 1826
mp 4111 6133 1826
mp 440 6132 6134
mp 5834 5877 6135
intro 6136
imp 2776 1631
spec 6138 5 1826
mp 6101 6139 1826
mp 5617 6137 6140
mp 89 1826 6141
intro 6142
gen 6143
mp 5809 5828 6144
intro 6145
dne 6146
mp 89 1826 6147
intro 6148
gen 6149
mp 5788 5807 6150
intro 6151
dne 6152
intro 6153
dne 6154
intro 6155
mp 1315 1826 6156
imp 2332 89
all 6158
spec 5826 17 5827
= 70 267
imp 6161 89
all 6162
imp 6163 89
= 1413 17
imp 6165 89
all 6166
imp 6167 89
imp 912 1417
imp 6168 6169
all 6170
spec 920 5 1826
spec 6171 1 6172
spec 918 127 6173
imp 4100 5667
imp 6175 89
imp 6176 89
imp 247 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
= 2179 267
imp 6186 89
all 6187
imp 6188 89
= 1932 2808
imp 6190 89
all 6191
imp 6192 89
+ 2813 267
= 17 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 6193 6199
imp 6200 89
imp 6201 89
imp 4127 6202
imp 6203 89
imp 6204 89
imp 247 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 2776 916
imp 6213 6214
imp 6189 6215
= 2402 584
imp 6217 89
all 6218
imp 6219 89
= 634 2894
imp 6221 89
all 6222
imp 6223 89
+ 2899 127
= 17 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6224 6230
imp 6231 89
imp 6232 89
imp 4154 6233
imp 6234 89
imp 6235 89
imp 247 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 2706 2426
all 6245
all 6246
imp 6247 2726
imp 6248 89
imp 6249 89
imp 247 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 912
imp 6244 6259
imp 6220 6260
all 6261
= 2508 112
imp 6263 89
all 6264
imp 6265 89
= 169 2410
imp 6267 89
all 6268
imp 6269 89
imp 6270 2530
all 6271
all 6272
* 6017 5
s 6274
= 634 6275
imp 6276 89
all 6277
imp 6278 89
* 1 6275
+ 6280 127
= 17 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6279 6286
imp 6287 89
imp 6288 89
imp 6273 6289
imp 6290 89
imp 6291 89
imp 247 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 6053
imp 6266 6301
all 6302
all 6303
spec 6077 267 6078
spec 6304 112 6305
spec 6262 5 6306
spec 6216 1 6307
mp 6086 6308 1826
mp 6185 6309 1826
mp 2332 6310 1826
mp 912 6174 6311
spec 438 17 1826
spec 6138 1 1826
mp 2332 6314 1826
mp 1365 6313 6315
intro 6316
mp 440 6312 6317
mp 6164 1826 6318
intro 6319
gen 6320
mp 6159 6160 6321
intro 6322
dne 6323
intro 6324
gen 6325
intro 6326
mp 1316 6157 6327
intro 6328
intro 6329
intro 6330
intro 6331
intro 6332
gen 6333
gen 6334
gen 6335
gen 6336
gen 6337
mp 1328 5786 6338
intro 6339
spec 328 1 1826
= 127 193
imp 6342 89
all 6343
spec 198 112 1826
mp 1372 6345 1826
= 148 17
* 148 193
= 6348 220
* 146 193
* 112 193
= 6350 6351
= 146 112
imp 6352 6353
* 1123 193
= 6355 221
= 1123 5
imp 6356 6357
all 6358
spec 229 148 1826
spec 6359 17 6360
spec 6354 1 6361
= 5848 326
* 146 267
= 6364 1
* 127 112
* 6366 5
* 267 127
* 6368 17
= 6369 1
* 1 267
= 1268 6371
spec 66 127 1826
spec 6372 17 6373
subst 6370 146 5305 6374 1826
* 5 2086
= 1 6369
* 2086 5
* 127 267
* 6379 17
= 6380 1
* 5 127
* 112 6382
* 17 267
* 127 6384
= 6385 1
* 5300 127
* 5305 1
* 17 1413
= 6388 6389
* 148 1
* 112 59
= 6391 6392
all 6393
spec 86 5 1826
spec 6394 112 6395
spec 6390 127 6396
* 148 127
= 6364 6371
refl 6398
law 6400
subst 6399 148 5300 5314 6401
= 1 6364
* 127 70
= 5848 6404
* 4595 1
* 267 59
= 6406 6407
all 6408
spec 86 112 1826
spec 6409 5 6410
spec 6405 127 6411
subst 6403 6398 6383 6412 6401
subst 6386 6398 6387 6402 6413
subst 6386 6387 6376 6397 6414
* 112 4556
* 127 4566
= 6417 1413
spec 6372 5 6373
refl 6416
law 6420
subst 6418 4556 6382 6419 6421
* 6379 1
* 127 1268
= 6423 6424
spec 6409 127 6410
spec 6425 5 6426
subst 6381 6416 6383 6422 6427
subst 6381 6383 6376 6415 6428
= 6369 1364
spec 6372 112 6373
refl 6367
law 6432
subst 6430 6366 2086 6431 6433
subst 6370 6378 6376 6429 6434
subst 6377 6367 6376 6435 6433
subst 6365 6387 6376 6397 6402
subst 6365 6376 6367 6436 6437
subst 6365 6367 5305 6375 6438
subst 6363 127 193 1826 6439
mp 6349 6362 6440
mp 6347 1826 6441
intro 6442
gen 6443
mp 6344 6346 6444
intro 6445
dne 6446
mp 909 6341 6447
intro 6448
mp 330 1826 6449
intro 6450
gen 6451
mp 1223 1826 6452
intro 6453
dne 6454
intro 6455
intro 6456
gen 6457
gen 6458
gen 6459
mp 1229 6340 6460
intro 6461
spec 5826 1 5827
= 1413 112
imp 6464 89
all 6465
imp 6466 89
= 1932 1283
imp 6468 89
all 6469
imp 6470 89
+ 1288 267
= 17 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6471 6477
imp 6478 89
imp 6479 89
imp 1619 6480
imp 6481 89
imp 6482 89
imp 247 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
s 4950
+ 6492 1
= 6493 1283
imp 6494 89
all 6495
imp 6496 89
+ 1288 4950
= 17 6498
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 6497 6503
imp 6504 89
imp 6505 89
imp 1619 6506
imp 6507 89
imp 6508 89
imp 247 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
s 5017
+ 6518 1
= 6519 2712
imp 6520 89
all 6521
imp 6522 89
+ 2717 5017
= 17 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6523 6529
imp 6530 89
imp 6531 89
imp 2709 6532
imp 6533 89
imp 6534 89
imp 247 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 2737 4664
imp 6543 6544
= 634 2808
imp 6546 89
all 6547
imp 6548 89
+ 2813 127
= 17 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 6549 6555
imp 6556 89
imp 6557 89
imp 2805 6558
imp 6559 89
imp 6560 89
imp 247 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 2833 104
imp 6569 6570
all 6571
imp 2577 1067
imp 6573 89
imp 6574 89
imp 247 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 2588 104
imp 6583 6584
all 6585
all 6586
spec 1083 584 1826
spec 6587 127 6588
spec 6572 326 6589
spec 6545 17 6590
imp 583 2201
all 6592
all 6593
s 5265
= 6519 6595
imp 6596 89
all 6597
imp 6598 89
* 1 6595
+ 6600 5017
= 17 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 6599 6606
imp 6607 89
imp 6608 89
imp 6594 6609
imp 6610 89
imp 6611 89
imp 247 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
+ 1600 591
= 169 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 2201
all 6626
all 6627
* 591 112
s 6629
+ 6630 1
+ 795 267
s 6632
* 6633 5
s 6634
= 6631 6635
imp 6636 89
all 6637
imp 6638 89
* 1 6635
+ 6640 6629
= 17 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6639 6646
imp 6647 89
imp 6648 89
imp 6628 6649
imp 6650 89
imp 6651 89
imp 247 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 2215 6660
+ 2185 584
= 169 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 2426
all 6667
all 6668
* 762 112
s 6670
+ 6671 1
+ 1234 127
s 6673
* 6674 5
s 6675
= 6672 6676
imp 6677 89
all 6678
imp 6679 89
* 1 6676
+ 6681 6670
= 17 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6680 6687
imp 6688 89
imp 6689 89
imp 6669 6690
imp 6691 89
imp 6692 89
imp 247 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 4906 6701
all 6702
= 5538 2712
imp 6704 89
all 6705
imp 6706 89
+ 2717 584
= 17 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6707 6713
imp 6714 89
imp 6715 89
imp 4100 6716
imp 6717 89
imp 6718 89
imp 247 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 755 2530
all 6728
all 6729
imp 6730 849
imp 6731 89
imp 6732 89
imp 247 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
+ 2410 584
= 169 6742
imp 6743 89
all 6744
imp 6745 89
imp 6746 2530
all 6747
all 6748
+ 1600 127
s 6750
* 6751 5
s 6752
= 1125 6753
imp 6754 89
all 6755
imp 6756 89
* 1 6753
+ 6758 1123
= 17 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6757 6764
imp 6765 89
imp 6766 89
imp 6749 6767
imp 6768 89
imp 6769 89
imp 247 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6741 6778
all 6779
all 6780
imp 4138 6781
imp 755 2992
all 6783
all 6784
imp 6785 849
imp 6786 89
imp 6787 89
imp 247 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 1119 2992
all 6797
all 6798
imp 6799 1143
imp 6800 89
imp 6801 89
imp 247 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6796 6810
all 6811
all 6812
imp 4906 6813
all 6814
spec 1160 584 1826
spec 6815 267 6816
spec 6782 112 6817
mp 6727 6818 1826
spec 6703 5 6819
spec 6661 1 6820
mp 5802 6821 1826
subst 6620 547 127 1826 6822
mp 6517 6591 6823
mp 6491 6824 1826
= 326 326
= 1413 4556
imp 6827 89
spec 6828 1 1826
mp 6826 6829 4651
intro 6830
subst 1272 326 17 6825 6831
mp 6467 1826 6832
intro 6833
gen 6834
mp 5804 6463 6835
intro 6836
dne 6837
mp 330 1826 6838
intro 6839
gen 6840
mp 131 1826 6841
intro 6842
dne 6843
intro 6844
intro 6845
intro 6846
gen 6847
gen 6848
gen 6849
gen 6850
gen 6851
mp 1217 6462 6852
intro 6853
imp 865 1100
all 6855
all 6856
imp 6857 981
imp 6858 89
imp 6859 89
imp 247 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
+ 762 861
= 169 6869
imp 6870 89
all 6871
imp 6872 89
imp 6873 1100
all 6874
all 6875
+ 584 633
s 6877
* 6878 5
s 6879
= 1125 6880
imp 6881 89
all 6882
imp 6883 89
* 1 6880
+ 6885 1123
= 17 6886
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 6884 6891
imp 6892 89
imp 6893 89
imp 6876 6894
imp 6895 89
imp 6896 89
imp 247 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6868 6905
all 6906
imp 1156 6907
all 6908
+ 591 0
= 169 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 1012
all 6915
all 6916
s 6366
+ 6918 1
+ 267 0
s 6920
* 6921 5
s 6922
= 6919 6923
imp 6924 89
all 6925
imp 6926 89
* 1 6923
+ 6928 6366
= 17 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6927 6934
imp 6935 89
imp 6936 89
imp 6917 6937
imp 6938 89
imp 6939 89
imp 247 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 4426 6948
all 6949
ind 1156
+ 762 0
= 169 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 1100
all 6957
all 6958
+ 584 0
s 6960
* 6961 5
s 6962
= 737 6963
imp 6964 89
all 6965
imp 6966 89
* 1 6963
+ 6968 112
= 17 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6967 6974
imp 6975 89
imp 6976 89
imp 6959 6977
imp 6978 89
imp 6979 89
imp 247 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
= 1 69
= 70 17
imp 4387 965
spec 967 112 1826
spec 6991 1 6992
mp 4426 6993 1826
subst 1931 1 51 6994 2034
spec 53 5 1826
subst 6990 51 1 6995 6996
refl 59
law 6998
subst 6989 59 5 6997 6999
imp 583 1100
all 7001
all 7002
= 1932 6595
imp 7004 89
all 7005
imp 7006 89
+ 6600 267
= 17 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7007 7013
imp 7014 89
imp 7015 89
imp 7003 7016
imp 7017 89
imp 7018 89
imp 247 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
+ 17 0
= 1 5494
add0 17
law 7030
refl 7028
law 7032
subst 7029 7028 17 7031 7033
subst 7027 17 7028 7034 1826
subst 6988 5 59 7000 7035
intro 7036
gen 7037
mp 6950 6951 7038
= 5 6371
imp 7040 89
imp 1264 7041
imp 7042 89
imp 7043 89
all 7044
imp 4823 1250
all 7046
all 7047
= 737 4832
imp 7049 89
all 7050
imp 7051 89
+ 4837 112
= 17 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 7052 7058
imp 7059 89
imp 7060 89
imp 7048 7061
imp 7062 89
imp 7063 89
imp 247 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
= 5 4858
imp 7073 89
imp 2332 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7072 7079
imp 865 1616
all 7081
all 7082
imp 7083 981
imp 7084 89
imp 7085 89
imp 247 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
= 5 4962
imp 7095 89
imp 2215 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7094 7101
all 7102
spec 1053 127 1826
spec 7103 5 7104
spec 7080 1 7105
mp 6868 7106 1826
+ 795 1281
= 169 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 1250
all 7113
all 7114
+ 591 635
s 7116
* 7117 5
s 7118
= 5253 7119
imp 7120 89
all 7121
imp 7122 89
* 1 7119
+ 7124 5251
= 17 7125
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 7123 7130
imp 7131 89
imp 7132 89
imp 7115 7133
imp 7134 89
imp 7135 89
imp 247 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
+ 1234 2710
= 169 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 1616
all 7150
all 7151
s 6869
* 7153 5
s 7154
= 737 7155
imp 7156 89
all 7157
imp 7158 89
* 1 7155
+ 7160 112
= 17 7161
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
imp 7159 7166
imp 7167 89
imp 7168 89
imp 7152 7169
imp 7170 89
imp 7171 89
imp 247 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
* 326 267
* 4556 584
= 7182 1
* 112 6371
* 127 922
= 7185 1413
subst 1509 5 6371 1826 3616
refl 7184
law 7188
subst 7186 6371 5 7187 7189
* 1 869
= 1 7185
= 7185 1
* 1043 267
* 6382 1
* 5 1413
= 7195 7196
spec 85 112 4972
spec 7197 267 7198
= 7182 4858
spec 5312 1 5313
refl 7181
law 7202
subst 7200 326 1043 7201 7203
= 1 7182
* 4556 1
* 127 59
= 7206 7207
spec 6409 1 6410
spec 7208 267 7209
subst 7205 7181 7184 7210 7203
subst 7193 7181 7194 7204 7211
subst 7193 7194 7191 7199 7212
subst 7192 7184 7191 7213 7189
subst 7183 7194 7191 7199 7204
subst 7183 7191 7184 7214 7215
subst 7183 7184 148 7190 7216
imp 583 1616
all 7218
all 7219
* 5017 795
s 7221
+ 7222 1
= 7223 6595
imp 7224 89
all 7225
imp 7226 89
+ 6600 7221
= 17 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7227 7233
imp 7234 89
imp 7235 89
imp 7220 7236
imp 7237 89
imp 7238 89
imp 247 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
s 133
+ 127 168
+ 267 112
s 7250
= 7251 1
+ 17 127
+ 51 7253
+ 267 371
= 1 7255
= 7255 1
+ 51 17
+ 127 7258
+ 267 5451
= 7260 1
+ 51 133
+ 51 7250
= 7263 304
+ 1 267
= 1329 7265
spec 15 127 1826
spec 7266 17 7267
refl 7262
law 7269
subst 7264 133 7253 7268 7270
+ 267 304
+ 51 1329
= 7272 7273
+ 584 8
+ 5 1592
= 7275 7276
all 7277
spec 34 127 1826
spec 7278 51 7279
spec 7274 17 7280
subst 7261 7262 7254 7271 7281
= 7255 1329
= 371 1
+ 17 51
+ 1 112
= 113 7286
spec 15 17 1826
spec 7287 51 7288
= 1 5486
= 5486 1
s 7028
= 5495 193
refl 7292
law 7294
subst 7293 7028 17 7031 7295
addS 17 0
law 7297
subst 7291 7292 168 7296 7298
refl 7285
law 7300
subst 7290 7285 168 7299 7301
subst 7284 7285 7258 7289 7302
refl 7249
law 7304
subst 7283 168 7258 7303 7305
subst 7257 7259 7254 7282 7306
subst 7256 7249 7254 7307 7305
+ 7253 51
+ 112 267
+ 7310 51
= 7311 1
+ 17 5453
+ 112 304
+ 51 113
= 7314 7315
+ 127 8
+ 5 128
= 7317 7318
all 7319
spec 34 17 1826
spec 7320 51 7321
spec 7316 127 7322
+ 17 5491
+ 267 51
+ 112 7325
= 7326 113
spec 7266 51 7267
refl 7324
law 7329
subst 7327 5491 5453 7328 7330
+ 7310 1
+ 112 1329
= 7332 7333
+ 127 5
+ 7335 1
= 7336 7317
all 7337
spec 23 17 1826
spec 7338 127 7339
spec 7334 51 7340
subst 7312 7324 7313 7331 7341
subst 7312 7313 7254 7323 7342
s 7253
= 1 7311
+ 7253 0
s 7346
+ 7310 0
s 7348
= 7349 193
add0 7253
law 7351
refl 7347
law 7353
subst 7350 7346 7253 7352 7354
addS 7253 0
law 7356
subst 7312 7347 7344 7355 7357
refl 7309
law 7359
subst 7345 7309 7344 7358 7360
= 7251 193
refl 7248
law 7363
subst 7362 133 7253 7268 7364
subst 7252 7344 7309 7361 7365
subst 7252 7309 7254 7343 7366
subst 7252 7254 7249 7308 7367
+ 795 591
= 169 7369
imp 7370 89
all 7371
imp 7372 89
imp 7373 1250
all 7374
all 7375
+ 591 267
s 7377
* 7378 5
s 7379
= 6493 7380
imp 7381 89
all 7382
imp 7383 89
* 1 7380
+ 7385 4950
= 17 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 7384 7391
imp 7392 89
imp 7393 89
imp 7376 7394
imp 7395 89
imp 7396 89
imp 247 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
+ 1234 762
= 169 7406
imp 7407 89
all 7408
imp 7409 89
imp 7410 1616
all 7411
all 7412
s 1115
* 7414 5
s 7415
= 737 7416
imp 7417 89
all 7418
imp 7419 89
* 1 7416
+ 7421 112
= 17 7422
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 7420 7427
imp 7428 89
imp 7429 89
imp 7413 7430
imp 7431 89
imp 7432 89
imp 247 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
s 7406
= 169 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 1616
all 7447
all 7448
s 7414
* 7450 5
s 7451
= 4829 7452
imp 7453 89
all 7454
imp 7455 89
* 1 7452
+ 7457 4827
= 17 7458
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 7456 7463
imp 7464 89
imp 7465 89
imp 7449 7466
imp 7467 89
imp 7468 89
imp 247 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7441 7477
imp 865 2201
all 7479
all 7480
= 4867 874
imp 7482 89
all 7483
imp 7484 89
+ 879 4865
= 17 7486
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
imp 7485 7491
imp 7492 89
imp 7493 89
imp 7481 7494
imp 7495 89
imp 7496 89
imp 247 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 5823 7505
all 7506
spec 902 267 1826
spec 7507 133 7508
spec 7478 326 7509
= 6631 7416
imp 7511 89
all 7512
imp 7513 89
+ 7421 6629
= 17 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 7514 7520
imp 7521 89
imp 7522 89
imp 7413 7523
imp 7524 89
imp 7525 89
imp 247 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 2332 7534
spec 7535 1 1826
mp 1264 7536 1826
mp 7405 7510 7537
subst 7247 7248 7249 7368 7538
subst 7180 7181 148 7217 7539
intro 7540
mp 7040 1826 1826
intro 7542
intro 7543
mp 7042 1826 7544
intro 7545
dne 7546
mp 7040 7541 7547
intro 7548
mp 1264 1826 1826
intro 7550
intro 7551
mp 7042 1826 7552
intro 7553
dne 7554
mp 1264 7549 7555
intro 7556
mp 7043 7557 1826
mp 7144 1826 7558
intro 7559
gen 7560
mp 7045 7107 7561
intro 7562
dne 7563
intro 7564
gen 7565
intro 7566
gen 7567
mp 6909 7039 7568
intro 7569
gen 7570
gen 7571
gen 7572
mp 1161 6854 7573
intro 7574
imp 4823 1012
all 7576
all 7577
= 634 4832
imp 7579 89
all 7580
imp 7581 89
+ 4837 127
= 17 7583
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 7582 7588
imp 7589 89
imp 7590 89
imp 7578 7591
imp 7592 89
imp 7593 89
imp 247 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7578 7061
imp 7603 89
imp 7604 89
imp 247 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 104
imp 7602 7614
all 7615
all 7616
imp 1082 7617
all 7618
= 634 234
imp 7620 89
all 7621
imp 7622 89
+ 239 127
= 17 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7623 7629
imp 7630 89
imp 7631 89
imp 3955 7632
imp 7633 89
imp 7634 89
imp 247 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 3966 104
imp 7643 7644
all 7645
all 7646
ind 1082
imp 4426 965
spec 967 17 1826
spec 7649 1 7650
mp 3966 7651 1826
subst 1931 1 51 7652 2034
spec 7649 5 7650
mp 7643 7654 1826
subst 4643 51 1 7653 7655
intro 7656
intro 7657
gen 7658
gen 7659
mp 7647 7648 7660
= 17 2834
imp 7662 89
imp 2165 7663
imp 7664 89
imp 7665 89
all 7666
imp 4761 1100
all 7668
all 7669
imp 7670 4781
imp 7671 89
imp 7672 89
imp 247 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 1308 7041
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7681 7686
imp 865 1250
all 7688
all 7689
imp 7690 981
imp 7691 89
imp 7692 89
imp 247 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 1675 7074
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7701 7706
all 7707
spec 1053 112 1826
spec 7708 17 7709
spec 7687 5 7710
mp 7602 7711 1826
= 17 6371
imp 7713 89
imp 1308 7714
imp 7715 89
imp 7716 89
all 7717
= 634 4767
imp 7719 89
all 7720
imp 7721 89
+ 4772 127
= 17 7723
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
imp 7722 7728
imp 7729 89
imp 7730 89
imp 7670 7731
imp 7732 89
imp 7733 89
imp 247 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 4706 1250
all 7743
all 7744
imp 7745 4726
imp 7746 89
imp 7747 89
imp 247 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 4111 7074
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7756 7761
spec 7103 112 7104
spec 7762 5 7763
mp 7742 7764 1826
* 17 584
= 7766 1
mp 7713 1826 1826
intro 7768
intro 7769
mp 7715 1826 7770
intro 7771
dne 7772
refl 17
law 7774
subst 1749 17 6371 7773 7775
= 7766 4858
imp 1280 5641
imp 7778 89
imp 7779 89
imp 247 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
= 1932 2712
imp 7789 89
all 7790
imp 7791 89
+ 2717 267
= 17 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7792 7798
imp 7799 89
imp 7800 89
imp 4100 7801
imp 7802 89
imp 7803 89
imp 247 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 4111 4643
imp 7812 7813
imp 4127 6558
imp 7815 89
imp 7816 89
imp 247 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 4138 104
imp 7825 7826
all 7827
spec 7828 5 1826
spec 7814 1 7829
= 112 268
imp 7831 89
imp 7788 7832
mp 7788 1826 1826
intro 7834
intro 7835
mp 7833 1826 7836
intro 7837
dne 7838
mp 7788 7830 7839
mp 1308 1826 1826
intro 7841
intro 7842
mp 7715 1826 7843
intro 7844
dne 7845
mp 1308 7840 7846
refl 268
law 7848
subst 7777 5 1 7847 7849
subst 7767 6371 17 7776 7850
mp 7831 1826 1826
intro 7852
intro 7853
mp 7833 1826 7854
intro 7855
dne 7856
subst 3222 268 17 7851 7857
mp 2677 1826 7858
intro 7859
gen 7860
mp 7718 7765 7861
intro 7862
dne 7863
mp 37 1826 7864
intro 7865
gen 7866
mp 7667 7712 7867
intro 7868
dne 7869
intro 7870
intro 7871
gen 7872
gen 7873
intro 7874
gen 7875
mp 7619 7661 7876
gen 7877
mp 1084 7575 7878
intro 7879
imp 7667 89
= 112 6371
imp 7882 89
imp 1308 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
* 635 17
s 7889
= 7 7890
imp 7891 89
all 7892
imp 7893 89
* 1 7890
+ 7895 5
= 112 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7894 7901
imp 7902 89
imp 7903 89
all 7904
= 267 259
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 257 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
all 7915
spec 408 5 1826
spec 7916 1 7917
spec 406 112 7918
= 127 4858
imp 7920 89
imp 4111 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
spec 7924 1 1826
= 127 240
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 238 7932
imp 7933 89
= 584 259
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 257 7939
imp 7940 89
= 584 1092
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 1091 7946
imp 7947 89
imp 7941 7948
imp 1165 7949
all 7950
all 7951
= 169 1170
imp 7953 89
all 7954
imp 7955 89
+ 1175 17
= 127 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7956 7962
imp 7963 89
imp 7964 89
imp 7952 7965
imp 7966 89
imp 7967 89
imp 7934 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
spec 1306 17 1826
= 232 4501
imp 7975 89
all 7976
imp 7977 89
* 1 4501
+ 7979 51
= 112 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 7978 7985
imp 7986 89
* 271 127
s 7988
= 999 7989
imp 7990 89
all 7991
imp 7992 89
* 1 7989
+ 7994 997
= 267 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7993 8000
imp 8001 89
imp 819 8002
imp 996 8003
all 8004
all 8005
imp 8006 7904
imp 8007 89
imp 8008 89
imp 7987 8009
imp 8010 89
spec 7971 5 1826
mp 7987 1826 1826
= 737 2710
imp 8014 89
all 8015
imp 8016 89
= 7 456
imp 8018 89
all 8019
imp 8020 89
* 1 456
+ 8022 5
= 584 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8021 8028
imp 8029 89
s 371
* 8031 267
s 8032
= 1087 8033
imp 8034 89
all 8035
imp 8036 89
* 1 8033
+ 8038 1085
= 584 8039
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 8037 8044
imp 8045 89
imp 8030 8046
imp 8017 8047
* 271 584
s 8049
= 1237 8050
imp 8051 89
all 8052
imp 8053 89
* 1 8050
+ 8055 1235
= 591 8056
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
imp 8054 8061
imp 8062 89
imp 600 8063
imp 4706 8064
all 8065
spec 8066 5 1826
spec 8048 1 8067
= 2179 1281
imp 8069 89
all 8070
imp 8071 89
= 737 762
imp 8073 89
all 8074
imp 8075 89
= 2402 5
imp 8077 89
all 8078
imp 8079 89
imp 8080 4355
imp 8076 8081
= 634 17
imp 8083 89
all 8084
imp 8085 89
= 634 5
imp 8087 89
all 8088
imp 8089 89
imp 108 8090
imp 8086 8091
all 8092
spec 125 6 1826
spec 8093 584 8094
spec 8082 861 8095
mp 996 8096 1826
spec 102 584 1826
mp 8072 8097 8098
mp 4823 8068 8099
mp 819 8100 1826
intro 8101
intro 8102
gen 8103
gen 8104
mp 8006 1826 8105
mp 7903 8106 1826
intro 8107
mp 8008 8013 8108
intro 8109
mp 8011 8012 8110
intro 8111
mp 7973 7974 8112
intro 8113
mp 1308 1826 8114
* 4830 17
s 8116
= 924 8117
imp 8118 89
all 8119
imp 8120 89
* 1 8117
+ 8122 922
= 112 8123
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 8121 8128
imp 8129 89
= 634 8117
imp 8131 89
all 8132
imp 8133 89
+ 8122 127
= 112 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8134 8140
imp 8141 89
* 4765 112
s 8143
= 1932 8144
imp 8145 89
all 8146
imp 8147 89
* 1 8144
+ 8149 267
= 127 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8148 8155
imp 8156 89
= 7 8144
imp 8158 89
all 8159
imp 8160 89
+ 8149 5
= 127 8162
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 8161 8167
imp 8168 89
imp 8169 3222
imp 8157 8170
* 4710 127
s 8172
= 169 8173
imp 8174 89
all 8175
imp 8176 89
* 1 8173
+ 8178 17
= 267 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8177 8184
imp 8185 89
= 7 8173
imp 8187 89
all 8188
imp 8189 89
+ 8178 5
= 267 8191
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8190 8196
imp 8197 89
imp 8198 104
imp 8186 8199
all 8200
= 169 456
imp 8202 89
all 8203
imp 8204 89
+ 8022 17
= 584 8206
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8205 8211
imp 8212 89
imp 8030 104
imp 8213 8214
all 8215
all 8216
= 591 534
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 532 8222
imp 8223 89
= 591 689
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 688 8229
imp 8230 89
imp 8231 104
imp 8224 8232
all 8233
all 8234
all 8235
spec 702 17 1826
spec 8236 5 8237
spec 8217 633 8238
spec 8201 112 8239
spec 8171 6371 8240
mp 8142 8241 1826
= 1932 635
imp 8243 89
all 8244
imp 8245 89
= 5538 861
imp 8247 89
all 8248
imp 8249 89
* 861 112
s 8251
= 7 8252
imp 8253 89
all 8254
imp 8255 89
* 1 8252
+ 8257 5
= 127 8258
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 8256 8263
imp 8264 89
= 832 8144
imp 8266 89
all 8267
imp 8268 89
+ 8149 830
= 127 8270
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 8269 8275
imp 8276 89
imp 8265 8277
imp 8250 8278
imp 4823 8003
all 8280
spec 8281 127 1826
spec 8279 1 8282
spec 92 633 1826
mp 8246 8283 8284
mp 7903 8285 1826
mp 8130 8242 8286
mp 7882 8115 8287
intro 8288
mp 7885 7927 8289
intro 8290
mp 7926 1826 8291
intro 8292
gen 8293
mp 7905 7919 8294
intro 8295
dne 8296
intro 8297
mp 980 1826 1826
intro 8299
intro 8300
mp 982 1826 8301
intro 8302
dne 8303
mp 980 8298 8304
intro 8305
mp 868 1826 1826
intro 8307
intro 8308
mp 982 1826 8309
intro 8310
dne 8311
mp 868 8306 8312
intro 8313
mp 983 1826 1826
intro 8315
intro 8316
mp 985 1826 8317
intro 8318
dne 8319
mp 983 8314 8320
intro 8321
mp 247 1826 1826
intro 8323
intro 8324
mp 985 1826 8325
intro 8326
dne 8327
mp 247 8322 8328
intro 8329
mp 986 8330 1826
mp 7888 1826 8331
intro 8332
gen 8333
mp 988 1826 8334
intro 8335
dne 8336
mp 7881 1826 8337
intro 8338
gen 8339
mp 991 1826 8340
intro 8341
dne 8342
intro 8343
gen 8344
gen 8345
gen 8346
mp 1054 7880 8347
intro 8348
= 5 51
= 17 51
= 634 4501
imp 8352 89
all 8353
imp 8354 89
+ 7979 127
= 112 8356
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
imp 8355 8361
imp 8362 89
= 7 4501
imp 8364 89
all 8365
imp 8366 89
+ 7979 5
= 112 8368
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
imp 8367 8373
imp 8374 89
= 112 1
imp 8375 8376
imp 8363 8377
= 169 4579
imp 8379 89
all 8380
imp 8381 89
* 1 4579
+ 8383 17
= 127 8384
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 8382 8389
imp 8390 89
= 7 4579
imp 8392 89
all 8393
imp 8394 89
+ 8383 5
= 127 8396
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 8395 8401
imp 8402 89
imp 8403 104
imp 8391 8404
all 8405
= 584 534
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 532 8411
imp 8412 89
= 584 689
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 688 8418
imp 8419 89
imp 8420 104
imp 8413 8421
all 8422
all 8423
all 8424
spec 702 5 1826
spec 8425 1 8426
spec 700 0 8427
spec 8406 17 8428
spec 8378 51 8429
mp 952 8430 1826
mp 247 8431 1826
intro 8432
mp 952 1826 1826
intro 8434
intro 8435
mp 954 1826 8436
intro 8437
dne 8438
mp 952 8433 8439
intro 8440
mp 940 1826 1826
intro 8442
intro 8443
mp 954 1826 8444
intro 8445
dne 8446
mp 940 8441 8447
intro 8448
mp 955 1826 1826
intro 8450
intro 8451
mp 957 1826 8452
intro 8453
dne 8454
mp 955 8449 8455
intro 8456
mp 957 1826 8325
intro 8458
dne 8459
mp 247 8457 8460
intro 8461
mp 958 8462 1826
mp 8351 1826 8463
intro 8464
gen 8465
mp 960 1826 8466
intro 8467
dne 8468
mp 8350 1826 8469
intro 8470
gen 8471
mp 963 1826 8472
intro 8473
dne 8474
intro 8475
gen 8476
gen 8477
mp 968 8349 8478
intro 8479
= 1268 112
imp 8481 89
all 8482
imp 8483 89
= 7207 17
spec 8482 59 1826
* 267 69
= 8487 1
* 4566 5
= 8489 1
= 8489 64
refl 7206
law 8492
subst 8491 4556 112 1826 8493
subst 8490 326 17 1826 8494
= 1 8489
* 4566 1
* 267 70
= 8497 8498
* 4603 1
* 584 59
= 8500 8501
all 8502
spec 86 127 1826
spec 8503 5 8504
spec 8499 1 8505
subst 8496 7206 7207 8506 8493
subst 8488 7206 17 8495 8507
mp 8485 8486 8508
intro 8509
mp 8484 1826 8510
intro 8511
gen 8512
mp 329 1826 8513
intro 8514
dne 8515
mp 6168 1826 8516
intro 8517
gen 8518
mp 329 1826 8519
intro 8520
dne 8521
intro 8522
intro 8523
gen 8524
gen 8525
gen 8526
mp 921 8480 8527
intro 8528
imp 992 89
all 8530
imp 8531 89
imp 906 8532
all 8533
imp 964 89
all 8535
imp 8536 89
ind 906
spec 8535 51 1826
mp 302 8539 2117
intro 8540
mp 8537 8538 8541
imp 7613 89
all 8543
imp 8544 89
spec 8543 1364 1826
* 112 584
s 8547
+ 8548 1
= 8549 4832
imp 8550 89
all 8551
imp 8552 89
+ 4837 8547
= 17 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8553 8559
imp 8560 89
imp 8561 89
imp 7578 8562
imp 8563 89
imp 8564 89
imp 247 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 1042 8573
* 112 591
s 8575
+ 8576 1
= 8577 874
imp 8578 89
all 8579
imp 8580 89
+ 879 8575
= 17 8582
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 8581 8587
imp 8588 89
imp 8589 89
imp 6857 8590
imp 8591 89
imp 8592 89
imp 247 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 1114 8601
all 8602
spec 902 17 1826
spec 8603 5 8604
spec 8574 1 8605
mp 860 8606 1826
mp 899 8546 8607
intro 8608
mp 8545 1826 8609
intro 8610
gen 8611
mp 905 1826 8612
intro 8613
dne 8614
intro 8615
gen 8616
mp 8534 8542 8617
gen 8618
mp 908 8529 8619
intro 8620
* 127 584
s 8622
+ 8623 1
= 8624 4832
imp 8625 89
all 8626
imp 8627 89
+ 4837 8622
= 17 8629
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
imp 8628 8634
imp 8635 89
imp 8636 89
imp 7578 8637
imp 8638 89
imp 8639 89
imp 247 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
* 267 591
s 8649
+ 8650 1
= 8651 4767
imp 8652 89
all 8653
imp 8654 89
+ 4772 8649
= 17 8656
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
imp 8655 8661
imp 8662 89
imp 8663 89
imp 7670 8664
imp 8665 89
imp 8666 89
imp 247 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
= 7 453
imp 8676 89
all 8677
imp 8678 89
* 1 453
+ 8680 5
= 584 8681
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 8679 8686
imp 8687 89
imp 8688 266
imp 4761 8689
all 8690
all 8691
imp 8692 89
imp 8663 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 600 266
imp 4706 8701
all 8702
all 8703
imp 8704 89
imp 4725 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
= 795 764
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
imp 761 8718
imp 8719 89
imp 8720 266
imp 755 8721
all 8722
all 8723
imp 8724 89
imp 751 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
all 8733
all 8734
spec 787 5 1826
spec 8735 1 8736
spec 785 371 8737
spec 8713 5305 8738
* 584 762
s 8740
+ 8741 1
= 8742 4712
imp 8743 89
all 8744
imp 8745 89
+ 4717 8740
= 17 8747
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 8746 8752
imp 8753 89
imp 8754 89
imp 7745 8755
imp 8756 89
imp 8757 89
imp 247 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 5981 1616
all 8767
all 8768
* 591 795
s 8770
+ 8771 1
= 8772 5987
imp 8773 89
all 8774
imp 8775 89
+ 5992 8770
= 17 8777
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 8776 8782
imp 8783 89
imp 8784 89
imp 8769 8785
imp 8786 89
imp 8787 89
imp 247 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
= 112 240
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
imp 238 8801
imp 8802 89
= 267 1242
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 1241 8808
imp 8809 89
imp 7912 8810
imp 4706 8811
all 8812
all 8813
= 112 8747
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 8746 8819
imp 8820 89
imp 8821 89
imp 8814 8822
imp 8823 89
imp 8824 89
imp 8803 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
spec 8794 5 1826
spec 8828 1 1826
= 232 4579
imp 8833 89
all 8834
imp 8835 89
+ 8383 51
= 127 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8836 8842
imp 8843 89
= 304 861
imp 8845 89
all 8846
imp 8847 89
= 304 1281
imp 8849 89
all 8850
imp 8851 89
* 51 127
s 8853
= 7 8854
imp 8855 89
all 8856
imp 8857 89
* 1 8854
+ 8859 5
= 267 8860
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 8858 8865
imp 8866 89
imp 8867 8375
imp 8852 8868
spec 8691 0 1826
spec 8869 51 8870
spec 308 267 1826
mp 8848 8871 8872
mp 8844 8873 1826
mp 247 1826 8874
= 5 591
imp 8876 89
* 271 267
s 8878
= 1087 8879
imp 8880 89
all 8881
imp 8882 89
* 1 8879
+ 8884 1085
= 584 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8883 8890
imp 8891 89
+ 271 1
= 8893 2710
imp 8894 89
all 8895
imp 8896 89
+ 8031 1
= 8898 2806
imp 8899 89
all 8900
imp 8901 89
* 8031 584
s 8903
= 7 8904
imp 8905 89
all 8906
imp 8907 89
* 1 8904
+ 8909 5
= 591 8910
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 8908 8915
imp 8916 89
* 8031 127
s 8918
= 7 8919
imp 8920 89
all 8921
imp 8922 89
* 1 8919
+ 8924 5
= 267 8925
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 8923 8930
imp 8931 89
imp 8917 8932
imp 8902 8933
* 1 762
imp 771 8688
imp 5981 8936
all 8937
spec 8938 6 1826
spec 8934 8935 8939
= 8898 6
imp 8941 89
all 8942
imp 8943 89
imp 4355 8944
spec 175 6 1826
spec 8945 591 8946
mp 1165 8947 1826
mp 8897 8940 8948
= 737 795
imp 8950 89
all 8951
imp 8952 89
* 371 584
s 8954
= 7 8955
imp 8956 89
all 8957
imp 8958 89
* 1 8955
+ 8960 5
= 591 8961
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 8959 8966
imp 8967 89
= 1237 8904
imp 8969 89
all 8970
imp 8971 89
+ 8909 1235
= 591 8973
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 8972 8978
imp 8979 89
imp 8968 8980
imp 8953 8981
* 271 591
s 8983
= 1603 8984
imp 8985 89
all 8986
imp 8987 89
* 1 8984
+ 8989 1601
= 762 8990
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
imp 8988 8995
imp 8996 89
imp 771 8997
imp 2706 8998
all 8999
spec 9000 5 1826
spec 8982 1 9001
mp 1165 9002 1826
all 8938
imp 6021 805
all 9005
all 9006
= 737 2806
imp 9008 89
all 9009
imp 9010 89
imp 696 8968
imp 9011 9012
imp 9007 9013
s 2185
= 169 9015
imp 9016 89
all 9017
imp 9018 89
* 168 795
s 9020
= 7 9021
imp 9022 89
all 9023
imp 9024 89
* 1 9021
+ 9026 5
= 1234 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9025 9032
imp 9033 89
imp 9034 771
imp 9019 9035
all 9036
all 9037
imp 8688 771
imp 5981 9039
imp 9038 9040
all 9041
* 168 1234
s 9043
= 7 9044
imp 9045 89
all 9046
imp 9047 89
* 1 9044
+ 9049 5
= 1600 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 9048 9055
imp 9056 89
imp 9057 804
imp 583 9058
all 9059
all 9060
imp 600 804
imp 812 9062
imp 9061 9063
all 9064
all 9065
* 168 1600
s 9067
= 7 9068
imp 9069 89
all 9070
imp 9071 89
* 1 9068
+ 9073 5
= 2185 9074
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
imp 9072 9079
imp 9080 89
= 1234 593
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 590 9086
imp 9087 89
imp 9081 9088
imp 583 9089
all 9090
all 9091
= 762 715
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 713 9097
imp 9098 89
imp 9099 9034
imp 812 9100
imp 9092 9101
all 9102
all 9103
all 9104
* 168 2185
s 9106
= 7 9107
imp 9108 89
all 9109
imp 9110 89
* 1 9107
+ 9112 5
= 2410 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 9111 9118
imp 9119 89
imp 9120 600
imp 583 9121
all 9122
all 9123
imp 819 9057
imp 812 9125
imp 9124 9126
all 9127
all 9128
all 9129
all 9130
= 2514 797
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 794 9136
imp 9137 89
imp 9138 600
imp 583 9139
all 9140
all 9141
= 2185 593
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 590 9147
imp 9148 89
imp 819 9149
imp 812 9150
imp 9142 9151
all 9152
all 9153
all 9154
all 9155
all 9156
spec 828 267 1826
spec 9157 127 9158
spec 9131 112 9159
spec 9105 17 9160
spec 9066 1281 9161
spec 9042 5 9162
spec 9014 1 9163
mp 9004 9164 1826
mp 4761 9165 1826
mp 266 9166 1826
mp 8688 9003 9167
mp 8892 8949 9168
intro 9169
= 25 762
imp 9171 89
all 9172
imp 9173 89
imp 4643 89
imp 9175 4355
imp 121 9176
spec 210 5 1826
spec 9177 591 9178
spec 5207 591 5208
mp 4761 9180 1826
mp 9174 9179 9181
mp 8877 9182 1826
mp 1165 9170 9183
mp 1099 1826 9184
intro 9185
* 17 1234
s 9187
+ 9188 1
s 6
* 9190 127
s 9191
= 9189 9192
imp 9193 89
all 9194
imp 9195 89
* 1 9192
+ 9197 9187
= 267 9198
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
imp 9196 9203
imp 9204 89
subst 1509 5 591 1826 3616
* 6025 127
s 9207
= 1237 9208
imp 9209 89
all 9210
imp 9211 89
* 1 9208
+ 9213 1235
= 267 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 9212 9219
imp 9220 89
* 2710 112
s 9222
= 7 9223
imp 9224 89
all 9225
imp 9226 89
* 1 9223
+ 9228 5
= 127 9229
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 9227 9234
imp 9235 89
= 5552 9223
imp 9237 89
all 9238
imp 9239 89
+ 9228 591
= 127 9241
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
imp 9240 9246
imp 9247 89
+ 2710 1
* 2806 127
s 9250
= 9249 9251
imp 9252 89
all 9253
imp 9254 89
* 1 9251
+ 9256 762
= 267 9257
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 9255 9262
imp 9263 89
= 7 9251
imp 9265 89
all 9266
imp 9267 89
+ 9256 5
= 267 9269
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
imp 9268 9274
imp 9275 89
= 591 1
imp 9276 9277
imp 9264 9278
* 2892 267
s 9280
= 169 9281
imp 9282 89
all 9283
imp 9284 89
* 1 9281
+ 9286 17
= 584 9287
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
imp 9285 9292
imp 9293 89
= 7 9281
imp 9295 89
all 9296
imp 9297 89
+ 9286 5
= 584 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9298 9304
imp 9305 89
imp 9306 104
imp 9294 9307
all 9308
= 169 8955
imp 9310 89
all 9311
imp 9312 89
+ 8960 17
= 591 9314
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 9313 9319
imp 9320 89
imp 8968 104
imp 9321 9322
all 9323
all 9324
= 762 534
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
imp 532 9330
imp 9331 89
= 762 689
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
imp 688 9337
imp 9338 89
imp 9339 104
imp 9332 9340
all 9341
all 9342
all 9343
spec 702 112 1826
spec 9344 17 9345
spec 9325 591 9346
spec 9309 584 9347
spec 9279 1 9348
* 2710 267
s 9350
= 5552 9351
imp 9352 89
all 9353
imp 9354 89
* 1 9351
+ 9356 591
= 584 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9355 9362
imp 9363 89
= 9249 2710
imp 9365 89
all 9366
imp 9367 89
+ 2806 1
= 9369 2806
imp 9370 89
all 9371
imp 9372 89
* 2806 584
s 9374
= 7 9375
imp 9376 89
all 9377
imp 9378 89
* 1 9375
+ 9380 5
= 591 9381
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 9379 9386
imp 9387 89
imp 9388 9276
imp 9373 9389
spec 8938 591 1826
spec 9390 584 9391
spec 92 1281 1826
mp 9368 9392 9393
mp 9364 9394 1826
mp 9248 9349 9395
= 169 497
imp 9397 89
all 9398
imp 9399 89
* 1 497
+ 9401 17
= 267 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 9400 9407
imp 9408 89
subst 9409 5 591 1826 1826
mp 9236 9396 9410
subst 9221 584 1 9411 1826
subst 9205 591 5 9206 9412
mp 1099 1826 9413
intro 9414
mp 8877 9186 9415
intro 9416
dne 9417
intro 9418
intro 9419
gen 9420
gen 9421
mp 7670 1826 9422
mp 8663 9423 1826
intro 9424
mp 8666 8875 9425
intro 9426
mp 8669 8832 9427
intro 9428
mp 8830 8831 9429
intro 9430
intro 9431
mp 8692 1826 1826
intro 9433
intro 9434
mp 8694 1826 9435
intro 9436
dne 9437
mp 8692 9432 9438
intro 9439
mp 8663 1826 1826
intro 9441
intro 9442
mp 8694 1826 9443
intro 9444
dne 9445
mp 8663 9440 9446
intro 9447
mp 8695 9448 1826
mp 8796 1826 9449
intro 9450
gen 9451
mp 8697 1826 9452
intro 9453
dne 9454
mp 8766 1826 9455
intro 9456
gen 9457
mp 8700 8739 9458
intro 9459
dne 9460
intro 9461
mp 751 1826 1826
intro 9463
intro 9464
mp 850 1826 9465
intro 9466
dne 9467
mp 751 9462 9468
intro 9469
mp 848 1826 1826
intro 9471
intro 9472
mp 850 1826 9473
intro 9474
dne 9475
mp 848 9470 9476
intro 9477
mp 851 1826 1826
intro 9479
intro 9480
mp 853 1826 9481
intro 9482
dne 9483
mp 851 9478 9484
intro 9485
mp 853 1826 8325
intro 9487
dne 9488
mp 247 9486 9489
intro 9490
mp 854 9491 1826
mp 8675 1826 9492
intro 9493
gen 9494
mp 856 1826 9495
intro 9496
dne 9497
mp 8648 1826 9498
intro 9499
gen 9500
mp 859 1826 9501
intro 9502
dne 9503
intro 9504
gen 9505
gen 9506
gen 9507
mp 903 8621 9508
intro 9509
* 371 591
s 9511
= 7 9512
imp 9513 89
all 9514
imp 9515 89
* 1 9512
+ 9517 5
= 762 9518
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 9516 9523
imp 9524 89
imp 9525 89
all 9526
imp 804 89
all 9528
imp 9529 89
= 1234 259
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
imp 257 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
all 9540
spec 408 584 1826
spec 9541 267 9542
spec 9530 5 9543
= 169 9512
imp 9545 89
all 9546
imp 9547 89
+ 9517 17
= 762 9549
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
imp 9548 9554
imp 9555 89
* 633 762
s 9557
= 7 9558
imp 9559 89
all 9560
imp 9561 89
* 1 9558
+ 9563 5
= 795 9564
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 9562 9569
imp 9570 89
* 633 584
s 9572
= 169 9573
imp 9574 89
all 9575
imp 9576 89
* 1 9573
+ 9578 17
= 591 9579
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
imp 9577 9584
imp 9585 89
= 7 9573
imp 9587 89
all 9588
imp 9589 89
+ 9578 5
= 591 9591
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
imp 9590 9596
imp 9597 89
imp 9598 104
imp 9586 9599
* 635 591
s 9601
= 169 9602
imp 9603 89
all 9604
imp 9605 89
* 1 9602
+ 9607 17
= 762 9608
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
imp 9606 9613
imp 9614 89
= 7 9602
imp 9616 89
all 9617
imp 9618 89
+ 9607 5
= 762 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9619 9625
imp 9626 89
imp 9627 104
imp 9615 9628
all 9629
* 371 762
s 9631
= 169 9632
imp 9633 89
all 9634
imp 9635 89
* 1 9632
+ 9637 17
= 795 9638
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
imp 9636 9643
imp 9644 89
= 7 9632
imp 9646 89
all 9647
imp 9648 89
+ 9637 5
= 795 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9649 9655
imp 9656 89
imp 9657 104
imp 9645 9658
all 9659
all 9660
= 1234 534
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 532 9666
imp 9667 89
= 1234 689
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
imp 688 9673
imp 9674 89
imp 9675 104
imp 9668 9676
all 9677
all 9678
all 9679
spec 702 267 1826
spec 9680 127 9681
spec 9661 17 9682
spec 9630 1 9683
spec 9600 5 9684
= 737 127
imp 9686 89
all 9687
imp 9688 89
= 634 267
imp 9690 89
all 9691
imp 9692 89
imp 9571 9598
imp 9693 9694
imp 755 9035
all 9696
spec 9697 17 1826
spec 9695 1 9698
mp 9689 9699 1826
mp 9525 9700 1826
mp 8030 9685 9701
mp 8213 9702 1826
subst 9571 1 5 9703 1826
mp 9556 1826 9704
intro 9705
gen 9706
mp 9527 9544 9707
intro 9708
dne 9709
intro 9710
intro 9711
intro 9712
gen 9713
gen 9714
gen 9715
gen 9716
gen 9717
gen 9718
gen 9719
mp 829 9510 9720
intro 9721
imp 436 356
imp 317 9723
all 9724
+ 267 17
+ 9726 1
= 9727 5
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
imp 9725 9732
imp 9733 89
imp 9734 89
imp 317 9735
imp 9736 89
imp 9737 89
all 9738
+ 584 112
+ 9740 1
= 9741 5
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
imp 359 9746
imp 9747 89
imp 9748 89
imp 317 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
spec 369 113 1826
spec 9754 5 9755
imp 804 266
imp 996 9757
all 9758
all 9759
imp 9760 89
imp 1066 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
imp 771 722
imp 755 9770
all 9771
all 9772
imp 9773 89
all 9774
imp 3221 356
imp 317 9776
all 9777
= 1592 5
imp 9779 89
all 9780
imp 9781 89
imp 804 722
imp 996 9783
all 9784
all 9785
imp 9786 89
all 9787
imp 9788 89
imp 9782 9789
imp 9778 9790
imp 317 9791
imp 9034 722
imp 583 9793
all 9794
all 9795
imp 9796 89
all 9797
imp 9798 89
imp 3317 9799
imp 359 9800
imp 317 9801
all 9802
= 1600 593
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 590 9808
imp 9809 89
imp 9810 722
imp 583 9811
all 9812
all 9813
imp 9814 89
all 9815
imp 9816 89
imp 8080 9817
imp 359 9818
imp 317 9819
all 9820
all 9821
spec 735 127 1826
spec 9822 112 9823
spec 9803 17 9824
spec 9792 1 9825
mp 317 9826 1826
mp 9725 9827 1826
= 1329 9726
imp 9829 89
all 9830
imp 9831 89
= 1592 9740
imp 9833 89
all 9834
imp 9835 89
imp 9745 9782
imp 9836 9837
imp 108 3317
imp 3281 9839
all 9840
spec 125 127 1826
spec 9841 7335 9842
spec 9838 1 9843
= 7335 7335
spec 9830 5 1826
refl 7335
law 9847
mp 9845 9846 9848
intro 9849
mp 9832 9844 9850
mp 9731 9851 1826
mp 2317 9828 9852
= 1932 1170
imp 9854 89
all 9855
imp 9856 89
+ 1175 267
= 17 9858
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 9857 9863
imp 9864 89
imp 9034 266
imp 1165 9866
all 9867
all 9868
imp 9869 89
imp 9865 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
s 5235
= 634 9879
imp 9880 89
all 9881
imp 9882 89
* 1 9879
+ 9884 127
= 5 9885
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
imp 9883 9890
imp 9891 89
= 127 8681
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
imp 8679 9897
imp 9898 89
= 112 8681
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
imp 8679 9904
imp 9905 89
imp 9899 9906
imp 996 9907
all 9908
all 9909
imp 9910 89
imp 9892 9911
imp 9912 89
imp 9913 89
all 9914
imp 3221 488
imp 317 9916
all 9917
= 8 584
imp 9919 89
all 9920
imp 9921 89
imp 9922 569
imp 317 9923
all 9924
* 861 127
s 9926
= 169 9927
imp 9928 89
all 9929
imp 9930 89
* 1 9927
+ 9932 17
= 5 9933
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 9931 9938
imp 9939 89
= 267 593
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 590 9945
imp 9946 89
imp 9947 607
imp 1165 9948
all 9949
all 9950
imp 9951 89
imp 9940 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 352 9957
imp 9925 9958
imp 565 9959
imp 352 440
imp 317 9961
all 9962
= 5 8206
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 8205 9968
imp 9969 89
= 584 764
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 761 9975
imp 9976 89
= 112 764
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
imp 761 9982
imp 9983 89
imp 9977 9984
imp 583 9985
all 9986
all 9987
imp 9988 89
imp 9970 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 436 9994
imp 9963 9995
imp 432 9996
all 9997
spec 623 1 1826
spec 622 5 9999
spec 9998 112 10000
spec 9960 17 10001
mp 313 10002 1826
mp 9918 10003 1826
= 9741 17
imp 10005 89
all 10006
imp 10007 89
= 113 9740
imp 10009 89
all 10010
imp 10011 89
+ 591 127
= 128 10013
imp 10014 89
all 10015
imp 10016 89
+ 10013 1
= 10018 5
imp 10019 89
all 10020
imp 10021 89
imp 10022 707
imp 10017 10023
imp 108 2317
imp 3490 10025
all 10026
spec 125 17 1826
spec 10027 9726 10028
spec 10024 5 10029
+ 17 267
= 10031 9726
spec 10010 267 1826
spec 7287 267 7288
mp 10032 10033 10034
intro 10035
mp 10012 10030 10036
mp 10008 10037 1826
mp 117 10004 10038
= 5538 1283
imp 10040 89
all 10041
imp 10042 89
+ 1288 584
= 17 10044
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
imp 10043 10049
imp 10050 89
imp 9057 266
imp 1277 10052
all 10053
all 10054
imp 10055 89
imp 10051 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
spec 10062 1 1826
imp 804 9906
imp 996 10066
all 10067
all 10068
imp 10069 89
imp 9892 10070
imp 10071 89
spec 9873 17 1826
mp 9892 1826 1826
= 267 8961
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 8959 10079
imp 10080 89
= 127 8961
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 8959 10086
imp 10087 89
imp 10081 10088
imp 8076 10089
= 267 764
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 761 10095
imp 10096 89
imp 9977 10097
imp 1277 10098
all 10099
spec 10100 5 1826
spec 10090 1 10101
mp 996 10102 1826
* 371 795
s 10104
= 7 10105
imp 10106 89
all 10107
imp 10108 89
* 1 10105
+ 10110 5
= 1234 10111
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 10109 10116
imp 10117 89
imp 10118 10081
imp 8076 10119
imp 9057 9977
imp 1277 10121
all 10122
spec 10123 5 1826
spec 10120 1 10124
mp 996 10125 1826
mp 804 10126 1826
mp 9899 10103 10127
intro 10128
intro 10129
gen 10130
gen 10131
mp 10069 10074 10132
intro 10133
mp 10072 10073 10134
intro 10135
mp 9875 10065 10136
intro 10137
intro 10138
mp 9910 1826 1826
intro 10140
intro 10141
mp 9912 1826 10142
intro 10143
dne 10144
mp 9910 10139 10145
intro 10146
intro 10074
intro 10148
mp 9912 1826 10149
intro 10150
dne 10151
mp 9892 10147 10152
intro 10153
mp 9913 10154 1826
mp 10064 1826 10155
intro 10156
gen 10157
mp 9915 10039 10158
intro 10159
dne 10160
mp 9878 1826 10161
intro 10162
gen 10163
mp 9775 9853 10164
intro 10165
dne 10166
intro 10167
mp 9731 1826 1826
intro 10169
intro 10170
mp 9733 1826 10171
intro 10172
dne 10173
mp 9731 10168 10174
intro 10175
mp 9725 1826 1826
intro 10177
intro 10178
mp 9733 1826 10179
intro 10180
dne 10181
mp 9725 10176 10182
intro 10183
mp 9734 1826 1826
intro 10185
intro 10186
mp 9736 1826 10187
intro 10188
dne 10189
mp 9734 10184 10190
intro 10191
mp 317 1826 1826
intro 10193
intro 10194
mp 9736 1826 10195
intro 10196
dne 10197
mp 317 10192 10198
intro 10199
mp 9737 10200 1826
mp 9769 1826 10201
intro 10202
gen 10203
mp 9739 9756 10204
intro 10205
dne 10206
gen 10207
gen 10208
gen 10209
gen 10210
mp 788 9722 10211
intro 10212
= 169 127
imp 10214 89
all 10215
imp 10216 89
imp 771 9906
imp 10217 10218
all 10219
all 10220
imp 10221 89
all 10222
imp 10223 89
imp 352 10224
all 10225
= 25 17
imp 10227 89
all 10228
imp 10229 89
spec 10225 5 1826
spec 92 5 1826
mp 10230 10231 10232
intro 10233
= 169 633
imp 10235 89
all 10236
imp 10237 89
imp 10238 10218
all 10239
all 10240
imp 10241 89
all 10242
imp 10243 89
imp 495 10244
imp 10225 10245
all 10246
= 2 17
imp 10248 89
all 10249
imp 10250 89
imp 251 723
all 10252
all 10253
imp 10254 89
all 10255
imp 10256 89
imp 10251 10257
ind 10225
= 0 259
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
imp 257 10264
imp 10265 89
imp 8688 10266
imp 251 10267
all 10268
all 10269
spec 10255 0 1826
= 169 17
imp 10272 89
all 10273
imp 10274 89
spec 181 5 1826
= 737 0
imp 10277 89
all 10278
imp 10279 89
imp 97 4355
imp 10280 10281
spec 8093 0 8094
spec 10282 5 10283
mp 251 10284 1826
spec 97 5 1826
mp 10251 10285 10286
mp 10275 10276 10287
intro 10288
dne 10289
intro 10290
intro 10291
gen 10292
gen 10293
mp 10270 10271 10294
intro 10295
intro 10296
mp 10258 10259 10297
mp 352 1826 1826
= 169 635
imp 10300 89
all 10301
imp 10302 89
imp 804 607
imp 10303 10304
all 10305
all 10306
imp 10307 89
all 10308
imp 10309 89
imp 8968 89
all 10311
imp 771 89
all 10313
imp 10314 89
= 795 259
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
imp 257 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
all 10325
spec 408 267 1826
spec 10326 127 10327
spec 10315 5 10328
imp 9034 9984
imp 865 10330
all 10331
all 10332
imp 10333 89
all 10334
imp 10335 89
* 633 267
s 10337
= 169 10338
imp 10339 89
all 10340
imp 10341 89
* 1 10338
+ 10343 17
= 5 10344
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
imp 10342 10349
imp 10350 89
imp 10097 9984
imp 755 10352
all 10353
all 10354
imp 10355 89
imp 10351 10356
imp 10357 89
imp 10358 89
all 10359
= 304 267
imp 10361 89
all 10362
imp 10363 89
imp 3221 1877
imp 317 10365
all 10366
* 635 584
s 10368
= 169 10369
imp 10370 89
all 10371
imp 10372 89
* 1 10369
+ 10374 17
= 5 10375
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
imp 10373 10380
imp 10381 89
= 584 797
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 794 10387
imp 10388 89
= 112 797
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 794 10394
imp 10395 89
imp 10389 10396
imp 996 10397
all 10398
all 10399
imp 10400 89
imp 10382 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 3221 10406
imp 10367 10407
imp 10364 10408
= 304 584
imp 10410 89
all 10411
imp 10412 89
imp 352 2625
imp 317 10414
all 10415
= 5 9549
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 9548 10421
imp 10422 89
= 591 9027
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 9025 10428
imp 10429 89
= 112 9027
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 9025 10435
imp 10436 89
imp 10430 10437
imp 583 10438
all 10439
all 10440
imp 10441 89
imp 10423 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 9922 10447
imp 10416 10448
imp 10413 10449
all 10450
= 762 593
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 590 10456
imp 10457 89
imp 10458 607
imp 583 10459
all 10460
all 10461
imp 10462 89
imp 579 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 352 10468
imp 572 10469
imp 565 10470
all 10471
all 10472
spec 623 5 1826
spec 10473 112 10474
spec 10451 17 10475
spec 10409 1 10476
mp 432 10477 1826
= 8 591
imp 10479 89
all 10480
imp 10481 89
imp 10482 1877
imp 317 10483
spec 10484 1 1826
mp 317 10485 1826
= 128 584
imp 10487 89
all 10488
imp 10489 89
= 25 267
imp 10491 89
all 10492
imp 10493 89
imp 2317 108
imp 10494 10495
spec 125 1 1826
spec 124 112 10497
spec 10496 267 10498
mp 436 10499 1826
mp 10490 10500 1826
mp 9922 10486 10501
intro 10502
intro 10503
gen 10504
mp 443 10478 10505
= 2179 127
imp 10507 89
all 10508
imp 10509 89
imp 8080 108
imp 9174 10511
spec 124 584 10497
spec 10512 112 10513
* 633 591
s 10515
= 7 10516
imp 10517 89
all 10518
imp 10519 89
* 1 10516
+ 10521 5
= 762 10522
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
imp 10520 10527
imp 10528 89
= 8 762
imp 10530 89
all 10531
imp 10532 89
imp 10529 10533
= 8 795
imp 10535 89
all 10536
imp 10537 89
imp 804 10538
all 10539
= 8 1234
imp 10541 89
all 10542
imp 10543 89
imp 9537 10544
all 10545
all 10546
spec 628 584 1826
spec 10547 267 10548
spec 10540 17 10549
spec 10534 1 10550
mp 8968 10551 1826
mp 10482 10514 10552
mp 10510 10553 1826
mp 436 10506 10554
imp 9057 10396
imp 4823 10556
all 10557
all 10558
imp 10559 89
all 10560
imp 10561 89
spec 10560 1 1826
= 5 267
imp 10564 89
= 737 591
imp 10566 89
all 10567
imp 10568 89
= 584 9650
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
imp 9649 10574
imp 10575 89
= 127 9650
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
imp 9649 10581
imp 10582 89
imp 10576 10583
imp 10569 10584
= 267 9027
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
imp 9025 10590
imp 10591 89
imp 10430 10592
imp 1165 10593
all 10594
spec 10595 5 1826
spec 10585 1 10596
mp 755 10597 1826
* 371 1234
s 10599
= 7 10600
imp 10601 89
all 10602
imp 10603 89
* 1 10600
+ 10605 5
= 1600 10606
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
imp 10604 10611
imp 10612 89
imp 10613 10576
imp 10569 10614
imp 9081 10430
imp 1165 10616
all 10617
spec 10618 5 1826
spec 10615 1 10619
mp 755 10620 1826
mp 9034 10621 1826
mp 10097 10598 10622
intro 10623
= 25 584
imp 10625 89
all 10626
imp 10627 89
spec 9177 267 9178
spec 5207 267 5208
mp 865 10630 1826
mp 10628 10629 10631
mp 10565 10632 1826
mp 755 10624 10633
mp 9984 1826 10634
intro 10635
* 6 762
s 10637
= 169 10638
imp 10639 89
all 10640
imp 10641 89
* 1 10638
+ 10643 17
= 127 10644
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
imp 10642 10649
imp 10650 89
subst 1509 5 267 1826 3616
* 861 795
s 10653
= 7 10654
imp 10655 89
all 10656
imp 10657 89
* 1 10654
+ 10659 5
= 1234 10660
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
imp 10658 10665
imp 10666 89
* 1281 762
s 10668
= 7 10669
imp 10670 89
all 10671
imp 10672 89
* 1 10669
+ 10674 5
= 127 10675
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
imp 10673 10680
imp 10681 89
= 634 10654
imp 10683 89
all 10684
imp 10685 89
+ 10659 127
= 1234 10687
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
imp 10686 10692
imp 10693 89
* 1281 1234
s 10695
= 1932 10696
imp 10697 89
all 10698
imp 10699 89
* 1 10696
+ 10701 267
= 1600 10702
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 10700 10707
imp 10708 89
= 7 10696
imp 10710 89
all 10711
imp 10712 89
+ 10701 5
= 1600 10714
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 10713 10719
imp 10720 89
imp 10721 3222
imp 10709 10722
* 2710 1600
s 10724
= 169 10725
imp 10726 89
all 10727
imp 10728 89
* 1 10725
+ 10730 17
= 2185 10731
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
imp 10729 10736
imp 10737 89
= 7 10725
imp 10739 89
all 10740
imp 10741 89
+ 10730 5
= 2185 10743
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
imp 10742 10748
imp 10749 89
imp 10750 104
imp 10738 10751
all 10752
* 371 2185
s 10754
= 169 10755
imp 10756 89
all 10757
imp 10758 89
* 1 10755
+ 10760 17
= 2410 10761
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 10759 10766
imp 10767 89
= 7 10755
imp 10769 89
all 10770
imp 10771 89
+ 10760 5
= 2410 10773
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
imp 10772 10778
imp 10779 89
imp 10780 104
imp 10768 10781
all 10782
all 10783
= 2514 534
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
imp 532 10789
imp 10790 89
= 2514 689
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 688 10796
imp 10797 89
imp 10798 104
imp 10791 10799
all 10800
all 10801
all 10802
spec 702 795 1826
spec 10803 762 10804
spec 10784 267 10805
spec 10753 112 10806
spec 10723 1 10807
mp 10694 10808 1826
mp 10667 10809 1826
subst 10682 112 1 10810 1826
intro 10811
* 6 1234
s 10813
= 169 10814
imp 10815 89
all 10816
imp 10817 89
* 1 10814
+ 10819 17
= 1600 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10818 10825
imp 10826 89
refl 267
law 10828
subst 2626 267 5 10652 10829
subst 10827 5 267 10830 1826
mp 10667 10812 10831
subst 10651 267 5 10652 10832
mp 9984 1826 10833
intro 10834
mp 10565 10636 10835
intro 10836
dne 10837
intro 10838
intro 10839
gen 10840
gen 10841
mp 10333 10563 10842
intro 10843
intro 10844
mp 10355 1826 1826
intro 10846
intro 10847
mp 10357 1826 10848
intro 10849
dne 10850
mp 10355 10845 10851
intro 10852
mp 10351 1826 1826
intro 10854
intro 10855
mp 10357 1826 10856
intro 10857
dne 10858
mp 10351 10853 10859
intro 10860
mp 10358 10861 1826
mp 10562 1826 10862
intro 10863
gen 10864
mp 10360 10555 10865
intro 10866
dne 10867
mp 10336 1826 10868
intro 10869
gen 10870
mp 10312 10329 10871
intro 10872
dne 10873
mp 10310 1826 10874
intro 10875
gen 10876
mp 10223 10299 10877
intro 10878
dne 10879
intro 10880
= 25 168
imp 10882 89
all 10883
imp 10884 89
imp 186 108
imp 10885 10886
spec 124 193 10497
spec 10887 17 10888
spec 102 1 1826
mp 102 10889 10890
mp 495 10891 1826
mp 352 10881 10892
intro 10893
intro 10894
gen 10895
mp 10247 10298 10896
mp 10226 10234 10897
intro 10898
intro 10899
intro 10900
gen 10901
gen 10902
gen 10903
gen 10904
mp 736 10213 10905
intro 10906
+ 542 5
= 10908 267
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 688 10913
imp 10914 89
+ 542 17
= 10916 267
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
imp 532 10921
imp 10922 89
= 737 10338
imp 10924 89
all 10925
imp 10926 89
* 10338 1
+ 10928 112
= 10929 584
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10927 10934
imp 10935 89
= 7 10338
imp 10937 89
all 10938
imp 10939 89
+ 10928 5
= 10941 584
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 10940 10946
imp 10947 89
imp 10948 4643
imp 10936 10949
* 10369 1
+ 10951 17
= 10952 591
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
imp 10373 10957
imp 10958 89
= 7 10369
imp 10960 89
all 10961
imp 10962 89
+ 10951 5
= 10964 591
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10963 10969
imp 10970 89
imp 10971 104
imp 10959 10972
all 10973
= 659 762
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 658 10979
imp 10980 89
= 377 762
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
imp 375 10986
imp 10987 89
imp 10988 104
imp 10981 10989
all 10990
all 10991
spec 678 127 1826
spec 10992 252 10993
spec 10974 5 10994
spec 10950 1 10995
+ 10343 5
= 584 10997
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 10940 11002
imp 11003 89
imp 11004 10948
* 586 1
+ 11006 5
= 11007 591
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
imp 590 11012
imp 11013 89
imp 600 11014
all 11015
= 762 259
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
imp 257 11021
imp 11022 89
= 391 762
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
imp 257 11028
imp 11029 89
imp 11023 11030
all 11031
all 11032
spec 683 127 1826
spec 11033 112 11034
spec 11016 17 11035
spec 11005 5 11036
mp 541 11037 1826
mp 10923 10996 11038
spec 11005 1 11036
mp 696 11040 1826
mp 10915 11039 11041
intro 11042
intro 11043
gen 11044
gen 11045
gen 11046
gen 11047
gen 11048
mp 703 10907 11049
intro 11050
mp 257 1826 1826
intro 11052
intro 11053
mp 265 1826 11054
intro 11055
dne 11056
mp 257 1826 11057
mp 263 1826 1826
intro 11059
intro 11060
mp 265 1826 11061
intro 11062
dne 11063
spec 10918 1 1826
* 500 5
+ 11066 17
= 11067 1
refl 127
law 11069
subst 1878 127 259 1826 11070
= 11067 42
= 542 533
spec 66 253 1826
spec 11073 1 11074
refl 391
law 11076
subst 11072 390 258 11075 11077
subst 11068 259 127 11071 11078
mp 392 11065 11079
intro 11080
mp 10920 1826 11081
intro 11082
gen 11083
mp 262 11064 11084
intro 11085
dne 11086
mp 395 11058 11087
intro 11088
intro 11089
gen 11090
gen 11091
gen 11092
gen 11093
mp 684 11051 11094
intro 11095
imp 645 89
all 11097
+ 640 17
= 641 11099
= 5487 7286
imp 11101 2793
= 7265 13
imp 11103 2878
all 11104
spec 46 112 1826
spec 11105 17 11106
spec 11102 640 11107
+ 7889 127
= 11109 1
= 584 1
* 635 1
+ 11112 112
+ 7889 112
= 11113 11114
imp 352 4643
imp 121 11116
spec 214 5 1826
spec 11117 1 11118
= 737 635
imp 11120 89
all 11121
imp 11122 89
= 634 861
imp 11124 89
all 11125
imp 11126 89
+ 1016 112
= 11128 584
+ 11112 127
= 11130 584
imp 11131 204
imp 11129 11132
imp 11127 11133
= 1932 1281
imp 11135 89
all 11136
imp 11137 89
+ 1169 127
= 11139 591
* 861 1
+ 11141 267
= 11142 591
imp 11143 204
imp 11140 11144
imp 11138 11145
all 11146
= 5538 2710
imp 11148 89
all 11149
imp 11150 89
+ 1282 267
= 11152 762
* 1281 1
+ 11154 17
= 11155 762
imp 11156 204
imp 11153 11157
imp 11151 11158
all 11159
all 11160
= 634 2806
imp 11162 89
all 11163
imp 11164 89
+ 2711 112
= 11166 795
* 2710 1
+ 11168 17
= 11169 795
imp 11170 204
imp 11167 11171
imp 11165 11172
all 11173
all 11174
all 11175
= 641 1234
= 644 1234
imp 11178 204
imp 11177 11179
imp 639 11180
all 11181
all 11182
all 11183
all 11184
spec 653 267 1826
spec 11185 127 11186
spec 11176 17 11187
spec 11161 112 11188
spec 11147 1 11189
spec 11134 5 11190
mp 11123 11191 1826
mp 645 11192 1826
mp 642 11193 1826
mp 108 11119 11194
= 1932 861
imp 11196 89
all 11197
imp 11198 89
= 11109 584
= 11113 584
imp 11201 352
imp 11200 11202
imp 11199 11203
= 5538 1281
imp 11205 89
all 11206
imp 11207 89
+ 1169 267
= 11209 591
+ 11141 127
= 11211 591
imp 11212 204
imp 11210 11213
imp 11208 11214
all 11215
= 5552 2710
imp 11217 89
all 11218
imp 11219 89
+ 1282 584
= 11221 762
imp 11222 11157
imp 11220 11223
all 11224
all 11225
spec 11176 112 11187
spec 11226 17 11227
spec 11216 5 11228
spec 11204 1 11229
mp 639 11230 1826
mp 642 11231 1826
mp 645 11232 1826
mp 204 11195 11233
subst 1509 5 1 11234 3616
subst 1931 1 5 11235 2034
refl 11099
law 11237
subst 11115 5 1 11236 11238
= 1 11128
refl 644
law 11241
subst 11240 644 267 1826 11242
subst 11111 644 11099 11239 11243
subst 11110 267 11099 11244 1826
mp 11100 11108 11245
mp 2677 1826 11246
intro 11247
gen 11248
mp 11098 1826 11249
intro 11250
dne 11251
mp 37 1826 11252
intro 11253
gen 11254
mp 662 1826 11255
intro 11256
dne 11257
intro 11258
mp 670 1826 1826
intro 11260
intro 11261
mp 672 1826 11262
intro 11263
dne 11264
mp 670 11259 11265
intro 11266
mp 375 1826 1826
intro 11268
intro 11269
mp 672 1826 11270
intro 11271
dne 11272
mp 375 11267 11273
intro 11274
mp 673 11275 1826
intro 11276
mp 663 1826 1826
intro 11278
intro 11279
mp 665 1826 11280
intro 11281
dne 11282
mp 663 11277 11283
intro 11284
mp 658 1826 1826
intro 11286
intro 11287
mp 665 1826 11288
intro 11289
dne 11290
mp 658 11285 11291
intro 11292
mp 666 11293 1826
intro 11294
intro 11295
gen 11296
gen 11297
gen 11298
gen 11299
mp 679 11096 11300
intro 11301
s 11109
+ 11303 1
= 11304 11109
imp 11305 89
all 11306
imp 11307 89
spec 181 641 1826
+ 11128 1
= 11310 11109
imp 11311 89
all 11312
imp 11313 89
= 11304 11128
imp 11315 89
all 11316
imp 11317 89
+ 8251 267
s 11319
+ 11320 1
+ 5543 127
= 11321 11322
imp 11323 89
all 11324
imp 11325 89
+ 11322 1
= 11327 5
imp 11328 89
all 11329
imp 11330 89
= 11321 5
imp 11332 89
all 11333
imp 11334 89
imp 11331 11335
imp 11326 11336
* 1281 127
+ 11338 584
s 11339
+ 11340 1
= 11341 17
imp 11342 89
all 11343
imp 11344 89
= 11341 5
imp 11346 89
all 11347
imp 11348 89
imp 108 11349
imp 11345 11350
all 11351
s 641
spec 125 11353 1826
spec 11352 644 11354
spec 11337 641 11355
+ 7889 635
+ 11357 1
= 11358 11128
imp 11359 89
all 11360
imp 11361 89
= 11304 11357
imp 11363 89
all 11364
imp 11365 89
+ 8251 861
= 11321 11367
imp 11368 89
all 11369
imp 11370 89
+ 11367 1
= 11372 5
imp 11373 89
all 11374
imp 11375 89
imp 11376 11335
imp 11371 11377
+ 640 633
spec 11352 11379 11354
spec 11378 644 11380
+ 7889 633
+ 11382 1
= 11383 11357
imp 11384 89
all 11385
imp 11386 89
= 11304 11382
imp 11388 89
all 11389
imp 11390 89
+ 8251 635
= 11321 11392
imp 11393 89
all 11394
imp 11395 89
+ 11392 1
= 11397 5
imp 11398 89
all 11399
imp 11400 89
imp 11401 11335
imp 11396 11402
+ 640 371
spec 11352 11404 11354
spec 11403 11379 11405
= 11353 11404
= 11303 1
imp 11408 11335
spec 110 11353 1826
spec 11409 11404 11410
= 1 11382
addS 640 112
law 11413
refl 11404
law 11415
subst 11412 11404 11353 11414 11416
mp 11407 11411 11417
mp 11391 11406 11418
+ 7889 1
= 11420 7889
imp 11421 89
all 11422
imp 11423 89
+ 8251 1
= 11425 8251
imp 11426 89
all 11427
imp 11428 89
= 1932 5
imp 11430 89
all 11431
imp 11432 89
+ 8251 5
= 11397 11434
imp 11435 89
all 11436
imp 11437 89
imp 11433 11438
imp 11429 11439
+ 11338 1
= 11441 11338
imp 11442 89
all 11443
imp 11444 89
+ 11338 17
+ 11446 1
+ 11338 5
= 11447 11448
imp 11449 89
all 11450
imp 11451 89
imp 108 11452
imp 11445 11453
all 11454
+ 9350 1
= 11456 112
imp 11457 89
all 11458
imp 11459 89
+ 9350 17
+ 11461 1
= 11462 135
imp 11463 89
all 11464
imp 11465 89
imp 108 11466
imp 11460 11467
all 11468
all 11469
spec 144 640 1826
spec 11470 640 11471
spec 11455 371 11472
spec 11440 633 11473
spec 92 640 1826
mp 11424 11474 11475
mp 639 11476 1826
mp 11387 11419 11477
mp 11366 11381 11478
+ 1016 1
= 11480 11128
imp 11481 89
all 11482
imp 11483 89
= 11358 1016
imp 11485 89
all 11486
imp 11487 89
= 11372 5543
imp 11489 89
all 11490
imp 11491 89
= 5544 5
imp 11493 89
all 11494
imp 11495 89
imp 11496 11376
imp 11492 11497
+ 11338 1281
+ 11499 1
= 11500 17
imp 11501 89
all 11502
imp 11503 89
= 11500 5
imp 11505 89
all 11506
imp 11507 89
imp 108 11508
imp 11504 11509
all 11510
spec 125 11379 1826
spec 11511 643 11512
spec 11498 644 11513
* 635 168
+ 11515 1
= 11516 1016
imp 11517 89
all 11518
imp 11519 89
= 11358 11515
imp 11521 89
all 11522
imp 11523 89
* 861 371
= 11372 11525
imp 11526 89
all 11527
imp 11528 89
+ 11525 1
= 11530 5
imp 11531 89
all 11532
imp 11533 89
imp 11534 11376
imp 11529 11535
* 633 6
spec 11511 11537 11512
spec 11536 643 11538
= 11379 11537
= 11357 1
imp 11541 11376
spec 110 11379 1826
spec 11542 11537 11543
= 1 11515
mulS 633 5
law 11546
refl 11537
law 11548
subst 11545 11537 11379 11547 11549
mp 11540 11544 11550
mp 11524 11539 11551
= 11530 1169
imp 11553 89
all 11554
imp 11555 89
imp 4355 11556
imp 8250 11557
= 5552 1281
imp 11559 89
all 11560
imp 11561 89
= 5558 1282
imp 11563 89
all 11564
imp 11565 89
imp 108 11566
imp 11562 11567
all 11568
= 9249 112
imp 11570 89
all 11571
imp 11572 89
* 2710 17
+ 11574 1
= 11575 148
imp 11576 89
all 11577
imp 11578 89
imp 108 11579
imp 11573 11580
all 11581
all 11582
spec 157 633 1826
spec 11583 633 11584
spec 11569 6 11585
spec 11558 1 11586
mp 8246 11587 8284
mp 186 11588 1826
mp 11520 11552 11589
mp 11488 11514 11590
= 644 644
spec 11482 17 1826
mp 11592 11593 11242
intro 11594
mp 11484 11591 11595
mp 11362 11479 11596
mp 11318 11356 11597
= 644 641
= 11128 1
imp 11600 11331
spec 110 644 1826
spec 11601 641 11602
= 1 11109
refl 641
law 11605
subst 11604 641 267 1826 11606
subst 11600 267 641 11607 1826
mp 11599 11603 11608
mp 11314 11598 11609
mp 11308 11309 11610
intro 11611
imp 204 89
spec 631 1 1826
spec 630 5 11614
mp 11613 11615 1826
mp 186 11612 11616
intro 11617
dne 11618
intro 11619
intro 11620
intro 11621
gen 11622
gen 11623
gen 11624
gen 11625
gen 11626
gen 11627
mp 654 11302 11628
intro 11629
imp 1931 89
spec 210 1 1826
spec 209 5 11632
imp 360 352
spec 206 5 1826
spec 11634 1 11635
mp 200 11636 1826
mp 204 11633 11637
imp 4643 121
spec 110 5 1826
spec 11639 1 11640
subst 1931 1 5 1826 2034
mp 104 11641 11642
mp 108 1826 11643
intro 11644
mp 11631 11638 11645
intro 11646
gen 11647
gen 11648
mp 632 11630 11649
intro 11650
+ 5 258
= 11652 127
spec 10492 258 1826
* 5 500
+ 17 11655
= 11656 1
= 25 42
spec 15 5 1826
spec 11658 258 11659
subst 11657 259 127 11071 11660
mp 11653 11654 11661
intro 11662
mp 10494 1826 11663
intro 11664
gen 11665
mp 262 11064 11666
intro 11667
dne 11668
intro 11669
gen 11670
gen 11671
gen 11672
gen 11673
mp 629 11651 11674
intro 11675
* 6 267
s 11677
* 11678 1
* 10338 17
s 11680
= 11679 11681
imp 11682 89
all 11683
imp 11684 89
imp 5195 11685
all 11686
imp 11687 89
all 11688
imp 204 440
imp 317 11690
all 11691
* 6 584
s 11693
* 11694 1
* 8955 17
s 11696
= 11695 11697
imp 11698 89
all 11699
imp 11700 89
imp 495 11701
all 11702
imp 11703 89
all 11704
imp 11705 89
imp 11692 11706
imp 432 11707
spec 514 17 1826
spec 11708 5 11709
mp 565 11710 1826
mp 572 11711 1826
+ 10343 112
= 5 11713
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
imp 10927 11718
imp 11719 89
imp 771 9984
imp 755 11721
all 11722
all 11723
imp 11724 89
imp 11720 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
s 11066
* 499 267
+ 11732 17
* 11731 11733
+ 267 11734
= 11735 534
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
imp 532 11740
imp 11741 89
* 10369 112
s 11743
* 10368 591
+ 11745 127
* 11744 11746
+ 591 11747
= 11748 593
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
imp 590 11753
imp 11754 89
imp 600 11755
imp 583 11756
all 11757
all 11758
imp 11759 89
imp 11742 11760
imp 11761 89
s 390
* 252 127
+ 11764 5
* 11763 11765
+ 127 11766
spec 11728 11767 1826
= 25 499
imp 11769 89
all 11770
imp 11771 89
imp 121 5206
spec 175 5 1826
spec 11773 252 11774
= 128 499
imp 11776 89
all 11777
imp 11778 89
imp 2317 121
imp 3435 11780
imp 108 707
imp 1314 11782
all 11783
spec 125 5 1826
spec 11784 112 11785
spec 11781 252 11786
mp 3217 11787 1826
+ 8853 1
= 11789 499
imp 11790 89
all 11791
imp 11792 89
= 128 8853
imp 11794 89
all 11795
imp 11796 89
* 51 267
= 1329 11798
imp 11799 89
all 11800
imp 11801 89
+ 11798 1
= 11803 5
imp 11804 89
all 11805
imp 11806 89
imp 11807 2317
imp 11802 11808
imp 108 9782
imp 3263 11810
all 11811
spec 125 112 1826
spec 11812 4578 11813
spec 11809 252 11814
= 112 4578
imp 3222 2317
spec 110 112 1826
spec 11817 4578 11818
= 1 8853
spec 56 112 1826
refl 4578
law 11822
subst 11820 4578 112 11821 11823
mp 11816 11819 11824
mp 11797 11815 11825
= 128 127
imp 11827 89
all 11828
imp 11829 89
= 304 371
imp 11831 89
all 11832
imp 11833 89
= 304 633
imp 11835 89
all 11836
imp 11837 89
= 11803 640
imp 11839 89
all 11840
imp 11841 89
imp 2317 11842
imp 11838 11843
= 304 635
imp 11845 89
all 11846
imp 11847 89
+ 4500 1
= 11849 1016
imp 11850 89
all 11851
imp 11852 89
imp 108 11853
imp 11848 11854
all 11855
= 11849 148
imp 11857 89
all 11858
imp 11859 89
imp 108 11860
imp 565 11861
all 11862
all 11863
spec 157 51 1826
spec 11864 168 11865
spec 11856 112 11866
spec 11844 112 11867
spec 308 17 1826
mp 11834 11868 11869
spec 92 112 1826
mp 11830 11870 11871
mp 11793 11826 11872
mp 11779 11788 11873
mp 11772 11775 11874
mp 532 1826 11875
* 1 11765
+ 11877 127
* 11878 253
+ 11879 5
= 11767 11880
spec 11737 11878 1826
s 542
* 11883 11733
+ 267 11884
* 1 11733
+ 11886 267
* 11887 500
+ 11888 17
= 11885 11889
s 10928
* 10337 584
+ 11892 5
* 11891 11893
+ 584 11894
* 1 11893
+ 11896 584
* 11897 10338
+ 11898 5
= 11895 11899
all 11900
s 10951
* 10368 17
+ 11903 5
* 11902 11904
+ 17 11905
* 1 11904
+ 11907 17
* 11908 10369
+ 11909 5
= 11906 11910
all 11911
all 11912
spec 527 252 1826
spec 11913 127 11914
spec 11901 5 11915
spec 11890 1 11916
mp 11881 11882 11917
intro 11918
mp 11739 11876 11919
intro 11920
mp 11742 1826 11921
= 11006 11747
imp 11923 89
all 11924
imp 11925 89
* 9512 1
= 11927 5
imp 11928 89
all 11929
imp 11930 89
+ 762 5
= 11932 9549
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
imp 9548 11937
imp 11938 89
imp 11931 11939
imp 9556 11940
+ 11892 112
* 11681 11942
= 169 9558
imp 11944 89
all 11945
imp 11946 89
+ 9563 17
= 795 11948
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
imp 11947 11953
imp 11954 89
* 9558 1
= 11956 5
imp 11957 89
all 11958
imp 11959 89
+ 795 5
= 11961 11948
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
imp 11947 11966
imp 11967 89
imp 11960 11968
imp 11955 11969
all 11970
= 169 10105
imp 11972 89
all 11973
imp 11974 89
+ 10110 17
= 1234 11976
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
imp 11975 11981
imp 11982 89
* 10105 1
= 11984 5
imp 11985 89
all 11986
imp 11987 89
+ 1234 5
= 11989 11976
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
imp 11975 11994
imp 11995 89
imp 11988 11996
imp 11983 11997
all 11998
all 11999
= 1600 534
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 532 12005
imp 12006 89
+ 1600 5
= 12008 534
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
imp 532 12013
imp 12014 89
imp 546 12015
imp 12007 12016
all 12017
all 12018
all 12019
spec 560 584 1826
spec 12020 267 12021
spec 12000 5 12022
spec 11971 1 12023
spec 11941 11943 12024
mp 600 12025 1826
= 11006 11744
imp 12027 89
all 12028
imp 12029 89
* 861 591
s 12031
* 12032 127
s 12033
= 11927 12034
imp 12035 89
all 12036
imp 12037 89
* 12034 5
= 11927 12039
imp 12040 89
all 12041
imp 12042 89
imp 12038 12043
= 11956 17
imp 12045 89
all 12046
imp 12047 89
= 11956 69
imp 12049 89
all 12050
imp 12051 89
imp 12048 12052
all 12053
spec 337 11678 1826
spec 12054 11681 12055
spec 12044 11942 12056
= 7 584
imp 12058 89
all 12059
imp 12060 89
* 6 591
s 12062
* 12063 1
= 12064 12034
imp 12065 89
all 12066
imp 12067 89
imp 12061 12068
spec 12069 5 1826
mp 583 12070 1826
mp 12030 12057 12071
mp 11926 12026 12072
intro 12073
intro 12074
gen 12075
gen 12076
mp 11759 11922 12077
intro 12078
mp 11762 11768 12079
intro 12080
mp 11730 1826 12081
intro 12082
gen 12083
mp 11689 11712 12084
intro 12085
dne 12086
intro 12087
intro 12088
intro 12089
gen 12090
gen 12091
gen 12092
gen 12093
mp 624 11676 12094
intro 12095
mp 532 1826 1826
intro 12097
intro 12098
mp 540 1826 12099
intro 12100
dne 12101
mp 532 1826 12102
mp 538 1826 1826
intro 12104
intro 12105
mp 540 1826 12106
intro 12107
dne 12108
+ 584 17
= 12110 11713
imp 12111 89
all 12112
imp 12113 89
= 10928 17
imp 12115 89
all 12116
+ 591 112
+ 10374 127
= 12118 12119
imp 12120 89
all 12121
imp 12122 89
* 8 10338
+ 12124 112
= 12110 12125
spec 12121 8 1826
* 18 10369
+ 12128 127
= 7286 12129
* 5 10338
+ 12131 112
= 1 591
refl 584
law 12134
subst 12133 584 12132 1826 12135
* 17 10369
+ 12137 127
+ 12138 1
= 12139 12129
* 10369 5
= 1 12141
refl 10928
law 12143
subst 12142 10928 17 1826 12144
subst 1749 17 10928 12145 7775
+ 12138 12141
= 12147 1
* 1 6379
* 5 6379
+ 268 112
+ 12150 12151
+ 5 12152
+ 6371 12153
+ 12149 12154
+ 1 12155
= 1 12129
= 12129 1
+ 12150 268
+ 5 12159
+ 6371 12160
+ 12149 12161
+ 1 12162
+ 12163 112
* 267 584
* 5 12165
* 17 12165
+ 12167 7766
+ 17 12168
+ 922 12169
+ 12166 12170
+ 5 12171
+ 12172 127
= 12173 1
+ 12162 112
+ 1 12175
+ 12171 127
+ 5 12177
= 12178 8
= 12177 1
+ 12161 112
+ 12149 12181
+ 12170 127
+ 12166 12183
+ 12166 1
= 12184 12185
= 12183 1
+ 12160 112
+ 6371 12188
+ 12169 127
+ 922 12190
+ 922 1
= 12191 12192
= 12190 1
+ 12159 112
+ 5 12195
+ 12168 127
+ 17 12197
= 12198 25
+ 12168 1
+ 7766 1
+ 12167 12201
= 12200 12202
* 584 591
* 112 12204
+ 12205 5
+ 12206 1
+ 12205 8
= 12207 12208
all 12209
spec 23 12150 1826
spec 12210 268 12211
spec 12203 112 12212
refl 12196
law 12214
subst 12199 12195 12152 12213 12215
+ 12169 1
+ 17 12200
= 12217 12218
+ 112 8
= 159 12220
all 12221
spec 23 5 1826
spec 12222 12159 12223
spec 12219 112 12224
subst 12194 12196 12153 12216 12225
refl 12189
law 12227
subst 12193 12188 12153 12226 12228
+ 12170 1
+ 922 12217
= 12230 12231
+ 5829 5
+ 12233 1
+ 5829 8
= 12234 12235
all 12236
spec 23 6371 1826
spec 12237 12160 12238
spec 12232 112 12239
subst 12187 12189 12154 12229 12240
refl 12182
law 12242
subst 12186 12181 12154 12241 12243
+ 12171 1
+ 12166 12230
= 12245 12246
* 17 12204
+ 12248 5
+ 12249 1
+ 12248 8
= 12250 12251
all 12252
spec 23 12149 1826
spec 12253 12161 12254
spec 12247 112 12255
subst 12180 12182 12155 12244 12256
refl 12176
law 12258
subst 12179 12175 12155 12257 12259
+ 12172 1
+ 5 12245
= 12261 12262
spec 23 1 1826
spec 22 12162 12264
spec 12263 112 12265
subst 12174 12176 12156 12260 12266
= 12129 5487
= 12128 1
+ 6379 267
+ 51 12270
* 13 12271
+ 5 17
+ 12165 584
+ 51 12274
* 12273 12275
= 12276 1
+ 12149 6371
+ 1 12278
+ 12279 12160
+ 12166 922
+ 5 12281
+ 12282 12169
= 12283 1
+ 12278 12160
+ 1 12285
+ 12281 12169
+ 5 12287
= 12288 8
+ 12281 1
+ 12166 12192
= 12290 12291
spec 12253 6371 12254
spec 12292 12160 12293
refl 12286
law 12295
subst 12289 12285 12162 12294 12296
+ 12282 1
+ 5 12290
= 12298 12299
spec 22 12278 12264
spec 12300 12160 12301
subst 12284 12286 12163 12297 12302
* 1 12271
* 5 12271
+ 12304 12305
* 5 12275
* 17 12275
+ 12307 12308
= 12309 1
+ 12279 12305
+ 12282 12308
= 12312 12298
= 12308 1
* 5 51
* 5 12270
+ 12315 12316
* 17 51
* 17 12274
+ 12318 12319
= 12320 1
+ 5 12316
+ 17 12319
= 12323 25
+ 12165 1
* 17 12325
+ 12167 70
= 12326 12327
* 112 8
+ 148 326
= 12329 12330
all 12331
spec 74 5 1826
spec 12332 6379 12333
spec 12328 267 12334
refl 12322
law 12336
subst 12324 12316 12159 12335 12337
+ 1 12319
= 12320 12339
refl 12317
law 12341
subst 12340 12315 5 6996 12342
subst 12321 12322 12160 12338 12343
* 17 304
+ 12318 70
= 12345 12346
spec 12332 51 12333
spec 12347 12270 12348
subst 12314 12317 12160 12344 12349
refl 12311
law 12351
subst 12313 12305 12160 12350 12352
+ 1 12308
= 12309 12354
= 12307 1
* 1 12270
+ 52 12357
* 5 12274
+ 12315 12359
= 12360 1
+ 1 12357
+ 5 12359
= 12363 8
* 5 12325
+ 12166 59
= 12365 12366
spec 74 1 1826
spec 73 6379 12368
spec 12367 267 12369
refl 12362
law 12371
subst 12364 12357 12278 12370 12372
+ 1 12359
= 12360 12374
spec 53 1 1826
refl 12358
law 12377
subst 12375 52 1 12376 12378
subst 12361 12362 12279 12373 12379
* 5 304
+ 12315 59
= 12381 12382
spec 73 51 12368
spec 12383 12270 12384
subst 12356 12358 12279 12380 12385
refl 12306
law 12387
subst 12355 12304 12279 12386 12388
subst 12310 12311 12280 12353 12389
* 12273 1
+ 59 70
= 12391 12392
spec 80 1 1826
spec 79 5 12394
spec 12393 12271 12395
subst 12277 12306 12280 12390 12396
subst 12277 12280 12163 12303 12397
* 13 10338
* 12273 10369
= 12400 12391
= 10369 1
+ 12270 51
+ 12274 51
= 12404 1
+ 51 267
+ 6379 12406
+ 12165 304
+ 51 12325
= 12408 12409
+ 12204 8
+ 12204 1
+ 5 12412
= 12411 12413
all 12414
spec 34 6379 1826
spec 12415 51 12416
spec 12410 267 12417
+ 6379 7325
+ 584 51
+ 12165 12420
= 12421 12325
+ 1 584
= 1592 12423
spec 15 267 1826
spec 12424 51 12425
refl 12419
law 12427
subst 12422 7325 12406 12426 12428
+ 12274 1
+ 12165 1592
= 12430 12431
+ 12204 5
+ 12433 1
= 12434 12411
all 12435
spec 23 6379 1826
spec 12436 267 12437
spec 12432 51 12438
subst 12405 12419 12407 12429 12439
subst 12405 12407 12271 12418 12440
s 12270
= 1 12404
+ 12270 0
s 12444
+ 12274 0
s 12446
= 12447 193
add0 12270
law 12449
refl 12445
law 12451
subst 12448 12444 12270 12450 12452
addS 12270 0
law 12454
subst 12405 12445 12442 12453 12455
refl 12403
law 12457
subst 12443 12403 12442 12456 12458
= 10369 193
= 10368 1
* 5453 267
* 12406 584
= 12463 1
+ 267 6379
spec 12424 6379 12425
+ 11798 6379
* 51 584
+ 12468 12165
+ 1 12165
= 12469 12470
spec 56 267 1826
refl 12467
law 12473
subst 12471 11798 267 12472 12474
* 12406 1
+ 55 1268
= 12476 12477
spec 5479 127 5480
spec 12478 267 12479
subst 12464 12467 12465 12475 12480
subst 12464 12465 12270 12466 12481
= 10368 4858
= 635 1
= 1 7325
= 7325 1
= 6921 193
add0 127
law 12488
refl 5497
law 12490
subst 12487 5496 127 12489 12491
addS 127 0
law 12493
subst 12486 5497 633 12492 12494
refl 5491
law 12496
subst 12485 5491 633 12495 12497
subst 12484 5491 5453 7328 12498
refl 10337
law 12500
subst 12483 633 5453 12499 12501
subst 12461 12462 12270 12482 12502
refl 10338
law 12504
subst 12460 10337 12270 12503 12505
subst 12402 12442 12403 12459 12506
subst 12402 12403 12271 12441 12507
refl 12399
law 12509
subst 12401 10338 12271 12508 12510
= 12128 10374
spec 11658 1 11659
refl 12124
law 12514
subst 12512 8 13 12513 12515
subst 12269 12399 12272 12511 12516
subst 12269 12272 12163 12398 12517
refl 12125
law 12519
subst 12268 12124 12163 12518 12520
subst 12158 12164 12156 12267 12521
subst 12157 12125 12156 12522 12520
+ 12153 12279
+ 7766 127
+ 12167 12525
+ 17 12526
+ 12527 12282
= 12528 1
+ 6371 12152
+ 12149 12530
+ 1 12531
+ 5 12532
+ 922 12526
+ 12166 12534
+ 5 12535
+ 17 12536
= 12537 1
+ 5 12531
+ 1 12539
+ 17 12535
+ 5 12541
= 12542 8
= 12541 1
+ 5 12530
+ 12149 12545
+ 17 12534
+ 12166 12547
= 12548 12185
+ 17 12192
+ 922 25
= 12550 12551
+ 5 113
= 12220 12553
all 12554
spec 34 5 1826
spec 12555 6371 12556
spec 12552 12152 12557
refl 12546
law 12559
subst 12549 12545 12154 12558 12560
+ 17 12185
+ 12166 25
= 12562 12563
spec 12555 12149 12556
spec 12564 12530 12565
subst 12544 12546 12155 12561 12566
refl 12540
law 12568
subst 12543 12539 12155 12567 12569
spec 12555 1 12556
spec 32 12531 12571
subst 12538 12540 12156 12570 12572
+ 12152 12279
+ 5 12574
+ 12526 12282
+ 17 12576
= 12577 25
= 12576 1
+ 6371 12151
+ 12149 12580
+ 1 12581
+ 12150 12582
+ 922 12525
+ 12166 12584
+ 5 12585
+ 12167 12586
= 12587 1
+ 12150 12581
+ 1 12589
+ 12167 12585
+ 5 12591
= 12592 8
= 12591 1
+ 12150 12580
+ 12149 12595
+ 12167 12584
+ 12166 12597
= 12598 12185
+ 12167 12192
+ 12167 1
+ 922 12601
= 12600 12602
+ 12205 1
+ 5 12604
= 12208 12605
all 12606
spec 34 12150 1826
spec 12607 6371 12608
spec 12603 12151 12609
refl 12596
law 12611
subst 12599 12595 12530 12610 12612
+ 12167 12185
+ 12166 12601
= 12614 12615
spec 12607 12149 12608
spec 12616 12580 12617
subst 12594 12596 12531 12613 12618
refl 12590
law 12620
subst 12593 12589 12531 12619 12621
+ 12167 8
+ 5 12601
= 12623 12624
spec 12607 1 12608
spec 12625 12581 12626
subst 12588 12590 12532 12622 12627
+ 12151 12279
+ 12150 12629
+ 12525 12282
+ 12167 12631
= 12632 12601
= 12631 1
+ 6371 112
+ 12149 12635
+ 1 12636
+ 268 12637
+ 922 127
+ 12166 12639
+ 5 12640
+ 7766 12641
= 12642 1
+ 268 12636
+ 1 12644
+ 7766 12640
+ 5 12646
= 12647 8
= 12646 1
+ 268 12635
+ 12149 12650
+ 7766 12639
+ 12166 12652
= 12653 12185
+ 7766 12192
+ 922 12201
= 12655 12656
+ 8575 8
+ 8575 1
+ 5 12659
= 12658 12660
all 12661
spec 34 268 1826
spec 12662 6371 12663
spec 12657 112 12664
refl 12651
law 12666
subst 12654 12650 12580 12665 12667
+ 7766 12185
+ 12166 12201
= 12669 12670
spec 12662 12149 12663
spec 12671 12635 12672
subst 12649 12651 12581 12668 12673
refl 12645
law 12675
subst 12648 12644 12581 12674 12676
+ 7766 8
+ 5 12201
= 12678 12679
spec 12662 1 12663
spec 12680 12636 12681
subst 12643 12645 12582 12677 12682
+ 112 12279
+ 268 12684
+ 127 12282
+ 7766 12686
= 12687 12201
= 12686 1
+ 112 12278
+ 1 12690
+ 127 12281
+ 5 12692
= 12693 8
= 12692 1
+ 112 6371
+ 12149 12696
+ 127 922
+ 12166 12698
= 12699 12185
spec 5488 6371 5489
refl 12697
law 12702
subst 12700 12696 12635 12701 12703
+ 127 12185
+ 12166 128
= 12705 12706
+ 267 8
+ 5 1329
= 12708 12709
all 12710
spec 34 112 1826
spec 12711 12149 12712
spec 12707 6371 12713
subst 12695 12697 12636 12704 12714
refl 12691
law 12716
subst 12694 12690 12636 12715 12717
spec 12711 1 12712
spec 7319 12278 12719
subst 12689 12691 12637 12718 12720
refl 12685
law 12722
subst 12688 12684 12637 12721 12723
+ 12525 1
+ 7766 128
= 12725 12726
+ 8575 5
+ 12728 1
= 12729 12658
all 12730
spec 23 268 1826
spec 12731 112 12732
spec 12727 12279 12733
subst 12634 12685 12638 12724 12734
subst 12634 12638 12582 12683 12735
refl 12630
law 12737
subst 12633 12629 12582 12736 12738
+ 12526 1
+ 12167 12725
= 12740 12741
spec 12210 12151 12211
spec 12742 12279 12743
subst 12579 12630 12583 12739 12744
subst 12579 12583 12532 12628 12745
refl 12575
law 12747
subst 12578 12574 12532 12746 12748
+ 12527 1
+ 17 12740
= 12750 12751
spec 12222 12152 12223
spec 12752 12279 12753
subst 12529 12575 12533 12749 12754
subst 12529 12533 12156 12573 12755
+ 12153 10928
+ 12527 12141
= 12758 12750
= 12141 1
* 12271 1
* 12275 5
= 12762 1
* 12270 1
+ 55 12764
* 12274 5
+ 233 12766
= 12767 1
+ 1 12764
+ 5 12766
= 12770 8
= 12766 1
+ 6423 1268
* 12165 5
+ 12774 4603
= 12775 1
+ 12149 1268
+ 12166 4603
= 12778 12185
= 1643 4858
spec 66 267 1826
spec 12780 1 12781
refl 12777
law 12783
subst 12779 1268 6371 12782 12784
+ 1 4603
= 12775 12786
= 12774 1
* 127 6371
* 267 922
= 12790 1
* 2834 267
* 268 1
* 5 1268
= 12793 12794
spec 85 127 4972
spec 12795 267 12796
* 1413 267
* 4595 584
= 12799 4858
spec 6372 1 6373
refl 12798
law 12802
subst 12800 1413 2834 12801 12803
= 1 12799
spec 8503 1 8504
spec 6408 267 12806
subst 12805 12798 12789 12807 12803
subst 12791 12798 12792 12804 12808
subst 12791 12792 12149 12797 12809
* 267 4603
= 12811 1268
refl 6424
law 12813
subst 12812 1268 6371 12782 12814
* 12165 1
* 267 1643
= 12816 12817
spec 8503 267 8504
spec 12818 1 12819
subst 12788 6424 12789 12815 12820
subst 12788 12789 12149 12810 12821
refl 12773
law 12823
subst 12787 6423 12149 12822 12824
subst 12776 12777 12278 12785 12825
* 12274 1
+ 12816 1643
= 12827 12828
* 12433 1
* 12204 1
+ 12831 59
= 12830 12832
all 12833
spec 80 6379 1826
spec 12834 267 12835
spec 12829 1 12836
subst 12772 12773 12278 12826 12837
refl 12769
law 12839
subst 12771 12764 12278 12838 12840
+ 1 12766
= 12767 12842
refl 12765
law 12844
subst 12843 55 1 2085 12845
subst 12768 12769 12279 12841 12846
* 12275 1
+ 55 12827
= 12848 12849
spec 5479 12270 5480
spec 12850 1 12851
subst 12763 12765 12279 12847 12852
= 12141 64
subst 12854 10338 12271 12508 12144
subst 12760 12761 12279 12853 12855
refl 12757
law 12857
subst 12759 10928 12279 12856 12858
+ 1 12141
= 12147 12860
= 12138 1
= 12138 5487
= 12137 1
= 12137 70
refl 12131
law 12866
subst 12865 10338 12271 12508 12867
subst 12864 12305 12160 12350 12868
refl 12132
law 12870
subst 12863 12131 12160 12869 12871
subst 12862 12188 12153 12226 12872
+ 12132 10928
refl 12874
law 12875
subst 12861 12132 12153 12873 12876
subst 12148 12757 12524 12859 12877
subst 12148 12524 12156 12756 12878
subst 12148 12156 12125 12523 12879
subst 12140 10928 17 12146 12880
subst 12130 12132 584 12136 12881
mp 12126 12127 12882
intro 12883
mp 12123 1826 12884
intro 12885
gen 12886
mp 12117 1826 12887
intro 12888
dne 12889
mp 12114 1826 12890
intro 12891
gen 12892
mp 537 12109 12893
intro 12894
dne 12895
mp 551 12103 12896
intro 12897
intro 12898
intro 12899
gen 12900
gen 12901
gen 12902
gen 12903
gen 12904
mp 561 12096 12905
intro 12906
+ 6366 17
* 738 12908
+ 112 12909
= 12910 1
* 1 5300
* 1 5835
* 112 112
* 17 12914
* 1 12915
+ 17 5835
+ 5 12917
+ 12916 12918
+ 12913 12919
+ 12912 12920
+ 64 12921
* 5 12908
+ 12923 112
* 12924 633
+ 12925 17
= 1 12926
= 12926 1
+ 12916 12917
+ 12913 12929
+ 12912 12930
+ 64 12931
+ 12932 5
* 5 5305
* 127 127
* 112 12935
* 5 12936
+ 112 2086
+ 12937 12938
+ 6376 12939
+ 12934 12940
+ 4947 12941
+ 12942 17
= 12943 1
+ 12931 5
+ 64 12945
+ 12941 17
+ 4947 12947
+ 4947 1
= 12948 12949
= 12947 1
+ 12930 5
+ 12912 12952
+ 12940 17
+ 12934 12954
+ 12934 1
= 12955 12956
= 12954 1
+ 12929 5
+ 12913 12959
+ 12939 17
+ 6376 12961
+ 6376 1
= 12962 12963
= 12961 1
+ 12917 5
+ 12916 12966
+ 12938 17
+ 12937 12968
+ 12937 1
= 12969 12970
= 12968 1
+ 5 5835
+ 17 12973
+ 112 25
+ 17 113
= 12975 12976
spec 7320 5 7321
spec 12977 5835 12978
+ 5835 5
+ 17 12980
+ 2086 17
+ 112 12982
= 12983 113
+ 2086 1
+ 1 2086
= 12985 12986
spec 15 5835 1826
spec 12987 5 12988
refl 12981
law 12990
subst 12984 12980 12973 12989 12991
+ 12938 1
+ 112 12985
= 12993 12994
spec 7338 5835 7339
spec 12995 5 12996
subst 12972 12981 12974 12992 12997
subst 12972 12974 12918 12979 12998
refl 12967
law 13000
subst 12971 12966 12918 12999 13001
+ 12939 1
+ 12937 12993
= 13003 13004
* 267 267
* 127 13006
* 17 13007
+ 13008 5
+ 13009 1
+ 13008 8
= 13010 13011
all 13012
spec 23 12916 1826
spec 13013 12917 13014
spec 13005 5 13015
subst 12965 12967 12919 13002 13016
refl 12960
law 13018
subst 12964 12959 12919 13017 13019
+ 12940 1
+ 6376 13003
= 13021 13022
* 17 6379
+ 13024 5
+ 13025 1
+ 13024 8
= 13026 13027
all 13028
spec 23 12913 1826
spec 13029 12929 13030
spec 13023 5 13031
subst 12958 12960 12920 13020 13032
refl 12953
law 13034
subst 12957 12952 12920 13033 13035
+ 12941 1
+ 12934 13021
= 13037 13038
* 17 869
+ 13040 5
+ 13041 1
+ 13040 8
= 13042 13043
all 13044
spec 23 12912 1826
spec 13045 12930 13046
spec 13039 5 13047
subst 12951 12953 12921 13036 13048
refl 12946
law 13050
subst 12950 12945 12921 13049 13051
+ 12942 1
+ 4947 13037
= 13053 13054
+ 12980 1
+ 5835 8
= 13056 13057
all 13058
spec 23 64 1826
spec 13059 12931 13060
spec 13055 5 13061
subst 12944 12946 12922 13052 13062
= 12926 42
= 12925 1
+ 12913 17
+ 64 13066
* 13067 5451
+ 6376 112
+ 4947 13069
* 13070 5453
= 13071 1
+ 64 12912
+ 13073 12930
+ 4947 12934
+ 13075 1
+ 4947 12956
= 13076 13077
spec 13059 12912 13060
spec 13078 12930 13079
* 64 5451
* 13066 5451
+ 13081 13082
* 4947 5453
* 13069 5453
+ 13084 13085
= 13086 1
+ 13073 13082
+ 13075 13085
= 13089 13076
= 13085 1
+ 12913 12916
+ 13092 12917
+ 6376 12937
+ 13094 1
+ 6376 12970
= 13095 13096
spec 13029 12916 13030
spec 13097 12917 13098
* 12913 5451
* 17 5451
+ 13100 13101
* 6376 5453
* 112 5453
+ 13103 13104
= 13105 1
+ 13092 13101
+ 13094 13104
= 13108 13095
= 13104 1
+ 12318 5835
* 112 51
+ 13112 2086
= 13113 12986
spec 53 17 1826
refl 13111
law 13116
subst 13114 12318 17 13115 13117
* 112 304
+ 13112 326
= 13119 13120
* 127 8
+ 4556 1413
= 13122 13123
all 13124
spec 74 17 1826
spec 13125 51 13126
spec 13121 112 13127
subst 13110 13111 12917 13118 13128
refl 13107
law 13130
subst 13109 13101 12917 13129 13131
+ 1 13104
= 13105 13133
= 13103 1
* 12913 51
* 12913 112
+ 13136 13137
* 6376 51
* 6376 127
+ 13139 13140
= 13141 1
+ 12913 13137
+ 6376 13140
= 13144 12963
= 13140 1
* 5835 112
* 1 13147
* 2086 127
* 5 13149
= 13150 59
* 2086 1
* 112 1413
= 13152 13153
all 7208
spec 86 17 1826
spec 13155 112 13156
spec 13154 112 13157
refl 13148
law 13159
subst 13151 13147 12915 13158 13160
* 6376 1
* 5 13152
= 13162 13163
spec 85 5835 4972
spec 13164 112 13165
subst 13146 13148 12916 13161 13166
refl 13143
law 13168
subst 13145 13137 12916 13167 13169
+ 1 13140
= 13141 13171
spec 53 12913 1826
refl 13138
law 13174
subst 13172 13136 12913 13173 13175
subst 13142 13143 13092 13170 13176
* 6376 304
+ 13139 13162
= 13178 13179
* 13024 8
* 13024 5
* 13024 1
+ 13182 13183
= 13181 13184
all 13185
spec 74 12913 1826
spec 13186 51 13187
spec 13180 112 13188
subst 13135 13138 13092 13177 13189
refl 13102
law 13191
subst 13134 13100 13092 13190 13192
subst 13106 13107 13093 13132 13193
* 13069 1
+ 13162 326
= 13195 13196
* 13025 1
+ 13183 59
= 13198 13199
all 13200
spec 80 12913 1826
spec 13201 17 13202
spec 13197 5451 13203
subst 13091 13102 13093 13194 13204
subst 13091 13093 12930 13099 13205
refl 13088
law 13207
subst 13090 13082 12930 13206 13208
+ 1 13085
= 13086 13210
= 13084 1
* 64 51
* 64 112
+ 13213 13214
* 4947 51
* 4947 127
+ 13216 13217
= 13218 1
+ 64 13214
+ 4947 13217
= 13221 12949
* 4947 1
* 5 70
= 13223 13224
spec 85 5 4972
spec 13225 112 13226
refl 13220
law 13228
subst 13222 13214 12912 13227 13229
+ 1 13217
= 13218 13231
spec 53 64 1826
refl 13215
law 13234
subst 13232 13213 64 13233 13235
subst 13219 13220 13073 13230 13236
* 4947 304
+ 13216 13223
= 13238 13239
* 5835 8
* 5835 5
* 5835 1
+ 13242 13243
= 13241 13244
all 13245
spec 74 64 1826
spec 13246 51 13247
spec 13240 112 13248
subst 13212 13215 13073 13237 13249
refl 13083
law 13251
subst 13211 13081 13073 13250 13252
subst 13087 13088 13074 13209 13253
* 13070 1
+ 13223 13195
= 13255 13256
* 12980 1
+ 13243 59
= 13258 13259
all 13260
spec 80 64 1826
spec 13261 13066 13262
spec 13257 5451 13263
subst 13072 13083 13074 13254 13264
subst 13072 13074 12932 13080 13265
* 13067 371
* 13070 633
= 13268 13255
refl 13267
law 13270
subst 13269 371 5451 5510 13271
* 1 633
= 12925 13273
= 12924 1
+ 64 12913
+ 13276 17
+ 4947 6376
+ 13278 1
+ 4947 12963
= 13279 13280
spec 13059 12913 13060
spec 13281 17 13282
= 12924 7286
= 12923 1
* 1 12973
* 5 25
+ 4947 59
= 13287 13288
spec 73 5 12368
spec 13289 5835 13290
= 12923 59
= 12908 1
= 12908 42
spec 5312 17 5313
refl 517
law 13296
subst 13294 421 5835 13295 13297
subst 13293 12980 12973 12989 13298
refl 520
law 13300
subst 13292 517 12973 13299 13301
subst 13285 13286 13276 13291 13302
refl 521
law 13304
subst 13284 520 13276 13303 13305
subst 13275 13277 13067 13283 13306
refl 522
law 13308
subst 13274 521 13067 13307 13309
subst 13065 13267 13068 13272 13310
subst 13065 13068 12932 13266 13311
refl 523
law 13313
subst 13064 522 12932 13312 13314
subst 12928 12933 12922 13063 13315
subst 12927 523 12922 13316 13314
+ 12916 12973
+ 12913 13318
+ 12912 13319
+ 64 13320
+ 17 13321
+ 17 2086
+ 12937 13323
+ 6376 13324
+ 12934 13325
+ 4947 13326
+ 112 13327
= 13328 1
+ 17 13320
+ 64 13330
+ 112 13326
+ 4947 13332
= 13333 12949
= 13332 1
+ 17 13319
+ 12912 13336
+ 112 13325
+ 12934 13338
= 13339 12956
= 13338 1
+ 17 13318
+ 12913 13342
+ 112 13324
+ 6376 13344
= 13345 12963
= 13344 1
+ 12916 12974
+ 112 13323
+ 12937 13349
= 13350 12970
refl 13348
law 13352
subst 13351 12974 12918 12979 13353
+ 112 12970
+ 12937 113
= 13355 13356
spec 7320 12916 7321
spec 13357 12973 13358
subst 13347 13348 12919 13354 13359
refl 13343
law 13361
subst 13346 13342 12919 13360 13362
+ 112 12963
+ 6376 113
= 13364 13365
spec 7320 12913 7321
spec 13366 13318 13367
subst 13341 13343 12920 13363 13368
refl 13337
law 13370
subst 13340 13336 12920 13369 13371
+ 112 12956
+ 12934 113
= 13373 13374
spec 7320 12912 7321
spec 13375 13319 13376
subst 13335 13337 12921 13372 13377
refl 13331
law 13379
subst 13334 13330 12921 13378 13380
+ 112 12949
+ 4947 113
= 13382 13383
spec 7320 64 7321
spec 13384 13320 13385
subst 13329 13331 12922 13381 13386
= 12910 113
= 12909 1
+ 1 1043
+ 51 13390
* 13391 12973
+ 5 6382
+ 51 13393
* 13394 13323
= 13395 1
+ 12912 13092
+ 64 13397
+ 12973 13398
+ 12934 13094
+ 4947 13400
+ 13323 13401
= 13402 1
+ 12916 5835
+ 12913 13404
+ 12912 13405
+ 64 13406
+ 5 13407
+ 12937 2086
+ 6376 13409
+ 12934 13410
+ 4947 13411
+ 17 13412
= 13413 1
+ 5 13406
+ 64 13415
+ 17 13411
+ 4947 13417
= 13418 12949
= 13417 1
+ 5 13405
+ 12912 13421
+ 17 13410
+ 12934 13423
= 13424 12956
= 13423 1
+ 5 13404
+ 12913 13427
+ 17 13409
+ 6376 13429
= 13430 12963
+ 17 12970
+ 12937 25
= 13432 13433
spec 12555 12916 12556
spec 13434 5835 13435
refl 13428
law 13437
subst 13431 13427 13318 13436 13438
+ 17 12963
+ 6376 25
= 13440 13441
spec 12555 12913 12556
spec 13442 13404 13443
subst 13426 13428 13319 13439 13444
refl 13422
law 13446
subst 13425 13421 13319 13445 13447
+ 17 12956
+ 12934 25
= 13449 13450
spec 12555 12912 12556
spec 13451 13405 13452
subst 13420 13422 13320 13448 13453
refl 13416
law 13455
subst 13419 13415 13320 13454 13456
+ 17 12949
+ 4947 25
= 13458 13459
spec 12555 64 12556
spec 13460 13406 13461
subst 13414 13416 13321 13457 13462
+ 5835 13398
+ 5 13464
+ 2086 13401
+ 17 13466
= 13467 25
= 13466 1
+ 5835 13397
+ 64 13470
+ 2086 13400
+ 4947 13472
= 13473 12949
= 13472 1
+ 5835 13092
+ 12912 13476
+ 2086 13094
+ 12934 13478
= 13479 12956
= 13478 1
+ 5835 12916
+ 12913 13482
+ 2086 12937
+ 6376 13484
= 13485 12963
spec 12987 12916 12988
refl 13483
law 13488
subst 13486 13482 13404 13487 13489
+ 2086 12963
+ 6376 12985
= 13491 13492
+ 6379 8
+ 6379 1
+ 5 13495
= 13494 13496
all 13497
spec 34 5835 1826
spec 13498 12913 13499
spec 13493 12916 13500
subst 13481 13483 13405 13490 13501
refl 13477
law 13503
subst 13480 13476 13405 13502 13504
+ 2086 12956
+ 12934 12985
= 13506 13507
spec 13498 12912 13499
spec 13508 13092 13509
subst 13475 13477 13406 13505 13510
refl 13471
law 13512
subst 13474 13470 13406 13511 13513
+ 2086 12949
+ 4947 12985
= 13515 13516
spec 13498 64 13499
spec 13517 13397 13518
subst 13469 13471 13407 13514 13519
refl 13465
law 13521
subst 13468 13464 13407 13520 13522
+ 13323 1
+ 17 12985
= 13524 13525
spec 12222 5835 12223
spec 13526 13398 13527
subst 13403 13465 13408 13523 13528
subst 13403 13408 13321 13463 13529
* 51 12973
* 13390 12973
+ 13531 13532
* 51 13323
* 13393 13323
+ 13534 13535
= 13536 1
+ 12973 13532
+ 13323 13535
= 13539 13524
= 13535 1
+ 12912 12916
+ 13276 13542
+ 12934 12937
+ 13278 13544
= 13545 1
+ 12913 13542
+ 64 13547
+ 6376 13544
+ 4947 13549
= 13550 12949
+ 6376 12956
+ 12934 12963
= 13552 13553
+ 13024 1
+ 5 13555
= 13027 13556
all 13557
spec 34 12913 1826
spec 13558 12912 13559
spec 13554 12916 13560
refl 13548
law 13562
subst 13551 13547 13397 13561 13563
spec 13281 13542 13282
subst 13546 13548 13398 13564 13565
* 1043 12973
+ 13286 13567
* 5 13323
* 6382 13323
+ 13569 13570
= 13571 1
+ 13276 13567
+ 13278 13570
= 13574 13279
= 13570 1
* 1043 5
* 1043 5835
+ 13577 13578
* 6382 17
* 6382 2086
+ 13580 13581
= 13582 1
+ 12912 13578
+ 12934 13581
= 13585 12956
= 13581 1
* 112 5835
* 1 13588
* 127 2086
* 5 13590
= 13591 59
= 13590 1
* 421 112
* 6366 127
= 13595 2834
refl 13594
law 13597
subst 13596 421 5835 13295 13598
= 1 13595
* 6366 1
* 127 326
= 13601 13602
spec 6409 17 6410
spec 13603 112 13604
subst 13600 13594 13588 13605 13598
subst 13593 13594 13147 13599 13606
subst 13593 13147 12915 13158 13607
refl 13589
law 13609
subst 13592 13588 12915 13608 13610
spec 7197 5835 7198
subst 13587 13589 12916 13611 13612
refl 13584
law 13614
subst 13586 13578 12916 13613 13615
+ 1 13581
= 13582 13617
= 13580 1
* 1 148
* 5 146
= 13621 59
refl 13620
law 13623
subst 13622 148 5300 5314 13624
spec 7197 5 7198
subst 13619 13620 12912 13625 13626
refl 13579
law 13628
subst 13618 13577 12912 13627 13629
subst 13583 13584 13542 13616 13630
* 6382 25
+ 13580 7195
= 13632 13633
* 6384 8
* 6384 5
* 6384 1
+ 13636 13637
= 13635 13638
all 13639
spec 74 1043 1826
spec 13640 5 13641
spec 13634 5835 13642
subst 13576 13579 13542 13631 13643
refl 13573
law 13645
subst 13575 13567 13542 13644 13646
+ 1 13570
= 13571 13648
refl 13568
law 13650
subst 13649 13286 13276 13291 13651
subst 13572 13573 13543 13647 13652
* 13393 1
+ 59 7195
= 13654 13655
spec 79 1043 12394
spec 13656 12973 13657
subst 13541 13568 13543 13653 13658
subst 13541 13543 13398 13566 13659
refl 13538
law 13661
subst 13540 13532 13398 13660 13662
+ 1 13535
= 13536 13664
= 13534 1
* 51 5835
+ 233 13667
* 51 2086
+ 4500 13669
= 13670 1
+ 5 13667
+ 17 13669
= 13673 25
spec 56 5835 1826
refl 13672
law 13676
subst 13674 13667 5835 13675 13677
+ 1 13669
= 13670 13679
refl 13668
law 13681
subst 13680 233 5 5467 13682
subst 13671 13672 12973 13678 13683
* 51 25
+ 4500 55
= 13685 13686
* 51 8
+ 233 55
= 13688 13689
all 13690
spec 74 51 1826
spec 13691 5 13692
spec 13687 5835 13693
subst 13666 13668 12973 13684 13694
refl 13533
law 13696
subst 13665 13531 12973 13695 13697
subst 13537 13538 13399 13663 13698
* 13394 1
+ 55 13654
= 13700 13701
spec 5479 13390 5480
spec 13702 12973 13703
subst 13396 13533 13399 13699 13704
subst 13396 13399 13321 13530 13705
* 13391 517
* 13394 12908
= 13708 13700
refl 13707
law 13710
subst 13709 517 12973 13299 13711
* 1 12908
= 12909 13713
= 738 1
+ 13390 51
+ 13393 51
= 13717 1
+ 51 1043
+ 1 13719
+ 5 304
+ 51 8
= 13721 13722
spec 34 1 1826
spec 33 51 13724
spec 13723 1043 13725
+ 1043 51
+ 1 13727
+ 6382 51
+ 5 13729
= 13730 8
+ 6382 1
+ 1 6382
= 13732 13733
spec 15 1043 1826
spec 13734 51 13735
refl 13728
law 13737
subst 13731 13727 13719 13736 13738
+ 13393 1
+ 5 13732
= 13740 13741
spec 22 1043 12264
spec 13742 51 13743
subst 13718 13728 13720 13739 13744
subst 13718 13720 13391 13726 13745
s 13390
= 1 13717
+ 13390 0
s 13749
+ 13393 0
s 13751
= 13752 193
add0 13390
law 13754
refl 13750
law 13756
subst 13753 13749 13390 13755 13757
addS 13390 0
law 13759
subst 13718 13750 13747 13758 13760
refl 13716
law 13762
subst 13748 13716 13747 13761 13763
= 738 193
= 640 1
* 5451 1
* 5453 5
= 13768 1
+ 55 326
+ 233 4556
= 13771 1
+ 1 326
+ 5 4556
= 13774 8
refl 13773
law 13776
subst 13775 326 1043 7201 13777
+ 1 4556
= 13771 13779
refl 13770
law 13781
subst 13780 55 1 2085 13782
subst 13772 13773 13390 13778 13783
spec 5474 1 5481
subst 13769 13770 13390 13784 13785
= 640 64
refl 376
law 13788
subst 13787 371 5451 5510 13789
subst 13766 13767 13390 13786 13790
refl 516
law 13792
subst 13765 376 13390 13791 13793
subst 13715 13747 13716 13764 13794
subst 13715 13716 13391 13746 13795
refl 518
law 13797
subst 13714 516 13391 13796 13798
subst 13389 13707 13392 13712 13799
subst 13389 13392 13321 13706 13800
refl 519
law 13802
subst 13388 518 13321 13801 13803
subst 12911 13322 12922 13387 13804
subst 12911 12922 523 13317 13805
gen 13806
gen 13807
gen 13808
gen 13809
mp 528 12907 13810
intro 13811
imp 495 11685
all 13813
imp 13814 89
all 13815
imp 13816 89
imp 204 13817
all 13818
spec 13818 1 1826
mp 92 13820 4661
intro 13821
imp 375 11685
all 13823
imp 13824 89
all 13825
imp 13826 89
imp 451 13827
imp 13818 13828
all 13829
imp 4341 506
all 13831
imp 13832 89
all 13833
imp 13834 89
imp 97 13835
ind 13818
* 6 112
s 13838
* 13839 1
* 253 0
s 13841
= 13840 13842
imp 13843 89
all 13844
imp 13845 89
imp 4341 13846
all 13847
spec 13833 0 1826
mp 13848 13849 4369
intro 13850
intro 13851
mp 13836 13837 13852
spec 10887 5 10888
mp 102 13854 10890
mp 451 13855 1826
mp 204 1826 13856
= 7 633
imp 13858 89
all 13859
imp 13860 89
* 10369 17
s 13862
= 11695 13863
imp 13864 89
all 13865
imp 13866 89
imp 13861 13867
all 13868
imp 13869 89
all 13870
imp 13871 89
* 456 5
= 13873 11891
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
all 13878
= 113 112
imp 13880 89
all 13881
imp 13882 89
* 586 5
= 13884 11902
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 5195 13891
imp 11830 13892
imp 10367 13893
imp 10364 13894
imp 9922 2625
imp 317 13896
all 13897
* 757 5
s 11927
= 13899 13900
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 451 13907
imp 10494 13908
imp 13898 13909
imp 10413 13910
all 13911
= 304 591
imp 13913 89
all 13914
imp 13915 89
imp 436 3257
imp 317 13917
all 13918
* 790 5
* 9632 1
s 13921
= 13920 13922
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 451 13929
imp 447 13930
imp 13919 13931
imp 13916 13932
all 13933
all 13934
spec 472 112 1826
spec 13935 17 13936
spec 13912 17 13937
spec 13895 5 13938
mp 432 13939 1826
mp 443 13940 1826
spec 92 17 1826
mp 13883 13941 13942
mp 812 13943 1826
= 7 635
imp 13945 89
all 13946
imp 13947 89
* 12032 17
s 13949
= 12064 13950
imp 13951 89
all 13952
imp 13953 89
imp 13948 13954
all 13955
imp 13956 89
all 13957
imp 13958 89
= 7 861
imp 13960 89
all 13961
imp 13962 89
* 10638 1
* 10669 17
s 13965
= 13964 13966
imp 13967 89
all 13968
imp 13969 89
imp 13963 13970
all 13971
imp 13972 89
all 13973
imp 13974 89
* 127 13950
+ 13976 17
* 12032 13977
s 13978
= 12064 13979
imp 13980 89
all 13981
imp 13982 89
imp 13948 13983
all 13984
* 17 11891
+ 13986 1
spec 13973 13987 1826
* 790 1
= 13989 5
imp 13990 89
all 13991
imp 13992 89
s 12141
* 11744 13994
* 112 13994
+ 13996 5
* 10369 13997
s 13998
= 1 13979
* 12032 1
s 14001
* 127 14002
+ 14003 1
* 12032 14004
s 14005
* 12034 14002
= 14006 14007
* 10669 1
s 14009
* 5 14010
+ 14011 1
* 10669 14012
s 14013
* 10669 5
s 14015
* 14016 14010
= 14014 14017
all 14018
spec 483 10369 1826
spec 14019 112 14020
spec 14008 5 14021
refl 13999
law 14023
subst 14000 13999 13995 14022 14024
imp 1756 89
* 12034 13950
= 12064 14027
imp 14028 89
all 14029
imp 14030 89
* 10669 267
s 14032
= 13989 14033
imp 14034 89
all 14035
imp 14036 89
* 14033 5
= 13989 14038
imp 14039 89
all 14040
imp 14041 89
imp 14037 14042
= 11984 17
imp 14044 89
all 14045
imp 14046 89
= 11984 69
imp 14048 89
all 14049
imp 14050 89
imp 14047 14051
all 14052
* 193 584
s 14054
spec 337 14055 1826
spec 14053 11744 14056
spec 14043 13994 14057
= 13964 14033
imp 14059 89
all 14060
imp 14061 89
imp 12061 14062
spec 14063 1 1826
spec 209 127 11632
spec 340 1 1826
spec 339 127 14066
mp 13948 14067 1826
mp 3221 14065 14068
mp 14026 14069 1826
mp 4630 14064 14070
mp 12068 14058 14071
mp 14031 1826 14072
intro 14073
* 10669 112
s 14075
* 14033 14076
= 13964 14077
imp 14078 89
all 14079
imp 14080 89
subst 1931 1 127 1826 2034
* 861 762
s 14083
* 14084 1
= 14085 5
imp 14086 89
all 14087
imp 14088 89
* 13994 11744
= 1 14027
* 12034 1
* 1 12034
= 14092 14093
spec 66 11744 1826
spec 14094 13994 14095
refl 13995
law 14097
subst 14091 13995 14090 14096 14098
* 9602 1
= 14100 13950
imp 14101 89
all 14102
imp 14103 89
= 14085 14076
imp 14105 89
all 14106
imp 14107 89
* 14076 5
= 14085 14109
imp 14110 89
all 14111
imp 14112 89
imp 14108 14113
* 1281 795
s 14115
* 14116 1
= 14117 17
imp 14118 89
all 14119
imp 14120 89
= 14117 69
imp 14122 89
all 14123
imp 14124 89
imp 14121 14125
all 14126
spec 337 9573 1826
spec 14127 13994 14128
spec 14114 11744 14129
* 9573 17
= 14131 13994
spec 14102 17 1826
mp 14132 14133 1826
intro 14134
mp 14104 14130 14135
subst 14089 14090 13995 14099 14136
subst 14081 127 1 14082 14137
mp 14031 1826 14138
intro 14139
mp 14026 14074 14140
intro 14141
dne 14142
subst 13993 13995 13999 14025 14143
intro 14144
gen 14145
mp 13985 13988 14146
intro 14147
mp 13975 1826 14148
intro 14149
gen 14150
mp 13876 1826 14151
intro 14152
dne 14153
mp 13959 1826 14154
intro 14155
gen 14156
mp 13879 13944 14157
intro 14158
dne 14159
mp 13872 1826 14160
intro 14161
gen 14162
mp 13816 13857 14163
intro 14164
dne 14165
intro 14166
intro 14167
gen 14168
mp 13830 13853 14169
mp 13819 13822 14170
intro 14171
intro 14172
gen 14173
gen 14174
mp 515 13812 14175
intro 14176
* 17 5266
+ 14178 5
* 112 14179
s 14180
= 14181 1
* 17 17
* 5 14183
* 1 14184
+ 1364 4947
+ 14185 14186
+ 51 14187
s 421
* 14189 5266
= 1 14190
= 14190 1
+ 51 4947
+ 51 1364
* 14193 14194
+ 51 5835
* 14196 5301
= 14197 1
+ 14185 4947
+ 14194 14199
* 5 12915
+ 14201 5835
+ 5301 14202
= 14203 1
+ 1364 14199
+ 51 14205
+ 5300 14202
+ 51 14207
= 14208 304
+ 14201 1
+ 5300 14210
+ 5300 1
+ 14201 14212
= 14211 14213
+ 5305 8
+ 5 5306
= 14215 14216
all 14217
spec 34 1364 1826
spec 14218 14185 14219
spec 14214 4947 14220
refl 14206
law 14222
subst 14209 14205 14187 14221 14223
+ 5301 1
+ 51 14212
= 14225 14226
+ 5475 1
= 14228 13722
all 14229
spec 23 51 1826
spec 14230 1364 14231
spec 14227 14199 14232
subst 14204 14206 14188 14224 14233
* 51 14194
* 4947 14194
+ 14235 14236
* 51 5301
* 5835 5301
+ 14238 14239
= 14240 1
+ 14194 14236
+ 5301 14239
= 14243 14225
= 14239 1
+ 4947 14185
+ 5835 1
+ 1 5835
= 14247 14248
spec 15 4947 1826
spec 14249 14185 14250
* 4947 1364
+ 13216 14252
* 5835 51
* 5835 5300
+ 14254 14255
= 14256 1
+ 4947 14252
+ 5835 14255
= 14259 14247
= 14255 1
* 1 14183
* 5 14262
* 5 12914
* 17 14264
= 14265 1
* 64 14183
spec 13225 14183 13226
* 59 14183
* 69 12914
* 1 12914
= 14270 14271
= 70 1364
spec 66 5 1826
spec 14273 1 14274
refl 14269
law 14276
subst 14272 59 64 14275 14277
= 1 14270
spec 6394 1 6395
spec 84 14183 14280
subst 14279 14269 14263 14281 14277
subst 14266 14269 14267 14278 14282
subst 14266 14267 14185 14268 14283
* 17 1364
* 5 14285
* 112 5300
* 17 14287
= 14288 70
= 14287 1
* 1364 17
* 5300 1
* 5 326
= 14292 14293
spec 85 17 4972
spec 14294 17 14295
* 70 17
* 148 112
= 14298 1043
= 326 1043
spec 66 17 1826
spec 14300 1 14301
refl 14297
law 14303
subst 14299 70 1364 14302 14304
= 1 14298
spec 13155 1 13156
spec 6393 17 14307
subst 14306 14297 14285 14308 14304
subst 14290 14297 14291 14305 14309
subst 14290 14291 14262 14296 14310
refl 14286
law 14312
subst 14289 14285 14262 14311 14313
* 17 326
= 13243 14315
spec 6394 17 6395
spec 14316 1364 14317
subst 14261 14286 14263 14314 14318
subst 14261 14263 14185 14284 14319
refl 14258
law 14321
subst 14260 14252 14185 14320 14322
+ 1 14255
= 14256 14324
spec 53 4947 1826
refl 14253
law 14327
subst 14325 13216 4947 14326 14328
subst 14257 14258 14246 14323 14329
* 5835 304
+ 14254 13243
= 14331 14332
* 2086 8
+ 6378 13152
= 14334 14335
all 14336
spec 74 4947 1826
spec 14337 51 14338
spec 14333 1364 14339
subst 14245 14253 14246 14330 14340
subst 14245 14246 14199 14251 14341
refl 14242
law 14343
subst 14244 14236 14199 14342 14344
+ 1 14239
= 14240 14346
= 14238 1
* 51 51
* 51 1364
+ 14349 14350
* 51 5300
+ 14349 14352
= 14353 1
+ 51 14350
+ 51 14352
= 14356 304
spec 56 1364 1826
refl 14355
law 14359
subst 14357 14350 1364 14358 14360
+ 1 14352
= 14353 14362
spec 56 51 1826
refl 14351
law 14365
subst 14363 14349 51 14364 14366
subst 14354 14355 14194 14361 14367
* 51 304
+ 14349 55
= 14369 14370
spec 13691 51 13692
spec 14371 1364 14372
subst 14348 14351 14194 14368 14373
refl 14237
law 14375
subst 14347 14235 14194 14374 14376
subst 14241 14242 14200 14345 14377
* 14196 1
+ 55 13243
= 14379 14380
spec 5479 4947 5480
spec 14381 14194 14382
subst 14198 14237 14200 14378 14383
subst 14198 14200 14188 14234 14384
* 14193 474
* 14196 5266
= 14387 14379
= 5266 1
+ 1364 51
+ 1 5300
= 14212 14391
spec 15 1364 1826
spec 14392 51 14393
s 1364
= 1 5304
= 5304 1
+ 1364 0
s 14398
= 5325 193
add0 1364
law 14401
refl 14399
law 14403
subst 14400 14398 1364 14402 14404
addS 1364 0
law 14406
subst 14397 14399 14395 14405 14407
refl 14390
law 14409
subst 14396 14390 14395 14408 14410
= 5266 193
refl 474
law 14413
subst 14412 70 1364 14302 14414
subst 14389 14395 14390 14411 14415
subst 14389 14390 14194 14394 14416
refl 14386
law 14418
subst 14388 474 14194 14417 14419
* 1 5266
= 14190 14421
= 14189 1
+ 4947 51
spec 14249 51 14250
s 4947
+ 5835 51
= 1 14427
= 14427 1
+ 4947 0
s 14430
+ 5835 0
s 14432
= 14433 193
add0 4947
law 14435
refl 14431
law 14437
subst 14434 14430 4947 14436 14438
addS 4947 0
law 14440
subst 14429 14431 14426 14439 14441
refl 14424
law 14443
subst 14428 14424 14426 14442 14444
= 14189 193
spec 14300 5 14301
refl 479
law 14448
subst 14446 69 4947 14447 14449
subst 14423 14426 14424 14445 14450
subst 14423 14424 14193 14425 14451
refl 480
law 14453
subst 14422 479 14193 14452 14454
subst 14192 14386 14195 14420 14455
subst 14192 14195 14188 14385 14456
subst 14191 480 14188 14457 14454
+ 14187 51
+ 5300 5835
+ 14201 14460
+ 14461 51
= 14462 1
+ 51 14186
+ 14185 14464
+ 14201 304
+ 51 14210
= 14466 14467
* 17 12936
+ 14469 8
+ 14469 1
+ 5 14471
= 14470 14472
all 14473
spec 34 14185 1826
spec 14474 51 14475
spec 14468 14186 14476
+ 14186 51
+ 14185 14478
+ 14460 51
+ 14201 14480
= 14481 14210
= 14480 1
+ 1364 14193
+ 5300 304
= 14485 14226
spec 14218 51 14219
spec 14486 4947 14487
+ 1364 14424
+ 5300 14427
= 14490 14212
refl 14489
law 14492
subst 14491 14424 14193 14425 14493
+ 14460 1
+ 5300 14247
= 14495 14496
+ 5305 5
+ 14498 1
= 14499 14215
all 14500
spec 23 1364 1826
spec 14501 4947 14502
spec 14497 51 14503
subst 14483 14489 14484 14494 14504
subst 14483 14484 14464 14488 14505
refl 14479
law 14507
subst 14482 14478 14464 14506 14508
+ 14461 1
+ 14201 14495
= 14510 14511
+ 14469 5
+ 14513 1
= 14514 14470
all 14515
spec 23 14185 1826
spec 14516 14186 14517
spec 14512 51 14518
subst 14463 14479 14465 14509 14519
subst 14463 14465 14188 14477 14520
s 14187
= 1 14462
+ 14187 0
s 14524
+ 14461 0
s 14526
= 14527 193
add0 14187
law 14529
refl 14525
law 14531
subst 14528 14524 14187 14530 14532
addS 14187 0
law 14534
subst 14463 14525 14522 14533 14535
refl 14459
law 14537
subst 14523 14459 14522 14536 14538
= 14181 193
= 14180 1
* 1 4947
+ 14542 5
+ 1 14543
* 17 14544
* 5 5835
+ 14546 17
+ 5 14547
* 112 14548
= 14549 1
* 17 14543
+ 70 14551
* 112 14547
+ 148 14553
= 14554 1
+ 1364 14551
+ 5300 14553
= 14557 14212
= 14553 1
* 17 14542
+ 14560 69
* 112 14546
+ 14562 421
= 14563 1
+ 14185 69
+ 14201 421
= 14566 14210
refl 14565
law 14568
subst 14567 69 4947 14447 14569
+ 1 421
= 14563 14571
= 14562 1
* 17 4947
* 1 14574
* 5 13588
= 14576 59
= 13588 1
* 4947 17
spec 14316 17 14317
* 69 17
= 13594 1043
refl 14581
law 14583
subst 14582 69 4947 14447 14584
= 1 13594
* 112 70
= 1220 14587
spec 13155 5 13156
spec 14588 17 14589
subst 14586 14581 14574 14590 14584
subst 14578 14581 14579 14585 14591
subst 14578 14579 14184 14580 14592
refl 14575
law 14594
subst 14577 14574 14184 14593 14595
* 1364 4947
spec 14294 4947 14295
* 70 4947
* 148 5835
= 14600 12913
refl 14599
law 14602
subst 14601 70 1364 14302 14603
= 1 14600
spec 6393 4947 14307
subst 14605 14599 14560 14606 14603
subst 14573 14599 14597 14604 14607
subst 14573 14597 14575 14598 14608
subst 14573 14575 14185 14596 14609
refl 14561
law 14611
subst 14572 14560 14185 14610 14612
subst 14564 14565 14199 14570 14613
+ 14546 1
* 112 14615
+ 14562 326
= 14616 14617
spec 13125 14542 13126
spec 14618 5 14619
subst 14559 14561 14199 14614 14620
refl 14556
law 14622
subst 14558 14551 14199 14621 14623
+ 1 14553
= 14554 14625
refl 14552
law 14627
subst 14626 70 1364 14302 14628
subst 14555 14556 14205 14624 14629
spec 13125 1 13126
spec 12331 14543 14631
subst 14550 14552 14205 14630 14632
subst 14550 14205 14187 14221 14633
= 14180 326
= 14179 1
+ 14543 1
+ 14547 5
= 14638 1
+ 14542 13
+ 14546 8
+ 5 14615
= 14641 14642
* 17 2086
+ 14644 8
+ 14644 1
+ 5 14646
= 14645 14647
all 14648
spec 34 14542 1826
spec 14649 1 14650
spec 14643 5 14651
+ 14542 8
+ 14546 18
= 14654 14615
refl 14653
law 14656
subst 14655 8 13 12513 14657
+ 14547 1
+ 14546 25
= 14659 14660
+ 14644 5
+ 14662 1
= 14663 14645
all 14664
spec 23 14542 1826
spec 14665 5 14666
spec 14661 1 14667
subst 14639 14653 14640 14658 14668
subst 14639 14640 14544 14652 14669
= 14179 13
= 14178 1
* 5 14194
* 17 5301
= 14674 1
+ 5 14542
spec 11658 14542 11659
* 5 1364
+ 12315 14678
* 17 5300
+ 12318 14680
= 14681 1
+ 5 14678
+ 17 14680
= 14684 25
= 14680 1
* 64 17
spec 13225 17 13226
* 59 17
* 69 112
= 14690 1043
refl 14689
law 14692
subst 14691 59 64 14275 14693
= 1 14690
spec 84 17 14280
subst 14695 14689 14678 14696 14693
subst 14686 14689 14687 14694 14697
subst 14686 14687 14542 14688 14698
refl 14683
law 14700
subst 14685 14678 14542 14699 14701
+ 1 14680
= 14681 14703
refl 14679
law 14705
subst 14704 12315 5 6996 14706
subst 14682 14683 14676 14702 14707
spec 12347 1364 12348
subst 14675 14679 14676 14708 14709
subst 14675 14676 14543 14677 14710
= 14178 70
refl 475
law 14713
subst 14712 474 14194 14417 14714
subst 14672 14673 14543 14711 14715
refl 476
law 14717
subst 14671 475 14543 14716 14718
subst 14636 14637 14544 14670 14719
refl 477
law 14721
subst 14635 476 14544 14720 14722
subst 14541 14545 14187 14634 14723
refl 478
law 14725
subst 14540 477 14187 14724 14726
subst 14182 14522 14459 14539 14727
subst 14182 14459 14188 14521 14728
subst 14182 14188 480 14458 14729
gen 14730
gen 14731
gen 14732
mp 484 14177 14733
intro 14734
* 8955 5
* 9573 1
s 14737
= 14736 14738
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
all 14743
imp 14744 89
= 58 267
imp 14746 89
all 14747
spec 10366 193 1826
spec 308 1 1826
mp 308 14749 14750
= 113 127
imp 14752 89
all 14753
imp 14754 89
imp 707 186
imp 10217 14756
spec 4358 17 4359
spec 14757 112 14758
+ 193 5
= 14760 17
spec 493 5 1826
+ 6 17
= 14763 1
+ 51 13
+ 168 5
= 1 14766
= 14766 1
+ 7258 5
= 14769 1
+ 51 18
= 14771 304
refl 13722
law 14773
subst 14772 8 13 12513 14774
+ 7258 1
+ 51 25
= 14776 14777
spec 14230 5 14231
spec 14778 1 14779
subst 14770 13722 14765 14775 14780
= 14766 13
= 168 1
spec 11658 51 11659
= 1 7285
= 7285 1
= 7292 193
add0 5
law 14788
refl 4532
law 14790
subst 14787 4531 5 14789 14791
addS 5 0
law 14793
subst 14786 4532 6 14792 14794
refl 4526
law 14796
subst 14785 4526 6 14795 14797
subst 14783 4526 5475 14784 14798
refl 7
law 14800
subst 14782 6 5475 14799 14801
subst 14768 14228 14765 14781 14802
subst 14767 7 14765 14803 14801
+ 304 5
spec 14230 1 14231
spec 14229 5 14806
= 14763 42
refl 14760
law 14809
subst 14808 193 304 4552 14810
subst 14764 14805 14765 14807 14811
subst 14764 14765 7 14804 14812
subst 14764 7 17 1826 14813
mp 14761 14762 14814
intro 14815
mp 495 14759 14816
mp 14755 14817 1826
mp 5195 14751 14818
* 10516 5
s 14100
= 14820 14821
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
* 8955 1
* 8954 8954
* 8954 14830
s 14831
= 14829 14832
imp 14833 89
all 14834
= 304 8954
imp 14836 89
all 14837
imp 14838 89
spec 419 452 1826
= 304 640
imp 14841 89
all 14842
imp 14843 89
imp 317 14844
imp 11838 14845
spec 324 168 1826
spec 14846 267 14847
mp 11834 14848 11869
mp 10413 14849 1826
mp 14839 14840 14850
* 635 762
s 14852
* 14853 5
s 14085
= 14854 14855
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
* 633 10515
* 5225 14863
+ 14864 5
* 10516 14865
= 14866 14821
imp 14867 89
all 14868
imp 14869 89
* 371 8954
* 5265 14871
+ 14872 1
spec 14860 14873 1826
* 8955 14873
* 9573 14872
s 14876
= 14875 14877
spec 14868 14872 1826
= 14866 1
* 8955 14872
+ 14881 14829
* 10516 14864
+ 14883 14820
= 14884 1
+ 14881 14832
* 10515 10515
* 10515 14887
s 14888
+ 14883 14889
= 14890 1
* 585 14872
s 14892
+ 14881 14893
* 9511 14864
s 14895
+ 14883 14896
= 14897 1
+ 8955 585
* 14899 14872
s 14900
+ 10516 9511
* 14902 14864
s 14903
* 1 14864
s 14905
= 14904 14906
= 1 9602
= 9602 1
+ 371 168
* 14910 584
s 14911
+ 633 371
* 14913 591
s 14914
= 14915 1
+ 8954 585
s 14917
= 1 14902
+ 10516 1
+ 10515 1
s 14921
= 14920 14922
spec 11 8954 1826
spec 14923 585 14924
refl 14899
law 14926
subst 14919 14899 14918 14925 14927
= 14915 193
* 14913 1
+ 643 376
= 14930 14931
+ 635 5
* 14933 1
+ 11112 59
= 14934 14935
all 14936
spec 80 371 1826
spec 14937 168 14938
spec 14932 584 14939
refl 14912
law 14941
subst 14929 14911 14917 14940 14942
subst 14916 14918 14899 14928 14943
s 4962
= 9602 14945
+ 371 17
s 14947
= 1 14913
addS 371 17
law 14950
refl 14910
law 14952
subst 14949 14910 14948 14951 14953
= 635 193
+ 633 112
= 1 14956
refl 14947
law 14958
subst 14957 14947 127 1826 14959
refl 633
law 14961
subst 14955 127 14947 14960 14962
subst 12484 14948 14910 14954 14963
refl 9573
law 14965
subst 14946 633 14910 14964 14966
subst 14909 14912 14899 14944 14967
subst 14908 9573 14899 14968 14966
refl 14901
law 14970
subst 14907 14899 9573 14969 14971
+ 14881 14892
s 14973
+ 14883 14895
s 14975
= 14976 193
= 1 14903
* 14902 1
* 10516 1
* 9511 1
+ 14980 14981
= 14979 14982
+ 14853 5
* 14984 1
* 14853 1
+ 14986 59
= 14985 14987
all 14988
spec 80 8955 1826
spec 14989 585 14990
spec 14983 14872 14991
refl 14900
law 14993
subst 14978 14900 14973 14992 14994
refl 14974
law 14996
subst 14977 14973 14900 14995 14997
addS 14881 14892
law 14999
subst 14898 14974 14901 14998 15000
subst 14898 14901 14877 14972 15001
+ 14883 193
= 14890 15003
= 1 14895
= 14895 1
* 168 5265
* 584 14871
* 15007 15008
* 591 14863
* 1 15010
= 15011 14888
* 371 5225
= 1 15013
= 15013 1
* 168 5
* 371 15016
* 371 17
* 633 15018
= 15019 643
refl 15017
law 15021
subst 15020 15016 584 1826 15022
+ 14546 5300
+ 4947 15024
+ 5 15025
= 1 15019
= 15019 1
+ 5 4947
* 5451 15029
* 5453 12917
= 15031 1
+ 15029 15024
+ 12917 1
+ 17 14247
= 15034 15035
spec 12222 4947 12223
spec 15036 15024 15037
* 51 15029
* 112 15029
+ 15039 15040
* 51 12917
* 127 12917
+ 15042 15043
= 15044 1
+ 15029 15040
+ 12917 15043
= 15047 15034
= 15043 1
+ 5300 14546
spec 5308 14546 5309
* 112 4947
+ 148 15052
* 127 5835
+ 146 15054
= 15055 1
+ 5300 15052
+ 5305 15054
= 15058 5306
= 15054 1
* 5 421
* 17 6366
= 15062 70
refl 15061
law 15064
subst 15063 421 5835 13295 15065
* 5300 17
spec 6390 17 6396
* 148 17
* 146 112
= 15070 1043
refl 15069
law 15072
subst 15071 148 5300 5314 15073
= 1 15070
spec 6405 17 6411
subst 15075 15069 15052 15076 15073
subst 15060 15069 15067 15074 15077
subst 15060 15067 15061 15068 15078
subst 15060 15061 14546 15066 15079
refl 15057
law 15081
subst 15059 15052 14546 15080 15082
+ 1 15054
= 15055 15084
refl 15053
law 15086
subst 15085 148 5300 5314 15087
subst 15056 15057 15050 15083 15088
* 127 25
+ 146 1413
= 15090 15091
* 267 8
+ 4595 1268
= 15093 15094
all 15095
spec 74 112 1826
spec 15096 5 15097
spec 15092 4947 15098
subst 15049 15053 15050 15089 15099
subst 15049 15050 15024 15051 15100
refl 15046
law 15102
subst 15048 15040 15024 15101 15103
+ 1 15043
= 15044 15105
= 15042 1
* 51 4947
+ 233 15108
+ 4500 13667
= 15110 1
+ 5 15108
+ 17 13667
= 15113 25
spec 56 4947 1826
refl 15112
law 15116
subst 15114 15108 4947 15115 15117
+ 1 13667
= 15110 15119
refl 15109
law 15121
subst 15120 233 5 5467 15122
subst 15111 15112 15029 15118 15123
spec 13687 4947 13693
subst 15107 15109 15029 15124 15125
refl 15041
law 15127
subst 15106 15039 15029 15126 15128
subst 15045 15046 15033 15104 15129
spec 5474 15029 5481
subst 15032 15041 15033 15130 15131
subst 15032 15033 15026 15038 15132
* 5451 15016
* 5453 15018
= 15135 5472
= 15018 1
* 7258 5
* 5451 17
= 15139 1
+ 233 69
+ 4500 421
= 15142 1
+ 5 69
+ 17 421
= 15145 25
refl 15144
law 15147
subst 15146 69 4947 14447 15148
= 15142 14571
refl 15141
law 15151
subst 15150 233 5 5467 15152
subst 15143 15144 15029 15149 15153
= 13767 13770
spec 5479 17 5480
spec 15155 5 15156
subst 15140 15141 15029 15154 15157
= 15018 1364
refl 15016
law 15160
subst 15159 168 7258 7303 15161
subst 15137 15138 15029 15158 15162
refl 15134
law 15164
subst 15136 15016 15029 15163 15165
* 1 15018
= 15019 15167
subst 15168 371 5451 5510 15022
subst 15028 15134 15030 15166 15169
subst 15028 15030 15026 15133 15170
subst 15027 15017 15026 15171 15022
* 7258 5448
+ 17 5305
* 5451 15174
= 15175 1
+ 4947 14546
+ 5448 15177
+ 5835 14644
+ 15174 15179
= 15180 1
+ 5300 15177
+ 5 15182
+ 5305 15179
+ 17 15184
= 15185 25
= 15184 1
+ 4947 15050
+ 5305 14644
+ 5835 15189
= 15190 14247
refl 15188
law 15192
subst 15191 15050 15024 15051 15193
+ 5305 14247
+ 5835 5306
= 15195 15196
+ 869 8
+ 869 1
+ 5 15199
= 15198 15200
all 15201
spec 34 5300 1826
spec 15202 4947 15203
spec 15197 14546 15204
subst 15187 15188 15025 15194 15205
refl 15183
law 15207
subst 15186 15182 15025 15206 15208
+ 15174 1
+ 17 5306
= 15210 15211
spec 12222 5300 12223
spec 15212 15177 15213
subst 15181 15183 15026 15209 15214
* 51 5448
* 17 5448
+ 15216 15217
* 51 15174
* 112 15174
+ 15219 15220
= 15221 1
+ 5448 15217
+ 15174 15220
= 15224 15210
= 15220 1
+ 69 14680
* 112 5305
+ 421 15228
= 15229 1
+ 4947 14680
+ 5835 15228
= 15232 14247
= 15228 1
* 4947 112
spec 14316 112 14317
* 421 127
= 15237 2834
refl 14690
law 15239
subst 15238 69 4947 14447 15240
= 1 15237
spec 14588 112 14589
subst 15242 14690 14680 15243 15240
subst 15234 14690 15235 15241 15244
subst 15234 15235 14546 15236 15245
refl 15231
law 15247
subst 15233 14680 14546 15246 15248
+ 1 15228
= 15229 15250
refl 15227
law 15252
subst 15251 69 4947 14447 15253
subst 15230 15231 15177 15249 15254
* 112 25
+ 421 326
= 15256 15257
spec 13125 5 13126
spec 15258 5300 15259
subst 15226 15227 15177 15255 15260
refl 15223
law 15262
subst 15225 15217 15177 15261 15263
+ 1 15220
= 15221 15265
= 15219 1
+ 233 14352
* 51 5305
+ 4500 15269
= 15270 1
+ 5 14352
+ 17 15269
= 15273 25
spec 56 5300 1826
refl 15272
law 15276
subst 15274 14352 5300 15275 15277
+ 1 15269
= 15270 15279
refl 15268
law 15281
subst 15280 233 5 5467 15282
subst 15271 15272 5448 15278 15283
spec 13687 5300 13693
subst 15267 15268 5448 15284 15285
refl 15218
law 15287
subst 15266 15216 5448 15286 15288
subst 15222 15223 15178 15264 15289
spec 15155 5448 15156
subst 15176 15218 15178 15290 15291
subst 15176 15178 15026 15215 15292
* 7258 5265
* 5451 5225
= 15295 13767
refl 15294
law 15297
subst 15296 5265 5448 5514 15298
* 1 5225
= 15013 15300
refl 15007
law 15302
subst 15301 168 7258 7303 15303
subst 15015 15294 15173 15299 15304
subst 15015 15173 15026 15293 15305
subst 15015 15026 15017 15172 15306
subst 15015 15017 8954 15023 15307
subst 15014 15007 8954 15308 15303
* 10515 1
= 15310 14888
= 1 15010
= 15010 1
* 584 371
* 15314 8954
* 591 633
* 15316 10515
* 1 10515
= 15317 15318
spec 4963 371 4964
refl 15315
law 15321
subst 15319 15314 8954 15320 15322
= 1 15317
* 15316 1
* 591 643
= 15325 15326
spec 4991 371 4992
spec 15327 8954 15328
subst 15324 15315 15008 15329 15322
subst 15313 15315 14830 15323 15330
refl 15008
law 15332
subst 15312 15008 14830 15331 15333
refl 14831
law 15335
subst 15311 14830 15008 15334 15336
subst 15012 8954 15007 15309 15337
* 5225 1
* 9511 15339
* 15013 2225
= 15340 15341
* 9557 59
* 640 2453
= 15343 15344
all 15345
* 7889 59
* 1016 70
= 15347 15348
all 15349
all 15350
spec 427 168 1826
spec 15351 584 15352
spec 15346 5265 15353
spec 15342 14871 15354
subst 15006 15009 14831 15338 15355
refl 14892
law 15357
subst 15005 14892 14831 15356 15358
refl 14886
law 15360
subst 15004 14831 14892 15359 15361
subst 14891 14894 14877 15002 15362
+ 14883 1
= 14884 15364
refl 14882
law 15366
subst 15365 14829 14832 1826 15367
subst 14885 14886 14877 15363 15368
+ 14864 1
* 10516 15370
+ 14883 14980
= 15371 15372
* 14853 8
+ 14854 14986
= 15374 15375
all 15376
spec 74 8955 1826
spec 15377 14872 15378
spec 15373 1 15379
subst 14880 14882 14877 15369 15380
mp 14878 14879 15381
intro 15382
mp 14870 14874 15383
intro 15384
mp 14862 1826 15385
intro 15386
gen 15387
mp 14835 14851 15388
intro 15389
dne 15390
mp 14828 1826 15391
intro 15392
gen 15393
mp 14748 14819 15394
intro 15395
dne 15396
mp 14745 1826 15397
intro 15398
gen 15399
mp 450 1826 15400
intro 15401
dne 15402
intro 15403
intro 15404
intro 15405
intro 15406
gen 15407
gen 15408
gen 15409
gen 15410
mp 473 14735 15411
intro 15412
* 6366 69
= 15414 1
* 112 83
* 112 69
* 127 15417
= 15418 1
* 112 13224
* 146 148
= 1 15421
spec 6405 70 6411
refl 423
law 15424
subst 15422 423 15420 15423 15425
= 15418 1413
= 15417 1
* 17 148
= 1 15429
= 15429 1
= 15429 70
refl 13224
law 15433
subst 15432 70 1364 14302 15434
subst 15431 14678 14542 14699 15435
subst 15430 13224 14542 15436 15434
* 17 64
= 15052 1
* 1 69
= 15061 59
refl 15440
law 15442
subst 15441 69 4947 14447 15443
* 1364 5
spec 14294 5 14295
* 70 5
= 15069 1364
refl 15447
law 15449
subst 15448 70 1364 14302 15450
= 1 15069
spec 6393 5 14307
subst 15452 15447 15438 15453 15450
subst 15439 15447 15445 15451 15454
subst 15439 15445 15440 15446 15455
subst 15439 15440 14542 15444 15456
= 15417 326
refl 83
law 15459
subst 15458 59 64 14275 15460
subst 15428 15438 14542 15457 15461
subst 15428 14542 13224 15437 15462
refl 15416
law 15464
subst 15427 83 13224 15463 15465
subst 15419 15420 423 15426 15466
spec 13603 59 13604
subst 15415 15416 423 15467 15468
gen 15469
gen 15470
gen 15471
gen 15472
mp 428 15413 15473
intro 15474
spec 410 1 1826
mp 317 15476 1826
* 168 1
* 17 14183
s 15479
= 15478 15480
imp 15481 89
all 15482
imp 15483 89
s 59
* 6 15485
= 15486 414
spec 15482 15485 1826
s 64
* 193 15489
* 1 1
* 1 15491
s 15492
= 15490 15493
subst 1509 5 193 1826 3616
* 6 5
s 15496
* 9190 15497
= 15498 1
+ 15491 15492
+ 15491 15500
+ 15491 15501
+ 1 15502
+ 1 15503
+ 1 15504
+ 51 15505
+ 51 15506
* 193 193
* 193 15508
s 15509
* 6 6
* 6 15511
s 15512
= 1 15513
= 15513 1
+ 15506 51
+ 412 413
+ 412 15517
+ 412 15518
+ 5 15519
+ 5 15520
+ 5 15521
+ 51 15522
+ 15523 51
= 15524 1
+ 15505 51
+ 51 15526
+ 15522 51
+ 51 15528
= 15529 304
= 15528 1
+ 51 15504
+ 1 15532
spec 13723 15504 13725
+ 15504 51
+ 1 15535
+ 15521 51
+ 5 15537
= 15538 8
= 15537 1
+ 51 15503
+ 1 15541
spec 13723 15503 13725
+ 15503 51
+ 1 15544
+ 15520 51
+ 5 15546
= 15547 8
= 15546 1
+ 51 15502
+ 1 15550
spec 13723 15502 13725
+ 15502 51
+ 1 15553
+ 15519 51
+ 5 15555
= 15556 8
= 15555 1
+ 51 15501
+ 15491 15559
+ 412 304
+ 412 1
+ 51 15562
= 15561 15563
+ 14183 8
+ 14183 1
+ 5 15566
= 15565 15567
all 15568
spec 34 15491 1826
spec 15569 51 15570
spec 15564 15501 15571
+ 15501 51
+ 15491 15573
+ 15518 51
+ 412 15575
= 15576 15562
= 15575 1
+ 51 15500
+ 15491 15579
spec 15564 15500 15571
+ 15500 51
+ 15491 15582
+ 15517 51
+ 412 15584
= 15585 15562
= 15584 1
+ 51 15492
+ 15491 15588
spec 15564 15492 15571
+ 15492 51
+ 15491 15591
+ 413 51
+ 412 15593
= 15594 15562
+ 413 1
+ 1 413
= 15596 15597
spec 15 15492 1826
spec 15598 51 15599
refl 15592
law 15601
subst 15595 15591 15588 15600 15602
+ 15517 1
+ 412 15596
= 15604 15605
+ 14183 5
+ 15607 1
= 15608 15565
all 15609
spec 23 15491 1826
spec 15610 15492 15611
spec 15606 51 15612
subst 15587 15592 15589 15603 15613
subst 15587 15589 15579 15590 15614
refl 15583
law 15616
subst 15586 15582 15579 15615 15617
+ 15518 1
+ 412 15604
= 15619 15620
spec 15610 15500 15611
spec 15621 51 15622
subst 15578 15583 15580 15618 15623
subst 15578 15580 15559 15581 15624
refl 15574
law 15626
subst 15577 15573 15559 15625 15627
+ 15519 1
+ 412 15619
= 15629 15630
spec 15610 15501 15611
spec 15631 51 15632
subst 15558 15574 15560 15628 15633
subst 15558 15560 15550 15572 15634
refl 15554
law 15636
subst 15557 15553 15550 15635 15637
+ 15520 1
+ 5 15629
= 15639 15640
spec 22 15502 12264
spec 15641 51 15642
subst 15549 15554 15551 15638 15643
subst 15549 15551 15541 15552 15644
refl 15545
law 15646
subst 15548 15544 15541 15645 15647
+ 15521 1
+ 5 15639
= 15649 15650
spec 22 15503 12264
spec 15651 51 15652
subst 15540 15545 15542 15648 15653
subst 15540 15542 15532 15543 15654
refl 15536
law 15656
subst 15539 15535 15532 15655 15657
+ 15522 1
+ 5 15649
= 15659 15660
spec 22 15504 12264
spec 15661 51 15662
subst 15531 15536 15533 15658 15663
subst 15531 15533 15506 15534 15664
refl 15527
law 15666
subst 15530 15526 15506 15665 15667
+ 15523 1
+ 51 15659
= 15669 15670
spec 14230 15505 14231
spec 15671 51 15672
subst 15525 15527 15507 15668 15673
s 15506
= 1 15524
+ 15506 0
s 15677
+ 15523 0
s 15679
= 15680 193
add0 15506
law 15682
refl 15678
law 15684
subst 15681 15677 15506 15683 15685
addS 15506 0
law 15687
subst 15525 15678 15675 15686 15688
refl 15516
law 15690
subst 15676 15516 15675 15689 15691
= 15513 193
= 15512 1
+ 1 15491
+ 1 15695
+ 51 15696
* 304 15697
+ 5 412
+ 5 15699
+ 51 15700
* 5475 15701
= 15702 1
+ 1 15501
+ 15697 15704
+ 5 15518
+ 15701 15706
= 15707 1
+ 15696 15704
+ 51 15709
+ 15700 15706
+ 51 15711
= 15712 304
= 15711 1
+ 15695 15704
+ 1 15715
+ 15699 15706
+ 5 15717
= 15718 8
= 15717 1
+ 15491 15704
+ 1 15721
+ 412 15706
+ 5 15723
= 15724 8
+ 412 8
+ 5 15562
= 15726 15727
spec 15569 1 15570
spec 15728 15501 15729
refl 15722
law 15731
subst 15725 15721 15503 15730 15732
+ 15699 1
= 15734 15727
spec 22 15491 12264
spec 15735 15704 15736
subst 15720 15722 15504 15733 15737
refl 15716
law 15739
subst 15719 15715 15504 15738 15740
+ 15700 1
+ 5 15734
= 15742 15743
spec 22 15695 12264
spec 15744 15704 15745
subst 15714 15716 15505 15741 15746
refl 15710
law 15748
subst 15713 15709 15505 15747 15749
+ 15701 1
+ 51 15742
= 15751 15752
spec 14230 15696 14231
spec 15753 15704 15754
subst 15708 15710 15506 15750 15755
* 51 15697
* 1 15697
+ 15757 15758
* 51 15701
* 5 15701
+ 15760 15761
= 15762 1
+ 15697 15758
+ 15701 15761
= 15765 15751
= 15761 1
* 1 15696
+ 52 15768
* 5 15700
+ 12315 15770
= 15771 1
+ 1 15768
+ 5 15770
= 15774 8
= 15770 1
* 1 15695
+ 15491 15777
* 5 15699
+ 412 15779
= 15780 15562
* 5 8
+ 412 59
= 15782 15783
spec 73 1 12368
spec 15784 15491 15785
refl 15778
law 15787
subst 15781 15777 15500 15786 15788
spec 15784 15695 15785
subst 15776 15778 15501 15789 15790
refl 15773
law 15792
subst 15775 15768 15501 15791 15793
+ 1 15770
= 15771 15795
refl 15769
law 15797
subst 15796 52 1 12376 15798
subst 15772 15773 15704 15794 15799
spec 12383 15696 12384
subst 15767 15769 15704 15800 15801
refl 15764
law 15803
subst 15766 15758 15704 15802 15804
+ 1 15761
= 15762 15806
= 15760 1
* 51 15696
+ 14349 15809
* 51 15700
+ 14349 15811
= 15812 1
+ 51 15809
+ 51 15811
= 15815 304
= 15811 1
* 51 15695
+ 55 15818
* 51 15699
+ 233 15820
= 15821 1
+ 1 15818
+ 5 15820
= 15824 8
= 15820 1
* 51 15491
+ 55 15827
* 51 412
+ 233 15829
= 15830 1
+ 1 15827
+ 5 15829
= 15833 8
spec 56 15491 1826
refl 15832
law 15836
subst 15834 15827 15491 15835 15837
+ 1 15829
= 15830 15839
refl 15828
law 15841
subst 15840 55 1 2085 15842
subst 15831 15832 15695 15838 15843
spec 13691 1 13692
spec 13690 15491 15845
subst 15826 15828 15695 15844 15846
refl 15823
law 15848
subst 15825 15818 15695 15847 15849
+ 1 15820
= 15821 15851
refl 15819
law 15853
subst 15852 55 1 2085 15854
subst 15822 15823 15696 15850 15855
spec 13690 15695 15845
subst 15817 15819 15696 15856 15857
refl 15814
law 15859
subst 15816 15809 15696 15858 15860
+ 1 15811
= 15812 15862
refl 15810
law 15864
subst 15863 14349 51 14364 15865
subst 15813 15814 15697 15861 15866
spec 14371 15696 14372
subst 15808 15810 15697 15867 15868
refl 15759
law 15870
subst 15807 15757 15697 15869 15871
subst 15763 15764 15705 15805 15872
spec 5479 1 5480
spec 5478 15697 15874
subst 15703 15759 15705 15873 15875
subst 15703 15705 15506 15756 15876
* 304 15508
* 5475 15511
= 15879 5476
= 15511 1
* 304 304
* 5475 5475
= 15883 1
+ 304 15695
spec 14229 15695 14806
* 1 304
+ 14369 15887
* 51 5475
* 5 5475
+ 15889 15890
= 15891 1
+ 304 15887
+ 5475 15890
= 15894 14228
= 15890 1
+ 52 15491
+ 12315 412
+ 1 412
= 15898 15899
refl 15897
law 15901
subst 15900 52 1 12376 15902
spec 12383 1 12384
subst 15896 15897 15695 15903 15904
refl 15893
law 15906
subst 15895 15887 15695 15905 15907
+ 1 15890
= 15891 15909
= 15889 1
+ 14349 233
= 15912 1
+ 51 55
+ 51 233
= 15915 304
refl 15914
law 15917
subst 15916 55 1 2085 15918
+ 1 233
= 15912 15920
refl 14370
law 15922
subst 15921 14349 51 14364 15923
subst 15913 15914 304 15919 15924
spec 14371 1 14372
subst 15911 14370 304 15925 15926
refl 15888
law 15928
subst 15910 14369 304 15927 15929
subst 15892 15893 15885 15908 15930
spec 5478 304 15874
subst 15884 15888 15885 15931 15932
subst 15884 15885 15697 15886 15933
* 304 193
* 5475 6
= 15936 5476
refl 15935
law 15938
subst 15937 193 304 4552 15939
* 1 6
= 15511 15941
refl 15508
law 15943
subst 15942 193 304 4552 15944
subst 15881 15935 15882 15940 15945
subst 15881 15882 15697 15934 15946
refl 15878
law 15948
subst 15880 15508 15697 15947 15949
* 1 15511
= 15512 15951
refl 15509
law 15953
subst 15952 193 304 4552 15954
subst 15694 15878 15698 15950 15955
subst 15694 15698 15506 15877 15956
refl 15510
law 15958
subst 15693 15509 15506 15957 15959
subst 15515 15675 15516 15692 15960
subst 15515 15516 15507 15674 15961
subst 15514 15510 15507 15962 15959
+ 51 304
+ 51 15695
* 15964 15965
+ 51 5475
+ 51 15699
* 15967 15968
= 15969 1
+ 1 15704
+ 51 15971
+ 15965 15972
+ 5 15706
+ 51 15974
+ 15968 15975
= 15976 1
+ 15695 15972
+ 51 15978
+ 15699 15975
+ 51 15980
= 15981 304
= 15980 1
+ 15491 15972
+ 1 15984
+ 412 15975
+ 5 15986
= 15987 8
= 15986 1
+ 15491 15971
+ 51 15990
+ 412 15974
+ 51 15992
= 15993 304
= 15992 1
spec 15728 15704 15729
subst 15995 15722 15504 15733 15996
refl 15991
law 15998
subst 15994 15990 15504 15997 15999
spec 15564 15971 15571
subst 15989 15991 15532 16000 16001
refl 15985
law 16003
subst 15988 15984 15532 16002 16004
spec 15735 15972 15736
subst 15983 15985 15533 16005 16006
subst 15983 15533 15506 15534 16007
refl 15979
law 16009
subst 15982 15978 15506 16008 16010
+ 15968 1
+ 51 15734
= 16012 16013
spec 14230 15695 14231
spec 16014 15972 16015
subst 15977 15979 15507 16011 16016
* 51 15965
* 304 15965
+ 16018 16019
* 51 15968
* 5475 15968
+ 16021 16022
= 16023 1
+ 15965 16019
+ 15968 16022
= 16026 16012
= 16022 1
+ 1 15500
+ 15965 16029
+ 5 15517
+ 15968 16031
= 16032 1
+ 15695 16029
+ 51 16034
+ 15699 16031
+ 51 16036
= 16037 304
= 16036 1
+ 15491 16029
+ 1 16040
+ 412 16031
+ 5 16042
= 16043 8
spec 15728 15500 15729
refl 16041
law 16046
subst 16044 16040 15704 16045 16047
spec 15735 16029 15736
subst 16039 16041 15971 16048 16049
refl 16035
law 16051
subst 16038 16034 15971 16050 16052
spec 16014 16029 16015
subst 16033 16035 15972 16053 16054
* 1 15965
+ 16018 16056
* 5 15968
+ 16021 16058
= 16059 1
+ 15965 16056
+ 15968 16058
= 16062 16012
= 16058 1
+ 52 15777
+ 12315 15779
= 16066 1
+ 1 15777
+ 5 15779
= 16069 8
refl 16068
law 16071
subst 16070 15777 15500 15786 16072
+ 1 15779
= 16066 16074
refl 16065
law 16076
subst 16075 52 1 12376 16077
subst 16067 16068 16029 16073 16078
spec 12383 15695 12384
subst 16064 16065 16029 16079 16080
refl 16061
law 16082
subst 16063 16056 16029 16081 16083
+ 1 16058
= 16059 16085
= 16021 1
+ 14349 15818
+ 14349 15820
= 16089 1
+ 51 15818
+ 51 15820
= 16092 304
refl 16091
law 16094
subst 16093 15818 15695 15847 16095
= 16089 15851
refl 16088
law 16098
subst 16097 14349 51 14364 16099
subst 16090 16091 15965 16096 16100
spec 14371 15695 14372
subst 16087 16088 15965 16101 16102
refl 16057
law 16104
subst 16086 16018 15965 16103 16105
subst 16060 16061 16030 16084 16106
spec 5478 15965 15874
subst 16028 16057 16030 16107 16108
subst 16028 16030 15972 16055 16109
refl 16025
law 16111
subst 16027 16019 15972 16110 16112
+ 1 16022
= 16023 16114
refl 16020
law 16116
subst 16115 16018 15965 16103 16117
subst 16024 16025 15973 16113 16118
* 15967 1
+ 55 5476
= 16120 16121
spec 5479 304 5480
spec 16122 15965 16123
subst 15970 16020 15973 16119 16124
subst 15970 15973 15507 16017 16125
* 193 1
s 16127
* 15964 16128
* 15967 15497
= 16130 16120
= 15497 1
+ 15695 51
+ 15699 51
= 16134 1
+ 51 15491
+ 1 16136
spec 13723 15491 13725
+ 15491 51
+ 1 16139
+ 412 51
+ 5 16141
= 16142 8
= 15562 15899
spec 15 15491 1826
spec 16144 51 16145
refl 16140
law 16147
subst 16143 16139 16136 16146 16148
spec 15735 51 15736
subst 16135 16140 16137 16149 16150
subst 16135 16137 15965 16138 16151
s 15695
= 1 16134
+ 15695 0
s 16155
+ 15699 0
s 16157
= 16158 193
add0 15695
law 16160
refl 16156
law 16162
subst 16159 16155 15695 16161 16163
addS 15695 0
law 16165
subst 16135 16156 16153 16164 16166
refl 16133
law 16168
subst 16154 16133 16153 16167 16169
= 15497 193
= 15496 1
* 304 1
* 5475 5
= 16174 1
+ 55 15491
+ 233 412
= 16177 15899
refl 16176
law 16179
subst 16178 55 1 2085 16180
spec 5478 1 15874
subst 16175 16176 15695 16181 16182
= 15496 64
refl 16127
law 16185
subst 16184 193 304 4552 16186
subst 16172 16173 15695 16183 16187
refl 16128
law 16189
subst 16171 16127 15695 16188 16190
subst 16132 16153 16133 16170 16191
subst 16132 16133 15965 16152 16192
refl 16129
law 16194
subst 16131 16128 15965 16193 16195
* 1 15497
= 15498 16197
s 193
= 9190 1
+ 304 51
+ 5475 51
= 16202 1
+ 51 4523
+ 51 4526
= 16205 304
refl 16204
law 16207
subst 16206 4523 304 4525 16208
spec 14229 51 14806
subst 16203 16204 15964 16209 16210
s 304
= 1 16202
+ 304 0
s 16214
+ 5475 0
s 16216
= 16217 193
add0 304
law 16219
refl 16215
law 16221
subst 16218 16214 304 16220 16222
addS 304 0
law 16224
subst 16203 16215 16212 16223 16225
refl 16201
law 16227
subst 16213 16201 16212 16226 16228
= 9190 193
refl 16199
law 16231
subst 16230 193 304 4552 16232
subst 16200 16212 16201 16229 16233
subst 16200 16201 15964 16211 16234
* 16199 16128
refl 16236
law 16237
subst 16198 16199 15964 16235 16238
subst 15499 16129 15966 16196 16239
subst 15499 15966 15507 16126 16240
subst 15499 15507 15510 15963 16241
subst 15494 193 5 15495 16242
mp 15487 15488 16243
intro 16244
mp 15484 1826 16245
intro 16246
gen 16247
mp 196 15477 16248
intro 16249
dne 16250
intro 16251
gen 16252
mp 420 15475 16253
intro 16254
spec 198 1 1826
imp 317 4637
spec 189 0 1826
spec 16257 1 16258
mp 317 16259 1826
mp 4636 16260 4645
intro 16261
mp 192 16256 16262
intro 16263
gen 16264
mp 411 16255 16265
intro 16266
imp 398 89
all 16268
= 10908 17
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
imp 688 16274
imp 16275 89
imp 16276 89
all 16277
imp 16278 89
* 193 5
spec 388 16280 1826
spec 16279 17 16281
imp 696 89
all 16283
imp 16284 89
spec 16283 1 1826
imp 10915 696
* 453 1
+ 16288 5
= 16289 584
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
imp 8679 16294
imp 16295 89
imp 16296 8688
all 16297
= 391 591
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
imp 257 16303
imp 16304 89
= 591 259
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
imp 257 16310
imp 16311 89
imp 16305 16312
all 16313
all 16314
spec 402 112 1826
spec 16315 17 16316
spec 16298 5 16317
spec 16287 1 16318
mp 398 16319 1826
mp 266 16286 16320
intro 16321
mp 16285 1826 16322
intro 16323
gen 16324
mp 16269 16282 16325
intro 16326
dne 16327
gen 16328
gen 16329
gen 16330
mp 409 16267 16331
intro 16332
mp 397 1826 11054
intro 16334
dne 16335
mp 257 1826 16336
mp 395 1826 1826
intro 16338
intro 16339
mp 397 1826 16340
intro 16341
dne 16342
spec 536 1 1826
= 1 11067
subst 16345 391 127 1826 11077
subst 5009 391 259 11078 16346
mp 260 16344 16347
intro 16348
mp 538 1826 16349
intro 16350
gen 16351
mp 394 16343 16352
intro 16353
dne 16354
mp 263 16337 16355
intro 16356
intro 16357
gen 16358
gen 16359
gen 16360
gen 16361
mp 403 16333 16362
intro 16363
= 377 168
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
imp 375 16369
imp 16370 89
imp 16371 89
all 16372
imp 16373 89
imp 387 16374
all 16375
+ 15478 5
= 16377 0
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
imp 4325 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
ind 387
+ 58 0
= 16389 0
imp 16390 89
all 16391
imp 16392 89
imp 16393 89
imp 308 16394
imp 16395 89
spec 16385 0 1826
mp 308 1826 14750
* 193 0
+ 16399 0
= 16400 0
spec 16391 0 1826
* 6 0
+ 16403 0
= 16404 1
mul0 193
law 16406
add0 16399
law 16408
subst 16405 16399 0 16407 16409
mp 16401 16402 16410
intro 16411
mp 16393 16398 16412
intro 16413
mp 16396 16397 16414
intro 16415
mp 16387 16388 16416
+ 643 5
= 16418 371
imp 16419 89
all 16420
imp 16421 89
imp 16422 89
imp 13861 16423
imp 16424 89
imp 16425 89
all 16426
imp 16427 89
mp 381 1826 1826
intro 16429
intro 16430
mp 383 1826 16431
intro 16432
dne 16433
+ 11112 5
= 16435 633
imp 16436 89
all 16437
imp 16438 89
imp 16439 89
imp 13948 16440
imp 16441 89
imp 16442 89
all 16443
imp 16444 89
= 6 371
imp 16446 89
= 8893 633
imp 16448 89
all 16449
imp 16450 89
+ 643 168
= 16452 371
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
imp 16451 16457
imp 16458 89
spec 16443 6 1826
imp 14783 89
= 8898 5
imp 16462 89
all 16463
imp 16464 89
imp 16461 16465
imp 4355 16466
spec 210 6 1826
spec 16467 371 16468
mp 10238 16469 1826
mp 16447 16470 1826
mp 16451 1826 16471
+ 376 6
= 16473 168
spec 16454 1 1826
+ 640 168
= 16476 1
s 377
s 11099
= 16479 193
refl 16478
law 16481
subst 16480 377 17 1826 16482
addS 376 5
law 16484
subst 16477 16478 168 16483 16485
mp 16474 16475 16486
intro 16487
mp 16456 16472 16488
intro 16489
mp 16459 16460 16490
intro 16491
mp 16445 1826 16492
intro 16493
+ 643 0
= 16495 371
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
imp 11838 16500
imp 16501 89
spec 16443 0 1826
spec 308 112 1826
mp 11838 1826 16504
* 371 193
+ 16506 0
= 16507 168
spec 16497 193 1826
+ 11537 0
= 16510 1
+ 376 371
= 11379 1
+ 64 1
+ 64 168
= 16514 16515
= 1 633
= 1 168
refl 6
law 16519
subst 16518 6 371 1826 16520
refl 371
law 16522
subst 16517 371 6 16521 16523
+ 58 6
refl 16525
law 16526
subst 16516 6 371 16524 16527
subst 16513 16473 168 16486 16528
mulS 371 1
law 16530
add0 16506
law 16532
subst 16511 16506 16512 16531 16533
subst 16511 16512 168 16529 16534
mp 16508 16509 16535
intro 16536
mp 16499 16505 16537
intro 16538
mp 16502 16503 16539
intro 16540
mp 16445 1826 16541
intro 16542
mp 16447 16494 16543
intro 16544
dne 16545
mp 16445 1826 16546
intro 16547
gen 16548
mp 380 16434 16549
intro 16550
dne 16551
intro 16552
mp 383 1826 11270
intro 16554
dne 16555
mp 375 16553 16556
mp 16428 1826 16557
intro 16558
gen 16559
mp 386 1826 16560
intro 16561
dne 16562
intro 16563
gen 16564
mp 16376 16417 16565
gen 16566
mp 389 16364 16567
intro 16568
= 8 371
imp 16570 89
all 16571
imp 16572 89
imp 16573 356
imp 317 16574
all 16575
imp 16576 360
imp 16577 89
imp 16578 89
imp 317 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 368 16584
all 16585
imp 216 89
all 16587
imp 16588 89
imp 16589 356
imp 317 16590
all 16591
imp 16592 200
imp 16593 89
imp 16594 89
imp 317 16595
imp 16596 89
imp 16597 89
all 16598
imp 16599 89
ind 368
= 59 168
imp 16602 89
all 16603
imp 16604 89
imp 16589 16605
imp 317 16606
all 16607
imp 102 89
imp 16608 16609
imp 16610 89
imp 16611 89
imp 308 16612
imp 16613 89
spec 16598 193 1826
= 304 0
imp 16616 89
all 16617
imp 16618 89
spec 181 0 1826
imp 108 317
imp 313 16621
all 16622
spec 125 51 1826
spec 16623 1 16624
spec 16622 0 16625
mp 317 16626 1826
mp 16589 16627 1826
mp 16619 16620 16628
intro 16629
dne 16630
intro 16631
intro 16632
gen 16633
mp 16608 1826 16634
mp 102 16635 10890
intro 16636
mp 16611 16398 16637
intro 16638
mp 16614 16615 16639
intro 16640
mp 16600 16601 16641
= 8 633
imp 16643 89
all 16644
imp 16645 89
imp 16646 356
imp 317 16647
all 16648
imp 707 89
imp 16649 16650
imp 16651 89
imp 16652 89
imp 317 16653
imp 16654 89
imp 16655 89
all 16656
imp 16657 89
* 5 168
= 304 16659
imp 16660 89
all 16661
imp 16662 89
* 17 371
= 59 16664
imp 16665 89
all 16666
imp 16667 89
imp 16573 16668
imp 317 16669
all 16670
= 113 16659
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 16671 16676
imp 16677 89
imp 16678 89
imp 16663 16679
imp 16680 89
spec 16656 15941 1826
= 304 168
imp 16683 89
all 16684
imp 16685 89
spec 324 1 1826
spec 323 6 16687
mp 317 16688 1826
spec 308 5 1826
mp 16686 16689 16690
mp 16663 1826 16691
imp 16518 89
= 70 112
imp 16694 89
all 16695
imp 16696 89
= 70 148
imp 16698 89
all 16699
imp 16700 89
imp 16697 16701
spec 337 1 1826
spec 336 5 16703
spec 16702 168 16704
imp 436 488
imp 317 16706
spec 16707 1 1826
mp 317 16708 1826
spec 339 17 14066
spec 209 168 11632
mp 16573 16711 1826
mp 16693 16712 1826
mp 375 16710 16713
mp 352 16709 16714
mp 356 16705 16715
mp 16668 1826 16716
intro 16717
= 64 16659
spec 16666 5 1826
= 1364 16664
subst 1931 1 168 1826 2034
* 1 371
= 376 16723
spec 66 168 1826
spec 16724 5 16725
subst 16721 168 1 16722 16726
mp 16719 16720 16727
intro 16728
mp 16668 1826 16729
intro 16730
mp 16693 16718 16731
intro 16732
dne 16733
intro 16734
intro 16735
gen 16736
mp 16671 1826 16737
= 8 16659
imp 16739 89
all 16740
imp 16741 89
spec 10027 1 10028
spec 11783 15941 16743
mp 121 16744 1826
spec 347 1 1826
spec 346 6 16746
mp 16686 16747 16690
mp 16742 16745 16748
mp 16675 16738 16749
intro 16750
mp 16678 16692 16751
intro 16752
mp 16681 16682 16753
intro 16754
intro 16755
mp 121 1826 1826
intro 16757
intro 16758
mp 361 1826 16759
intro 16760
dne 16761
mp 121 16756 16762
intro 16763
mp 359 1826 1826
intro 16765
intro 16766
mp 361 1826 16767
intro 16768
dne 16769
mp 359 16764 16770
intro 16771
mp 362 1826 1826
intro 16773
intro 16774
mp 364 1826 16775
intro 16776
dne 16777
mp 362 16772 16778
intro 16779
mp 364 1826 10195
intro 16781
dne 16782
mp 317 16780 16783
intro 16784
mp 365 16785 1826
mp 16658 1826 16786
intro 16787
gen 16788
mp 367 1826 16789
intro 16790
dne 16791
intro 16792
gen 16793
mp 16586 16642 16794
gen 16795
mp 370 16569 16796
intro 16797
+ 12318 1
= 16799 69
imp 16800 89
all 16801
imp 16802 89
= 25 12318
imp 16804 89
all 16805
imp 16806 89
= 113 13112
imp 16808 89
all 16809
imp 16810 89
+ 13112 1
= 16812 5
imp 16813 89
all 16814
imp 16815 89
imp 16816 121
imp 16811 16817
spec 11784 12315 11785
spec 16818 59 16819
= 5 12315
spec 11639 12315 11640
= 1 12318
refl 12315
law 16824
subst 16823 12315 5 6996 16825
mp 16821 16822 16826
mp 16807 16820 16827
= 16812 148
imp 16829 89
all 16830
imp 16831 89
imp 317 16832
imp 13883 16833
= 147 4556
imp 16835 89
all 16836
imp 16837 89
imp 108 16838
imp 11830 16839
all 16840
= 4571 148
imp 16842 89
all 16843
imp 16844 89
imp 108 16845
imp 3242 16846
all 16847
all 16848
spec 157 5 1826
spec 16849 5 16850
spec 16841 51 16851
spec 16834 1 16852
mp 10230 16853 10232
mp 317 16854 1826
mp 16803 16828 16855
intro 16856
gen 16857
gen 16858
mp 348 16798 16859
intro 16860
+ 7285 1
= 16862 4526
imp 16863 89
all 16864
imp 16865 89
= 7336 18
imp 16867 89
all 16868
imp 16869 89
imp 16870 1314
all 16871
spec 166 5 1826
spec 16872 1 16873
spec 164 51 16874
= 169 4526
imp 16876 89
all 16877
imp 16878 89
= 16862 168
imp 16880 89
all 16881
imp 16882 89
+ 5486 1
= 16884 371
imp 16885 89
all 16886
imp 16887 89
= 16884 5
imp 16889 89
all 16890
imp 16891 89
imp 4355 16892
imp 16888 16893
+ 5491 1
= 16895 17
imp 16896 89
all 16897
imp 16898 89
= 16895 5
imp 16900 89
all 16901
imp 16902 89
imp 108 16903
imp 16899 16904
all 16905
spec 125 4526 1826
spec 16906 6 16907
spec 16894 4523 16908
= 4526 6
imp 14786 16892
spec 110 4526 1826
spec 16911 6 16912
subst 16518 6 5475 14799 16520
subst 14786 5475 6 16914 14784
mp 16910 16913 16915
mp 16883 16909 16916
= 7 4526
imp 16918 89
all 16919
imp 16920 89
= 737 168
imp 16922 89
all 16923
imp 16924 89
imp 186 4355
imp 16925 16926
spec 8093 193 8094
spec 16927 4523 16928
mp 173 16929 1826
= 193 4523
spec 4518 4523 4519
subst 4527 4523 304 4525 4543
subst 4517 304 4523 16933 4552
mp 16931 16932 16934
mp 16921 16930 16935
mp 16879 16917 16936
mp 16866 16875 16937
intro 16938
gen 16939
gen 16940
mp 341 16861 16941
intro 16942
= 1413 421
imp 16944 89
all 16945
imp 16946 89
* 112 64
= 16948 69
spec 16945 64 1826
* 127 4947
= 16951 1
* 326 5
* 4556 17
= 16954 1364
refl 16953
law 16956
subst 16955 326 17 1826 16957
= 1 16954
spec 7208 5 7209
subst 16959 16953 16948 16960 16957
subst 16952 16953 69 16958 16961
mp 16949 16950 16962
intro 16963
mp 16947 1826 16964
intro 16965
gen 16966
mp 329 1826 16967
intro 16968
dne 16969
intro 16970
gen 16971
gen 16972
gen 16973
mp 338 16943 16974
intro 16975
+ 14349 1
= 16977 69
imp 16978 89
all 16979
imp 16980 89
= 304 14349
imp 16982 89
all 16983
imp 16984 89
= 16977 5
imp 16986 89
all 16987
imp 16988 89
imp 16989 317
imp 16985 16990
spec 16623 14349 16624
spec 16991 59 16992
= 51 14349
= 51 1
imp 16995 317
spec 110 51 1826
spec 16996 14349 16997
= 1 14349
refl 14349
law 17000
subst 16999 14349 51 14364 17001
mp 16994 16998 17002
mp 16985 16993 17003
= 16977 148
imp 17005 89
all 17006
imp 17007 89
imp 317 17008
imp 565 17009
= 11849 4556
imp 17011 89
all 17012
imp 17013 89
imp 108 17014
imp 432 17015
all 17016
spec 11864 5 11865
spec 17017 51 17018
spec 17010 1 17019
mp 313 17020 1826
mp 317 17021 1826
mp 16981 17004 17022
intro 17023
intro 17024
gen 17025
gen 17026
mp 325 16976 17027
intro 17028
imp 97 308
spec 175 0 1826
spec 17030 1 17031
mp 97 17032 4363
gen 17033
mp 309 17029 17034
intro 17035
= 51 240
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
imp 238 17041
imp 17042 89
= 51 259
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
imp 257 17048
imp 17049 89
s 6382
+ 17051 1
= 17052 273
imp 17053 89
all 17054
imp 17055 89
+ 278 6382
= 51 17057
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
imp 17056 17062
imp 17063 89
imp 17050 17064
imp 251 17065
all 17066
all 17067
imp 17043 89
imp 17068 17069
imp 17070 89
imp 17071 89
imp 17043 17072
imp 17073 89
imp 17074 89
all 17075
imp 17076 89
spec 300 51 1826
s 14349
= 232 17079
imp 17080 89
all 17081
imp 17082 89
* 1 17079
+ 17084 51
= 51 17085
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
imp 17083 17090
imp 17091 89
* 168 51
s 17093
= 7 17094
imp 17095 89
all 17096
imp 17097 89
* 1 17094
+ 17099 5
= 51 17100
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
imp 17098 17105
imp 17106 89
+ 5320 1
* 271 51
s 17109
= 17108 17110
imp 17111 89
all 17112
imp 17113 89
* 1 17110
+ 17115 5300
= 51 17116
imp 17117 89
all 17118
imp 17119 89
imp 17120 89
imp 17114 17121
imp 17122 89
imp 17107 17123
imp 251 17124
all 17125
all 17126
imp 17092 89
imp 17127 17128
imp 17129 89
imp 17130 89
imp 17092 17131
imp 17132 89
spec 17075 51 1826
+ 231 0
= 17135 17079
spec 17081 0 1826
= 17135 1
+ 51 51
= 1 17079
= 17079 1
= 1 17139
= 17139 1
+ 51 0
s 17144
= 17145 193
add0 51
law 17147
refl 17145
law 17149
subst 17146 17144 51 17148 17150
addS 51 0
law 17152
subst 17143 17145 231 17151 17153
refl 17139
law 17155
subst 17142 17139 231 17154 17156
= 17079 193
refl 17079
law 17159
subst 17158 14349 51 14364 17160
subst 17141 231 17139 17157 17161
subst 17140 17079 17139 17162 17160
+ 17139 0
add0 17139
law 17165
= 17135 4529
refl 17135
law 17168
subst 17167 231 17139 17157 17169
subst 17138 17164 17139 17166 17170
subst 17138 17139 17079 17163 17171
mp 17136 17137 17172
intro 17173
mp 17083 1826 17174
* 0 17079
+ 17176 51
= 51 17177
spec 17087 0 1826
= 1 17177
= 17177 1
+ 0 51
spec 3 51 1826
= 17177 4523
= 17176 1
* 0 17139
spec 49 17139 1826
= 17176 48
refl 17176
law 17189
subst 17188 17079 17139 17162 17190
subst 17185 17186 0 17187 17191
refl 17177
law 17193
subst 17184 17176 0 17192 17194
subst 17181 17182 51 17183 17195
subst 17180 17177 51 17196 17194
mp 17178 17179 17197
intro 17198
mp 17089 17175 17199
intro 17200
mp 17092 1826 17201
mp 17127 1826 10294
mp 17092 17203 17201
intro 17204
mp 17130 17202 17205
intro 17206
mp 17133 17134 17207
intro 17208
mp 17077 17078 17209
intro 17210
gen 17211
mp 303 17036 17212
intro 17213
imp 117 89
= 221 220
= 220 6351
= 17 112
imp 17217 17218
imp 14755 17219
= 6351 221
imp 17221 1699
imp 1314 17222
all 17223
spec 226 5 1826
spec 17224 17 17225
spec 17220 1 17226
imp 16650 436
spec 206 17 1826
spec 17228 5 17229
mp 17215 17230 1826
mp 447 17227 17231
* 112 6
= 1 17233
refl 220
law 17235
subst 17234 220 221 1826 17236
mp 17216 17232 17237
subst 1509 5 17 17238 3616
mp 37 1826 17239
intro 17240
= 6351 220
imp 17242 2677
imp 132 17243
* 127 193
= 17245 221
= 127 5
imp 17246 17247
imp 3490 17248
all 17249
spec 226 17 1826
spec 17250 5 17251
spec 17244 1 17252
mp 117 17253 1826
mp 222 17254 1826
mp 37 1826 17255
intro 17256
mp 17215 17241 17257
intro 17258
dne 17259
intro 17260
gen 17261
gen 17262
gen 17263
mp 230 17214 17264
intro 17265
= 15941 0
= 127 128
= 1 5496
refl 5494
law 17270
subst 17269 5494 112 5500 17271
subst 17268 0 1 4645 17272
subst 3222 113 17 1826 17273
intro 17274
= 16514 0
= 12949 0
imp 17277 191
spec 218 64 1826
spec 17278 1 17279
+ 4947 5
= 17281 1
= 1 16659
mulS 1 5
law 17284
refl 15941
law 17286
subst 17283 15941 16514 17285 17287
subst 17282 15941 0 1826 17288
mp 17276 17280 17289
mp 191 17275 17290
intro 17291
+ 17233 15941
+ 17233 0
= 17293 17294
+ 1 16659
= 17296 4529
= 16659 0
imp 17297 17298
+ 1 16664
= 17300 13
= 16664 5
imp 17301 17302
all 17303
spec 46 15941 1826
spec 17304 0 17305
spec 17299 17233 17306
* 127 168
+ 17308 16659
= 17309 1
* 113 6
* 7335 168
= 17312 1
* 17 6
* 112 168
= 17315 1
+ 17308 0
= 1 17317
add0 17233
law 17319
refl 17294
law 17321
subst 17318 17294 17233 17320 17322
= 1 17308
refl 17233
law 17325
subst 17324 17233 17314 1826 17326
subst 17316 17233 17294 17323 17327
* 1 168
= 17312 17329
refl 17311
law 17331
subst 17330 113 17 1826 17332
subst 17313 17314 17294 17328 17333
+ 5300 112
+ 64 17335
+ 1 17336
= 1 17312
* 7286 5475
+ 5 127
* 17340 7258
= 17341 1
+ 1 64
+ 17343 17335
+ 15029 1
+ 5 12949
= 17345 17346
spec 22 64 12264
spec 17347 17335 17348
* 1 5475
* 112 5475
+ 17350 17351
* 5 7258
* 127 7258
+ 17353 17354
= 17355 1
+ 17343 17351
+ 15029 17354
= 17358 17345
= 17354 1
+ 112 5300
spec 5488 5300 5489
+ 13112 148
* 127 51
+ 17364 146
= 17365 1
+ 112 148
+ 127 146
= 17368 128
refl 17367
law 17370
subst 17369 148 5300 5314 17371
= 17365 5465
spec 53 112 1826
refl 17363
law 17375
subst 17373 13112 112 17374 17376
subst 17366 17367 17361 17372 17377
* 127 304
+ 17364 1413
= 17379 17380
spec 15096 51 15097
spec 17381 5 17382
subst 17360 17363 17361 17378 17383
subst 17360 17361 17335 17362 17384
refl 17357
law 17386
subst 17359 17351 17335 17385 17387
+ 1 17354
= 17355 17389
= 17353 1
+ 52 64
+ 12315 4947
+ 1 4947
= 17393 17394
refl 17392
law 17396
subst 17395 52 1 12376 17397
spec 12383 5 12384
subst 17391 17392 17343 17398 17399
refl 17352
law 17401
subst 17390 17350 17343 17400 17402
subst 17356 17357 17344 17388 17403
* 17340 1
+ 59 1413
= 17405 17406
spec 79 112 12394
spec 17407 5475 17408
subst 17342 17352 17344 17404 17409
subst 17342 17344 17337 17349 17410
* 7286 6
* 17340 168
= 17413 17405
refl 17412
law 17415
subst 17414 6 5475 14799 17416
spec 5488 1 5489
subst 17330 113 7286 17418 17332
subst 17313 17412 17339 17417 17419
subst 17313 17339 17337 17411 17420
subst 17338 17311 17337 17421 17332
+ 17335 17343
+ 5305 127
+ 17424 15029
= 17425 1
+ 64 112
+ 1 17427
+ 5300 17428
+ 4947 127
+ 5 17430
+ 5305 17431
= 17432 1
+ 5300 17427
+ 1 17434
+ 5305 17430
+ 5 17436
= 17437 8
+ 5305 12949
+ 4947 5306
= 17439 17440
spec 15202 64 15203
spec 17441 112 17442
refl 17435
law 17444
subst 17438 17434 17336 17443 17445
spec 15202 1 15203
spec 14217 17427 17447
subst 17433 17435 17337 17446 17448
+ 112 17343
+ 5300 17450
+ 127 15029
+ 5305 17452
= 17453 5306
= 17452 1
+ 112 64
+ 1 17456
+ 127 4947
+ 5 17458
= 17459 8
spec 5488 64 5489
refl 17457
law 17462
subst 17460 17456 17427 17461 17463
spec 7319 64 12719
subst 17455 17457 17428 17464 17465
refl 17451
law 17467
subst 17454 17450 17428 17466 17468
+ 17424 1
+ 5305 128
= 17470 17471
+ 869 5
+ 17473 1
= 17474 15198
all 17475
spec 23 5300 1826
spec 17476 112 17477
spec 17472 17343 17478
subst 17426 17451 17429 17469 17479
subst 17426 17429 17337 17449 17480
+ 17335 15941
+ 17424 16659
= 17483 17470
= 16659 1
= 16659 59
subst 17486 6 5475 14799 17287
subst 17485 17350 17343 17400 17487
refl 17482
law 17489
subst 17484 15941 17343 17488 17490
= 17309 17296
= 17308 1
= 17308 1413
subst 17494 6 5475 14799 17326
subst 17493 17351 17335 17385 17495
refl 17293
law 17497
subst 17492 17233 17335 17496 17498
subst 17310 17482 17423 17491 17499
subst 17310 17423 17337 17481 17500
subst 17310 17337 17311 17422 17501
subst 17310 17311 17294 17334 17502
mp 17295 17307 17503
mp 17267 17292 17504
mp 2677 1826 17505
intro 17506
gen 17507
mp 116 1826 17508
intro 17509
dne 17510
intro 17511
intro 17512
gen 17513
gen 17514
gen 17515
mp 227 17266 17516
intro 17517
+ 5 193
= 17519 0
= 193 0
imp 17520 17521
imp 217 17522
all 17523
= 4529 0
imp 17525 1562
ind 217
mp 17526 17527 3998
= 9 0
nz 8
law 17530
s 18
= 17532 1
+ 17 6
= 1 17534
addS 5 1
law 17536
refl 17519
law 17538
subst 17535 17519 9 17537 17539
subst 17533 17519 0 1826 17540
mp 17529 17531 17541
intro 17542
dne 17543
intro 17544
intro 17545
gen 17546
mp 17524 17528 17547
gen 17548
mp 219 17518 17549
intro 17550
spec 8093 1 8094
spec 4357 5 17552
spec 9177 1 9178
mp 108 17554 1826
mp 187 17555 1826
mp 186 17553 17556
mp 204 17557 1826
mp 10275 10276 17558
intro 17559
dne 17560
intro 17561
intro 17562
gen 17563
gen 17564
mp 215 17551 17565
intro 17566
mp 192 16256 1826
spec 1442 1 1826
+ 633 5
= 17570 1
= 1 133
refl 135
law 17573
subst 17572 135 17 1826 17574
subst 1749 17 135 17575 7775
= 17570 128
+ 51 7286
+ 112 193
+ 127 6
= 1 17580
= 17580 1
+ 127 5475
= 17583 1
+ 51 7335
= 17585 304
refl 7315
law 17587
subst 17586 113 7286 17418 17588
+ 127 304
+ 51 128
= 17590 17591
spec 12711 51 12712
spec 17592 1 17593
subst 17584 7315 17578 17589 17594
= 17580 128
refl 17579
law 17597
subst 17596 193 304 4552 17598
subst 17582 7314 17578 17595 17599
subst 17581 17579 17578 17600 17598
+ 5451 1
+ 5453 5
= 17603 1
+ 5453 1
= 17605 17591
spec 14230 112 14231
spec 17606 1 17607
subst 17604 7315 17578 17589 17608
= 17570 13
refl 737
law 17611
subst 17610 371 5451 5510 17612
subst 17571 17602 17578 17609 17613
subst 17571 17578 17579 17601 17614
subst 17577 193 5 15495 17615
subst 17571 135 17 17576 17616
mp 4348 17569 17617
intro 17618
mp 1444 1826 17619
intro 17620
gen 17621
mp 196 17568 17622
intro 17623
dne 17624
mp 4351 1826 17625
intro 17626
= 112 113
subst 17628 0 1 4645 7034
subst 8376 25 5 1826 17629
mp 37 1826 17630
intro 17631
dne 17632
mp 4351 1826 17633
intro 17634
mp 192 17627 17635
intro 17636
dne 17637
mp 4351 1826 17638
intro 17639
gen 17640
mp 107 1826 17641
intro 17642
dne 17643
intro 17644
intro 17645
gen 17646
gen 17647
mp 211 17567 17648
intro 17649
imp 186 89
= 8 168
imp 17652 89
all 17653
imp 17654 89
imp 17651 17655
all 17656
imp 206 17657
all 17658
imp 97 89
imp 17660 16589
all 17661
ind 206
mp 97 1826 4363
intro 17664
dne 17665
intro 17666
gen 17667
mp 17662 17663 17668
= 25 371
imp 17670 89
all 17671
imp 17672 89
spec 175 1 1826
spec 174 17 17674
spec 17228 1 1826
= 634 6
imp 17677 89
all 17678
imp 17679 89
imp 707 17680
spec 175 17 1826
spec 17681 1 17682
mp 121 17683 1826
subst 8090 193 5 15495 17684
mp 4351 1826 17685
intro 17686
mp 360 17676 17687
mp 352 17675 17688
subst 16646 193 5 15495 17689
mp 17673 1826 17690
intro 17691
gen 17692
mp 196 17568 17693
intro 17694
dne 17695
mp 17655 1826 17696
intro 17697
spec 97 6 1826
subst 16573 0 1 4645 17699
mp 17655 1826 17700
intro 17701
mp 192 17698 17702
intro 17703
dne 17704
intro 17705
gen 17706
intro 17707
gen 17708
mp 17659 17669 17709
mp 207 17650 17710
intro 17711
imp 17521 89
= 6 193
imp 17714 89
all 17715
imp 17716 89
imp 17713 17717
imp 198 17718
all 17719
= 0 193
imp 17721 89
all 17722
imp 17723 89
imp 1571 17724
ind 198
dne 3784
intro 17727
mp 17725 17726 17728
= 193 193
spec 17715 1 1826
refl 193
law 17732
mp 17730 17731 17733
intro 17734
intro 17735
intro 17736
gen 17737
mp 17720 17729 17738
mp 199 17712 17739
intro 17740
mp 186 17553 1826
spec 110 1 1826
spec 109 5 17743
subst 1509 5 1 1826 3616
mp 1931 17744 17745
mp 204 17742 17746
mp 10275 10276 17747
intro 17748
intro 17749
gen 17750
gen 17751
mp 190 17741 17752
intro 17753
nz 1
law 17755
= 17519 4531
+ 1 6
= 17758 4529
= 6 0
imp 17759 17760
+ 1 168
= 17762 13
= 168 5
imp 17763 17764
all 17765
spec 46 193 1826
spec 17766 0 17767
spec 17761 5 17768
= 17534 1
= 1 7028
refl 4531
law 17772
subst 17771 4531 5 14789 17773
subst 14768 5 4531 17774 1826
+ 17 5475
= 17776 1
+ 17 304
= 17778 14777
spec 12555 51 12556
spec 17779 1 17780
subst 17777 13722 14765 14775 17781
= 17534 25
subst 17783 193 304 4552 17539
subst 17770 13721 14765 17782 17784
subst 17770 14765 7 14804 17785
subst 17770 7 4531 17775 17786
mp 17757 17769 17787
mp 17521 17756 17788
mp 89 1826 17789
intro 17790
gen 17791
mp 179 1826 17792
intro 17793
dne 17794
intro 17795
gen 17796
mp 182 17754 17797
intro 17798
spec 16923 1 1826
+ 371 5
= 17801 193
= 1 135
refl 25
law 17804
subst 17803 25 5 1826 17805
subst 1509 5 25 17806 3616
= 17801 1
+ 51 42
s 25
s 135
= 1 17811
= 17811 1
+ 42 51
+ 5 112
+ 17815 51
= 17816 1
+ 1 7258
spec 13723 17 13725
+ 1 7285
+ 5 5486
= 17821 8
refl 17820
law 17823
subst 17822 7285 7258 7289 17824
+ 17815 1
= 17826 12553
spec 22 17 12264
spec 17827 51 17828
subst 17817 17820 17818 17825 17829
subst 17817 17818 17809 17819 17830
s 42
= 1 17816
+ 42 0
s 17834
+ 17815 0
s 17836
= 17837 193
add0 42
law 17839
refl 17835
law 17841
subst 17838 17834 42 17840 17842
addS 42 0
law 17844
subst 17817 17835 17832 17843 17845
refl 17814
law 17847
subst 17833 17814 17832 17846 17848
= 17811 193
spec 7287 1 7288
refl 17810
law 17852
subst 17850 25 42 17851 17853
subst 17813 17832 17814 17849 17854
subst 17813 17814 17809 17831 17855
subst 17812 17810 17809 17856 17853
+ 5451 5
= 17858 1
+ 51 135
= 17860 304
refl 14777
law 17862
subst 17861 25 42 17851 17863
= 17602 7315
spec 14230 17 14231
spec 17865 1 17866
subst 17859 14777 17809 17864 17867
= 17801 13
refl 169
law 17870
subst 17869 168 7258 7303 17871
subst 17808 14776 17809 17868 17872
subst 17808 17809 17810 17857 17873
subst 17802 25 5 17807 17874
mp 170 17800 17875
intro 17876
mp 16925 1826 17877
intro 17878
gen 17879
mp 107 1826 17880
intro 17881
dne 17882
intro 17883
gen 17884
gen 17885
mp 176 17799 17886
intro 17887
spec 130 1 1826
+ 113 5
= 17890 18
= 7336 113
= 7335 112
imp 17892 17893
= 9727 8
= 9726 5
imp 17895 17896
all 17897
spec 40 113 1826
spec 17898 17 17899
spec 17894 5 17900
+ 7335 17
= 17902 1
+ 1 17815
+ 133 5
= 1 17905
= 17905 1
+ 7253 5
= 17908 1
+ 5 7286
spec 32 112 12571
+ 17 7335
= 17912 25
refl 12553
law 17914
subst 17913 113 7286 17418 17915
+ 7253 1
+ 17 128
= 17917 17918
spec 12222 112 12223
spec 17919 1 17920
subst 17909 12553 17910 17916 17921
subst 17909 17910 17904 17911 17922
= 17905 13
spec 5488 5 5489
refl 159
law 17926
subst 17924 135 17815 17925 17927
subst 17907 17826 17904 17923 17928
subst 17906 159 17904 17929 17927
+ 7286 5
+ 17340 17
= 17932 1
+ 1 135
+ 5 133
= 17935 8
refl 17934
law 17937
subst 17936 135 17815 17925 17938
+ 17340 1
= 17940 7318
spec 22 112 12264
spec 17941 5 17942
subst 17933 17934 17904 17939 17943
= 17902 42
refl 17890
law 17946
subst 17945 113 7286 17418 17947
subst 17903 17931 17904 17944 17948
subst 17903 17904 159 17930 17949
subst 17903 159 18 1826 17950
mp 17891 17901 17951
mp 114 17889 17952
intro 17953
mp 132 1826 17954
intro 17955
gen 17956
mp 162 1826 17957
intro 17958
dne 17959
intro 17960
gen 17961
gen 17962
gen 17963
mp 167 17888 17964
intro 17965
= 5392 146
imp 17967 89
all 17968
imp 17969 89
= 5404 1123
imp 17971 89
all 17972
imp 17973 89
+ 5300 1413
+ 1123 17975
= 17976 146
spec 17972 17975 1826
+ 5305 64
+ 5251 17979
= 17980 1043
= 1 12110
refl 547
law 17983
subst 17982 547 127 1826 17984
subst 1878 127 547 17985 11070
* 12110 5
+ 5305 17987
+ 5251 17988
* 12110 1
= 17989 17990
= 1 7335
refl 113
law 17993
subst 17992 113 17 1826 17994
subst 1749 17 113 17995 7775
= 17989 1
+ 5300 869
+ 6371 17998
+ 64 17999
* 547 113
* 12110 7335
= 1 18002
= 18002 1
+ 5 267
* 18005 7286
+ 17 584
* 18007 17340
= 18008 1
+ 64 5300
+ 6371 869
+ 18010 18011
+ 4947 5305
+ 922 8622
+ 18013 18014
= 18015 1
+ 5300 18011
+ 64 18017
+ 5305 18014
+ 4947 18019
= 18020 12949
+ 5305 12192
+ 922 5306
= 18022 18023
spec 15202 6371 15203
spec 18024 869 18025
refl 18018
law 18027
subst 18021 18017 17999 18026 18028
+ 18013 1
= 18030 17440
spec 13059 5300 13060
spec 18031 18011 18032
subst 18016 18018 18000 18029 18033
* 5 7286
* 267 7286
+ 18035 18036
* 17 17340
* 584 17340
+ 18038 18039
= 18040 1
+ 18010 18036
+ 18013 18039
= 18043 18030
= 18039 1
+ 1268 1123
+ 4603 5251
= 18047 1
+ 6371 1123
+ 922 5251
= 18050 12192
spec 12780 112 12781
refl 18049
law 18053
subst 18051 1123 869 18052 18054
+ 1 5251
= 18047 18056
refl 18046
law 18058
subst 18057 1268 6371 12782 18059
subst 18048 18049 18011 18055 18060
* 584 8
+ 4603 1643
= 18062 18063
* 591 8
+ 4976 2225
= 18065 18066
all 18067
spec 74 267 1826
spec 18068 1 18069
spec 18064 112 18070
subst 18045 18046 18011 18061 18071
refl 18042
law 18073
subst 18044 18036 18011 18072 18074
+ 1 18039
= 18040 18076
= 18038 1
+ 59 5300
+ 69 5305
= 18080 5307
refl 18079
law 18082
subst 18081 59 64 14275 18083
spec 12332 1 12333
spec 72 112 18085
subst 18078 18079 18010 18084 18086
refl 18037
law 18088
subst 18077 18035 18010 18087 18089
subst 18041 18042 18012 18075 18090
* 18007 1
+ 70 1643
= 18092 18093
* 135 1
+ 326 59
= 18095 18096
all 18097
spec 80 5 1826
spec 18098 267 18099
spec 18094 7286 18100
subst 18009 18037 18012 18091 18101
subst 18009 18012 18000 18034 18102
* 18005 113
* 18007 7335
= 18105 18092
refl 18104
law 18107
subst 18106 113 7286 17418 18108
* 1 7335
= 18002 18110
spec 12424 5 12425
refl 18001
law 18113
subst 18111 547 18005 18112 18114
subst 18004 18104 18006 18109 18115
subst 18004 18006 18000 18103 18116
subst 18003 18001 18000 18117 18114
+ 6371 5300
+ 64 18119
+ 869 18120
+ 922 5305
+ 4947 18122
+ 8622 18123
= 18124 1
+ 869 18119
+ 64 18126
+ 8622 18122
+ 4947 18128
= 18129 12949
= 18128 1
+ 869 5300
+ 6371 18132
+ 8622 5305
+ 922 18134
= 18135 12192
+ 8622 1
+ 1 8622
= 18137 18138
spec 15 869 1826
spec 18139 5300 18140
refl 18133
law 18142
subst 18136 18132 17998 18141 18143
+ 8622 12192
+ 922 18137
= 18145 18146
+ 8649 8
+ 8649 1
+ 5 18149
= 18148 18150
all 18151
spec 34 869 1826
spec 18152 6371 18153
spec 18147 5300 18154
subst 18131 18133 17999 18144 18155
refl 18127
law 18157
subst 18130 18126 17999 18156 18158
+ 8622 12949
+ 4947 18137
= 18160 18161
spec 18152 64 18153
spec 18162 18119 18163
subst 18125 18127 18000 18159 18164
* 547 1
+ 5300 18166
+ 869 18167
+ 8622 17988
= 18169 18137
= 17988 1
+ 64 6371
+ 5300 18172
+ 4947 922
+ 5305 18174
= 18175 1
+ 5300 6371
+ 64 18177
+ 5305 922
+ 4947 18179
= 18180 12949
spec 5308 6371 5309
refl 18178
law 18183
subst 18181 18177 18119 18182 18184
spec 17441 6371 17442
subst 18176 18178 18120 18185 18186
= 17988 5306
= 17987 1
* 18005 1
* 18007 5
= 18191 1
+ 59 1268
+ 69 4603
= 18194 1
+ 64 1268
+ 4947 4603
= 18197 12949
refl 18196
law 18199
subst 18198 1268 6371 12782 18200
= 18194 12786
refl 18193
law 18203
subst 18202 59 64 14275 18204
subst 18195 18196 18172 18201 18205
spec 18094 1 18100
subst 18192 18193 18172 18206 18207
= 17987 64
refl 18166
law 18210
subst 18209 547 18005 18112 18211
subst 18189 18190 18172 18208 18212
refl 18167
law 18214
subst 18188 18166 18172 18213 18215
subst 18171 18173 18120 18187 18216
refl 18168
law 18218
subst 18170 18167 18120 18217 18219
+ 1 17988
= 17989 18221
+ 1123 18167
refl 18223
law 18224
subst 18222 1123 869 18052 18225
subst 17997 18168 18121 18220 18226
subst 17997 18121 18000 18165 18227
subst 17997 18000 18001 18118 18228
subst 17991 113 17 17996 18229
subst 17981 547 127 17986 18230
mp 17977 17978 18231
intro 18232
mp 17974 1826 18233
intro 18234
gen 18235
mp 116 1826 18236
intro 18237
dne 18238
mp 17970 1826 18239
intro 18240
gen 18241
mp 131 1826 18242
intro 18243
dne 18244
intro 18245
intro 18246
gen 18247
gen 18248
gen 18249
gen 18250
mp 158 17966 18251
intro 18252
+ 7250 1
= 18254 133
imp 18255 89
all 18256
imp 18257 89
+ 1126 1
= 18259 7250
imp 18260 89
all 18261
imp 18262 89
+ 7250 8
= 18264 133
spec 18261 8 1826
+ 1126 18
= 18267 7286
+ 12110 1
= 18267 18269
= 18267 1
+ 5 7310
+ 1 18272
+ 547 113
+ 12110 7335
= 1 18275
= 18275 1
+ 18005 7286
+ 18007 17340
= 18279 1
+ 1 7310
+ 5 18281
spec 32 7310 12571
+ 267 7286
+ 5 18284
+ 584 17340
+ 17 18286
= 18287 25
= 18286 1
+ 1 7250
+ 5 1126
= 18291 8
spec 12424 112 12425
refl 18290
law 18294
subst 18292 7250 7310 18293 18295
+ 591 8
+ 5 2179
= 18297 18298
all 18299
spec 34 267 1826
spec 18300 1 18301
spec 7277 112 18302
subst 18289 18290 18281 18296 18303
refl 18285
law 18305
subst 18288 18284 18281 18304 18306
+ 18007 1
+ 17 1592
= 18308 18309
spec 12222 267 12223
spec 18310 7286 18311
subst 18280 18285 18282 18307 18312
subst 18280 18282 18273 18283 18313
+ 18005 113
+ 18007 7335
= 18316 18308
refl 18315
law 18318
subst 18317 113 7286 17418 18319
+ 1 7335
= 18275 18321
refl 18274
law 18323
subst 18322 547 18005 18112 18324
subst 18277 18315 18278 18320 18325
subst 18277 18278 18273 18314 18326
subst 18276 18274 18273 18327 18324
+ 7310 13
+ 127 584
+ 18330 12273
= 18331 1
+ 1 18005
+ 112 18333
+ 5 18007
+ 127 18335
= 18336 1
+ 112 18005
+ 1 18338
+ 127 18007
+ 5 18340
= 18341 8
+ 127 25
= 18343 17918
spec 12711 5 12712
spec 18344 267 18345
refl 18339
law 18347
subst 18342 18338 18272 18346 18348
spec 7319 18005 12719
subst 18337 18339 18273 18349 18350
+ 267 13
+ 112 18352
+ 584 12273
+ 127 18354
= 18355 128
= 18354 1
+ 1 547
+ 5 12110
= 18359 8
refl 18358
law 18361
subst 18360 547 18005 18112 18362
spec 7277 5 18302
subst 18357 18358 18333 18363 18364
refl 18353
law 18366
subst 18356 18352 18333 18365 18367
+ 18330 1
+ 127 1592
= 18369 18370
+ 547 1
= 18372 12708
all 18373
spec 23 112 1826
spec 18374 267 18375
spec 18371 13 18376
subst 18332 18353 18334 18368 18377
subst 18332 18334 18273 18351 18378
+ 7310 8
+ 18330 18
= 18381 18369
refl 18380
law 18383
subst 18382 8 13 12513 18384
+ 1 18
= 18267 18386
refl 18264
law 18388
subst 18387 7250 7310 18293 18389
subst 18271 18380 18329 18385 18390
subst 18271 18329 18273 18379 18391
subst 18271 18273 18274 18328 18392
subst 18270 113 17 17996 18393
subst 18268 547 127 17986 18394
mp 18265 18266 18395
intro 18396
mp 18263 1826 18397
intro 18398
gen 18399
mp 116 1826 18400
intro 18401
dne 18402
mp 18258 1826 18403
intro 18404
gen 18405
mp 131 1826 18406
intro 18407
dne 18408
intro 18409
intro 18410
gen 18411
gen 18412
gen 18413
gen 18414
mp 145 18253 18415
intro 18416
= 7317 17
spec 3240 8 1826
+ 267 18
= 18420 1
= 18420 13
= 1 9726
subst 18423 7335 112 1826 9848
subst 1756 112 7335 18424 5012
+ 1 17340
+ 9726 5
= 1 18427
= 18427 1
+ 10031 5
= 18430 1
+ 5 5487
spec 32 127 12571
+ 17 547
= 18434 25
spec 7266 1 7267
refl 7318
law 18437
subst 18435 128 5487 18436 18438
+ 10031 1
+ 17 1329
= 18440 18441
spec 12222 127 12223
spec 18442 1 18443
subst 18431 7318 18432 18439 18444
subst 18431 18432 18426 18433 18445
= 18427 13
spec 7266 5 7267
refl 7336
law 18449
subst 18447 7335 17340 18448 18450
subst 18429 17940 18426 18446 18451
subst 18428 7336 18426 18452 18450
+ 127 13
+ 267 12273
= 18455 1
+ 5 9726
= 18457 8
refl 18321
law 18459
subst 18458 7335 17340 18448 18460
spec 7278 1 7279
spec 12710 5 18462
subst 18456 18321 18426 18461 18463
= 18420 1329
refl 7317
law 18466
subst 18465 8 13 12513 18467
subst 18421 18454 18426 18464 18468
subst 18421 18426 7336 18453 18469
subst 18422 7335 112 18425 18470
subst 18421 113 17 17996 18471
mp 18418 18419 18472
intro 18473
mp 3242 1826 18474
intro 18475
gen 18476
mp 116 1826 18477
intro 18478
dne 18479
mp 1314 1826 18480
intro 18481
gen 18482
mp 116 1826 18483
intro 18484
dne 18485
intro 18486
intro 18487
gen 18488
gen 18489
gen 18490
mp 126 18417 18491
intro 18492
= 4531 1
spec 106 0 1826
= 7028 1
subst 18496 5 1 1826 14789
mp 18494 18495 18497
intro 18498
intro 18499
gen 18500
gen 18501
mp 111 18493 18502
intro 18503
= 4523 193
spec 100 51 1826
= 1 6
subst 18507 193 304 4552 17733
subst 4528 304 193 18508 4525
mp 18505 18506 18509
intro 18510
gen 18511
mp 103 18504 18512
intro 18513
spec 95 1 1826
spec 3 1 1826
mp 3 18515 18516
intro 18517
gen 18518
mp 98 18514 18519
intro 18520
= 4529 1
spec 90 0 1826
mp 18522 18523 4535
intro 18524
gen 18525
mp 93 18521 18526
intro 18527
* 69 193
* 17 221
= 18529 18530
imp 84 18531
all 18532
* 59 0
* 1 0
* 5 18535
= 18534 18536
ind 84
* 69 0
= 18539 1
* 5 0
* 17 0
= 18542 70
= 1 18541
mul0 1
law 18545
refl 18535
law 18547
subst 18544 18535 0 18546 18548
refl 18541
law 18550
subst 18543 0 18535 18549 18551
= 1 18542
mul0 5
law 18554
subst 18553 18541 0 18555 18551
subst 4636 18541 18536 18552 18556
mul0 59
law 18558
subst 18540 0 18536 18557 18559
mp 18537 18538 18560
* 421 6
= 18562 1
+ 82 69
* 421 5
+ 18565 421
= 18566 1
+ 83 69
+ 15417 421
= 18569 1
+ 59 5
* 17 18571
+ 69 17
* 112 18573
= 18574 326
= 1 17314
mulS 5 1
law 18577
refl 221
law 18579
subst 18576 221 18571 18578 18580
refl 18572
law 18582
subst 18575 18571 221 18581 18583
= 1 18574
+ 69 1
* 112 18586
+ 15417 326
= 18587 18588
spec 13125 59 13126
spec 18589 5 18590
subst 18585 18572 18568 18591 18583
subst 18570 18572 18530 18584 18592
= 18566 14571
refl 18564
law 18595
subst 18594 82 83 1826 18596
subst 18567 18568 18530 18593 18597
mulS 69 1
law 18599
subst 18563 18564 18530 18598 18600
intro 18601
gen 18602
mp 18533 18561 18603
gen 18604
gen 18605
mp 87 18528 18606
intro 18607
+ 112 17
* 18609 5
= 18610 1
* 1 18
* 5 18609
= 18613 1
+ 1364 64
+ 5300 4947
= 18616 1
+ 70 64
+ 148 4947
+ 148 1
= 18619 18620
spec 66 1 1826
spec 65 5 18622
refl 18618
law 18624
subst 18621 64 59 18623 18625
= 18616 17394
spec 65 17 18622
refl 18615
law 18629
subst 18627 1364 70 18628 18630
subst 18617 18618 77 18626 18631
* 5 113
+ 5300 59
= 18633 18634
spec 73 17 12368
spec 18635 5 18636
subst 18614 18615 77 18632 18637
* 18609 1
* 1 18609
= 18639 18640
spec 66 18 1826
spec 18641 1 18642
subst 18611 18612 77 18638 18643
gen 18644
gen 18645
gen 18646
mp 81 18608 18647
intro 18648
* 17 17519
+ 69 220
= 18650 18651
imp 72 18652
all 18653
* 5 4529
+ 59 18541
= 18655 18656
ind 72
* 17 4531
= 18659 1
= 69 1
+ 59 0
+ 69 0
= 18663 18586
refl 18662
law 18665
subst 18664 0 18541 18556 18666
= 1 18663
add0 59
law 18669
subst 18668 18662 59 18670 18666
subst 18661 18662 18656 18667 18671
= 18659 70
refl 18655
law 18674
subst 18673 4529 1 4535 18675
subst 18660 59 18656 18672 18676
mp 18657 18658 18677
* 112 17534
= 18679 1
* 17 9
* 112 17532
= 18682 1
+ 68 17
* 112 18
+ 18685 112
= 18686 1
+ 71 17
+ 421 148
+ 18689 112
= 18690 1
+ 70 17
+ 69 18692
+ 148 112
+ 421 18694
+ 421 1
= 18695 18696
mulS 17 1
law 18698
subst 17234 220 18692 18699 17236
refl 18693
law 18701
subst 18697 18692 220 18700 18702
+ 18689 1
+ 421 18620
= 18704 18705
+ 6366 5
+ 18707 1
+ 6366 8
= 18708 18709
all 18710
spec 23 69 1826
spec 18711 70 18712
spec 18706 17 18713
subst 18691 18693 18651 18703 18714
= 18686 7286
refl 18684
law 18717
subst 18716 68 71 1826 18718
subst 18687 18688 18651 18715 18719
mulS 17 8
law 18721
subst 18683 18684 18651 18720 18722
= 18679 326
refl 18650
law 18725
subst 18724 17519 9 17537 18726
subst 18680 18681 18651 18723 18727
intro 18728
gen 18729
mp 18654 18678 18730
gen 18731
gen 18732
mp 75 18649 18733
intro 18734
= 221 16280
imp 65 18736
all 18737
= 18535 48
ind 65
= 18541 1
* 0 5
= 1 18742
spec 49 1 1826
refl 48
law 18745
subst 18743 48 0 18744 18746
subst 18741 0 48 18747 18546
mp 18739 18740 18748
= 17314 1
= 18573 1
+ 64 5
* 6 17
= 1 18753
spec 62 1 1826
spec 61 5 18755
refl 16280
law 18757
subst 18754 16280 18752 18756 18758
= 18573 42
refl 18571
law 18761
subst 18760 59 64 1826 18762
subst 18751 18752 16280 18759 18763
subst 18750 18571 16280 18764 18578
intro 18765
gen 18766
mp 18738 18749 18767
gen 18768
mp 67 18735 18769
intro 18770
* 6 193
+ 221 193
= 18772 18773
imp 61 18774
all 18775
+ 18535 0
= 16399 18777
ind 61
= 16403 1
+ 18541 0
= 1 18781
add0 18535
law 18783
refl 18777
law 18785
subst 18782 18777 18535 18784 18786
subst 4636 18535 18777 18787 18549
subst 18780 0 18777 18788 16407
mp 18778 18779 18789
* 168 6
= 18791 1
+ 15016 168
= 18793 1
+ 60 6
+ 69 5
+ 18796 168
= 18797 1
+ 60 5
s 18799
+ 18796 17
s 18801
= 18802 1
+ 18571 1
s 18804
+ 18573 5
s 18806
= 18807 1
+ 18571 193
+ 18573 6
= 18810 17758
refl 18809
law 18812
subst 18811 18571 221 18581 18813
= 1 18810
addS 18571 1
law 18816
subst 18815 18809 18805 18817 18813
subst 18808 18809 18773 18814 18818
= 18802 193
+ 18796 1
+ 18586 5
= 18821 18822
+ 517 1
+ 18696 5
= 18824 18825
all 18826
spec 29 59 1826
spec 18827 1 18828
spec 18823 5 18829
refl 18800
law 18831
subst 18820 18799 18804 18830 18832
subst 18803 18805 18773 18819 18833
addS 60 5
law 18835
subst 18798 18800 18773 18834 18836
= 18793 17762
subst 18838 58 60 1826 16527
subst 18794 18795 18773 18837 18839
mulS 6 1
law 18841
subst 18792 16525 18773 18840 18842
intro 18843
gen 18844
mp 18776 18790 18845
gen 18846
mp 63 18771 18847
intro 18848
* 51 193
= 18850 193
imp 56 18851
all 18852
* 51 0
= 18854 0
ind 56
mul0 51
law 18857
mp 18855 18856 18858
* 51 6
= 18860 1
+ 55 51
+ 233 51
= 18863 1
+ 55 0
s 18865
+ 233 0
s 18867
= 18868 1
subst 4545 55 1 1826 4547
= 18868 193
add0 55
law 18872
refl 18866
law 18874
subst 18871 18865 55 18873 18875
subst 18869 4513 193 18870 18876
addS 55 0
law 18878
subst 18864 18866 193 18877 18879
mulS 51 1
law 18881
subst 18861 18862 193 18880 18882
intro 18883
gen 18884
mp 18853 18859 18885
mp 57 18849 18886
intro 18887
= 12315 1
+ 18535 1
+ 18541 5
= 18891 1
= 18891 13
refl 18890
law 18894
subst 18893 18535 0 18546 18895
subst 18892 2 1 18516 18896
mulS 1 0
law 18898
subst 18889 18890 1 18897 18899
gen 18900
mp 54 18888 18901
intro 18902
* 0 193
= 18904 0
imp 49 18905
all 18906
* 0 0
= 18908 0
ind 49
mul0 0
law 18911
mp 18909 18910 18912
* 0 6
= 18914 1
+ 48 0
+ 18742 0
= 18917 1
add0 48
law 18919
subst 18918 48 0 1826 18920
mulS 0 1
law 18922
subst 18915 18916 0 18921 18923
intro 18924
gen 18925
mp 18907 18913 18926
mp 50 18903 18927
intro 18928
= 113 25
imp 18930 2677
= 128 8
imp 18932 17247
all 18933
spec 40 17 1826
spec 18934 5 18935
spec 18931 1 18936
= 135 1
= 17815 1
spec 14 5 4524
subst 18939 13 8 18940 1826
subst 18938 42 8 18941 17851
mp 36 18937 18942
intro 18943
gen 18944
gen 18945
gen 18946
mp 47 18929 18947
intro 18948
+ 17 193
= 18950 17519
imp 18951 37
imp 38 18952
all 18953
= 4531 4529
imp 18955 104
ind 38
subst 18496 4529 1 4535 1826
subst 4643 4531 1 18958 17774
intro 18959
mp 18956 18957 18960
= 17810 9
inj 25 8
law 18963
+ 112 6
= 18965 1
subst 18966 17519 9 17537 1826
= 1 18965
addS 17 1
law 18969
refl 18950
law 18971
subst 18968 18950 17810 18970 18972
subst 17813 18950 9 18967 18973
mp 18962 18964 18974
mp 36 1826 18975
intro 18976
intro 18977
gen 18978
mp 18954 18961 18979
gen 18980
gen 18981
mp 41 18949 18982
intro 18983
+ 112 18
= 18985 1
+ 18609 5
= 18987 1
+ 12273 1
+ 17 112
+ 18990 1
= 18991 12976
spec 12222 17 12223
spec 18992 1 18993
= 18987 13
spec 7287 5 7288
refl 19
law 18997
subst 18995 18 12273 18996 18998
subst 18988 18989 31 18994 18999
= 1 18987
+ 18609 1
= 19002 12975
spec 7338 5 7339
spec 19003 1 19004
subst 19001 19 20 19005 18998
subst 18986 19 31 19000 19006
gen 19007
gen 19008
gen 19009
mp 35 18984 19010
intro 19011
+ 17 13
+ 135 17
= 1 19014
spec 7338 1 7339
spec 12221 5 19016
refl 26
law 19018
subst 19015 26 19013 19017 19019
= 18985 113
refl 20
law 19022
subst 19021 8 13 12513 19023
subst 18986 19013 26 19020 19024
subst 18988 20 26 19025 19005
gen 19026
gen 19027
gen 19028
mp 30 19012 19029
intro 19030
+ 18 193
+ 17 17519
= 19032 19033
imp 21 19034
all 19035
+ 8 0
+ 5 4529
= 19037 19038
ind 21
+ 18 0
= 19041 1
= 18 25
= 1 4531
refl 4529
law 19045
subst 19044 4529 1 4535 19046
refl 8
law 19048
subst 19043 1 4529 19047 19049
add0 8
law 19051
subst 19042 8 19038 19050 19052
mp 19039 19040 19053
+ 18609 6
= 19055 1
s 19
s 18987
= 19058 1
s 20
s 18985
= 19061 1
+ 17 9
+ 112 17532
= 19064 113
refl 19063
law 19066
subst 19065 9 17519 17540 19067
= 1 19064
addS 17 8
law 19070
subst 19069 19063 19060 19071 19067
subst 19062 19063 19033 19068 19072
= 19058 193
refl 19057
law 19075
subst 19074 19 20 1826 19076
subst 19059 19060 19033 19073 19077
addS 18 1
law 19079
subst 19056 19057 19033 19078 19080
intro 19081
gen 19082
mp 19036 19054 19083
gen 19084
gen 19085
mp 24 19031 19086
intro 19087
= 17519 14760
imp 14 19089
all 19090
= 4529 2
ind 14
+ 0 5
= 1 19094
refl 2
law 19096
subst 19095 2 1 18516 19097
subst 18494 1 2 19098 4535
mp 19092 19093 19099
s 13
= 1 14763
spec 11 1 1826
spec 10 5 19103
subst 19102 14760 19101 19104 14810
= 17532 193
refl 9
law 19107
subst 19106 8 13 1826 19108
subst 17533 19101 14760 19105 19109
subst 17770 9 14760 19110 17537
intro 19111
gen 19112
mp 19091 19100 19113
gen 19114
mp 16 19088 19115
intro 19116
+ 6 193
s 17519
= 19118 19119
imp 10 19120
all 19121
+ 193 0
= 19123 4530
ind 10
+ 6 0
= 19126 1
subst 17714 1 4529 19047 17733
add0 193
law 19129
subst 19127 193 4530 19128 19130
mp 19124 19125 19131
+ 168 6
= 19133 1
s 7
s 14766
= 19136 1
s 9
s 17532
= 19139 193
refl 19138
law 19141
subst 19140 9 17519 17540 19142
= 19136 193
refl 19135
law 19145
subst 19144 7 9 1826 19146
subst 19137 19138 19119 19143 19147
addS 6 1
law 19149
subst 19134 19135 19119 19148 19150
intro 19151
gen 19152
mp 19122 19132 19153
gen 19154
mp 12 19117 19155
intro 19156
+ 0 193
= 19158 193
imp 3 19159
all 19160
+ 0 0
= 19162 0
ind 3
add0 0
law 19165
mp 19163 19164 19166
+ 0 6
= 19168 1
s 2
s 19094
= 19171 193
refl 19170
law 19173
subst 19172 2 1 1826 19174
addS 0 1
law 19176
subst 19169 19170 193 19175 19177
intro 19178
gen 19179
mp 19161 19167 19180
mp 4 19157 19181"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 6 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((n1 = 0) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))) → (((∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False))) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((n1 = 0) → False) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → (∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → False) → (n2 = 0))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))) ∧ ((∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → False) → (n2 = 0))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))) → (∃ n2 : Nat, ((n0 * n2) = n1)))))))) :=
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
