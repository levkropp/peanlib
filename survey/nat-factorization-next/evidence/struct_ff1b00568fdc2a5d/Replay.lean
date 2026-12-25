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
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
= 5 0
imp 26 7
= 4 12
imp 28 7
all 29
imp 30 7
v n3
= 11 32
imp 33 7
all 34
imp 35 7
= 3 12
imp 18 37
imp 36 38
all 39
imp 40 7
imp 31 41
imp 42 7
+ 32 3
= 44 1
imp 45 7
all 46
imp 47 7
imp 48 26
= 32 0
imp 50 26
* 1 5
s 52
= 4 53
imp 54 7
all 55
imp 56 7
* 3 53
+ 58 1
= 12 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 57 64
imp 65 7
s 12
+ 67 3
v n7
= 68 69
imp 70 7
all 71
imp 72 7
s 5
+ 74 3
* 67 32
s 76
= 75 77
imp 78 7
all 79
imp 80 7
v n4
* 3 77
+ 83 5
= 82 84
imp 85 7
all 86
imp 87 7
imp 88 7
imp 81 89
imp 90 7
v n8
* 5 92
s 93
+ 94 3
s 67
* 96 32
s 97
= 95 98
imp 99 7
all 100
imp 101 7
* 3 98
+ 103 93
= 82 104
imp 105 7
all 106
imp 107 7
imp 108 7
imp 102 109
imp 110 7
imp 91 111
imp 73 112
all 113
all 114
s 32
+ 116 3
v n5
s 118
* 119 5
s 120
= 117 121
imp 122 7
all 123
imp 124 7
* 3 121
+ 126 32
= 12 127
imp 128 7
all 129
imp 130 7
imp 131 7
imp 125 132
imp 133 7
imp 134 7
imp 115 135
imp 136 7
imp 137 7
imp 66 138
imp 139 7
imp 140 7
all 141
imp 142 7
imp 143 7
all 144
imp 145 7
* 3 5
= 147 82
imp 148 7
imp 146 149
imp 150 7
imp 151 7
all 152
imp 153 7
= 4 32
imp 155 7
all 156
imp 157 7
imp 50 7
* 32 3
= 160 5
imp 161 7
all 162
imp 163 7
imp 164 7
imp 159 165
imp 158 166
imp 167 7
imp 154 168
imp 169 7
imp 170 7
imp 51 171
imp 172 7
imp 173 7
imp 49 174
imp 175 7
imp 176 7
all 177
imp 178 7
imp 43 179
imp 43 7
= 3 0
imp 181 182
imp 183 7
imp 180 184
imp 185 7
+ 1 3
= 187 5
imp 188 7
all 189
imp 190 7
imp 186 191
all 192
imp 16 193
imp 27 194
imp 25 195
all 196
all 197"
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
imp 912 1823
imp 1823 912
imp 1825 89
imp 1824 1826
imp 1827 89
imp 192 1828
imp 1515 1829
all 1830
all 1831
imp 1549 317
all 1833
imp 356 1834
imp 1834 356
imp 1836 89
imp 1835 1837
imp 1400 89
= 232 5
imp 1840 89
all 1841
imp 1842 89
= 1 5
imp 1508 1844
imp 356 1845
all 1846
imp 1847 89
imp 1843 1848
imp 1849 89
hyp
spec 1831 1 1851
spec 1830 5 1852
mp 1850 1853 1851
mp 1839 1854 1851
mp 1835 1851 1851
intro 1856
intro 1857
mp 1838 1855 1858
intro 1859
dne 1860
mp 356 1861 1851
intro 1862
intro 1863
intro 1864
gen 1865
gen 1866
intro 1867
imp 1784 845
all 1869
all 1870
imp 1871 1803
imp 1872 89
imp 1873 89
imp 247 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 356
all 1883
imp 1884 1823
imp 1823 1884
imp 1886 89
imp 1885 1887
imp 1784 1012
all 1889
all 1890
imp 1891 1803
imp 1892 89
imp 1893 89
imp 247 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 356
all 1903
imp 1768 317
all 1905
imp 1904 1906
imp 1906 1904
imp 1908 89
imp 1907 1909
imp 1910 89
imp 192 1911
imp 1755 1912
imp 1209 356
all 1914
= 59 584
imp 1916 89
all 1917
imp 1918 89
= 1 267
imp 1508 1920
imp 1919 1921
all 1922
imp 1923 89
imp 1233 1924
imp 1925 89
imp 1675 1403
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1219 1687
imp 1641 1932
imp 1933 89
imp 1931 1934
imp 1935 89
imp 1936 89
imp 1402 1937
imp 1938 89
imp 1939 89
imp 1660 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1926 1945
imp 1926 89
imp 1947 191
imp 1948 89
imp 1946 1949
imp 1950 89
imp 1951 121
all 1952
imp 1915 1953
imp 1953 1915
imp 1955 89
imp 1954 1956
imp 1957 89
imp 192 1958
imp 1762 1959
all 1960
spec 1779 5 1851
spec 1961 51 1962
spec 1913 1 1963
mp 1515 1964 1851
mp 192 1965 1851
mp 1885 1851 1851
intro 1967
intro 1968
mp 1888 1966 1969
intro 1970
dne 1971
+ 635 1
= 1973 1789
imp 1974 89
all 1975
imp 1976 89
+ 1794 267
= 17 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1985 89
imp 1871 1986
imp 1987 89
imp 1988 89
imp 247 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
= 634 1789
imp 1998 89
all 1999
imp 2000 89
+ 1794 127
= 17 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2001 2007
imp 2008 89
imp 2009 89
imp 1891 2010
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
imp 1902 104
imp 2021 2022
imp 1784 1100
all 2024
all 2025
imp 2026 2010
imp 2027 89
imp 2028 89
imp 247 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2026 1803
imp 2038 89
imp 2039 89
imp 247 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 104
imp 2037 2049
all 2050
imp 1253 1067
imp 2052 89
imp 2053 89
imp 247 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 1264 104
imp 2062 2063
all 2064
all 2065
spec 1083 17 1851
spec 2066 51 2067
spec 2051 1 2068
spec 2023 17 2069
mp 1882 2070 1851
spec 1814 17 1851
mp 1997 2071 2072
refl 1
law 2074
subst 1844 1 17 2073 2075
subst 488 17 1 2076 1851
intro 2077
gen 2078
mp 1884 1972 2079
intro 2080
mp 1824 1851 2081
imp 1784 937
all 2083
all 2084
imp 2085 2010
imp 2086 89
imp 2087 89
imp 247 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
mp 1886 1851 1851
intro 2097
intro 2098
mp 1888 1966 2099
intro 2100
dne 2101
mp 1823 2102 1851
spec 1883 5 2103
spec 1814 5 1851
mp 2096 2104 2105
intro 2106
mp 1825 2082 2107
intro 2108
intro 2109
intro 2110
gen 2111
gen 2112
mp 1832 1868 2113
intro 2114
imp 2085 1803
imp 2116 89
imp 2117 89
imp 247 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
spec 56 1 1851
* 112 127
s 2128
+ 2129 1
= 2130 1789
imp 2131 89
all 2132
imp 2133 89
+ 1794 2128
= 17 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2134 2140
imp 2141 89
imp 2142 89
imp 2085 2143
imp 2144 89
imp 2145 89
imp 247 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 964 2154
spec 902 1 1851
spec 901 0 2156
spec 2155 51 2157
spec 302 1 1851
mp 302 2158 2159
subst 2126 55 1 2127 2160
gen 2161
mp 1815 2115 2162
intro 2163
imp 1675 1523
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 1372 1687
imp 1641 2170
imp 2171 89
imp 2169 2172
imp 2173 89
imp 2174 89
imp 1521 2175
imp 2176 89
imp 2177 89
imp 1660 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 707
spec 2184 1 1851
mp 1763 1851 1851
intro 2186
intro 2187
mp 1767 1851 2188
intro 2189
dne 2190
mp 1762 2191 1851
mp 1491 2185 2192
intro 2193
gen 2194
intro 2195
imp 1168 1352
imp 2197 89
imp 2198 89
imp 247 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 356
all 2208
imp 1945 707
all 2210
imp 2209 2211
imp 2211 2209
imp 2213 89
imp 2212 2214
imp 2215 89
imp 192 2216
imp 1412 2217
imp 1264 356
all 2219
+ 591 1
= 2221 51
imp 2222 89
all 2223
imp 2224 89
imp 2225 1400
v n12
* 5 2227
s 2228
+ 2229 1
= 2230 273
imp 2231 89
all 2232
imp 2233 89
+ 278 2228
= 127 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2234 2240
imp 2241 89
imp 266 2242
imp 996 2243
all 2244
all 2245
imp 2246 1031
imp 2247 89
imp 2248 89
imp 247 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 1403
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
= 232 591
imp 2263 89
all 2264
imp 2265 89
* 591 1
= 2267 5
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 1219 2272
imp 2266 2273
imp 2274 89
imp 2262 2275
imp 2276 89
imp 2277 89
imp 1402 2278
imp 2279 89
imp 2280 89
imp 2226 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 121
all 2287
imp 2220 2288
imp 2288 2220
imp 2290 89
imp 2289 2291
imp 2292 89
imp 192 2293
imp 1233 2294
all 2295
spec 1502 17 1851
spec 2296 5 2297
spec 2218 1 2298
mp 1469 1851 1851
intro 2300
intro 2301
mp 1754 1851 2302
intro 2303
dne 2304
mp 1469 2299 2305
mp 192 2306 1851
mp 1494 1851 1851
intro 2308
intro 2309
mp 1497 2307 2310
intro 2311
dne 2312
mp 1471 2313 1851
mp 1493 2196 2314
intro 2315
mp 1771 1851 2316
mp 1495 1851 1851
intro 2318
intro 2319
mp 1497 2307 2320
intro 2321
dne 2322
imp 1926 2183
imp 2324 1949
imp 2325 89
imp 2326 89
all 2327
imp 1042 1677
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 1642 1529
imp 1469 2334
imp 2335 89
imp 2333 2336
imp 2337 89
imp 2338 89
imp 1661 2339
imp 2340 89
imp 2341 89
imp 1520 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 1515 2347
imp 2348 1547
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
spec 1553 5 1851
spec 2353 112 2354
= 1329 5
imp 2356 89
all 2357
imp 2358 89
imp 1596 1218
imp 1165 1616
all 2361
all 2362
imp 2363 1352
imp 2364 89
imp 2365 89
imp 247 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 1523
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 2172
imp 2380 89
imp 2381 89
imp 1336 2382
imp 2383 89
imp 2384 89
imp 2360 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2225 1218
imp 1598 1218
imp 1165 2243
all 2393
all 2394
imp 2395 1352
imp 2396 89
imp 2397 89
imp 247 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 1677
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 1642 2272
imp 2266 2412
imp 2413 89
imp 2411 2414
imp 2415 89
imp 2416 89
imp 2392 2417
imp 2418 89
imp 2419 89
imp 2391 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2257 1677
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 2414
imp 2431 89
imp 2432 89
imp 1661 2433
imp 2434 89
imp 2435 89
imp 2226 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 104
imp 2425 2442
+ 762 1
= 2444 51
imp 2445 89
all 2446
imp 2447 89
imp 2448 1218
= 267 0
imp 2450 1218
v n13
* 5 2452
s 2453
+ 2454 1
= 2455 273
imp 2456 89
all 2457
imp 2458 89
+ 278 2453
= 127 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2459 2465
imp 2466 89
imp 266 2467
imp 1165 2468
all 2469
all 2470
imp 2471 1352
imp 2472 89
imp 2473 89
imp 247 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
= 64 584
imp 2483 89
imp 2482 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
= 232 762
imp 2490 89
all 2491
imp 2492 89
imp 2450 89
* 762 1
= 2495 5
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2494 2500
imp 2493 2501
imp 2502 89
imp 2489 2503
imp 2504 89
imp 2505 89
imp 2451 2506
imp 2507 89
imp 2508 89
imp 2449 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2448 1400
imp 2450 1400
imp 996 2468
all 2517
all 2518
imp 2519 1031
imp 2520 89
imp 2521 89
imp 247 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 2484
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 2503
imp 2536 89
imp 2537 89
imp 2516 2538
imp 2539 89
imp 2540 89
imp 2515 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 104
imp 2514 2547
all 2548
+ 795 1
= 2550 51
imp 2551 89
all 2552
imp 2553 89
imp 2554 1218
v n14
* 5 2556
s 2557
+ 2558 1
= 2559 273
imp 2560 89
all 2561
imp 2562 89
+ 278 2557
= 127 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 2563 2569
imp 2570 89
imp 266 2571
imp 1165 2572
all 2573
all 2574
imp 2575 1352
imp 2576 89
imp 2577 89
imp 247 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 1523
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
= 232 795
imp 2592 89
all 2593
imp 2594 89
* 795 1
= 2596 5
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 1372 2601
imp 2595 2602
imp 2603 89
imp 2591 2604
imp 2605 89
imp 2606 89
imp 1336 2607
imp 2608 89
imp 2609 89
imp 2555 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2554 1400
imp 996 2572
all 2617
all 2618
imp 2619 1031
imp 2620 89
imp 2621 89
imp 247 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 1523
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 2604
imp 2636 89
imp 2637 89
imp 1521 2638
imp 2639 89
imp 2640 89
imp 2616 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 104
imp 2615 2647
all 2648
all 2649
spec 1747 127 1851
spec 2650 17 2651
spec 2549 1 2652
spec 2443 5 2653
mp 2324 1851 1851
intro 2655
intro 2656
mp 2325 1851 2657
intro 2658
dne 2659
mp 1926 2660 1851
mp 2183 2654 2661
mp 2390 2662 1851
= 59 591
imp 2664 89
all 2665
imp 2666 89
= 1 584
imp 1508 2668
imp 2667 2669
all 2670
imp 2671 89
imp 1641 2672
imp 2673 89
imp 2674 2441
imp 2674 89
imp 2676 191
imp 2677 89
imp 2675 2678
imp 2679 89
imp 2680 2359
spec 2681 1 1851
mp 2326 2682 1851
subst 2359 1 5 2663 2683
mp 1314 1851 2684
intro 2685
gen 2686
mp 2328 2355 2687
intro 2688
dne 2689
intro 2690
gen 2691
mp 1493 2323 2692
intro 2693
mp 1772 2317 2694
intro 2695
intro 2696
intro 2697
gen 2698
gen 2699
gen 2700
mp 1780 2164 2701
intro 2702
imp 2374 1677
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 1690
imp 2709 89
imp 2710 89
imp 2392 2711
imp 2712 89
imp 2713 89
imp 2360 2714
imp 2715 89
imp 2716 89
all 2717
= 112 17
= 1364 267
imp 2720 89
imp 1630 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
= 1643 17
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 1642 2731
imp 1641 2732
imp 2733 89
imp 2726 2734
imp 2735 89
imp 2736 89
imp 1599 2737
imp 2738 89
imp 2739 89
imp 1597 2740
imp 2741 89
imp 2225 1598
imp 2450 1598
= 169 1234
imp 2745 89
all 2746
imp 2747 89
imp 2748 2243
all 2749
all 2750
s 762
* 2752 5
s 2753
= 737 2754
imp 2755 89
all 2756
imp 2757 89
* 1 2754
+ 2759 112
= 17 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2758 2765
imp 2766 89
imp 2767 89
imp 2751 2768
imp 2769 89
imp 2770 89
imp 247 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
= 1043 584
imp 2780 89
imp 2779 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
= 2267 112
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2494 2791
imp 2266 2792
imp 2793 89
imp 2786 2794
imp 2795 89
imp 2796 89
imp 2744 2797
imp 2798 89
imp 2799 89
imp 2743 2800
imp 2801 89
imp 2225 1335
imp 2450 1335
imp 1277 2243
all 2805
all 2806
imp 2807 1297
imp 2808 89
imp 2809 89
imp 247 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 2484
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2494 2272
imp 2266 2824
imp 2825 89
imp 2823 2826
imp 2827 89
imp 2828 89
imp 2804 2829
imp 2830 89
imp 2831 89
imp 2803 2832
imp 2833 89
= 127 112
imp 2834 2835
imp 2802 2836
imp 2448 2450
= 584 0
imp 2839 2450
= 169 1600
imp 2841 89
all 2842
imp 2843 89
imp 2844 2468
all 2845
all 2846
s 795
* 2848 5
s 2849
= 737 2850
imp 2851 89
all 2852
imp 2853 89
* 1 2850
+ 2855 112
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
imp 247 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
* 1 127
= 2876 591
imp 2877 89
imp 2875 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2839 89
= 2495 127
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2884 2889
imp 2493 2890
imp 2891 89
imp 2883 2892
imp 2893 89
imp 2894 89
imp 2840 2895
imp 2896 89
imp 2897 89
imp 2838 2898
imp 2899 89
imp 2839 1400
= 64 591
imp 2902 89
imp 2530 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2884 2500
imp 2493 2909
imp 2910 89
imp 2908 2911
imp 2912 89
imp 2913 89
imp 2901 2914
imp 2915 89
imp 2916 89
imp 2515 2917
imp 2918 89
= 267 5
imp 2919 2920
imp 2900 2921
all 2922
imp 2554 2839
= 591 0
imp 2925 2839
= 169 2227
imp 2927 89
all 2928
imp 2929 89
imp 2930 2572
all 2931
all 2932
s 1234
* 2934 5
s 2935
= 737 2936
imp 2937 89
all 2938
imp 2939 89
* 1 2936
+ 2941 112
= 17 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2940 2947
imp 2948 89
imp 2949 89
imp 2933 2950
imp 2951 89
imp 2952 89
imp 247 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
= 1043 762
imp 2962 89
imp 2961 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2925 89
= 2596 112
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2969 2974
imp 2595 2975
imp 2976 89
imp 2968 2977
imp 2978 89
imp 2979 89
imp 2926 2980
imp 2981 89
imp 2982 89
imp 2924 2983
imp 2984 89
imp 2925 1400
= 64 762
imp 2987 89
imp 2630 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2969 2601
imp 2595 2994
imp 2995 89
imp 2993 2996
imp 2997 89
imp 2998 89
imp 2986 2999
imp 3000 89
imp 3001 89
imp 2616 3002
imp 3003 89
= 584 5
imp 3004 3005
imp 2985 3006
all 3007
all 3008
+ 1234 1
= 3010 51
imp 3011 89
all 3012
imp 3013 89
imp 3014 1335
= 762 0
imp 3016 1335
v n15
* 5 3018
s 3019
+ 3020 1
= 3021 273
imp 3022 89
all 3023
imp 3024 89
+ 278 3019
= 127 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 3025 3031
imp 3032 89
imp 266 3033
imp 1277 3034
all 3035
all 3036
imp 3037 1297
imp 3038 89
imp 3039 89
imp 247 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
= 1043 795
imp 3049 89
imp 3048 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
= 232 1234
imp 3056 89
all 3057
imp 3058 89
imp 3016 89
* 1234 1
= 3061 112
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3060 3066
imp 3059 3067
imp 3068 89
imp 3055 3069
imp 3070 89
imp 3071 89
imp 3017 3072
imp 3073 89
imp 3074 89
imp 3015 3075
imp 3076 89
imp 3014 1400
imp 3016 1400
imp 996 3034
all 3080
all 3081
imp 3082 1031
imp 3083 89
imp 3084 89
imp 247 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
= 64 795
imp 3094 89
imp 3093 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
= 3061 5
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3060 3105
imp 3059 3106
imp 3107 89
imp 3100 3108
imp 3109 89
imp 3110 89
imp 3079 3111
imp 3112 89
imp 3113 89
imp 3078 3114
imp 3115 89
imp 3116 1699
imp 3077 3117
all 3118
all 3119
all 3120
+ 1600 1
= 3122 51
imp 3123 89
all 3124
imp 3125 89
imp 3126 1335
v n16
* 5 3128
s 3129
+ 3130 1
= 3131 273
imp 3132 89
all 3133
imp 3134 89
+ 278 3129
= 127 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3135 3141
imp 3142 89
imp 266 3143
imp 1277 3144
all 3145
all 3146
imp 3147 1297
imp 3148 89
imp 3149 89
imp 247 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 1632
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
= 232 1600
imp 3164 89
all 3165
imp 3166 89
* 1600 1
= 3168 112
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 1642 3173
imp 3167 3174
imp 3175 89
imp 3163 3176
imp 3177 89
imp 3178 89
imp 1599 3179
imp 3180 89
imp 3181 89
imp 3127 3182
imp 3183 89
imp 3126 1400
imp 996 3144
all 3186
all 3187
imp 3188 1031
imp 3189 89
imp 3190 89
imp 247 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 1677
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
= 3168 5
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 1642 3209
imp 3167 3210
imp 3211 89
imp 3204 3212
imp 3213 89
imp 3214 89
imp 1661 3215
imp 3216 89
imp 3217 89
imp 3185 3218
imp 3219 89
imp 3220 1699
imp 3184 3221
all 3222
all 3223
all 3224
all 3225
spec 1706 267 1851
spec 3226 127 3227
spec 3121 112 3228
spec 3009 5 3229
spec 2923 17 3230
spec 2837 1 3231
mp 2742 3232 1851
mp 2716 3233 1851
mp 2719 1851 3234
intro 3235
gen 3236
mp 2718 1851 3237
intro 3238
dne 3239
mp 37 1851 3240
intro 3241
gen 3242
mp 1725 1851 3243
intro 3244
dne 3245
intro 3246
intro 3247
gen 3248
gen 3249
gen 3250
gen 3251
mp 1748 2703 3252
intro 3253
imp 1596 89
= 25 127
imp 3256 89
all 3257
imp 3258 89
= 8 267
imp 3260 89
all 3261
imp 3262 89
= 127 1
imp 3263 3264
imp 2359 3265
spec 214 112 1851
spec 3266 5 3267
imp 1630 1919
all 3269
imp 3270 1314
imp 1314 3270
imp 3272 89
imp 3271 3273
imp 1675 1676
all 3275
imp 2406 2483
all 3277
imp 2779 2667
all 3279
= 1329 112
imp 3281 89
all 3282
imp 3283 89
imp 3280 3284
imp 3284 3280
imp 3286 89
imp 3285 3287
imp 3288 89
imp 2272 3289
imp 3278 3290
imp 2494 3291
imp 2266 3292
imp 2530 2902
all 3294
= 59 762
imp 3296 89
all 3297
imp 3298 89
imp 2875 3299
all 3300
= 1592 17
imp 3302 89
all 3303
imp 3304 89
imp 3301 3305
imp 3305 3301
imp 3307 89
imp 3306 3308
imp 3309 89
imp 2500 3310
imp 3295 3311
imp 2884 3312
imp 2493 3313
all 3314
imp 2630 1265
all 3316
imp 2961 569
all 3318
= 2221 17
imp 3320 89
all 3321
imp 3322 89
imp 3319 3323
imp 3323 3319
imp 3325 89
imp 3324 3326
imp 3327 89
imp 2601 3328
imp 3317 3329
imp 1219 3330
imp 2595 3331
all 3332
all 3333
imp 3093 1265
all 3335
imp 3048 569
all 3337
imp 3338 1314
imp 1314 3338
imp 3340 89
imp 3339 3341
imp 3342 89
imp 3105 3343
imp 3336 3344
imp 1219 3345
imp 3059 3346
all 3347
all 3348
all 3349
spec 1327 267 1851
spec 3350 112 3351
spec 3334 127 3352
spec 3315 5 3353
spec 3293 1 3354
= 2221 5
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
= 7 591
imp 3361 89
all 3362
imp 3363 89
imp 3360 3364
spec 631 267 1851
spec 3365 51 3366
mp 3255 3367 1851
mp 1641 3355 3368
mp 1642 3369 1851
imp 2406 2484
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 2826
imp 3376 89
imp 3377 89
imp 2451 3378
imp 3379 89
imp 3380 89
imp 2391 3381
imp 3382 89
imp 3383 3278
imp 2919 3295
all 3385
imp 2630 1403
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 1219 2601
imp 2595 3392
imp 3393 89
imp 3391 3394
imp 3395 89
imp 3396 89
imp 1402 3397
imp 3398 89
imp 3399 89
imp 2616 3400
imp 3401 89
imp 3402 3317
all 3403
all 3404
spec 1434 267 1851
spec 3405 127 3406
spec 3386 5 3407
spec 3384 1 3408
mp 1698 3409 1851
mp 3276 3370 3410
imp 3383 2825
imp 2919 2910
all 3413
imp 3402 3393
all 3415
all 3416
spec 1439 267 1851
spec 3417 127 3418
spec 3414 5 3419
spec 3412 1 3420
mp 1698 3421 1851
mp 1641 3422 3368
mp 1642 3423 1851
mp 1687 3411 3424
mp 3271 1851 1851
intro 3426
intro 3427
mp 3274 3425 3428
intro 3429
dne 3430
imp 2779 2484
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 2826
imp 3437 89
imp 3438 89
imp 2744 3439
imp 3440 89
imp 3441 89
imp 2743 3442
imp 3443 89
imp 3444 3280
imp 2530 3299
all 3446
imp 2919 3447
all 3448
imp 2630 569
all 3450
imp 3402 3451
all 3452
all 3453
spec 1560 267 1851
spec 3454 127 3455
spec 3449 112 3456
spec 3445 17 3457
mp 1659 3458 1851
mp 3270 3431 3459
mp 1314 3268 3460
imp 1675 1919
all 3462
imp 3463 3259
imp 3259 3463
imp 3465 89
imp 3464 3466
imp 1630 1631
all 3468
imp 2779 2483
all 3470
imp 2406 2667
all 3472
= 113 267
imp 3474 89
all 3475
imp 3476 89
imp 3473 3477
imp 3477 3473
imp 3479 89
imp 3478 3480
imp 3481 89
imp 2272 3482
imp 3471 3483
imp 2494 3484
imp 2266 3485
imp 1277 2468
all 3487
all 3488
imp 3489 1297
imp 3490 89
imp 3491 89
imp 247 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 3299
all 3501
imp 3502 1314
imp 1314 3502
imp 3504 89
imp 3503 3505
imp 3506 89
imp 2500 3507
imp 3295 3508
imp 2884 3509
imp 2493 3510
all 3511
imp 2748 2572
all 3513
all 3514
imp 3515 2768
imp 3516 89
imp 3517 89
imp 247 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 569
all 3527
= 1329 17
imp 3529 89
all 3530
imp 3531 89
imp 3528 3532
imp 3532 3528
imp 3534 89
imp 3533 3535
imp 3536 89
imp 2601 3537
imp 3317 3538
imp 1219 3539
imp 2595 3540
all 3541
all 3542
spec 3350 5 3351
spec 3543 127 3544
spec 3512 112 3545
spec 3486 17 3546
mp 1641 3547 3368
mp 1642 3548 1851
imp 3444 3471
spec 3386 112 3407
spec 3550 17 3551
mp 1659 3552 1851
mp 3469 3549 3553
imp 3444 2825
spec 3414 112 3419
spec 3555 17 3556
mp 1659 3557 1851
mp 1641 3558 3368
mp 1642 3559 1851
mp 1648 3554 3560
mp 3464 1851 1851
intro 3562
intro 3563
mp 3467 3561 3564
intro 3565
dne 3566
imp 3383 3473
spec 3449 5 3456
spec 3568 1 3569
mp 1698 3570 1851
mp 3463 3567 3571
mp 3259 3461 3572
mp 1699 1851 3573
intro 3574
imp 1675 1565
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 1571 1687
imp 1641 3581
imp 3582 89
imp 3580 3583
imp 3584 89
imp 3585 89
imp 1563 3586
imp 3587 89
imp 3588 89
imp 1660 3589
imp 3590 89
imp 1562 1218
imp 2406 1565
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 1571 2272
imp 2266 3598
imp 3599 89
imp 3597 3600
imp 3601 89
imp 3602 89
imp 3592 3603
imp 3604 89
imp 3605 89
imp 2391 3606
imp 3607 89
imp 3608 1218
imp 2530 1565
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 1571 2500
imp 2493 3615
imp 3616 89
imp 3614 3617
imp 3618 89
imp 3619 89
imp 1563 3620
imp 3621 89
imp 3622 89
imp 2515 3623
imp 3624 89
imp 3625 1400
all 3626
spec 1585 267 1851
spec 3627 5 3628
spec 3609 1 3629
imp 191 1218
= 1364 5
imp 3632 89
imp 2406 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
= 2267 17
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 192 3643
imp 2266 3644
imp 3645 89
imp 3638 3646
imp 3647 89
imp 3648 89
imp 3631 3649
imp 3650 89
imp 3651 89
imp 2391 3652
imp 3653 89
subst 3654 127 0 1851 1851
mp 3591 3630 3655
refl 5
law 3657
subst 1509 5 0 3656 3658
imp 1562 1335
= 1043 0
imp 3661 89
imp 1630 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 1571 1648
imp 1641 3668
imp 3669 89
imp 3667 3670
imp 3671 89
imp 3672 89
imp 3660 3673
imp 3674 89
imp 3675 89
imp 1597 3676
imp 3677 89
imp 1562 1598
imp 2779 1565
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 3600
imp 3685 89
imp 3686 89
imp 3679 3687
imp 3688 89
imp 3689 89
imp 2743 3690
imp 3691 89
imp 3692 1598
spec 3627 112 3628
spec 3693 17 3694
imp 191 1598
= 2876 5
imp 3697 89
imp 2779 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
= 2267 127
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 192 3708
imp 2266 3709
imp 3710 89
imp 3703 3711
imp 3712 89
imp 3713 89
imp 3696 3714
imp 3715 89
imp 3716 89
imp 2743 3717
imp 3718 89
subst 3719 127 0 1851 1851
mp 3678 3695 3720
subst 3264 0 5 3659 3721
mp 1699 1851 3722
intro 3723
mp 1642 3575 3724
intro 3725
dne 3726
mp 1699 1851 3727
intro 3728
imp 3383 2391
imp 2919 2515
all 3731
imp 3402 2616
all 3733
all 3734
spec 1590 267 1851
spec 3735 127 3736
spec 3732 5 3737
spec 3730 1 3738
mp 1698 3739 1851
mp 1596 3740 1851
subst 1509 5 0 3741 3658
imp 3444 2743
spec 3732 112 3737
spec 3743 17 3744
mp 1659 3745 1851
mp 1596 3746 1851
subst 3264 0 5 3742 3747
mp 1699 1851 3748
intro 3749
mp 3255 3729 3750
intro 3751
dne 3752
intro 3753
intro 3754
gen 3755
gen 3756
gen 3757
gen 3758
gen 3759
gen 3760
mp 1707 3254 3761
intro 3762
mp 1399 1851 1851
intro 3764
mp 1420 1851 1851
intro 3766
intro 3767
mp 1422 1851 3768
intro 3769
dne 3770
mp 1420 3765 3771
intro 3772
mp 1408 1851 1851
intro 3774
intro 3775
mp 1422 1851 3776
intro 3777
dne 3778
mp 1408 3773 3779
intro 3780
mp 1423 1851 1851
intro 3782
intro 3783
mp 1425 1851 3784
intro 3785
dne 3786
mp 1423 3781 3787
intro 3788
mp 1402 1851 1851
intro 3790
intro 3791
mp 1425 1851 3792
intro 3793
dne 3794
mp 1402 3789 3795
intro 3796
mp 1426 1851 1851
intro 3798
intro 3799
mp 1428 1851 3800
intro 3801
dne 3802
mp 1426 3797 3803
intro 3804
mp 1401 1851 1851
intro 3806
intro 3807
mp 1428 1851 3808
intro 3809
dne 3810
mp 1401 3805 3811
intro 3812
mp 1429 3813 1851
intro 3814
intro 3815
gen 3816
gen 3817
gen 3818
gen 3819
mp 1591 3763 3820
intro 3821
refl 0
law 3823
mp 1562 1851 3824
intro 3825
mp 1573 1851 1851
intro 3827
intro 3828
mp 1575 1851 3829
intro 3830
dne 3831
mp 1573 3826 3832
intro 3833
mp 1570 1851 1851
intro 3835
intro 3836
mp 1575 1851 3837
intro 3838
dne 3839
mp 1570 3834 3840
intro 3841
mp 1576 1851 1851
intro 3843
intro 3844
mp 1578 1851 3845
intro 3846
dne 3847
mp 1576 3842 3848
intro 3849
mp 1563 1851 1851
intro 3851
intro 3852
mp 1578 1851 3853
intro 3854
dne 3855
mp 1563 3850 3856
intro 3857
mp 1579 1851 1851
intro 3859
intro 3860
mp 1581 1851 3861
intro 3862
dne 3863
mp 1579 3858 3864
intro 3865
mp 1520 1851 1851
intro 3867
intro 3868
mp 1581 1851 3869
intro 3870
dne 3871
mp 1520 3866 3872
intro 3873
mp 1582 3874 1851
intro 3875
gen 3876
gen 3877
gen 3878
mp 1586 3822 3879
intro 3880
spec 567 5 1851
imp 1363 1365
imp 1659 3883
= 1364 584
imp 3885 89
imp 2779 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 2494 3643
imp 2266 3892
imp 3893 89
imp 3891 3894
imp 3895 89
imp 3896 89
imp 2744 3897
imp 3898 89
imp 3899 89
imp 2743 3900
imp 3901 89
imp 1630 1676
imp 3902 3903
all 3904
imp 2839 1218
= 1364 591
imp 3907 89
imp 2482 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
= 2495 17
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 2884 3918
imp 2493 3919
imp 3920 89
imp 3913 3921
imp 3922 89
imp 3923 89
imp 3906 3924
imp 3925 89
imp 3926 89
imp 2449 3927
imp 3928 89
imp 2257 2483
imp 3929 3930
all 3931
all 3932
imp 2586 1366
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
= 2596 17
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 1372 3943
imp 2595 3944
imp 3945 89
imp 3938 3946
imp 3947 89
imp 3948 89
imp 1336 3949
imp 3950 89
imp 3951 89
imp 2555 3952
imp 3953 89
imp 2530 1265
imp 3954 3955
all 3956
all 3957
all 3958
spec 1394 127 1851
spec 3959 112 3960
spec 3933 17 3961
spec 3905 5 3962
spec 3884 1 3963
mp 1388 3964 1851
mp 1209 3965 1851
mp 1265 3882 3966
intro 3967
intro 3968
gen 3969
intro 3970
gen 3971
gen 3972
gen 3973
gen 3974
mp 1561 3881 3975
intro 3976
imp 1850 89
= 25 51
imp 3979 89
all 3980
imp 3981 89
imp 3982 1562
imp 1218 1562
imp 251 845
all 3985
all 3986
imp 3987 953
imp 3988 89
imp 3989 89
imp 247 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 1403
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 912 89
imp 1219 4004
imp 1507 4005
imp 4006 89
imp 4003 4007
imp 4008 89
imp 4009 89
imp 3984 4010
imp 4011 89
imp 4012 89
imp 3983 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 1850 4018
imp 3978 1562
imp 4020 89
imp 4019 4021
imp 4022 89
spec 1550 0 1851
mp 1850 1851 1851
intro 4025
dne 4026
intro 4027
mp 4019 1851 4028
intro 3824
mp 4020 4029 4030
intro 4031
mp 4023 4024 4032
intro 4033
mp 1552 1851 4034
intro 4035
imp 1543 89
all 4037
spec 1464 1 1851
spec 1463 5 4039
imp 1209 1677
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 1642 1418
imp 1412 4046
imp 4047 89
imp 4045 4048
imp 4049 89
imp 4050 89
imp 1661 4051
imp 4052 89
imp 4053 89
imp 1401 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 1755 4059
imp 4060 1819
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
spec 4063 1 1851
intro 1851
mp 1544 1851 4067
mp 1515 1851 1851
intro 4069
dne 4070
intro 4071
mp 1546 4068 4072
intro 4073
mp 1549 4066 4074
intro 4075
mp 4065 1851 4076
intro 4077
gen 4078
mp 4038 4040 4079
intro 4080
dne 4081
mp 1552 1851 4082
intro 4083
mp 3978 4036 4084
intro 4085
dne 4086
gen 4087
gen 4088
mp 1554 3977 4089
intro 4090
imp 1491 89
all 4092
imp 4093 89
spec 1464 5 1851
spec 4094 1 4095
imp 1742 89
all 4097
imp 4098 89
imp 1698 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
spec 4103 5 1851
spec 1724 1 1851
mp 1429 4107 1851
intro 4108
mp 1726 4106 4109
intro 4110
mp 4105 1851 4111
intro 4112
gen 4113
mp 1459 1851 4114
intro 4115
dne 4116
mp 4099 1851 4117
intro 4118
gen 4119
mp 1462 4096 4120
intro 4121
dne 4122
gen 4123
gen 4124
mp 1465 4091 4125
intro 4126
imp 2374 1522
all 4128
imp 2748 1616
all 4130
all 4131
imp 4132 2768
imp 4133 89
imp 4134 89
imp 247 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 440
all 4144
imp 4145 3284
imp 3284 4145
imp 4147 89
imp 4146 4148
imp 4149 89
imp 1687 4150
imp 4129 4151
imp 1372 4152
imp 1641 4153
imp 2257 1676
all 4155
imp 2844 2243
all 4157
all 4158
imp 4159 2864
imp 4160 89
imp 4161 89
imp 247 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 1919
all 4171
imp 4172 3305
imp 3305 4172
imp 4174 89
imp 4173 4175
imp 4176 89
imp 2272 4177
imp 4156 4178
imp 1642 4179
imp 2266 4180
all 4181
all 3955
imp 2930 2468
all 4184
all 4185
imp 4186 2950
imp 4187 89
imp 4188 89
imp 247 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 569
all 4198
imp 4199 3323
imp 3323 4199
imp 4201 89
imp 4200 4202
imp 4203 89
imp 2500 4204
imp 4183 4205
imp 1219 4206
imp 2493 4207
all 4208
all 4209
imp 1277 2572
all 4211
all 4212
imp 4213 1297
imp 4214 89
imp 4215 89
imp 247 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 569
all 4225
imp 4226 1314
imp 1314 4226
imp 4228 89
imp 4227 4229
imp 4230 89
imp 2601 4231
imp 3317 4232
imp 1219 4233
imp 2595 4234
all 4235
all 4236
all 4237
spec 1327 127 1851
spec 4238 112 4239
spec 4210 17 4240
spec 4182 5 4241
spec 4154 1 4242
mp 1233 4243 1851
mp 1219 4244 1851
imp 2387 4129
imp 2438 4156
all 4247
imp 2530 1403
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 1219 2500
imp 2493 4254
imp 4255 89
imp 4253 4256
imp 4257 89
imp 4258 89
imp 1402 4259
imp 4260 89
imp 4261 89
imp 2515 4262
imp 4263 89
imp 4264 4183
all 4265
all 4266
spec 1434 127 1851
spec 4267 17 4268
spec 4248 5 4269
spec 4246 1 4270
mp 1488 4271 1851
mp 1267 4245 4272
imp 2387 2171
imp 2438 2413
all 4275
imp 4264 4255
all 4277
all 4278
spec 1439 127 1851
spec 4279 17 4280
spec 4276 5 4281
spec 4274 1 4282
mp 1488 4283 1851
mp 1233 4284 1851
mp 1219 4285 1851
mp 1273 4273 4286
mp 1315 1851 1851
intro 4288
intro 4289
mp 1318 4287 4290
intro 4291
dne 4292
mp 1310 4293 1851
mp 1314 1851 4294
intro 4295
gen 4296
mp 1490 1851 4297
intro 4298
dne 4299
intro 4300
gen 4301
intro 4302
mp 1494 1851 4303
imp 1945 89
all 4305
imp 4306 89
spec 1464 17 1851
spec 4307 1 4308
imp 2207 488
all 4310
mp 1316 1851 1851
intro 4312
intro 4313
mp 1318 4287 4314
intro 4315
dne 4316
imp 2441 2359
spec 4318 5 1851
spec 2388 1 1851
mp 1488 4320 1851
intro 4321
mp 2390 4319 4322
mp 1314 4317 4323
mp 1310 1851 4324
intro 4325
gen 4326
mp 1490 1851 4327
intro 4328
dne 4329
mp 4311 1851 4330
intro 4331
gen 4332
mp 4093 4309 4333
intro 4334
dne 4335
intro 4336
mp 1495 4304 4337
intro 4338
intro 4339
intro 4340
gen 4341
gen 4342
gen 4343
mp 1503 4127 4344
intro 4345
imp 451 4094
all 4347
all 4348
= 7 6
imp 4350 89
all 4351
imp 4352 89
= 7 168
imp 4354 89
all 4355
imp 4356 89
imp 4357 4094
imp 451 4307
all 4359
spec 4360 193 1851
spec 4358 1 4361
spec 92 193 1851
mp 4353 4362 4363
gen 4364
intro 4365
all 4358
imp 4348 4367
all 4368
= 7 0
imp 4370 89
all 4371
imp 4372 89
imp 4373 1463
all 4374
ind 4348
spec 181 1 1851
imp 97 186
imp 251 4378
= 737 17
imp 4380 89
all 4381
imp 4382 89
= 737 5
imp 4384 89
all 4385
imp 4386 89
imp 108 4387
imp 4383 4388
all 4389
spec 125 193 1851
spec 4390 0 4391
spec 4379 1 4392
mp 4373 4393 1851
spec 97 1 1851
mp 97 4394 4395
mp 180 4377 4396
intro 4397
dne 4398
intro 4399
gen 4400
mp 4375 4376 4401
imp 1519 89
imp 1399 1562
imp 1400 1562
imp 251 1100
all 4406
all 4407
imp 4408 953
imp 4409 89
imp 4410 89
imp 247 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
= 64 17
imp 4420 89
imp 4419 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 1839 1418
imp 1412 4427
imp 4428 89
imp 4426 4429
imp 4430 89
imp 4431 89
imp 4405 4432
imp 4433 89
imp 4434 89
imp 4404 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
spec 4092 0 1851
imp 1519 1562
imp 191 1562
imp 251 1012
all 4444
all 4445
imp 4446 953
imp 4447 89
imp 4448 89
imp 247 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
= 64 5
imp 4458 89
imp 4457 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 192 1529
imp 1469 4465
imp 4466 89
imp 4464 4467
imp 4468 89
imp 4469 89
imp 4443 4470
imp 4471 89
imp 4472 89
imp 4442 4473
imp 4474 89
spec 4438 1 1851
mp 4442 1851 4030
mp 4443 1851 4030
imp 3987 291
imp 4479 89
imp 4480 89
imp 247 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 56 89
imp 4489 4490
imp 4491 89
spec 4462 51 1851
spec 302 17 1851
mp 4489 1851 4494
mp 56 4495 2127
intro 4496
mp 4492 4493 4497
intro 4498
mp 4464 1851 4499
intro 4067
mp 4466 4500 4501
intro 4502
mp 4469 4478 4503
intro 4504
mp 4472 4477 4505
intro 4506
mp 4475 4476 4507
intro 4508
mp 4440 4441 4509
intro 4510
mp 4094 1851 4511
intro 4512
imp 2183 89
all 4514
imp 4515 89
imp 2286 89
all 4517
imp 4518 89
imp 495 4519
spec 4520 1 1851
+ 234 1
= 4522 17
imp 4523 89
all 4524
imp 4525 89
= 7 234
imp 4527 89
all 4528
imp 4529 89
* 51 17
s 4531
= 169 4532
imp 4533 89
all 4534
imp 4535 89
+ 4532 1
= 4537 5
imp 4538 89
all 4539
imp 4540 89
imp 4541 186
imp 4536 4542
s 55
spec 4390 4544 4391
spec 4543 5 4545
= 193 4544
= 6 1
imp 4548 186
spec 110 193 1851
spec 4549 4544 4550
= 1 234
= 234 1
+ 1 51
spec 15 1 1851
spec 14 51 4555
+ 5 51
= 1 4557
= 4557 1
+ 1 0
s 4560
+ 5 0
s 4562
= 4563 193
add0 1
law 4565
refl 4561
law 4567
subst 4564 4560 1 4566 4568
addS 1 0
law 4570
subst 4559 4561 193 4569 4571
refl 4554
law 4573
subst 4558 4554 193 4572 4574
= 234 193
refl 4544
law 4577
subst 4576 55 1 2127 4578
subst 4553 193 4554 4575 4579
subst 4553 4554 304 4556 4580
subst 4552 4544 304 4581 4578
subst 4548 4554 304 4556 4575
subst 4548 304 4544 4582 4583
mp 4547 4551 4584
mp 4530 4546 4585
* 127 5
+ 4587 1
= 4588 17
imp 4589 89
all 4590
imp 4591 89
= 4522 4587
imp 4593 89
all 4594
imp 4595 89
* 267 17
= 4537 4597
imp 4598 89
all 4599
imp 4600 89
+ 4597 1
= 4602 5
imp 4603 89
all 4604
imp 4605 89
imp 4606 4541
imp 4601 4607
* 51 112
s 4609
+ 4610 1
= 4611 17
imp 4612 89
all 4613
imp 4614 89
= 4611 5
imp 4616 89
all 4617
imp 4618 89
imp 108 4619
imp 4615 4620
all 4621
spec 125 4544 1851
spec 4622 326 4623
spec 4608 5 4624
* 267 5
= 4537 4626
imp 4627 89
all 4628
imp 4629 89
imp 108 4630
imp 313 4631
imp 1233 4632
* 584 5
= 4537 4634
imp 4635 89
all 4636
imp 4637 89
imp 108 4638
imp 313 4639
imp 1641 4640
all 4641
= 4537 148
imp 4643 89
all 4644
imp 4645 89
imp 108 4646
imp 313 4647
imp 1469 4648
all 4649
all 4650
spec 1456 51 1851
spec 4651 112 4652
spec 4642 1 4653
spec 4633 1 4654
imp 1399 89
imp 2359 89
= 7 267
imp 4658 89
all 4659
imp 4660 89
imp 4657 4661
spec 631 112 1851
spec 4662 51 4663
mp 4656 4664 1851
mp 1412 4655 4665
= 0 1
imp 4667 89
imp 4668 317
imp 97 4669
spec 210 0 1851
spec 4670 1 4671
mp 97 4672 4395
= 17 1
= 1413 0
subst 1844 1 0 1851 2075
mul0 112
law 4677
subst 4675 0 1 4676 4678
= 1 4587
refl 326
law 4681
subst 4680 326 5 1851 4682
subst 4674 326 0 4679 4683
mp 1400 1851 4684
intro 4685
subst 191 0 1 1851 3824
mp 191 4686 4687
intro 4688
mp 4668 4673 4689
mp 317 4666 4690
spec 92 1 1851
mp 92 4691 4692
mp 4596 4625 4693
= 4587 1
imp 4695 4606
spec 110 326 1851
spec 4696 5 4697
mp 913 4698 1851
mp 4592 4694 4699
mp 4526 4586 4700
mp 451 4521 4701
imp 2441 89
all 4703
imp 4704 89
imp 2546 89
all 4706
imp 4707 89
imp 2630 2903
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 2884 2601
imp 2595 4714
imp 4715 89
imp 4713 4716
imp 4717 89
imp 4718 89
imp 2901 4719
imp 4720 89
imp 4721 89
imp 2616 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
= 371 0
imp 2448 4731
imp 2450 4731
= 169 2848
imp 4734 89
all 4735
imp 4736 89
imp 4737 2468
all 4738
all 4739
s 1281
* 4741 5
s 4742
= 737 4743
imp 4744 89
all 4745
imp 4746 89
* 1 4743
+ 4748 112
= 17 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4747 4754
imp 4755 89
imp 4756 89
imp 4740 4757
imp 4758 89
imp 4759 89
imp 247 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 2484
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 2503
imp 4774 89
imp 4775 89
imp 4733 4776
imp 4777 89
imp 4778 89
imp 4732 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
spec 4728 168 1851
= 168 0
imp 2225 4786
imp 1598 4786
= 169 2752
imp 4789 89
all 4790
imp 4791 89
imp 4792 2243
all 4793
all 4794
s 861
* 4796 5
s 4797
= 737 4798
imp 4799 89
all 4800
imp 4801 89
* 1 4798
+ 4803 112
= 17 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4802 4809
imp 4810 89
imp 4811 89
imp 4795 4812
imp 4813 89
imp 4814 89
imp 247 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 2721
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 1642 3643
imp 2266 4829
imp 4830 89
imp 4828 4831
imp 4832 89
imp 4833 89
imp 4788 4834
imp 4835 89
imp 4836 89
imp 4787 4837
imp 4838 89
spec 4782 5 1851
mp 2225 1851 1851
intro 4841
dne 4842
intro 4843
mp 4787 1851 4844
mp 1598 1851 1851
intro 4846
dne 4847
intro 4848
mp 4788 1851 4849
= 169 1281
imp 4851 89
all 4852
imp 4853 89
imp 4854 1616
all 4855
all 4856
* 112 795
s 4858
+ 4859 1
s 635
* 4861 5
s 4862
= 4860 4863
imp 4864 89
all 4865
imp 4866 89
* 1 4863
+ 4868 4858
= 17 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 4867 4874
imp 4875 89
imp 4876 89
imp 4857 4877
imp 4878 89
imp 4879 89
imp 247 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
* 1 584
* 4889 5
= 4890 127
imp 4891 89
imp 4888 4892
imp 4893 89
spec 4826 4889 1851
* 112 1234
s 4896
+ 4897 1
= 4898 4798
imp 4899 89
all 4900
imp 4901 89
+ 4803 4896
= 17 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4902 4908
imp 4909 89
imp 4910 89
imp 4795 4911
imp 4912 89
imp 4913 89
imp 247 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 2406 4922
imp 755 2468
all 4924
all 4925
imp 4926 849
imp 4927 89
imp 4928 89
imp 247 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 865 2468
all 4938
all 4939
* 112 1600
s 4941
+ 4942 1
= 4943 874
imp 4944 89
all 4945
imp 4946 89
+ 879 4941
= 17 4948
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4947 4953
imp 4954 89
imp 4955 89
imp 4940 4956
imp 4957 89
imp 4958 89
imp 247 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4937 4967
all 4968
spec 902 584 1851
spec 4969 17 4970
spec 4923 1 4971
mp 1675 4972 1851
mp 4888 1851 4973
* 830 17
= 4975 1
* 584 64
* 5 17
* 591 4978
= 4979 1
* 584 112
= 4979 2267
refl 4977
law 4983
subst 4982 64 112 1851 4984
subst 4980 4981 127 1851 4985
* 1 922
= 1 4979
* 1 4634
* 591 17
* 5 4990
= 4991 59
* 1 591
= 2267 4993
spec 66 584 1851
spec 4994 5 4995
refl 4989
law 4997
subst 4992 4634 922 4996 4998
* 830 1
* 5 2267
= 5000 5001
spec 86 1 1851
spec 85 584 5003
spec 5002 5 5004
* 1643 5
* 591 5
* 5007 17
= 5008 1364
spec 4994 1 4995
refl 5006
law 5011
subst 5009 1643 4889 5010 5012
= 1 5008
* 5007 1
* 591 59
= 5015 5016
* 762 5
* 5018 1
* 762 59
= 5019 5020
all 5021
spec 86 584 1851
spec 5022 1 5023
spec 5017 5 5024
subst 5014 5006 4977 5025 5012
subst 4980 5006 4890 5013 5026
subst 4980 4890 4989 5005 5027
subst 4980 4989 4987 4999 5028
subst 4988 4977 4987 5029 4984
subst 4976 4989 4987 4999 5005
subst 4976 4987 4977 5030 5031
subst 4976 4977 127 4986 5032
mp 4891 4974 5033
intro 5034
mp 4894 4895 5035
intro 5036
mp 4828 1851 5037
mp 2266 1851 1851
= 267 1
= 2267 0
refl 112
law 5042
subst 1756 112 0 1851 5043
mul0 584
law 5045
subst 5041 0 112 5044 5046
* 591 127
= 1 5048
refl 4981
law 5050
subst 5049 4981 127 1851 5051
subst 5040 4981 0 5047 5052
mp 1598 1851 5053
intro 5054
mp 1372 5039 5055
intro 5056
intro 5057
mp 4830 5038 5058
intro 5059
mp 4833 4850 5060
intro 5061
mp 4836 4845 5062
intro 5063
mp 4839 4840 5064
intro 5065
mp 4784 4785 5066
intro 5067
intro 5068
mp 1265 1851 1851
intro 5070
intro 5071
mp 1927 1851 5072
intro 5073
dne 5074
mp 1265 5069 5075
intro 5076
mp 1675 1851 1851
intro 5078
intro 5079
mp 1927 1851 5080
intro 5081
dne 5082
mp 1675 5077 5083
intro 5084
mp 1928 5085 1851
mp 4730 1851 5086
intro 5087
gen 5088
mp 1930 1851 5089
intro 5090
dne 5091
intro 5092
mp 1933 1851 1851
intro 5094
intro 5095
mp 1935 1851 5096
intro 5097
dne 5098
mp 1933 5093 5099
intro 5100
mp 1931 1851 1851
intro 5102
intro 5103
mp 1935 1851 5104
intro 5105
dne 5106
mp 1931 5101 5107
intro 5108
mp 1936 1851 1851
intro 5110
intro 5111
mp 1938 1851 5112
intro 5113
dne 5114
mp 1936 5109 5115
intro 5116
mp 1938 1851 3792
intro 5118
dne 5119
mp 1402 5117 5120
intro 5121
mp 1939 1851 1851
intro 5123
intro 5124
mp 1941 1851 5125
intro 5126
dne 5127
mp 1939 5122 5128
intro 5129
mp 1660 1851 1851
intro 5131
intro 5132
mp 1941 1851 5133
intro 5134
dne 5135
mp 1660 5130 5136
intro 5137
mp 1942 5138 1851
mp 4708 1851 5139
intro 5140
gen 5141
mp 1944 1851 5142
intro 5143
dne 5144
mp 4705 1851 5145
intro 5146
gen 5147
mp 4306 4702 5148
intro 5149
dne 5150
mp 4516 1851 5151
intro 5152
gen 5153
mp 915 1851 5154
intro 5155
dne 5156
mp 4094 1851 5157
intro 5158
mp 1529 4513 5159
intro 5160
dne 5161
mp 4094 1851 5162
intro 5163
mp 191 1851 1851
intro 5165
dne 5166
intro 5167
intro 5168
mp 4466 4500 5169
intro 5170
mp 4469 4478 5171
intro 5172
mp 4472 4477 5173
intro 5174
mp 4475 4476 5175
intro 5176
mp 4440 4441 5177
intro 5178
mp 4094 1851 5179
intro 5180
mp 192 5164 5181
intro 5182
dne 5183
mp 4094 1851 5184
intro 5185
= 232 51
imp 5187 89
all 5188
imp 5189 89
spec 181 51 1851
imp 707 1843
imp 1412 5192
imp 108 1843
imp 1507 5194
all 5195
spec 125 231 1851
spec 5196 17 5197
spec 5193 51 5198
mp 1469 5199 1851
mp 1519 5200 1851
mp 5190 5191 5201
intro 5202
dne 5203
intro 5204
intro 5205
mp 4466 4500 5206
intro 5207
mp 4469 4478 5208
intro 5209
mp 4472 4477 5210
intro 5211
mp 4475 4476 5212
intro 5213
mp 4440 4441 5214
intro 5215
mp 4094 1851 5216
intro 5217
mp 4403 5186 5218
intro 5219
dne 5220
intro 5221
= 7 127
imp 5223 89
all 5224
imp 5225 89
imp 5226 4519
spec 5227 1 1851
imp 121 186
imp 812 5229
spec 4390 5 4391
spec 5230 17 5231
mp 451 5232 1851
= 737 6
imp 5234 89
all 5235
imp 5236 89
imp 5237 121
spec 340 5 1851
spec 5238 17 5239
mp 658 5240 1851
mp 447 5233 5241
mp 495 5228 5242
intro 5243
gen 5244
mp 4360 5222 5245
intro 5246
gen 5247
intro 5248
gen 5249
mp 4369 4402 5250
mp 4349 4366 5251
gen 5252
mp 1465 4346 5253
intro 5254
* 633 17
+ 5256 1
= 5257 148
imp 5258 89
all 5259
imp 5260 89
= 1446 5256
imp 5262 89
all 5263
imp 5264 89
* 635 112
= 1125 5266
imp 5267 89
all 5268
imp 5269 89
+ 5266 1
= 5271 5
imp 5272 89
all 5273
imp 5274 89
= 1125 5
imp 5276 89
all 5277
imp 5278 89
imp 5275 5279
imp 5270 5280
* 584 127
s 5282
+ 5283 1
= 5284 17
imp 5285 89
all 5286
imp 5287 89
= 5284 5
imp 5289 89
all 5290
imp 5291 89
imp 108 5292
imp 5288 5293
all 5294
* 371 5
s 148
spec 125 5297 1851
spec 5295 5296 5298
spec 5281 70 5299
+ 146 51
+ 5301 1
= 5302 5256
imp 5303 89
all 5304
imp 5305 89
= 1446 5301
imp 5307 89
all 5308
imp 5309 89
+ 1123 51
= 1125 5311
imp 5312 89
all 5313
imp 5314 89
+ 5311 1
= 5316 5
imp 5317 89
all 5318
imp 5319 89
imp 5320 5279
imp 5315 5321
+ 148 51
spec 5295 5323 5298
spec 5322 5296 5324
= 5297 5323
= 1445 1
imp 5327 5279
spec 110 5297 1851
spec 5328 5323 5329
* 5 112
+ 51 5331
= 1 5301
= 5301 1
+ 5331 51
* 17 127
+ 5336 1
+ 1 5336
= 5337 5338
spec 15 5331 1851
spec 5339 51 5340
= 5301 4554
= 1413 2876
spec 66 112 1851
spec 5343 5 5344
refl 5323
law 5346
subst 5342 148 5331 5345 5347
subst 5334 5335 5332 5341 5348
subst 5333 5323 5332 5349 5347
s 5331
+ 5336 51
= 1 5352
= 5352 1
+ 5331 0
s 5355
+ 5336 0
s 5357
= 5358 193
add0 5331
law 5360
refl 5356
law 5362
subst 5359 5355 5331 5361 5363
addS 5331 0
law 5365
subst 5354 5356 5351 5364 5366
refl 5335
law 5368
subst 5353 5335 5351 5367 5369
= 1445 193
refl 5297
law 5372
subst 5371 148 5331 5345 5373
subst 5327 5351 5335 5370 5374
subst 5327 5335 5332 5341 5375
subst 5327 5332 5323 5350 5376
mp 5326 5330 5377
mp 5310 5325 5378
+ 146 17
+ 5380 1
= 5381 5256
imp 5382 89
all 5383
imp 5384 89
= 5302 5380
imp 5386 89
all 5387
imp 5388 89
+ 1123 112
= 5316 5390
imp 5391 89
all 5392
imp 5393 89
+ 5390 1
= 5395 5
imp 5396 89
all 5397
imp 5398 89
imp 5399 5320
imp 5394 5400
+ 5282 51
+ 5402 1
= 5403 17
imp 5404 89
all 5405
imp 5406 89
= 5403 5
imp 5408 89
all 5409
imp 5410 89
imp 108 5411
imp 5407 5412
all 5413
+ 148 5
spec 125 5323 1851
spec 5414 5415 5416
spec 5401 5296 5417
= 147 146
imp 5419 89
all 5420
imp 5421 89
+ 1123 1
= 5423 1123
imp 5424 89
all 5425
imp 5426 89
+ 1123 5
= 5316 5428
imp 5429 89
all 5430
imp 5431 89
imp 317 5432
imp 5427 5433
+ 5282 1
= 5435 5282
imp 5436 89
all 5437
imp 5438 89
+ 5282 17
+ 5440 1
+ 5282 5
= 5441 5442
imp 5443 89
all 5444
imp 5445 89
imp 108 5446
imp 5439 5447
all 5448
* 591 267
+ 5450 1
= 5451 112
imp 5452 89
all 5453
imp 5454 89
+ 5450 17
+ 5456 1
= 5457 135
imp 5458 89
all 5459
imp 5460 89
imp 108 5461
imp 5455 5462
all 5463
all 5464
spec 144 148 1851
spec 5465 148 5466
spec 5449 51 5467
spec 5434 5 5468
spec 92 148 1851
mp 5422 5469 5470
mp 313 5471 1851
mp 5389 5418 5472
= 5415 5296
= 5380 1
imp 5475 5399
spec 110 5415 1851
spec 5476 5296 5477
+ 5 5331
= 1 5256
= 5256 1
+ 51 112
* 5482 5
+ 51 127
* 5484 17
= 5485 1
+ 233 148
+ 4531 146
= 5488 1
+ 5 148
+ 17 146
= 5491 25
refl 5490
law 5493
subst 5492 148 5331 5345 5494
+ 1 146
= 5488 5496
spec 56 5 1851
refl 5487
law 5499
subst 5497 233 5 5498 5500
subst 5489 5490 5479 5495 5501
* 5484 1
+ 55 1413
= 5503 5504
+ 51 5
* 5506 1
+ 55 59
= 5507 5508
all 5509
spec 80 51 1851
spec 5510 112 5511
spec 5505 5 5512
subst 5486 5487 5479 5502 5513
= 5256 1364
= 633 1
+ 112 51
+ 1 127
= 128 5518
spec 15 112 1851
spec 5519 51 5520
+ 127 51
= 1 5522
= 5522 1
+ 112 0
s 5525
+ 127 0
s 5527
= 5528 193
add0 112
law 5530
refl 5526
law 5532
subst 5529 5525 112 5531 5533
addS 112 0
law 5535
subst 5524 5526 371 5534 5536
refl 5517
law 5538
subst 5523 5517 371 5537 5539
subst 5516 5517 5482 5521 5540
refl 5296
law 5542
subst 5515 371 5482 5541 5543
subst 5481 5483 5479 5514 5544
subst 5480 5296 5479 5545 5543
+ 5331 5
spec 5339 5 5340
= 5380 42
refl 5415
law 5550
subst 5549 148 5331 5345 5551
subst 5475 5547 5479 5548 5552
subst 5475 5479 5296 5546 5553
mp 5474 5478 5554
mp 5385 5473 5555
mp 5306 5379 5556
mp 5265 5300 5557
= 1973 127
imp 5559 89
all 5560
imp 5561 89
= 5271 4587
imp 5563 89
all 5564
imp 5565 89
imp 121 5566
imp 5562 5567
+ 861 1
= 5569 267
imp 5570 89
all 5571
imp 5572 89
* 861 17
+ 5574 1
= 5575 4626
imp 5576 89
all 5577
imp 5578 89
imp 108 5579
imp 5573 5580
all 5581
+ 1281 1
= 5583 112
imp 5584 89
all 5585
imp 5586 89
* 1281 17
+ 5588 1
= 5589 148
imp 5590 89
all 5591
imp 5592 89
imp 108 5593
imp 5587 5594
all 5595
all 5596
spec 157 371 1851
spec 5597 17 5598
spec 5582 5 5599
spec 5568 1 5600
mp 1444 5601 1851
mp 108 5602 1851
mp 5261 5558 5603
intro 5604
intro 5605
intro 5606
gen 5607
gen 5608
gen 5609
gen 5610
mp 1457 5255 5611
intro 5612
mp 1412 1851 1851
mp 1219 5614 1851
intro 5615
mp 1420 5616 3771
intro 5617
mp 1408 5618 3779
intro 5619
mp 1423 5620 3787
intro 5621
mp 1402 5622 3795
intro 5623
mp 1426 5624 3803
intro 5625
mp 1401 5626 3811
intro 5627
mp 1429 5628 1851
intro 5629
intro 5630
intro 5631
gen 5632
gen 5633
gen 5634
gen 5635
mp 1440 5613 5636
intro 5637
intro 3966
gen 5639
intro 5640
gen 5641
gen 5642
gen 5643
gen 5644
mp 1435 5638 5645
intro 5646
= 4978 127
imp 1339 1184
imp 5649 89
imp 5650 89
imp 247 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
= 634 1283
imp 5660 89
all 5661
imp 5662 89
+ 1288 127
= 17 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5663 5669
imp 5670 89
imp 5671 89
imp 1619 5672
imp 5673 89
imp 5674 89
imp 247 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 1630 104
imp 5683 5684
= 634 2754
imp 5686 89
all 5687
imp 5688 89
+ 2759 127
= 17 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5689 5695
imp 5696 89
imp 5697 89
imp 2751 5698
imp 5699 89
imp 5700 89
imp 247 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 2779 104
imp 5709 5710
all 5711
imp 2519 1067
imp 5713 89
imp 5714 89
imp 247 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 2530 104
imp 5723 5724
all 5725
all 5726
spec 1083 267 1851
spec 5727 112 5728
spec 5712 1 5729
spec 5685 5 5730
mp 1363 5731 1851
mp 5659 5732 1851
subst 1631 1 5 5733 1851
intro 5734
mp 1365 1851 1851
intro 5736
intro 5737
mp 1367 1851 5738
intro 5739
dne 5740
mp 1365 5735 5741
intro 5742
mp 1363 1851 1851
intro 5744
intro 5745
mp 1367 1851 5746
intro 5747
dne 5748
mp 1363 5743 5749
intro 5750
mp 1368 5751 1851
mp 5648 1851 5752
intro 5753
gen 5754
mp 1370 1851 5755
intro 5756
dne 5757
intro 5758
mp 1379 1851 1851
intro 5760
intro 5761
mp 1381 1851 5762
intro 5763
dne 5764
mp 1379 5759 5765
intro 5766
mp 1371 1851 1851
intro 5768
intro 5769
mp 1381 1851 5770
intro 5771
dne 5772
mp 1371 5767 5773
intro 5774
mp 1382 1851 1851
intro 5776
intro 5777
mp 1384 1851 5778
intro 5779
dne 5780
mp 1382 5775 5781
intro 5782
mp 1336 1851 1851
intro 5784
intro 5785
mp 1384 1851 5786
intro 5787
dne 5788
mp 1336 5783 5789
intro 5790
mp 1385 1851 1851
intro 5792
intro 5793
mp 1387 1851 5794
intro 5795
dne 5796
mp 1385 5791 5797
intro 5798
mp 1334 1851 1851
intro 5800
intro 5801
mp 1387 1851 5802
intro 5803
dne 5804
mp 1334 5799 5805
intro 5806
mp 1388 5807 1851
intro 5808
intro 5809
gen 5810
gen 5811
gen 5812
gen 5813
gen 5814
mp 1395 5647 5815
intro 5816
imp 1264 89
all 5818
imp 755 1616
all 5820
all 5821
imp 5822 849
imp 5823 89
imp 5824 89
imp 247 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
spec 907 127 1851
spec 5836 5 5837
imp 4143 89
all 5839
imp 755 2243
all 5841
all 5842
imp 5843 849
imp 5844 89
imp 5845 89
imp 247 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
spec 907 267 1851
spec 5857 127 5858
* 17 591
* 5860 1
= 5861 267
imp 5862 89
all 5863
imp 5864 89
* 17 112
= 5861 5866
imp 5867 89
all 5868
imp 5869 89
* 112 762
* 5871 1
= 5872 148
imp 5873 89
all 5874
imp 5875 89
imp 5876 2499
imp 1219 5877
* 146 1
= 5879 4587
imp 5880 89
all 5881
imp 5882 89
imp 5883 912
imp 1372 5884
all 5885
spec 1228 5 1851
spec 5886 584 5887
spec 5878 17 5888
subst 1509 5 0 1851 3658
spec 49 17 1851
subst 3661 0 5 5890 5891
= 1 5866
refl 4978
law 5894
subst 5893 4978 127 1851 5895
subst 5040 4978 0 5892 5896
mp 1598 1851 5897
intro 5898
mp 1839 5889 5899
= 5872 5
imp 5901 89
all 5902
imp 5903 89
subst 5904 127 4978 5896 1851
mp 5870 5900 5905
mp 2790 1851 5906
intro 5907
= 5861 5
imp 5909 89
all 5910
imp 5911 89
= 5872 17
imp 5913 89
all 5914
imp 5915 89
imp 912 5904
imp 5916 5917
* 127 795
* 5919 1
= 5920 17
imp 5921 89
all 5922
imp 5923 89
= 5920 5
imp 5925 89
all 5926
imp 5927 89
imp 912 5928
imp 5924 5929
all 5930
spec 920 922 1851
spec 5931 1 5932
spec 5918 127 5933
imp 4792 1616
all 5935
all 5936
s 5919
+ 5938 1
= 5939 4798
imp 5940 89
all 5941
imp 5942 89
+ 4803 5919
= 17 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5943 5949
imp 5950 89
imp 5951 89
imp 5937 5952
imp 5953 89
imp 5954 89
imp 247 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
= 634 584
imp 5964 89
all 5965
imp 5966 89
= 1973 591
imp 5968 89
all 5969
imp 5970 89
imp 4737 2243
all 5972
all 5973
* 267 1234
s 5975
+ 5976 1
= 5977 4743
imp 5978 89
all 5979
imp 5980 89
+ 4748 5975
= 17 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5981 5987
imp 5988 89
imp 5989 89
imp 5974 5990
imp 5991 89
imp 5992 89
imp 247 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 4170 5904
imp 6001 6002
imp 5971 6003
= 5569 762
imp 6005 89
all 6006
imp 6007 89
= 169 2934
imp 6009 89
all 6010
imp 6011 89
imp 6012 2468
all 6013
all 6014
s 2752
* 6016 5
s 6017
= 634 6018
imp 6019 89
all 6020
imp 6021 89
* 1 6018
+ 6023 127
= 17 6024
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6022 6029
imp 6030 89
imp 6031 89
imp 6015 6032
imp 6033 89
imp 6034 89
imp 247 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 4197 912
imp 6043 6044
imp 6008 6045
all 6046
s 1600
= 169 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 2572
all 6053
all 6054
s 2848
* 6056 5
s 6057
= 634 6058
imp 6059 89
all 6060
imp 6061 89
* 1 6058
+ 6063 127
= 17 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6062 6069
imp 6070 89
imp 6071 89
imp 6055 6072
imp 6073 89
imp 6074 89
imp 247 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 2630 912
imp 6083 6084
imp 5587 6085
all 6086
all 6087
imp 1165 3034
all 6089
all 6090
imp 6091 1184
imp 6092 89
imp 6093 89
imp 247 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 3093 912
imp 6102 6103
imp 132 6104
all 6105
all 6106
all 6107
spec 1216 584 1851
spec 6108 371 6109
spec 6088 267 6110
spec 6047 922 6111
spec 6004 1 6112
= 1592 127
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
spec 3365 112 3366
mp 6118 6119 1851
mp 5967 6113 6120
imp 2363 1184
imp 6122 89
imp 6123 89
imp 247 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
= 4898 4743
imp 6133 89
all 6134
imp 6135 89
+ 4748 4896
= 17 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6136 6142
imp 6143 89
imp 6144 89
imp 5974 6145
imp 6146 89
imp 6147 89
imp 247 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 2818 6156
spec 4969 112 4970
spec 6157 5 6158
mp 6132 6159 1851
mp 5963 6121 6160
mp 4143 6161 1851
mp 5912 5934 6162
spec 4171 1 1851
mp 4143 6164 1851
mp 440 6163 6165
mp 5865 5908 6166
intro 6167
imp 2818 1631
spec 6169 5 1851
mp 6132 6170 1851
mp 5648 6168 6171
mp 89 1851 6172
intro 6173
gen 6174
mp 5840 5859 6175
intro 6176
dne 6177
mp 89 1851 6178
intro 6179
gen 6180
mp 5819 5838 6181
intro 6182
dne 6183
intro 6184
dne 6185
intro 6186
mp 1315 1851 6187
imp 2374 89
all 6189
spec 5857 17 5858
= 70 267
imp 6192 89
all 6193
imp 6194 89
= 1413 17
imp 6196 89
all 6197
imp 6198 89
imp 912 1417
imp 6199 6200
all 6201
spec 920 5 1851
spec 6202 1 6203
spec 918 127 6204
imp 4132 5698
imp 6206 89
imp 6207 89
imp 247 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
= 2221 267
imp 6217 89
all 6218
imp 6219 89
= 1973 2850
imp 6221 89
all 6222
imp 6223 89
+ 2855 267
= 17 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6224 6230
imp 6231 89
imp 6232 89
imp 4159 6233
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
imp 2818 916
imp 6244 6245
imp 6220 6246
= 2444 584
imp 6248 89
all 6249
imp 6250 89
= 634 2936
imp 6252 89
all 6253
imp 6254 89
+ 2941 127
= 17 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 6255 6261
imp 6262 89
imp 6263 89
imp 4186 6264
imp 6265 89
imp 6266 89
imp 247 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 2748 2468
all 6276
all 6277
imp 6278 2768
imp 6279 89
imp 6280 89
imp 247 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 912
imp 6275 6290
imp 6251 6291
all 6292
= 2550 112
imp 6294 89
all 6295
imp 6296 89
= 169 2452
imp 6298 89
all 6299
imp 6300 89
imp 6301 2572
all 6302
all 6303
* 6048 5
s 6305
= 634 6306
imp 6307 89
all 6308
imp 6309 89
* 1 6306
+ 6311 127
= 17 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 6310 6317
imp 6318 89
imp 6319 89
imp 6304 6320
imp 6321 89
imp 6322 89
imp 247 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 6084
imp 6297 6332
all 6333
all 6334
spec 6108 267 6109
spec 6335 112 6336
spec 6293 5 6337
spec 6247 1 6338
mp 6117 6339 1851
mp 6216 6340 1851
mp 2374 6341 1851
mp 912 6205 6342
spec 438 17 1851
spec 6169 1 1851
mp 2374 6345 1851
mp 1365 6344 6346
intro 6347
mp 440 6343 6348
mp 6195 1851 6349
intro 6350
gen 6351
mp 6190 6191 6352
intro 6353
dne 6354
intro 6355
gen 6356
intro 6357
mp 1316 6188 6358
intro 6359
intro 6360
intro 6361
intro 6362
intro 6363
gen 6364
gen 6365
gen 6366
gen 6367
gen 6368
mp 1328 5817 6369
intro 6370
spec 328 1 1851
= 127 193
imp 6373 89
all 6374
spec 198 112 1851
mp 1372 6376 1851
= 148 17
* 148 193
= 6379 220
* 146 193
* 112 193
= 6381 6382
= 146 112
imp 6383 6384
* 1123 193
= 6386 221
= 1123 5
imp 6387 6388
all 6389
spec 229 148 1851
spec 6390 17 6391
spec 6385 1 6392
= 5879 326
* 146 267
= 6395 1
* 127 112
* 6397 5
* 267 127
* 6399 17
= 6400 1
* 1 267
= 1268 6402
spec 66 127 1851
spec 6403 17 6404
subst 6401 146 5336 6405 1851
* 5 2128
= 1 6400
* 2128 5
* 127 267
* 6410 17
= 6411 1
* 5 127
* 112 6413
* 17 267
* 127 6415
= 6416 1
* 5331 127
* 5336 1
* 17 1413
= 6419 6420
* 148 1
* 112 59
= 6422 6423
all 6424
spec 86 5 1851
spec 6425 112 6426
spec 6421 127 6427
* 148 127
= 6395 6402
refl 6429
law 6431
subst 6430 148 5331 5345 6432
= 1 6395
* 127 70
= 5879 6435
* 4626 1
* 267 59
= 6437 6438
all 6439
spec 86 112 1851
spec 6440 5 6441
spec 6436 127 6442
subst 6434 6429 6414 6443 6432
subst 6417 6429 6418 6433 6444
subst 6417 6418 6407 6428 6445
* 112 4587
* 127 4597
= 6448 1413
spec 6403 5 6404
refl 6447
law 6451
subst 6449 4587 6413 6450 6452
* 6410 1
* 127 1268
= 6454 6455
spec 6440 127 6441
spec 6456 5 6457
subst 6412 6447 6414 6453 6458
subst 6412 6414 6407 6446 6459
= 6400 1364
spec 6403 112 6404
refl 6398
law 6463
subst 6461 6397 2128 6462 6464
subst 6401 6409 6407 6460 6465
subst 6408 6398 6407 6466 6464
subst 6396 6418 6407 6428 6433
subst 6396 6407 6398 6467 6468
subst 6396 6398 5336 6406 6469
subst 6394 127 193 1851 6470
mp 6380 6393 6471
mp 6378 1851 6472
intro 6473
gen 6474
mp 6375 6377 6475
intro 6476
dne 6477
mp 909 6372 6478
intro 6479
mp 330 1851 6480
intro 6481
gen 6482
mp 1223 1851 6483
intro 6484
dne 6485
intro 6486
intro 6487
gen 6488
gen 6489
gen 6490
mp 1229 6371 6491
intro 6492
spec 5857 1 5858
= 1413 112
imp 6495 89
all 6496
imp 6497 89
= 1973 1283
imp 6499 89
all 6500
imp 6501 89
+ 1288 267
= 17 6503
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 6502 6508
imp 6509 89
imp 6510 89
imp 1619 6511
imp 6512 89
imp 6513 89
imp 247 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
s 4981
+ 6523 1
= 6524 1283
imp 6525 89
all 6526
imp 6527 89
+ 1288 4981
= 17 6529
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 6528 6534
imp 6535 89
imp 6536 89
imp 1619 6537
imp 6538 89
imp 6539 89
imp 247 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
s 5048
+ 6549 1
= 6550 2754
imp 6551 89
all 6552
imp 6553 89
+ 2759 5048
= 17 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6554 6560
imp 6561 89
imp 6562 89
imp 2751 6563
imp 6564 89
imp 6565 89
imp 247 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 2779 4695
imp 6574 6575
= 634 2850
imp 6577 89
all 6578
imp 6579 89
+ 2855 127
= 17 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6580 6586
imp 6587 89
imp 6588 89
imp 2847 6589
imp 6590 89
imp 6591 89
imp 247 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 2875 104
imp 6600 6601
all 6602
imp 2619 1067
imp 6604 89
imp 6605 89
imp 247 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 2630 104
imp 6614 6615
all 6616
all 6617
spec 1083 584 1851
spec 6618 127 6619
spec 6603 326 6620
spec 6576 17 6621
imp 583 2243
all 6623
all 6624
s 5296
= 6550 6626
imp 6627 89
all 6628
imp 6629 89
* 1 6626
+ 6631 5048
= 17 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 6630 6637
imp 6638 89
imp 6639 89
imp 6625 6640
imp 6641 89
imp 6642 89
imp 247 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
+ 1600 591
= 169 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 2243
all 6657
all 6658
* 591 112
s 6660
+ 6661 1
+ 795 267
s 6663
* 6664 5
s 6665
= 6662 6666
imp 6667 89
all 6668
imp 6669 89
* 1 6666
+ 6671 6660
= 17 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6670 6677
imp 6678 89
imp 6679 89
imp 6659 6680
imp 6681 89
imp 6682 89
imp 247 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 2257 6691
+ 2227 584
= 169 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 2468
all 6698
all 6699
* 762 112
s 6701
+ 6702 1
+ 1234 127
s 6704
* 6705 5
s 6706
= 6703 6707
imp 6708 89
all 6709
imp 6710 89
* 1 6707
+ 6712 6701
= 17 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6711 6718
imp 6719 89
imp 6720 89
imp 6700 6721
imp 6722 89
imp 6723 89
imp 247 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 4937 6732
all 6733
= 5569 2754
imp 6735 89
all 6736
imp 6737 89
+ 2759 584
= 17 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6738 6744
imp 6745 89
imp 6746 89
imp 4132 6747
imp 6748 89
imp 6749 89
imp 247 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 755 2572
all 6759
all 6760
imp 6761 849
imp 6762 89
imp 6763 89
imp 247 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
+ 2452 584
= 169 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 2572
all 6778
all 6779
+ 1600 127
s 6781
* 6782 5
s 6783
= 1125 6784
imp 6785 89
all 6786
imp 6787 89
* 1 6784
+ 6789 1123
= 17 6790
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 6788 6795
imp 6796 89
imp 6797 89
imp 6780 6798
imp 6799 89
imp 6800 89
imp 247 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6772 6809
all 6810
all 6811
imp 4170 6812
imp 755 3034
all 6814
all 6815
imp 6816 849
imp 6817 89
imp 6818 89
imp 247 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 1119 3034
all 6828
all 6829
imp 6830 1143
imp 6831 89
imp 6832 89
imp 247 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6827 6841
all 6842
all 6843
imp 4937 6844
all 6845
spec 1160 584 1851
spec 6846 267 6847
spec 6813 112 6848
mp 6758 6849 1851
spec 6734 5 6850
spec 6692 1 6851
mp 5833 6852 1851
subst 6651 547 127 1851 6853
mp 6548 6622 6854
mp 6522 6855 1851
= 326 326
= 1413 4587
imp 6858 89
spec 6859 1 1851
mp 6857 6860 4682
intro 6861
subst 1272 326 17 6856 6862
mp 6498 1851 6863
intro 6864
gen 6865
mp 5835 6494 6866
intro 6867
dne 6868
mp 330 1851 6869
intro 6870
gen 6871
mp 131 1851 6872
intro 6873
dne 6874
intro 6875
intro 6876
intro 6877
gen 6878
gen 6879
gen 6880
gen 6881
gen 6882
mp 1217 6493 6883
intro 6884
imp 865 1100
all 6886
all 6887
imp 6888 981
imp 6889 89
imp 6890 89
imp 247 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
+ 762 861
= 169 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 1100
all 6905
all 6906
+ 584 633
s 6908
* 6909 5
s 6910
= 1125 6911
imp 6912 89
all 6913
imp 6914 89
* 1 6911
+ 6916 1123
= 17 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6915 6922
imp 6923 89
imp 6924 89
imp 6907 6925
imp 6926 89
imp 6927 89
imp 247 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6899 6936
all 6937
imp 1156 6938
all 6939
+ 591 0
= 169 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 1012
all 6946
all 6947
s 6397
+ 6949 1
+ 267 0
s 6951
* 6952 5
s 6953
= 6950 6954
imp 6955 89
all 6956
imp 6957 89
* 1 6954
+ 6959 6397
= 17 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 6958 6965
imp 6966 89
imp 6967 89
imp 6948 6968
imp 6969 89
imp 6970 89
imp 247 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 4457 6979
all 6980
ind 1156
+ 762 0
= 169 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 1100
all 6988
all 6989
+ 584 0
s 6991
* 6992 5
s 6993
= 737 6994
imp 6995 89
all 6996
imp 6997 89
* 1 6994
+ 6999 112
= 17 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6998 7005
imp 7006 89
imp 7007 89
imp 6990 7008
imp 7009 89
imp 7010 89
imp 247 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
= 1 69
= 70 17
imp 4419 965
spec 967 112 1851
spec 7022 1 7023
mp 4457 7024 1851
subst 1844 1 51 7025 2075
spec 53 5 1851
subst 7021 51 1 7026 7027
refl 59
law 7029
subst 7020 59 5 7028 7030
imp 583 1100
all 7032
all 7033
= 1973 6626
imp 7035 89
all 7036
imp 7037 89
+ 6631 267
= 17 7039
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 7038 7044
imp 7045 89
imp 7046 89
imp 7034 7047
imp 7048 89
imp 7049 89
imp 247 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
+ 17 0
= 1 5525
add0 17
law 7061
refl 7059
law 7063
subst 7060 7059 17 7062 7064
subst 7058 17 7059 7065 1851
subst 7019 5 59 7031 7066
intro 7067
gen 7068
mp 6981 6982 7069
= 5 6402
imp 7071 89
imp 1264 7072
imp 7073 89
imp 7074 89
all 7075
imp 4854 1250
all 7077
all 7078
= 737 4863
imp 7080 89
all 7081
imp 7082 89
+ 4868 112
= 17 7084
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 7083 7089
imp 7090 89
imp 7091 89
imp 7079 7092
imp 7093 89
imp 7094 89
imp 247 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
= 5 4889
imp 7104 89
imp 2374 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7103 7110
imp 865 1616
all 7112
all 7113
imp 7114 981
imp 7115 89
imp 7116 89
imp 247 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
= 5 4993
imp 7126 89
imp 2257 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7125 7132
all 7133
spec 1053 127 1851
spec 7134 5 7135
spec 7111 1 7136
mp 6899 7137 1851
+ 795 1281
= 169 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 1250
all 7144
all 7145
+ 591 635
s 7147
* 7148 5
s 7149
= 5284 7150
imp 7151 89
all 7152
imp 7153 89
* 1 7150
+ 7155 5282
= 17 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
imp 7163 89
imp 7146 7164
imp 7165 89
imp 7166 89
imp 247 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
+ 1234 2752
= 169 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 1616
all 7181
all 7182
s 6900
* 7184 5
s 7185
= 737 7186
imp 7187 89
all 7188
imp 7189 89
* 1 7186
+ 7191 112
= 17 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7190 7197
imp 7198 89
imp 7199 89
imp 7183 7200
imp 7201 89
imp 7202 89
imp 247 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
* 326 267
* 4587 584
= 7213 1
* 112 6402
* 127 922
= 7216 1413
subst 1509 5 6402 1851 3658
refl 7215
law 7219
subst 7217 6402 5 7218 7220
* 1 869
= 1 7216
= 7216 1
* 1043 267
* 6413 1
* 5 1413
= 7226 7227
spec 85 112 5003
spec 7228 267 7229
= 7213 4889
spec 5343 1 5344
refl 7212
law 7233
subst 7231 326 1043 7232 7234
= 1 7213
* 4587 1
* 127 59
= 7237 7238
spec 6440 1 6441
spec 7239 267 7240
subst 7236 7212 7215 7241 7234
subst 7224 7212 7225 7235 7242
subst 7224 7225 7222 7230 7243
subst 7223 7215 7222 7244 7220
subst 7214 7225 7222 7230 7235
subst 7214 7222 7215 7245 7246
subst 7214 7215 148 7221 7247
imp 583 1616
all 7249
all 7250
* 5048 795
s 7252
+ 7253 1
= 7254 6626
imp 7255 89
all 7256
imp 7257 89
+ 6631 7252
= 17 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7258 7264
imp 7265 89
imp 7266 89
imp 7251 7267
imp 7268 89
imp 7269 89
imp 247 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
s 133
+ 127 168
+ 267 112
s 7281
= 7282 1
+ 17 127
+ 51 7284
+ 267 371
= 1 7286
= 7286 1
+ 51 17
+ 127 7289
+ 267 5482
= 7291 1
+ 51 133
+ 51 7281
= 7294 304
+ 1 267
= 1329 7296
spec 15 127 1851
spec 7297 17 7298
refl 7293
law 7300
subst 7295 133 7284 7299 7301
+ 267 304
+ 51 1329
= 7303 7304
+ 584 8
+ 5 1592
= 7306 7307
all 7308
spec 34 127 1851
spec 7309 51 7310
spec 7305 17 7311
subst 7292 7293 7285 7302 7312
= 7286 1329
= 371 1
+ 17 51
+ 1 112
= 113 7317
spec 15 17 1851
spec 7318 51 7319
= 1 5517
= 5517 1
s 7059
= 5526 193
refl 7323
law 7325
subst 7324 7059 17 7062 7326
addS 17 0
law 7328
subst 7322 7323 168 7327 7329
refl 7316
law 7331
subst 7321 7316 168 7330 7332
subst 7315 7316 7289 7320 7333
refl 7280
law 7335
subst 7314 168 7289 7334 7336
subst 7288 7290 7285 7313 7337
subst 7287 7280 7285 7338 7336
+ 7284 51
+ 112 267
+ 7341 51
= 7342 1
+ 17 5484
+ 112 304
+ 51 113
= 7345 7346
+ 127 8
+ 5 128
= 7348 7349
all 7350
spec 34 17 1851
spec 7351 51 7352
spec 7347 127 7353
+ 17 5522
+ 267 51
+ 112 7356
= 7357 113
spec 7297 51 7298
refl 7355
law 7360
subst 7358 5522 5484 7359 7361
+ 7341 1
+ 112 1329
= 7363 7364
+ 127 5
+ 7366 1
= 7367 7348
all 7368
spec 23 17 1851
spec 7369 127 7370
spec 7365 51 7371
subst 7343 7355 7344 7362 7372
subst 7343 7344 7285 7354 7373
s 7284
= 1 7342
+ 7284 0
s 7377
+ 7341 0
s 7379
= 7380 193
add0 7284
law 7382
refl 7378
law 7384
subst 7381 7377 7284 7383 7385
addS 7284 0
law 7387
subst 7343 7378 7375 7386 7388
refl 7340
law 7390
subst 7376 7340 7375 7389 7391
= 7282 193
refl 7279
law 7394
subst 7393 133 7284 7299 7395
subst 7283 7375 7340 7392 7396
subst 7283 7340 7285 7374 7397
subst 7283 7285 7280 7339 7398
+ 795 591
= 169 7400
imp 7401 89
all 7402
imp 7403 89
imp 7404 1250
all 7405
all 7406
+ 591 267
s 7408
* 7409 5
s 7410
= 6524 7411
imp 7412 89
all 7413
imp 7414 89
* 1 7411
+ 7416 4981
= 17 7417
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 7415 7422
imp 7423 89
imp 7424 89
imp 7407 7425
imp 7426 89
imp 7427 89
imp 247 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
+ 1234 762
= 169 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 1616
all 7442
all 7443
s 1115
* 7445 5
s 7446
= 737 7447
imp 7448 89
all 7449
imp 7450 89
* 1 7447
+ 7452 112
= 17 7453
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7451 7458
imp 7459 89
imp 7460 89
imp 7444 7461
imp 7462 89
imp 7463 89
imp 247 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
s 7437
= 169 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 1616
all 7478
all 7479
s 7445
* 7481 5
s 7482
= 4860 7483
imp 7484 89
all 7485
imp 7486 89
* 1 7483
+ 7488 4858
= 17 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 7487 7494
imp 7495 89
imp 7496 89
imp 7480 7497
imp 7498 89
imp 7499 89
imp 247 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7472 7508
imp 865 2243
all 7510
all 7511
= 4898 874
imp 7513 89
all 7514
imp 7515 89
+ 879 4896
= 17 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7516 7522
imp 7523 89
imp 7524 89
imp 7512 7525
imp 7526 89
imp 7527 89
imp 247 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 5854 7536
all 7537
spec 902 267 1851
spec 7538 133 7539
spec 7509 326 7540
= 6662 7447
imp 7542 89
all 7543
imp 7544 89
+ 7452 6660
= 17 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 7545 7551
imp 7552 89
imp 7553 89
imp 7444 7554
imp 7555 89
imp 7556 89
imp 247 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 2374 7565
spec 7566 1 1851
mp 1264 7567 1851
mp 7436 7541 7568
subst 7278 7279 7280 7399 7569
subst 7211 7212 148 7248 7570
intro 7571
mp 7071 1851 1851
intro 7573
intro 7574
mp 7073 1851 7575
intro 7576
dne 7577
mp 7071 7572 7578
intro 7579
mp 1264 1851 1851
intro 7581
intro 7582
mp 7073 1851 7583
intro 7584
dne 7585
mp 1264 7580 7586
intro 7587
mp 7074 7588 1851
mp 7175 1851 7589
intro 7590
gen 7591
mp 7076 7138 7592
intro 7593
dne 7594
intro 7595
gen 7596
intro 7597
gen 7598
mp 6940 7070 7599
intro 7600
gen 7601
gen 7602
gen 7603
mp 1161 6885 7604
intro 7605
imp 4854 1012
all 7607
all 7608
= 634 4863
imp 7610 89
all 7611
imp 7612 89
+ 4868 127
= 17 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7613 7619
imp 7620 89
imp 7621 89
imp 7609 7622
imp 7623 89
imp 7624 89
imp 247 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7609 7092
imp 7634 89
imp 7635 89
imp 247 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 104
imp 7633 7645
all 7646
all 7647
imp 1082 7648
all 7649
= 634 234
imp 7651 89
all 7652
imp 7653 89
+ 239 127
= 17 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7654 7660
imp 7661 89
imp 7662 89
imp 3987 7663
imp 7664 89
imp 7665 89
imp 247 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 3998 104
imp 7674 7675
all 7676
all 7677
ind 1082
imp 4457 965
spec 967 17 1851
spec 7680 1 7681
mp 3998 7682 1851
subst 1844 1 51 7683 2075
spec 7680 5 7681
mp 7674 7685 1851
subst 4674 51 1 7684 7686
intro 7687
intro 7688
gen 7689
gen 7690
mp 7678 7679 7691
= 17 2876
imp 7693 89
imp 2207 7694
imp 7695 89
imp 7696 89
all 7697
imp 4792 1100
all 7699
all 7700
imp 7701 4812
imp 7702 89
imp 7703 89
imp 247 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 1308 7072
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7712 7717
imp 865 1250
all 7719
all 7720
imp 7721 981
imp 7722 89
imp 7723 89
imp 247 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 1675 7105
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7732 7737
all 7738
spec 1053 112 1851
spec 7739 17 7740
spec 7718 5 7741
mp 7633 7742 1851
= 17 6402
imp 7744 89
imp 1308 7745
imp 7746 89
imp 7747 89
all 7748
= 634 4798
imp 7750 89
all 7751
imp 7752 89
+ 4803 127
= 17 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7753 7759
imp 7760 89
imp 7761 89
imp 7701 7762
imp 7763 89
imp 7764 89
imp 247 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 4737 1250
all 7774
all 7775
imp 7776 4757
imp 7777 89
imp 7778 89
imp 247 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 4143 7105
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7787 7792
spec 7134 112 7135
spec 7793 5 7794
mp 7773 7795 1851
* 17 584
= 7797 1
mp 7744 1851 1851
intro 7799
intro 7800
mp 7746 1851 7801
intro 7802
dne 7803
refl 17
law 7805
subst 1749 17 6402 7804 7806
= 7797 4889
imp 1280 5672
imp 7809 89
imp 7810 89
imp 247 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
= 1973 2754
imp 7820 89
all 7821
imp 7822 89
+ 2759 267
= 17 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 7823 7829
imp 7830 89
imp 7831 89
imp 4132 7832
imp 7833 89
imp 7834 89
imp 247 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 4143 4674
imp 7843 7844
imp 4159 6589
imp 7846 89
imp 7847 89
imp 247 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 4170 104
imp 7856 7857
all 7858
spec 7859 5 1851
spec 7845 1 7860
= 112 268
imp 7862 89
imp 7819 7863
mp 7819 1851 1851
intro 7865
intro 7866
mp 7864 1851 7867
intro 7868
dne 7869
mp 7819 7861 7870
mp 1308 1851 1851
intro 7872
intro 7873
mp 7746 1851 7874
intro 7875
dne 7876
mp 1308 7871 7877
refl 268
law 7879
subst 7808 5 1 7878 7880
subst 7798 6402 17 7807 7881
mp 7862 1851 1851
intro 7883
intro 7884
mp 7864 1851 7885
intro 7886
dne 7887
subst 3264 268 17 7882 7888
mp 2719 1851 7889
intro 7890
gen 7891
mp 7749 7796 7892
intro 7893
dne 7894
mp 37 1851 7895
intro 7896
gen 7897
mp 7698 7743 7898
intro 7899
dne 7900
intro 7901
intro 7902
gen 7903
gen 7904
intro 7905
gen 7906
mp 7650 7692 7907
gen 7908
mp 1084 7606 7909
intro 7910
imp 7698 89
= 112 6402
imp 7913 89
imp 1308 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
* 635 17
s 7920
= 7 7921
imp 7922 89
all 7923
imp 7924 89
* 1 7921
+ 7926 5
= 112 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7925 7932
imp 7933 89
imp 7934 89
all 7935
= 267 259
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 257 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
all 7946
spec 408 5 1851
spec 7947 1 7948
spec 406 112 7949
= 127 4889
imp 7951 89
imp 4143 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
spec 7955 1 1851
= 127 240
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
imp 238 7963
imp 7964 89
= 584 259
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 257 7970
imp 7971 89
= 584 1092
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 1091 7977
imp 7978 89
imp 7972 7979
imp 1165 7980
all 7981
all 7982
= 169 1170
imp 7984 89
all 7985
imp 7986 89
+ 1175 17
= 127 7988
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
imp 7987 7993
imp 7994 89
imp 7995 89
imp 7983 7996
imp 7997 89
imp 7998 89
imp 7965 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
spec 1306 17 1851
= 232 4532
imp 8006 89
all 8007
imp 8008 89
* 1 4532
+ 8010 51
= 112 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8009 8016
imp 8017 89
* 271 127
s 8019
= 999 8020
imp 8021 89
all 8022
imp 8023 89
* 1 8020
+ 8025 997
= 267 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 8024 8031
imp 8032 89
imp 819 8033
imp 996 8034
all 8035
all 8036
imp 8037 7935
imp 8038 89
imp 8039 89
imp 8018 8040
imp 8041 89
spec 8002 5 1851
mp 8018 1851 1851
= 737 2752
imp 8045 89
all 8046
imp 8047 89
= 7 456
imp 8049 89
all 8050
imp 8051 89
* 1 456
+ 8053 5
= 584 8054
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8052 8059
imp 8060 89
s 371
* 8062 267
s 8063
= 1087 8064
imp 8065 89
all 8066
imp 8067 89
* 1 8064
+ 8069 1085
= 584 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8068 8075
imp 8076 89
imp 8061 8077
imp 8048 8078
* 271 584
s 8080
= 1237 8081
imp 8082 89
all 8083
imp 8084 89
* 1 8081
+ 8086 1235
= 591 8087
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
imp 8085 8092
imp 8093 89
imp 600 8094
imp 4737 8095
all 8096
spec 8097 5 1851
spec 8079 1 8098
= 2221 1281
imp 8100 89
all 8101
imp 8102 89
= 737 762
imp 8104 89
all 8105
imp 8106 89
= 2444 5
imp 8108 89
all 8109
imp 8110 89
imp 8111 4387
imp 8107 8112
= 634 17
imp 8114 89
all 8115
imp 8116 89
= 634 5
imp 8118 89
all 8119
imp 8120 89
imp 108 8121
imp 8117 8122
all 8123
spec 125 6 1851
spec 8124 584 8125
spec 8113 861 8126
mp 996 8127 1851
spec 102 584 1851
mp 8103 8128 8129
mp 4854 8099 8130
mp 819 8131 1851
intro 8132
intro 8133
gen 8134
gen 8135
mp 8037 1851 8136
mp 7934 8137 1851
intro 8138
mp 8039 8044 8139
intro 8140
mp 8042 8043 8141
intro 8142
mp 8004 8005 8143
intro 8144
mp 1308 1851 8145
* 4861 17
s 8147
= 924 8148
imp 8149 89
all 8150
imp 8151 89
* 1 8148
+ 8153 922
= 112 8154
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 8152 8159
imp 8160 89
= 634 8148
imp 8162 89
all 8163
imp 8164 89
+ 8153 127
= 112 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8165 8171
imp 8172 89
* 4796 112
s 8174
= 1973 8175
imp 8176 89
all 8177
imp 8178 89
* 1 8175
+ 8180 267
= 127 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 8179 8186
imp 8187 89
= 7 8175
imp 8189 89
all 8190
imp 8191 89
+ 8180 5
= 127 8193
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 8192 8198
imp 8199 89
imp 8200 3264
imp 8188 8201
* 4741 127
s 8203
= 169 8204
imp 8205 89
all 8206
imp 8207 89
* 1 8204
+ 8209 17
= 267 8210
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
imp 8208 8215
imp 8216 89
= 7 8204
imp 8218 89
all 8219
imp 8220 89
+ 8209 5
= 267 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8221 8227
imp 8228 89
imp 8229 104
imp 8217 8230
all 8231
= 169 456
imp 8233 89
all 8234
imp 8235 89
+ 8053 17
= 584 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8236 8242
imp 8243 89
imp 8061 104
imp 8244 8245
all 8246
all 8247
= 591 534
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 532 8253
imp 8254 89
= 591 689
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 688 8260
imp 8261 89
imp 8262 104
imp 8255 8263
all 8264
all 8265
all 8266
spec 702 17 1851
spec 8267 5 8268
spec 8248 633 8269
spec 8232 112 8270
spec 8202 6402 8271
mp 8173 8272 1851
= 1973 635
imp 8274 89
all 8275
imp 8276 89
= 5569 861
imp 8278 89
all 8279
imp 8280 89
* 861 112
s 8282
= 7 8283
imp 8284 89
all 8285
imp 8286 89
* 1 8283
+ 8288 5
= 127 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8287 8294
imp 8295 89
= 832 8175
imp 8297 89
all 8298
imp 8299 89
+ 8180 830
= 127 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8300 8306
imp 8307 89
imp 8296 8308
imp 8281 8309
imp 4854 8034
all 8311
spec 8312 127 1851
spec 8310 1 8313
spec 92 633 1851
mp 8277 8314 8315
mp 7934 8316 1851
mp 8161 8273 8317
mp 7913 8146 8318
intro 8319
mp 7916 7958 8320
intro 8321
mp 7957 1851 8322
intro 8323
gen 8324
mp 7936 7950 8325
intro 8326
dne 8327
intro 8328
mp 980 1851 1851
intro 8330
intro 8331
mp 982 1851 8332
intro 8333
dne 8334
mp 980 8329 8335
intro 8336
mp 868 1851 1851
intro 8338
intro 8339
mp 982 1851 8340
intro 8341
dne 8342
mp 868 8337 8343
intro 8344
mp 983 1851 1851
intro 8346
intro 8347
mp 985 1851 8348
intro 8349
dne 8350
mp 983 8345 8351
intro 8352
mp 247 1851 1851
intro 8354
intro 8355
mp 985 1851 8356
intro 8357
dne 8358
mp 247 8353 8359
intro 8360
mp 986 8361 1851
mp 7919 1851 8362
intro 8363
gen 8364
mp 988 1851 8365
intro 8366
dne 8367
mp 7912 1851 8368
intro 8369
gen 8370
mp 991 1851 8371
intro 8372
dne 8373
intro 8374
gen 8375
gen 8376
gen 8377
mp 1054 7911 8378
intro 8379
= 5 51
= 17 51
= 634 4532
imp 8383 89
all 8384
imp 8385 89
+ 8010 127
= 112 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 8386 8392
imp 8393 89
= 7 4532
imp 8395 89
all 8396
imp 8397 89
+ 8010 5
= 112 8399
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
imp 8398 8404
imp 8405 89
= 112 1
imp 8406 8407
imp 8394 8408
= 169 4610
imp 8410 89
all 8411
imp 8412 89
* 1 4610
+ 8414 17
= 127 8415
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 8413 8420
imp 8421 89
= 7 4610
imp 8423 89
all 8424
imp 8425 89
+ 8414 5
= 127 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8426 8432
imp 8433 89
imp 8434 104
imp 8422 8435
all 8436
= 584 534
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 532 8442
imp 8443 89
= 584 689
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 688 8449
imp 8450 89
imp 8451 104
imp 8444 8452
all 8453
all 8454
all 8455
spec 702 5 1851
spec 8456 1 8457
spec 700 0 8458
spec 8437 17 8459
spec 8409 51 8460
mp 952 8461 1851
mp 247 8462 1851
intro 8463
mp 952 1851 1851
intro 8465
intro 8466
mp 954 1851 8467
intro 8468
dne 8469
mp 952 8464 8470
intro 8471
mp 940 1851 1851
intro 8473
intro 8474
mp 954 1851 8475
intro 8476
dne 8477
mp 940 8472 8478
intro 8479
mp 955 1851 1851
intro 8481
intro 8482
mp 957 1851 8483
intro 8484
dne 8485
mp 955 8480 8486
intro 8487
mp 957 1851 8356
intro 8489
dne 8490
mp 247 8488 8491
intro 8492
mp 958 8493 1851
mp 8382 1851 8494
intro 8495
gen 8496
mp 960 1851 8497
intro 8498
dne 8499
mp 8381 1851 8500
intro 8501
gen 8502
mp 963 1851 8503
intro 8504
dne 8505
intro 8506
gen 8507
gen 8508
mp 968 8380 8509
intro 8510
= 1268 112
imp 8512 89
all 8513
imp 8514 89
= 7238 17
spec 8513 59 1851
* 267 69
= 8518 1
* 4597 5
= 8520 1
= 8520 64
refl 7237
law 8523
subst 8522 4587 112 1851 8524
subst 8521 326 17 1851 8525
= 1 8520
* 4597 1
* 267 70
= 8528 8529
* 4634 1
* 584 59
= 8531 8532
all 8533
spec 86 127 1851
spec 8534 5 8535
spec 8530 1 8536
subst 8527 7237 7238 8537 8524
subst 8519 7237 17 8526 8538
mp 8516 8517 8539
intro 8540
mp 8515 1851 8541
intro 8542
gen 8543
mp 329 1851 8544
intro 8545
dne 8546
mp 6199 1851 8547
intro 8548
gen 8549
mp 329 1851 8550
intro 8551
dne 8552
intro 8553
intro 8554
gen 8555
gen 8556
gen 8557
mp 921 8511 8558
intro 8559
imp 992 89
all 8561
imp 8562 89
imp 906 8563
all 8564
imp 964 89
all 8566
imp 8567 89
ind 906
spec 8566 51 1851
mp 302 8570 2159
intro 8571
mp 8568 8569 8572
imp 7644 89
all 8574
imp 8575 89
spec 8574 1364 1851
* 112 584
s 8578
+ 8579 1
= 8580 4863
imp 8581 89
all 8582
imp 8583 89
+ 4868 8578
= 17 8585
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
imp 8584 8590
imp 8591 89
imp 8592 89
imp 7609 8593
imp 8594 89
imp 8595 89
imp 247 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 1042 8604
* 112 591
s 8606
+ 8607 1
= 8608 874
imp 8609 89
all 8610
imp 8611 89
+ 879 8606
= 17 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 8612 8618
imp 8619 89
imp 8620 89
imp 6888 8621
imp 8622 89
imp 8623 89
imp 247 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
imp 1114 8632
all 8633
spec 902 17 1851
spec 8634 5 8635
spec 8605 1 8636
mp 860 8637 1851
mp 899 8577 8638
intro 8639
mp 8576 1851 8640
intro 8641
gen 8642
mp 905 1851 8643
intro 8644
dne 8645
intro 8646
gen 8647
mp 8565 8573 8648
gen 8649
mp 908 8560 8650
intro 8651
* 127 584
s 8653
+ 8654 1
= 8655 4863
imp 8656 89
all 8657
imp 8658 89
+ 4868 8653
= 17 8660
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
imp 8659 8665
imp 8666 89
imp 8667 89
imp 7609 8668
imp 8669 89
imp 8670 89
imp 247 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
* 267 591
s 8680
+ 8681 1
= 8682 4798
imp 8683 89
all 8684
imp 8685 89
+ 4803 8680
= 17 8687
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 8686 8692
imp 8693 89
imp 8694 89
imp 7701 8695
imp 8696 89
imp 8697 89
imp 247 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
= 7 453
imp 8707 89
all 8708
imp 8709 89
* 1 453
+ 8711 5
= 584 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8710 8717
imp 8718 89
imp 8719 266
imp 4792 8720
all 8721
all 8722
imp 8723 89
imp 8694 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 600 266
imp 4737 8732
all 8733
all 8734
imp 8735 89
imp 4756 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
= 795 764
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 761 8749
imp 8750 89
imp 8751 266
imp 755 8752
all 8753
all 8754
imp 8755 89
imp 751 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
all 8764
all 8765
spec 787 5 1851
spec 8766 1 8767
spec 785 371 8768
spec 8744 5336 8769
* 584 762
s 8771
+ 8772 1
= 8773 4743
imp 8774 89
all 8775
imp 8776 89
+ 4748 8771
= 17 8778
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 8777 8783
imp 8784 89
imp 8785 89
imp 7776 8786
imp 8787 89
imp 8788 89
imp 247 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 6012 1616
all 8798
all 8799
* 591 795
s 8801
+ 8802 1
= 8803 6018
imp 8804 89
all 8805
imp 8806 89
+ 6023 8801
= 17 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8807 8813
imp 8814 89
imp 8815 89
imp 8800 8816
imp 8817 89
imp 8818 89
imp 247 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
= 112 240
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 238 8832
imp 8833 89
= 267 1242
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 1241 8839
imp 8840 89
imp 7943 8841
imp 4737 8842
all 8843
all 8844
= 112 8778
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
imp 8777 8850
imp 8851 89
imp 8852 89
imp 8845 8853
imp 8854 89
imp 8855 89
imp 8834 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
spec 8825 5 1851
spec 8859 1 1851
= 232 4610
imp 8864 89
all 8865
imp 8866 89
+ 8414 51
= 127 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 8867 8873
imp 8874 89
= 304 861
imp 8876 89
all 8877
imp 8878 89
= 304 1281
imp 8880 89
all 8881
imp 8882 89
* 51 127
s 8884
= 7 8885
imp 8886 89
all 8887
imp 8888 89
* 1 8885
+ 8890 5
= 267 8891
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
imp 8889 8896
imp 8897 89
imp 8898 8406
imp 8883 8899
spec 8722 0 1851
spec 8900 51 8901
spec 308 267 1851
mp 8879 8902 8903
mp 8875 8904 1851
mp 247 1851 8905
= 5 591
imp 8907 89
* 271 267
s 8909
= 1087 8910
imp 8911 89
all 8912
imp 8913 89
* 1 8910
+ 8915 1085
= 584 8916
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
imp 8914 8921
imp 8922 89
+ 271 1
= 8924 2752
imp 8925 89
all 8926
imp 8927 89
+ 8062 1
= 8929 2848
imp 8930 89
all 8931
imp 8932 89
* 8062 584
s 8934
= 7 8935
imp 8936 89
all 8937
imp 8938 89
* 1 8935
+ 8940 5
= 591 8941
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 8939 8946
imp 8947 89
* 8062 127
s 8949
= 7 8950
imp 8951 89
all 8952
imp 8953 89
* 1 8950
+ 8955 5
= 267 8956
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
imp 8954 8961
imp 8962 89
imp 8948 8963
imp 8933 8964
* 1 762
imp 771 8719
imp 6012 8967
all 8968
spec 8969 6 1851
spec 8965 8966 8970
= 8929 6
imp 8972 89
all 8973
imp 8974 89
imp 4387 8975
spec 175 6 1851
spec 8976 591 8977
mp 1165 8978 1851
mp 8928 8971 8979
= 737 795
imp 8981 89
all 8982
imp 8983 89
* 371 584
s 8985
= 7 8986
imp 8987 89
all 8988
imp 8989 89
* 1 8986
+ 8991 5
= 591 8992
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 8990 8997
imp 8998 89
= 1237 8935
imp 9000 89
all 9001
imp 9002 89
+ 8940 1235
= 591 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9003 9009
imp 9010 89
imp 8999 9011
imp 8984 9012
* 271 591
s 9014
= 1603 9015
imp 9016 89
all 9017
imp 9018 89
* 1 9015
+ 9020 1601
= 762 9021
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
imp 9019 9026
imp 9027 89
imp 771 9028
imp 2748 9029
all 9030
spec 9031 5 1851
spec 9013 1 9032
mp 1165 9033 1851
all 8969
imp 6052 805
all 9036
all 9037
= 737 2848
imp 9039 89
all 9040
imp 9041 89
imp 696 8999
imp 9042 9043
imp 9038 9044
s 2227
= 169 9046
imp 9047 89
all 9048
imp 9049 89
* 168 795
s 9051
= 7 9052
imp 9053 89
all 9054
imp 9055 89
* 1 9052
+ 9057 5
= 1234 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 9056 9063
imp 9064 89
imp 9065 771
imp 9050 9066
all 9067
all 9068
imp 8719 771
imp 6012 9070
imp 9069 9071
all 9072
* 168 1234
s 9074
= 7 9075
imp 9076 89
all 9077
imp 9078 89
* 1 9075
+ 9080 5
= 1600 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 9079 9086
imp 9087 89
imp 9088 804
imp 583 9089
all 9090
all 9091
imp 600 804
imp 812 9093
imp 9092 9094
all 9095
all 9096
* 168 1600
s 9098
= 7 9099
imp 9100 89
all 9101
imp 9102 89
* 1 9099
+ 9104 5
= 2227 9105
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
imp 9103 9110
imp 9111 89
= 1234 593
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 590 9117
imp 9118 89
imp 9112 9119
imp 583 9120
all 9121
all 9122
= 762 715
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 713 9128
imp 9129 89
imp 9130 9065
imp 812 9131
imp 9123 9132
all 9133
all 9134
all 9135
* 168 2227
s 9137
= 7 9138
imp 9139 89
all 9140
imp 9141 89
* 1 9138
+ 9143 5
= 2452 9144
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 9142 9149
imp 9150 89
imp 9151 600
imp 583 9152
all 9153
all 9154
imp 819 9088
imp 812 9156
imp 9155 9157
all 9158
all 9159
all 9160
all 9161
= 2556 797
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
imp 794 9167
imp 9168 89
imp 9169 600
imp 583 9170
all 9171
all 9172
= 2227 593
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
imp 590 9178
imp 9179 89
imp 819 9180
imp 812 9181
imp 9173 9182
all 9183
all 9184
all 9185
all 9186
all 9187
spec 828 267 1851
spec 9188 127 9189
spec 9162 112 9190
spec 9136 17 9191
spec 9097 1281 9192
spec 9073 5 9193
spec 9045 1 9194
mp 9035 9195 1851
mp 4792 9196 1851
mp 266 9197 1851
mp 8719 9034 9198
mp 8923 8980 9199
intro 9200
= 25 762
imp 9202 89
all 9203
imp 9204 89
imp 4674 89
imp 9206 4387
imp 121 9207
spec 210 5 1851
spec 9208 591 9209
spec 5238 591 5239
mp 4792 9211 1851
mp 9205 9210 9212
mp 8908 9213 1851
mp 1165 9201 9214
mp 1099 1851 9215
intro 9216
* 17 1234
s 9218
+ 9219 1
s 6
* 9221 127
s 9222
= 9220 9223
imp 9224 89
all 9225
imp 9226 89
* 1 9223
+ 9228 9218
= 267 9229
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 9227 9234
imp 9235 89
subst 1509 5 591 1851 3658
* 6056 127
s 9238
= 1237 9239
imp 9240 89
all 9241
imp 9242 89
* 1 9239
+ 9244 1235
= 267 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9243 9250
imp 9251 89
* 2752 112
s 9253
= 7 9254
imp 9255 89
all 9256
imp 9257 89
* 1 9254
+ 9259 5
= 127 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 9258 9265
imp 9266 89
= 5583 9254
imp 9268 89
all 9269
imp 9270 89
+ 9259 591
= 127 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9271 9277
imp 9278 89
+ 2752 1
* 2848 127
s 9281
= 9280 9282
imp 9283 89
all 9284
imp 9285 89
* 1 9282
+ 9287 762
= 267 9288
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
imp 9286 9293
imp 9294 89
= 7 9282
imp 9296 89
all 9297
imp 9298 89
+ 9287 5
= 267 9300
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
imp 9299 9305
imp 9306 89
= 591 1
imp 9307 9308
imp 9295 9309
* 2934 267
s 9311
= 169 9312
imp 9313 89
all 9314
imp 9315 89
* 1 9312
+ 9317 17
= 584 9318
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
imp 9316 9323
imp 9324 89
= 7 9312
imp 9326 89
all 9327
imp 9328 89
+ 9317 5
= 584 9330
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
imp 9329 9335
imp 9336 89
imp 9337 104
imp 9325 9338
all 9339
= 169 8986
imp 9341 89
all 9342
imp 9343 89
+ 8991 17
= 591 9345
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 9344 9350
imp 9351 89
imp 8999 104
imp 9352 9353
all 9354
all 9355
= 762 534
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 532 9361
imp 9362 89
= 762 689
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
imp 688 9368
imp 9369 89
imp 9370 104
imp 9363 9371
all 9372
all 9373
all 9374
spec 702 112 1851
spec 9375 17 9376
spec 9356 591 9377
spec 9340 584 9378
spec 9310 1 9379
* 2752 267
s 9381
= 5583 9382
imp 9383 89
all 9384
imp 9385 89
* 1 9382
+ 9387 591
= 584 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9386 9393
imp 9394 89
= 9280 2752
imp 9396 89
all 9397
imp 9398 89
+ 2848 1
= 9400 2848
imp 9401 89
all 9402
imp 9403 89
* 2848 584
s 9405
= 7 9406
imp 9407 89
all 9408
imp 9409 89
* 1 9406
+ 9411 5
= 591 9412
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 9410 9417
imp 9418 89
imp 9419 9307
imp 9404 9420
spec 8969 591 1851
spec 9421 584 9422
spec 92 1281 1851
mp 9399 9423 9424
mp 9395 9425 1851
mp 9279 9380 9426
= 169 497
imp 9428 89
all 9429
imp 9430 89
* 1 497
+ 9432 17
= 267 9433
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 9431 9438
imp 9439 89
subst 9440 5 591 1851 1851
mp 9267 9427 9441
subst 9252 584 1 9442 1851
subst 9236 591 5 9237 9443
mp 1099 1851 9444
intro 9445
mp 8908 9217 9446
intro 9447
dne 9448
intro 9449
intro 9450
gen 9451
gen 9452
mp 7701 1851 9453
mp 8694 9454 1851
intro 9455
mp 8697 8906 9456
intro 9457
mp 8700 8863 9458
intro 9459
mp 8861 8862 9460
intro 9461
intro 9462
mp 8723 1851 1851
intro 9464
intro 9465
mp 8725 1851 9466
intro 9467
dne 9468
mp 8723 9463 9469
intro 9470
mp 8694 1851 1851
intro 9472
intro 9473
mp 8725 1851 9474
intro 9475
dne 9476
mp 8694 9471 9477
intro 9478
mp 8726 9479 1851
mp 8827 1851 9480
intro 9481
gen 9482
mp 8728 1851 9483
intro 9484
dne 9485
mp 8797 1851 9486
intro 9487
gen 9488
mp 8731 8770 9489
intro 9490
dne 9491
intro 9492
mp 751 1851 1851
intro 9494
intro 9495
mp 850 1851 9496
intro 9497
dne 9498
mp 751 9493 9499
intro 9500
mp 848 1851 1851
intro 9502
intro 9503
mp 850 1851 9504
intro 9505
dne 9506
mp 848 9501 9507
intro 9508
mp 851 1851 1851
intro 9510
intro 9511
mp 853 1851 9512
intro 9513
dne 9514
mp 851 9509 9515
intro 9516
mp 853 1851 8356
intro 9518
dne 9519
mp 247 9517 9520
intro 9521
mp 854 9522 1851
mp 8706 1851 9523
intro 9524
gen 9525
mp 856 1851 9526
intro 9527
dne 9528
mp 8679 1851 9529
intro 9530
gen 9531
mp 859 1851 9532
intro 9533
dne 9534
intro 9535
gen 9536
gen 9537
gen 9538
mp 903 8652 9539
intro 9540
* 371 591
s 9542
= 7 9543
imp 9544 89
all 9545
imp 9546 89
* 1 9543
+ 9548 5
= 762 9549
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
imp 9547 9554
imp 9555 89
imp 9556 89
all 9557
imp 804 89
all 9559
imp 9560 89
= 1234 259
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 257 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
all 9571
spec 408 584 1851
spec 9572 267 9573
spec 9561 5 9574
= 169 9543
imp 9576 89
all 9577
imp 9578 89
+ 9548 17
= 762 9580
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
imp 9579 9585
imp 9586 89
* 633 762
s 9588
= 7 9589
imp 9590 89
all 9591
imp 9592 89
* 1 9589
+ 9594 5
= 795 9595
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
imp 9593 9600
imp 9601 89
* 633 584
s 9603
= 169 9604
imp 9605 89
all 9606
imp 9607 89
* 1 9604
+ 9609 17
= 591 9610
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
imp 9608 9615
imp 9616 89
= 7 9604
imp 9618 89
all 9619
imp 9620 89
+ 9609 5
= 591 9622
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 9621 9627
imp 9628 89
imp 9629 104
imp 9617 9630
* 635 591
s 9632
= 169 9633
imp 9634 89
all 9635
imp 9636 89
* 1 9633
+ 9638 17
= 762 9639
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 9637 9644
imp 9645 89
= 7 9633
imp 9647 89
all 9648
imp 9649 89
+ 9638 5
= 762 9651
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 9650 9656
imp 9657 89
imp 9658 104
imp 9646 9659
all 9660
* 371 762
s 9662
= 169 9663
imp 9664 89
all 9665
imp 9666 89
* 1 9663
+ 9668 17
= 795 9669
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 9667 9674
imp 9675 89
= 7 9663
imp 9677 89
all 9678
imp 9679 89
+ 9668 5
= 795 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 9680 9686
imp 9687 89
imp 9688 104
imp 9676 9689
all 9690
all 9691
= 1234 534
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 532 9697
imp 9698 89
= 1234 689
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 688 9704
imp 9705 89
imp 9706 104
imp 9699 9707
all 9708
all 9709
all 9710
spec 702 267 1851
spec 9711 127 9712
spec 9692 17 9713
spec 9661 1 9714
spec 9631 5 9715
= 737 127
imp 9717 89
all 9718
imp 9719 89
= 634 267
imp 9721 89
all 9722
imp 9723 89
imp 9602 9629
imp 9724 9725
imp 755 9066
all 9727
spec 9728 17 1851
spec 9726 1 9729
mp 9720 9730 1851
mp 9556 9731 1851
mp 8061 9716 9732
mp 8244 9733 1851
subst 9602 1 5 9734 1851
mp 9587 1851 9735
intro 9736
gen 9737
mp 9558 9575 9738
intro 9739
dne 9740
intro 9741
intro 9742
intro 9743
gen 9744
gen 9745
gen 9746
gen 9747
gen 9748
gen 9749
gen 9750
mp 829 9541 9751
intro 9752
imp 436 356
imp 317 9754
all 9755
+ 267 17
+ 9757 1
= 9758 5
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 9756 9763
imp 9764 89
imp 9765 89
imp 317 9766
imp 9767 89
imp 9768 89
all 9769
+ 584 112
+ 9771 1
= 9772 5
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
imp 359 9777
imp 9778 89
imp 9779 89
imp 317 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
spec 369 113 1851
spec 9785 5 9786
imp 804 266
imp 996 9788
all 9789
all 9790
imp 9791 89
imp 1066 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 771 722
imp 755 9801
all 9802
all 9803
imp 9804 89
all 9805
imp 3263 356
imp 317 9807
all 9808
= 1592 5
imp 9810 89
all 9811
imp 9812 89
imp 804 722
imp 996 9814
all 9815
all 9816
imp 9817 89
all 9818
imp 9819 89
imp 9813 9820
imp 9809 9821
imp 317 9822
imp 9065 722
imp 583 9824
all 9825
all 9826
imp 9827 89
all 9828
imp 9829 89
imp 3359 9830
imp 359 9831
imp 317 9832
all 9833
= 1600 593
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 590 9839
imp 9840 89
imp 9841 722
imp 583 9842
all 9843
all 9844
imp 9845 89
all 9846
imp 9847 89
imp 8111 9848
imp 359 9849
imp 317 9850
all 9851
all 9852
spec 735 127 1851
spec 9853 112 9854
spec 9834 17 9855
spec 9823 1 9856
mp 317 9857 1851
mp 9756 9858 1851
= 1329 9757
imp 9860 89
all 9861
imp 9862 89
= 1592 9771
imp 9864 89
all 9865
imp 9866 89
imp 9776 9813
imp 9867 9868
imp 108 3359
imp 3323 9870
all 9871
spec 125 127 1851
spec 9872 7366 9873
spec 9869 1 9874
= 7366 7366
spec 9861 5 1851
refl 7366
law 9878
mp 9876 9877 9879
intro 9880
mp 9863 9875 9881
mp 9762 9882 1851
mp 2359 9859 9883
= 1973 1170
imp 9885 89
all 9886
imp 9887 89
+ 1175 267
= 17 9889
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 9888 9894
imp 9895 89
imp 9065 266
imp 1165 9897
all 9898
all 9899
imp 9900 89
imp 9896 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
s 5266
= 634 9910
imp 9911 89
all 9912
imp 9913 89
* 1 9910
+ 9915 127
= 5 9916
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 9914 9921
imp 9922 89
= 127 8712
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 8710 9928
imp 9929 89
= 112 8712
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
imp 8710 9935
imp 9936 89
imp 9930 9937
imp 996 9938
all 9939
all 9940
imp 9941 89
imp 9923 9942
imp 9943 89
imp 9944 89
all 9945
imp 3263 488
imp 317 9947
all 9948
= 8 584
imp 9950 89
all 9951
imp 9952 89
imp 9953 569
imp 317 9954
all 9955
* 861 127
s 9957
= 169 9958
imp 9959 89
all 9960
imp 9961 89
* 1 9958
+ 9963 17
= 5 9964
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 9962 9969
imp 9970 89
= 267 593
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
imp 590 9976
imp 9977 89
imp 9978 607
imp 1165 9979
all 9980
all 9981
imp 9982 89
imp 9971 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 352 9988
imp 9956 9989
imp 565 9990
imp 352 440
imp 317 9992
all 9993
= 5 8237
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
imp 8236 9999
imp 10000 89
= 584 764
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
imp 761 10006
imp 10007 89
= 112 764
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
imp 761 10013
imp 10014 89
imp 10008 10015
imp 583 10016
all 10017
all 10018
imp 10019 89
imp 10001 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 436 10025
imp 9994 10026
imp 432 10027
all 10028
spec 623 1 1851
spec 622 5 10030
spec 10029 112 10031
spec 9991 17 10032
mp 313 10033 1851
mp 9949 10034 1851
= 9772 17
imp 10036 89
all 10037
imp 10038 89
= 113 9771
imp 10040 89
all 10041
imp 10042 89
+ 591 127
= 128 10044
imp 10045 89
all 10046
imp 10047 89
+ 10044 1
= 10049 5
imp 10050 89
all 10051
imp 10052 89
imp 10053 707
imp 10048 10054
imp 108 2359
imp 3532 10056
all 10057
spec 125 17 1851
spec 10058 9757 10059
spec 10055 5 10060
+ 17 267
= 10062 9757
spec 10041 267 1851
spec 7318 267 7319
mp 10063 10064 10065
intro 10066
mp 10043 10061 10067
mp 10039 10068 1851
mp 117 10035 10069
= 5569 1283
imp 10071 89
all 10072
imp 10073 89
+ 1288 584
= 17 10075
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 10074 10080
imp 10081 89
imp 9088 266
imp 1277 10083
all 10084
all 10085
imp 10086 89
imp 10082 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
spec 10093 1 1851
imp 804 9937
imp 996 10097
all 10098
all 10099
imp 10100 89
imp 9923 10101
imp 10102 89
spec 9904 17 1851
mp 9923 1851 1851
= 267 8992
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
imp 8990 10110
imp 10111 89
= 127 8992
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
imp 8990 10117
imp 10118 89
imp 10112 10119
imp 8107 10120
= 267 764
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
imp 761 10126
imp 10127 89
imp 10008 10128
imp 1277 10129
all 10130
spec 10131 5 1851
spec 10121 1 10132
mp 996 10133 1851
* 371 795
s 10135
= 7 10136
imp 10137 89
all 10138
imp 10139 89
* 1 10136
+ 10141 5
= 1234 10142
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 10140 10147
imp 10148 89
imp 10149 10112
imp 8107 10150
imp 9088 10008
imp 1277 10152
all 10153
spec 10154 5 1851
spec 10151 1 10155
mp 996 10156 1851
mp 804 10157 1851
mp 9930 10134 10158
intro 10159
intro 10160
gen 10161
gen 10162
mp 10100 10105 10163
intro 10164
mp 10103 10104 10165
intro 10166
mp 9906 10096 10167
intro 10168
intro 10169
mp 9941 1851 1851
intro 10171
intro 10172
mp 9943 1851 10173
intro 10174
dne 10175
mp 9941 10170 10176
intro 10177
intro 10105
intro 10179
mp 9943 1851 10180
intro 10181
dne 10182
mp 9923 10178 10183
intro 10184
mp 9944 10185 1851
mp 10095 1851 10186
intro 10187
gen 10188
mp 9946 10070 10189
intro 10190
dne 10191
mp 9909 1851 10192
intro 10193
gen 10194
mp 9806 9884 10195
intro 10196
dne 10197
intro 10198
mp 9762 1851 1851
intro 10200
intro 10201
mp 9764 1851 10202
intro 10203
dne 10204
mp 9762 10199 10205
intro 10206
mp 9756 1851 1851
intro 10208
intro 10209
mp 9764 1851 10210
intro 10211
dne 10212
mp 9756 10207 10213
intro 10214
mp 9765 1851 1851
intro 10216
intro 10217
mp 9767 1851 10218
intro 10219
dne 10220
mp 9765 10215 10221
intro 10222
mp 317 1851 1851
intro 10224
intro 10225
mp 9767 1851 10226
intro 10227
dne 10228
mp 317 10223 10229
intro 10230
mp 9768 10231 1851
mp 9800 1851 10232
intro 10233
gen 10234
mp 9770 9787 10235
intro 10236
dne 10237
gen 10238
gen 10239
gen 10240
gen 10241
mp 788 9753 10242
intro 10243
= 169 127
imp 10245 89
all 10246
imp 10247 89
imp 771 9937
imp 10248 10249
all 10250
all 10251
imp 10252 89
all 10253
imp 10254 89
imp 352 10255
all 10256
= 25 17
imp 10258 89
all 10259
imp 10260 89
spec 10256 5 1851
spec 92 5 1851
mp 10261 10262 10263
intro 10264
= 169 633
imp 10266 89
all 10267
imp 10268 89
imp 10269 10249
all 10270
all 10271
imp 10272 89
all 10273
imp 10274 89
imp 495 10275
imp 10256 10276
all 10277
= 2 17
imp 10279 89
all 10280
imp 10281 89
imp 251 723
all 10283
all 10284
imp 10285 89
all 10286
imp 10287 89
imp 10282 10288
ind 10256
= 0 259
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
imp 257 10295
imp 10296 89
imp 8719 10297
imp 251 10298
all 10299
all 10300
spec 10286 0 1851
= 169 17
imp 10303 89
all 10304
imp 10305 89
spec 181 5 1851
= 737 0
imp 10308 89
all 10309
imp 10310 89
imp 97 4387
imp 10311 10312
spec 8124 0 8125
spec 10313 5 10314
mp 251 10315 1851
spec 97 5 1851
mp 10282 10316 10317
mp 10306 10307 10318
intro 10319
dne 10320
intro 10321
intro 10322
gen 10323
gen 10324
mp 10301 10302 10325
intro 10326
intro 10327
mp 10289 10290 10328
mp 352 1851 1851
= 169 635
imp 10331 89
all 10332
imp 10333 89
imp 804 607
imp 10334 10335
all 10336
all 10337
imp 10338 89
all 10339
imp 10340 89
imp 8999 89
all 10342
imp 771 89
all 10344
imp 10345 89
= 795 259
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
imp 257 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
all 10356
spec 408 267 1851
spec 10357 127 10358
spec 10346 5 10359
imp 9065 10015
imp 865 10361
all 10362
all 10363
imp 10364 89
all 10365
imp 10366 89
* 633 267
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
imp 10128 10015
imp 755 10383
all 10384
all 10385
imp 10386 89
imp 10382 10387
imp 10388 89
imp 10389 89
all 10390
= 304 267
imp 10392 89
all 10393
imp 10394 89
imp 3263 1919
imp 317 10396
all 10397
* 635 584
s 10399
= 169 10400
imp 10401 89
all 10402
imp 10403 89
* 1 10400
+ 10405 17
= 5 10406
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
imp 10404 10411
imp 10412 89
= 584 797
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
imp 794 10418
imp 10419 89
= 112 797
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
imp 794 10425
imp 10426 89
imp 10420 10427
imp 996 10428
all 10429
all 10430
imp 10431 89
imp 10413 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 3263 10437
imp 10398 10438
imp 10395 10439
= 304 584
imp 10441 89
all 10442
imp 10443 89
imp 352 2667
imp 317 10445
all 10446
= 5 9580
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 9579 10452
imp 10453 89
= 591 9058
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
imp 9056 10459
imp 10460 89
= 112 9058
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
imp 9056 10466
imp 10467 89
imp 10461 10468
imp 583 10469
all 10470
all 10471
imp 10472 89
imp 10454 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 9953 10478
imp 10447 10479
imp 10444 10480
all 10481
= 762 593
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 590 10487
imp 10488 89
imp 10489 607
imp 583 10490
all 10491
all 10492
imp 10493 89
imp 579 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 352 10499
imp 572 10500
imp 565 10501
all 10502
all 10503
spec 623 5 1851
spec 10504 112 10505
spec 10482 17 10506
spec 10440 1 10507
mp 432 10508 1851
= 8 591
imp 10510 89
all 10511
imp 10512 89
imp 10513 1919
imp 317 10514
spec 10515 1 1851
mp 317 10516 1851
= 128 584
imp 10518 89
all 10519
imp 10520 89
= 25 267
imp 10522 89
all 10523
imp 10524 89
imp 2359 108
imp 10525 10526
spec 125 1 1851
spec 124 112 10528
spec 10527 267 10529
mp 436 10530 1851
mp 10521 10531 1851
mp 9953 10517 10532
intro 10533
intro 10534
gen 10535
mp 443 10509 10536
= 2221 127
imp 10538 89
all 10539
imp 10540 89
imp 8111 108
imp 9205 10542
spec 124 584 10528
spec 10543 112 10544
* 633 591
s 10546
= 7 10547
imp 10548 89
all 10549
imp 10550 89
* 1 10547
+ 10552 5
= 762 10553
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
imp 10551 10558
imp 10559 89
= 8 762
imp 10561 89
all 10562
imp 10563 89
imp 10560 10564
= 8 795
imp 10566 89
all 10567
imp 10568 89
imp 804 10569
all 10570
= 8 1234
imp 10572 89
all 10573
imp 10574 89
imp 9568 10575
all 10576
all 10577
spec 628 584 1851
spec 10578 267 10579
spec 10571 17 10580
spec 10565 1 10581
mp 8999 10582 1851
mp 10513 10545 10583
mp 10541 10584 1851
mp 436 10537 10585
imp 9088 10427
imp 4854 10587
all 10588
all 10589
imp 10590 89
all 10591
imp 10592 89
spec 10591 1 1851
= 5 267
imp 10595 89
= 737 591
imp 10597 89
all 10598
imp 10599 89
= 584 9681
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 9680 10605
imp 10606 89
= 127 9681
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 9680 10612
imp 10613 89
imp 10607 10614
imp 10600 10615
= 267 9058
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
imp 9056 10621
imp 10622 89
imp 10461 10623
imp 1165 10624
all 10625
spec 10626 5 1851
spec 10616 1 10627
mp 755 10628 1851
* 371 1234
s 10630
= 7 10631
imp 10632 89
all 10633
imp 10634 89
* 1 10631
+ 10636 5
= 1600 10637
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
imp 10635 10642
imp 10643 89
imp 10644 10607
imp 10600 10645
imp 9112 10461
imp 1165 10647
all 10648
spec 10649 5 1851
spec 10646 1 10650
mp 755 10651 1851
mp 9065 10652 1851
mp 10128 10629 10653
intro 10654
= 25 584
imp 10656 89
all 10657
imp 10658 89
spec 9208 267 9209
spec 5238 267 5239
mp 865 10661 1851
mp 10659 10660 10662
mp 10596 10663 1851
mp 755 10655 10664
mp 10015 1851 10665
intro 10666
* 6 762
s 10668
= 169 10669
imp 10670 89
all 10671
imp 10672 89
* 1 10669
+ 10674 17
= 127 10675
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
imp 10673 10680
imp 10681 89
subst 1509 5 267 1851 3658
* 861 795
s 10684
= 7 10685
imp 10686 89
all 10687
imp 10688 89
* 1 10685
+ 10690 5
= 1234 10691
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
imp 10689 10696
imp 10697 89
* 1281 762
s 10699
= 7 10700
imp 10701 89
all 10702
imp 10703 89
* 1 10700
+ 10705 5
= 127 10706
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 10704 10711
imp 10712 89
= 634 10685
imp 10714 89
all 10715
imp 10716 89
+ 10690 127
= 1234 10718
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
imp 10717 10723
imp 10724 89
* 1281 1234
s 10726
= 1973 10727
imp 10728 89
all 10729
imp 10730 89
* 1 10727
+ 10732 267
= 1600 10733
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
imp 10731 10738
imp 10739 89
= 7 10727
imp 10741 89
all 10742
imp 10743 89
+ 10732 5
= 1600 10745
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
imp 10744 10750
imp 10751 89
imp 10752 3264
imp 10740 10753
* 2752 1600
s 10755
= 169 10756
imp 10757 89
all 10758
imp 10759 89
* 1 10756
+ 10761 17
= 2227 10762
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 10760 10767
imp 10768 89
= 7 10756
imp 10770 89
all 10771
imp 10772 89
+ 10761 5
= 2227 10774
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 10773 10779
imp 10780 89
imp 10781 104
imp 10769 10782
all 10783
* 371 2227
s 10785
= 169 10786
imp 10787 89
all 10788
imp 10789 89
* 1 10786
+ 10791 17
= 2452 10792
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 10790 10797
imp 10798 89
= 7 10786
imp 10800 89
all 10801
imp 10802 89
+ 10791 5
= 2452 10804
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 10803 10809
imp 10810 89
imp 10811 104
imp 10799 10812
all 10813
all 10814
= 2556 534
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
imp 532 10820
imp 10821 89
= 2556 689
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
imp 688 10827
imp 10828 89
imp 10829 104
imp 10822 10830
all 10831
all 10832
all 10833
spec 702 795 1851
spec 10834 762 10835
spec 10815 267 10836
spec 10784 112 10837
spec 10754 1 10838
mp 10725 10839 1851
mp 10698 10840 1851
subst 10713 112 1 10841 1851
intro 10842
* 6 1234
s 10844
= 169 10845
imp 10846 89
all 10847
imp 10848 89
* 1 10845
+ 10850 17
= 1600 10851
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 10849 10856
imp 10857 89
refl 267
law 10859
subst 2668 267 5 10683 10860
subst 10858 5 267 10861 1851
mp 10698 10843 10862
subst 10682 267 5 10683 10863
mp 10015 1851 10864
intro 10865
mp 10596 10667 10866
intro 10867
dne 10868
intro 10869
intro 10870
gen 10871
gen 10872
mp 10364 10594 10873
intro 10874
intro 10875
mp 10386 1851 1851
intro 10877
intro 10878
mp 10388 1851 10879
intro 10880
dne 10881
mp 10386 10876 10882
intro 10883
mp 10382 1851 1851
intro 10885
intro 10886
mp 10388 1851 10887
intro 10888
dne 10889
mp 10382 10884 10890
intro 10891
mp 10389 10892 1851
mp 10593 1851 10893
intro 10894
gen 10895
mp 10391 10586 10896
intro 10897
dne 10898
mp 10367 1851 10899
intro 10900
gen 10901
mp 10343 10360 10902
intro 10903
dne 10904
mp 10341 1851 10905
intro 10906
gen 10907
mp 10254 10330 10908
intro 10909
dne 10910
intro 10911
= 25 168
imp 10913 89
all 10914
imp 10915 89
imp 186 108
imp 10916 10917
spec 124 193 10528
spec 10918 17 10919
spec 102 1 1851
mp 102 10920 10921
mp 495 10922 1851
mp 352 10912 10923
intro 10924
intro 10925
gen 10926
mp 10278 10329 10927
mp 10257 10265 10928
intro 10929
intro 10930
intro 10931
gen 10932
gen 10933
gen 10934
gen 10935
mp 736 10244 10936
intro 10937
+ 542 5
= 10939 267
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 688 10944
imp 10945 89
+ 542 17
= 10947 267
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
imp 532 10952
imp 10953 89
= 737 10369
imp 10955 89
all 10956
imp 10957 89
* 10369 1
+ 10959 112
= 10960 584
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
imp 10958 10965
imp 10966 89
= 7 10369
imp 10968 89
all 10969
imp 10970 89
+ 10959 5
= 10972 584
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
imp 10971 10977
imp 10978 89
imp 10979 4674
imp 10967 10980
* 10400 1
+ 10982 17
= 10983 591
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
imp 10404 10988
imp 10989 89
= 7 10400
imp 10991 89
all 10992
imp 10993 89
+ 10982 5
= 10995 591
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
imp 10994 11000
imp 11001 89
imp 11002 104
imp 10990 11003
all 11004
= 659 762
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 658 11010
imp 11011 89
= 377 762
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
imp 375 11017
imp 11018 89
imp 11019 104
imp 11012 11020
all 11021
all 11022
spec 678 127 1851
spec 11023 252 11024
spec 11005 5 11025
spec 10981 1 11026
+ 10374 5
= 584 11028
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
imp 10971 11033
imp 11034 89
imp 11035 10979
* 586 1
+ 11037 5
= 11038 591
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 590 11043
imp 11044 89
imp 600 11045
all 11046
= 762 259
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
imp 257 11052
imp 11053 89
= 391 762
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 257 11059
imp 11060 89
imp 11054 11061
all 11062
all 11063
spec 683 127 1851
spec 11064 112 11065
spec 11047 17 11066
spec 11036 5 11067
mp 541 11068 1851
mp 10954 11027 11069
spec 11036 1 11067
mp 696 11071 1851
mp 10946 11070 11072
intro 11073
intro 11074
gen 11075
gen 11076
gen 11077
gen 11078
gen 11079
mp 703 10938 11080
intro 11081
mp 257 1851 1851
intro 11083
intro 11084
mp 265 1851 11085
intro 11086
dne 11087
mp 257 1851 11088
mp 263 1851 1851
intro 11090
intro 11091
mp 265 1851 11092
intro 11093
dne 11094
spec 10949 1 1851
* 500 5
+ 11097 17
= 11098 1
refl 127
law 11100
subst 1920 127 259 1851 11101
= 11098 42
= 542 533
spec 66 253 1851
spec 11104 1 11105
refl 391
law 11107
subst 11103 390 258 11106 11108
subst 11099 259 127 11102 11109
mp 392 11096 11110
intro 11111
mp 10951 1851 11112
intro 11113
gen 11114
mp 262 11095 11115
intro 11116
dne 11117
mp 395 11089 11118
intro 11119
intro 11120
gen 11121
gen 11122
gen 11123
gen 11124
mp 684 11082 11125
intro 11126
imp 645 89
all 11128
+ 640 17
= 641 11130
= 5518 7317
imp 11132 2835
= 7296 13
imp 11134 2920
all 11135
spec 46 112 1851
spec 11136 17 11137
spec 11133 640 11138
+ 7920 127
= 11140 1
= 584 1
* 635 1
+ 11143 112
+ 7920 112
= 11144 11145
imp 352 4674
imp 121 11147
spec 214 5 1851
spec 11148 1 11149
= 737 635
imp 11151 89
all 11152
imp 11153 89
= 634 861
imp 11155 89
all 11156
imp 11157 89
+ 1016 112
= 11159 584
+ 11143 127
= 11161 584
imp 11162 204
imp 11160 11163
imp 11158 11164
= 1973 1281
imp 11166 89
all 11167
imp 11168 89
+ 1169 127
= 11170 591
* 861 1
+ 11172 267
= 11173 591
imp 11174 204
imp 11171 11175
imp 11169 11176
all 11177
= 5569 2752
imp 11179 89
all 11180
imp 11181 89
+ 1282 267
= 11183 762
* 1281 1
+ 11185 17
= 11186 762
imp 11187 204
imp 11184 11188
imp 11182 11189
all 11190
all 11191
= 634 2848
imp 11193 89
all 11194
imp 11195 89
+ 2753 112
= 11197 795
* 2752 1
+ 11199 17
= 11200 795
imp 11201 204
imp 11198 11202
imp 11196 11203
all 11204
all 11205
all 11206
= 641 1234
= 644 1234
imp 11209 204
imp 11208 11210
imp 639 11211
all 11212
all 11213
all 11214
all 11215
spec 653 267 1851
spec 11216 127 11217
spec 11207 17 11218
spec 11192 112 11219
spec 11178 1 11220
spec 11165 5 11221
mp 11154 11222 1851
mp 645 11223 1851
mp 642 11224 1851
mp 108 11150 11225
= 1973 861
imp 11227 89
all 11228
imp 11229 89
= 11140 584
= 11144 584
imp 11232 352
imp 11231 11233
imp 11230 11234
= 5569 1281
imp 11236 89
all 11237
imp 11238 89
+ 1169 267
= 11240 591
+ 11172 127
= 11242 591
imp 11243 204
imp 11241 11244
imp 11239 11245
all 11246
= 5583 2752
imp 11248 89
all 11249
imp 11250 89
+ 1282 584
= 11252 762
imp 11253 11188
imp 11251 11254
all 11255
all 11256
spec 11207 112 11218
spec 11257 17 11258
spec 11247 5 11259
spec 11235 1 11260
mp 639 11261 1851
mp 642 11262 1851
mp 645 11263 1851
mp 204 11226 11264
subst 1509 5 1 11265 3658
subst 1844 1 5 11266 2075
refl 11130
law 11268
subst 11146 5 1 11267 11269
= 1 11159
refl 644
law 11272
subst 11271 644 267 1851 11273
subst 11142 644 11130 11270 11274
subst 11141 267 11130 11275 1851
mp 11131 11139 11276
mp 2719 1851 11277
intro 11278
gen 11279
mp 11129 1851 11280
intro 11281
dne 11282
mp 37 1851 11283
intro 11284
gen 11285
mp 662 1851 11286
intro 11287
dne 11288
intro 11289
mp 670 1851 1851
intro 11291
intro 11292
mp 672 1851 11293
intro 11294
dne 11295
mp 670 11290 11296
intro 11297
mp 375 1851 1851
intro 11299
intro 11300
mp 672 1851 11301
intro 11302
dne 11303
mp 375 11298 11304
intro 11305
mp 673 11306 1851
intro 11307
mp 663 1851 1851
intro 11309
intro 11310
mp 665 1851 11311
intro 11312
dne 11313
mp 663 11308 11314
intro 11315
mp 658 1851 1851
intro 11317
intro 11318
mp 665 1851 11319
intro 11320
dne 11321
mp 658 11316 11322
intro 11323
mp 666 11324 1851
intro 11325
intro 11326
gen 11327
gen 11328
gen 11329
gen 11330
mp 679 11127 11331
intro 11332
s 11140
+ 11334 1
= 11335 11140
imp 11336 89
all 11337
imp 11338 89
spec 181 641 1851
+ 11159 1
= 11341 11140
imp 11342 89
all 11343
imp 11344 89
= 11335 11159
imp 11346 89
all 11347
imp 11348 89
+ 8282 267
s 11350
+ 11351 1
+ 5574 127
= 11352 11353
imp 11354 89
all 11355
imp 11356 89
+ 11353 1
= 11358 5
imp 11359 89
all 11360
imp 11361 89
= 11352 5
imp 11363 89
all 11364
imp 11365 89
imp 11362 11366
imp 11357 11367
* 1281 127
+ 11369 584
s 11370
+ 11371 1
= 11372 17
imp 11373 89
all 11374
imp 11375 89
= 11372 5
imp 11377 89
all 11378
imp 11379 89
imp 108 11380
imp 11376 11381
all 11382
s 641
spec 125 11384 1851
spec 11383 644 11385
spec 11368 641 11386
+ 7920 635
+ 11388 1
= 11389 11159
imp 11390 89
all 11391
imp 11392 89
= 11335 11388
imp 11394 89
all 11395
imp 11396 89
+ 8282 861
= 11352 11398
imp 11399 89
all 11400
imp 11401 89
+ 11398 1
= 11403 5
imp 11404 89
all 11405
imp 11406 89
imp 11407 11366
imp 11402 11408
+ 640 633
spec 11383 11410 11385
spec 11409 644 11411
+ 7920 633
+ 11413 1
= 11414 11388
imp 11415 89
all 11416
imp 11417 89
= 11335 11413
imp 11419 89
all 11420
imp 11421 89
+ 8282 635
= 11352 11423
imp 11424 89
all 11425
imp 11426 89
+ 11423 1
= 11428 5
imp 11429 89
all 11430
imp 11431 89
imp 11432 11366
imp 11427 11433
+ 640 371
spec 11383 11435 11385
spec 11434 11410 11436
= 11384 11435
= 11334 1
imp 11439 11366
spec 110 11384 1851
spec 11440 11435 11441
= 1 11413
addS 640 112
law 11444
refl 11435
law 11446
subst 11443 11435 11384 11445 11447
mp 11438 11442 11448
mp 11422 11437 11449
+ 7920 1
= 11451 7920
imp 11452 89
all 11453
imp 11454 89
+ 8282 1
= 11456 8282
imp 11457 89
all 11458
imp 11459 89
= 1973 5
imp 11461 89
all 11462
imp 11463 89
+ 8282 5
= 11428 11465
imp 11466 89
all 11467
imp 11468 89
imp 11464 11469
imp 11460 11470
+ 11369 1
= 11472 11369
imp 11473 89
all 11474
imp 11475 89
+ 11369 17
+ 11477 1
+ 11369 5
= 11478 11479
imp 11480 89
all 11481
imp 11482 89
imp 108 11483
imp 11476 11484
all 11485
+ 9381 1
= 11487 112
imp 11488 89
all 11489
imp 11490 89
+ 9381 17
+ 11492 1
= 11493 135
imp 11494 89
all 11495
imp 11496 89
imp 108 11497
imp 11491 11498
all 11499
all 11500
spec 144 640 1851
spec 11501 640 11502
spec 11486 371 11503
spec 11471 633 11504
spec 92 640 1851
mp 11455 11505 11506
mp 639 11507 1851
mp 11418 11450 11508
mp 11397 11412 11509
+ 1016 1
= 11511 11159
imp 11512 89
all 11513
imp 11514 89
= 11389 1016
imp 11516 89
all 11517
imp 11518 89
= 11403 5574
imp 11520 89
all 11521
imp 11522 89
= 5575 5
imp 11524 89
all 11525
imp 11526 89
imp 11527 11407
imp 11523 11528
+ 11369 1281
+ 11530 1
= 11531 17
imp 11532 89
all 11533
imp 11534 89
= 11531 5
imp 11536 89
all 11537
imp 11538 89
imp 108 11539
imp 11535 11540
all 11541
spec 125 11410 1851
spec 11542 643 11543
spec 11529 644 11544
* 635 168
+ 11546 1
= 11547 1016
imp 11548 89
all 11549
imp 11550 89
= 11389 11546
imp 11552 89
all 11553
imp 11554 89
* 861 371
= 11403 11556
imp 11557 89
all 11558
imp 11559 89
+ 11556 1
= 11561 5
imp 11562 89
all 11563
imp 11564 89
imp 11565 11407
imp 11560 11566
* 633 6
spec 11542 11568 11543
spec 11567 643 11569
= 11410 11568
= 11388 1
imp 11572 11407
spec 110 11410 1851
spec 11573 11568 11574
= 1 11546
mulS 633 5
law 11577
refl 11568
law 11579
subst 11576 11568 11410 11578 11580
mp 11571 11575 11581
mp 11555 11570 11582
= 11561 1169
imp 11584 89
all 11585
imp 11586 89
imp 4387 11587
imp 8281 11588
= 5583 1281
imp 11590 89
all 11591
imp 11592 89
= 5589 1282
imp 11594 89
all 11595
imp 11596 89
imp 108 11597
imp 11593 11598
all 11599
= 9280 112
imp 11601 89
all 11602
imp 11603 89
* 2752 17
+ 11605 1
= 11606 148
imp 11607 89
all 11608
imp 11609 89
imp 108 11610
imp 11604 11611
all 11612
all 11613
spec 157 633 1851
spec 11614 633 11615
spec 11600 6 11616
spec 11589 1 11617
mp 8277 11618 8315
mp 186 11619 1851
mp 11551 11583 11620
mp 11519 11545 11621
= 644 644
spec 11513 17 1851
mp 11623 11624 11273
intro 11625
mp 11515 11622 11626
mp 11393 11510 11627
mp 11349 11387 11628
= 644 641
= 11159 1
imp 11631 11362
spec 110 644 1851
spec 11632 641 11633
= 1 11140
refl 641
law 11636
subst 11635 641 267 1851 11637
subst 11631 267 641 11638 1851
mp 11630 11634 11639
mp 11345 11629 11640
mp 11339 11340 11641
intro 11642
imp 204 89
spec 631 1 1851
spec 630 5 11645
mp 11644 11646 1851
mp 186 11643 11647
intro 11648
dne 11649
intro 11650
intro 11651
intro 11652
gen 11653
gen 11654
gen 11655
gen 11656
gen 11657
gen 11658
mp 654 11333 11659
intro 11660
imp 1844 89
spec 210 1 1851
spec 209 5 11663
imp 360 352
spec 206 5 1851
spec 11665 1 11666
mp 200 11667 1851
mp 204 11664 11668
imp 4674 121
spec 110 5 1851
spec 11670 1 11671
subst 1844 1 5 1851 2075
mp 104 11672 11673
mp 108 1851 11674
intro 11675
mp 11662 11669 11676
intro 11677
gen 11678
gen 11679
mp 632 11661 11680
intro 11681
+ 5 258
= 11683 127
spec 10523 258 1851
* 5 500
+ 17 11686
= 11687 1
= 25 42
spec 15 5 1851
spec 11689 258 11690
subst 11688 259 127 11102 11691
mp 11684 11685 11692
intro 11693
mp 10525 1851 11694
intro 11695
gen 11696
mp 262 11095 11697
intro 11698
dne 11699
intro 11700
gen 11701
gen 11702
gen 11703
gen 11704
mp 629 11682 11705
intro 11706
* 6 267
s 11708
* 11709 1
* 10369 17
s 11711
= 11710 11712
imp 11713 89
all 11714
imp 11715 89
imp 5226 11716
all 11717
imp 11718 89
all 11719
imp 204 440
imp 317 11721
all 11722
* 6 584
s 11724
* 11725 1
* 8986 17
s 11727
= 11726 11728
imp 11729 89
all 11730
imp 11731 89
imp 495 11732
all 11733
imp 11734 89
all 11735
imp 11736 89
imp 11723 11737
imp 432 11738
spec 514 17 1851
spec 11739 5 11740
mp 565 11741 1851
mp 572 11742 1851
+ 10374 112
= 5 11744
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
imp 10958 11749
imp 11750 89
imp 771 10015
imp 755 11752
all 11753
all 11754
imp 11755 89
imp 11751 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
s 11097
* 499 267
+ 11763 17
* 11762 11764
+ 267 11765
= 11766 534
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 532 11771
imp 11772 89
* 10400 112
s 11774
* 10399 591
+ 11776 127
* 11775 11777
+ 591 11778
= 11779 593
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 590 11784
imp 11785 89
imp 600 11786
imp 583 11787
all 11788
all 11789
imp 11790 89
imp 11773 11791
imp 11792 89
s 390
* 252 127
+ 11795 5
* 11794 11796
+ 127 11797
spec 11759 11798 1851
= 25 499
imp 11800 89
all 11801
imp 11802 89
imp 121 5237
spec 175 5 1851
spec 11804 252 11805
= 128 499
imp 11807 89
all 11808
imp 11809 89
imp 2359 121
imp 3477 11811
imp 108 707
imp 1314 11813
all 11814
spec 125 5 1851
spec 11815 112 11816
spec 11812 252 11817
mp 3259 11818 1851
+ 8884 1
= 11820 499
imp 11821 89
all 11822
imp 11823 89
= 128 8884
imp 11825 89
all 11826
imp 11827 89
* 51 267
= 1329 11829
imp 11830 89
all 11831
imp 11832 89
+ 11829 1
= 11834 5
imp 11835 89
all 11836
imp 11837 89
imp 11838 2359
imp 11833 11839
imp 108 9813
imp 3305 11841
all 11842
spec 125 112 1851
spec 11843 4609 11844
spec 11840 252 11845
= 112 4609
imp 3264 2359
spec 110 112 1851
spec 11848 4609 11849
= 1 8884
spec 56 112 1851
refl 4609
law 11853
subst 11851 4609 112 11852 11854
mp 11847 11850 11855
mp 11828 11846 11856
= 128 127
imp 11858 89
all 11859
imp 11860 89
= 304 371
imp 11862 89
all 11863
imp 11864 89
= 304 633
imp 11866 89
all 11867
imp 11868 89
= 11834 640
imp 11870 89
all 11871
imp 11872 89
imp 2359 11873
imp 11869 11874
= 304 635
imp 11876 89
all 11877
imp 11878 89
+ 4531 1
= 11880 1016
imp 11881 89
all 11882
imp 11883 89
imp 108 11884
imp 11879 11885
all 11886
= 11880 148
imp 11888 89
all 11889
imp 11890 89
imp 108 11891
imp 565 11892
all 11893
all 11894
spec 157 51 1851
spec 11895 168 11896
spec 11887 112 11897
spec 11875 112 11898
spec 308 17 1851
mp 11865 11899 11900
spec 92 112 1851
mp 11861 11901 11902
mp 11824 11857 11903
mp 11810 11819 11904
mp 11803 11806 11905
mp 532 1851 11906
* 1 11796
+ 11908 127
* 11909 253
+ 11910 5
= 11798 11911
spec 11768 11909 1851
s 542
* 11914 11764
+ 267 11915
* 1 11764
+ 11917 267
* 11918 500
+ 11919 17
= 11916 11920
s 10959
* 10368 584
+ 11923 5
* 11922 11924
+ 584 11925
* 1 11924
+ 11927 584
* 11928 10369
+ 11929 5
= 11926 11930
all 11931
s 10982
* 10399 17
+ 11934 5
* 11933 11935
+ 17 11936
* 1 11935
+ 11938 17
* 11939 10400
+ 11940 5
= 11937 11941
all 11942
all 11943
spec 527 252 1851
spec 11944 127 11945
spec 11932 5 11946
spec 11921 1 11947
mp 11912 11913 11948
intro 11949
mp 11770 11907 11950
intro 11951
mp 11773 1851 11952
= 11037 11778
imp 11954 89
all 11955
imp 11956 89
* 9543 1
= 11958 5
imp 11959 89
all 11960
imp 11961 89
+ 762 5
= 11963 9580
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 9579 11968
imp 11969 89
imp 11962 11970
imp 9587 11971
+ 11923 112
* 11712 11973
= 169 9589
imp 11975 89
all 11976
imp 11977 89
+ 9594 17
= 795 11979
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
imp 11978 11984
imp 11985 89
* 9589 1
= 11987 5
imp 11988 89
all 11989
imp 11990 89
+ 795 5
= 11992 11979
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
imp 11978 11997
imp 11998 89
imp 11991 11999
imp 11986 12000
all 12001
= 169 10136
imp 12003 89
all 12004
imp 12005 89
+ 10141 17
= 1234 12007
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
imp 12006 12012
imp 12013 89
* 10136 1
= 12015 5
imp 12016 89
all 12017
imp 12018 89
+ 1234 5
= 12020 12007
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
imp 12006 12025
imp 12026 89
imp 12019 12027
imp 12014 12028
all 12029
all 12030
= 1600 534
imp 12032 89
all 12033
imp 12034 89
imp 12035 89
imp 532 12036
imp 12037 89
+ 1600 5
= 12039 534
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
imp 532 12044
imp 12045 89
imp 546 12046
imp 12038 12047
all 12048
all 12049
all 12050
spec 560 584 1851
spec 12051 267 12052
spec 12031 5 12053
spec 12002 1 12054
spec 11972 11974 12055
mp 600 12056 1851
= 11037 11775
imp 12058 89
all 12059
imp 12060 89
* 861 591
s 12062
* 12063 127
s 12064
= 11958 12065
imp 12066 89
all 12067
imp 12068 89
* 12065 5
= 11958 12070
imp 12071 89
all 12072
imp 12073 89
imp 12069 12074
= 11987 17
imp 12076 89
all 12077
imp 12078 89
= 11987 69
imp 12080 89
all 12081
imp 12082 89
imp 12079 12083
all 12084
spec 337 11709 1851
spec 12085 11712 12086
spec 12075 11973 12087
= 7 584
imp 12089 89
all 12090
imp 12091 89
* 6 591
s 12093
* 12094 1
= 12095 12065
imp 12096 89
all 12097
imp 12098 89
imp 12092 12099
spec 12100 5 1851
mp 583 12101 1851
mp 12061 12088 12102
mp 11957 12057 12103
intro 12104
intro 12105
gen 12106
gen 12107
mp 11790 11953 12108
intro 12109
mp 11793 11799 12110
intro 12111
mp 11761 1851 12112
intro 12113
gen 12114
mp 11720 11743 12115
intro 12116
dne 12117
intro 12118
intro 12119
intro 12120
gen 12121
gen 12122
gen 12123
gen 12124
mp 624 11707 12125
intro 12126
mp 532 1851 1851
intro 12128
intro 12129
mp 540 1851 12130
intro 12131
dne 12132
mp 532 1851 12133
mp 538 1851 1851
intro 12135
intro 12136
mp 540 1851 12137
intro 12138
dne 12139
+ 584 17
= 12141 11744
imp 12142 89
all 12143
imp 12144 89
= 10959 17
imp 12146 89
all 12147
+ 591 112
+ 10405 127
= 12149 12150
imp 12151 89
all 12152
imp 12153 89
* 8 10369
+ 12155 112
= 12141 12156
spec 12152 8 1851
* 18 10400
+ 12159 127
= 7317 12160
* 5 10369
+ 12162 112
= 1 591
refl 584
law 12165
subst 12164 584 12163 1851 12166
* 17 10400
+ 12168 127
+ 12169 1
= 12170 12160
* 10400 5
= 1 12172
refl 10959
law 12174
subst 12173 10959 17 1851 12175
subst 1749 17 10959 12176 7806
+ 12169 12172
= 12178 1
* 1 6410
* 5 6410
+ 268 112
+ 12181 12182
+ 5 12183
+ 6402 12184
+ 12180 12185
+ 1 12186
= 1 12160
= 12160 1
+ 12181 268
+ 5 12190
+ 6402 12191
+ 12180 12192
+ 1 12193
+ 12194 112
* 267 584
* 5 12196
* 17 12196
+ 12198 7797
+ 17 12199
+ 922 12200
+ 12197 12201
+ 5 12202
+ 12203 127
= 12204 1
+ 12193 112
+ 1 12206
+ 12202 127
+ 5 12208
= 12209 8
= 12208 1
+ 12192 112
+ 12180 12212
+ 12201 127
+ 12197 12214
+ 12197 1
= 12215 12216
= 12214 1
+ 12191 112
+ 6402 12219
+ 12200 127
+ 922 12221
+ 922 1
= 12222 12223
= 12221 1
+ 12190 112
+ 5 12226
+ 12199 127
+ 17 12228
= 12229 25
+ 12199 1
+ 7797 1
+ 12198 12232
= 12231 12233
* 584 591
* 112 12235
+ 12236 5
+ 12237 1
+ 12236 8
= 12238 12239
all 12240
spec 23 12181 1851
spec 12241 268 12242
spec 12234 112 12243
refl 12227
law 12245
subst 12230 12226 12183 12244 12246
+ 12200 1
+ 17 12231
= 12248 12249
+ 112 8
= 159 12251
all 12252
spec 23 5 1851
spec 12253 12190 12254
spec 12250 112 12255
subst 12225 12227 12184 12247 12256
refl 12220
law 12258
subst 12224 12219 12184 12257 12259
+ 12201 1
+ 922 12248
= 12261 12262
+ 5860 5
+ 12264 1
+ 5860 8
= 12265 12266
all 12267
spec 23 6402 1851
spec 12268 12191 12269
spec 12263 112 12270
subst 12218 12220 12185 12260 12271
refl 12213
law 12273
subst 12217 12212 12185 12272 12274
+ 12202 1
+ 12197 12261
= 12276 12277
* 17 12235
+ 12279 5
+ 12280 1
+ 12279 8
= 12281 12282
all 12283
spec 23 12180 1851
spec 12284 12192 12285
spec 12278 112 12286
subst 12211 12213 12186 12275 12287
refl 12207
law 12289
subst 12210 12206 12186 12288 12290
+ 12203 1
+ 5 12276
= 12292 12293
spec 23 1 1851
spec 22 12193 12295
spec 12294 112 12296
subst 12205 12207 12187 12291 12297
= 12160 5518
= 12159 1
+ 6410 267
+ 51 12301
* 13 12302
+ 5 17
+ 12196 584
+ 51 12305
* 12304 12306
= 12307 1
+ 12180 6402
+ 1 12309
+ 12310 12191
+ 12197 922
+ 5 12312
+ 12313 12200
= 12314 1
+ 12309 12191
+ 1 12316
+ 12312 12200
+ 5 12318
= 12319 8
+ 12312 1
+ 12197 12223
= 12321 12322
spec 12284 6402 12285
spec 12323 12191 12324
refl 12317
law 12326
subst 12320 12316 12193 12325 12327
+ 12313 1
+ 5 12321
= 12329 12330
spec 22 12309 12295
spec 12331 12191 12332
subst 12315 12317 12194 12328 12333
* 1 12302
* 5 12302
+ 12335 12336
* 5 12306
* 17 12306
+ 12338 12339
= 12340 1
+ 12310 12336
+ 12313 12339
= 12343 12329
= 12339 1
* 5 51
* 5 12301
+ 12346 12347
* 17 51
* 17 12305
+ 12349 12350
= 12351 1
+ 5 12347
+ 17 12350
= 12354 25
+ 12196 1
* 17 12356
+ 12198 70
= 12357 12358
* 112 8
+ 148 326
= 12360 12361
all 12362
spec 74 5 1851
spec 12363 6410 12364
spec 12359 267 12365
refl 12353
law 12367
subst 12355 12347 12190 12366 12368
+ 1 12350
= 12351 12370
refl 12348
law 12372
subst 12371 12346 5 7027 12373
subst 12352 12353 12191 12369 12374
* 17 304
+ 12349 70
= 12376 12377
spec 12363 51 12364
spec 12378 12301 12379
subst 12345 12348 12191 12375 12380
refl 12342
law 12382
subst 12344 12336 12191 12381 12383
+ 1 12339
= 12340 12385
= 12338 1
* 1 12301
+ 52 12388
* 5 12305
+ 12346 12390
= 12391 1
+ 1 12388
+ 5 12390
= 12394 8
* 5 12356
+ 12197 59
= 12396 12397
spec 74 1 1851
spec 73 6410 12399
spec 12398 267 12400
refl 12393
law 12402
subst 12395 12388 12309 12401 12403
+ 1 12390
= 12391 12405
spec 53 1 1851
refl 12389
law 12408
subst 12406 52 1 12407 12409
subst 12392 12393 12310 12404 12410
* 5 304
+ 12346 59
= 12412 12413
spec 73 51 12399
spec 12414 12301 12415
subst 12387 12389 12310 12411 12416
refl 12337
law 12418
subst 12386 12335 12310 12417 12419
subst 12341 12342 12311 12384 12420
* 12304 1
+ 59 70
= 12422 12423
spec 80 1 1851
spec 79 5 12425
spec 12424 12302 12426
subst 12308 12337 12311 12421 12427
subst 12308 12311 12194 12334 12428
* 13 10369
* 12304 10400
= 12431 12422
= 10400 1
+ 12301 51
+ 12305 51
= 12435 1
+ 51 267
+ 6410 12437
+ 12196 304
+ 51 12356
= 12439 12440
+ 12235 8
+ 12235 1
+ 5 12443
= 12442 12444
all 12445
spec 34 6410 1851
spec 12446 51 12447
spec 12441 267 12448
+ 6410 7356
+ 584 51
+ 12196 12451
= 12452 12356
+ 1 584
= 1592 12454
spec 15 267 1851
spec 12455 51 12456
refl 12450
law 12458
subst 12453 7356 12437 12457 12459
+ 12305 1
+ 12196 1592
= 12461 12462
+ 12235 5
+ 12464 1
= 12465 12442
all 12466
spec 23 6410 1851
spec 12467 267 12468
spec 12463 51 12469
subst 12436 12450 12438 12460 12470
subst 12436 12438 12302 12449 12471
s 12301
= 1 12435
+ 12301 0
s 12475
+ 12305 0
s 12477
= 12478 193
add0 12301
law 12480
refl 12476
law 12482
subst 12479 12475 12301 12481 12483
addS 12301 0
law 12485
subst 12436 12476 12473 12484 12486
refl 12434
law 12488
subst 12474 12434 12473 12487 12489
= 10400 193
= 10399 1
* 5484 267
* 12437 584
= 12494 1
+ 267 6410
spec 12455 6410 12456
+ 11829 6410
* 51 584
+ 12499 12196
+ 1 12196
= 12500 12501
spec 56 267 1851
refl 12498
law 12504
subst 12502 11829 267 12503 12505
* 12437 1
+ 55 1268
= 12507 12508
spec 5510 127 5511
spec 12509 267 12510
subst 12495 12498 12496 12506 12511
subst 12495 12496 12301 12497 12512
= 10399 4889
= 635 1
= 1 7356
= 7356 1
= 6952 193
add0 127
law 12519
refl 5528
law 12521
subst 12518 5527 127 12520 12522
addS 127 0
law 12524
subst 12517 5528 633 12523 12525
refl 5522
law 12527
subst 12516 5522 633 12526 12528
subst 12515 5522 5484 7359 12529
refl 10368
law 12531
subst 12514 633 5484 12530 12532
subst 12492 12493 12301 12513 12533
refl 10369
law 12535
subst 12491 10368 12301 12534 12536
subst 12433 12473 12434 12490 12537
subst 12433 12434 12302 12472 12538
refl 12430
law 12540
subst 12432 10369 12302 12539 12541
= 12159 10405
spec 11689 1 11690
refl 12155
law 12545
subst 12543 8 13 12544 12546
subst 12300 12430 12303 12542 12547
subst 12300 12303 12194 12429 12548
refl 12156
law 12550
subst 12299 12155 12194 12549 12551
subst 12189 12195 12187 12298 12552
subst 12188 12156 12187 12553 12551
+ 12184 12310
+ 7797 127
+ 12198 12556
+ 17 12557
+ 12558 12313
= 12559 1
+ 6402 12183
+ 12180 12561
+ 1 12562
+ 5 12563
+ 922 12557
+ 12197 12565
+ 5 12566
+ 17 12567
= 12568 1
+ 5 12562
+ 1 12570
+ 17 12566
+ 5 12572
= 12573 8
= 12572 1
+ 5 12561
+ 12180 12576
+ 17 12565
+ 12197 12578
= 12579 12216
+ 17 12223
+ 922 25
= 12581 12582
+ 5 113
= 12251 12584
all 12585
spec 34 5 1851
spec 12586 6402 12587
spec 12583 12183 12588
refl 12577
law 12590
subst 12580 12576 12185 12589 12591
+ 17 12216
+ 12197 25
= 12593 12594
spec 12586 12180 12587
spec 12595 12561 12596
subst 12575 12577 12186 12592 12597
refl 12571
law 12599
subst 12574 12570 12186 12598 12600
spec 12586 1 12587
spec 32 12562 12602
subst 12569 12571 12187 12601 12603
+ 12183 12310
+ 5 12605
+ 12557 12313
+ 17 12607
= 12608 25
= 12607 1
+ 6402 12182
+ 12180 12611
+ 1 12612
+ 12181 12613
+ 922 12556
+ 12197 12615
+ 5 12616
+ 12198 12617
= 12618 1
+ 12181 12612
+ 1 12620
+ 12198 12616
+ 5 12622
= 12623 8
= 12622 1
+ 12181 12611
+ 12180 12626
+ 12198 12615
+ 12197 12628
= 12629 12216
+ 12198 12223
+ 12198 1
+ 922 12632
= 12631 12633
+ 12236 1
+ 5 12635
= 12239 12636
all 12637
spec 34 12181 1851
spec 12638 6402 12639
spec 12634 12182 12640
refl 12627
law 12642
subst 12630 12626 12561 12641 12643
+ 12198 12216
+ 12197 12632
= 12645 12646
spec 12638 12180 12639
spec 12647 12611 12648
subst 12625 12627 12562 12644 12649
refl 12621
law 12651
subst 12624 12620 12562 12650 12652
+ 12198 8
+ 5 12632
= 12654 12655
spec 12638 1 12639
spec 12656 12612 12657
subst 12619 12621 12563 12653 12658
+ 12182 12310
+ 12181 12660
+ 12556 12313
+ 12198 12662
= 12663 12632
= 12662 1
+ 6402 112
+ 12180 12666
+ 1 12667
+ 268 12668
+ 922 127
+ 12197 12670
+ 5 12671
+ 7797 12672
= 12673 1
+ 268 12667
+ 1 12675
+ 7797 12671
+ 5 12677
= 12678 8
= 12677 1
+ 268 12666
+ 12180 12681
+ 7797 12670
+ 12197 12683
= 12684 12216
+ 7797 12223
+ 922 12232
= 12686 12687
+ 8606 8
+ 8606 1
+ 5 12690
= 12689 12691
all 12692
spec 34 268 1851
spec 12693 6402 12694
spec 12688 112 12695
refl 12682
law 12697
subst 12685 12681 12611 12696 12698
+ 7797 12216
+ 12197 12232
= 12700 12701
spec 12693 12180 12694
spec 12702 12666 12703
subst 12680 12682 12612 12699 12704
refl 12676
law 12706
subst 12679 12675 12612 12705 12707
+ 7797 8
+ 5 12232
= 12709 12710
spec 12693 1 12694
spec 12711 12667 12712
subst 12674 12676 12613 12708 12713
+ 112 12310
+ 268 12715
+ 127 12313
+ 7797 12717
= 12718 12232
= 12717 1
+ 112 12309
+ 1 12721
+ 127 12312
+ 5 12723
= 12724 8
= 12723 1
+ 112 6402
+ 12180 12727
+ 127 922
+ 12197 12729
= 12730 12216
spec 5519 6402 5520
refl 12728
law 12733
subst 12731 12727 12666 12732 12734
+ 127 12216
+ 12197 128
= 12736 12737
+ 267 8
+ 5 1329
= 12739 12740
all 12741
spec 34 112 1851
spec 12742 12180 12743
spec 12738 6402 12744
subst 12726 12728 12667 12735 12745
refl 12722
law 12747
subst 12725 12721 12667 12746 12748
spec 12742 1 12743
spec 7350 12309 12750
subst 12720 12722 12668 12749 12751
refl 12716
law 12753
subst 12719 12715 12668 12752 12754
+ 12556 1
+ 7797 128
= 12756 12757
+ 8606 5
+ 12759 1
= 12760 12689
all 12761
spec 23 268 1851
spec 12762 112 12763
spec 12758 12310 12764
subst 12665 12716 12669 12755 12765
subst 12665 12669 12613 12714 12766
refl 12661
law 12768
subst 12664 12660 12613 12767 12769
+ 12557 1
+ 12198 12756
= 12771 12772
spec 12241 12182 12242
spec 12773 12310 12774
subst 12610 12661 12614 12770 12775
subst 12610 12614 12563 12659 12776
refl 12606
law 12778
subst 12609 12605 12563 12777 12779
+ 12558 1
+ 17 12771
= 12781 12782
spec 12253 12183 12254
spec 12783 12310 12784
subst 12560 12606 12564 12780 12785
subst 12560 12564 12187 12604 12786
+ 12184 10959
+ 12558 12172
= 12789 12781
= 12172 1
* 12302 1
* 12306 5
= 12793 1
* 12301 1
+ 55 12795
* 12305 5
+ 233 12797
= 12798 1
+ 1 12795
+ 5 12797
= 12801 8
= 12797 1
+ 6454 1268
* 12196 5
+ 12805 4634
= 12806 1
+ 12180 1268
+ 12197 4634
= 12809 12216
= 1643 4889
spec 66 267 1851
spec 12811 1 12812
refl 12808
law 12814
subst 12810 1268 6402 12813 12815
+ 1 4634
= 12806 12817
= 12805 1
* 127 6402
* 267 922
= 12821 1
* 2876 267
* 268 1
* 5 1268
= 12824 12825
spec 85 127 5003
spec 12826 267 12827
* 1413 267
* 4626 584
= 12830 4889
spec 6403 1 6404
refl 12829
law 12833
subst 12831 1413 2876 12832 12834
= 1 12830
spec 8534 1 8535
spec 6439 267 12837
subst 12836 12829 12820 12838 12834
subst 12822 12829 12823 12835 12839
subst 12822 12823 12180 12828 12840
* 267 4634
= 12842 1268
refl 6455
law 12844
subst 12843 1268 6402 12813 12845
* 12196 1
* 267 1643
= 12847 12848
spec 8534 267 8535
spec 12849 1 12850
subst 12819 6455 12820 12846 12851
subst 12819 12820 12180 12841 12852
refl 12804
law 12854
subst 12818 6454 12180 12853 12855
subst 12807 12808 12309 12816 12856
* 12305 1
+ 12847 1643
= 12858 12859
* 12464 1
* 12235 1
+ 12862 59
= 12861 12863
all 12864
spec 80 6410 1851
spec 12865 267 12866
spec 12860 1 12867
subst 12803 12804 12309 12857 12868
refl 12800
law 12870
subst 12802 12795 12309 12869 12871
+ 1 12797
= 12798 12873
refl 12796
law 12875
subst 12874 55 1 2127 12876
subst 12799 12800 12310 12872 12877
* 12306 1
+ 55 12858
= 12879 12880
spec 5510 12301 5511
spec 12881 1 12882
subst 12794 12796 12310 12878 12883
= 12172 64
subst 12885 10369 12302 12539 12175
subst 12791 12792 12310 12884 12886
refl 12788
law 12888
subst 12790 10959 12310 12887 12889
+ 1 12172
= 12178 12891
= 12169 1
= 12169 5518
= 12168 1
= 12168 70
refl 12162
law 12897
subst 12896 10369 12302 12539 12898
subst 12895 12336 12191 12381 12899
refl 12163
law 12901
subst 12894 12162 12191 12900 12902
subst 12893 12219 12184 12257 12903
+ 12163 10959
refl 12905
law 12906
subst 12892 12163 12184 12904 12907
subst 12179 12788 12555 12890 12908
subst 12179 12555 12187 12787 12909
subst 12179 12187 12156 12554 12910
subst 12171 10959 17 12177 12911
subst 12161 12163 584 12167 12912
mp 12157 12158 12913
intro 12914
mp 12154 1851 12915
intro 12916
gen 12917
mp 12148 1851 12918
intro 12919
dne 12920
mp 12145 1851 12921
intro 12922
gen 12923
mp 537 12140 12924
intro 12925
dne 12926
mp 551 12134 12927
intro 12928
intro 12929
intro 12930
gen 12931
gen 12932
gen 12933
gen 12934
gen 12935
mp 561 12127 12936
intro 12937
+ 6397 17
* 738 12939
+ 112 12940
= 12941 1
* 1 5331
* 1 5866
* 112 112
* 17 12945
* 1 12946
+ 17 5866
+ 5 12948
+ 12947 12949
+ 12944 12950
+ 12943 12951
+ 64 12952
* 5 12939
+ 12954 112
* 12955 633
+ 12956 17
= 1 12957
= 12957 1
+ 12947 12948
+ 12944 12960
+ 12943 12961
+ 64 12962
+ 12963 5
* 5 5336
* 127 127
* 112 12966
* 5 12967
+ 112 2128
+ 12968 12969
+ 6407 12970
+ 12965 12971
+ 4978 12972
+ 12973 17
= 12974 1
+ 12962 5
+ 64 12976
+ 12972 17
+ 4978 12978
+ 4978 1
= 12979 12980
= 12978 1
+ 12961 5
+ 12943 12983
+ 12971 17
+ 12965 12985
+ 12965 1
= 12986 12987
= 12985 1
+ 12960 5
+ 12944 12990
+ 12970 17
+ 6407 12992
+ 6407 1
= 12993 12994
= 12992 1
+ 12948 5
+ 12947 12997
+ 12969 17
+ 12968 12999
+ 12968 1
= 13000 13001
= 12999 1
+ 5 5866
+ 17 13004
+ 112 25
+ 17 113
= 13006 13007
spec 7351 5 7352
spec 13008 5866 13009
+ 5866 5
+ 17 13011
+ 2128 17
+ 112 13013
= 13014 113
+ 2128 1
+ 1 2128
= 13016 13017
spec 15 5866 1851
spec 13018 5 13019
refl 13012
law 13021
subst 13015 13011 13004 13020 13022
+ 12969 1
+ 112 13016
= 13024 13025
spec 7369 5866 7370
spec 13026 5 13027
subst 13003 13012 13005 13023 13028
subst 13003 13005 12949 13010 13029
refl 12998
law 13031
subst 13002 12997 12949 13030 13032
+ 12970 1
+ 12968 13024
= 13034 13035
* 267 267
* 127 13037
* 17 13038
+ 13039 5
+ 13040 1
+ 13039 8
= 13041 13042
all 13043
spec 23 12947 1851
spec 13044 12948 13045
spec 13036 5 13046
subst 12996 12998 12950 13033 13047
refl 12991
law 13049
subst 12995 12990 12950 13048 13050
+ 12971 1
+ 6407 13034
= 13052 13053
* 17 6410
+ 13055 5
+ 13056 1
+ 13055 8
= 13057 13058
all 13059
spec 23 12944 1851
spec 13060 12960 13061
spec 13054 5 13062
subst 12989 12991 12951 13051 13063
refl 12984
law 13065
subst 12988 12983 12951 13064 13066
+ 12972 1
+ 12965 13052
= 13068 13069
* 17 869
+ 13071 5
+ 13072 1
+ 13071 8
= 13073 13074
all 13075
spec 23 12943 1851
spec 13076 12961 13077
spec 13070 5 13078
subst 12982 12984 12952 13067 13079
refl 12977
law 13081
subst 12981 12976 12952 13080 13082
+ 12973 1
+ 4978 13068
= 13084 13085
+ 13011 1
+ 5866 8
= 13087 13088
all 13089
spec 23 64 1851
spec 13090 12962 13091
spec 13086 5 13092
subst 12975 12977 12953 13083 13093
= 12957 42
= 12956 1
+ 12944 17
+ 64 13097
* 13098 5482
+ 6407 112
+ 4978 13100
* 13101 5484
= 13102 1
+ 64 12943
+ 13104 12961
+ 4978 12965
+ 13106 1
+ 4978 12987
= 13107 13108
spec 13090 12943 13091
spec 13109 12961 13110
* 64 5482
* 13097 5482
+ 13112 13113
* 4978 5484
* 13100 5484
+ 13115 13116
= 13117 1
+ 13104 13113
+ 13106 13116
= 13120 13107
= 13116 1
+ 12944 12947
+ 13123 12948
+ 6407 12968
+ 13125 1
+ 6407 13001
= 13126 13127
spec 13060 12947 13061
spec 13128 12948 13129
* 12944 5482
* 17 5482
+ 13131 13132
* 6407 5484
* 112 5484
+ 13134 13135
= 13136 1
+ 13123 13132
+ 13125 13135
= 13139 13126
= 13135 1
+ 12349 5866
* 112 51
+ 13143 2128
= 13144 13017
spec 53 17 1851
refl 13142
law 13147
subst 13145 12349 17 13146 13148
* 112 304
+ 13143 326
= 13150 13151
* 127 8
+ 4587 1413
= 13153 13154
all 13155
spec 74 17 1851
spec 13156 51 13157
spec 13152 112 13158
subst 13141 13142 12948 13149 13159
refl 13138
law 13161
subst 13140 13132 12948 13160 13162
+ 1 13135
= 13136 13164
= 13134 1
* 12944 51
* 12944 112
+ 13167 13168
* 6407 51
* 6407 127
+ 13170 13171
= 13172 1
+ 12944 13168
+ 6407 13171
= 13175 12994
= 13171 1
* 5866 112
* 1 13178
* 2128 127
* 5 13180
= 13181 59
* 2128 1
* 112 1413
= 13183 13184
all 7239
spec 86 17 1851
spec 13186 112 13187
spec 13185 112 13188
refl 13179
law 13190
subst 13182 13178 12946 13189 13191
* 6407 1
* 5 13183
= 13193 13194
spec 85 5866 5003
spec 13195 112 13196
subst 13177 13179 12947 13192 13197
refl 13174
law 13199
subst 13176 13168 12947 13198 13200
+ 1 13171
= 13172 13202
spec 53 12944 1851
refl 13169
law 13205
subst 13203 13167 12944 13204 13206
subst 13173 13174 13123 13201 13207
* 6407 304
+ 13170 13193
= 13209 13210
* 13055 8
* 13055 5
* 13055 1
+ 13213 13214
= 13212 13215
all 13216
spec 74 12944 1851
spec 13217 51 13218
spec 13211 112 13219
subst 13166 13169 13123 13208 13220
refl 13133
law 13222
subst 13165 13131 13123 13221 13223
subst 13137 13138 13124 13163 13224
* 13100 1
+ 13193 326
= 13226 13227
* 13056 1
+ 13214 59
= 13229 13230
all 13231
spec 80 12944 1851
spec 13232 17 13233
spec 13228 5482 13234
subst 13122 13133 13124 13225 13235
subst 13122 13124 12961 13130 13236
refl 13119
law 13238
subst 13121 13113 12961 13237 13239
+ 1 13116
= 13117 13241
= 13115 1
* 64 51
* 64 112
+ 13244 13245
* 4978 51
* 4978 127
+ 13247 13248
= 13249 1
+ 64 13245
+ 4978 13248
= 13252 12980
* 4978 1
* 5 70
= 13254 13255
spec 85 5 5003
spec 13256 112 13257
refl 13251
law 13259
subst 13253 13245 12943 13258 13260
+ 1 13248
= 13249 13262
spec 53 64 1851
refl 13246
law 13265
subst 13263 13244 64 13264 13266
subst 13250 13251 13104 13261 13267
* 4978 304
+ 13247 13254
= 13269 13270
* 5866 8
* 5866 5
* 5866 1
+ 13273 13274
= 13272 13275
all 13276
spec 74 64 1851
spec 13277 51 13278
spec 13271 112 13279
subst 13243 13246 13104 13268 13280
refl 13114
law 13282
subst 13242 13112 13104 13281 13283
subst 13118 13119 13105 13240 13284
* 13101 1
+ 13254 13226
= 13286 13287
* 13011 1
+ 13274 59
= 13289 13290
all 13291
spec 80 64 1851
spec 13292 13097 13293
spec 13288 5482 13294
subst 13103 13114 13105 13285 13295
subst 13103 13105 12963 13111 13296
* 13098 371
* 13101 633
= 13299 13286
refl 13298
law 13301
subst 13300 371 5482 5541 13302
* 1 633
= 12956 13304
= 12955 1
+ 64 12944
+ 13307 17
+ 4978 6407
+ 13309 1
+ 4978 12994
= 13310 13311
spec 13090 12944 13091
spec 13312 17 13313
= 12955 7317
= 12954 1
* 1 13004
* 5 25
+ 4978 59
= 13318 13319
spec 73 5 12399
spec 13320 5866 13321
= 12954 59
= 12939 1
= 12939 42
spec 5343 17 5344
refl 517
law 13327
subst 13325 421 5866 13326 13328
subst 13324 13011 13004 13020 13329
refl 520
law 13331
subst 13323 517 13004 13330 13332
subst 13316 13317 13307 13322 13333
refl 521
law 13335
subst 13315 520 13307 13334 13336
subst 13306 13308 13098 13314 13337
refl 522
law 13339
subst 13305 521 13098 13338 13340
subst 13096 13298 13099 13303 13341
subst 13096 13099 12963 13297 13342
refl 523
law 13344
subst 13095 522 12963 13343 13345
subst 12959 12964 12953 13094 13346
subst 12958 523 12953 13347 13345
+ 12947 13004
+ 12944 13349
+ 12943 13350
+ 64 13351
+ 17 13352
+ 17 2128
+ 12968 13354
+ 6407 13355
+ 12965 13356
+ 4978 13357
+ 112 13358
= 13359 1
+ 17 13351
+ 64 13361
+ 112 13357
+ 4978 13363
= 13364 12980
= 13363 1
+ 17 13350
+ 12943 13367
+ 112 13356
+ 12965 13369
= 13370 12987
= 13369 1
+ 17 13349
+ 12944 13373
+ 112 13355
+ 6407 13375
= 13376 12994
= 13375 1
+ 12947 13005
+ 112 13354
+ 12968 13380
= 13381 13001
refl 13379
law 13383
subst 13382 13005 12949 13010 13384
+ 112 13001
+ 12968 113
= 13386 13387
spec 7351 12947 7352
spec 13388 13004 13389
subst 13378 13379 12950 13385 13390
refl 13374
law 13392
subst 13377 13373 12950 13391 13393
+ 112 12994
+ 6407 113
= 13395 13396
spec 7351 12944 7352
spec 13397 13349 13398
subst 13372 13374 12951 13394 13399
refl 13368
law 13401
subst 13371 13367 12951 13400 13402
+ 112 12987
+ 12965 113
= 13404 13405
spec 7351 12943 7352
spec 13406 13350 13407
subst 13366 13368 12952 13403 13408
refl 13362
law 13410
subst 13365 13361 12952 13409 13411
+ 112 12980
+ 4978 113
= 13413 13414
spec 7351 64 7352
spec 13415 13351 13416
subst 13360 13362 12953 13412 13417
= 12941 113
= 12940 1
+ 1 1043
+ 51 13421
* 13422 13004
+ 5 6413
+ 51 13424
* 13425 13354
= 13426 1
+ 12943 13123
+ 64 13428
+ 13004 13429
+ 12965 13125
+ 4978 13431
+ 13354 13432
= 13433 1
+ 12947 5866
+ 12944 13435
+ 12943 13436
+ 64 13437
+ 5 13438
+ 12968 2128
+ 6407 13440
+ 12965 13441
+ 4978 13442
+ 17 13443
= 13444 1
+ 5 13437
+ 64 13446
+ 17 13442
+ 4978 13448
= 13449 12980
= 13448 1
+ 5 13436
+ 12943 13452
+ 17 13441
+ 12965 13454
= 13455 12987
= 13454 1
+ 5 13435
+ 12944 13458
+ 17 13440
+ 6407 13460
= 13461 12994
+ 17 13001
+ 12968 25
= 13463 13464
spec 12586 12947 12587
spec 13465 5866 13466
refl 13459
law 13468
subst 13462 13458 13349 13467 13469
+ 17 12994
+ 6407 25
= 13471 13472
spec 12586 12944 12587
spec 13473 13435 13474
subst 13457 13459 13350 13470 13475
refl 13453
law 13477
subst 13456 13452 13350 13476 13478
+ 17 12987
+ 12965 25
= 13480 13481
spec 12586 12943 12587
spec 13482 13436 13483
subst 13451 13453 13351 13479 13484
refl 13447
law 13486
subst 13450 13446 13351 13485 13487
+ 17 12980
+ 4978 25
= 13489 13490
spec 12586 64 12587
spec 13491 13437 13492
subst 13445 13447 13352 13488 13493
+ 5866 13429
+ 5 13495
+ 2128 13432
+ 17 13497
= 13498 25
= 13497 1
+ 5866 13428
+ 64 13501
+ 2128 13431
+ 4978 13503
= 13504 12980
= 13503 1
+ 5866 13123
+ 12943 13507
+ 2128 13125
+ 12965 13509
= 13510 12987
= 13509 1
+ 5866 12947
+ 12944 13513
+ 2128 12968
+ 6407 13515
= 13516 12994
spec 13018 12947 13019
refl 13514
law 13519
subst 13517 13513 13435 13518 13520
+ 2128 12994
+ 6407 13016
= 13522 13523
+ 6410 8
+ 6410 1
+ 5 13526
= 13525 13527
all 13528
spec 34 5866 1851
spec 13529 12944 13530
spec 13524 12947 13531
subst 13512 13514 13436 13521 13532
refl 13508
law 13534
subst 13511 13507 13436 13533 13535
+ 2128 12987
+ 12965 13016
= 13537 13538
spec 13529 12943 13530
spec 13539 13123 13540
subst 13506 13508 13437 13536 13541
refl 13502
law 13543
subst 13505 13501 13437 13542 13544
+ 2128 12980
+ 4978 13016
= 13546 13547
spec 13529 64 13530
spec 13548 13428 13549
subst 13500 13502 13438 13545 13550
refl 13496
law 13552
subst 13499 13495 13438 13551 13553
+ 13354 1
+ 17 13016
= 13555 13556
spec 12253 5866 12254
spec 13557 13429 13558
subst 13434 13496 13439 13554 13559
subst 13434 13439 13352 13494 13560
* 51 13004
* 13421 13004
+ 13562 13563
* 51 13354
* 13424 13354
+ 13565 13566
= 13567 1
+ 13004 13563
+ 13354 13566
= 13570 13555
= 13566 1
+ 12943 12947
+ 13307 13573
+ 12965 12968
+ 13309 13575
= 13576 1
+ 12944 13573
+ 64 13578
+ 6407 13575
+ 4978 13580
= 13581 12980
+ 6407 12987
+ 12965 12994
= 13583 13584
+ 13055 1
+ 5 13586
= 13058 13587
all 13588
spec 34 12944 1851
spec 13589 12943 13590
spec 13585 12947 13591
refl 13579
law 13593
subst 13582 13578 13428 13592 13594
spec 13312 13573 13313
subst 13577 13579 13429 13595 13596
* 1043 13004
+ 13317 13598
* 5 13354
* 6413 13354
+ 13600 13601
= 13602 1
+ 13307 13598
+ 13309 13601
= 13605 13310
= 13601 1
* 1043 5
* 1043 5866
+ 13608 13609
* 6413 17
* 6413 2128
+ 13611 13612
= 13613 1
+ 12943 13609
+ 12965 13612
= 13616 12987
= 13612 1
* 112 5866
* 1 13619
* 127 2128
* 5 13621
= 13622 59
= 13621 1
* 421 112
* 6397 127
= 13626 2876
refl 13625
law 13628
subst 13627 421 5866 13326 13629
= 1 13626
* 6397 1
* 127 326
= 13632 13633
spec 6440 17 6441
spec 13634 112 13635
subst 13631 13625 13619 13636 13629
subst 13624 13625 13178 13630 13637
subst 13624 13178 12946 13189 13638
refl 13620
law 13640
subst 13623 13619 12946 13639 13641
spec 7228 5866 7229
subst 13618 13620 12947 13642 13643
refl 13615
law 13645
subst 13617 13609 12947 13644 13646
+ 1 13612
= 13613 13648
= 13611 1
* 1 148
* 5 146
= 13652 59
refl 13651
law 13654
subst 13653 148 5331 5345 13655
spec 7228 5 7229
subst 13650 13651 12943 13656 13657
refl 13610
law 13659
subst 13649 13608 12943 13658 13660
subst 13614 13615 13573 13647 13661
* 6413 25
+ 13611 7226
= 13663 13664
* 6415 8
* 6415 5
* 6415 1
+ 13667 13668
= 13666 13669
all 13670
spec 74 1043 1851
spec 13671 5 13672
spec 13665 5866 13673
subst 13607 13610 13573 13662 13674
refl 13604
law 13676
subst 13606 13598 13573 13675 13677
+ 1 13601
= 13602 13679
refl 13599
law 13681
subst 13680 13317 13307 13322 13682
subst 13603 13604 13574 13678 13683
* 13424 1
+ 59 7226
= 13685 13686
spec 79 1043 12425
spec 13687 13004 13688
subst 13572 13599 13574 13684 13689
subst 13572 13574 13429 13597 13690
refl 13569
law 13692
subst 13571 13563 13429 13691 13693
+ 1 13566
= 13567 13695
= 13565 1
* 51 5866
+ 233 13698
* 51 2128
+ 4531 13700
= 13701 1
+ 5 13698
+ 17 13700
= 13704 25
spec 56 5866 1851
refl 13703
law 13707
subst 13705 13698 5866 13706 13708
+ 1 13700
= 13701 13710
refl 13699
law 13712
subst 13711 233 5 5498 13713
subst 13702 13703 13004 13709 13714
* 51 25
+ 4531 55
= 13716 13717
* 51 8
+ 233 55
= 13719 13720
all 13721
spec 74 51 1851
spec 13722 5 13723
spec 13718 5866 13724
subst 13697 13699 13004 13715 13725
refl 13564
law 13727
subst 13696 13562 13004 13726 13728
subst 13568 13569 13430 13694 13729
* 13425 1
+ 55 13685
= 13731 13732
spec 5510 13421 5511
spec 13733 13004 13734
subst 13427 13564 13430 13730 13735
subst 13427 13430 13352 13561 13736
* 13422 517
* 13425 12939
= 13739 13731
refl 13738
law 13741
subst 13740 517 13004 13330 13742
* 1 12939
= 12940 13744
= 738 1
+ 13421 51
+ 13424 51
= 13748 1
+ 51 1043
+ 1 13750
+ 5 304
+ 51 8
= 13752 13753
spec 34 1 1851
spec 33 51 13755
spec 13754 1043 13756
+ 1043 51
+ 1 13758
+ 6413 51
+ 5 13760
= 13761 8
+ 6413 1
+ 1 6413
= 13763 13764
spec 15 1043 1851
spec 13765 51 13766
refl 13759
law 13768
subst 13762 13758 13750 13767 13769
+ 13424 1
+ 5 13763
= 13771 13772
spec 22 1043 12295
spec 13773 51 13774
subst 13749 13759 13751 13770 13775
subst 13749 13751 13422 13757 13776
s 13421
= 1 13748
+ 13421 0
s 13780
+ 13424 0
s 13782
= 13783 193
add0 13421
law 13785
refl 13781
law 13787
subst 13784 13780 13421 13786 13788
addS 13421 0
law 13790
subst 13749 13781 13778 13789 13791
refl 13747
law 13793
subst 13779 13747 13778 13792 13794
= 738 193
= 640 1
* 5482 1
* 5484 5
= 13799 1
+ 55 326
+ 233 4587
= 13802 1
+ 1 326
+ 5 4587
= 13805 8
refl 13804
law 13807
subst 13806 326 1043 7232 13808
+ 1 4587
= 13802 13810
refl 13801
law 13812
subst 13811 55 1 2127 13813
subst 13803 13804 13421 13809 13814
spec 5505 1 5512
subst 13800 13801 13421 13815 13816
= 640 64
refl 376
law 13819
subst 13818 371 5482 5541 13820
subst 13797 13798 13421 13817 13821
refl 516
law 13823
subst 13796 376 13421 13822 13824
subst 13746 13778 13747 13795 13825
subst 13746 13747 13422 13777 13826
refl 518
law 13828
subst 13745 516 13422 13827 13829
subst 13420 13738 13423 13743 13830
subst 13420 13423 13352 13737 13831
refl 519
law 13833
subst 13419 518 13352 13832 13834
subst 12942 13353 12953 13418 13835
subst 12942 12953 523 13348 13836
gen 13837
gen 13838
gen 13839
gen 13840
mp 528 12938 13841
intro 13842
imp 495 11716
all 13844
imp 13845 89
all 13846
imp 13847 89
imp 204 13848
all 13849
spec 13849 1 1851
mp 92 13851 4692
intro 13852
imp 375 11716
all 13854
imp 13855 89
all 13856
imp 13857 89
imp 451 13858
imp 13849 13859
all 13860
imp 4373 506
all 13862
imp 13863 89
all 13864
imp 13865 89
imp 97 13866
ind 13849
* 6 112
s 13869
* 13870 1
* 253 0
s 13872
= 13871 13873
imp 13874 89
all 13875
imp 13876 89
imp 4373 13877
all 13878
spec 13864 0 1851
mp 13879 13880 4401
intro 13881
intro 13882
mp 13867 13868 13883
spec 10918 5 10919
mp 102 13885 10921
mp 451 13886 1851
mp 204 1851 13887
= 7 633
imp 13889 89
all 13890
imp 13891 89
* 10400 17
s 13893
= 11726 13894
imp 13895 89
all 13896
imp 13897 89
imp 13892 13898
all 13899
imp 13900 89
all 13901
imp 13902 89
* 456 5
= 13904 11922
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
all 13909
= 113 112
imp 13911 89
all 13912
imp 13913 89
* 586 5
= 13915 11933
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 5226 13922
imp 11861 13923
imp 10398 13924
imp 10395 13925
imp 9953 2667
imp 317 13927
all 13928
* 757 5
s 11958
= 13930 13931
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
imp 451 13938
imp 10525 13939
imp 13929 13940
imp 10444 13941
all 13942
= 304 591
imp 13944 89
all 13945
imp 13946 89
imp 436 3299
imp 317 13948
all 13949
* 790 5
* 9663 1
s 13952
= 13951 13953
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
all 13958
imp 13959 89
imp 451 13960
imp 447 13961
imp 13950 13962
imp 13947 13963
all 13964
all 13965
spec 472 112 1851
spec 13966 17 13967
spec 13943 17 13968
spec 13926 5 13969
mp 432 13970 1851
mp 443 13971 1851
spec 92 17 1851
mp 13914 13972 13973
mp 812 13974 1851
= 7 635
imp 13976 89
all 13977
imp 13978 89
* 12063 17
s 13980
= 12095 13981
imp 13982 89
all 13983
imp 13984 89
imp 13979 13985
all 13986
imp 13987 89
all 13988
imp 13989 89
= 7 861
imp 13991 89
all 13992
imp 13993 89
* 10669 1
* 10700 17
s 13996
= 13995 13997
imp 13998 89
all 13999
imp 14000 89
imp 13994 14001
all 14002
imp 14003 89
all 14004
imp 14005 89
* 127 13981
+ 14007 17
* 12063 14008
s 14009
= 12095 14010
imp 14011 89
all 14012
imp 14013 89
imp 13979 14014
all 14015
* 17 11922
+ 14017 1
spec 14004 14018 1851
* 790 1
= 14020 5
imp 14021 89
all 14022
imp 14023 89
s 12172
* 11775 14025
* 112 14025
+ 14027 5
* 10400 14028
s 14029
= 1 14010
* 12063 1
s 14032
* 127 14033
+ 14034 1
* 12063 14035
s 14036
* 12065 14033
= 14037 14038
* 10700 1
s 14040
* 5 14041
+ 14042 1
* 10700 14043
s 14044
* 10700 5
s 14046
* 14047 14041
= 14045 14048
all 14049
spec 483 10400 1851
spec 14050 112 14051
spec 14039 5 14052
refl 14030
law 14054
subst 14031 14030 14026 14053 14055
imp 1756 89
* 12065 13981
= 12095 14058
imp 14059 89
all 14060
imp 14061 89
* 10700 267
s 14063
= 14020 14064
imp 14065 89
all 14066
imp 14067 89
* 14064 5
= 14020 14069
imp 14070 89
all 14071
imp 14072 89
imp 14068 14073
= 12015 17
imp 14075 89
all 14076
imp 14077 89
= 12015 69
imp 14079 89
all 14080
imp 14081 89
imp 14078 14082
all 14083
* 193 584
s 14085
spec 337 14086 1851
spec 14084 11775 14087
spec 14074 14025 14088
= 13995 14064
imp 14090 89
all 14091
imp 14092 89
imp 12092 14093
spec 14094 1 1851
spec 209 127 11663
spec 340 1 1851
spec 339 127 14097
mp 13979 14098 1851
mp 3263 14096 14099
mp 14057 14100 1851
mp 4661 14095 14101
mp 12099 14089 14102
mp 14062 1851 14103
intro 14104
* 10700 112
s 14106
* 14064 14107
= 13995 14108
imp 14109 89
all 14110
imp 14111 89
subst 1844 1 127 1851 2075
* 861 762
s 14114
* 14115 1
= 14116 5
imp 14117 89
all 14118
imp 14119 89
* 14025 11775
= 1 14058
* 12065 1
* 1 12065
= 14123 14124
spec 66 11775 1851
spec 14125 14025 14126
refl 14026
law 14128
subst 14122 14026 14121 14127 14129
* 9633 1
= 14131 13981
imp 14132 89
all 14133
imp 14134 89
= 14116 14107
imp 14136 89
all 14137
imp 14138 89
* 14107 5
= 14116 14140
imp 14141 89
all 14142
imp 14143 89
imp 14139 14144
* 1281 795
s 14146
* 14147 1
= 14148 17
imp 14149 89
all 14150
imp 14151 89
= 14148 69
imp 14153 89
all 14154
imp 14155 89
imp 14152 14156
all 14157
spec 337 9604 1851
spec 14158 14025 14159
spec 14145 11775 14160
* 9604 17
= 14162 14025
spec 14133 17 1851
mp 14163 14164 1851
intro 14165
mp 14135 14161 14166
subst 14120 14121 14026 14130 14167
subst 14112 127 1 14113 14168
mp 14062 1851 14169
intro 14170
mp 14057 14105 14171
intro 14172
dne 14173
subst 14024 14026 14030 14056 14174
intro 14175
gen 14176
mp 14016 14019 14177
intro 14178
mp 14006 1851 14179
intro 14180
gen 14181
mp 13907 1851 14182
intro 14183
dne 14184
mp 13990 1851 14185
intro 14186
gen 14187
mp 13910 13975 14188
intro 14189
dne 14190
mp 13903 1851 14191
intro 14192
gen 14193
mp 13847 13888 14194
intro 14195
dne 14196
intro 14197
intro 14198
gen 14199
mp 13861 13884 14200
mp 13850 13853 14201
intro 14202
intro 14203
gen 14204
gen 14205
mp 515 13843 14206
intro 14207
* 17 5297
+ 14209 5
* 112 14210
s 14211
= 14212 1
* 17 17
* 5 14214
* 1 14215
+ 1364 4978
+ 14216 14217
+ 51 14218
s 421
* 14220 5297
= 1 14221
= 14221 1
+ 51 4978
+ 51 1364
* 14224 14225
+ 51 5866
* 14227 5332
= 14228 1
+ 14216 4978
+ 14225 14230
* 5 12946
+ 14232 5866
+ 5332 14233
= 14234 1
+ 1364 14230
+ 51 14236
+ 5331 14233
+ 51 14238
= 14239 304
+ 14232 1
+ 5331 14241
+ 5331 1
+ 14232 14243
= 14242 14244
+ 5336 8
+ 5 5337
= 14246 14247
all 14248
spec 34 1364 1851
spec 14249 14216 14250
spec 14245 4978 14251
refl 14237
law 14253
subst 14240 14236 14218 14252 14254
+ 5332 1
+ 51 14243
= 14256 14257
+ 5506 1
= 14259 13753
all 14260
spec 23 51 1851
spec 14261 1364 14262
spec 14258 14230 14263
subst 14235 14237 14219 14255 14264
* 51 14225
* 4978 14225
+ 14266 14267
* 51 5332
* 5866 5332
+ 14269 14270
= 14271 1
+ 14225 14267
+ 5332 14270
= 14274 14256
= 14270 1
+ 4978 14216
+ 5866 1
+ 1 5866
= 14278 14279
spec 15 4978 1851
spec 14280 14216 14281
* 4978 1364
+ 13247 14283
* 5866 51
* 5866 5331
+ 14285 14286
= 14287 1
+ 4978 14283
+ 5866 14286
= 14290 14278
= 14286 1
* 1 14214
* 5 14293
* 5 12945
* 17 14295
= 14296 1
* 64 14214
spec 13256 14214 13257
* 59 14214
* 69 12945
* 1 12945
= 14301 14302
= 70 1364
spec 66 5 1851
spec 14304 1 14305
refl 14300
law 14307
subst 14303 59 64 14306 14308
= 1 14301
spec 6425 1 6426
spec 84 14214 14311
subst 14310 14300 14294 14312 14308
subst 14297 14300 14298 14309 14313
subst 14297 14298 14216 14299 14314
* 17 1364
* 5 14316
* 112 5331
* 17 14318
= 14319 70
= 14318 1
* 1364 17
* 5331 1
* 5 326
= 14323 14324
spec 85 17 5003
spec 14325 17 14326
* 70 17
* 148 112
= 14329 1043
= 326 1043
spec 66 17 1851
spec 14331 1 14332
refl 14328
law 14334
subst 14330 70 1364 14333 14335
= 1 14329
spec 13186 1 13187
spec 6424 17 14338
subst 14337 14328 14316 14339 14335
subst 14321 14328 14322 14336 14340
subst 14321 14322 14293 14327 14341
refl 14317
law 14343
subst 14320 14316 14293 14342 14344
* 17 326
= 13274 14346
spec 6425 17 6426
spec 14347 1364 14348
subst 14292 14317 14294 14345 14349
subst 14292 14294 14216 14315 14350
refl 14289
law 14352
subst 14291 14283 14216 14351 14353
+ 1 14286
= 14287 14355
spec 53 4978 1851
refl 14284
law 14358
subst 14356 13247 4978 14357 14359
subst 14288 14289 14277 14354 14360
* 5866 304
+ 14285 13274
= 14362 14363
* 2128 8
+ 6409 13183
= 14365 14366
all 14367
spec 74 4978 1851
spec 14368 51 14369
spec 14364 1364 14370
subst 14276 14284 14277 14361 14371
subst 14276 14277 14230 14282 14372
refl 14273
law 14374
subst 14275 14267 14230 14373 14375
+ 1 14270
= 14271 14377
= 14269 1
* 51 51
* 51 1364
+ 14380 14381
* 51 5331
+ 14380 14383
= 14384 1
+ 51 14381
+ 51 14383
= 14387 304
spec 56 1364 1851
refl 14386
law 14390
subst 14388 14381 1364 14389 14391
+ 1 14383
= 14384 14393
spec 56 51 1851
refl 14382
law 14396
subst 14394 14380 51 14395 14397
subst 14385 14386 14225 14392 14398
* 51 304
+ 14380 55
= 14400 14401
spec 13722 51 13723
spec 14402 1364 14403
subst 14379 14382 14225 14399 14404
refl 14268
law 14406
subst 14378 14266 14225 14405 14407
subst 14272 14273 14231 14376 14408
* 14227 1
+ 55 13274
= 14410 14411
spec 5510 4978 5511
spec 14412 14225 14413
subst 14229 14268 14231 14409 14414
subst 14229 14231 14219 14265 14415
* 14224 474
* 14227 5297
= 14418 14410
= 5297 1
+ 1364 51
+ 1 5331
= 14243 14422
spec 15 1364 1851
spec 14423 51 14424
s 1364
= 1 5335
= 5335 1
+ 1364 0
s 14429
= 5356 193
add0 1364
law 14432
refl 14430
law 14434
subst 14431 14429 1364 14433 14435
addS 1364 0
law 14437
subst 14428 14430 14426 14436 14438
refl 14421
law 14440
subst 14427 14421 14426 14439 14441
= 5297 193
refl 474
law 14444
subst 14443 70 1364 14333 14445
subst 14420 14426 14421 14442 14446
subst 14420 14421 14225 14425 14447
refl 14417
law 14449
subst 14419 474 14225 14448 14450
* 1 5297
= 14221 14452
= 14220 1
+ 4978 51
spec 14280 51 14281
s 4978
+ 5866 51
= 1 14458
= 14458 1
+ 4978 0
s 14461
+ 5866 0
s 14463
= 14464 193
add0 4978
law 14466
refl 14462
law 14468
subst 14465 14461 4978 14467 14469
addS 4978 0
law 14471
subst 14460 14462 14457 14470 14472
refl 14455
law 14474
subst 14459 14455 14457 14473 14475
= 14220 193
spec 14331 5 14332
refl 479
law 14479
subst 14477 69 4978 14478 14480
subst 14454 14457 14455 14476 14481
subst 14454 14455 14224 14456 14482
refl 480
law 14484
subst 14453 479 14224 14483 14485
subst 14223 14417 14226 14451 14486
subst 14223 14226 14219 14416 14487
subst 14222 480 14219 14488 14485
+ 14218 51
+ 5331 5866
+ 14232 14491
+ 14492 51
= 14493 1
+ 51 14217
+ 14216 14495
+ 14232 304
+ 51 14241
= 14497 14498
* 17 12967
+ 14500 8
+ 14500 1
+ 5 14502
= 14501 14503
all 14504
spec 34 14216 1851
spec 14505 51 14506
spec 14499 14217 14507
+ 14217 51
+ 14216 14509
+ 14491 51
+ 14232 14511
= 14512 14241
= 14511 1
+ 1364 14224
+ 5331 304
= 14516 14257
spec 14249 51 14250
spec 14517 4978 14518
+ 1364 14455
+ 5331 14458
= 14521 14243
refl 14520
law 14523
subst 14522 14455 14224 14456 14524
+ 14491 1
+ 5331 14278
= 14526 14527
+ 5336 5
+ 14529 1
= 14530 14246
all 14531
spec 23 1364 1851
spec 14532 4978 14533
spec 14528 51 14534
subst 14514 14520 14515 14525 14535
subst 14514 14515 14495 14519 14536
refl 14510
law 14538
subst 14513 14509 14495 14537 14539
+ 14492 1
+ 14232 14526
= 14541 14542
+ 14500 5
+ 14544 1
= 14545 14501
all 14546
spec 23 14216 1851
spec 14547 14217 14548
spec 14543 51 14549
subst 14494 14510 14496 14540 14550
subst 14494 14496 14219 14508 14551
s 14218
= 1 14493
+ 14218 0
s 14555
+ 14492 0
s 14557
= 14558 193
add0 14218
law 14560
refl 14556
law 14562
subst 14559 14555 14218 14561 14563
addS 14218 0
law 14565
subst 14494 14556 14553 14564 14566
refl 14490
law 14568
subst 14554 14490 14553 14567 14569
= 14212 193
= 14211 1
* 1 4978
+ 14573 5
+ 1 14574
* 17 14575
* 5 5866
+ 14577 17
+ 5 14578
* 112 14579
= 14580 1
* 17 14574
+ 70 14582
* 112 14578
+ 148 14584
= 14585 1
+ 1364 14582
+ 5331 14584
= 14588 14243
= 14584 1
* 17 14573
+ 14591 69
* 112 14577
+ 14593 421
= 14594 1
+ 14216 69
+ 14232 421
= 14597 14241
refl 14596
law 14599
subst 14598 69 4978 14478 14600
+ 1 421
= 14594 14602
= 14593 1
* 17 4978
* 1 14605
* 5 13619
= 14607 59
= 13619 1
* 4978 17
spec 14347 17 14348
* 69 17
= 13625 1043
refl 14612
law 14614
subst 14613 69 4978 14478 14615
= 1 13625
* 112 70
= 1220 14618
spec 13186 5 13187
spec 14619 17 14620
subst 14617 14612 14605 14621 14615
subst 14609 14612 14610 14616 14622
subst 14609 14610 14215 14611 14623
refl 14606
law 14625
subst 14608 14605 14215 14624 14626
* 1364 4978
spec 14325 4978 14326
* 70 4978
* 148 5866
= 14631 12944
refl 14630
law 14633
subst 14632 70 1364 14333 14634
= 1 14631
spec 6424 4978 14338
subst 14636 14630 14591 14637 14634
subst 14604 14630 14628 14635 14638
subst 14604 14628 14606 14629 14639
subst 14604 14606 14216 14627 14640
refl 14592
law 14642
subst 14603 14591 14216 14641 14643
subst 14595 14596 14230 14601 14644
+ 14577 1
* 112 14646
+ 14593 326
= 14647 14648
spec 13156 14573 13157
spec 14649 5 14650
subst 14590 14592 14230 14645 14651
refl 14587
law 14653
subst 14589 14582 14230 14652 14654
+ 1 14584
= 14585 14656
refl 14583
law 14658
subst 14657 70 1364 14333 14659
subst 14586 14587 14236 14655 14660
spec 13156 1 13157
spec 12362 14574 14662
subst 14581 14583 14236 14661 14663
subst 14581 14236 14218 14252 14664
= 14211 326
= 14210 1
+ 14574 1
+ 14578 5
= 14669 1
+ 14573 13
+ 14577 8
+ 5 14646
= 14672 14673
* 17 2128
+ 14675 8
+ 14675 1
+ 5 14677
= 14676 14678
all 14679
spec 34 14573 1851
spec 14680 1 14681
spec 14674 5 14682
+ 14573 8
+ 14577 18
= 14685 14646
refl 14684
law 14687
subst 14686 8 13 12544 14688
+ 14578 1
+ 14577 25
= 14690 14691
+ 14675 5
+ 14693 1
= 14694 14676
all 14695
spec 23 14573 1851
spec 14696 5 14697
spec 14692 1 14698
subst 14670 14684 14671 14689 14699
subst 14670 14671 14575 14683 14700
= 14210 13
= 14209 1
* 5 14225
* 17 5332
= 14705 1
+ 5 14573
spec 11689 14573 11690
* 5 1364
+ 12346 14709
* 17 5331
+ 12349 14711
= 14712 1
+ 5 14709
+ 17 14711
= 14715 25
= 14711 1
* 64 17
spec 13256 17 13257
* 59 17
* 69 112
= 14721 1043
refl 14720
law 14723
subst 14722 59 64 14306 14724
= 1 14721
spec 84 17 14311
subst 14726 14720 14709 14727 14724
subst 14717 14720 14718 14725 14728
subst 14717 14718 14573 14719 14729
refl 14714
law 14731
subst 14716 14709 14573 14730 14732
+ 1 14711
= 14712 14734
refl 14710
law 14736
subst 14735 12346 5 7027 14737
subst 14713 14714 14707 14733 14738
spec 12378 1364 12379
subst 14706 14710 14707 14739 14740
subst 14706 14707 14574 14708 14741
= 14209 70
refl 475
law 14744
subst 14743 474 14225 14448 14745
subst 14703 14704 14574 14742 14746
refl 476
law 14748
subst 14702 475 14574 14747 14749
subst 14667 14668 14575 14701 14750
refl 477
law 14752
subst 14666 476 14575 14751 14753
subst 14572 14576 14218 14665 14754
refl 478
law 14756
subst 14571 477 14218 14755 14757
subst 14213 14553 14490 14570 14758
subst 14213 14490 14219 14552 14759
subst 14213 14219 480 14489 14760
gen 14761
gen 14762
gen 14763
mp 484 14208 14764
intro 14765
* 8986 5
* 9604 1
s 14768
= 14767 14769
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
= 58 267
imp 14777 89
all 14778
spec 10397 193 1851
spec 308 1 1851
mp 308 14780 14781
= 113 127
imp 14783 89
all 14784
imp 14785 89
imp 707 186
imp 10248 14787
spec 4390 17 4391
spec 14788 112 14789
+ 193 5
= 14791 17
spec 493 5 1851
+ 6 17
= 14794 1
+ 51 13
+ 168 5
= 1 14797
= 14797 1
+ 7289 5
= 14800 1
+ 51 18
= 14802 304
refl 13753
law 14804
subst 14803 8 13 12544 14805
+ 7289 1
+ 51 25
= 14807 14808
spec 14261 5 14262
spec 14809 1 14810
subst 14801 13753 14796 14806 14811
= 14797 13
= 168 1
spec 11689 51 11690
= 1 7316
= 7316 1
= 7323 193
add0 5
law 14819
refl 4563
law 14821
subst 14818 4562 5 14820 14822
addS 5 0
law 14824
subst 14817 4563 6 14823 14825
refl 4557
law 14827
subst 14816 4557 6 14826 14828
subst 14814 4557 5506 14815 14829
refl 7
law 14831
subst 14813 6 5506 14830 14832
subst 14799 14259 14796 14812 14833
subst 14798 7 14796 14834 14832
+ 304 5
spec 14261 1 14262
spec 14260 5 14837
= 14794 42
refl 14791
law 14840
subst 14839 193 304 4583 14841
subst 14795 14836 14796 14838 14842
subst 14795 14796 7 14835 14843
subst 14795 7 17 1851 14844
mp 14792 14793 14845
intro 14846
mp 495 14790 14847
mp 14786 14848 1851
mp 5226 14782 14849
* 10547 5
s 14131
= 14851 14852
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
* 8986 1
* 8985 8985
* 8985 14861
s 14862
= 14860 14863
imp 14864 89
all 14865
= 304 8985
imp 14867 89
all 14868
imp 14869 89
spec 419 452 1851
= 304 640
imp 14872 89
all 14873
imp 14874 89
imp 317 14875
imp 11869 14876
spec 324 168 1851
spec 14877 267 14878
mp 11865 14879 11900
mp 10444 14880 1851
mp 14870 14871 14881
* 635 762
s 14883
* 14884 5
s 14116
= 14885 14886
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
* 633 10546
* 5256 14894
+ 14895 5
* 10547 14896
= 14897 14852
imp 14898 89
all 14899
imp 14900 89
* 371 8985
* 5296 14902
+ 14903 1
spec 14891 14904 1851
* 8986 14904
* 9604 14903
s 14907
= 14906 14908
spec 14899 14903 1851
= 14897 1
* 8986 14903
+ 14912 14860
* 10547 14895
+ 14914 14851
= 14915 1
+ 14912 14863
* 10546 10546
* 10546 14918
s 14919
+ 14914 14920
= 14921 1
* 585 14903
s 14923
+ 14912 14924
* 9542 14895
s 14926
+ 14914 14927
= 14928 1
+ 8986 585
* 14930 14903
s 14931
+ 10547 9542
* 14933 14895
s 14934
* 1 14895
s 14936
= 14935 14937
= 1 9633
= 9633 1
+ 371 168
* 14941 584
s 14942
+ 633 371
* 14944 591
s 14945
= 14946 1
+ 8985 585
s 14948
= 1 14933
+ 10547 1
+ 10546 1
s 14952
= 14951 14953
spec 11 8985 1851
spec 14954 585 14955
refl 14930
law 14957
subst 14950 14930 14949 14956 14958
= 14946 193
* 14944 1
+ 643 376
= 14961 14962
+ 635 5
* 14964 1
+ 11143 59
= 14965 14966
all 14967
spec 80 371 1851
spec 14968 168 14969
spec 14963 584 14970
refl 14943
law 14972
subst 14960 14942 14948 14971 14973
subst 14947 14949 14930 14959 14974
s 4993
= 9633 14976
+ 371 17
s 14978
= 1 14944
addS 371 17
law 14981
refl 14941
law 14983
subst 14980 14941 14979 14982 14984
= 635 193
+ 633 112
= 1 14987
refl 14978
law 14989
subst 14988 14978 127 1851 14990
refl 633
law 14992
subst 14986 127 14978 14991 14993
subst 12515 14979 14941 14985 14994
refl 9604
law 14996
subst 14977 633 14941 14995 14997
subst 14940 14943 14930 14975 14998
subst 14939 9604 14930 14999 14997
refl 14932
law 15001
subst 14938 14930 9604 15000 15002
+ 14912 14923
s 15004
+ 14914 14926
s 15006
= 15007 193
= 1 14934
* 14933 1
* 10547 1
* 9542 1
+ 15011 15012
= 15010 15013
+ 14884 5
* 15015 1
* 14884 1
+ 15017 59
= 15016 15018
all 15019
spec 80 8986 1851
spec 15020 585 15021
spec 15014 14903 15022
refl 14931
law 15024
subst 15009 14931 15004 15023 15025
refl 15005
law 15027
subst 15008 15004 14931 15026 15028
addS 14912 14923
law 15030
subst 14929 15005 14932 15029 15031
subst 14929 14932 14908 15003 15032
+ 14914 193
= 14921 15034
= 1 14926
= 14926 1
* 168 5296
* 584 14902
* 15038 15039
* 591 14894
* 1 15041
= 15042 14919
* 371 5256
= 1 15044
= 15044 1
* 168 5
* 371 15047
* 371 17
* 633 15049
= 15050 643
refl 15048
law 15052
subst 15051 15047 584 1851 15053
+ 14577 5331
+ 4978 15055
+ 5 15056
= 1 15050
= 15050 1
+ 5 4978
* 5482 15060
* 5484 12948
= 15062 1
+ 15060 15055
+ 12948 1
+ 17 14278
= 15065 15066
spec 12253 4978 12254
spec 15067 15055 15068
* 51 15060
* 112 15060
+ 15070 15071
* 51 12948
* 127 12948
+ 15073 15074
= 15075 1
+ 15060 15071
+ 12948 15074
= 15078 15065
= 15074 1
+ 5331 14577
spec 5339 14577 5340
* 112 4978
+ 148 15083
* 127 5866
+ 146 15085
= 15086 1
+ 5331 15083
+ 5336 15085
= 15089 5337
= 15085 1
* 5 421
* 17 6397
= 15093 70
refl 15092
law 15095
subst 15094 421 5866 13326 15096
* 5331 17
spec 6421 17 6427
* 148 17
* 146 112
= 15101 1043
refl 15100
law 15103
subst 15102 148 5331 5345 15104
= 1 15101
spec 6436 17 6442
subst 15106 15100 15083 15107 15104
subst 15091 15100 15098 15105 15108
subst 15091 15098 15092 15099 15109
subst 15091 15092 14577 15097 15110
refl 15088
law 15112
subst 15090 15083 14577 15111 15113
+ 1 15085
= 15086 15115
refl 15084
law 15117
subst 15116 148 5331 5345 15118
subst 15087 15088 15081 15114 15119
* 127 25
+ 146 1413
= 15121 15122
* 267 8
+ 4626 1268
= 15124 15125
all 15126
spec 74 112 1851
spec 15127 5 15128
spec 15123 4978 15129
subst 15080 15084 15081 15120 15130
subst 15080 15081 15055 15082 15131
refl 15077
law 15133
subst 15079 15071 15055 15132 15134
+ 1 15074
= 15075 15136
= 15073 1
* 51 4978
+ 233 15139
+ 4531 13698
= 15141 1
+ 5 15139
+ 17 13698
= 15144 25
spec 56 4978 1851
refl 15143
law 15147
subst 15145 15139 4978 15146 15148
+ 1 13698
= 15141 15150
refl 15140
law 15152
subst 15151 233 5 5498 15153
subst 15142 15143 15060 15149 15154
spec 13718 4978 13724
subst 15138 15140 15060 15155 15156
refl 15072
law 15158
subst 15137 15070 15060 15157 15159
subst 15076 15077 15064 15135 15160
spec 5505 15060 5512
subst 15063 15072 15064 15161 15162
subst 15063 15064 15057 15069 15163
* 5482 15047
* 5484 15049
= 15166 5503
= 15049 1
* 7289 5
* 5482 17
= 15170 1
+ 233 69
+ 4531 421
= 15173 1
+ 5 69
+ 17 421
= 15176 25
refl 15175
law 15178
subst 15177 69 4978 14478 15179
= 15173 14602
refl 15172
law 15182
subst 15181 233 5 5498 15183
subst 15174 15175 15060 15180 15184
= 13798 13801
spec 5510 17 5511
spec 15186 5 15187
subst 15171 15172 15060 15185 15188
= 15049 1364
refl 15047
law 15191
subst 15190 168 7289 7334 15192
subst 15168 15169 15060 15189 15193
refl 15165
law 15195
subst 15167 15047 15060 15194 15196
* 1 15049
= 15050 15198
subst 15199 371 5482 5541 15053
subst 15059 15165 15061 15197 15200
subst 15059 15061 15057 15164 15201
subst 15058 15048 15057 15202 15053
* 7289 5479
+ 17 5336
* 5482 15205
= 15206 1
+ 4978 14577
+ 5479 15208
+ 5866 14675
+ 15205 15210
= 15211 1
+ 5331 15208
+ 5 15213
+ 5336 15210
+ 17 15215
= 15216 25
= 15215 1
+ 4978 15081
+ 5336 14675
+ 5866 15220
= 15221 14278
refl 15219
law 15223
subst 15222 15081 15055 15082 15224
+ 5336 14278
+ 5866 5337
= 15226 15227
+ 869 8
+ 869 1
+ 5 15230
= 15229 15231
all 15232
spec 34 5331 1851
spec 15233 4978 15234
spec 15228 14577 15235
subst 15218 15219 15056 15225 15236
refl 15214
law 15238
subst 15217 15213 15056 15237 15239
+ 15205 1
+ 17 5337
= 15241 15242
spec 12253 5331 12254
spec 15243 15208 15244
subst 15212 15214 15057 15240 15245
* 51 5479
* 17 5479
+ 15247 15248
* 51 15205
* 112 15205
+ 15250 15251
= 15252 1
+ 5479 15248
+ 15205 15251
= 15255 15241
= 15251 1
+ 69 14711
* 112 5336
+ 421 15259
= 15260 1
+ 4978 14711
+ 5866 15259
= 15263 14278
= 15259 1
* 4978 112
spec 14347 112 14348
* 421 127
= 15268 2876
refl 14721
law 15270
subst 15269 69 4978 14478 15271
= 1 15268
spec 14619 112 14620
subst 15273 14721 14711 15274 15271
subst 15265 14721 15266 15272 15275
subst 15265 15266 14577 15267 15276
refl 15262
law 15278
subst 15264 14711 14577 15277 15279
+ 1 15259
= 15260 15281
refl 15258
law 15283
subst 15282 69 4978 14478 15284
subst 15261 15262 15208 15280 15285
* 112 25
+ 421 326
= 15287 15288
spec 13156 5 13157
spec 15289 5331 15290
subst 15257 15258 15208 15286 15291
refl 15254
law 15293
subst 15256 15248 15208 15292 15294
+ 1 15251
= 15252 15296
= 15250 1
+ 233 14383
* 51 5336
+ 4531 15300
= 15301 1
+ 5 14383
+ 17 15300
= 15304 25
spec 56 5331 1851
refl 15303
law 15307
subst 15305 14383 5331 15306 15308
+ 1 15300
= 15301 15310
refl 15299
law 15312
subst 15311 233 5 5498 15313
subst 15302 15303 5479 15309 15314
spec 13718 5331 13724
subst 15298 15299 5479 15315 15316
refl 15249
law 15318
subst 15297 15247 5479 15317 15319
subst 15253 15254 15209 15295 15320
spec 15186 5479 15187
subst 15207 15249 15209 15321 15322
subst 15207 15209 15057 15246 15323
* 7289 5296
* 5482 5256
= 15326 13798
refl 15325
law 15328
subst 15327 5296 5479 5545 15329
* 1 5256
= 15044 15331
refl 15038
law 15333
subst 15332 168 7289 7334 15334
subst 15046 15325 15204 15330 15335
subst 15046 15204 15057 15324 15336
subst 15046 15057 15048 15203 15337
subst 15046 15048 8985 15054 15338
subst 15045 15038 8985 15339 15334
* 10546 1
= 15341 14919
= 1 15041
= 15041 1
* 584 371
* 15345 8985
* 591 633
* 15347 10546
* 1 10546
= 15348 15349
spec 4994 371 4995
refl 15346
law 15352
subst 15350 15345 8985 15351 15353
= 1 15348
* 15347 1
* 591 643
= 15356 15357
spec 5022 371 5023
spec 15358 8985 15359
subst 15355 15346 15039 15360 15353
subst 15344 15346 14861 15354 15361
refl 15039
law 15363
subst 15343 15039 14861 15362 15364
refl 14862
law 15366
subst 15342 14861 15039 15365 15367
subst 15043 8985 15038 15340 15368
* 5256 1
* 9542 15370
* 15044 2267
= 15371 15372
* 9588 59
* 640 2495
= 15374 15375
all 15376
* 7920 59
* 1016 70
= 15378 15379
all 15380
all 15381
spec 427 168 1851
spec 15382 584 15383
spec 15377 5296 15384
spec 15373 14902 15385
subst 15037 15040 14862 15369 15386
refl 14923
law 15388
subst 15036 14923 14862 15387 15389
refl 14917
law 15391
subst 15035 14862 14923 15390 15392
subst 14922 14925 14908 15033 15393
+ 14914 1
= 14915 15395
refl 14913
law 15397
subst 15396 14860 14863 1851 15398
subst 14916 14917 14908 15394 15399
+ 14895 1
* 10547 15401
+ 14914 15011
= 15402 15403
* 14884 8
+ 14885 15017
= 15405 15406
all 15407
spec 74 8986 1851
spec 15408 14903 15409
spec 15404 1 15410
subst 14911 14913 14908 15400 15411
mp 14909 14910 15412
intro 15413
mp 14901 14905 15414
intro 15415
mp 14893 1851 15416
intro 15417
gen 15418
mp 14866 14882 15419
intro 15420
dne 15421
mp 14859 1851 15422
intro 15423
gen 15424
mp 14779 14850 15425
intro 15426
dne 15427
mp 14776 1851 15428
intro 15429
gen 15430
mp 450 1851 15431
intro 15432
dne 15433
intro 15434
intro 15435
intro 15436
intro 15437
gen 15438
gen 15439
gen 15440
gen 15441
mp 473 14766 15442
intro 15443
* 6397 69
= 15445 1
* 112 83
* 112 69
* 127 15448
= 15449 1
* 112 13255
* 146 148
= 1 15452
spec 6436 70 6442
refl 423
law 15455
subst 15453 423 15451 15454 15456
= 15449 1413
= 15448 1
* 17 148
= 1 15460
= 15460 1
= 15460 70
refl 13255
law 15464
subst 15463 70 1364 14333 15465
subst 15462 14709 14573 14730 15466
subst 15461 13255 14573 15467 15465
* 17 64
= 15083 1
* 1 69
= 15092 59
refl 15471
law 15473
subst 15472 69 4978 14478 15474
* 1364 5
spec 14325 5 14326
* 70 5
= 15100 1364
refl 15478
law 15480
subst 15479 70 1364 14333 15481
= 1 15100
spec 6424 5 14338
subst 15483 15478 15469 15484 15481
subst 15470 15478 15476 15482 15485
subst 15470 15476 15471 15477 15486
subst 15470 15471 14573 15475 15487
= 15448 326
refl 83
law 15490
subst 15489 59 64 14306 15491
subst 15459 15469 14573 15488 15492
subst 15459 14573 13255 15468 15493
refl 15447
law 15495
subst 15458 83 13255 15494 15496
subst 15450 15451 423 15457 15497
spec 13634 59 13635
subst 15446 15447 423 15498 15499
gen 15500
gen 15501
gen 15502
gen 15503
mp 428 15444 15504
intro 15505
spec 410 1 1851
mp 317 15507 1851
* 168 1
* 17 14214
s 15510
= 15509 15511
imp 15512 89
all 15513
imp 15514 89
s 59
* 6 15516
= 15517 414
spec 15513 15516 1851
s 64
* 193 15520
* 1 1
* 1 15522
s 15523
= 15521 15524
subst 1509 5 193 1851 3658
* 6 5
s 15527
* 9221 15528
= 15529 1
+ 15522 15523
+ 15522 15531
+ 15522 15532
+ 1 15533
+ 1 15534
+ 1 15535
+ 51 15536
+ 51 15537
* 193 193
* 193 15539
s 15540
* 6 6
* 6 15542
s 15543
= 1 15544
= 15544 1
+ 15537 51
+ 412 413
+ 412 15548
+ 412 15549
+ 5 15550
+ 5 15551
+ 5 15552
+ 51 15553
+ 15554 51
= 15555 1
+ 15536 51
+ 51 15557
+ 15553 51
+ 51 15559
= 15560 304
= 15559 1
+ 51 15535
+ 1 15563
spec 13754 15535 13756
+ 15535 51
+ 1 15566
+ 15552 51
+ 5 15568
= 15569 8
= 15568 1
+ 51 15534
+ 1 15572
spec 13754 15534 13756
+ 15534 51
+ 1 15575
+ 15551 51
+ 5 15577
= 15578 8
= 15577 1
+ 51 15533
+ 1 15581
spec 13754 15533 13756
+ 15533 51
+ 1 15584
+ 15550 51
+ 5 15586
= 15587 8
= 15586 1
+ 51 15532
+ 15522 15590
+ 412 304
+ 412 1
+ 51 15593
= 15592 15594
+ 14214 8
+ 14214 1
+ 5 15597
= 15596 15598
all 15599
spec 34 15522 1851
spec 15600 51 15601
spec 15595 15532 15602
+ 15532 51
+ 15522 15604
+ 15549 51
+ 412 15606
= 15607 15593
= 15606 1
+ 51 15531
+ 15522 15610
spec 15595 15531 15602
+ 15531 51
+ 15522 15613
+ 15548 51
+ 412 15615
= 15616 15593
= 15615 1
+ 51 15523
+ 15522 15619
spec 15595 15523 15602
+ 15523 51
+ 15522 15622
+ 413 51
+ 412 15624
= 15625 15593
+ 413 1
+ 1 413
= 15627 15628
spec 15 15523 1851
spec 15629 51 15630
refl 15623
law 15632
subst 15626 15622 15619 15631 15633
+ 15548 1
+ 412 15627
= 15635 15636
+ 14214 5
+ 15638 1
= 15639 15596
all 15640
spec 23 15522 1851
spec 15641 15523 15642
spec 15637 51 15643
subst 15618 15623 15620 15634 15644
subst 15618 15620 15610 15621 15645
refl 15614
law 15647
subst 15617 15613 15610 15646 15648
+ 15549 1
+ 412 15635
= 15650 15651
spec 15641 15531 15642
spec 15652 51 15653
subst 15609 15614 15611 15649 15654
subst 15609 15611 15590 15612 15655
refl 15605
law 15657
subst 15608 15604 15590 15656 15658
+ 15550 1
+ 412 15650
= 15660 15661
spec 15641 15532 15642
spec 15662 51 15663
subst 15589 15605 15591 15659 15664
subst 15589 15591 15581 15603 15665
refl 15585
law 15667
subst 15588 15584 15581 15666 15668
+ 15551 1
+ 5 15660
= 15670 15671
spec 22 15533 12295
spec 15672 51 15673
subst 15580 15585 15582 15669 15674
subst 15580 15582 15572 15583 15675
refl 15576
law 15677
subst 15579 15575 15572 15676 15678
+ 15552 1
+ 5 15670
= 15680 15681
spec 22 15534 12295
spec 15682 51 15683
subst 15571 15576 15573 15679 15684
subst 15571 15573 15563 15574 15685
refl 15567
law 15687
subst 15570 15566 15563 15686 15688
+ 15553 1
+ 5 15680
= 15690 15691
spec 22 15535 12295
spec 15692 51 15693
subst 15562 15567 15564 15689 15694
subst 15562 15564 15537 15565 15695
refl 15558
law 15697
subst 15561 15557 15537 15696 15698
+ 15554 1
+ 51 15690
= 15700 15701
spec 14261 15536 14262
spec 15702 51 15703
subst 15556 15558 15538 15699 15704
s 15537
= 1 15555
+ 15537 0
s 15708
+ 15554 0
s 15710
= 15711 193
add0 15537
law 15713
refl 15709
law 15715
subst 15712 15708 15537 15714 15716
addS 15537 0
law 15718
subst 15556 15709 15706 15717 15719
refl 15547
law 15721
subst 15707 15547 15706 15720 15722
= 15544 193
= 15543 1
+ 1 15522
+ 1 15726
+ 51 15727
* 304 15728
+ 5 412
+ 5 15730
+ 51 15731
* 5506 15732
= 15733 1
+ 1 15532
+ 15728 15735
+ 5 15549
+ 15732 15737
= 15738 1
+ 15727 15735
+ 51 15740
+ 15731 15737
+ 51 15742
= 15743 304
= 15742 1
+ 15726 15735
+ 1 15746
+ 15730 15737
+ 5 15748
= 15749 8
= 15748 1
+ 15522 15735
+ 1 15752
+ 412 15737
+ 5 15754
= 15755 8
+ 412 8
+ 5 15593
= 15757 15758
spec 15600 1 15601
spec 15759 15532 15760
refl 15753
law 15762
subst 15756 15752 15534 15761 15763
+ 15730 1
= 15765 15758
spec 22 15522 12295
spec 15766 15735 15767
subst 15751 15753 15535 15764 15768
refl 15747
law 15770
subst 15750 15746 15535 15769 15771
+ 15731 1
+ 5 15765
= 15773 15774
spec 22 15726 12295
spec 15775 15735 15776
subst 15745 15747 15536 15772 15777
refl 15741
law 15779
subst 15744 15740 15536 15778 15780
+ 15732 1
+ 51 15773
= 15782 15783
spec 14261 15727 14262
spec 15784 15735 15785
subst 15739 15741 15537 15781 15786
* 51 15728
* 1 15728
+ 15788 15789
* 51 15732
* 5 15732
+ 15791 15792
= 15793 1
+ 15728 15789
+ 15732 15792
= 15796 15782
= 15792 1
* 1 15727
+ 52 15799
* 5 15731
+ 12346 15801
= 15802 1
+ 1 15799
+ 5 15801
= 15805 8
= 15801 1
* 1 15726
+ 15522 15808
* 5 15730
+ 412 15810
= 15811 15593
* 5 8
+ 412 59
= 15813 15814
spec 73 1 12399
spec 15815 15522 15816
refl 15809
law 15818
subst 15812 15808 15531 15817 15819
spec 15815 15726 15816
subst 15807 15809 15532 15820 15821
refl 15804
law 15823
subst 15806 15799 15532 15822 15824
+ 1 15801
= 15802 15826
refl 15800
law 15828
subst 15827 52 1 12407 15829
subst 15803 15804 15735 15825 15830
spec 12414 15727 12415
subst 15798 15800 15735 15831 15832
refl 15795
law 15834
subst 15797 15789 15735 15833 15835
+ 1 15792
= 15793 15837
= 15791 1
* 51 15727
+ 14380 15840
* 51 15731
+ 14380 15842
= 15843 1
+ 51 15840
+ 51 15842
= 15846 304
= 15842 1
* 51 15726
+ 55 15849
* 51 15730
+ 233 15851
= 15852 1
+ 1 15849
+ 5 15851
= 15855 8
= 15851 1
* 51 15522
+ 55 15858
* 51 412
+ 233 15860
= 15861 1
+ 1 15858
+ 5 15860
= 15864 8
spec 56 15522 1851
refl 15863
law 15867
subst 15865 15858 15522 15866 15868
+ 1 15860
= 15861 15870
refl 15859
law 15872
subst 15871 55 1 2127 15873
subst 15862 15863 15726 15869 15874
spec 13722 1 13723
spec 13721 15522 15876
subst 15857 15859 15726 15875 15877
refl 15854
law 15879
subst 15856 15849 15726 15878 15880
+ 1 15851
= 15852 15882
refl 15850
law 15884
subst 15883 55 1 2127 15885
subst 15853 15854 15727 15881 15886
spec 13721 15726 15876
subst 15848 15850 15727 15887 15888
refl 15845
law 15890
subst 15847 15840 15727 15889 15891
+ 1 15842
= 15843 15893
refl 15841
law 15895
subst 15894 14380 51 14395 15896
subst 15844 15845 15728 15892 15897
spec 14402 15727 14403
subst 15839 15841 15728 15898 15899
refl 15790
law 15901
subst 15838 15788 15728 15900 15902
subst 15794 15795 15736 15836 15903
spec 5510 1 5511
spec 5509 15728 15905
subst 15734 15790 15736 15904 15906
subst 15734 15736 15537 15787 15907
* 304 15539
* 5506 15542
= 15910 5507
= 15542 1
* 304 304
* 5506 5506
= 15914 1
+ 304 15726
spec 14260 15726 14837
* 1 304
+ 14400 15918
* 51 5506
* 5 5506
+ 15920 15921
= 15922 1
+ 304 15918
+ 5506 15921
= 15925 14259
= 15921 1
+ 52 15522
+ 12346 412
+ 1 412
= 15929 15930
refl 15928
law 15932
subst 15931 52 1 12407 15933
spec 12414 1 12415
subst 15927 15928 15726 15934 15935
refl 15924
law 15937
subst 15926 15918 15726 15936 15938
+ 1 15921
= 15922 15940
= 15920 1
+ 14380 233
= 15943 1
+ 51 55
+ 51 233
= 15946 304
refl 15945
law 15948
subst 15947 55 1 2127 15949
+ 1 233
= 15943 15951
refl 14401
law 15953
subst 15952 14380 51 14395 15954
subst 15944 15945 304 15950 15955
spec 14402 1 14403
subst 15942 14401 304 15956 15957
refl 15919
law 15959
subst 15941 14400 304 15958 15960
subst 15923 15924 15916 15939 15961
spec 5509 304 15905
subst 15915 15919 15916 15962 15963
subst 15915 15916 15728 15917 15964
* 304 193
* 5506 6
= 15967 5507
refl 15966
law 15969
subst 15968 193 304 4583 15970
* 1 6
= 15542 15972
refl 15539
law 15974
subst 15973 193 304 4583 15975
subst 15912 15966 15913 15971 15976
subst 15912 15913 15728 15965 15977
refl 15909
law 15979
subst 15911 15539 15728 15978 15980
* 1 15542
= 15543 15982
refl 15540
law 15984
subst 15983 193 304 4583 15985
subst 15725 15909 15729 15981 15986
subst 15725 15729 15537 15908 15987
refl 15541
law 15989
subst 15724 15540 15537 15988 15990
subst 15546 15706 15547 15723 15991
subst 15546 15547 15538 15705 15992
subst 15545 15541 15538 15993 15990
+ 51 304
+ 51 15726
* 15995 15996
+ 51 5506
+ 51 15730
* 15998 15999
= 16000 1
+ 1 15735
+ 51 16002
+ 15996 16003
+ 5 15737
+ 51 16005
+ 15999 16006
= 16007 1
+ 15726 16003
+ 51 16009
+ 15730 16006
+ 51 16011
= 16012 304
= 16011 1
+ 15522 16003
+ 1 16015
+ 412 16006
+ 5 16017
= 16018 8
= 16017 1
+ 15522 16002
+ 51 16021
+ 412 16005
+ 51 16023
= 16024 304
= 16023 1
spec 15759 15735 15760
subst 16026 15753 15535 15764 16027
refl 16022
law 16029
subst 16025 16021 15535 16028 16030
spec 15595 16002 15602
subst 16020 16022 15563 16031 16032
refl 16016
law 16034
subst 16019 16015 15563 16033 16035
spec 15766 16003 15767
subst 16014 16016 15564 16036 16037
subst 16014 15564 15537 15565 16038
refl 16010
law 16040
subst 16013 16009 15537 16039 16041
+ 15999 1
+ 51 15765
= 16043 16044
spec 14261 15726 14262
spec 16045 16003 16046
subst 16008 16010 15538 16042 16047
* 51 15996
* 304 15996
+ 16049 16050
* 51 15999
* 5506 15999
+ 16052 16053
= 16054 1
+ 15996 16050
+ 15999 16053
= 16057 16043
= 16053 1
+ 1 15531
+ 15996 16060
+ 5 15548
+ 15999 16062
= 16063 1
+ 15726 16060
+ 51 16065
+ 15730 16062
+ 51 16067
= 16068 304
= 16067 1
+ 15522 16060
+ 1 16071
+ 412 16062
+ 5 16073
= 16074 8
spec 15759 15531 15760
refl 16072
law 16077
subst 16075 16071 15735 16076 16078
spec 15766 16060 15767
subst 16070 16072 16002 16079 16080
refl 16066
law 16082
subst 16069 16065 16002 16081 16083
spec 16045 16060 16046
subst 16064 16066 16003 16084 16085
* 1 15996
+ 16049 16087
* 5 15999
+ 16052 16089
= 16090 1
+ 15996 16087
+ 15999 16089
= 16093 16043
= 16089 1
+ 52 15808
+ 12346 15810
= 16097 1
+ 1 15808
+ 5 15810
= 16100 8
refl 16099
law 16102
subst 16101 15808 15531 15817 16103
+ 1 15810
= 16097 16105
refl 16096
law 16107
subst 16106 52 1 12407 16108
subst 16098 16099 16060 16104 16109
spec 12414 15726 12415
subst 16095 16096 16060 16110 16111
refl 16092
law 16113
subst 16094 16087 16060 16112 16114
+ 1 16089
= 16090 16116
= 16052 1
+ 14380 15849
+ 14380 15851
= 16120 1
+ 51 15849
+ 51 15851
= 16123 304
refl 16122
law 16125
subst 16124 15849 15726 15878 16126
= 16120 15882
refl 16119
law 16129
subst 16128 14380 51 14395 16130
subst 16121 16122 15996 16127 16131
spec 14402 15726 14403
subst 16118 16119 15996 16132 16133
refl 16088
law 16135
subst 16117 16049 15996 16134 16136
subst 16091 16092 16061 16115 16137
spec 5509 15996 15905
subst 16059 16088 16061 16138 16139
subst 16059 16061 16003 16086 16140
refl 16056
law 16142
subst 16058 16050 16003 16141 16143
+ 1 16053
= 16054 16145
refl 16051
law 16147
subst 16146 16049 15996 16134 16148
subst 16055 16056 16004 16144 16149
* 15998 1
+ 55 5507
= 16151 16152
spec 5510 304 5511
spec 16153 15996 16154
subst 16001 16051 16004 16150 16155
subst 16001 16004 15538 16048 16156
* 193 1
s 16158
* 15995 16159
* 15998 15528
= 16161 16151
= 15528 1
+ 15726 51
+ 15730 51
= 16165 1
+ 51 15522
+ 1 16167
spec 13754 15522 13756
+ 15522 51
+ 1 16170
+ 412 51
+ 5 16172
= 16173 8
= 15593 15930
spec 15 15522 1851
spec 16175 51 16176
refl 16171
law 16178
subst 16174 16170 16167 16177 16179
spec 15766 51 15767
subst 16166 16171 16168 16180 16181
subst 16166 16168 15996 16169 16182
s 15726
= 1 16165
+ 15726 0
s 16186
+ 15730 0
s 16188
= 16189 193
add0 15726
law 16191
refl 16187
law 16193
subst 16190 16186 15726 16192 16194
addS 15726 0
law 16196
subst 16166 16187 16184 16195 16197
refl 16164
law 16199
subst 16185 16164 16184 16198 16200
= 15528 193
= 15527 1
* 304 1
* 5506 5
= 16205 1
+ 55 15522
+ 233 412
= 16208 15930
refl 16207
law 16210
subst 16209 55 1 2127 16211
spec 5509 1 15905
subst 16206 16207 15726 16212 16213
= 15527 64
refl 16158
law 16216
subst 16215 193 304 4583 16217
subst 16203 16204 15726 16214 16218
refl 16159
law 16220
subst 16202 16158 15726 16219 16221
subst 16163 16184 16164 16201 16222
subst 16163 16164 15996 16183 16223
refl 16160
law 16225
subst 16162 16159 15996 16224 16226
* 1 15528
= 15529 16228
s 193
= 9221 1
+ 304 51
+ 5506 51
= 16233 1
+ 51 4554
+ 51 4557
= 16236 304
refl 16235
law 16238
subst 16237 4554 304 4556 16239
spec 14260 51 14837
subst 16234 16235 15995 16240 16241
s 304
= 1 16233
+ 304 0
s 16245
+ 5506 0
s 16247
= 16248 193
add0 304
law 16250
refl 16246
law 16252
subst 16249 16245 304 16251 16253
addS 304 0
law 16255
subst 16234 16246 16243 16254 16256
refl 16232
law 16258
subst 16244 16232 16243 16257 16259
= 9221 193
refl 16230
law 16262
subst 16261 193 304 4583 16263
subst 16231 16243 16232 16260 16264
subst 16231 16232 15995 16242 16265
* 16230 16159
refl 16267
law 16268
subst 16229 16230 15995 16266 16269
subst 15530 16160 15997 16227 16270
subst 15530 15997 15538 16157 16271
subst 15530 15538 15541 15994 16272
subst 15525 193 5 15526 16273
mp 15518 15519 16274
intro 16275
mp 15515 1851 16276
intro 16277
gen 16278
mp 196 15508 16279
intro 16280
dne 16281
intro 16282
gen 16283
mp 420 15506 16284
intro 16285
spec 198 1 1851
imp 317 4668
spec 189 0 1851
spec 16288 1 16289
mp 317 16290 1851
mp 4667 16291 4676
intro 16292
mp 192 16287 16293
intro 16294
gen 16295
mp 411 16286 16296
intro 16297
imp 398 89
all 16299
= 10939 17
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
imp 688 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
* 193 5
spec 388 16311 1851
spec 16310 17 16312
imp 696 89
all 16314
imp 16315 89
spec 16314 1 1851
imp 10946 696
* 453 1
+ 16319 5
= 16320 584
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
imp 8710 16325
imp 16326 89
imp 16327 8719
all 16328
= 391 591
imp 16330 89
all 16331
imp 16332 89
imp 16333 89
imp 257 16334
imp 16335 89
= 591 259
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
imp 257 16341
imp 16342 89
imp 16336 16343
all 16344
all 16345
spec 402 112 1851
spec 16346 17 16347
spec 16329 5 16348
spec 16318 1 16349
mp 398 16350 1851
mp 266 16317 16351
intro 16352
mp 16316 1851 16353
intro 16354
gen 16355
mp 16300 16313 16356
intro 16357
dne 16358
gen 16359
gen 16360
gen 16361
mp 409 16298 16362
intro 16363
mp 397 1851 11085
intro 16365
dne 16366
mp 257 1851 16367
mp 395 1851 1851
intro 16369
intro 16370
mp 397 1851 16371
intro 16372
dne 16373
spec 536 1 1851
= 1 11098
subst 16376 391 127 1851 11108
subst 5040 391 259 11109 16377
mp 260 16375 16378
intro 16379
mp 538 1851 16380
intro 16381
gen 16382
mp 394 16374 16383
intro 16384
dne 16385
mp 263 16368 16386
intro 16387
intro 16388
gen 16389
gen 16390
gen 16391
gen 16392
mp 403 16364 16393
intro 16394
= 377 168
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
imp 375 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
imp 387 16405
all 16406
+ 15509 5
= 16408 0
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
imp 4357 16413
imp 16414 89
imp 16415 89
all 16416
imp 16417 89
ind 387
+ 58 0
= 16420 0
imp 16421 89
all 16422
imp 16423 89
imp 16424 89
imp 308 16425
imp 16426 89
spec 16416 0 1851
mp 308 1851 14781
* 193 0
+ 16430 0
= 16431 0
spec 16422 0 1851
* 6 0
+ 16434 0
= 16435 1
mul0 193
law 16437
add0 16430
law 16439
subst 16436 16430 0 16438 16440
mp 16432 16433 16441
intro 16442
mp 16424 16429 16443
intro 16444
mp 16427 16428 16445
intro 16446
mp 16418 16419 16447
+ 643 5
= 16449 371
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
imp 13892 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
mp 381 1851 1851
intro 16460
intro 16461
mp 383 1851 16462
intro 16463
dne 16464
+ 11143 5
= 16466 633
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
imp 13979 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
= 6 371
imp 16477 89
= 8924 633
imp 16479 89
all 16480
imp 16481 89
+ 643 168
= 16483 371
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
imp 16482 16488
imp 16489 89
spec 16474 6 1851
imp 14814 89
= 8929 5
imp 16493 89
all 16494
imp 16495 89
imp 16492 16496
imp 4387 16497
spec 210 6 1851
spec 16498 371 16499
mp 10269 16500 1851
mp 16478 16501 1851
mp 16482 1851 16502
+ 376 6
= 16504 168
spec 16485 1 1851
+ 640 168
= 16507 1
s 377
s 11130
= 16510 193
refl 16509
law 16512
subst 16511 377 17 1851 16513
addS 376 5
law 16515
subst 16508 16509 168 16514 16516
mp 16505 16506 16517
intro 16518
mp 16487 16503 16519
intro 16520
mp 16490 16491 16521
intro 16522
mp 16476 1851 16523
intro 16524
+ 643 0
= 16526 371
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
imp 11869 16531
imp 16532 89
spec 16474 0 1851
spec 308 112 1851
mp 11869 1851 16535
* 371 193
+ 16537 0
= 16538 168
spec 16528 193 1851
+ 11568 0
= 16541 1
+ 376 371
= 11410 1
+ 64 1
+ 64 168
= 16545 16546
= 1 633
= 1 168
refl 6
law 16550
subst 16549 6 371 1851 16551
refl 371
law 16553
subst 16548 371 6 16552 16554
+ 58 6
refl 16556
law 16557
subst 16547 6 371 16555 16558
subst 16544 16504 168 16517 16559
mulS 371 1
law 16561
add0 16537
law 16563
subst 16542 16537 16543 16562 16564
subst 16542 16543 168 16560 16565
mp 16539 16540 16566
intro 16567
mp 16530 16536 16568
intro 16569
mp 16533 16534 16570
intro 16571
mp 16476 1851 16572
intro 16573
mp 16478 16525 16574
intro 16575
dne 16576
mp 16476 1851 16577
intro 16578
gen 16579
mp 380 16465 16580
intro 16581
dne 16582
intro 16583
mp 383 1851 11301
intro 16585
dne 16586
mp 375 16584 16587
mp 16459 1851 16588
intro 16589
gen 16590
mp 386 1851 16591
intro 16592
dne 16593
intro 16594
gen 16595
mp 16407 16448 16596
gen 16597
mp 389 16395 16598
intro 16599
= 8 371
imp 16601 89
all 16602
imp 16603 89
imp 16604 356
imp 317 16605
all 16606
imp 16607 360
imp 16608 89
imp 16609 89
imp 317 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 368 16615
all 16616
imp 216 89
all 16618
imp 16619 89
imp 16620 356
imp 317 16621
all 16622
imp 16623 200
imp 16624 89
imp 16625 89
imp 317 16626
imp 16627 89
imp 16628 89
all 16629
imp 16630 89
ind 368
= 59 168
imp 16633 89
all 16634
imp 16635 89
imp 16620 16636
imp 317 16637
all 16638
imp 102 89
imp 16639 16640
imp 16641 89
imp 16642 89
imp 308 16643
imp 16644 89
spec 16629 193 1851
= 304 0
imp 16647 89
all 16648
imp 16649 89
spec 181 0 1851
imp 108 317
imp 313 16652
all 16653
spec 125 51 1851
spec 16654 1 16655
spec 16653 0 16656
mp 317 16657 1851
mp 16620 16658 1851
mp 16650 16651 16659
intro 16660
dne 16661
intro 16662
intro 16663
gen 16664
mp 16639 1851 16665
mp 102 16666 10921
intro 16667
mp 16642 16429 16668
intro 16669
mp 16645 16646 16670
intro 16671
mp 16631 16632 16672
= 8 633
imp 16674 89
all 16675
imp 16676 89
imp 16677 356
imp 317 16678
all 16679
imp 707 89
imp 16680 16681
imp 16682 89
imp 16683 89
imp 317 16684
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
* 5 168
= 304 16690
imp 16691 89
all 16692
imp 16693 89
* 17 371
= 59 16695
imp 16696 89
all 16697
imp 16698 89
imp 16604 16699
imp 317 16700
all 16701
= 113 16690
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
imp 16702 16707
imp 16708 89
imp 16709 89
imp 16694 16710
imp 16711 89
spec 16687 15972 1851
= 304 168
imp 16714 89
all 16715
imp 16716 89
spec 324 1 1851
spec 323 6 16718
mp 317 16719 1851
spec 308 5 1851
mp 16717 16720 16721
mp 16694 1851 16722
imp 16549 89
= 70 112
imp 16725 89
all 16726
imp 16727 89
= 70 148
imp 16729 89
all 16730
imp 16731 89
imp 16728 16732
spec 337 1 1851
spec 336 5 16734
spec 16733 168 16735
imp 436 488
imp 317 16737
spec 16738 1 1851
mp 317 16739 1851
spec 339 17 14097
spec 209 168 11663
mp 16604 16742 1851
mp 16724 16743 1851
mp 375 16741 16744
mp 352 16740 16745
mp 356 16736 16746
mp 16699 1851 16747
intro 16748
= 64 16690
spec 16697 5 1851
= 1364 16695
subst 1844 1 168 1851 2075
* 1 371
= 376 16754
spec 66 168 1851
spec 16755 5 16756
subst 16752 168 1 16753 16757
mp 16750 16751 16758
intro 16759
mp 16699 1851 16760
intro 16761
mp 16724 16749 16762
intro 16763
dne 16764
intro 16765
intro 16766
gen 16767
mp 16702 1851 16768
= 8 16690
imp 16770 89
all 16771
imp 16772 89
spec 10058 1 10059
spec 11814 15972 16774
mp 121 16775 1851
spec 347 1 1851
spec 346 6 16777
mp 16717 16778 16721
mp 16773 16776 16779
mp 16706 16769 16780
intro 16781
mp 16709 16723 16782
intro 16783
mp 16712 16713 16784
intro 16785
intro 16786
mp 121 1851 1851
intro 16788
intro 16789
mp 361 1851 16790
intro 16791
dne 16792
mp 121 16787 16793
intro 16794
mp 359 1851 1851
intro 16796
intro 16797
mp 361 1851 16798
intro 16799
dne 16800
mp 359 16795 16801
intro 16802
mp 362 1851 1851
intro 16804
intro 16805
mp 364 1851 16806
intro 16807
dne 16808
mp 362 16803 16809
intro 16810
mp 364 1851 10226
intro 16812
dne 16813
mp 317 16811 16814
intro 16815
mp 365 16816 1851
mp 16689 1851 16817
intro 16818
gen 16819
mp 367 1851 16820
intro 16821
dne 16822
intro 16823
gen 16824
mp 16617 16673 16825
gen 16826
mp 370 16600 16827
intro 16828
+ 12349 1
= 16830 69
imp 16831 89
all 16832
imp 16833 89
= 25 12349
imp 16835 89
all 16836
imp 16837 89
= 113 13143
imp 16839 89
all 16840
imp 16841 89
+ 13143 1
= 16843 5
imp 16844 89
all 16845
imp 16846 89
imp 16847 121
imp 16842 16848
spec 11815 12346 11816
spec 16849 59 16850
= 5 12346
spec 11670 12346 11671
= 1 12349
refl 12346
law 16855
subst 16854 12346 5 7027 16856
mp 16852 16853 16857
mp 16838 16851 16858
= 16843 148
imp 16860 89
all 16861
imp 16862 89
imp 317 16863
imp 13914 16864
= 147 4587
imp 16866 89
all 16867
imp 16868 89
imp 108 16869
imp 11861 16870
all 16871
= 4602 148
imp 16873 89
all 16874
imp 16875 89
imp 108 16876
imp 3284 16877
all 16878
all 16879
spec 157 5 1851
spec 16880 5 16881
spec 16872 51 16882
spec 16865 1 16883
mp 10261 16884 10263
mp 317 16885 1851
mp 16834 16859 16886
intro 16887
gen 16888
gen 16889
mp 348 16829 16890
intro 16891
+ 7316 1
= 16893 4557
imp 16894 89
all 16895
imp 16896 89
= 7367 18
imp 16898 89
all 16899
imp 16900 89
imp 16901 1314
all 16902
spec 166 5 1851
spec 16903 1 16904
spec 164 51 16905
= 169 4557
imp 16907 89
all 16908
imp 16909 89
= 16893 168
imp 16911 89
all 16912
imp 16913 89
+ 5517 1
= 16915 371
imp 16916 89
all 16917
imp 16918 89
= 16915 5
imp 16920 89
all 16921
imp 16922 89
imp 4387 16923
imp 16919 16924
+ 5522 1
= 16926 17
imp 16927 89
all 16928
imp 16929 89
= 16926 5
imp 16931 89
all 16932
imp 16933 89
imp 108 16934
imp 16930 16935
all 16936
spec 125 4557 1851
spec 16937 6 16938
spec 16925 4554 16939
= 4557 6
imp 14817 16923
spec 110 4557 1851
spec 16942 6 16943
subst 16549 6 5506 14830 16551
subst 14817 5506 6 16945 14815
mp 16941 16944 16946
mp 16914 16940 16947
= 7 4557
imp 16949 89
all 16950
imp 16951 89
= 737 168
imp 16953 89
all 16954
imp 16955 89
imp 186 4387
imp 16956 16957
spec 8124 193 8125
spec 16958 4554 16959
mp 173 16960 1851
= 193 4554
spec 4549 4554 4550
subst 4558 4554 304 4556 4574
subst 4548 304 4554 16964 4583
mp 16962 16963 16965
mp 16952 16961 16966
mp 16910 16948 16967
mp 16897 16906 16968
intro 16969
gen 16970
gen 16971
mp 341 16892 16972
intro 16973
= 1413 421
imp 16975 89
all 16976
imp 16977 89
* 112 64
= 16979 69
spec 16976 64 1851
* 127 4978
= 16982 1
* 326 5
* 4587 17
= 16985 1364
refl 16984
law 16987
subst 16986 326 17 1851 16988
= 1 16985
spec 7239 5 7240
subst 16990 16984 16979 16991 16988
subst 16983 16984 69 16989 16992
mp 16980 16981 16993
intro 16994
mp 16978 1851 16995
intro 16996
gen 16997
mp 329 1851 16998
intro 16999
dne 17000
intro 17001
gen 17002
gen 17003
gen 17004
mp 338 16974 17005
intro 17006
+ 14380 1
= 17008 69
imp 17009 89
all 17010
imp 17011 89
= 304 14380
imp 17013 89
all 17014
imp 17015 89
= 17008 5
imp 17017 89
all 17018
imp 17019 89
imp 17020 317
imp 17016 17021
spec 16654 14380 16655
spec 17022 59 17023
= 51 14380
= 51 1
imp 17026 317
spec 110 51 1851
spec 17027 14380 17028
= 1 14380
refl 14380
law 17031
subst 17030 14380 51 14395 17032
mp 17025 17029 17033
mp 17016 17024 17034
= 17008 148
imp 17036 89
all 17037
imp 17038 89
imp 317 17039
imp 565 17040
= 11880 4587
imp 17042 89
all 17043
imp 17044 89
imp 108 17045
imp 432 17046
all 17047
spec 11895 5 11896
spec 17048 51 17049
spec 17041 1 17050
mp 313 17051 1851
mp 317 17052 1851
mp 17012 17035 17053
intro 17054
intro 17055
gen 17056
gen 17057
mp 325 17007 17058
intro 17059
imp 97 308
spec 175 0 1851
spec 17061 1 17062
mp 97 17063 4395
gen 17064
mp 309 17060 17065
intro 17066
= 51 240
imp 17068 89
all 17069
imp 17070 89
imp 17071 89
imp 238 17072
imp 17073 89
= 51 259
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
imp 257 17079
imp 17080 89
s 6413
+ 17082 1
= 17083 273
imp 17084 89
all 17085
imp 17086 89
+ 278 6413
= 51 17088
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
imp 17087 17093
imp 17094 89
imp 17081 17095
imp 251 17096
all 17097
all 17098
imp 17074 89
imp 17099 17100
imp 17101 89
imp 17102 89
imp 17074 17103
imp 17104 89
imp 17105 89
all 17106
imp 17107 89
spec 300 51 1851
s 14380
= 232 17110
imp 17111 89
all 17112
imp 17113 89
* 1 17110
+ 17115 51
= 51 17116
imp 17117 89
all 17118
imp 17119 89
imp 17120 89
imp 17114 17121
imp 17122 89
* 168 51
s 17124
= 7 17125
imp 17126 89
all 17127
imp 17128 89
* 1 17125
+ 17130 5
= 51 17131
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
imp 17129 17136
imp 17137 89
+ 5351 1
* 271 51
s 17140
= 17139 17141
imp 17142 89
all 17143
imp 17144 89
* 1 17141
+ 17146 5331
= 51 17147
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
imp 17145 17152
imp 17153 89
imp 17138 17154
imp 251 17155
all 17156
all 17157
imp 17123 89
imp 17158 17159
imp 17160 89
imp 17161 89
imp 17123 17162
imp 17163 89
spec 17106 51 1851
+ 231 0
= 17166 17110
spec 17112 0 1851
= 17166 1
+ 51 51
= 1 17110
= 17110 1
= 1 17170
= 17170 1
+ 51 0
s 17175
= 17176 193
add0 51
law 17178
refl 17176
law 17180
subst 17177 17175 51 17179 17181
addS 51 0
law 17183
subst 17174 17176 231 17182 17184
refl 17170
law 17186
subst 17173 17170 231 17185 17187
= 17110 193
refl 17110
law 17190
subst 17189 14380 51 14395 17191
subst 17172 231 17170 17188 17192
subst 17171 17110 17170 17193 17191
+ 17170 0
add0 17170
law 17196
= 17166 4560
refl 17166
law 17199
subst 17198 231 17170 17188 17200
subst 17169 17195 17170 17197 17201
subst 17169 17170 17110 17194 17202
mp 17167 17168 17203
intro 17204
mp 17114 1851 17205
* 0 17110
+ 17207 51
= 51 17208
spec 17118 0 1851
= 1 17208
= 17208 1
+ 0 51
spec 3 51 1851
= 17208 4554
= 17207 1
* 0 17170
spec 49 17170 1851
= 17207 48
refl 17207
law 17220
subst 17219 17110 17170 17193 17221
subst 17216 17217 0 17218 17222
refl 17208
law 17224
subst 17215 17207 0 17223 17225
subst 17212 17213 51 17214 17226
subst 17211 17208 51 17227 17225
mp 17209 17210 17228
intro 17229
mp 17120 17206 17230
intro 17231
mp 17123 1851 17232
mp 17158 1851 10325
mp 17123 17234 17232
intro 17235
mp 17161 17233 17236
intro 17237
mp 17164 17165 17238
intro 17239
mp 17108 17109 17240
intro 17241
gen 17242
mp 303 17067 17243
intro 17244
imp 117 89
= 221 220
= 220 6382
= 17 112
imp 17248 17249
imp 14786 17250
= 6382 221
imp 17252 1699
imp 1314 17253
all 17254
spec 226 5 1851
spec 17255 17 17256
spec 17251 1 17257
imp 16681 436
spec 206 17 1851
spec 17259 5 17260
mp 17246 17261 1851
mp 447 17258 17262
* 112 6
= 1 17264
refl 220
law 17266
subst 17265 220 221 1851 17267
mp 17247 17263 17268
subst 1509 5 17 17269 3658
mp 37 1851 17270
intro 17271
= 6382 220
imp 17273 2719
imp 132 17274
* 127 193
= 17276 221
= 127 5
imp 17277 17278
imp 3532 17279
all 17280
spec 226 17 1851
spec 17281 5 17282
spec 17275 1 17283
mp 117 17284 1851
mp 222 17285 1851
mp 37 1851 17286
intro 17287
mp 17246 17272 17288
intro 17289
dne 17290
intro 17291
gen 17292
gen 17293
gen 17294
mp 230 17245 17295
intro 17296
= 15972 0
= 127 128
= 1 5527
refl 5525
law 17301
subst 17300 5525 112 5531 17302
subst 17299 0 1 4676 17303
subst 3264 113 17 1851 17304
intro 17305
= 16545 0
= 12980 0
imp 17308 191
spec 218 64 1851
spec 17309 1 17310
+ 4978 5
= 17312 1
= 1 16690
mulS 1 5
law 17315
refl 15972
law 17317
subst 17314 15972 16545 17316 17318
subst 17313 15972 0 1851 17319
mp 17307 17311 17320
mp 191 17306 17321
intro 17322
+ 17264 15972
+ 17264 0
= 17324 17325
+ 1 16690
= 17327 4560
= 16690 0
imp 17328 17329
+ 1 16695
= 17331 13
= 16695 5
imp 17332 17333
all 17334
spec 46 15972 1851
spec 17335 0 17336
spec 17330 17264 17337
* 127 168
+ 17339 16690
= 17340 1
* 113 6
* 7366 168
= 17343 1
* 17 6
* 112 168
= 17346 1
+ 17339 0
= 1 17348
add0 17264
law 17350
refl 17325
law 17352
subst 17349 17325 17264 17351 17353
= 1 17339
refl 17264
law 17356
subst 17355 17264 17345 1851 17357
subst 17347 17264 17325 17354 17358
* 1 168
= 17343 17360
refl 17342
law 17362
subst 17361 113 17 1851 17363
subst 17344 17345 17325 17359 17364
+ 5331 112
+ 64 17366
+ 1 17367
= 1 17343
* 7317 5506
+ 5 127
* 17371 7289
= 17372 1
+ 1 64
+ 17374 17366
+ 15060 1
+ 5 12980
= 17376 17377
spec 22 64 12295
spec 17378 17366 17379
* 1 5506
* 112 5506
+ 17381 17382
* 5 7289
* 127 7289
+ 17384 17385
= 17386 1
+ 17374 17382
+ 15060 17385
= 17389 17376
= 17385 1
+ 112 5331
spec 5519 5331 5520
+ 13143 148
* 127 51
+ 17395 146
= 17396 1
+ 112 148
+ 127 146
= 17399 128
refl 17398
law 17401
subst 17400 148 5331 5345 17402
= 17396 5496
spec 53 112 1851
refl 17394
law 17406
subst 17404 13143 112 17405 17407
subst 17397 17398 17392 17403 17408
* 127 304
+ 17395 1413
= 17410 17411
spec 15127 51 15128
spec 17412 5 17413
subst 17391 17394 17392 17409 17414
subst 17391 17392 17366 17393 17415
refl 17388
law 17417
subst 17390 17382 17366 17416 17418
+ 1 17385
= 17386 17420
= 17384 1
+ 52 64
+ 12346 4978
+ 1 4978
= 17424 17425
refl 17423
law 17427
subst 17426 52 1 12407 17428
spec 12414 5 12415
subst 17422 17423 17374 17429 17430
refl 17383
law 17432
subst 17421 17381 17374 17431 17433
subst 17387 17388 17375 17419 17434
* 17371 1
+ 59 1413
= 17436 17437
spec 79 112 12425
spec 17438 5506 17439
subst 17373 17383 17375 17435 17440
subst 17373 17375 17368 17380 17441
* 7317 6
* 17371 168
= 17444 17436
refl 17443
law 17446
subst 17445 6 5506 14830 17447
spec 5519 1 5520
subst 17361 113 7317 17449 17363
subst 17344 17443 17370 17448 17450
subst 17344 17370 17368 17442 17451
subst 17369 17342 17368 17452 17363
+ 17366 17374
+ 5336 127
+ 17455 15060
= 17456 1
+ 64 112
+ 1 17458
+ 5331 17459
+ 4978 127
+ 5 17461
+ 5336 17462
= 17463 1
+ 5331 17458
+ 1 17465
+ 5336 17461
+ 5 17467
= 17468 8
+ 5336 12980
+ 4978 5337
= 17470 17471
spec 15233 64 15234
spec 17472 112 17473
refl 17466
law 17475
subst 17469 17465 17367 17474 17476
spec 15233 1 15234
spec 14248 17458 17478
subst 17464 17466 17368 17477 17479
+ 112 17374
+ 5331 17481
+ 127 15060
+ 5336 17483
= 17484 5337
= 17483 1
+ 112 64
+ 1 17487
+ 127 4978
+ 5 17489
= 17490 8
spec 5519 64 5520
refl 17488
law 17493
subst 17491 17487 17458 17492 17494
spec 7350 64 12750
subst 17486 17488 17459 17495 17496
refl 17482
law 17498
subst 17485 17481 17459 17497 17499
+ 17455 1
+ 5336 128
= 17501 17502
+ 869 5
+ 17504 1
= 17505 15229
all 17506
spec 23 5331 1851
spec 17507 112 17508
spec 17503 17374 17509
subst 17457 17482 17460 17500 17510
subst 17457 17460 17368 17480 17511
+ 17366 15972
+ 17455 16690
= 17514 17501
= 16690 1
= 16690 59
subst 17517 6 5506 14830 17318
subst 17516 17381 17374 17431 17518
refl 17513
law 17520
subst 17515 15972 17374 17519 17521
= 17340 17327
= 17339 1
= 17339 1413
subst 17525 6 5506 14830 17357
subst 17524 17382 17366 17416 17526
refl 17324
law 17528
subst 17523 17264 17366 17527 17529
subst 17341 17513 17454 17522 17530
subst 17341 17454 17368 17512 17531
subst 17341 17368 17342 17453 17532
subst 17341 17342 17325 17365 17533
mp 17326 17338 17534
mp 17298 17323 17535
mp 2719 1851 17536
intro 17537
gen 17538
mp 116 1851 17539
intro 17540
dne 17541
intro 17542
intro 17543
gen 17544
gen 17545
gen 17546
mp 227 17297 17547
intro 17548
+ 5 193
= 17550 0
= 193 0
imp 17551 17552
imp 217 17553
all 17554
= 4560 0
imp 17556 1562
ind 217
mp 17557 17558 4030
= 9 0
nz 8
law 17561
s 18
= 17563 1
+ 17 6
= 1 17565
addS 5 1
law 17567
refl 17550
law 17569
subst 17566 17550 9 17568 17570
subst 17564 17550 0 1851 17571
mp 17560 17562 17572
intro 17573
dne 17574
intro 17575
intro 17576
gen 17577
mp 17555 17559 17578
gen 17579
mp 219 17549 17580
intro 17581
spec 8124 1 8125
spec 4389 5 17583
spec 9208 1 9209
mp 108 17585 1851
mp 187 17586 1851
mp 186 17584 17587
mp 204 17588 1851
mp 10306 10307 17589
intro 17590
dne 17591
intro 17592
intro 17593
gen 17594
gen 17595
mp 215 17582 17596
intro 17597
mp 192 16287 1851
spec 1442 1 1851
+ 633 5
= 17601 1
= 1 133
refl 135
law 17604
subst 17603 135 17 1851 17605
subst 1749 17 135 17606 7806
= 17601 128
+ 51 7317
+ 112 193
+ 127 6
= 1 17611
= 17611 1
+ 127 5506
= 17614 1
+ 51 7366
= 17616 304
refl 7346
law 17618
subst 17617 113 7317 17449 17619
+ 127 304
+ 51 128
= 17621 17622
spec 12742 51 12743
spec 17623 1 17624
subst 17615 7346 17609 17620 17625
= 17611 128
refl 17610
law 17628
subst 17627 193 304 4583 17629
subst 17613 7345 17609 17626 17630
subst 17612 17610 17609 17631 17629
+ 5482 1
+ 5484 5
= 17634 1
+ 5484 1
= 17636 17622
spec 14261 112 14262
spec 17637 1 17638
subst 17635 7346 17609 17620 17639
= 17601 13
refl 737
law 17642
subst 17641 371 5482 5541 17643
subst 17602 17633 17609 17640 17644
subst 17602 17609 17610 17632 17645
subst 17608 193 5 15526 17646
subst 17602 135 17 17607 17647
mp 4380 17600 17648
intro 17649
mp 1444 1851 17650
intro 17651
gen 17652
mp 196 17599 17653
intro 17654
dne 17655
mp 4383 1851 17656
intro 17657
= 112 113
subst 17659 0 1 4676 7065
subst 8407 25 5 1851 17660
mp 37 1851 17661
intro 17662
dne 17663
mp 4383 1851 17664
intro 17665
mp 192 17658 17666
intro 17667
dne 17668
mp 4383 1851 17669
intro 17670
gen 17671
mp 107 1851 17672
intro 17673
dne 17674
intro 17675
intro 17676
gen 17677
gen 17678
mp 211 17598 17679
intro 17680
imp 186 89
= 8 168
imp 17683 89
all 17684
imp 17685 89
imp 17682 17686
all 17687
imp 206 17688
all 17689
imp 97 89
imp 17691 16620
all 17692
ind 206
mp 97 1851 4395
intro 17695
dne 17696
intro 17697
gen 17698
mp 17693 17694 17699
= 25 371
imp 17701 89
all 17702
imp 17703 89
spec 175 1 1851
spec 174 17 17705
spec 17259 1 1851
= 634 6
imp 17708 89
all 17709
imp 17710 89
imp 707 17711
spec 175 17 1851
spec 17712 1 17713
mp 121 17714 1851
subst 8121 193 5 15526 17715
mp 4383 1851 17716
intro 17717
mp 360 17707 17718
mp 352 17706 17719
subst 16677 193 5 15526 17720
mp 17704 1851 17721
intro 17722
gen 17723
mp 196 17599 17724
intro 17725
dne 17726
mp 17686 1851 17727
intro 17728
spec 97 6 1851
subst 16604 0 1 4676 17730
mp 17686 1851 17731
intro 17732
mp 192 17729 17733
intro 17734
dne 17735
intro 17736
gen 17737
intro 17738
gen 17739
mp 17690 17700 17740
mp 207 17681 17741
intro 17742
imp 17552 89
= 6 193
imp 17745 89
all 17746
imp 17747 89
imp 17744 17748
imp 198 17749
all 17750
= 0 193
imp 17752 89
all 17753
imp 17754 89
imp 1571 17755
ind 198
dne 3826
intro 17758
mp 17756 17757 17759
= 193 193
spec 17746 1 1851
refl 193
law 17763
mp 17761 17762 17764
intro 17765
intro 17766
intro 17767
gen 17768
mp 17751 17760 17769
mp 199 17743 17770
intro 17771
mp 186 17584 1851
spec 110 1 1851
spec 109 5 17774
subst 1509 5 1 1851 3658
mp 1844 17775 17776
mp 204 17773 17777
mp 10306 10307 17778
intro 17779
intro 17780
gen 17781
gen 17782
mp 190 17772 17783
intro 17784
nz 1
law 17786
= 17550 4562
+ 1 6
= 17789 4560
= 6 0
imp 17790 17791
+ 1 168
= 17793 13
= 168 5
imp 17794 17795
all 17796
spec 46 193 1851
spec 17797 0 17798
spec 17792 5 17799
= 17565 1
= 1 7059
refl 4562
law 17803
subst 17802 4562 5 14820 17804
subst 14799 5 4562 17805 1851
+ 17 5506
= 17807 1
+ 17 304
= 17809 14808
spec 12586 51 12587
spec 17810 1 17811
subst 17808 13753 14796 14806 17812
= 17565 25
subst 17814 193 304 4583 17570
subst 17801 13752 14796 17813 17815
subst 17801 14796 7 14835 17816
subst 17801 7 4562 17806 17817
mp 17788 17800 17818
mp 17552 17787 17819
mp 89 1851 17820
intro 17821
gen 17822
mp 179 1851 17823
intro 17824
dne 17825
intro 17826
gen 17827
mp 182 17785 17828
intro 17829
spec 16954 1 1851
+ 371 5
= 17832 193
= 1 135
refl 25
law 17835
subst 17834 25 5 1851 17836
subst 1509 5 25 17837 3658
= 17832 1
+ 51 42
s 25
s 135
= 1 17842
= 17842 1
+ 42 51
+ 5 112
+ 17846 51
= 17847 1
+ 1 7289
spec 13754 17 13756
+ 1 7316
+ 5 5517
= 17852 8
refl 17851
law 17854
subst 17853 7316 7289 7320 17855
+ 17846 1
= 17857 12584
spec 22 17 12295
spec 17858 51 17859
subst 17848 17851 17849 17856 17860
subst 17848 17849 17840 17850 17861
s 42
= 1 17847
+ 42 0
s 17865
+ 17846 0
s 17867
= 17868 193
add0 42
law 17870
refl 17866
law 17872
subst 17869 17865 42 17871 17873
addS 42 0
law 17875
subst 17848 17866 17863 17874 17876
refl 17845
law 17878
subst 17864 17845 17863 17877 17879
= 17842 193
spec 7318 1 7319
refl 17841
law 17883
subst 17881 25 42 17882 17884
subst 17844 17863 17845 17880 17885
subst 17844 17845 17840 17862 17886
subst 17843 17841 17840 17887 17884
+ 5482 5
= 17889 1
+ 51 135
= 17891 304
refl 14808
law 17893
subst 17892 25 42 17882 17894
= 17633 7346
spec 14261 17 14262
spec 17896 1 17897
subst 17890 14808 17840 17895 17898
= 17832 13
refl 169
law 17901
subst 17900 168 7289 7334 17902
subst 17839 14807 17840 17899 17903
subst 17839 17840 17841 17888 17904
subst 17833 25 5 17838 17905
mp 170 17831 17906
intro 17907
mp 16956 1851 17908
intro 17909
gen 17910
mp 107 1851 17911
intro 17912
dne 17913
intro 17914
gen 17915
gen 17916
mp 176 17830 17917
intro 17918
spec 130 1 1851
+ 113 5
= 17921 18
= 7367 113
= 7366 112
imp 17923 17924
= 9758 8
= 9757 5
imp 17926 17927
all 17928
spec 40 113 1851
spec 17929 17 17930
spec 17925 5 17931
+ 7366 17
= 17933 1
+ 1 17846
+ 133 5
= 1 17936
= 17936 1
+ 7284 5
= 17939 1
+ 5 7317
spec 32 112 12602
+ 17 7366
= 17943 25
refl 12584
law 17945
subst 17944 113 7317 17449 17946
+ 7284 1
+ 17 128
= 17948 17949
spec 12253 112 12254
spec 17950 1 17951
subst 17940 12584 17941 17947 17952
subst 17940 17941 17935 17942 17953
= 17936 13
spec 5519 5 5520
refl 159
law 17957
subst 17955 135 17846 17956 17958
subst 17938 17857 17935 17954 17959
subst 17937 159 17935 17960 17958
+ 7317 5
+ 17371 17
= 17963 1
+ 1 135
+ 5 133
= 17966 8
refl 17965
law 17968
subst 17967 135 17846 17956 17969
+ 17371 1
= 17971 7349
spec 22 112 12295
spec 17972 5 17973
subst 17964 17965 17935 17970 17974
= 17933 42
refl 17921
law 17977
subst 17976 113 7317 17449 17978
subst 17934 17962 17935 17975 17979
subst 17934 17935 159 17961 17980
subst 17934 159 18 1851 17981
mp 17922 17932 17982
mp 114 17920 17983
intro 17984
mp 132 1851 17985
intro 17986
gen 17987
mp 162 1851 17988
intro 17989
dne 17990
intro 17991
gen 17992
gen 17993
gen 17994
mp 167 17919 17995
intro 17996
= 5423 146
imp 17998 89
all 17999
imp 18000 89
= 5435 1123
imp 18002 89
all 18003
imp 18004 89
+ 5331 1413
+ 1123 18006
= 18007 146
spec 18003 18006 1851
+ 5336 64
+ 5282 18010
= 18011 1043
= 1 12141
refl 547
law 18014
subst 18013 547 127 1851 18015
subst 1920 127 547 18016 11101
* 12141 5
+ 5336 18018
+ 5282 18019
* 12141 1
= 18020 18021
= 1 7366
refl 113
law 18024
subst 18023 113 17 1851 18025
subst 1749 17 113 18026 7806
= 18020 1
+ 5331 869
+ 6402 18029
+ 64 18030
* 547 113
* 12141 7366
= 1 18033
= 18033 1
+ 5 267
* 18036 7317
+ 17 584
* 18038 17371
= 18039 1
+ 64 5331
+ 6402 869
+ 18041 18042
+ 4978 5336
+ 922 8653
+ 18044 18045
= 18046 1
+ 5331 18042
+ 64 18048
+ 5336 18045
+ 4978 18050
= 18051 12980
+ 5336 12223
+ 922 5337
= 18053 18054
spec 15233 6402 15234
spec 18055 869 18056
refl 18049
law 18058
subst 18052 18048 18030 18057 18059
+ 18044 1
= 18061 17471
spec 13090 5331 13091
spec 18062 18042 18063
subst 18047 18049 18031 18060 18064
* 5 7317
* 267 7317
+ 18066 18067
* 17 17371
* 584 17371
+ 18069 18070
= 18071 1
+ 18041 18067
+ 18044 18070
= 18074 18061
= 18070 1
+ 1268 1123
+ 4634 5282
= 18078 1
+ 6402 1123
+ 922 5282
= 18081 12223
spec 12811 112 12812
refl 18080
law 18084
subst 18082 1123 869 18083 18085
+ 1 5282
= 18078 18087
refl 18077
law 18089
subst 18088 1268 6402 12813 18090
subst 18079 18080 18042 18086 18091
* 584 8
+ 4634 1643
= 18093 18094
* 591 8
+ 5007 2267
= 18096 18097
all 18098
spec 74 267 1851
spec 18099 1 18100
spec 18095 112 18101
subst 18076 18077 18042 18092 18102
refl 18073
law 18104
subst 18075 18067 18042 18103 18105
+ 1 18070
= 18071 18107
= 18069 1
+ 59 5331
+ 69 5336
= 18111 5338
refl 18110
law 18113
subst 18112 59 64 14306 18114
spec 12363 1 12364
spec 72 112 18116
subst 18109 18110 18041 18115 18117
refl 18068
law 18119
subst 18108 18066 18041 18118 18120
subst 18072 18073 18043 18106 18121
* 18038 1
+ 70 1643
= 18123 18124
* 135 1
+ 326 59
= 18126 18127
all 18128
spec 80 5 1851
spec 18129 267 18130
spec 18125 7317 18131
subst 18040 18068 18043 18122 18132
subst 18040 18043 18031 18065 18133
* 18036 113
* 18038 7366
= 18136 18123
refl 18135
law 18138
subst 18137 113 7317 17449 18139
* 1 7366
= 18033 18141
spec 12455 5 12456
refl 18032
law 18144
subst 18142 547 18036 18143 18145
subst 18035 18135 18037 18140 18146
subst 18035 18037 18031 18134 18147
subst 18034 18032 18031 18148 18145
+ 6402 5331
+ 64 18150
+ 869 18151
+ 922 5336
+ 4978 18153
+ 8653 18154
= 18155 1
+ 869 18150
+ 64 18157
+ 8653 18153
+ 4978 18159
= 18160 12980
= 18159 1
+ 869 5331
+ 6402 18163
+ 8653 5336
+ 922 18165
= 18166 12223
+ 8653 1
+ 1 8653
= 18168 18169
spec 15 869 1851
spec 18170 5331 18171
refl 18164
law 18173
subst 18167 18163 18029 18172 18174
+ 8653 12223
+ 922 18168
= 18176 18177
+ 8680 8
+ 8680 1
+ 5 18180
= 18179 18181
all 18182
spec 34 869 1851
spec 18183 6402 18184
spec 18178 5331 18185
subst 18162 18164 18030 18175 18186
refl 18158
law 18188
subst 18161 18157 18030 18187 18189
+ 8653 12980
+ 4978 18168
= 18191 18192
spec 18183 64 18184
spec 18193 18150 18194
subst 18156 18158 18031 18190 18195
* 547 1
+ 5331 18197
+ 869 18198
+ 8653 18019
= 18200 18168
= 18019 1
+ 64 6402
+ 5331 18203
+ 4978 922
+ 5336 18205
= 18206 1
+ 5331 6402
+ 64 18208
+ 5336 922
+ 4978 18210
= 18211 12980
spec 5339 6402 5340
refl 18209
law 18214
subst 18212 18208 18150 18213 18215
spec 17472 6402 17473
subst 18207 18209 18151 18216 18217
= 18019 5337
= 18018 1
* 18036 1
* 18038 5
= 18222 1
+ 59 1268
+ 69 4634
= 18225 1
+ 64 1268
+ 4978 4634
= 18228 12980
refl 18227
law 18230
subst 18229 1268 6402 12813 18231
= 18225 12817
refl 18224
law 18234
subst 18233 59 64 14306 18235
subst 18226 18227 18203 18232 18236
spec 18125 1 18131
subst 18223 18224 18203 18237 18238
= 18018 64
refl 18197
law 18241
subst 18240 547 18036 18143 18242
subst 18220 18221 18203 18239 18243
refl 18198
law 18245
subst 18219 18197 18203 18244 18246
subst 18202 18204 18151 18218 18247
refl 18199
law 18249
subst 18201 18198 18151 18248 18250
+ 1 18019
= 18020 18252
+ 1123 18198
refl 18254
law 18255
subst 18253 1123 869 18083 18256
subst 18028 18199 18152 18251 18257
subst 18028 18152 18031 18196 18258
subst 18028 18031 18032 18149 18259
subst 18022 113 17 18027 18260
subst 18012 547 127 18017 18261
mp 18008 18009 18262
intro 18263
mp 18005 1851 18264
intro 18265
gen 18266
mp 116 1851 18267
intro 18268
dne 18269
mp 18001 1851 18270
intro 18271
gen 18272
mp 131 1851 18273
intro 18274
dne 18275
intro 18276
intro 18277
gen 18278
gen 18279
gen 18280
gen 18281
mp 158 17997 18282
intro 18283
+ 7281 1
= 18285 133
imp 18286 89
all 18287
imp 18288 89
+ 1126 1
= 18290 7281
imp 18291 89
all 18292
imp 18293 89
+ 7281 8
= 18295 133
spec 18292 8 1851
+ 1126 18
= 18298 7317
+ 12141 1
= 18298 18300
= 18298 1
+ 5 7341
+ 1 18303
+ 547 113
+ 12141 7366
= 1 18306
= 18306 1
+ 18036 7317
+ 18038 17371
= 18310 1
+ 1 7341
+ 5 18312
spec 32 7341 12602
+ 267 7317
+ 5 18315
+ 584 17371
+ 17 18317
= 18318 25
= 18317 1
+ 1 7281
+ 5 1126
= 18322 8
spec 12455 112 12456
refl 18321
law 18325
subst 18323 7281 7341 18324 18326
+ 591 8
+ 5 2221
= 18328 18329
all 18330
spec 34 267 1851
spec 18331 1 18332
spec 7308 112 18333
subst 18320 18321 18312 18327 18334
refl 18316
law 18336
subst 18319 18315 18312 18335 18337
+ 18038 1
+ 17 1592
= 18339 18340
spec 12253 267 12254
spec 18341 7317 18342
subst 18311 18316 18313 18338 18343
subst 18311 18313 18304 18314 18344
+ 18036 113
+ 18038 7366
= 18347 18339
refl 18346
law 18349
subst 18348 113 7317 17449 18350
+ 1 7366
= 18306 18352
refl 18305
law 18354
subst 18353 547 18036 18143 18355
subst 18308 18346 18309 18351 18356
subst 18308 18309 18304 18345 18357
subst 18307 18305 18304 18358 18355
+ 7341 13
+ 127 584
+ 18361 12304
= 18362 1
+ 1 18036
+ 112 18364
+ 5 18038
+ 127 18366
= 18367 1
+ 112 18036
+ 1 18369
+ 127 18038
+ 5 18371
= 18372 8
+ 127 25
= 18374 17949
spec 12742 5 12743
spec 18375 267 18376
refl 18370
law 18378
subst 18373 18369 18303 18377 18379
spec 7350 18036 12750
subst 18368 18370 18304 18380 18381
+ 267 13
+ 112 18383
+ 584 12304
+ 127 18385
= 18386 128
= 18385 1
+ 1 547
+ 5 12141
= 18390 8
refl 18389
law 18392
subst 18391 547 18036 18143 18393
spec 7308 5 18333
subst 18388 18389 18364 18394 18395
refl 18384
law 18397
subst 18387 18383 18364 18396 18398
+ 18361 1
+ 127 1592
= 18400 18401
+ 547 1
= 18403 12739
all 18404
spec 23 112 1851
spec 18405 267 18406
spec 18402 13 18407
subst 18363 18384 18365 18399 18408
subst 18363 18365 18304 18382 18409
+ 7341 8
+ 18361 18
= 18412 18400
refl 18411
law 18414
subst 18413 8 13 12544 18415
+ 1 18
= 18298 18417
refl 18295
law 18419
subst 18418 7281 7341 18324 18420
subst 18302 18411 18360 18416 18421
subst 18302 18360 18304 18410 18422
subst 18302 18304 18305 18359 18423
subst 18301 113 17 18027 18424
subst 18299 547 127 18017 18425
mp 18296 18297 18426
intro 18427
mp 18294 1851 18428
intro 18429
gen 18430
mp 116 1851 18431
intro 18432
dne 18433
mp 18289 1851 18434
intro 18435
gen 18436
mp 131 1851 18437
intro 18438
dne 18439
intro 18440
intro 18441
gen 18442
gen 18443
gen 18444
gen 18445
mp 145 18284 18446
intro 18447
= 7348 17
spec 3282 8 1851
+ 267 18
= 18451 1
= 18451 13
= 1 9757
subst 18454 7366 112 1851 9879
subst 1756 112 7366 18455 5043
+ 1 17371
+ 9757 5
= 1 18458
= 18458 1
+ 10062 5
= 18461 1
+ 5 5518
spec 32 127 12602
+ 17 547
= 18465 25
spec 7297 1 7298
refl 7349
law 18468
subst 18466 128 5518 18467 18469
+ 10062 1
+ 17 1329
= 18471 18472
spec 12253 127 12254
spec 18473 1 18474
subst 18462 7349 18463 18470 18475
subst 18462 18463 18457 18464 18476
= 18458 13
spec 7297 5 7298
refl 7367
law 18480
subst 18478 7366 17371 18479 18481
subst 18460 17971 18457 18477 18482
subst 18459 7367 18457 18483 18481
+ 127 13
+ 267 12304
= 18486 1
+ 5 9757
= 18488 8
refl 18352
law 18490
subst 18489 7366 17371 18479 18491
spec 7309 1 7310
spec 12741 5 18493
subst 18487 18352 18457 18492 18494
= 18451 1329
refl 7348
law 18497
subst 18496 8 13 12544 18498
subst 18452 18485 18457 18495 18499
subst 18452 18457 7367 18484 18500
subst 18453 7366 112 18456 18501
subst 18452 113 17 18027 18502
mp 18449 18450 18503
intro 18504
mp 3284 1851 18505
intro 18506
gen 18507
mp 116 1851 18508
intro 18509
dne 18510
mp 1314 1851 18511
intro 18512
gen 18513
mp 116 1851 18514
intro 18515
dne 18516
intro 18517
intro 18518
gen 18519
gen 18520
gen 18521
mp 126 18448 18522
intro 18523
= 4562 1
spec 106 0 1851
= 7059 1
subst 18527 5 1 1851 14820
mp 18525 18526 18528
intro 18529
intro 18530
gen 18531
gen 18532
mp 111 18524 18533
intro 18534
= 4554 193
spec 100 51 1851
= 1 6
subst 18538 193 304 4583 17764
subst 4559 304 193 18539 4556
mp 18536 18537 18540
intro 18541
gen 18542
mp 103 18535 18543
intro 18544
spec 95 1 1851
spec 3 1 1851
mp 3 18546 18547
intro 18548
gen 18549
mp 98 18545 18550
intro 18551
= 4560 1
spec 90 0 1851
mp 18553 18554 4566
intro 18555
gen 18556
mp 93 18552 18557
intro 18558
* 69 193
* 17 221
= 18560 18561
imp 84 18562
all 18563
* 59 0
* 1 0
* 5 18566
= 18565 18567
ind 84
* 69 0
= 18570 1
* 5 0
* 17 0
= 18573 70
= 1 18572
mul0 1
law 18576
refl 18566
law 18578
subst 18575 18566 0 18577 18579
refl 18572
law 18581
subst 18574 0 18566 18580 18582
= 1 18573
mul0 5
law 18585
subst 18584 18572 0 18586 18582
subst 4667 18572 18567 18583 18587
mul0 59
law 18589
subst 18571 0 18567 18588 18590
mp 18568 18569 18591
* 421 6
= 18593 1
+ 82 69
* 421 5
+ 18596 421
= 18597 1
+ 83 69
+ 15448 421
= 18600 1
+ 59 5
* 17 18602
+ 69 17
* 112 18604
= 18605 326
= 1 17345
mulS 5 1
law 18608
refl 221
law 18610
subst 18607 221 18602 18609 18611
refl 18603
law 18613
subst 18606 18602 221 18612 18614
= 1 18605
+ 69 1
* 112 18617
+ 15448 326
= 18618 18619
spec 13156 59 13157
spec 18620 5 18621
subst 18616 18603 18599 18622 18614
subst 18601 18603 18561 18615 18623
= 18597 14602
refl 18595
law 18626
subst 18625 82 83 1851 18627
subst 18598 18599 18561 18624 18628
mulS 69 1
law 18630
subst 18594 18595 18561 18629 18631
intro 18632
gen 18633
mp 18564 18592 18634
gen 18635
gen 18636
mp 87 18559 18637
intro 18638
+ 112 17
* 18640 5
= 18641 1
* 1 18
* 5 18640
= 18644 1
+ 1364 64
+ 5331 4978
= 18647 1
+ 70 64
+ 148 4978
+ 148 1
= 18650 18651
spec 66 1 1851
spec 65 5 18653
refl 18649
law 18655
subst 18652 64 59 18654 18656
= 18647 17425
spec 65 17 18653
refl 18646
law 18660
subst 18658 1364 70 18659 18661
subst 18648 18649 77 18657 18662
* 5 113
+ 5331 59
= 18664 18665
spec 73 17 12399
spec 18666 5 18667
subst 18645 18646 77 18663 18668
* 18640 1
* 1 18640
= 18670 18671
spec 66 18 1851
spec 18672 1 18673
subst 18642 18643 77 18669 18674
gen 18675
gen 18676
gen 18677
mp 81 18639 18678
intro 18679
* 17 17550
+ 69 220
= 18681 18682
imp 72 18683
all 18684
* 5 4560
+ 59 18572
= 18686 18687
ind 72
* 17 4562
= 18690 1
= 69 1
+ 59 0
+ 69 0
= 18694 18617
refl 18693
law 18696
subst 18695 0 18572 18587 18697
= 1 18694
add0 59
law 18700
subst 18699 18693 59 18701 18697
subst 18692 18693 18687 18698 18702
= 18690 70
refl 18686
law 18705
subst 18704 4560 1 4566 18706
subst 18691 59 18687 18703 18707
mp 18688 18689 18708
* 112 17565
= 18710 1
* 17 9
* 112 17563
= 18713 1
+ 68 17
* 112 18
+ 18716 112
= 18717 1
+ 71 17
+ 421 148
+ 18720 112
= 18721 1
+ 70 17
+ 69 18723
+ 148 112
+ 421 18725
+ 421 1
= 18726 18727
mulS 17 1
law 18729
subst 17265 220 18723 18730 17267
refl 18724
law 18732
subst 18728 18723 220 18731 18733
+ 18720 1
+ 421 18651
= 18735 18736
+ 6397 5
+ 18738 1
+ 6397 8
= 18739 18740
all 18741
spec 23 69 1851
spec 18742 70 18743
spec 18737 17 18744
subst 18722 18724 18682 18734 18745
= 18717 7317
refl 18715
law 18748
subst 18747 68 71 1851 18749
subst 18718 18719 18682 18746 18750
mulS 17 8
law 18752
subst 18714 18715 18682 18751 18753
= 18710 326
refl 18681
law 18756
subst 18755 17550 9 17568 18757
subst 18711 18712 18682 18754 18758
intro 18759
gen 18760
mp 18685 18709 18761
gen 18762
gen 18763
mp 75 18680 18764
intro 18765
= 221 16311
imp 65 18767
all 18768
= 18566 48
ind 65
= 18572 1
* 0 5
= 1 18773
spec 49 1 1851
refl 48
law 18776
subst 18774 48 0 18775 18777
subst 18772 0 48 18778 18577
mp 18770 18771 18779
= 17345 1
= 18604 1
+ 64 5
* 6 17
= 1 18784
spec 62 1 1851
spec 61 5 18786
refl 16311
law 18788
subst 18785 16311 18783 18787 18789
= 18604 42
refl 18602
law 18792
subst 18791 59 64 1851 18793
subst 18782 18783 16311 18790 18794
subst 18781 18602 16311 18795 18609
intro 18796
gen 18797
mp 18769 18780 18798
gen 18799
mp 67 18766 18800
intro 18801
* 6 193
+ 221 193
= 18803 18804
imp 61 18805
all 18806
+ 18566 0
= 16430 18808
ind 61
= 16434 1
+ 18572 0
= 1 18812
add0 18566
law 18814
refl 18808
law 18816
subst 18813 18808 18566 18815 18817
subst 4667 18566 18808 18818 18580
subst 18811 0 18808 18819 16438
mp 18809 18810 18820
* 168 6
= 18822 1
+ 15047 168
= 18824 1
+ 60 6
+ 69 5
+ 18827 168
= 18828 1
+ 60 5
s 18830
+ 18827 17
s 18832
= 18833 1
+ 18602 1
s 18835
+ 18604 5
s 18837
= 18838 1
+ 18602 193
+ 18604 6
= 18841 17789
refl 18840
law 18843
subst 18842 18602 221 18612 18844
= 1 18841
addS 18602 1
law 18847
subst 18846 18840 18836 18848 18844
subst 18839 18840 18804 18845 18849
= 18833 193
+ 18827 1
+ 18617 5
= 18852 18853
+ 517 1
+ 18727 5
= 18855 18856
all 18857
spec 29 59 1851
spec 18858 1 18859
spec 18854 5 18860
refl 18831
law 18862
subst 18851 18830 18835 18861 18863
subst 18834 18836 18804 18850 18864
addS 60 5
law 18866
subst 18829 18831 18804 18865 18867
= 18824 17793
subst 18869 58 60 1851 16558
subst 18825 18826 18804 18868 18870
mulS 6 1
law 18872
subst 18823 16556 18804 18871 18873
intro 18874
gen 18875
mp 18807 18821 18876
gen 18877
mp 63 18802 18878
intro 18879
* 51 193
= 18881 193
imp 56 18882
all 18883
* 51 0
= 18885 0
ind 56
mul0 51
law 18888
mp 18886 18887 18889
* 51 6
= 18891 1
+ 55 51
+ 233 51
= 18894 1
+ 55 0
s 18896
+ 233 0
s 18898
= 18899 1
subst 4576 55 1 1851 4578
= 18899 193
add0 55
law 18903
refl 18897
law 18905
subst 18902 18896 55 18904 18906
subst 18900 4544 193 18901 18907
addS 55 0
law 18909
subst 18895 18897 193 18908 18910
mulS 51 1
law 18912
subst 18892 18893 193 18911 18913
intro 18914
gen 18915
mp 18884 18890 18916
mp 57 18880 18917
intro 18918
= 12346 1
+ 18566 1
+ 18572 5
= 18922 1
= 18922 13
refl 18921
law 18925
subst 18924 18566 0 18577 18926
subst 18923 2 1 18547 18927
mulS 1 0
law 18929
subst 18920 18921 1 18928 18930
gen 18931
mp 54 18919 18932
intro 18933
* 0 193
= 18935 0
imp 49 18936
all 18937
* 0 0
= 18939 0
ind 49
mul0 0
law 18942
mp 18940 18941 18943
* 0 6
= 18945 1
+ 48 0
+ 18773 0
= 18948 1
add0 48
law 18950
subst 18949 48 0 1851 18951
mulS 0 1
law 18953
subst 18946 18947 0 18952 18954
intro 18955
gen 18956
mp 18938 18944 18957
mp 50 18934 18958
intro 18959
= 113 25
imp 18961 2719
= 128 8
imp 18963 17278
all 18964
spec 40 17 1851
spec 18965 5 18966
spec 18962 1 18967
= 135 1
= 17846 1
spec 14 5 4555
subst 18970 13 8 18971 1851
subst 18969 42 8 18972 17882
mp 36 18968 18973
intro 18974
gen 18975
gen 18976
gen 18977
mp 47 18960 18978
intro 18979
+ 17 193
= 18981 17550
imp 18982 37
imp 38 18983
all 18984
= 4562 4560
imp 18986 104
ind 38
subst 18527 4560 1 4566 1851
subst 4674 4562 1 18989 17805
intro 18990
mp 18987 18988 18991
= 17841 9
inj 25 8
law 18994
+ 112 6
= 18996 1
subst 18997 17550 9 17568 1851
= 1 18996
addS 17 1
law 19000
refl 18981
law 19002
subst 18999 18981 17841 19001 19003
subst 17844 18981 9 18998 19004
mp 18993 18995 19005
mp 36 1851 19006
intro 19007
intro 19008
gen 19009
mp 18985 18992 19010
gen 19011
gen 19012
mp 41 18980 19013
intro 19014
+ 112 18
= 19016 1
+ 18640 5
= 19018 1
+ 12304 1
+ 17 112
+ 19021 1
= 19022 13007
spec 12253 17 12254
spec 19023 1 19024
= 19018 13
spec 7318 5 7319
refl 19
law 19028
subst 19026 18 12304 19027 19029
subst 19019 19020 31 19025 19030
= 1 19018
+ 18640 1
= 19033 13006
spec 7369 5 7370
spec 19034 1 19035
subst 19032 19 20 19036 19029
subst 19017 19 31 19031 19037
gen 19038
gen 19039
gen 19040
mp 35 19015 19041
intro 19042
+ 17 13
+ 135 17
= 1 19045
spec 7369 1 7370
spec 12252 5 19047
refl 26
law 19049
subst 19046 26 19044 19048 19050
= 19016 113
refl 20
law 19053
subst 19052 8 13 12544 19054
subst 19017 19044 26 19051 19055
subst 19019 20 26 19056 19036
gen 19057
gen 19058
gen 19059
mp 30 19043 19060
intro 19061
+ 18 193
+ 17 17550
= 19063 19064
imp 21 19065
all 19066
+ 8 0
+ 5 4560
= 19068 19069
ind 21
+ 18 0
= 19072 1
= 18 25
= 1 4562
refl 4560
law 19076
subst 19075 4560 1 4566 19077
refl 8
law 19079
subst 19074 1 4560 19078 19080
add0 8
law 19082
subst 19073 8 19069 19081 19083
mp 19070 19071 19084
+ 18640 6
= 19086 1
s 19
s 19018
= 19089 1
s 20
s 19016
= 19092 1
+ 17 9
+ 112 17563
= 19095 113
refl 19094
law 19097
subst 19096 9 17550 17571 19098
= 1 19095
addS 17 8
law 19101
subst 19100 19094 19091 19102 19098
subst 19093 19094 19064 19099 19103
= 19089 193
refl 19088
law 19106
subst 19105 19 20 1851 19107
subst 19090 19091 19064 19104 19108
addS 18 1
law 19110
subst 19087 19088 19064 19109 19111
intro 19112
gen 19113
mp 19067 19085 19114
gen 19115
gen 19116
mp 24 19062 19117
intro 19118
= 17550 14791
imp 14 19120
all 19121
= 4560 2
ind 14
+ 0 5
= 1 19125
refl 2
law 19127
subst 19126 2 1 18547 19128
subst 18525 1 2 19129 4566
mp 19123 19124 19130
s 13
= 1 14794
spec 11 1 1851
spec 10 5 19134
subst 19133 14791 19132 19135 14841
= 17563 193
refl 9
law 19138
subst 19137 8 13 1851 19139
subst 17564 19132 14791 19136 19140
subst 17801 9 14791 19141 17568
intro 19142
gen 19143
mp 19122 19131 19144
gen 19145
mp 16 19119 19146
intro 19147
+ 6 193
s 17550
= 19149 19150
imp 10 19151
all 19152
+ 193 0
= 19154 4561
ind 10
+ 6 0
= 19157 1
subst 17745 1 4560 19078 17764
add0 193
law 19160
subst 19158 193 4561 19159 19161
mp 19155 19156 19162
+ 168 6
= 19164 1
s 7
s 14797
= 19167 1
s 9
s 17563
= 19170 193
refl 19169
law 19172
subst 19171 9 17550 17571 19173
= 19167 193
refl 19166
law 19176
subst 19175 7 9 1851 19177
subst 19168 19169 19150 19174 19178
addS 6 1
law 19180
subst 19165 19166 19150 19179 19181
intro 19182
gen 19183
mp 19153 19163 19184
gen 19185
mp 12 19148 19186
intro 19187
+ 0 193
= 19189 193
imp 3 19190
all 19191
+ 0 0
= 19193 0
ind 3
add0 0
law 19196
mp 19194 19195 19197
+ 0 6
= 19199 1
s 2
s 19125
= 19202 193
refl 19201
law 19204
subst 19203 2 1 1851 19205
addS 0 1
law 19207
subst 19200 19201 193 19206 19208
intro 19209
gen 19210
mp 19192 19198 19211
mp 4 19188 19212"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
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
    (link Peanis.Theory.pa target part10.rest 7 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))))) :=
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
