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
v n2
= 12 27
imp 28 7
all 29
imp 30 7
v n5
= 32 0
= 13 0
imp 33 34
+ 1 3
v n6
= 36 37
imp 38 7
all 39
imp 40 7
s 11
+ 42 3
v n7
= 43 44
imp 45 7
all 46
imp 47 7
* 37 32
+ 49 3
= 50 44
imp 51 7
imp 48 52
imp 53 7
imp 54 7
all 55
imp 56 7
imp 41 57
imp 58 7
imp 35 59
imp 60 7
v n9
+ 62 3
= 63 1
imp 64 7
all 65
imp 66 7
imp 67 34
* 1 11
s 69
= 4 70
imp 71 7
all 72
imp 73 7
* 3 70
+ 75 1
= 27 76
imp 77 7
all 78
imp 79 7
imp 80 7
imp 74 81
imp 82 7
s 27
+ 84 3
v n10
= 85 86
imp 87 7
all 88
imp 89 7
* 84 5
s 91
= 43 92
imp 93 7
all 94
imp 95 7
* 3 92
+ 97 11
= 13 98
imp 99 7
all 100
imp 101 7
imp 102 7
imp 96 103
imp 104 7
v n14
* 11 106
s 107
+ 108 3
s 84
* 110 5
s 111
= 109 112
imp 113 7
all 114
imp 115 7
* 3 112
+ 117 107
= 13 118
imp 119 7
all 120
imp 121 7
imp 122 7
imp 116 123
imp 124 7
imp 105 125
imp 90 126
all 127
all 128
s 5
+ 130 3
v n8
s 132
* 133 11
s 134
= 131 135
imp 136 7
all 137
imp 138 7
* 3 135
+ 140 5
= 27 141
imp 142 7
all 143
imp 144 7
imp 145 7
imp 139 146
imp 147 7
imp 148 7
imp 129 149
imp 150 7
imp 151 7
imp 83 152
imp 153 7
imp 154 7
all 155
imp 156 7
imp 157 7
all 158
imp 159 7
* 3 11
= 161 37
imp 162 7
imp 160 163
imp 164 7
imp 165 7
all 166
imp 167 7
= 4 62
imp 169 7
all 170
imp 171 7
imp 33 7
* 62 3
= 174 11
imp 175 7
all 176
imp 177 7
imp 178 7
imp 173 179
imp 172 180
imp 181 7
imp 168 182
imp 183 7
imp 184 7
imp 35 185
imp 186 7
imp 187 7
imp 68 188
imp 189 7
imp 190 7
all 191
imp 192 7
= 5 0
imp 67 194
= 44 0
imp 196 194
= 85 62
imp 198 7
all 199
imp 200 7
imp 201 126
all 202
all 203
s 44
* 205 11
s 206
= 131 207
imp 208 7
all 209
imp 210 7
* 3 207
+ 212 5
= 27 213
imp 214 7
all 215
imp 216 7
imp 217 7
imp 211 218
imp 219 7
imp 220 7
imp 204 221
imp 222 7
imp 223 7
imp 83 224
imp 225 7
imp 226 7
all 227
imp 228 7
imp 229 7
all 230
imp 231 7
= 161 132
imp 233 7
imp 232 234
imp 235 7
imp 236 7
all 237
imp 238 7
imp 196 7
imp 240 179
imp 172 241
imp 242 7
imp 239 243
imp 244 7
imp 245 7
imp 197 246
imp 247 7
imp 248 7
imp 195 249
imp 250 7
imp 251 7
all 252
imp 253 7
= 27 0
imp 67 255
= 37 0
imp 257 255
= 85 132
imp 259 7
all 260
imp 261 7
imp 262 126
all 263
all 264
s 37
* 266 11
s 267
= 131 268
imp 269 7
all 270
imp 271 7
* 3 268
+ 273 5
= 27 274
imp 275 7
all 276
imp 277 7
imp 278 7
imp 272 279
imp 280 7
imp 281 7
imp 265 282
imp 283 7
imp 284 7
imp 83 285
imp 286 7
imp 287 7
all 288
imp 289 7
imp 290 7
all 291
imp 292 7
= 161 44
imp 294 7
imp 293 295
imp 296 7
imp 297 7
all 298
imp 299 7
imp 257 7
imp 301 179
imp 172 302
imp 303 7
imp 300 304
imp 305 7
imp 306 7
imp 258 307
imp 308 7
imp 309 7
imp 256 310
imp 311 7
imp 312 7
all 313
imp 314 7
+ 27 3
= 316 5
imp 317 7
all 318
imp 319 7
+ 11 3
= 321 27
imp 320 322
+ 5 3
= 324 27
imp 325 7
all 326
imp 327 7
= 3 0
imp 328 329
imp 330 7
imp 323 331
imp 332 7
= 5 3
imp 333 334
imp 315 335
imp 254 336
imp 193 337
imp 61 338
all 339
all 340
all 341
all 342
all 343
imp 31 344
imp 26 345
all 346
all 347
all 348"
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
+ 127 17
= 128 246
imp 247 89
all 248
imp 249 89
= 25 18
imp 250 251
+ 246 1
= 253 127
imp 254 89
all 255
imp 256 89
imp 257 206
imp 258 89
imp 252 259
imp 260 89
= 1 5
imp 261 262
all 263
all 264
all 265
s 51
+ 267 1
* 51 5
s 269
= 268 270
imp 271 89
all 272
imp 273 89
* 1 270
+ 275 51
= 17 276
imp 277 89
all 278
imp 279 89
imp 280 89
imp 274 281
imp 282 89
= 184 0
imp 284 89
all 285
imp 286 89
* 183 127
s 288
= 7 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 5
= 142 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
v n5
* 5 303
s 304
+ 305 1
s 183
* 307 127
s 308
= 306 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 304
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
imp 302 322
imp 287 323
all 324
all 325
imp 283 89
imp 326 327
imp 328 89
imp 329 89
imp 283 330
imp 331 89
imp 332 89
all 333
imp 334 89
imp 335 89
all 336
imp 337 89
all 338
+ 51 1
= 340 6
imp 341 89
all 342
imp 343 89
all 344
= 340 17
imp 346 89
all 347
imp 348 89
= 340 5
imp 350 89
all 351
imp 352 89
= 340 69
imp 354 89
all 355
imp 356 89
imp 353 357
imp 349 358
all 359
all 360
* 127 1
= 362 17
imp 363 89
all 364
imp 365 89
= 362 69
imp 367 89
all 368
imp 369 89
imp 366 370
all 371
all 372
all 373
imp 188 123
all 375
all 376
= 25 69
imp 378 89
all 379
imp 380 89
imp 353 381
all 382
all 383
= 8 127
imp 385 89
all 386
imp 387 89
= 59 17
imp 389 89
all 390
imp 391 89
imp 388 392
imp 353 393
all 394
imp 136 89
imp 395 396
imp 397 89
imp 398 89
imp 353 399
imp 400 89
imp 401 89
all 402
imp 403 89
all 404
all 405
s 127
= 7 407
imp 408 89
all 409
imp 410 89
* 407 1
+ 412 5
= 413 17
imp 414 89
all 415
imp 416 89
imp 417 89
imp 411 418
imp 419 89
imp 420 89
all 421
imp 422 89
all 423
all 424
* 289 1
+ 426 5
= 427 142
imp 428 89
all 429
imp 430 89
imp 431 89
imp 293 432
imp 433 89
imp 434 302
all 435
all 436
all 437
all 438
imp 302 89
all 440
imp 441 89
all 442
all 443
all 444
imp 353 212
all 446
* 5 5
* 5 448
s 449
= 58 450
imp 451 89
all 452
imp 453 89
imp 353 454
all 455
* 127 17
* 457 59
* 163 70
= 458 459
all 460
all 461
all 462
all 463
= 340 142
imp 465 89
all 466
imp 467 89
= 8 142
imp 469 89
all 470
imp 471 89
= 59 303
imp 473 89
all 474
imp 475 89
imp 472 476
imp 353 477
all 478
= 25 127
imp 480 89
all 481
imp 482 89
= 7 17
imp 484 89
all 485
imp 486 89
* 183 303
s 488
* 489 5
* 407 303
s 491
* 492 1
s 493
= 490 494
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
imp 487 501
imp 483 502
imp 479 503
imp 468 504
all 505
all 506
all 507
all 508
s 70
* 5 510
+ 511 1
* 17 512
s 513
s 69
* 515 510
= 514 516
all 517
all 518
all 519
= 59 127
imp 521 89
all 522
imp 523 89
imp 219 524
imp 353 525
all 526
= 7 127
imp 528 89
all 529
imp 530 89
* 6 142
s 532
* 533 1
* 407 142
s 535
* 536 17
s 537
= 534 538
imp 539 89
all 540
imp 541 89
imp 531 542
all 543
imp 544 89
all 545
imp 546 89
imp 527 547
imp 349 548
all 549
all 550
s 412
+ 457 5
* 552 553
+ 17 554
* 1 553
+ 556 17
* 557 407
+ 558 5
= 555 559
all 560
all 561
all 562
all 563
= 184 536
imp 565 89
all 566
imp 567 89
* 1 536
+ 569 17
= 303 570
imp 571 89
all 572
imp 573 89
imp 574 89
imp 568 575
imp 576 89
* 536 1
= 578 5
imp 579 89
all 580
imp 581 89
+ 303 5
= 583 570
imp 584 89
all 585
imp 586 89
imp 587 89
imp 568 588
imp 589 89
imp 582 590
imp 577 591
all 592
all 593
all 594
all 595
all 596
= 340 127
imp 598 89
all 599
imp 600 89
= 59 142
imp 602 89
all 603
imp 604 89
imp 388 605
imp 353 606
all 607
= 5 570
imp 609 89
all 610
imp 611 89
imp 612 89
imp 568 613
imp 614 89
= 184 303
imp 616 89
all 617
imp 618 89
v n6
* 183 620
s 621
= 7 622
imp 623 89
all 624
imp 625 89
v n7
* 1 622
+ 628 5
= 627 629
imp 630 89
all 631
imp 632 89
imp 633 89
imp 626 634
imp 635 89
= 127 629
imp 637 89
all 638
imp 639 89
imp 640 89
imp 626 641
imp 642 89
imp 636 643
imp 619 644
all 645
all 646
imp 647 89
imp 615 648
imp 649 89
imp 650 89
all 651
imp 652 89
imp 388 653
imp 608 654
imp 601 655
all 656
all 657
all 658
all 659
imp 302 472
all 661
all 662
all 663
all 664
imp 215 487
all 666
all 667
s 142
+ 669 1
s 303
= 670 671
imp 672 89
all 673
imp 674 89
* 669 5
+ 676 127
= 677 303
* 669 1
+ 679 17
= 680 303
imp 681 219
imp 678 682
imp 675 683
all 684
all 685
all 686
all 687
all 688
all 689
= 184 407
imp 691 89
all 692
imp 693 89
+ 412 17
= 695 142
imp 696 89
all 697
imp 698 89
imp 699 89
imp 694 700
imp 701 89
= 413 142
imp 703 89
all 704
imp 705 89
imp 706 89
imp 411 707
imp 708 89
imp 709 119
imp 702 710
all 711
all 712
all 713
all 714
imp 302 434
all 716
all 717
all 718
all 719
= 7 536
imp 721 89
all 722
imp 723 89
+ 569 5
= 303 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 724 730
imp 731 89
imp 732 119
imp 577 733
all 734
all 735
all 736
all 737
all 738
= 143 5
imp 740 89
all 741
imp 742 89
* 183 142
s 744
= 7 745
imp 746 89
all 747
imp 748 89
* 1 745
+ 750 5
= 127 751
imp 752 89
all 753
imp 754 89
imp 755 89
imp 749 756
imp 757 89
imp 636 758
imp 619 759
all 760
all 761
imp 762 89
all 763
imp 764 89
imp 743 765
imp 395 766
imp 353 767
all 768
all 769
all 770
all 771
+ 407 1
s 676
= 773 774
imp 775 89
all 776
imp 777 89
* 1 774
+ 779 127
= 17 780
imp 781 89
all 782
imp 783 89
imp 784 89
imp 778 785
imp 786 89
= 184 620
imp 788 89
all 789
imp 790 89
* 183 627
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n8
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 302
imp 791 808
all 809
all 810
imp 811 89
imp 787 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 817 89
all 818
imp 819 89
all 820
all 821
all 822
all 823
* 183 798
s 825
= 7 826
imp 827 89
all 828
imp 829 89
v n9
* 1 826
+ 832 5
= 831 833
imp 834 89
all 835
imp 836 89
imp 837 89
imp 830 838
imp 839 89
imp 840 636
imp 619 841
all 842
all 843
= 184 127
imp 845 89
all 846
imp 847 89
= 303 751
imp 849 89
all 850
imp 851 89
imp 852 89
imp 749 853
imp 854 89
imp 855 636
imp 848 856
imp 844 857
all 858
all 859
all 860
all 861
all 862
all 863
all 864
* 5 627
s 866
+ 867 1
= 868 309
imp 869 89
all 870
imp 871 89
+ 314 866
= 142 873
imp 874 89
all 875
imp 876 89
imp 877 89
imp 872 878
imp 879 89
imp 302 880
imp 791 881
all 882
all 883
imp 787 89
imp 884 885
imp 886 89
imp 887 89
imp 283 888
imp 889 89
imp 890 89
all 891
imp 892 89
imp 893 89
all 894
imp 895 89
s 620
= 184 897
imp 898 89
all 899
imp 900 89
imp 901 881
all 902
all 903
* 127 303
s 905
+ 906 1
s 669
* 908 5
s 909
= 907 910
imp 911 89
all 912
imp 913 89
* 1 910
+ 915 905
= 17 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 914 921
imp 922 89
imp 923 89
imp 904 924
imp 925 89
imp 926 89
imp 283 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 896 935
all 936
all 937
all 938
imp 896 89
all 940
imp 941 89
all 942
all 943
= 70 5
imp 945 89
all 946
imp 947 89
= 362 5
imp 949 89
all 950
imp 951 89
imp 948 952
imp 366 953
all 954
all 955
all 956
* 5 620
s 958
+ 959 1
= 960 309
imp 961 89
all 962
imp 963 89
+ 314 958
= 142 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 964 970
imp 971 89
imp 302 972
imp 287 973
all 974
all 975
= 773 270
imp 977 89
all 978
imp 979 89
+ 275 127
= 17 981
imp 982 89
all 983
imp 984 89
imp 985 89
imp 980 986
imp 987 89
imp 988 89
imp 976 989
imp 990 89
imp 991 89
imp 283 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
= 1 51
imp 1000 1001
all 1002
all 1003
= 773 910
imp 1005 89
all 1006
imp 1007 89
+ 915 127
= 17 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 1016 89
imp 904 1017
imp 1018 89
imp 1019 89
imp 283 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
= 184 627
imp 1029 89
all 1030
imp 1031 89
* 5 798
s 1033
+ 1034 1
= 1035 309
imp 1036 89
all 1037
imp 1038 89
+ 314 1033
= 142 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1039 1045
imp 1046 89
imp 302 1047
imp 1032 1048
all 1049
all 1050
* 671 5
s 1052
= 773 1053
imp 1054 89
all 1055
imp 1056 89
* 1 1053
+ 1058 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1057 1064
imp 1065 89
imp 1066 89
imp 1051 1067
imp 1068 89
imp 1069 89
imp 283 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
* 1 127
= 5 1079
imp 1080 89
imp 1078 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1028 1086
all 1087
all 1088
all 1089
= 670 1053
imp 1091 89
all 1092
imp 1093 89
+ 1058 142
= 17 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 1102 89
imp 1051 1103
imp 1104 89
imp 1105 89
imp 283 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1078 119
imp 1114 1115
all 1116
all 1117
all 1118
all 1119
* 5 831
s 1121
+ 1122 1
= 1123 309
imp 1124 89
all 1125
imp 1126 89
+ 314 1121
= 142 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1127 1133
imp 1134 89
imp 302 1135
imp 791 1136
all 1137
all 1138
imp 1139 885
imp 1140 89
imp 1141 89
imp 283 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
+ 798 620
= 184 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 1136
all 1156
all 1157
* 303 127
s 1159
+ 1160 1
+ 620 142
s 1162
* 1163 5
s 1164
= 1161 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 1159
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1178 89
imp 1158 1179
imp 1180 89
imp 1181 89
imp 283 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1150 1190
all 1191
all 1192
imp 896 1193
all 1194
all 1195
all 1196
= 184 798
imp 1198 89
all 1199
imp 1200 89
imp 1201 1136
all 1202
all 1203
* 897 5
s 1205
= 670 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 142
= 17 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 89
imp 1204 1220
imp 1221 89
imp 1222 89
imp 283 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1032 1136
all 1232
all 1233
imp 1234 1067
imp 1235 89
imp 1236 89
imp 283 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 948
imp 1231 1246
imp 147 1247
all 1248
all 1249
all 1250
all 1251
all 1252
= 17 0
imp 1254 89
* 457 1
= 1256 163
imp 1257 89
all 1258
imp 1259 89
imp 1260 948
imp 1255 1261
all 1262
all 1263
all 1264
= 268 303
imp 1266 89
all 1267
imp 1268 89
v n10
* 5 1270
s 1271
+ 1272 1
= 1273 309
imp 1274 89
all 1275
imp 1276 89
+ 314 1271
= 142 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1277 1283
imp 1284 89
imp 302 1285
imp 1032 1286
all 1287
all 1288
imp 1289 1067
imp 1290 89
imp 1291 89
imp 283 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
= 64 127
imp 1300 1301
all 1302
* 303 1
= 1304 5
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
= 184 831
imp 1310 89
all 1311
imp 1312 89
imp 1313 1286
all 1314
all 1315
s 627
* 1317 5
s 1318
= 773 1319
imp 1320 89
all 1321
imp 1322 89
* 1 1319
+ 1324 127
= 17 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1323 1330
imp 1331 89
imp 1332 89
imp 1316 1333
imp 1334 89
imp 1335 89
imp 283 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 605
all 1345
= 143 17
imp 1347 89
all 1348
imp 1349 89
imp 1346 1350
imp 1350 1346
imp 1352 89
imp 1351 1353
imp 1354 89
imp 1309 1355
imp 1303 1356
imp 1255 1357
imp 1269 1358
all 1359
all 1360
all 1361
all 1362
all 1363
+ 303 1
= 1365 51
imp 1366 89
all 1367
imp 1368 89
imp 1369 1254
= 127 0
imp 1371 1254
imp 1201 1286
all 1373
all 1374
= 773 1206
imp 1376 89
all 1377
imp 1378 89
+ 1211 127
= 17 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1379 1385
imp 1386 89
imp 1387 89
imp 1375 1388
imp 1389 89
imp 1390 89
imp 283 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
* 1 17
= 1400 142
imp 1401 89
imp 1399 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1371 89
= 1304 17
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1408 1413
imp 1269 1414
imp 1415 89
imp 1407 1416
imp 1417 89
imp 1418 89
imp 1372 1419
imp 1420 89
imp 1421 89
imp 1370 1422
imp 1423 89
imp 1245 1301
imp 1424 1425
all 1426
all 1427
all 1428
all 1429
all 1430
= 143 51
imp 1432 89
all 1433
imp 1434 89
= 5 0
imp 1435 1436
imp 1254 1436
imp 1301 89
imp 1245 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
= 268 142
imp 1445 89
all 1446
imp 1447 89
* 142 1
= 1449 5
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1255 1454
imp 1448 1455
imp 1456 89
imp 1444 1457
imp 1458 89
imp 1459 89
imp 1438 1460
imp 1461 89
imp 1462 89
imp 1437 1463
imp 1464 89
all 1425
imp 1465 1466
all 1467
all 1468
all 1469
all 1470
imp 1465 1456
all 1472
all 1473
all 1474
all 1475
imp 1245 605
all 1477
imp 1465 1478
all 1479
all 1480
all 1481
all 1482
= 128 51
imp 1484 89
all 1485
imp 1486 89
imp 1487 1436
= 0 0
imp 1489 1436
= 64 0
imp 1491 89
imp 1078 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
= 268 127
imp 1498 89
all 1499
imp 1500 89
imp 1489 89
imp 952 89
imp 1502 1503
imp 1501 1504
imp 1505 89
imp 1497 1506
imp 1507 89
imp 1508 89
imp 1490 1509
imp 1510 89
imp 1511 89
imp 1488 1512
imp 1513 89
imp 1514 1436
all 1515
all 1516
all 1517
imp 1465 1437
all 1519
all 1520
all 1521
all 1522
+ 620 1
= 1524 51
imp 1525 89
all 1526
imp 1527 89
imp 1528 1371
= 142 0
imp 1530 1371
v n11
* 5 1532
s 1533
+ 1534 1
= 1535 309
imp 1536 89
all 1537
imp 1538 89
+ 314 1533
= 142 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1539 1545
imp 1546 89
imp 302 1547
imp 1313 1548
all 1549
all 1550
imp 1551 1333
imp 1552 89
imp 1553 89
imp 283 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
= 1079 303
imp 1563 89
imp 1562 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
= 268 620
imp 1570 89
all 1571
imp 1572 89
imp 1530 89
* 620 1
= 1575 127
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1574 1580
imp 1573 1581
imp 1582 89
imp 1569 1583
imp 1584 89
imp 1585 89
imp 1531 1586
imp 1587 89
imp 1588 89
imp 1529 1589
imp 1590 89
imp 1528 1436
imp 1530 1436
imp 1032 1548
all 1594
all 1595
imp 1596 1067
imp 1597 89
imp 1598 89
imp 283 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
= 64 303
imp 1608 89
imp 1607 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
= 1575 5
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1574 1619
imp 1573 1620
imp 1621 89
imp 1614 1622
imp 1623 89
imp 1624 89
imp 1593 1625
imp 1626 89
imp 1627 89
imp 1592 1628
imp 1629 89
= 127 5
imp 1630 1631
imp 1591 1632
all 1633
all 1634
all 1635
all 1636
all 1637
all 1638
imp 1630 89
all 1640
imp 1641 89
= 1 17
imp 1642 1643
all 1644
imp 1465 1645
all 1646
all 1647
all 1648
all 1649
imp 231 89
all 1651
imp 1652 89
imp 1653 206
all 1654
imp 392 392
imp 102 1656
all 1657
imp 1658 89
imp 92 1659
imp 1660 89
imp 1661 89
imp 102 1662
imp 1663 89
all 1664
+ 69 1
= 1666 127
imp 1667 89
imp 531 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 353 1676
all 1677
all 1678
= 1 127
imp 1254 1680
+ 362 5
= 1682 142
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 531 1687
imp 1688 89
imp 601 1689
imp 1690 89
imp 1681 1691
imp 1692 89
imp 1670 1693
all 1694
all 1695
all 1696
all 1697
imp 1436 1643
+ 70 5
= 1700 127
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 487 1705
imp 1706 89
imp 349 1707
imp 1708 89
imp 1699 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
all 1714
all 1715
imp 524 392
imp 605 1717
all 1718
imp 1719 89
imp 392 1720
imp 1721 89
imp 1722 89
imp 524 1723
imp 1724 89
imp 605 392
imp 524 1726
all 1727
imp 1728 89
imp 524 1729
imp 1730 89
imp 1731 89
imp 392 1732
imp 1733 89
imp 1725 1734
all 1735
all 1736
all 1737
= 362 18
imp 1739 89
all 1740
imp 1741 89
imp 1742 952
imp 366 1743
all 1744
all 1745
all 1746
imp 1742 366
imp 952 1748
all 1749
all 1750
all 1751
+ 17 163
+ 0 362
= 1753 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 948
all 1762
all 1763
* 303 5
+ 142 1765
+ 127 1304
= 1766 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
+ 127 1765
+ 17 1304
= 1775 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
= 1766 1776
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1783 1790
imp 1774 1791
all 1792
all 1793
all 1794
all 1795
* 142 5
+ 127 1797
+ 17 1449
= 1798 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
+ 17 1797
+ 127 1449
= 1807 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1806 1815
all 1816
all 1817
all 1818
= 1449 127
imp 1820 89
all 1821
imp 1822 89
imp 1806 1783
imp 1823 1824
all 1825
all 1826
all 1827
all 1828
imp 948 1761
all 1830
all 1831
imp 476 392
imp 605 1833
all 1834
imp 1835 89
imp 605 1836
imp 1837 89
imp 1838 89
imp 524 1839
imp 1840 89
imp 524 1833
all 1842
imp 1843 89
imp 605 1844
imp 1845 89
imp 1846 89
imp 392 1847
imp 1848 89
imp 1841 1849
imp 1774 1850
all 1851
all 1852
all 1853
all 1854
= 7 142
imp 1856 89
all 1857
imp 1858 89
+ 457 1
= 1860 142
imp 1861 89
imp 1859 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 601 1867
imp 1868 89
imp 1438 1869
imp 1870 89
imp 1670 1871
all 1872
all 1873
all 1874
all 1875
imp 1436 206
imp 349 1673
imp 1878 89
imp 1877 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
all 1884
all 1885
= 773 303
imp 1887 89
all 1888
imp 1889 89
* 142 127
+ 1891 17
= 1892 303
imp 1893 89
imp 1890 1894
imp 1895 89
= 7 303
imp 1897 89
all 1898
imp 1899 89
+ 1797 1
= 1901 303
imp 1902 89
imp 1900 1903
imp 1904 89
= 17 1
imp 1906 89
imp 1631 1907
imp 1908 89
imp 1905 1909
imp 1896 1910
all 1911
all 1912
all 1913
all 1914
all 1915
all 1916
imp 1693 1670
imp 1871 1918
imp 601 1919
all 1920
all 1921
all 1922
all 1923
imp 1693 1667
imp 1871 1925
all 1926
all 1927
all 1928
all 1929
+ 142 362
= 1753 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1711 1938
all 1939
all 1940
all 1941
= 5 17
imp 1371 1943
= 184 142
imp 1945 89
all 1946
imp 1947 89
+ 1449 17
= 1949 127
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1948 1954
imp 1955 89
imp 468 1956
imp 1957 89
imp 1944 1958
imp 1959 89
imp 476 1726
all 1961
imp 1962 89
imp 524 1963
imp 1964 89
imp 1965 89
imp 605 1966
imp 1967 89
imp 1849 1968
imp 1960 1969
all 1970
all 1971
all 1972
all 1973
imp 1725 89
all 1975
imp 1976 89
imp 483 1977
all 1978
all 1979
all 1980
all 1977
all 1982
imp 948 1260
all 1984
all 1985
all 1986
= 362 303
imp 1988 89
all 1989
imp 1990 89
= 362 142
imp 1992 89
all 1993
imp 1994 89
= 59 620
imp 1996 89
all 1997
imp 1998 89
imp 476 605
imp 1999 2000
all 2001
imp 2002 89
imp 1995 2003
imp 2004 89
imp 2005 89
imp 1991 2006
imp 2007 89
* 17 303
= 59 2009
imp 2010 89
all 2011
imp 2012 89
* 17 142
= 59 2014
imp 2015 89
all 2016
imp 2017 89
* 17 127
= 59 2019
imp 2020 89
all 2021
imp 2022 89
imp 2018 2023
imp 2013 2024
imp 2008 2025
all 2026
all 2027
all 2028
all 2029
all 2030
imp 119 948
all 2032
all 2033
imp 392 1001
imp 524 2035
all 2036
= 55 17
imp 2038 89
all 2039
imp 2040 89
= 59 51
imp 2042 89
all 2043
imp 2044 89
imp 392 2045
imp 524 2046
all 2047
imp 2048 89
imp 97 2049
imp 2050 89
imp 2051 89
imp 2041 2052
imp 2053 89
imp 2037 2054
all 2055
all 2056
imp 524 1001
imp 392 2058
all 2059
= 59 457
imp 2061 89
all 2062
imp 2063 89
imp 2064 524
imp 524 2064
imp 2066 89
imp 2065 2067
imp 2068 89
imp 2060 2069
all 2070
all 2071
all 2072
imp 605 1001
imp 392 2074
all 2075
imp 2064 392
imp 392 2064
imp 2078 89
imp 2077 2079
imp 2080 89
imp 2076 2081
all 2082
all 2083
all 2084
imp 1001 89
imp 2086 1680
imp 605 2087
all 2088
imp 2089 89
imp 1501 2090
imp 2091 89
imp 366 89
imp 370 89
imp 1503 2094
imp 2093 2095
imp 2092 2096
all 2097
all 2098
all 2099
= 268 627
imp 2101 89
all 2102
imp 2103 89
= 59 798
imp 2105 89
all 2106
imp 2107 89
= 1 627
imp 2086 2109
imp 2108 2110
all 2111
imp 2112 89
imp 2104 2113
imp 2114 89
= 303 0
imp 2116 89
+ 627 1
= 2118 51
imp 2119 89
all 2120
imp 2121 89
imp 2122 1371
imp 2116 1371
v n12
* 5 2125
s 2126
+ 2127 1
= 2128 309
imp 2129 89
all 2130
imp 2131 89
+ 314 2126
= 142 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 302 2140
imp 1313 2141
all 2142
all 2143
imp 2144 1333
imp 2145 89
imp 2146 89
imp 283 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
= 1400 620
imp 2156 89
imp 2155 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
* 627 1
= 2163 17
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2117 2168
imp 2104 2169
imp 2170 89
imp 2162 2171
imp 2172 89
imp 2173 89
imp 2124 2174
imp 2175 89
imp 2176 89
imp 2123 2177
imp 2178 89
imp 2122 1254
imp 1530 1254
imp 1201 2141
all 2182
all 2183
imp 2184 1388
imp 2185 89
imp 2186 89
imp 283 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 1609
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
= 2163 5
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 1574 2205
imp 2104 2206
imp 2207 89
imp 2200 2208
imp 2209 89
imp 2210 89
imp 2181 2211
imp 2212 89
imp 2213 89
imp 2180 2214
imp 2215 89
= 246 0
imp 2122 2217
* 303 142
= 2219 0
imp 2220 2217
+ 831 798
= 184 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 2141
all 2227
all 2228
+ 627 620
s 2230
* 2231 5
s 2232
= 773 2233
imp 2234 89
all 2235
imp 2236 89
* 1 2233
+ 2238 127
= 17 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2237 2244
imp 2245 89
imp 2246 89
imp 2229 2247
imp 2248 89
imp 2249 89
imp 283 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
* 1 69
* 620 303
= 2259 2260
imp 2261 89
imp 2258 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2220 89
= 2163 69
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2268 2273
imp 2104 2274
imp 2275 89
imp 2267 2276
imp 2277 89
imp 2278 89
imp 2221 2279
imp 2280 89
imp 2281 89
imp 2218 2282
imp 2283 89
imp 2216 2284
imp 2179 2285
imp 1574 2286
imp 2117 2287
imp 2115 2288
all 2289
all 2290
all 2291
all 2292
all 2293
all 2294
all 2295
imp 1436 89
imp 2220 1371
= 64 2260
imp 2299 89
imp 2155 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2268 2205
imp 2104 2306
imp 2307 89
imp 2305 2308
imp 2309 89
imp 2310 89
imp 2298 2311
imp 2312 89
imp 2313 89
imp 2123 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2116 1254
= 64 620
imp 2321 89
imp 2195 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2117 2205
imp 2104 2328
imp 2329 89
imp 2327 2330
imp 2331 89
imp 2332 89
imp 2320 2333
imp 2334 89
imp 2335 89
imp 2180 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2122 1436
imp 1032 2141
all 2343
all 2344
imp 2345 1067
imp 2346 89
imp 2347 89
imp 283 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 1609
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 2208
imp 2362 89
imp 2363 89
imp 1593 2364
imp 2365 89
imp 2366 89
imp 2342 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
= 17 8
imp 2372 2373
imp 2341 2374
imp 2319 2375
all 2376
all 2377
all 2378
imp 207 2379
imp 2297 2380
imp 2092 2381
all 2382
all 2383
all 2384
= 48 5
imp 2386 89
all 2387
imp 2388 89
imp 2389 206
all 2390
imp 1254 206
+ 163 1
= 2393 142
imp 2394 89
imp 1859 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 601 2400
imp 2401 89
imp 2392 2402
imp 2403 89
imp 2404 119
imp 1871 2405
all 2406
all 2407
all 2408
all 2409
imp 1514 89
all 2411
imp 2412 89
imp 2413 206
all 2414
all 2415
= 1666 0
imp 2417 89
imp 531 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 349 2423
imp 2424 89
imp 1877 2425
imp 2426 89
imp 2427 206
all 2428
all 2429
imp 483 216
imp 132 206
imp 2432 89
imp 2431 2433
imp 2434 89
imp 2435 2432
all 2436
all 2437
all 2438
= 620 0
imp 2440 89
= 127 1
hyp
= 1575 627
imp 2444 89
all 2445
= 142 5
+ 127 303
= 128 2448
imp 2449 89
all 2450
imp 2451 89
+ 17 142
= 18 2453
imp 2452 2454
+ 2448 1
= 2456 127
imp 2457 89
all 2458
imp 2459 89
imp 2460 1436
imp 2461 89
imp 2455 2462
imp 2463 89
+ 142 620
= 143 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 2449
+ 2465 1
= 2471 142
imp 2472 89
all 2473
imp 2474 89
imp 2475 206
imp 2476 89
imp 2470 2477
imp 2478 89
= 1 303
imp 2479 2480
+ 303 17
= 1365 2482
imp 2483 89
all 2484
imp 2485 89
+ 142 5
= 143 2487
imp 2486 2488
+ 2482 1
= 2490 303
imp 2491 89
all 2492
imp 2493 89
imp 2494 206
imp 2495 89
imp 2489 2496
imp 2497 89
imp 2498 262
all 2499
spec 265 17 2443
spec 2500 142 2501
spec 2481 5 2502
= 246 1
imp 743 2504
imp 472 1254
imp 2506 89
imp 2505 2507
imp 2508 89
+ 1270 1
= 2510 51
imp 2511 89
all 2512
imp 2513 89
imp 2514 2116
imp 2440 2116
= 184 1532
imp 2517 89
all 2518
imp 2519 89
v n15
* 5 2521
s 2522
+ 2523 1
= 2524 309
imp 2525 89
all 2526
imp 2527 89
+ 314 2522
= 142 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 2528 2534
imp 2535 89
imp 302 2536
imp 2520 2537
all 2538
all 2539
s 831
* 2541 5
s 2542
= 773 2543
imp 2544 89
all 2545
imp 2546 89
* 1 2543
+ 2548 127
= 17 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2547 2554
imp 2555 89
imp 2556 89
imp 2540 2557
imp 2558 89
imp 2559 89
imp 283 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
= 64 627
imp 2569 89
imp 2568 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
= 268 1270
imp 2576 89
all 2577
imp 2578 89
* 1270 1
= 2580 5
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2441 2585
imp 2579 2586
imp 2587 89
imp 2575 2588
imp 2589 89
imp 2590 89
imp 2516 2591
imp 2592 89
imp 2593 89
imp 2515 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2514 1371
= 627 0
imp 2601 1371
imp 1313 2537
all 2603
all 2604
imp 2605 1333
imp 2606 89
imp 2607 89
imp 283 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
= 64 798
imp 2617 89
imp 2616 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2601 89
imp 2624 2585
imp 2579 2625
imp 2626 89
imp 2623 2627
imp 2628 89
imp 2629 89
imp 2602 2630
imp 2631 89
imp 2632 89
imp 2600 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2514 1530
* 627 620
= 2640 0
imp 2641 1530
= 184 1270
imp 2643 89
all 2644
imp 2645 89
imp 2646 2537
all 2647
all 2648
s 798
* 2650 5
s 2651
= 773 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 127
= 17 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
imp 2665 89
imp 2649 2666
imp 2667 89
imp 2668 89
imp 283 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
* 798 627
= 64 2678
imp 2679 89
imp 2677 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2641 89
imp 2686 2585
imp 2579 2687
imp 2688 89
imp 2685 2689
imp 2690 89
imp 2691 89
imp 2642 2692
imp 2693 89
imp 2694 89
imp 2639 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
+ 1532 1
= 2701 51
imp 2702 89
all 2703
imp 2704 89
imp 2705 2116
= 2678 0
imp 2707 2116
v n16
* 5 2709
s 2710
+ 2711 1
= 2712 309
imp 2713 89
all 2714
imp 2715 89
+ 314 2710
= 142 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2716 2722
imp 2723 89
imp 302 2724
imp 2520 2725
all 2726
all 2727
imp 2728 2557
imp 2729 89
imp 2730 89
imp 283 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
* 831 798
= 64 2740
imp 2741 89
imp 2739 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
= 268 1532
imp 2748 89
all 2749
imp 2750 89
imp 2707 89
* 1532 1
= 2753 5
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2752 2758
imp 2751 2759
imp 2760 89
imp 2747 2761
imp 2762 89
imp 2763 89
imp 2708 2764
imp 2765 89
imp 2766 89
imp 2706 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2705 1530
= 798 0
imp 2774 1530
imp 2646 2725
all 2776
all 2777
imp 2778 2666
imp 2779 89
imp 2780 89
imp 283 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
= 64 831
imp 2790 89
imp 2789 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2774 89
imp 2797 2758
imp 2751 2798
imp 2799 89
imp 2796 2800
imp 2801 89
imp 2802 89
imp 2775 2803
imp 2804 89
imp 2805 89
imp 2773 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2705 1436
imp 2601 1436
imp 1032 2725
all 2814
all 2815
imp 2816 1067
imp 2817 89
imp 2818 89
imp 283 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 2618
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2624 2758
imp 2751 2833
imp 2834 89
imp 2832 2835
imp 2836 89
imp 2837 89
imp 2813 2838
imp 2839 89
imp 2840 89
imp 2812 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
= 142 128
imp 2846 2847
imp 2811 2848
imp 2772 2849
+ 2125 1
= 2851 51
imp 2852 89
all 2853
imp 2854 89
imp 2855 2440
= 2740 0
imp 2857 2440
= 184 2125
imp 2859 89
all 2860
imp 2861 89
v n17
* 5 2863
s 2864
+ 2865 1
= 2866 309
imp 2867 89
all 2868
imp 2869 89
+ 314 2864
= 142 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 2870 2876
imp 2877 89
imp 302 2878
imp 2862 2879
all 2880
all 2881
s 1270
* 2883 5
s 2884
= 773 2885
imp 2886 89
all 2887
imp 2888 89
* 1 2885
+ 2890 127
= 17 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2889 2896
imp 2897 89
imp 2898 89
imp 2882 2899
imp 2900 89
imp 2901 89
imp 283 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
* 1270 831
= 64 2911
imp 2912 89
imp 2910 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
= 268 2125
imp 2919 89
all 2920
imp 2921 89
imp 2857 89
* 2125 1
= 2924 5
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2923 2929
imp 2922 2930
imp 2931 89
imp 2918 2932
imp 2933 89
imp 2934 89
imp 2858 2935
imp 2936 89
imp 2937 89
imp 2856 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2855 1254
= 831 0
imp 2945 1254
imp 1201 2879
all 2947
all 2948
imp 2949 1388
imp 2950 89
imp 2951 89
imp 283 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
= 64 1270
imp 2961 89
imp 2960 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2945 89
imp 2968 2929
imp 2922 2969
imp 2970 89
imp 2967 2971
imp 2972 89
imp 2973 89
imp 2946 2974
imp 2975 89
imp 2976 89
imp 2944 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2855 1436
imp 2774 1436
imp 1032 2879
all 2985
all 2986
imp 2987 1067
imp 2988 89
imp 2989 89
imp 283 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 2791
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 2797 2929
imp 2922 3004
imp 3005 89
imp 3003 3006
imp 3007 89
imp 3008 89
imp 2984 3009
imp 3010 89
imp 3011 89
imp 2983 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
= 303 8
imp 3017 3018
imp 2982 3019
imp 2943 3020
all 3021
v n13
+ 3023 1
= 3024 51
imp 3025 89
all 3026
imp 3027 89
imp 3028 1371
= 2911 0
imp 3030 1371
v n18
* 5 3032
s 3033
+ 3034 1
= 3035 309
imp 3036 89
all 3037
imp 3038 89
+ 314 3033
= 142 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 3039 3045
imp 3046 89
imp 302 3047
imp 1313 3048
all 3049
all 3050
imp 3051 1333
imp 3052 89
imp 3053 89
imp 283 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
* 1532 1270
= 64 3063
imp 3064 89
imp 3062 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
= 268 3023
imp 3071 89
all 3072
imp 3073 89
imp 3030 89
* 3023 1
= 3076 5
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3075 3081
imp 3074 3082
imp 3083 89
imp 3070 3084
imp 3085 89
imp 3086 89
imp 3031 3087
imp 3088 89
imp 3089 89
imp 3029 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3028 1254
= 1270 0
imp 3097 1254
imp 1201 3048
all 3099
all 3100
imp 3101 1388
imp 3102 89
imp 3103 89
imp 283 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
= 64 1532
imp 3113 89
imp 3112 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3097 89
imp 3120 3081
imp 3074 3121
imp 3122 89
imp 3119 3123
imp 3124 89
imp 3125 89
imp 3098 3126
imp 3127 89
imp 3128 89
imp 3096 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3028 1436
imp 2945 1436
imp 1032 3048
all 3137
all 3138
imp 3139 1067
imp 3140 89
imp 3141 89
imp 283 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 2962
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 2968 3081
imp 3074 3156
imp 3157 89
imp 3155 3158
imp 3159 89
imp 3160 89
imp 3136 3161
imp 3162 89
imp 3163 89
imp 3135 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 2373
imp 3134 3170
imp 3095 3171
all 3172
all 3173
= 268 831
imp 3175 89
all 3176
imp 3177 89
= 59 1270
imp 3179 89
all 3180
imp 3181 89
= 1 831
imp 2086 3183
imp 3182 3184
all 3185
imp 3186 89
imp 3178 3187
imp 3188 89
= 59 1532
imp 3190 89
all 3191
imp 3192 89
= 1 1270
imp 2086 3194
imp 3193 3195
all 3196
imp 3197 89
imp 2579 3198
imp 3199 89
v n14
+ 3201 1
= 3202 51
imp 3203 89
all 3204
imp 3205 89
imp 3206 1371
* 1532 142
= 3208 0
imp 3209 1371
v n19
* 5 3211
s 3212
+ 3213 1
= 3214 309
imp 3215 89
all 3216
imp 3217 89
+ 314 3212
= 142 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3218 3224
imp 3225 89
imp 302 3226
imp 1313 3227
all 3228
all 3229
imp 3230 1333
imp 3231 89
imp 3232 89
imp 283 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
* 2125 303
= 64 3242
imp 3243 89
imp 3241 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
= 268 3201
imp 3250 89
all 3251
imp 3252 89
imp 3209 89
* 3201 1
= 3255 5
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3254 3260
imp 3253 3261
imp 3262 89
imp 3249 3263
imp 3264 89
imp 3265 89
imp 3210 3266
imp 3267 89
imp 3268 89
imp 3207 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3206 1254
= 1532 0
imp 3276 1254
imp 1201 3227
all 3278
all 3279
imp 3280 1388
imp 3281 89
imp 3282 89
imp 283 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
= 64 2125
imp 3292 89
imp 3291 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3276 89
imp 3299 3260
imp 3253 3300
imp 3301 89
imp 3298 3302
imp 3303 89
imp 3304 89
imp 3277 3305
imp 3306 89
imp 3307 89
imp 3275 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3206 1436
imp 1032 3227
all 3315
all 3316
imp 3317 1067
imp 3318 89
imp 3319 89
imp 283 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 1609
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 1574 3260
imp 3253 3334
imp 3335 89
imp 3333 3336
imp 3337 89
imp 3338 89
imp 1593 3339
imp 3340 89
imp 3341 89
imp 3314 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 2373
imp 3313 3348
imp 3274 3349
all 3350
all 3351
all 3352
imp 207 3353
imp 2624 3354
imp 3200 3355
= 59 2125
imp 3357 89
all 3358
imp 3359 89
= 1 1532
imp 2086 3361
imp 3360 3362
all 3363
imp 3364 89
imp 2751 3365
imp 3366 89
+ 2521 1
= 3368 51
imp 3369 89
all 3370
imp 3371 89
imp 3372 1371
v n20
* 5 3374
s 3375
+ 3376 1
= 3377 309
imp 3378 89
all 3379
imp 3380 89
+ 314 3375
= 142 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 3381 3387
imp 3388 89
imp 302 3389
imp 1313 3390
all 3391
all 3392
imp 3393 1333
imp 3394 89
imp 3395 89
imp 283 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 2300
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
= 268 2521
imp 3410 89
all 3411
imp 3412 89
* 2521 1
= 3414 5
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 2268 3419
imp 3413 3420
imp 3421 89
imp 3409 3422
imp 3423 89
imp 3424 89
imp 2298 3425
imp 3426 89
imp 3427 89
imp 3373 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3372 1254
imp 1201 3390
all 3435
all 3436
imp 3437 1388
imp 3438 89
imp 3439 89
imp 283 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 2322
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 2117 3419
imp 3413 3454
imp 3455 89
imp 3453 3456
imp 3457 89
imp 3458 89
imp 2320 3459
imp 3460 89
imp 3461 89
imp 3434 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3372 1436
imp 1032 3390
all 3469
all 3470
imp 3471 1067
imp 3472 89
imp 3473 89
imp 283 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 1609
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 1574 3419
imp 3413 3488
imp 3489 89
imp 3487 3490
imp 3491 89
imp 3492 89
imp 1593 3493
imp 3494 89
imp 3495 89
imp 3468 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 2373
imp 3467 3502
imp 3433 3503
all 3504
all 3505
all 3506
imp 207 3507
imp 2297 3508
imp 3367 3509
all 3510
spec 2384 798 2443
spec 3511 620 3512
spec 3356 303 3513
mp 3189 3514 2443
= 48 798
imp 3516 89
all 3517
imp 3518 89
spec 2390 627 2443
= 59 831
imp 3521 89
all 3522
imp 3523 89
subst 3524 620 0 2443 2443
mp 3519 3520 3525
mp 2601 2443 3526
intro 3527
mp 2441 3515 3528
= 798 1
= 2640 1
* 620 0
mul0 620
law 3533
= 2640 2163
refl 2260
law 3536
subst 3535 303 0 2443 3537
subst 3531 3532 0 3534 3538
= 1 2640
imp 2440 206
= 340 627
imp 3542 89
all 3543
imp 3544 89
= 7 798
imp 3546 89
all 3547
imp 3548 89
* 627 5
+ 3550 1
= 3551 798
imp 3552 89
imp 3549 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3545 3558
imp 3559 89
imp 3541 3560
imp 3561 89
+ 2640 1
= 3563 798
imp 3564 89
imp 3549 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3545 3570
imp 3571 89
imp 2516 3572
imp 3573 89
imp 2601 2440
= 340 798
imp 3576 89
all 3577
imp 3578 89
= 7 831
imp 3580 89
all 3581
imp 3582 89
+ 2678 1
= 3584 831
imp 3585 89
imp 3583 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3579 3591
imp 3592 89
imp 3575 3593
imp 3594 89
imp 2601 206
* 798 5
+ 3597 1
= 3598 831
imp 3599 89
imp 3583 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3579 3605
imp 3606 89
imp 3596 3607
imp 3608 89
= 620 1
imp 3609 3610
imp 3595 3611
= 340 831
imp 3613 89
all 3614
imp 3615 89
= 7 1270
imp 3617 89
all 3618
imp 3619 89
* 831 17
+ 3621 1
= 3622 1270
imp 3623 89
imp 3620 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3616 3629
imp 3630 89
imp 2984 3631
imp 3632 89
imp 2774 206
* 831 5
+ 3635 1
= 3636 1270
imp 3637 89
imp 3620 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3616 3643
imp 3644 89
imp 3634 3645
imp 3646 89
imp 3647 119
imp 3633 3648
all 3649
= 1860 1532
imp 3651 89
imp 1859 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 601 3657
imp 3658 89
imp 1438 3659
imp 3660 89
= 2393 1532
imp 3662 89
imp 1859 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 601 3668
imp 3669 89
imp 2392 3670
imp 3671 89
imp 3672 119
imp 3661 3673
all 3674
all 3675
spec 2409 627 2443
spec 3676 620 3677
spec 3650 303 3678
spec 3612 1 3679
mp 3574 3680 2443
+ 1575 0
= 3682 627
imp 3683 89
imp 3545 3684
imp 3685 89
* 798 17
+ 3687 1
= 3688 831
imp 3689 89
imp 3583 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3579 3695
imp 3696 89
imp 2813 3697
imp 3698 89
imp 3555 3699
imp 3602 3633
all 3701
= 1666 1270
imp 3703 89
imp 531 3704
imp 3705 89
imp 3706 3661
all 3707
all 3708
spec 1875 627 2443
spec 3709 620 3710
spec 3702 1 3711
spec 3700 0 3712
= 0 620
imp 3714 89
= 2 627
imp 3716 89
all 3717
imp 3718 89
= 0 1
imp 3720 89
imp 3721 353
imp 112 3722
spec 225 0 2443
spec 3723 620 3724
spec 112 620 2443
mp 3719 3725 3726
refl 0
law 3728
subst 206 0 620 2443 3729
mp 2440 3528 3730
intro 3731
mp 3715 3727 3732
mp 3545 2443 3733
+ 3550 0
= 3735 1
* 1 620
= 1 3550
* 1 627
= 2163 3739
spec 66 620 2443
spec 3740 1 3741
refl 1575
law 3743
subst 3738 1575 3737 3742 3744
+ 3737 0
add0 3737
law 3747
+ 1 0
= 3735 3749
refl 3682
law 3751
subst 3750 1575 3737 3742 3752
subst 3736 3746 3737 3748 3753
subst 3736 3737 1575 3745 3754
subst 3736 1575 627 2443 3755
mp 3683 3734 3756
intro 3757
mp 3686 3713 3758
mp 3562 3681 3759
subst 3535 303 1 3760 3537
subst 3531 1575 627 2443 3761
subst 3540 2260 627 3762 3537
subst 3530 2260 0 3539 3763
mp 2601 2443 3764
intro 3765
mp 2117 3529 3766
spec 3174 127 3767
spec 3022 17 3768
spec 2850 142 3769
imp 1436 2116
= 64 17
imp 3772 89
imp 2739 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 2297 2758
imp 2751 3779
imp 3780 89
imp 3778 3781
imp 3782 89
imp 3783 89
imp 3771 3784
imp 3785 89
imp 3786 89
imp 2706 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
subst 3792 627 2260 3763 2443
mp 2700 3770 3793
mp 2638 3794 2443
mp 2599 3795 2443
subst 2509 127 2453 3796 2443
mp 2464 2503 3797
refl 5
law 3799
subst 1643 5 142 3798 3800
mp 2447 2443 3801
intro 3802
gen 3803
mp 2446 2443 3804
intro 3805
dne 3806
mp 2442 2443 3807
intro 3808
= 142 1
= 128 142
imp 3811 89
all 3812
imp 3813 89
imp 3814 480
imp 147 206
imp 3816 89
imp 3815 3817
imp 3818 89
imp 3819 3816
= 25 303
imp 3821 89
all 3822
imp 3823 89
imp 3824 469
= 1365 17
imp 3826 89
all 3827
imp 3828 89
imp 3829 206
imp 3830 89
imp 3825 3831
imp 3832 89
imp 3833 3830
all 3834
spec 2438 17 2443
spec 3835 5 3836
spec 3820 1 3837
mp 2435 3838 2443
+ 831 1
= 3840 51
imp 3841 89
all 3842
imp 3843 89
imp 3844 1371
imp 1489 1371
* 5 3201
s 3847
+ 3848 1
= 3849 309
imp 3850 89
all 3851
imp 3852 89
+ 314 3847
= 142 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3853 3859
imp 3860 89
imp 302 3861
imp 1313 3862
all 3863
all 3864
imp 3865 1333
imp 3866 89
imp 3867 89
imp 283 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 1492
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
* 831 1
= 3882 5
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 1502 3887
imp 3178 3888
imp 3889 89
imp 3881 3890
imp 3891 89
imp 3892 89
imp 3846 3893
imp 3894 89
imp 3895 89
imp 3845 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 2514 1436
imp 1032 2537
all 3903
all 3904
imp 3905 1067
imp 3906 89
imp 3907 89
imp 283 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 1492
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 1502 2585
imp 2579 3922
imp 3923 89
imp 3921 3924
imp 3925 89
imp 3926 89
imp 1490 3927
imp 3928 89
imp 3929 89
imp 3902 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 206
spec 2415 627 2443
spec 3936 17 3937
imp 1436 1530
imp 2677 3773
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 2297 2585
imp 2579 3945
imp 3946 89
imp 3944 3947
imp 3948 89
imp 3949 89
imp 3939 3950
imp 3951 89
imp 3952 89
imp 2639 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
subst 3958 620 0 2443 2443
mp 3901 3938 3959
refl 17
law 3961
subst 1680 17 0 3960 3962
spec 112 5 2443
subst 388 0 17 3963 3964
mp 132 3839 3965
refl 1
law 3967
subst 262 1 0 3966 3968
imp 3844 1530
imp 1489 1530
imp 2646 3862
all 3972
all 3973
imp 3974 2666
imp 3975 89
imp 3976 89
imp 283 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 1492
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 3890
imp 3991 89
imp 3992 89
imp 3971 3993
imp 3994 89
imp 3995 89
imp 3970 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
spec 3936 127 3937
imp 2568 3773
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 3947
imp 4008 89
imp 4009 89
imp 3771 4010
imp 4011 89
imp 4012 89
imp 2515 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 2116 1530
= 340 620
imp 4020 89
all 4021
imp 4022 89
= 7 627
imp 4024 89
all 4025
imp 4026 89
+ 2260 1
= 4028 0
imp 4029 89
imp 4027 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4023 4035
imp 4036 89
imp 4019 4037
imp 4038 89
= 3551 0
imp 4040 89
imp 3549 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 3545 4046
imp 4047 89
imp 3541 4048
imp 4049 89
imp 4050 206
spec 2429 303 2443
spec 4051 142 4052
= 3563 5
imp 4054 89
imp 3549 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 3545 4060
imp 4061 89
imp 2516 4062
imp 4063 89
subst 4064 620 0 2443 2443
mp 4039 4053 4065
subst 4018 142 0 4066 2443
mp 4001 4002 4067
subst 3810 0 1 3969 4068
mp 2442 2443 4069
intro 4070
mp 2441 3809 4071
intro 4072
dne 4073
intro 4074
intro 4075
intro 4076
intro 4077
intro 4078
gen 4079
gen 4080
gen 4081
gen 4082
gen 4083
intro 4084
intro 4085
gen 4086
gen 4087
gen 4088
intro 4089
mp 2432 2443 2443
intro 4091
intro 4092
mp 2434 2443 4093
intro 4094
dne 4095
mp 132 4096 2443
intro 4097
intro 4098
gen 4099
gen 4100
gen 4101
mp 2439 4090 4102
intro 4103
imp 1436 1489
* 17 0
+ 4106 1
= 4107 0
imp 4108 89
imp 531 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 349 4114
imp 4115 89
imp 4105 4116
imp 4117 89
= 1860 0
imp 4119 89
imp 1859 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 601 4125
imp 4126 89
imp 1438 4127
imp 4128 89
= 2393 0
imp 4130 89
imp 1859 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 601 4136
imp 4137 89
imp 2392 4138
imp 4139 89
imp 4140 119
imp 4129 4141
imp 1371 1436
= 162 0
imp 4144 89
imp 1900 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 468 4150
imp 4151 89
imp 4143 4152
imp 4153 89
imp 1371 206
= 1901 0
imp 4156 89
imp 1900 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 468 4162
imp 4163 89
imp 4155 4164
imp 4165 89
imp 4166 119
imp 4154 4167
all 4168
all 4142
all 4170
spec 2409 0 2443
spec 4171 5 4172
spec 4169 1 4173
spec 4142 0 4174
mp 2427 4175 2443
intro 3729
mp 4105 2443 4177
* 5 0
+ 4179 0
= 4180 0
imp 4181 89
imp 349 4182
imp 4183 89
spec 4112 0 2443
mp 349 2443 2443
+ 4106 0
= 4187 1
+ 0 0
add0 0
law 4190
= 4187 3749
mul0 5
law 4193
refl 4180
law 4195
subst 4192 4179 0 4194 4196
subst 4188 4189 0 4191 4197
mp 4181 4186 4198
intro 4199
mp 4184 4185 4200
intro 4201
intro 4202
mp 4115 4178 4203
intro 4204
mp 4118 4176 4205
intro 4206
gen 4207
gen 4208
mp 2430 4104 4209
intro 4210
imp 1435 1254
imp 1489 1254
imp 1204 1388
imp 4214 89
imp 4215 89
imp 283 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 1492
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 1502 1454
imp 1448 4230
imp 4231 89
imp 4229 4232
imp 4233 89
imp 4234 89
imp 4213 4235
imp 4236 89
imp 4237 89
imp 4212 4238
imp 4239 89
imp 4240 1254
imp 1369 1436
imp 1300 1492
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 1502 1309
imp 1269 4248
imp 4249 89
imp 4247 4250
imp 4251 89
imp 4252 89
imp 1490 4253
imp 4254 89
imp 4255 89
imp 4242 4256
imp 4257 89
imp 4258 1436
all 4259
spec 1517 17 2443
spec 4260 5 4261
spec 4241 1 4262
mp 1514 4263 2443
mp 1436 2443 4264
intro 4265
gen 4266
mp 2412 2443 4267
intro 4268
dne 4269
intro 4270
gen 4271
gen 4272
mp 2416 4211 4273
intro 4274
mp 1868 2443 2443
intro 4276
intro 4277
mp 1870 2443 4278
intro 4279
dne 4280
= 0 17
imp 4282 89
= 2 127
imp 4284 89
all 4285
imp 4286 89
spec 3723 17 3724
spec 112 17 2443
mp 4287 4288 4289
subst 206 0 17 2443 3729
mp 1254 2443 4291
intro 4292
mp 4283 4290 4293
mp 601 4281 4294
= 162 303
imp 4296 89
imp 1900 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 468 4302
imp 4303 89
imp 4143 4304
mp 4303 2443 2443
intro 4306
intro 4307
mp 4305 2443 4308
intro 4309
dne 4310
= 0 127
imp 4312 89
= 2 142
imp 4314 89
all 4315
imp 4316 89
spec 3723 127 3724
spec 112 127 2443
mp 4317 4318 4319
subst 206 0 127 2443 3729
mp 1371 2443 4321
intro 4322
mp 4313 4320 4323
mp 468 4311 4324
= 127 17
imp 4326 202
+ 1891 5
= 4328 303
imp 4329 89
imp 619 4330
imp 4331 89
= 773 620
imp 4333 89
all 4334
imp 4335 89
+ 2219 17
= 4337 620
imp 4338 89
imp 4336 4339
imp 4340 89
= 7 620
imp 4342 89
all 4343
imp 4344 89
+ 1159 1
= 4346 620
imp 4347 89
imp 4345 4348
imp 4349 89
= 142 127
imp 4351 1907
imp 4352 89
imp 4350 4353
imp 4341 4354
= 670 627
imp 4356 89
all 4357
imp 4358 89
+ 2260 127
= 4360 627
imp 4361 89
imp 4359 4362
imp 4363 89
* 620 5
+ 4365 1
= 4366 627
imp 4367 89
imp 4027 4368
imp 4369 89
= 303 5
imp 2442 89
imp 4371 4372
imp 4373 89
imp 4370 4374
imp 4364 4375
all 4376
= 773 798
imp 4378 89
all 4379
imp 4380 89
+ 2640 17
= 4382 798
imp 4383 89
imp 4381 4384
imp 4385 89
= 620 5
imp 4387 1907
imp 4388 89
imp 3555 4389
imp 4386 4390
all 4391
all 4392
= 773 831
imp 4394 89
all 4395
imp 4396 89
* 798 127
+ 4398 17
= 4399 831
imp 4400 89
imp 4397 4401
imp 4402 89
imp 3602 1909
imp 4403 4404
all 4405
all 4406
all 4407
= 1892 1270
imp 4409 89
imp 1890 4410
imp 4411 89
= 1901 1270
imp 4413 89
imp 1900 4414
imp 4415 89
imp 4416 1909
imp 4412 4417
all 4418
all 4419
all 4420
all 4421
spec 1916 303 2443
spec 4422 142 4423
spec 4408 127 4424
spec 4393 5 4425
spec 4377 17 4426
spec 4355 1 4427
mp 4332 4428 2443
mp 4299 4429 2443
mp 4326 2443 2443
intro 4431
intro 4432
mp 4327 4430 4433
intro 4434
dne 4435
intro 4436
mp 4296 2443 2443
intro 4438
intro 4439
mp 4298 2443 4440
intro 4441
dne 4442
mp 4296 4437 4443
intro 4444
mp 1900 2443 2443
intro 4446
intro 4447
mp 4298 2443 4448
intro 4449
dne 4450
mp 1900 4445 4451
intro 4452
mp 4299 4453 2443
mp 4326 2443 4454
intro 4455
gen 4456
mp 4301 4325 4457
intro 4458
dne 4459
intro 4460
mp 1861 2443 2443
intro 4462
intro 4463
mp 1863 2443 4464
intro 4465
dne 4466
mp 1861 4461 4467
intro 4468
mp 1859 2443 2443
intro 4470
intro 4471
mp 1863 2443 4472
intro 4473
dne 4474
mp 1859 4469 4475
intro 4476
mp 1864 4477 2443
mp 37 2443 4478
intro 4479
gen 4480
mp 1866 4295 4481
intro 4482
dne 4483
mp 119 2443 4484
intro 4485
mp 2392 2443 2443
intro 4487
intro 4488
mp 2403 2443 4489
intro 4490
dne 4491
mp 1254 4492 2443
subst 262 1 0 4493 3968
mp 1438 2443 2443
intro 4495
intro 4496
mp 1870 2443 4497
intro 4498
dne 4499
mp 1254 4500 2443
subst 1906 0 1 4494 4501
mp 119 2443 4502
intro 4503
mp 1255 4486 4504
intro 4505
dne 4506
intro 4507
intro 4508
gen 4509
gen 4510
gen 4511
gen 4512
mp 2410 4275 4513
intro 4514
spec 49 1 2443
* 0 5
= 1 4517
refl 48
law 4519
subst 4518 48 5 2443 4520
subst 1906 48 0 4516 4521
mp 1436 2443 4522
intro 4523
gen 4524
mp 2388 2443 4525
intro 4526
dne 4527
intro 4528
gen 4529
mp 2391 4515 4530
intro 4531
= 127 18
+ 798 1
= 4534 51
imp 4535 89
all 4536
imp 4537 89
imp 4538 1254
* 5 3023
s 4540
+ 4541 1
= 4542 309
imp 4543 89
all 4544
imp 4545 89
+ 314 4540
= 142 4547
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
imp 4546 4552
imp 4553 89
imp 302 4554
imp 1201 4555
all 4556
all 4557
imp 4558 1388
imp 4559 89
imp 4560 89
imp 283 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 2322
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
= 268 798
imp 4575 89
all 4576
imp 4577 89
* 798 1
= 4579 5
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 2117 4584
imp 4578 4585
imp 4586 89
imp 4574 4587
imp 4588 89
imp 4589 89
imp 2320 4590
imp 4591 89
imp 4592 89
imp 4539 4593
imp 4594 89
imp 4595 89
all 4596
= 142 246
imp 3844 2116
imp 2641 2116
imp 2520 3862
all 4601
all 4602
imp 4603 2557
imp 4604 89
imp 4605 89
imp 283 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 2680
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 2686 3887
imp 3178 4620
imp 4621 89
imp 4619 4622
imp 4623 89
imp 4624 89
imp 4600 4625
imp 4626 89
imp 4627 89
imp 4599 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 2707 1436
imp 3916 2742
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 2752 2585
imp 2579 4640
imp 4641 89
imp 4639 4642
imp 4643 89
imp 4644 89
imp 4634 4645
imp 4646 89
imp 4647 89
imp 3902 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
+ 142 127
= 1 4654
imp 4653 4655
imp 4538 2217
= 2260 0
imp 4658 2217
imp 2226 4555
all 4660
all 4661
imp 4662 2247
imp 4663 89
imp 4664 89
imp 283 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
= 2259 2640
imp 4674 89
imp 4673 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4658 89
= 4579 69
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4681 4686
imp 4578 4687
imp 4688 89
imp 4680 4689
imp 4690 89
imp 4691 89
imp 4659 4692
imp 4693 89
imp 4694 89
imp 4657 4695
imp 4696 89
= 4654 0
imp 3844 4698
imp 2641 4698
+ 1270 831
= 184 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 3862
all 4706
all 4707
+ 798 627
s 4709
* 4710 5
s 4711
= 773 4712
imp 4713 89
all 4714
imp 4715 89
* 1 4712
+ 4717 127
= 17 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4716 4723
imp 4724 89
imp 4725 89
imp 4708 4726
imp 4727 89
imp 4728 89
imp 283 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 2680
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 4622
imp 4743 89
imp 4744 89
imp 4700 4745
imp 4746 89
imp 4747 89
imp 4699 4748
imp 4749 89
imp 2857 1436
imp 2827 2913
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 2923 2758
imp 2751 4757
imp 4758 89
imp 4756 4759
imp 4760 89
imp 4761 89
imp 4751 4762
imp 4763 89
imp 4764 89
imp 2812 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
+ 303 142
= 1 4771
imp 4770 4772
all 4773
imp 4750 4774
imp 3030 1436
imp 2998 3065
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 3075 2929
imp 2922 4782
imp 4783 89
imp 4781 4784
imp 4785 89
imp 4786 89
imp 4776 4787
imp 4788 89
imp 4789 89
imp 2983 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 1643
all 4796
imp 4650 4797
all 4798
imp 2827 1439
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 1255 2758
imp 2751 4805
imp 4806 89
imp 4804 4807
imp 4808 89
imp 4809 89
imp 1438 4810
imp 4811 89
imp 4812 89
imp 2812 4813
imp 4814 89
imp 3150 1609
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 1574 3081
imp 3074 4821
imp 4822 89
imp 4820 4823
imp 4824 89
imp 4825 89
imp 1593 4826
imp 4827 89
imp 4828 89
imp 3135 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 1643
all 4835
imp 4815 4836
all 4837
all 4838
spec 1649 627 2443
spec 4839 2260 4840
spec 4799 246 4841
spec 4775 59 4842
imp 4538 1371
imp 2440 1371
imp 1313 4555
all 4846
all 4847
imp 4848 1333
imp 4849 89
imp 4850 89
imp 283 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
= 1400 627
imp 4860 89
imp 4859 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
= 4579 17
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 2441 4871
imp 4578 4872
imp 4873 89
imp 4866 4874
imp 4875 89
imp 4876 89
imp 4845 4877
imp 4878 89
imp 4879 89
imp 4844 4880
imp 4881 89
= 1 798
imp 2086 4883
imp 3524 4884
all 4885
imp 4886 89
imp 4578 4887
imp 4888 89
imp 2601 1530
= 1079 798
imp 4891 89
imp 3985 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
= 3882 127
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 2624 4902
imp 3178 4903
imp 4904 89
imp 4897 4905
imp 4906 89
imp 4907 89
imp 4890 4908
imp 4909 89
imp 4910 89
imp 3970 4911
imp 4912 89
imp 3876 2570
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 2441 3887
imp 3178 4919
imp 4920 89
imp 4918 4921
imp 4922 89
imp 4923 89
imp 4845 4924
imp 4925 89
imp 4926 89
imp 3845 4927
imp 4928 89
* 1 163
= 4930 2678
imp 4931 89
imp 4737 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
= 3882 163
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 2686 4942
imp 3178 4943
imp 4944 89
imp 4937 4945
imp 4946 89
imp 4947 89
imp 4700 4948
imp 4949 89
imp 4950 89
imp 4699 4951
imp 4952 89
imp 4929 4953
imp 4913 4954
imp 2441 4955
imp 2624 4956
imp 3189 4957
imp 2774 2116
= 1400 831
imp 4960 89
imp 2568 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
= 2580 17
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 2797 4971
imp 2579 4972
imp 4973 89
imp 4966 4974
imp 4975 89
imp 4976 89
imp 4959 4977
imp 4978 89
imp 4979 89
imp 2515 4980
imp 4981 89
imp 2677 2618
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 2627
imp 4988 89
imp 4989 89
imp 4890 4990
imp 4991 89
imp 4992 89
imp 2639 4993
imp 4994 89
= 4771 0
imp 2514 4996
imp 2707 4996
+ 1532 1270
= 184 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 2537
all 5004
all 5005
s 2222
* 5007 5
s 5008
= 773 5009
imp 5010 89
all 5011
imp 5012 89
* 1 5009
+ 5014 127
= 17 5015
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
imp 5013 5020
imp 5021 89
imp 5022 89
imp 5006 5023
imp 5024 89
imp 5025 89
imp 283 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
= 2259 2740
imp 5035 89
imp 5034 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
= 2580 69
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 2752 5046
imp 2579 5047
imp 5048 89
imp 5041 5049
imp 5050 89
imp 5051 89
imp 4998 5052
imp 5053 89
imp 5054 89
imp 4997 5055
imp 5056 89
imp 4995 5057
imp 4982 5058
imp 2624 5059
imp 2797 5060
imp 3200 5061
all 5062
imp 2705 2440
imp 2945 2440
imp 2862 2725
all 5066
all 5067
imp 5068 2899
imp 5069 89
imp 5070 89
imp 283 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
= 1400 1270
imp 5080 89
imp 5079 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
= 2753 17
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 2968 5091
imp 2751 5092
imp 5093 89
imp 5086 5094
imp 5095 89
imp 5096 89
imp 5065 5097
imp 5098 89
imp 5099 89
imp 5064 5100
imp 5101 89
imp 2705 1254
imp 2774 1254
imp 1201 2725
all 5105
all 5106
imp 5107 1388
imp 5108 89
imp 5109 89
imp 283 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 2791
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 2800
imp 5124 89
imp 5125 89
imp 5104 5126
imp 5127 89
imp 5128 89
imp 5103 5129
imp 5130 89
+ 620 17
= 5132 0
imp 2705 5133
imp 2857 5133
+ 2125 798
= 184 5136
imp 5137 89
all 5138
imp 5139 89
imp 5140 2725
all 5141
all 5142
+ 1270 620
s 5144
* 5145 5
s 5146
= 773 5147
imp 5148 89
all 5149
imp 5150 89
* 1 5147
+ 5152 127
= 17 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 5151 5158
imp 5159 89
imp 5160 89
imp 5143 5161
imp 5162 89
imp 5163 89
imp 283 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
= 2259 2911
imp 5173 89
imp 5172 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
= 2753 69
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 2923 5184
imp 2751 5185
imp 5186 89
imp 5179 5187
imp 5188 89
imp 5189 89
imp 5135 5190
imp 5191 89
imp 5192 89
imp 5134 5193
imp 5194 89
imp 5131 5195
imp 5102 5196
imp 2797 5197
imp 2968 5198
imp 3367 5199
all 5200
all 5201
= 59 3023
imp 5203 89
all 5204
imp 5205 89
= 1 2125
imp 2086 5207
imp 5206 5208
all 5209
imp 5210 89
imp 2922 5211
imp 5212 89
imp 2855 1371
imp 3097 1371
imp 1313 2879
all 5216
all 5217
imp 5218 1333
imp 5219 89
imp 5220 89
imp 283 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
= 1400 1532
imp 5230 89
imp 5229 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
= 2924 17
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 3120 5241
imp 2922 5242
imp 5243 89
imp 5236 5244
imp 5245 89
imp 5246 89
imp 5215 5247
imp 5248 89
imp 5249 89
imp 5214 5250
imp 5251 89
imp 2855 2217
imp 3030 2217
imp 2226 2879
all 5255
all 5256
imp 5257 2247
imp 5258 89
imp 5259 89
imp 283 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
= 2259 3063
imp 5269 89
imp 5268 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
= 2924 69
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 3075 5280
imp 2922 5281
imp 5282 89
imp 5275 5283
imp 5284 89
imp 5285 89
imp 5254 5286
imp 5287 89
imp 5288 89
imp 5253 5289
imp 5290 89
imp 2979 5291
imp 5252 5292
imp 2968 5293
imp 3120 5294
imp 5213 5295
all 5296
all 5297
all 5298
= 59 3201
imp 5300 89
all 5301
imp 5302 89
= 1 3023
imp 2086 5304
imp 5303 5305
all 5306
imp 5307 89
imp 3074 5308
imp 5309 89
imp 3276 1371
= 1400 2125
imp 5312 89
imp 3062 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
= 3076 17
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 3299 5323
imp 3074 5324
imp 5325 89
imp 5318 5326
imp 5327 89
imp 5328 89
imp 5311 5329
imp 5330 89
imp 5331 89
imp 3029 5332
imp 5333 89
imp 3112 1609
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 4823
imp 5340 89
imp 5341 89
imp 2181 5342
imp 5343 89
imp 5344 89
imp 3096 5345
imp 5346 89
imp 3028 2217
imp 3209 2217
imp 2226 3048
all 5350
all 5351
imp 5352 2247
imp 5353 89
imp 5354 89
imp 283 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
= 2259 3242
imp 5364 89
imp 5363 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
= 3076 69
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 3254 5375
imp 3074 5376
imp 5377 89
imp 5370 5378
imp 5379 89
imp 5380 89
imp 5349 5381
imp 5382 89
imp 5383 89
imp 5348 5384
imp 5385 89
imp 5347 5386
imp 5334 5387
imp 1574 5388
imp 3299 5389
imp 5310 5390
all 5391
all 5392
all 5393
all 5394
= 59 2521
imp 5396 89
all 5397
imp 5398 89
= 1 3201
imp 2086 5400
imp 5399 5401
all 5402
imp 5403 89
imp 3253 5404
imp 5405 89
imp 3241 2157
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
= 3255 17
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 2117 5416
imp 3253 5417
imp 5418 89
imp 5411 5419
imp 5420 89
imp 5421 89
imp 2124 5422
imp 5423 89
imp 5424 89
imp 3207 5425
imp 5426 89
imp 3291 1609
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 3336
imp 5433 89
imp 5434 89
imp 2181 5435
imp 5436 89
imp 5437 89
imp 3275 5438
imp 5439 89
imp 3206 2217
imp 2226 3227
all 5442
all 5443
imp 5444 2247
imp 5445 89
imp 5446 89
imp 283 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 2262
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
= 3255 69
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 2268 5465
imp 3253 5466
imp 5467 89
imp 5460 5468
imp 5469 89
imp 5470 89
imp 2221 5471
imp 5472 89
imp 5473 89
imp 5441 5474
imp 5475 89
imp 5440 5476
imp 5427 5477
imp 1574 5478
imp 2117 5479
imp 5406 5480
all 5481
all 5482
all 5483
all 5484
all 5485
spec 2295 627 2443
spec 5486 620 5487
spec 5395 303 5488
spec 5299 127 5489
spec 5202 17 5490
spec 5063 5 5491
spec 4958 1 5492
mp 4889 5493 2443
mp 2441 5494 2443
mp 2117 5495 2443
mp 4882 5496 2443
mp 4595 5497 2443
mp 4697 4843 5498
spec 4656 142 5499
mp 4633 5500 2443
mp 4598 2443 5501
intro 5502
gen 5503
mp 4597 2443 5504
intro 5505
dne 5506
mp 4533 2443 5507
intro 5508
gen 5509
mp 2340 2443 5510
intro 5511
dne 5512
intro 5513
intro 5514
intro 5515
gen 5516
gen 5517
gen 5518
intro 5519
intro 5520
intro 5521
gen 5522
gen 5523
gen 5524
mp 2385 4532 5525
intro 5526
imp 4538 4698
imp 4658 4698
imp 4705 4555
all 5530
all 5531
imp 5532 4726
imp 5533 89
imp 5534 89
imp 283 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
* 1 457
= 5544 2640
imp 5545 89
imp 5543 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
= 4579 457
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 4681 5556
imp 4578 5557
imp 5558 89
imp 5551 5559
imp 5560 89
imp 5561 89
imp 5529 5562
imp 5563 89
imp 5564 89
imp 5528 5565
imp 5566 89
imp 4859 2157
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 2117 4871
imp 4578 5573
imp 5574 89
imp 5572 5575
imp 5576 89
imp 5577 89
imp 2124 5578
imp 5579 89
imp 5580 89
imp 4844 5581
imp 5582 89
imp 3844 4996
imp 2641 4996
imp 5003 3862
all 5586
all 5587
imp 5588 5023
imp 5589 89
imp 5590 89
imp 283 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
* 1 1891
= 5600 2678
imp 5601 89
imp 5599 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
= 3882 1891
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 2686 5612
imp 3178 5613
imp 5614 89
imp 5607 5615
imp 5616 89
imp 5617 89
imp 5585 5618
imp 5619 89
imp 5620 89
imp 5584 5621
imp 5622 89
= 268 51
imp 5624 89
all 5625
imp 5626 89
spec 196 51 2443
= 2510 5
imp 5629 89
all 5630
imp 5631 89
= 268 5
imp 5633 89
all 5634
imp 5635 89
imp 5632 5636
imp 2579 5637
= 268 17
imp 5639 89
all 5640
imp 5641 89
imp 123 5636
imp 5642 5643
all 5644
spec 140 267 2443
spec 5645 798 5646
spec 5638 51 5647
mp 3178 2443 2443
intro 5649
intro 5650
mp 3188 2443 5651
intro 5652
dne 5653
mp 3178 5648 5654
mp 3844 5655 2443
mp 5627 5628 5656
intro 5657
dne 5658
intro 5659
mp 5584 2443 5660
= 0 2640
= 340 2678
imp 5663 89
all 5664
imp 5665 89
imp 353 3721
spec 204 0 2443
spec 5667 2640 5668
= 340 3635
imp 5670 89
all 5671
imp 5672 89
imp 353 5673
imp 3616 5674
spec 360 627 2443
spec 5675 620 5676
= 0 627
imp 5678 89
= 2 798
imp 5680 89
all 5681
imp 5682 89
spec 3723 627 3724
spec 112 627 2443
mp 5683 5684 5685
subst 206 0 627 2443 3729
mp 2601 2443 5687
intro 5688
mp 5679 5686 5689
mp 3579 5677 5690
mp 2440 2443 3730
intro 5692
mp 3715 3727 5693
mp 3545 5691 5694
mp 5666 5669 5695
= 1 2678
refl 2640
law 5698
subst 5697 2640 0 2443 5699
mp 5662 5696 5700
intro 5701
mp 2641 5702 2443
intro 5703
dne 5704
intro 5705
mp 5585 2443 5706
s 1891
+ 5708 1
= 5709 4712
imp 5710 89
all 5711
imp 5712 89
+ 4717 1891
= 17 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5713 5719
imp 5720 89
imp 5721 89
imp 5532 5722
imp 5723 89
imp 5724 89
imp 283 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
* 59 457
= 5734 2640
imp 5735 89
imp 5733 5736
imp 5737 89
spec 5605 59 2443
= 1161 5009
imp 5740 89
all 5741
imp 5742 89
+ 5014 1159
= 17 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5743 5749
imp 5750 89
imp 5751 89
imp 5588 5752
imp 5753 89
imp 5754 89
imp 283 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 3985 5763
imp 791 2537
all 5765
all 5766
imp 5767 885
imp 5768 89
imp 5769 89
imp 283 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
+ 2125 620
= 184 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 2537
all 5784
all 5785
* 620 127
s 5787
+ 5788 1
+ 1270 142
s 5790
* 5791 5
s 5792
= 5789 5793
imp 5794 89
all 5795
imp 5796 89
* 1 5793
+ 5798 5787
= 17 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5797 5804
imp 5805 89
imp 5806 89
imp 5786 5807
imp 5808 89
imp 5809 89
imp 283 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5778 5818
all 5819
imp 2646 4555
all 5821
all 5822
= 670 2652
imp 5824 89
all 5825
imp 5826 89
+ 2657 142
= 17 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5827 5833
imp 5834 89
imp 5835 89
imp 5823 5836
imp 5837 89
imp 5838 89
imp 283 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 791 2725
all 5848
all 5849
imp 5850 885
imp 5851 89
imp 5852 89
imp 283 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
+ 3023 620
= 184 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 2725
all 5867
all 5868
+ 1532 142
s 5870
* 5871 5
s 5872
= 1161 5873
imp 5874 89
all 5875
imp 5876 89
* 1 5873
+ 5878 1159
= 17 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5877 5884
imp 5885 89
imp 5886 89
imp 5869 5887
imp 5888 89
imp 5889 89
imp 283 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5861 5898
all 5899
all 5900
imp 4614 5901
imp 791 2879
all 5903
all 5904
imp 5905 885
imp 5906 89
imp 5907 89
imp 283 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 1155 2879
all 5917
all 5918
imp 5919 1179
imp 5920 89
imp 5921 89
imp 283 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5916 5930
all 5931
all 5932
imp 5778 5933
all 5934
spec 1196 798 2443
spec 5935 303 5936
spec 5902 5 5937
mp 5847 5938 2443
spec 5820 142 5939
spec 5764 1 5940
mp 4859 5941 2443
mp 5733 2443 5942
* 69 1891
= 5944 1
* 5 127
* 5946 1400
* 2014 5946
= 5948 1
* 627 1400
* 798 5946
= 5951 4579
refl 5950
law 5953
subst 5952 1400 620 2443 5954
* 1 5946
= 5948 5956
refl 5947
law 5958
subst 5957 5946 627 2443 5959
subst 5949 5950 2640 5955 5960
* 5 2019
* 1 5962
= 1 5948
* 1 2019
* 5 5965
* 127 142
* 5 5967
* 17 5968
= 5969 1
* 64 2019
* 5 17
* 5972 1
* 5 70
= 5973 5974
spec 86 1 2443
spec 85 5 5976
spec 5975 2019 5977
* 59 2019
* 69 5967
* 1 5967
= 5980 5981
= 70 1400
spec 66 5 2443
spec 5983 1 5984
refl 5979
law 5986
subst 5982 59 64 5985 5987
= 1 5980
* 163 1
* 127 59
= 5990 5991
all 5992
spec 86 5 2443
spec 5993 1 5994
spec 84 2019 5995
subst 5989 5979 5966 5996 5987
subst 5970 5979 5971 5988 5997
subst 5970 5971 5963 5978 5998
* 127 1400
* 5 6000
* 142 5946
* 17 6002
= 6003 70
= 6002 1
* 5 1891
= 6006 59
* 1 142
= 1449 6008
spec 66 127 2443
spec 6009 17 6010
refl 5544
law 6012
subst 6007 457 2019 6011 6013
* 1079 17
* 5 142
* 6016 1
* 5 1449
= 6017 6018
spec 85 127 5976
spec 6019 17 6020
* 362 17
* 1797 127
= 6023 1079
spec 6009 1 6010
refl 6022
law 6026
subst 6024 362 1079 6025 6027
= 1 6023
* 1797 1
* 142 59
= 6030 6031
* 1765 1
* 303 59
= 6033 6034
all 6035
spec 86 127 2443
spec 6036 1 6037
spec 6032 17 6038
subst 6029 6022 6000 6039 6027
subst 6005 6022 6015 6028 6040
subst 6005 6015 5544 6021 6041
subst 6005 5544 5965 6014 6042
refl 6001
law 6044
subst 6004 6000 5965 6043 6045
* 2014 1
* 17 1449
= 6047 6048
spec 5993 127 5994
spec 6049 1400 6050
subst 5949 6001 5966 6046 6051
subst 5949 5966 5963 5999 6052
subst 5964 5947 5963 6053 5959
* 64 457
* 5972 1891
= 6056 5973
refl 6055
law 6058
subst 6057 457 2019 6011 6059
= 5944 5600
refl 5734
law 6062
subst 6061 59 64 5985 6063
subst 5945 6055 5971 6060 6064
subst 5945 5971 5963 5978 6065
subst 5945 5963 5947 6054 6066
subst 5945 5947 2640 5961 6067
mp 5735 5943 6068
intro 6069
mp 5738 5739 6070
intro 6071
mp 5607 2443 6072
= 3882 142
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
= 2580 303
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
= 2580 1765
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 2585 6088
imp 6083 6089
imp 3200 6090
imp 2758 5184
imp 5091 6092
imp 3367 6093
all 6094
spec 2099 798 2443
spec 6095 127 6096
spec 6091 17 6097
mp 3189 6098 2443
imp 2601 2116
= 6008 798
imp 6101 89
imp 4614 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 2624 6078
imp 3178 6108
imp 6109 89
imp 6107 6110
imp 6111 89
imp 6112 89
imp 6100 6113
imp 6114 89
imp 6115 89
imp 4599 6116
imp 6117 89
imp 2514 2440
imp 2774 2440
imp 2862 2537
all 6121
all 6122
imp 6123 2899
imp 6124 89
imp 6125 89
imp 283 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 2791
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 2797 2585
imp 2579 6140
imp 6141 89
imp 6139 6142
imp 6143 89
imp 6144 89
imp 6120 6145
imp 6146 89
imp 6147 89
imp 6119 6148
imp 6149 89
imp 6150 6141
imp 2827 2962
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 2968 2758
imp 2751 6157
imp 6158 89
imp 6156 6159
imp 6160 89
imp 6161 89
imp 3136 6162
imp 6163 89
imp 6164 89
imp 2812 6165
imp 6166 89
imp 6167 6158
all 6168
imp 2998 1439
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 1255 2929
imp 2922 6175
imp 6176 89
imp 6174 6177
imp 6178 89
imp 6179 89
imp 1438 6180
imp 6181 89
imp 6182 89
imp 2983 6183
imp 6184 89
imp 6185 6176
all 6186
all 6187
spec 1475 798 2443
spec 6188 627 6189
spec 6169 303 6190
spec 6151 127 6191
mp 6118 6192 2443
mp 3178 6193 5654
mp 2624 6194 2443
mp 6078 6099 6195
imp 2440 1530
= 1079 627
imp 6198 89
imp 3985 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 2441 4902
imp 3178 6205
imp 6206 89
imp 6204 6207
imp 6208 89
imp 6209 89
imp 6197 6210
imp 6211 89
imp 6212 89
imp 3970 6213
imp 6214 89
imp 2568 2618
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 2627
imp 6221 89
imp 6222 89
imp 6100 6223
imp 6224 89
imp 6225 89
imp 2515 6226
imp 6227 89
imp 6228 2626
imp 2827 2791
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 2800
imp 6235 89
imp 6236 89
imp 2984 6237
imp 6238 89
imp 6239 89
imp 2812 6240
imp 6241 89
imp 6242 2799
all 6243
spec 6188 620 6189
spec 6244 142 6245
spec 6229 17 6246
mp 6215 6247 2443
mp 3178 6248 5654
mp 2441 6249 2443
mp 4902 6196 6250
intro 6251
intro 6252
mp 5614 6073 6253
intro 6254
mp 5617 5707 6255
intro 6256
mp 5620 5661 6257
intro 6258
intro 6259
mp 2156 2443 2443
intro 6261
intro 6262
mp 5568 2443 6263
intro 6264
dne 6265
mp 2156 6260 6266
intro 6267
mp 4859 2443 2443
intro 6269
intro 6270
mp 5568 2443 6271
intro 6272
dne 6273
mp 4859 6268 6274
intro 6275
mp 5569 6276 2443
mp 5623 2443 6277
intro 6278
gen 6279
mp 5571 2443 6280
intro 6281
dne 6282
intro 6283
mp 5574 2443 2443
intro 6285
intro 6286
mp 5576 2443 6287
intro 6288
dne 6289
mp 5574 6284 6290
intro 6291
mp 5572 2443 2443
intro 6293
intro 6294
mp 5576 2443 6295
intro 6296
dne 6297
mp 5572 6292 6298
intro 6299
mp 5577 2443 2443
intro 6301
intro 6302
mp 5579 2443 6303
intro 6304
dne 6305
mp 5577 6300 6306
intro 6307
mp 2124 2443 2443
intro 6309
intro 6310
mp 5579 2443 6311
intro 6312
dne 6313
mp 2124 6308 6314
intro 6315
mp 5580 2443 2443
intro 6317
intro 6318
mp 5582 2443 6319
intro 6320
dne 6321
mp 5580 6316 6322
intro 6323
mp 4844 2443 2443
intro 6325
intro 6326
mp 5582 2443 6327
intro 6328
dne 6329
mp 4844 6324 6330
intro 6331
mp 5583 6332 2443
intro 6333
mp 2158 2443 6263
intro 6335
dne 6336
mp 2156 6334 6337
intro 6338
mp 2155 2443 2443
intro 6340
intro 6341
mp 2158 2443 6342
intro 6343
dne 6344
mp 2155 6339 6345
intro 6346
mp 2159 6347 2443
mp 5567 2443 6348
intro 6349
gen 6350
mp 2161 2443 6351
intro 6352
dne 6353
intro 6354
mp 2170 2443 2443
intro 6356
intro 6357
mp 2172 2443 6358
intro 6359
dne 6360
mp 2170 6355 6361
intro 6362
mp 2162 2443 2443
intro 6364
intro 6365
mp 2172 2443 6366
intro 6367
dne 6368
mp 2162 6363 6369
intro 6370
mp 2173 2443 2443
intro 6372
intro 6373
mp 2175 2443 6374
intro 6375
dne 6376
mp 2173 6371 6377
intro 6378
mp 2175 2443 6311
intro 6380
dne 6381
mp 2124 6379 6382
intro 6383
mp 2176 2443 2443
intro 6385
intro 6386
mp 2178 2443 6387
intro 6388
dne 6389
mp 2176 6384 6390
intro 6391
mp 2123 2443 2443
intro 6393
intro 6394
mp 2178 2443 6395
intro 6396
dne 6397
mp 2123 6392 6398
intro 6399
mp 2179 6400 2443
intro 6401
intro 6402
intro 6403
intro 6404
intro 6405
gen 6406
gen 6407
gen 6408
gen 6409
gen 6410
gen 6411
gen 6412
mp 2296 5527 6413
intro 6414
imp 370 952
imp 952 370
imp 6417 89
imp 6416 6418
imp 605 2058
all 6420
imp 476 1001
imp 392 6422
all 6423
= 59 161
imp 6425 89
all 6426
imp 6427 89
imp 6428 392
imp 392 6428
imp 6430 89
imp 6429 6431
imp 6432 89
imp 6424 6433
all 6434
spec 2084 5 2443
spec 6435 1 6436
spec 2082 17 6437
= 1 142
imp 2086 6439
imp 476 6440
all 6441
imp 6442 89
imp 1448 6443
mp 6442 2443 2443
intro 6445
intro 6446
mp 6444 2443 6447
intro 6448
dne 6449
spec 6441 1 6450
mp 605 6451 2443
mp 2086 6452 2443
subst 605 1 127 6453 2443
mp 1823 2443 6454
intro 6455
dne 6456
intro 6457
intro 6458
gen 6459
mp 6421 6438 6460
mp 6416 2443 2443
intro 6462
intro 6463
mp 6419 6461 6464
intro 6465
dne 6466
mp 370 6467 2443
mp 952 2443 6468
intro 6469
intro 6470
intro 6471
intro 6472
gen 6473
gen 6474
gen 6475
mp 2100 6415 6476
intro 6477
imp 2023 392
imp 392 2023
imp 6480 89
imp 6479 6481
= 59 5967
imp 6483 89
all 6484
imp 6485 89
imp 6486 524
imp 524 6486
imp 6488 89
imp 6487 6489
imp 6490 89
imp 6424 6491
imp 6428 605
imp 605 6428
imp 6494 89
imp 6493 6495
imp 6496 89
imp 2060 6497
all 6498
spec 2072 5 2443
spec 6499 17 6500
spec 6492 1 6501
mp 2076 6502 2443
mp 6479 2443 2443
intro 6504
intro 6505
mp 6482 6503 6506
intro 6507
dne 6508
= 362 1079
spec 66 17 2443
spec 6510 5 6511
subst 948 69 5972 6512 2443
mp 2023 6509 6513
intro 6514
mp 2077 2443 6515
= 1 457
refl 69
law 6518
subst 6517 69 5972 6512 6519
= 70 127
imp 6521 89
all 6522
imp 6523 89
= 70 163
imp 6525 89
all 6526
imp 6527 89
imp 6524 6528
spec 373 1 2443
spec 372 5 6530
spec 6529 17 6531
mp 392 6532 2443
subst 948 5972 69 6520 6533
intro 6534
mp 2078 6516 6535
intro 6536
intro 6537
gen 6538
gen 6539
gen 6540
mp 2085 6478 6541
intro 6542
* 17 51
spec 53 17 2443
= 59 163
imp 6546 89
all 6547
imp 6548 89
imp 524 2045
imp 392 6550
all 6551
imp 6552 89
imp 2041 6553
imp 6554 89
imp 6555 89
imp 97 6556
imp 6557 89
= 55 127
imp 6559 89
all 6560
imp 6561 89
imp 605 2045
imp 524 6563
all 6564
imp 6565 89
imp 6562 6566
imp 6567 89
imp 6568 89
imp 2041 6569
imp 6570 89
= 59 1891
imp 6572 89
all 6573
imp 6574 89
* 142 51
= 59 6576
imp 6577 89
all 6578
imp 6579 89
imp 6575 6580
imp 6428 6581
imp 6571 6582
= 55 142
imp 6584 89
all 6585
imp 6586 89
imp 476 2045
imp 605 6588
all 6589
imp 6590 89
imp 6587 6591
imp 6592 89
imp 6593 89
imp 6562 6594
imp 6595 89
= 59 6544
imp 6597 89
all 6598
imp 6599 89
imp 2018 6600
imp 2023 6601
imp 6596 6602
all 6603
imp 1999 605
imp 476 6605
all 6606
imp 6607 89
imp 1991 6608
imp 6609 89
imp 6610 89
imp 1995 6611
imp 6612 89
imp 2013 2023
imp 2018 6614
imp 6613 6615
all 6616
all 6617
spec 2030 1 2443
spec 2029 5 6619
spec 6618 51 6620
spec 6604 17 6621
spec 6583 1 6622
spec 2056 1 2443
spec 2055 5 6624
mp 2060 6625 2443
mp 6558 6623 6626
= 1400 70
spec 6547 17 2443
= 1 163
spec 6510 1 6511
refl 70
law 6632
subst 6630 70 1400 6631 6633
mp 6628 6629 6634
intro 6635
mp 6549 6627 6636
mp 2064 6637 2443
subst 948 6544 17 6545 6638
intro 6639
mp 2065 2443 6640
= 70 142
imp 6642 89
all 6643
imp 6644 89
= 70 1797
imp 6646 89
all 6647
imp 6648 89
imp 6645 6649
spec 372 17 6530
spec 6650 5 6651
mp 524 6652 2443
intro 6653
mp 2066 6641 6654
intro 6655
intro 6656
gen 6657
gen 6658
gen 6659
mp 2073 6543 6660
intro 6661
spec 97 5 2443
mp 2041 2443 6663
spec 97 1 2443
mp 97 2443 6665
spec 2033 1 2443
spec 2032 51 6667
spec 6420 1 2443
mp 524 6669 2443
mp 392 6670 2443
mp 1001 6668 6671
intro 6672
intro 6673
gen 6674
mp 2048 6666 6675
intro 6676
mp 2051 6664 6677
intro 6678
intro 6679
gen 6680
gen 6681
mp 2057 6662 6682
intro 6683
spec 92 5 2443
subst 952 5 1 2443 6685
intro 6686
gen 6687
gen 6688
mp 2034 6684 6689
intro 6690
* 127 620
= 59 6692
imp 6693 89
all 6694
imp 6695 89
= 59 905
imp 6697 89
all 6698
imp 6699 89
* 142 627
= 59 6701
imp 6702 89
all 6703
imp 6704 89
* 142 620
= 59 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 392
imp 6705 6711
all 6712
imp 6713 89
imp 6700 6714
imp 6715 89
imp 6716 89
imp 6696 6717
imp 6718 89
imp 6719 89
all 6720
* 303 798
= 59 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 1717
all 6727
imp 6728 89
imp 392 6729
imp 6730 89
imp 6731 89
imp 6705 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
spec 1982 6016 2443
spec 6737 5946 6738
= 70 5967
imp 6740 89
all 6741
imp 6742 89
= 362 905
imp 6744 89
all 6745
imp 6746 89
= 362 6692
imp 6748 89
all 6749
imp 6750 89
mp 6716 2443 2443
intro 6752
intro 6753
mp 6718 2443 6754
intro 6755
dne 6756
mp 6713 2443 2443
intro 6758
intro 6759
mp 6715 6757 6760
intro 6761
dne 6762
spec 6712 17 6763
= 2009 2009
spec 6749 303 2443
refl 2009
law 6767
mp 6765 6766 6768
intro 6769
mp 6751 6764 6770
= 2014 2014
spec 6745 142 2443
refl 2014
law 6774
mp 6772 6773 6775
intro 6776
mp 6747 6771 6777
* 142 303
= 362 6779
imp 6780 89
all 6781
imp 6782 89
= 70 6779
imp 6784 89
all 6785
imp 6786 89
imp 952 1453
imp 1823 6788
imp 948 1308
imp 1412 6790
all 6791
spec 956 17 2443
spec 6792 5 6793
spec 6789 5967 6794
= 362 6706
imp 6796 89
all 6797
imp 6798 89
= 362 6701
imp 6800 89
all 6801
imp 6802 89
* 303 627
= 59 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 524
imp 6726 6809
= 70 6706
imp 6811 89
all 6812
imp 6813 89
all 6810
imp 6815 89
imp 6814 6816
= 70 6701
imp 6818 89
all 6819
imp 6820 89
imp 6817 89
imp 6822 89
imp 6821 6823
mp 6822 2443 2443
intro 6825
intro 6826
mp 6824 2443 6827
intro 6828
dne 6829
mp 6815 2443 2443
intro 6831
intro 6832
mp 6817 6830 6833
intro 6834
dne 6835
spec 6810 17 6836
mp 6803 6837 2443
mp 6799 6838 2443
mp 366 6795 6839
* 303 620
= 59 6841
imp 6842 89
all 6843
imp 6844 89
* 303 17
* 6846 1
= 6847 1765
imp 6848 89
all 6849
imp 6850 89
imp 948 6851
* 620 17
* 6853 1
= 6854 4365
imp 6855 89
all 6856
imp 6857 89
imp 948 6858
all 6859
spec 1986 127 2443
spec 6860 1 6861
spec 6852 142 6862
= 59 627
imp 6864 89
all 6865
imp 6866 89
imp 6867 1999
imp 2108 6868
= 1304 620
imp 6870 89
all 6871
imp 6872 89
all 6869
imp 6874 89
imp 6873 6875
= 1304 627
imp 6877 89
all 6878
imp 6879 89
imp 6876 89
imp 6881 89
imp 6880 6882
mp 6881 2443 2443
intro 6884
intro 6885
mp 6883 2443 6886
intro 6887
dne 6888
mp 6874 2443 2443
intro 6890
intro 6891
mp 6876 6889 6892
intro 6893
dne 6894
spec 6869 1 6895
= 6030 6701
imp 6897 89
all 6898
imp 6899 89
imp 6851 948
imp 1574 6901
imp 6858 948
imp 2117 6903
all 6904
spec 1264 127 2443
spec 6905 1 6906
spec 6902 620 6907
mp 1408 6908 2443
= 1 1797
refl 362
law 6911
subst 6910 362 5 2443 6912
mp 6821 2443 2443
intro 6914
intro 6915
mp 6824 2443 6916
intro 6917
dne 6918
subst 6726 5 362 6913 6919
mp 6900 6909 6920
mp 6867 6896 6921
= 6030 6706
imp 6923 89
all 6924
imp 6925 89
spec 6902 303 6907
mp 1408 6927 2443
mp 6814 2443 2443
intro 6929
intro 6930
mp 6817 6830 6931
intro 6932
dne 6933
subst 6808 5 362 6913 6934
mp 6926 6928 6935
mp 1999 6922 6936
mp 476 6863 6937
subst 6845 362 5 2443 6938
mp 6787 6840 6939
mp 6783 2443 6940
intro 6941
gen 6942
mp 951 6778 6943
intro 6944
dne 6945
mp 6743 2443 6946
intro 6947
gen 6948
mp 6721 6739 6949
intro 6950
dne 6951
mp 2023 2443 6952
intro 6953
= 1 2019
= 1079 0
subst 1643 5 0 2443 3800
spec 49 17 2443
subst 6956 0 5 6957 6958
refl 5972
law 6960
subst 6955 5972 0 6959 6961
spec 102 1 2443
subst 948 0 5972 6962 6963
mp 2023 2443 6964
intro 6965
mp 2297 6954 6966
intro 6967
dne 6968
intro 6969
intro 6970
intro 6971
gen 6972
gen 6973
gen 6974
gen 6975
gen 6976
mp 2031 6691 6977
intro 6978
* 1891 1
= 6980 161
imp 6981 89
all 6982
imp 6983 89
spec 6982 1 2443
* 1891 5
= 6986 1
* 127 70
* 142 163
= 6989 1449
refl 6988
law 6991
subst 6990 70 5 2443 6992
= 1 6989
= 6989 1
subst 6990 70 1400 6631 6992
subst 6995 6000 5965 6043 6996
subst 6994 6988 5965 6997 6992
* 2019 1
* 5967 5
= 7000 1
* 17 1079
* 127 6016
= 7003 1
* 1400 127
* 5946 1
* 5 362
= 7006 7007
spec 85 17 5976
spec 7008 127 7009
* 70 127
* 163 142
= 7012 6008
refl 7011
law 7014
subst 7013 70 1400 6631 7015
= 1 7012
all 6032
spec 86 17 2443
spec 7018 1 7019
spec 5992 127 7020
subst 7017 7011 7002 7021 7015
subst 7004 7011 7005 7016 7022
subst 7004 7005 5965 7010 7023
* 17 362
* 127 1797
= 7026 362
refl 7025
law 7028
subst 7027 362 1079 6025 7029
* 5967 1
* 127 1449
= 7031 7032
spec 7018 127 7019
spec 7033 1 7034
subst 7001 7025 7002 7030 7035
subst 7001 7002 5965 7024 7036
= 6986 64
refl 1256
law 7039
subst 7038 457 2019 6011 7040
subst 6987 6999 5965 7037 7041
subst 6987 5965 6988 6998 7042
subst 6987 6988 163 6993 7043
mp 1257 6985 7044
intro 7045
mp 6984 2443 7046
intro 7047
gen 7048
mp 947 2443 7049
intro 7050
dne 7051
intro 7052
gen 7053
gen 7054
gen 7055
mp 1987 6979 7056
intro 7057
= 25 17
imp 7059 89
all 7060
imp 7061 89
= 128 127
imp 7063 89
all 7064
imp 7065 89
imp 476 1717
all 7067
imp 7068 89
imp 392 7069
imp 7070 89
imp 7071 89
imp 605 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7066 7077
= 25 142
imp 7079 89
all 7080
imp 7081 89
imp 7082 1977
all 7083
spec 1980 5 2443
spec 7084 5 7085
spec 7078 1 7086
spec 107 5 2443
mp 7062 7087 7088
gen 7089
gen 7090
mp 1983 7058 7091
intro 7092
= 25 407
imp 7094 89
all 7095
imp 7096 89
imp 7097 1977
all 7098
all 7099
imp 1980 7100
all 7101
= 25 0
imp 7103 89
all 7104
imp 7105 89
imp 7106 1977
all 7107
all 7108
ind 1980
imp 524 1656
all 7111
imp 7112 89
imp 92 7113
imp 7114 89
imp 7115 89
imp 392 7116
imp 7117 89
spec 1975 1 2443
= 70 17
imp 7120 89
all 7121
imp 7122 89
imp 524 524
imp 392 7124
all 7125
imp 7126 89
imp 7123 7127
imp 7128 89
imp 7129 89
imp 948 7130
imp 7131 89
spec 1654 5 2443
mp 7106 7133 2443
subst 1643 5 0 7134 3800
spec 1664 1 2443
subst 7132 0 5 7135 7136
mp 7118 7119 7137
intro 7138
intro 7139
gen 7140
gen 7141
mp 7109 7110 7142
imp 1254 262
= 1682 17
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 531 7149
imp 7150 89
imp 601 7151
imp 7152 89
imp 7144 7153
imp 7154 89
imp 7155 89
all 7156
spec 1715 1 2443
spec 1714 5 7158
imp 1968 89
all 7160
imp 7161 89
imp 1849 89
all 7163
imp 3824 1977
= 25 620
imp 7166 89
all 7167
imp 7168 89
imp 7169 1977
all 7170
spec 7171 1 2443
spec 7165 17 7172
= 7 669
imp 7174 89
all 7175
imp 7176 89
spec 376 1 2443
spec 375 127 7178
= 128 669
imp 7180 89
all 7181
imp 7182 89
imp 743 201
imp 1948 7184
= 773 17
imp 7186 89
all 7187
imp 7188 89
= 773 5
imp 7190 89
all 7191
imp 7192 89
imp 123 7193
imp 7189 7194
all 7195
spec 140 208 2443
spec 7196 17 7197
spec 7185 407 7198
mp 7152 2443 2443
intro 7200
intro 7201
mp 7154 2443 7202
intro 7203
dne 7204
mp 601 7205 4294
mp 531 2443 2443
intro 7207
intro 7208
mp 7150 7206 7209
intro 7210
dne 7211
mp 531 7199 7212
mp 7183 7213 2443
mp 7177 7179 7214
mp 472 7173 7215
imp 1999 1833
all 7217
imp 7218 89
imp 605 7219
imp 7220 89
imp 7221 89
imp 476 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
spec 7225 1 2443
= 17 127
imp 1530 7229
= 340 303
imp 7231 89
all 7232
imp 7233 89
+ 1304 127
= 7235 142
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 1890 7240
imp 7241 89
imp 7234 7242
imp 7243 89
imp 7230 7244
imp 7245 89
imp 1999 392
imp 605 7247
all 7248
imp 7249 89
imp 476 7250
imp 7251 89
imp 7252 89
imp 524 7253
imp 7254 89
imp 7255 7224
imp 7246 7256
= 5 142
imp 2116 7258
+ 1575 17
= 7260 303
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 791 7265
imp 7266 89
imp 4023 7267
imp 7268 89
imp 7259 7269
imp 7270 89
imp 6867 392
imp 524 7272
all 7273
imp 7274 89
imp 1999 7275
imp 7276 89
imp 7277 89
imp 392 7278
imp 7279 89
imp 6867 7247
all 7281
imp 7282 89
imp 476 7283
imp 7284 89
imp 7285 89
imp 1999 7286
imp 7287 89
imp 7280 7288
imp 7271 7289
all 7290
imp 2440 1943
+ 2163 17
= 7293 127
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 1032 7298
imp 7299 89
imp 3545 7300
imp 7301 89
imp 7292 7302
imp 7303 89
imp 2108 392
imp 524 7305
all 7306
imp 7307 89
imp 6867 7308
imp 7309 89
imp 7310 89
imp 392 7311
imp 7312 89
imp 2108 1726
all 7314
imp 7315 89
imp 524 7316
imp 7317 89
imp 7318 89
imp 6867 7319
imp 7320 89
imp 7313 7321
imp 7304 7322
all 7323
all 7324
spec 1973 127 2443
spec 7325 17 7326
spec 7291 5 7327
spec 7257 1 7328
mp 1960 7329 2443
mp 1849 7330 2443
mp 1968 7228 7331
intro 7332
mp 7227 2443 7333
intro 7334
gen 7335
mp 7164 7216 7336
intro 7337
dne 7338
mp 7162 2443 7339
intro 7340
gen 7341
mp 7157 7159 7342
intro 7343
dne 7344
mp 1977 2443 7345
intro 7346
subst 7132 0 5 6957 7136
mp 7118 7119 7348
intro 7349
mp 1977 2443 7350
intro 7351
mp 2297 7347 7352
intro 7353
dne 7354
intro 7355
gen 7356
gen 7357
intro 7358
gen 7359
mp 7102 7143 7360
mp 1981 7093 7361
intro 7362
imp 476 7247
all 7364
imp 7365 89
imp 476 7366
imp 7367 89
imp 7368 89
imp 605 7369
imp 7370 89
imp 7371 7224
imp 1999 1717
all 7373
imp 7374 89
imp 392 7375
imp 7376 89
imp 7377 89
imp 476 7378
imp 7379 89
imp 524 7247
all 7381
imp 7382 89
imp 476 7383
imp 7384 89
imp 7385 89
imp 392 7386
imp 7387 89
imp 7380 7388
all 7389
spec 1737 17 2443
spec 7390 127 7391
spec 7372 1 7392
+ 142 1304
= 1775 7394
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
+ 142 4365
+ 303 1575
= 7402 7403
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7255 7371
imp 7410 7411
+ 303 3550
+ 127 2163
= 7413 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 476 7272
all 7422
imp 7423 89
imp 1999 7424
imp 7425 89
imp 7426 89
imp 605 7427
imp 7428 89
imp 7429 7280
imp 7421 7430
all 7431
+ 142 3597
+ 127 4579
= 7433 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 605 7305
all 7442
imp 7443 89
imp 6867 7444
imp 7445 89
imp 7446 89
imp 524 7447
imp 7448 89
imp 7449 7313
imp 7441 7450
all 7451
all 7452
spec 1854 127 2443
spec 7453 5 7454
spec 7432 17 7455
spec 7412 1 7456
imp 1530 1680
+ 1304 5
= 7459 142
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 1900 7464
imp 7465 89
imp 7234 7466
imp 7467 89
imp 7458 7468
imp 7469 89
+ 17 4365
= 7471 7403
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7470 7478
imp 1436 6439
= 1700 303
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 487 7485
imp 7486 89
imp 349 7487
imp 7488 89
imp 7480 7489
imp 7490 89
+ 620 362
= 1753 7492
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7491 7499
all 7500
spec 1941 17 2443
spec 7501 127 7502
spec 7479 5 7503
mp 1960 7504 2443
mp 7401 7457 7505
mp 1849 7506 2443
mp 1841 7393 7507
intro 7508
intro 7509
gen 7510
gen 7511
gen 7512
gen 7513
mp 1974 7363 7514
intro 7515
imp 2404 89
all 7517
= 1666 303
imp 7519 89
imp 531 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 349 7525
imp 7526 89
imp 1877 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
spec 1885 17 2443
spec 7532 5 7533
+ 303 1449
= 1798 7535
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
spec 7540 1 2443
+ 5 70
+ 127 4106
= 7544 7545
spec 1933 0 2443
= 1753 1
+ 163 17
= 7549 1
* 127 0
+ 142 7551
= 1 7552
= 7552 1
+ 127 0
add0 127
law 7556
= 7552 143
mul0 17
law 7559
refl 7545
law 7561
subst 7558 4106 0 7560 7562
subst 7554 7555 127 7557 7563
subst 7553 7545 127 7564 7562
= 5 127
imp 1254 7566
+ 362 17
= 7568 142
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 848 7573
imp 7574 89
imp 601 7575
imp 7576 89
imp 7567 7577
imp 7578 89
imp 4305 89
imp 1371 6439
+ 1449 5
= 7582 303
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 1859 7587
imp 7588 89
imp 468 7589
imp 7590 89
imp 7581 7591
imp 7592 89
imp 7593 2394
imp 7580 7594
+ 6846 1
= 7596 620
imp 7597 89
imp 4345 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7234 7603
imp 7604 89
imp 1593 7605
imp 7606 89
imp 1530 2480
= 7459 620
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 1900 7613
imp 7614 89
imp 7234 7615
imp 7616 89
imp 7608 7617
imp 7618 89
imp 7619 1902
imp 7607 7620
all 7621
= 1860 627
imp 7623 89
imp 1859 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 601 7629
imp 7630 89
imp 1438 7631
imp 7632 89
= 1 620
imp 1254 7634
= 1682 627
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 531 7640
imp 7641 89
imp 601 7642
imp 7643 89
imp 7635 7644
imp 7645 89
= 1666 620
imp 7646 7647
imp 7633 7648
all 7649
all 7650
spec 1929 127 2443
spec 7651 17 7652
spec 7622 1 7653
spec 7595 5 7654
mp 2404 7655 2443
mp 7579 7656 2443
subst 7550 127 7545 7565 7657
+ 1400 5
= 1 7549
= 7549 42
refl 1700
law 7662
subst 7661 70 1400 6631 7663
subst 7660 1700 7659 7664 7663
+ 5 1400
= 25 42
spec 15 5 2443
spec 7667 1400 7668
= 1753 25
refl 7544
law 7671
subst 7670 70 1400 6631 7672
subst 7548 7666 7659 7669 7673
subst 7548 7659 1700 7665 7674
subst 7548 1700 7545 7658 7675
mp 7546 7547 7676
intro 7677
mp 1935 7543 7678
intro 7679
mp 7542 2443 7680
intro 7681
gen 7682
mp 7518 7534 7683
intro 7684
dne 7685
intro 7686
gen 7687
gen 7688
gen 7689
mp 1942 7516 7690
intro 7691
+ 1891 1
= 7693 303
imp 7694 89
imp 1900 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 468 7700
imp 7701 89
imp 1372 7702
imp 7703 89
imp 7593 1864
imp 7704 7705
imp 468 7706
imp 7619 1905
imp 7607 7708
imp 7234 7709
all 7710
imp 7647 89
imp 531 7712
imp 7713 89
imp 7646 7714
imp 7633 7715
imp 601 7716
all 7717
all 7718
spec 1923 127 2443
spec 7719 17 7720
spec 7711 5 7721
spec 7707 1 7722
mp 601 7723 4294
mp 1871 7724 2443
mp 1693 7725 2443
mp 1667 2443 2443
intro 7727
intro 7728
mp 1669 7726 7729
intro 7730
dne 7731
mp 1667 2443 7732
intro 7733
= 553 1
mp 1681 2443 2443
intro 7736
intro 7737
mp 1692 2443 7738
intro 7739
dne 7740
mp 1254 7741 2443
spec 3 1 2443
= 553 13
= 457 1
spec 49 5 2443
= 457 1400
subst 7747 17 0 2443 6519
subst 7745 4517 0 7746 7748
refl 1666
law 7750
subst 7744 69 0 7749 7751
subst 7735 2 1 7743 7752
subst 7735 1 127 7742 7753
mp 1667 2443 7754
intro 7755
mp 1255 7734 7756
intro 7757
dne 7758
intro 7759
intro 7760
gen 7761
gen 7762
gen 7763
gen 7764
mp 1930 7692 7765
intro 7766
mp 601 4281 2443
= 553 142
imp 7769 89
imp 1948 7770
imp 7771 89
= 1949 303
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 1948 7777
imp 7778 89
imp 1890 7774
imp 7780 89
+ 2219 1
= 7782 620
imp 7783 89
imp 4345 7784
imp 7785 89
imp 1943 89
imp 2442 7787
+ 1765 1
= 7789 620
imp 7790 89
imp 4345 7791
imp 7792 89
imp 2447 1907
imp 7794 89
imp 7793 7795
imp 4341 7796
spec 4377 1 4426
spec 7797 17 7798
mp 4332 7799 2443
mp 7781 7800 2443
mp 1943 2443 2443
intro 7802
intro 7803
mp 7788 7801 7804
intro 7805
dne 7806
subst 7786 5 17 7807 2443
intro 7808
mp 1890 2443 2443
mp 7773 7810 2443
intro 7811
mp 7781 7809 7812
mp 1896 2443 7813
intro 7814
gen 7815
mp 7775 2443 7816
intro 7817
dne 7818
intro 7819
mp 7776 2443 2443
intro 7821
intro 7822
mp 7778 2443 7823
intro 7824
dne 7825
mp 7776 7820 7826
intro 7827
mp 1948 2443 2443
intro 7829
intro 7830
mp 7778 2443 7831
intro 7832
dne 7833
mp 1948 7828 7834
intro 7835
imp 1371 7258
imp 468 7779
imp 7838 89
imp 7837 7839
mp 7838 2443 2443
intro 7841
intro 7842
mp 7840 2443 7843
intro 7844
dne 7845
mp 468 7846 2443
mp 7779 7836 7847
intro 7848
mp 1861 7849 4467
intro 7850
mp 1859 7851 4475
intro 7852
mp 1864 7853 2443
mp 7772 2443 7854
intro 7855
gen 7856
mp 1866 7768 7857
intro 7858
dne 7859
intro 7860
intro 7861
intro 7862
gen 7863
gen 7864
gen 7865
gen 7866
mp 1924 7767 7867
intro 7868
= 303 208
imp 7870 89
all 7871
spec 446 142 2443
= 340 407
imp 7874 89
all 7875
imp 7876 89
= 340 669
imp 7878 89
all 7879
imp 7880 89
= 670 5
imp 7882 89
all 7883
imp 7884 89
imp 7885 353
imp 7881 7886
imp 123 353
imp 349 7888
all 7889
spec 140 51 2443
spec 7890 183 7891
spec 7887 142 7892
imp 112 344
spec 190 0 2443
spec 7894 17 7895
mp 4287 7896 4289
mp 7877 7893 7897
intro 7810
intro 7899
mp 1895 2443 7900
intro 7901
dne 7902
mp 1890 7898 7903
mp 7234 7873 7904
= 142 17
imp 1631 89
imp 7906 7907
imp 7908 89
= 670 6
imp 7910 89
all 7911
imp 7912 89
* 208 142
+ 7914 127
= 7915 620
imp 7916 89
imp 7913 7917
imp 7918 89
* 208 17
+ 7920 5
= 7921 620
imp 7922 89
imp 188 7923
imp 7924 89
= 128 303
imp 7926 89
all 7927
imp 7928 89
= 1365 127
imp 7930 89
all 7931
imp 7932 89
= 1524 5
imp 7934 89
all 7935
imp 7936 89
= 8 620
imp 7938 89
all 7939
imp 7940 89
= 303 1
imp 7941 7942
imp 7937 7943
spec 229 142 2443
spec 7944 17 7945
= 773 183
imp 7947 89
all 7948
imp 7949 89
* 6 127
+ 7951 17
= 7952 627
+ 58 142
= 7954 627
imp 7955 472
imp 7953 7956
imp 7950 7957
= 670 407
imp 7959 89
all 7960
imp 7961 89
* 183 5
+ 7963 127
= 7964 798
* 183 1
+ 7966 303
= 7967 798
imp 7968 219
imp 7965 7969
imp 7962 7970
all 7971
+ 671 1
= 7973 669
imp 7974 89
all 7975
imp 7976 89
* 407 5
+ 7978 142
= 7979 831
= 695 831
imp 7981 219
imp 7980 7982
imp 7977 7983
all 7984
all 7985
= 677 1270
= 680 1270
imp 7988 219
imp 7987 7989
imp 675 7990
all 7991
all 7992
all 7993
= 677 1532
= 680 1532
imp 7996 219
imp 7995 7997
imp 675 7998
all 7999
all 8000
all 8001
all 8002
spec 689 620 2443
spec 8003 1 8004
spec 7994 5 8005
spec 7986 127 8006
spec 7972 17 8007
spec 7958 142 8008
mp 188 8009 2443
mp 7922 8010 2443
mp 7916 8011 2443
mp 7933 7946 8012
= 7973 183
imp 8014 89
all 8015
imp 8016 89
* 6 303
+ 8018 142
= 8019 627
+ 58 17
= 8021 627
imp 8022 7941
imp 8020 8023
imp 8017 8024
+ 897 1
= 8026 407
imp 8027 89
all 8028
imp 8029 89
+ 7963 303
= 8031 798
+ 7966 127
= 8033 798
imp 8034 219
imp 8032 8035
imp 8030 8036
all 8037
+ 1317 1
= 8039 669
imp 8040 89
all 8041
imp 8042 89
+ 7978 620
= 8044 831
imp 8045 7982
imp 8043 8046
all 8047
all 8048
spec 7994 127 8005
spec 8049 5 8050
spec 8038 142 8051
spec 8025 17 8052
mp 7913 8053 2443
mp 7916 8054 2443
mp 7922 8055 2443
mp 7929 8013 8056
mp 7906 2443 8057
+ 7914 5
= 7915 8059
+ 1 142
= 8061 42
imp 8062 7906
+ 1 303
= 8064 13
imp 8065 4371
all 8066
spec 46 127 2443
spec 8067 5 8068
spec 8063 7914 8069
= 8019 1
= 627 1
= 7952 8021
refl 142
law 8074
subst 2480 142 17 8057 8075
refl 7921
law 8077
subst 8073 17 142 8076 8078
= 1 7952
subst 8080 7921 620 2443 8078
subst 8072 7921 8059 8079 8081
subst 8071 620 8059 8082 2443
mp 8060 8070 8083
mp 1631 8058 8084
intro 8085
intro 8086
mp 7922 2443 2443
intro 8088
intro 8089
mp 7924 2443 8090
intro 8091
dne 8092
mp 7922 8087 8093
intro 8094
mp 188 2443 2443
intro 8096
intro 8097
mp 7924 2443 8098
intro 8099
dne 8100
mp 188 8095 8101
intro 8102
+ 1079 17
= 8104 627
imp 8105 89
imp 7193 8106
imp 8107 89
subst 8108 303 208 2443 2443
mp 7925 8103 8109
intro 8110
mp 7916 2443 2443
intro 8112
intro 8113
mp 7918 2443 8114
intro 8115
dne 8116
mp 7916 8111 8117
intro 8118
mp 7913 2443 2443
intro 8120
intro 8121
mp 7918 2443 8122
intro 8123
dne 8124
mp 7913 8119 8125
intro 8126
= 7973 5
imp 8128 89
all 8129
imp 8130 89
* 1 303
+ 8132 142
= 8133 627
imp 8134 89
imp 8131 8135
imp 8136 89
subst 8137 303 208 2443 2443
mp 7919 8127 8138
mp 7909 2443 8139
intro 8140
gen 8141
mp 7872 7905 8142
intro 8143
dne 8144
intro 8145
intro 8146
gen 8147
gen 8148
gen 8149
gen 8150
gen 8151
gen 8152
mp 1917 7869 8153
intro 8154
= 1666 142
imp 8156 89
imp 531 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 353 8165
spec 1678 5 2443
spec 8166 1 8167
spec 3723 1 3724
spec 112 1 2443
mp 112 8169 8170
subst 206 0 1 2443 3729
mp 206 2443 8172
intro 8173
mp 3721 8171 8174
mp 353 8168 8175
imp 7518 89
imp 1905 89
all 8178
imp 8179 89
imp 468 8180
imp 8181 89
imp 4155 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
spec 8185 5 2443
imp 1864 7704
imp 1905 7607
all 8190
imp 7714 7633
all 8192
all 8193
spec 1875 127 2443
spec 8194 17 8195
spec 8191 5 8196
spec 8189 1 8197
mp 1670 8198 2443
mp 1871 8188 8199
intro 8200
mp 8187 2443 8201
intro 8202
gen 8203
mp 1672 2443 8204
intro 8205
dne 8206
mp 8177 2443 8207
intro 8208
gen 8209
mp 1675 8176 8210
intro 8211
dne 8212
mp 1884 2443 8213
intro 8214
imp 206 1489
+ 4179 1
= 8217 17
imp 8218 89
imp 487 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 353 8224
imp 8225 89
imp 8216 8226
imp 8227 89
spec 1882 0 2443
mp 8216 2443 4177
spec 5667 1 5668
mp 353 8231 2443
subst 262 1 0 2443 3968
mp 3720 8232 8233
intro 8234
dne 8235
intro 8236
mp 8225 8230 8237
intro 8238
mp 8228 8229 8239
intro 8240
mp 1884 2443 8241
intro 8242
mp 207 8215 8243
intro 8244
dne 8245
gen 8246
gen 8247
mp 1886 8155 8248
intro 8249
spec 5667 17 5668
= 340 183
imp 8252 89
all 8253
imp 8254 89
imp 201 353
imp 8255 8256
spec 7890 208 7891
spec 8257 17 8258
spec 7894 1 7895
mp 112 8260 8170
mp 344 8259 8261
mp 1669 2443 7209
intro 8263
dne 8264
mp 531 8262 8265
mp 601 8251 8266
subst 1680 17 0 2443 3962
mp 4282 8267 8268
intro 8269
dne 8270
intro 8271
mp 1438 2443 8272
spec 1865 1 2443
mp 1670 8274 2443
intro 8275
intro 8276
mp 1868 8273 8277
intro 8278
intro 8279
gen 8280
gen 8281
gen 8282
gen 8283
mp 1876 8250 8284
intro 8285
+ 127 69
+ 0 70
= 8287 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
spec 1763 1 2443
spec 1762 5 8296
+ 142 69
= 8298 8288
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
+ 142 70
= 8287 8306
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
+ 142 163
+ 303 362
= 8314 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
+ 303 163
+ 17 362
= 8323 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
= 8314 8324
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8331 8338
imp 8322 8339
+ 303 1797
= 8341 1808
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
= 8341 1799
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 1806 8355
imp 8348 8356
all 8357
spec 1795 1 2443
spec 1794 5 8359
spec 8358 17 8360
spec 8340 0 8361
+ 127 70
= 8298 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
= 1753 8315
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 8331 8377
spec 1818 1 2443
spec 1817 17 8379
spec 8378 5 8380
= 70 303
imp 8382 89
all 8383
imp 8384 89
+ 303 4365
+ 17 1575
= 8386 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8394 8331
imp 8385 8395
= 362 620
imp 8397 89
all 8398
imp 8399 89
+ 127 3550
+ 17 2163
= 8401 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8409 1806
imp 8400 8410
all 8411
spec 1828 1 2443
spec 1827 127 8413
spec 8412 17 8414
spec 8396 5 8415
mp 1838 2443 2443
intro 8417
intro 8418
mp 1840 2443 8419
intro 8420
dne 8421
mp 605 2443 2443
intro 8423
intro 8424
mp 1837 8422 8425
intro 8426
dne 8427
mp 605 8416 8428
mp 1774 8429 2443
mp 8370 8381 8430
mp 8313 8362 8431
spec 1831 1 2443
spec 1830 17 8433
mp 524 2443 2443
intro 8435
intro 8436
mp 1840 2443 8437
intro 8438
dne 8439
mp 524 8434 8440
mp 8305 8432 8441
mp 8295 8297 8442
mp 392 2443 8443
mp 605 2443 8428
imp 1999 524
imp 476 8446
all 8447
imp 8448 89
imp 8385 8449
imp 8450 89
imp 8451 89
imp 6645 8452
mp 8451 2443 2443
intro 8454
intro 8455
mp 8453 2443 8456
intro 8457
dne 8458
mp 8448 2443 2443
intro 8460
intro 8461
mp 8450 8459 8462
intro 8463
dne 8464
spec 8447 1 8465
+ 303 69
= 8467 8288
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
spec 1762 127 8296
= 8467 8306
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
+ 620 163
= 8483 8315
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
= 8483 8324
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 8331 8497
imp 8490 8498
+ 627 1797
= 8500 1808
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
= 8500 1799
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 1806 8514
imp 8507 8515
all 8516
spec 1794 127 8359
spec 8517 17 8518
spec 8499 0 8519
+ 303 70
= 8298 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
spec 8378 127 8380
= 70 620
imp 8530 89
all 8531
imp 8532 89
= 7413 8402
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 8331
imp 8533 8541
= 362 627
imp 8543 89
all 8544
imp 8545 89
+ 127 3597
+ 17 4579
= 8547 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 1806
imp 8546 8556
all 8557
spec 1827 142 8413
spec 8558 17 8559
spec 8542 127 8560
mp 476 8561 2443
+ 142 1575
= 8386 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
+ 620 3550
= 8571 8402
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
+ 17 3550
+ 620 2163
= 8579 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8578 8587
+ 17 3597
= 8589 7434
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8555 8596
all 8597
spec 1818 142 2443
spec 8598 127 8599
spec 8588 17 8600
mp 8570 8601 2443
mp 7410 8562 8602
mp 8528 8529 8603
mp 8482 8520 8604
mp 524 8434 2443
mp 8305 8605 8606
mp 8474 8475 8607
mp 605 8466 8608
mp 476 8609 2443
intro 8610
intro 8611
gen 8612
mp 1843 8445 8613
intro 8614
mp 1846 8444 8615
intro 8616
intro 8617
intro 8618
gen 8619
gen 8620
gen 8621
gen 8622
mp 1855 8286 8623
intro 8624
+ 0 1449
= 1798 8626
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
+ 17 7551
= 8634 1754
imp 8635 89
all 8636
imp 8637 89
spec 8631 0 2443
+ 5 4106
= 8640 8288
spec 8636 1 2443
= 8634 1
= 163 1
+ 0 163
= 1 8645
= 8645 1
+ 0 1400
spec 3 1400 2443
= 8645 2
refl 8288
law 8651
subst 8650 70 1400 6631 8652
subst 8647 8648 1400 8649 8653
subst 8646 8288 1400 8654 8652
subst 8644 1400 8288 8655 6631
subst 6630 70 5 2443 6633
subst 1906 70 8288 8656 8657
+ 5 0
add0 5
law 8660
= 8634 25
refl 8640
law 8663
subst 8662 4106 0 7560 8664
subst 8643 8659 5 8661 8665
subst 8643 5 8288 8658 8666
mp 8641 8642 8667
intro 8668
mp 8638 8639 8669
intro 8670
mp 8633 2443 8671
intro 8672
gen 8673
mp 947 2443 8674
intro 8675
dne 8676
intro 8677
gen 8678
gen 8679
mp 1832 8625 8680
intro 8681
+ 127 1575
= 7402 8683
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
+ 142 2163
= 7413 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
+ 620 3597
+ 303 4579
= 8699 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
* 627 457
+ 303 8708
= 8709 8691
imp 8710 89
all 8711
imp 8712 89
spec 8705 69 2443
* 620 69
+ 142 8715
* 620 70
+ 127 8717
= 8716 8718
spec 8711 70 2443
= 8709 1
* 6853 5
+ 142 8722
* 627 127
* 8724 17
+ 303 8725
= 8726 1
+ 303 6853
= 8728 1
= 7402 1
+ 127 6854
* 8724 5
+ 142 8732
= 8733 1
* 17 620
* 1 8735
+ 8736 127
* 627 163
+ 142 8738
= 1 8739
= 8739 1
+ 127 8736
= 143 8061
spec 15 127 2443
spec 8743 8736 8744
= 8739 143
= 8738 1
* 620 1400
* 627 5946
= 8749 1
* 1 6853
* 5 8724
= 8752 59
spec 3740 17 3741
refl 8751
law 8755
subst 8753 6853 8735 8754 8756
* 3737 17
* 866 1
* 5 2163
= 8759 8760
spec 85 620 5976
spec 8761 17 8762
* 1575 17
* 3550 127
= 8765 1079
refl 8764
law 8767
subst 8766 1575 3737 3742 8768
= 1 8765
* 3550 1
* 627 59
= 8771 8772
* 3597 1
* 798 59
= 8774 8775
all 8776
spec 86 620 2443
spec 8777 1 8778
spec 8773 17 8779
subst 8770 8764 8748 8780 8768
subst 8750 8764 8758 8769 8781
subst 8750 8758 8751 8763 8782
subst 8750 8751 8736 8757 8783
= 8738 2163
refl 8717
law 8786
subst 8785 70 1400 6631 8787
subst 8747 8748 8736 8784 8788
refl 8718
law 8790
subst 8746 8717 8736 8789 8791
subst 8741 8742 8737 8745 8792
subst 8740 8718 8737 8793 8791
= 8733 143
= 8732 1
* 8735 1
* 127 627
* 8798 5
= 8799 1
* 17 3737
* 127 866
= 8802 1
* 1400 620
spec 7008 620 7009
* 70 620
* 163 627
= 8807 3739
refl 8806
law 8809
subst 8808 70 1400 6631 8810
= 1 8807
spec 5992 620 7020
subst 8812 8806 8801 8813 8810
subst 8803 8806 8804 8811 8814
subst 8803 8804 8736 8805 8815
* 17 1575
* 127 3550
= 8818 362
refl 8817
law 8820
subst 8819 1575 3737 3742 8821
* 8798 1
* 127 2163
= 8823 8824
spec 7018 620 7019
spec 8825 1 8826
subst 8800 8817 8801 8822 8827
subst 8800 8801 8736 8816 8828
= 8732 64
refl 6854
law 8831
subst 8830 6853 8735 8754 8832
subst 8796 8797 8736 8829 8833
refl 8731
law 8835
subst 8795 6854 8736 8834 8836
subst 8734 8742 8737 8745 8837
subst 8734 8737 8718 8794 8838
+ 142 64
= 7402 8840
= 1 8724
refl 6853
law 8843
subst 8842 6853 303 2443 8844
refl 1767
law 8846
subst 8841 303 6853 8845 8847
subst 8730 8731 8718 8839 8848
subst 8729 1767 8718 8849 2443
+ 303 1400
= 8726 8851
refl 8723
law 8853
subst 8852 6853 303 2443 8854
subst 8727 1766 8718 8850 8855
* 5 8735
+ 8857 142
= 1 8726
+ 142 8857
= 1365 8064
spec 15 142 2443
spec 8861 8857 8862
= 8726 1365
= 8725 1
* 8735 5
* 8798 17
= 8867 1
* 17 958
* 17 627
* 127 8870
= 8871 1
* 5972 620
= 6999 7025
spec 5993 17 5994
spec 8874 620 8875
* 69 620
* 457 627
= 8878 3739
refl 8877
law 8880
subst 8879 69 5972 6512 8881
= 1 8878
= 1256 6988
spec 7018 5 7019
spec 8884 620 8885
subst 8883 8877 8869 8886 8881
subst 8872 8877 8873 8882 8887
subst 8872 8873 8857 8876 8888
* 17 4365
* 627 17
* 127 8891
= 8892 362
spec 3740 5 3741
refl 8890
law 8895
subst 8893 4365 958 8894 8896
spec 8825 5 8826
subst 8868 8890 8869 8897 8898
subst 8868 8869 8857 8889 8899
= 8725 1400
refl 8722
law 8902
subst 8901 6853 8735 8754 8903
subst 8865 8866 8857 8900 8904
subst 8864 8722 8857 8905 8854
subst 8727 8860 8858 8863 8906
subst 8859 8723 8858 8907 8854
= 8709 1365
= 8708 1
* 620 5972
* 627 2019
= 8912 1
* 5 6853
* 17 8724
= 8915 70
refl 8914
law 8917
subst 8916 6853 8735 8754 8918
* 958 17
* 8870 1
* 17 2163
= 8921 8922
spec 5993 620 5994
spec 8923 17 8924
* 4365 17
* 8891 127
= 8927 1079
refl 8926
law 8929
subst 8928 4365 958 8894 8930
= 1 8927
* 8891 1
* 627 70
= 8933 8934
spec 8777 5 8778
spec 8935 17 8936
subst 8932 8926 8911 8937 8930
subst 8913 8926 8920 8931 8938
subst 8913 8920 8914 8925 8939
subst 8913 8914 8857 8919 8940
= 8708 2163
refl 8715
law 8943
subst 8942 69 5972 6512 8944
subst 8910 8911 8857 8941 8945
refl 8716
law 8947
subst 8909 8715 8857 8946 8948
subst 8721 8860 8858 8863 8949
subst 8721 8858 8723 8908 8950
subst 8721 8723 8718 8856 8951
mp 8719 8720 8952
intro 8953
mp 8713 8714 8954
intro 8955
mp 8707 2443 8956
intro 8957
gen 8958
mp 1770 2443 8959
intro 8960
dne 8961
mp 8698 2443 8962
intro 8963
gen 8964
mp 1773 2443 8965
intro 8966
dne 8967
mp 8690 2443 8968
intro 8969
gen 8970
mp 1822 2443 8971
intro 8972
dne 8973
intro 8974
intro 8975
gen 8976
gen 8977
gen 8978
gen 8979
mp 1829 8682 8980
intro 8981
spec 7408 1 2443
= 1799 1798
spec 7396 5 2443
+ 142 6846
= 1 8986
refl 1798
law 8988
subst 8987 1798 1799 2443 8989
mp 8984 8985 8990
intro 8991
mp 7398 8983 8992
intro 8993
mp 7410 2443 8994
intro 8995
gen 8996
mp 1802 2443 8997
intro 8998
dne 8999
mp 7401 2443 9000
intro 9001
gen 9002
mp 1805 2443 9003
intro 9004
dne 9005
intro 9006
gen 9007
gen 9008
gen 9009
mp 1819 8982 9010
intro 9011
= 8386 8683
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
= 8571 8691
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
+ 627 3597
= 9027 8700
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
+ 798 3635
+ 620 3882
= 9035 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
* 798 148
+ 627 9044
= 9045 8700
imp 9046 89
all 9047
imp 9048 89
spec 9041 150 2443
* 627 150
+ 620 9051
* 627 25
+ 142 9053
= 9052 9054
spec 9047 25 2443
= 9045 1
+ 620 8724
+ 9058 3550
* 798 142
+ 627 9060
+ 9061 3687
= 9062 1
+ 303 8891
+ 9064 3550
+ 620 4398
+ 9066 3687
= 9067 1
+ 7413 8891
+ 620 3687
+ 9070 4398
= 9071 1
+ 8691 8891
+ 303 3597
+ 9074 4398
= 9075 1
+ 8870 142
+ 3739 9077
* 798 150
+ 303 9079
= 1 9080
= 9080 1
+ 3739 8870
+ 142 9083
* 127 798
+ 1033 9085
+ 303 9086
= 9087 1
+ 142 8870
+ 3739 9089
+ 303 9085
+ 1033 9091
+ 1033 1
= 9092 9093
spec 8861 8870 8862
refl 9090
law 9096
subst 9094 9089 9077 9095 9097
+ 303 9093
+ 1033 1365
= 9099 9100
+ 620 8
+ 5 1524
= 9102 9103
all 9104
spec 34 142 2443
spec 9105 3739 9106
spec 9101 8870 9107
subst 9088 9090 9078 9098 9108
= 9080 1365
= 9079 1
* 627 42
+ 5 127
* 798 9113
= 9114 1
+ 2163 8891
+ 3597 4398
= 9117 1
+ 3739 8891
+ 1033 4398
= 9120 9093
* 1 798
= 4579 9122
spec 66 627 2443
spec 9123 17 9124
refl 9119
law 9126
subst 9121 8891 8870 9125 9127
+ 1 4398
= 9117 9129
spec 9123 1 9124
refl 9116
law 9132
subst 9130 2163 3739 9131 9133
subst 9118 9119 9083 9128 9134
* 798 8
+ 3597 4579
= 9136 9137
* 831 8
+ 3635 3882
= 9139 9140
all 9141
spec 74 627 2443
spec 9142 1 9143
spec 9138 17 9144
subst 9115 9116 9083 9135 9145
= 9079 4579
+ 1 127
= 128 9148
spec 15 17 2443
spec 9149 1 9150
refl 9053
law 9152
subst 9147 25 42 9151 9153
subst 9111 9112 9083 9146 9154
refl 9054
law 9156
subst 9110 9053 9083 9155 9157
subst 9082 9084 9078 9109 9158
subst 9081 9054 9078 9159 9157
+ 3739 142
+ 9161 8870
+ 1033 303
+ 9163 9085
= 9164 1
+ 9163 1
= 9166 9100
* 17 831
+ 9168 5
+ 9169 1
+ 9168 8
= 9170 9171
all 9172
spec 23 3739 2443
spec 9173 142 9174
spec 9167 8870 9175
subst 9165 9090 9078 9098 9176
+ 9161 8891
+ 9163 4398
= 9179 9166
refl 9178
law 9181
subst 9180 8891 8870 9125 9182
= 9075 9129
= 9074 1
+ 142 3739
spec 8861 3739 8862
= 9074 1365
refl 8691
law 9189
subst 9188 2163 3739 9131 9190
subst 9185 9186 9161 9187 9191
refl 9073
law 9193
subst 9184 8691 9161 9192 9194
subst 9076 9178 9162 9183 9195
subst 9076 9162 9078 9177 9196
subst 9076 9078 9054 9160 9197
= 9071 9129
refl 9069
law 9200
subst 9199 7413 8691 2443 9201
subst 9072 9073 9054 9198 9202
+ 8870 303
+ 866 9204
= 1 9071
+ 866 303
+ 9207 8870
* 17 798
+ 9209 620
+ 9210 9085
= 9211 1
+ 303 8870
+ 866 9213
+ 620 9085
+ 9209 9215
+ 9209 1
= 9216 9217
+ 1 620
= 1524 9219
spec 15 303 2443
spec 9220 8870 9221
refl 9214
law 9223
subst 9218 9213 9204 9222 9224
+ 9210 1
+ 9209 1524
= 9226 9227
* 127 831
+ 9229 5
+ 9230 1
+ 9229 8
= 9231 9232
all 9233
spec 23 866 2443
spec 9234 303 9235
spec 9228 8870 9236
subst 9212 9214 9205 9225 9237
+ 9207 8891
+ 9210 4398
= 9240 9226
refl 9239
law 9242
subst 9241 8891 8870 9125 9243
= 9070 1
+ 303 866
spec 9220 866 9221
= 9070 1524
spec 9123 5 9124
refl 7413
law 9250
subst 9248 3550 866 9249 9251
subst 9245 9246 9207 9247 9252
subst 9199 7413 9207 9253 9201
subst 9072 9239 9208 9244 9254
subst 9072 9208 9205 9238 9255
subst 9206 9069 9205 9256 9201
+ 9204 866
+ 9085 620
+ 9259 9209
= 9260 1
+ 8870 9207
+ 9085 9217
+ 9085 1
+ 9209 9264
= 9263 9265
* 142 831
+ 9267 8
+ 9267 1
+ 5 9269
= 9268 9270
all 9271
spec 34 8870 2443
spec 9272 866 9273
spec 9266 303 9274
+ 8870 9246
+ 620 9209
+ 9085 9277
= 9278 9264
refl 9276
law 9280
subst 9279 9246 9207 9247 9281
+ 9259 1
+ 9085 1524
= 9283 9284
+ 9267 5
+ 9286 1
= 9287 9268
all 9288
spec 23 8870 2443
spec 9289 303 9290
spec 9285 866 9291
subst 9261 9276 9262 9282 9292
subst 9261 9262 9205 9275 9293
+ 9204 3550
+ 9259 3687
= 9296 9283
refl 9295
law 9298
subst 9297 3550 866 9249 9299
+ 1 3687
= 9067 9301
= 9066 1
= 9066 1524
refl 9064
law 9305
subst 9304 8891 8870 9125 9306
subst 9303 9213 9204 9222 9307
refl 9065
law 9309
subst 9302 9064 9204 9308 9310
subst 9068 9295 9258 9300 9311
subst 9068 9258 9205 9294 9312
subst 9068 9205 9069 9257 9313
subst 9068 9069 9054 9203 9314
= 9062 9301
refl 9059
law 9317
subst 9316 9058 9064 2443 9318
subst 9063 9065 9054 9315 9319
+ 8798 620
+ 866 9321
= 1 9062
+ 9321 866
* 142 798
+ 9325 627
+ 9326 9209
= 9327 1
+ 866 620
+ 8798 9329
+ 9325 9217
+ 9325 1
+ 9209 9332
= 9331 9333
* 303 831
+ 9335 8
+ 9335 1
+ 5 9337
= 9336 9338
all 9339
spec 34 8798 2443
spec 9340 866 9341
spec 9334 620 9342
+ 620 866
+ 8798 9344
+ 627 9209
+ 9325 9346
= 9347 9332
+ 1 627
= 2118 9349
spec 15 620 2443
spec 9350 866 9351
refl 9345
law 9353
subst 9348 9344 9329 9352 9354
+ 9326 1
+ 9325 2118
= 9356 9357
+ 9335 5
+ 9359 1
= 9360 9336
all 9361
spec 23 8798 2443
spec 9362 620 9363
spec 9358 866 9364
subst 9328 9345 9330 9355 9365
subst 9328 9330 9322 9343 9366
+ 9321 3550
+ 9326 3687
= 9369 9356
refl 9368
law 9371
subst 9370 3550 866 9249 9372
= 9061 1
+ 620 8798
spec 9350 8798 9351
= 9061 2118
spec 9123 127 9124
refl 9058
law 9379
subst 9377 8724 8798 9378 9380
subst 9374 9375 9321 9376 9381
subst 9316 9058 9321 9382 9318
subst 9063 9368 9324 9373 9383
subst 9063 9324 9322 9367 9384
subst 9323 9059 9322 9385 9318
+ 866 8798
+ 620 9387
+ 9209 9325
+ 627 9389
= 9390 1
+ 866 9375
+ 627 9325
+ 9209 9393
= 9394 9217
refl 9392
law 9396
subst 9395 9375 9321 9376 9397
+ 627 9217
+ 9209 2118
= 9399 9400
+ 798 8
+ 5 4534
= 9402 9403
all 9404
spec 34 620 2443
spec 9405 866 9406
spec 9401 8798 9407
subst 9391 9392 9322 9398 9408
= 9045 2118
= 9044 1
* 627 9113
* 798 2453
= 9413 1
+ 3550 8724
+ 3687 9060
= 9416 1
+ 866 8724
+ 9209 9060
= 9419 9217
refl 9418
law 9421
subst 9420 8724 8798 9378 9422
+ 1 9060
= 9416 9424
refl 9415
law 9426
subst 9425 3550 866 9249 9427
subst 9417 9418 9387 9423 9428
* 798 25
+ 3687 4579
= 9430 9431
spec 9142 5 9143
spec 9432 127 9433
subst 9414 9415 9387 9429 9434
= 9044 4579
spec 8743 5 8744
refl 9051
law 9438
subst 9436 150 9113 9437 9439
subst 9411 9412 9387 9435 9440
refl 9052
law 9442
subst 9410 9051 9387 9441 9443
subst 9057 9388 9322 9409 9444
subst 9057 9322 9059 9386 9445
subst 9057 9059 9054 9320 9446
mp 9055 9056 9447
intro 9448
mp 9049 9050 9449
intro 9450
mp 9043 2443 9451
intro 9452
gen 9453
mp 8694 2443 9454
intro 9455
dne 9456
mp 9034 2443 9457
intro 9458
gen 9459
mp 8697 2443 9460
intro 9461
dne 9462
mp 9026 2443 9463
intro 9464
gen 9465
mp 1770 2443 9466
intro 9467
dne 9468
mp 9019 2443 9469
intro 9470
gen 9471
mp 1773 2443 9472
intro 9473
dne 9474
intro 9475
intro 9476
gen 9477
gen 9478
gen 9479
gen 9480
mp 1796 9012 9481
intro 9482
+ 127 161
= 1449 9484
imp 9485 89
all 9486
imp 9487 89
= 1449 161
imp 9489 89
all 9490
imp 9491 89
= 1304 2487
imp 9493 89
all 9494
imp 9495 89
= 1304 142
imp 9497 89
all 9498
imp 9499 89
imp 9496 9500
imp 1308 9501
= 1575 18
imp 9503 89
all 9504
imp 9505 89
= 1575 17
imp 9507 89
all 9508
imp 9509 89
imp 9506 9510
imp 1618 9511
all 9512
spec 1751 127 2443
spec 9513 17 9514
spec 9502 163 9515
= 163 163
spec 9490 5 2443
refl 163
law 9519
mp 9517 9518 9520
intro 9521
mp 9492 9516 9522
= 362 1753
spec 9486 1 2443
= 1797 1
= 1 9484
refl 1753
law 9528
subst 9527 1753 1754 2443 9529
+ 0 1797
= 1 9531
= 9531 1
+ 0 1079
spec 3 1079 2443
= 9531 2
refl 1754
law 9537
subst 9536 362 1079 6025 9538
subst 9533 9534 1079 9535 9539
subst 9532 1754 1079 9540 9538
subst 9526 1079 1754 9541 6025
subst 9526 1754 1753 9530 9542
mp 9524 9525 9543
intro 9544
mp 9488 9523 9545
mp 1823 2443 9546
intro 9547
gen 9548
mp 1757 2443 9549
intro 9550
dne 9551
mp 366 2443 9552
intro 9553
gen 9554
mp 1760 2443 9555
intro 9556
dne 9557
intro 9558
gen 9559
gen 9560
mp 1764 9483 9561
intro 9562
+ 5 17
= 362 9564
imp 9565 89
all 9566
imp 9567 89
= 1449 17
imp 9569 89
all 9570
imp 9571 89
= 1449 18
imp 9573 89
all 9574
imp 9575 89
imp 9576 1453
imp 9572 9577
= 1304 18
imp 9579 89
all 9580
imp 9581 89
imp 9582 1308
imp 1412 9583
all 9584
spec 1746 17 2443
spec 9585 1 9586
spec 9578 5 9587
mp 952 9588 2443
spec 7667 1 7668
subst 1453 8 13 9590 2443
mp 9568 9589 9591
intro 9592
intro 9593
gen 9594
gen 9595
gen 9596
mp 1752 9563 9597
intro 9598
= 1449 246
imp 9600 89
all 9601
= 1304 127
imp 9603 89
all 9604
imp 9605 89
+ 4654 1
= 9607 142
imp 9608 89
all 9609
imp 9610 89
spec 102 142 2443
subst 1618 0 17 8268 9612
intro 9613
= 128 0
imp 9615 89
all 9616
imp 9617 89
spec 1654 17 2443
+ 127 142
+ 9620 1
+ 0 142
= 9621 9622
imp 9623 89
all 9624
imp 9625 89
+ 2487 1
+ 0 5
= 9627 9628
imp 9629 89
all 9630
imp 9631 89
= 143 0
imp 9633 89
all 9634
imp 9635 89
imp 9632 9636
+ 583 1
= 9638 18
imp 9639 89
all 9640
imp 9641 89
imp 9642 3829
all 9643
spec 181 17 2443
spec 9644 0 9645
spec 9637 127 9646
= 9607 9622
imp 9648 89
all 9649
imp 9650 89
= 9621 4654
imp 9652 89
all 9653
imp 9654 89
+ 142 303
+ 9656 1
= 9657 4771
imp 9658 89
all 9659
imp 9660 89
+ 4771 1
= 9662 5
imp 9663 89
all 9664
imp 9665 89
= 9657 5
imp 9667 89
all 9668
imp 9669 89
imp 9666 9670
imp 9661 9671
+ 0 127
+ 303 620
+ 9674 1
= 9675 17
imp 9676 89
all 9677
imp 9678 89
= 9675 5
imp 9680 89
all 9681
imp 9682 89
imp 123 9683
imp 9679 9684
all 9685
+ 17 127
spec 140 9687 2443
spec 9686 246 9688
spec 9672 9673 9689
= 9687 246
= 9620 1
imp 9692 9670
spec 125 9687 2443
spec 9693 246 9694
spec 8743 17 8744
refl 246
law 9697
subst 4655 246 9687 9696 9698
mp 9691 9695 9699
mp 9655 9690 9700
= 143 9622
imp 9702 89
all 9703
imp 9704 89
= 9662 303
imp 9706 89
all 9707
imp 9708 89
= 1365 5
imp 9710 89
all 9711
imp 9712 89
imp 9713 9666
imp 9709 9714
+ 620 303
+ 9716 1
= 9717 17
imp 9718 89
all 9719
imp 9720 89
= 9717 5
imp 9722 89
all 9723
imp 9724 89
imp 123 9725
imp 9721 9726
all 9727
spec 140 246 2443
spec 9728 127 9729
spec 9715 9673 9730
mp 9611 9731 2443
= 127 9673
imp 3810 9713
spec 125 127 2443
spec 9734 9673 9735
= 1 9622
spec 3 127 2443
refl 9673
law 9739
subst 9737 9673 127 9738 9740
mp 9733 9736 9741
mp 9705 9732 9742
mp 9651 9701 9743
mp 9626 9647 9744
mp 9618 9619 9745
mp 1254 9614 9746
intro 9747
= 7789 142
imp 9749 89
all 9750
imp 9751 89
= 9607 1765
imp 9753 89
all 9754
imp 9755 89
= 9662 6853
imp 9757 89
all 9758
imp 9759 89
+ 6853 1
= 9761 5
imp 9762 89
all 9763
imp 9764 89
imp 9765 9666
imp 9760 9766
spec 9728 1449 9729
spec 9767 127 9768
= 246 1449
= 4654 1
imp 9771 9666
spec 125 246 2443
spec 9772 1449 9773
= 1 1765
refl 1449
law 9776
subst 9775 1449 246 2443 9777
mp 9770 9774 9778
mp 9756 9769 9779
= 7596 142
imp 9781 89
all 9782
imp 9783 89
= 7789 6846
imp 9785 89
all 9786
imp 9787 89
= 9761 5787
imp 9789 89
all 9790
imp 9791 89
+ 5787 1
= 9793 5
imp 9794 89
all 9795
imp 9796 89
imp 9797 9765
imp 9792 9798
+ 8724 1
= 9800 17
imp 9801 89
all 9802
imp 9803 89
= 9800 5
imp 9805 89
all 9806
imp 9807 89
imp 123 9808
imp 9804 9809
all 9810
spec 140 1449 2443
spec 9811 1797 9812
spec 9799 127 9813
= 1365 303
imp 9815 89
all 9816
imp 9817 89
= 1524 620
imp 9819 89
all 9820
imp 9821 89
= 9761 4365
imp 9823 89
all 9824
imp 9825 89
imp 123 9826
imp 9822 9827
= 2118 627
imp 9829 89
all 9830
imp 9831 89
+ 8891 1
= 9833 3550
imp 9834 89
all 9835
imp 9836 89
imp 123 9837
imp 9832 9838
all 9839
= 4534 127
imp 9841 89
all 9842
imp 9843 89
= 3688 163
imp 9845 89
all 9846
imp 9847 89
imp 123 9848
imp 9844 9849
all 9850
all 9851
spec 172 142 2443
spec 9852 142 9853
spec 9840 1 9854
spec 9828 5 9855
spec 107 142 2443
mp 9818 9856 9857
imp 396 388
spec 221 5 2443
spec 9859 1 9860
mp 215 9861 2443
mp 219 9858 9862
mp 9788 9814 9863
= 1797 127
= 6846 1
imp 9866 9797
spec 125 1797 2443
spec 9867 127 9868
mp 9865 9869 2443
mp 9784 9864 9870
mp 9752 9780 9871
mp 9611 9748 9872
mp 9606 2443 9873
intro 9874
= 1575 142
imp 9876 89
all 9877
imp 9878 89
spec 9877 1 2443
= 7394 4654
+ 1 4365
= 9882 8061
= 4365 142
imp 9883 9884
+ 1 8891
= 9886 13
= 8891 5
imp 9887 9888
all 9889
spec 46 1304 2443
spec 9890 127 9891
spec 9885 142 9892
= 8386 1
+ 6846 1304
+ 5787 4365
= 9896 1
* 303 25
* 620 150
= 9899 1
= 9899 1575
refl 9898
law 9902
subst 9901 25 5 2443 9903
subst 9900 1765 4654 2443 9904
= 1 9899
* 620 128
+ 5787 1575
= 9907 9908
* 627 8
+ 3550 2163
= 9910 9911
all 9912
spec 74 303 2443
spec 9913 17 9914
spec 9909 1 9915
subst 9906 9898 9895 9916 9903
subst 9897 9898 4654 9905 9917
= 8386 9882
= 1 5787
refl 6846
law 9921
subst 9920 6846 142 2443 9922
refl 7394
law 9924
subst 9919 142 6846 9923 9925
subst 9894 9895 4654 9918 9926
mp 9881 9893 9927
mp 9603 9880 9928
intro 9929
mp 9879 2443 9930
intro 9931
gen 9932
mp 122 2443 9933
intro 9934
dne 9935
mp 9606 2443 9936
intro 9937
mp 215 9875 9938
intro 9939
dne 9940
mp 9606 2443 9941
intro 9942
gen 9943
mp 9602 2443 9944
intro 9945
dne 9946
mp 9572 2443 9947
intro 9948
gen 9949
mp 365 2443 9950
intro 9951
dne 9952
intro 9953
intro 9954
gen 9955
gen 9956
gen 9957
mp 1747 9599 9958
intro 9959
mp 1722 2443 2443
intro 9961
intro 9962
mp 1724 2443 9963
intro 9964
dne 9965
mp 392 2443 2443
intro 9967
intro 9968
mp 1721 9966 9969
intro 9970
dne 9971
mp 392 2443 9972
mp 1724 2443 8437
intro 9974
dne 9975
mp 524 2443 9976
imp 605 524
imp 476 9978
all 9979
imp 9980 89
imp 6524 9981
imp 9982 89
imp 9983 89
imp 6645 9984
mp 9983 2443 2443
intro 9986
intro 9987
mp 9985 2443 9988
intro 9989
dne 9990
mp 9980 2443 2443
intro 9992
intro 9993
mp 9982 9991 9994
intro 9995
dne 9996
spec 9979 1 9997
mp 605 9998 2443
mp 524 9999 2443
intro 10000
intro 10001
gen 10002
mp 1728 9977 10003
intro 10004
mp 1731 9973 10005
intro 10006
intro 10007
gen 10008
gen 10009
gen 10010
mp 1738 9960 10011
intro 10012
imp 1693 89
all 10014
imp 10015 89
imp 7593 89
all 10017
imp 10018 89
spec 10017 1 2443
imp 1864 7593
imp 1905 7619
all 10022
imp 7714 7646
all 10024
all 10025
spec 1697 127 2443
spec 10026 17 10027
spec 10023 5 10028
spec 10021 1 10029
mp 1670 10030 2443
mp 1693 10020 10031
intro 10032
mp 10019 2443 10033
intro 10034
gen 10035
mp 1672 2443 10036
intro 10037
dne 10038
mp 10016 2443 10039
intro 10040
gen 10041
mp 1675 8176 10042
intro 10043
dne 10044
mp 1714 2443 10045
intro 10046
= 5 5
imp 206 10048
+ 59 17
= 10050 17
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
imp 201 10055
imp 10056 89
imp 353 10057
imp 10058 89
imp 10049 10059
imp 10060 89
spec 1712 5 2443
intro 3800
mp 10049 2443 10063
mp 10058 10064 8237
intro 10065
mp 10061 10062 10066
intro 10067
mp 1714 2443 10068
intro 10069
mp 207 10047 10070
intro 10071
dne 10072
gen 10073
gen 10074
mp 1716 10013 10075
intro 10076
mp 1681 2443 8272
mp 531 2443 8265
spec 1684 5 2443
mp 1669 2443 7729
intro 10081
dne 10082
mp 1667 10080 10083
intro 10084
mp 1686 10079 10085
intro 10086
intro 10087
mp 1690 10078 10088
intro 10089
intro 10090
gen 10091
gen 10092
gen 10093
gen 10094
mp 1698 10077 10095
intro 10096
spec 446 1 2443
mp 353 10098 2443
imp 2400 89
all 10100
imp 10101 89
imp 7525 89
all 10103
imp 10104 89
subst 1643 5 208 2443 3800
= 7 183
imp 10107 89
all 10108
imp 10109 89
+ 7966 5
= 10111 142
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 10110 10116
imp 10117 89
imp 10118 89
all 10119
spec 424 1 2443
spec 423 17 10121
+ 7978 1
= 10123 303
imp 10124 89
imp 7177 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
= 7 671
imp 10134 89
all 10135
imp 10136 89
+ 676 1
= 10138 620
imp 10139 89
imp 10137 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
spec 10146 1 2443
imp 694 10113
imp 10150 89
spec 10128 5 2443
mp 694 2443 2443
mp 10112 10153 2443
intro 10154
mp 10151 10152 10155
intro 10156
mp 10130 10149 10157
intro 10158
mp 10148 2443 10159
intro 10160
gen 10161
mp 10114 2443 10162
intro 10163
dne 10164
intro 10165
mp 10115 2443 2443
intro 10167
intro 10168
mp 10117 2443 10169
intro 10170
dne 10171
mp 10115 10166 10172
intro 10173
mp 10110 2443 2443
intro 10175
intro 10176
mp 10117 2443 10177
intro 10178
dne 10179
mp 10110 10174 10180
intro 10181
mp 10118 10182 2443
mp 10133 2443 10183
intro 10184
gen 10185
mp 10120 10122 10186
intro 10187
dne 10188
subst 10105 208 5 10106 10189
mp 10102 2443 10190
intro 10191
gen 10192
mp 211 10099 10193
intro 10194
dne 10195
intro 10196
gen 10197
gen 10198
mp 1679 10097 10199
intro 10200
mp 102 2443 6963
spec 92 1 2443
mp 92 2443 10203
intro 2443
intro 10205
gen 10206
mp 1658 10204 10207
intro 10208
mp 1661 10202 10209
intro 10210
gen 10211
mp 1665 10201 10212
intro 10213
spec 229 1 2443
spec 228 0 10215
mp 1653 10216 2443
mp 112 10217 8170
intro 10218
gen 10219
mp 1655 10214 10220
intro 10221
imp 2195 2157
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 2171
imp 10228 89
imp 10229 89
imp 2320 10230
imp 10231 89
imp 10232 89
imp 2180 10233
imp 10234 89
imp 2122 1530
imp 2646 2141
all 10237
all 10238
imp 10239 2666
imp 10240 89
imp 10241 89
imp 283 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
imp 10250 2322
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10255 2330
imp 10256 89
imp 10257 89
imp 4019 10258
imp 10259 89
imp 10260 89
imp 10236 10261
imp 10262 89
= 17 142
imp 10263 10264
imp 10235 10265
imp 4859 6199
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
= 4579 127
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 2441 10276
imp 4578 10277
imp 10278 89
imp 10271 10279
imp 10280 89
imp 10281 89
imp 4845 10282
imp 10283 89
imp 10284 89
imp 4844 10285
imp 10286 89
imp 4538 1436
imp 2440 1436
imp 1032 4555
all 10290
all 10291
imp 10292 1067
imp 10293 89
imp 10294 89
imp 283 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10303 2570
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 2441 4584
imp 4578 10309
imp 10310 89
imp 10308 10311
imp 10312 89
imp 10313 89
imp 10289 10314
imp 10315 89
imp 10316 89
imp 10288 10317
imp 10318 89
imp 10319 1631
imp 10287 10320
all 10321
imp 3844 1436
imp 1032 3862
all 10324
all 10325
imp 10326 1067
imp 10327 89
imp 10328 89
imp 283 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 2618
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 2624 3887
imp 3178 10343
imp 10344 89
imp 10342 10345
imp 10346 89
imp 10347 89
imp 2813 10348
imp 10349 89
imp 10350 89
imp 10323 10351
imp 10352 89
imp 10353 2447
imp 4913 10354
all 10355
all 10356
imp 2774 1371
= 1079 831
imp 10359 89
imp 2616 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
= 2580 127
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
imp 2797 10370
imp 2579 10371
imp 10372 89
imp 10365 10373
imp 10374 89
imp 10375 89
imp 10358 10376
imp 10377 89
imp 10378 89
imp 2600 10379
imp 10380 89
imp 3916 2791
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 6142
imp 10387 89
imp 10388 89
imp 2984 10389
imp 10390 89
imp 10391 89
imp 3902 10392
imp 10393 89
imp 10394 1631
imp 10381 10395
all 10396
all 10397
all 10398
imp 2705 1371
imp 1313 2725
all 10401
all 10402
imp 10403 1333
imp 10404 89
imp 10405 89
imp 283 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 1564
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
= 2753 127
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
imp 1574 10424
imp 2751 10425
imp 10426 89
imp 10419 10427
imp 10428 89
imp 10429 89
imp 1531 10430
imp 10431 89
imp 10432 89
imp 10400 10433
imp 10434 89
imp 2827 1609
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 1574 2758
imp 2751 10441
imp 10442 89
imp 10440 10443
imp 10444 89
imp 10445 89
imp 1593 10446
imp 10447 89
imp 10448 89
imp 2812 10449
imp 10450 89
imp 10451 1631
imp 10435 10452
all 10453
all 10454
all 10455
all 10456
spec 1638 303 2443
spec 10457 142 10458
spec 10399 5 10459
spec 10357 1 10460
spec 10322 127 10461
spec 10266 17 10462
mp 1630 10463 2443
mp 1591 10464 2443
mp 7566 2443 10465
intro 10466
gen 10467
mp 1641 2443 10468
intro 10469
dne 10470
intro 10471
gen 10472
intro 10473
gen 10474
gen 10475
gen 10476
gen 10477
mp 1650 10222 10478
intro 10479
imp 1528 89
= 8 303
imp 10482 89
all 10483
imp 10484 89
imp 10485 3810
imp 9713 10486
spec 229 127 2443
spec 10487 5 10488
imp 1562 1999
all 10490
imp 10491 1350
imp 1350 10491
imp 10493 89
imp 10492 10494
imp 1607 1608
all 10496
imp 2195 2321
all 10498
imp 10250 6867
all 10500
imp 10501 7933
imp 7933 10501
imp 10503 89
imp 10502 10504
imp 10505 89
imp 2205 10506
imp 10499 10507
imp 2117 10508
imp 2104 10509
imp 10303 2569
all 10511
imp 2520 4555
all 10513
all 10514
imp 10515 2557
imp 10516 89
imp 10517 89
imp 283 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 10526 2108
all 10527
= 1524 17
imp 10529 89
all 10530
imp 10531 89
imp 10528 10532
imp 10532 10528
imp 10534 89
imp 10533 10535
imp 10536 89
imp 4584 10537
imp 10512 10538
imp 2441 10539
imp 4578 10540
all 10541
imp 10337 1301
all 10543
imp 2862 3862
all 10545
all 10546
imp 10547 2899
imp 10548 89
imp 10549 89
imp 283 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 10558 605
all 10559
= 2118 17
imp 10561 89
all 10562
imp 10563 89
imp 10560 10564
imp 10564 10560
imp 10566 89
imp 10565 10567
imp 10568 89
imp 3887 10569
imp 10544 10570
imp 1255 10571
imp 3178 10572
all 10573
all 10574
imp 3916 1301
all 10576
imp 2616 605
all 10578
imp 10579 1350
imp 1350 10579
imp 10581 89
imp 10580 10582
imp 10583 89
imp 2585 10584
imp 10577 10585
imp 1255 10586
imp 2579 10587
all 10588
all 10589
all 10590
spec 1363 303 2443
spec 10591 127 10592
spec 10575 142 10593
spec 10542 5 10594
spec 10510 1 10595
= 2118 5
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
imp 10601 4027
spec 667 303 2443
spec 10602 51 10603
mp 10481 10604 2443
mp 1573 10596 10605
mp 1574 10606 2443
imp 2338 10499
imp 10319 10512
all 10609
imp 10337 1439
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 1255 3887
imp 3178 10616
imp 10617 89
imp 10615 10618
imp 10619 89
imp 10620 89
imp 1438 10621
imp 10622 89
imp 10623 89
imp 10323 10624
imp 10625 89
imp 10626 10544
all 10627
all 10628
spec 1470 303 2443
spec 10629 142 10630
spec 10610 5 10631
spec 10608 1 10632
mp 1630 10633 2443
mp 10497 10607 10634
imp 2338 2329
imp 10319 10310
all 10637
imp 10626 10617
all 10639
all 10640
spec 1475 303 2443
spec 10641 142 10642
spec 10638 5 10643
spec 10636 1 10644
mp 1630 10645 2443
mp 1573 10646 10605
mp 1574 10647 2443
mp 1619 10635 10648
mp 10492 2443 2443
intro 10650
intro 10651
mp 10495 10649 10652
intro 10653
dne 10654
imp 10263 10501
imp 10303 2108
all 10657
imp 10319 10658
all 10659
imp 10337 605
all 10661
imp 10626 10662
all 10663
all 10664
spec 1482 303 2443
spec 10665 142 10666
spec 10660 127 10667
spec 10656 17 10668
mp 1591 10669 2443
mp 10491 10655 10670
mp 1350 10489 10671
imp 1607 1999
all 10673
imp 10674 7082
imp 7082 10674
imp 10676 89
imp 10675 10677
imp 1562 1563
all 10679
imp 10250 2321
all 10681
imp 2195 6867
all 10683
imp 10684 7929
imp 7929 10684
imp 10686 89
imp 10685 10687
imp 10688 89
imp 2205 10689
imp 10682 10690
imp 2117 10691
imp 2104 10692
imp 4859 2108
all 10694
imp 10695 1350
imp 1350 10695
imp 10697 89
imp 10696 10698
imp 10699 89
imp 4584 10700
imp 10512 10701
imp 2441 10702
imp 4578 10703
all 10704
imp 3985 605
all 10706
imp 10707 3829
imp 3829 10707
imp 10709 89
imp 10708 10710
imp 10711 89
imp 3887 10712
imp 10544 10713
imp 1255 10714
imp 3178 10715
all 10716
all 10717
spec 10591 5 10592
spec 10718 142 10719
spec 10705 127 10720
spec 10693 17 10721
mp 1573 10722 10605
mp 1574 10723 2443
imp 10263 10682
spec 10610 127 10631
spec 10725 17 10726
mp 1591 10727 2443
mp 10680 10724 10728
imp 10263 2329
spec 10638 127 10643
spec 10730 17 10731
mp 1591 10732 2443
mp 1573 10733 10605
mp 1574 10734 2443
mp 1580 10729 10735
mp 10675 2443 2443
intro 10737
intro 10738
mp 10678 10736 10739
intro 10740
dne 10741
imp 2338 10684
spec 10660 5 10667
spec 10743 1 10744
mp 1630 10745 2443
mp 10674 10742 10746
mp 7082 10672 10747
mp 1631 2443 10748
intro 10749
imp 1607 1492
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 1502 1619
imp 1573 10756
imp 10757 89
imp 10755 10758
imp 10759 89
imp 10760 89
imp 1490 10761
imp 10762 89
imp 10763 89
imp 1592 10764
imp 10765 89
imp 2195 1492
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 1502 2205
imp 2104 10772
imp 10773 89
imp 10771 10774
imp 10775 89
imp 10776 89
imp 4213 10777
imp 10778 89
imp 10779 89
imp 2180 10780
imp 10781 89
imp 10782 1254
imp 10303 1492
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 1502 4584
imp 4578 10789
imp 10790 89
imp 10788 10791
imp 10792 89
imp 10793 89
imp 1490 10794
imp 10795 89
imp 10796 89
imp 10288 10797
imp 10798 89
imp 10799 1436
all 10800
spec 1517 303 2443
spec 10801 5 10802
spec 10783 1 10803
imp 206 1254
= 1400 5
imp 10806 89
imp 2195 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 207 2168
imp 2104 10813
imp 10814 89
imp 10812 10815
imp 10816 89
imp 10817 89
imp 10805 10818
imp 10819 89
imp 10820 89
imp 2180 10821
imp 10822 89
subst 10823 142 0 2443 2443
mp 10766 10804 10824
subst 1643 5 0 10825 3800
imp 6956 89
imp 1562 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 1502 1580
imp 1573 10833
imp 10834 89
imp 10832 10835
imp 10836 89
imp 10837 89
imp 3846 10838
imp 10839 89
imp 10840 89
imp 1529 10841
imp 10842 89
imp 10250 1492
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 10848 10774
imp 10849 89
imp 10850 89
imp 3971 10851
imp 10852 89
imp 10853 89
imp 10236 10854
imp 10855 89
imp 10856 1530
spec 10801 127 10802
spec 10857 17 10858
imp 206 1530
= 6008 5
imp 10861 89
imp 10250 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
= 2163 142
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
imp 207 10872
imp 2104 10873
imp 10874 89
imp 10867 10875
imp 10876 89
imp 10877 89
imp 10860 10878
imp 10879 89
imp 10880 89
imp 10236 10881
imp 10882 89
subst 10883 142 0 2443 2443
mp 10843 10859 10884
subst 3810 0 5 10826 10885
mp 1631 2443 10886
intro 10887
mp 1574 10750 10888
intro 10889
dne 10890
mp 1631 2443 10891
intro 10892
imp 2338 2180
imp 10319 10288
all 10895
imp 10626 10323
all 10897
all 10898
spec 1522 303 2443
spec 10899 142 10900
spec 10896 5 10901
spec 10894 1 10902
mp 1630 10903 2443
mp 1528 10904 2443
subst 1643 5 0 10905 3800
imp 10263 10236
spec 10896 127 10901
spec 10907 17 10908
mp 1591 10909 2443
mp 1528 10910 2443
subst 3810 0 5 10906 10911
mp 1631 2443 10912
intro 10913
mp 10481 10893 10914
intro 10915
dne 10916
intro 10917
intro 10918
gen 10919
gen 10920
gen 10921
gen 10922
gen 10923
gen 10924
mp 1639 10480 10925
intro 10926
mp 1435 2443 2443
intro 10928
mp 1456 2443 2443
intro 10930
intro 10931
mp 1458 2443 10932
intro 10933
dne 10934
mp 1456 10929 10935
intro 10936
mp 1444 2443 2443
intro 10938
intro 10939
mp 1458 2443 10940
intro 10941
dne 10942
mp 1444 10937 10943
intro 10944
mp 1459 2443 2443
intro 10946
intro 10947
mp 1461 2443 10948
intro 10949
dne 10950
mp 1459 10945 10951
intro 10952
mp 1461 2443 4497
intro 10954
dne 10955
mp 1438 10953 10956
intro 10957
mp 1462 2443 2443
intro 10959
intro 10960
mp 1464 2443 10961
intro 10962
dne 10963
mp 1462 10958 10964
intro 10965
mp 1437 2443 2443
intro 10967
intro 10968
mp 1464 2443 10969
intro 10970
dne 10971
mp 1437 10966 10972
intro 10973
mp 1465 10974 2443
intro 10975
intro 10976
gen 10977
gen 10978
gen 10979
gen 10980
mp 1523 10927 10981
intro 10982
mp 1489 2443 3729
intro 10984
mp 1505 2443 2443
intro 10986
intro 10987
mp 1507 2443 10988
intro 10989
dne 10990
mp 1505 10985 10991
intro 10992
mp 1497 2443 2443
intro 10994
intro 10995
mp 1507 2443 10996
intro 10997
dne 10998
mp 1497 10993 10999
intro 11000
mp 1508 2443 2443
intro 11002
intro 11003
mp 1510 2443 11004
intro 11005
dne 11006
mp 1508 11001 11007
intro 11008
mp 1490 2443 2443
intro 11010
intro 11011
mp 1510 2443 11012
intro 11013
dne 11014
mp 1490 11009 11015
intro 11016
mp 1511 2443 2443
intro 11018
intro 11019
mp 1513 2443 11020
intro 11021
dne 11022
mp 1511 11017 11023
intro 11024
mp 1488 2443 2443
intro 11026
intro 11027
mp 1513 2443 11028
intro 11029
dne 11030
mp 1488 11025 11031
intro 11032
mp 1514 11033 2443
intro 11034
gen 11035
gen 11036
gen 11037
mp 1518 10983 11038
intro 11039
spec 603 5 2443
imp 1399 1401
imp 1591 11042
imp 10250 2157
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11048 2171
imp 11049 89
imp 11050 89
imp 4019 11051
imp 11052 89
imp 11053 89
imp 10236 11054
imp 11055 89
imp 1562 1608
imp 11056 11057
all 11058
imp 2440 1254
imp 4569 4861
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
imp 11065 4874
imp 11066 89
imp 11067 89
imp 11060 11068
imp 11069 89
imp 11070 89
imp 4539 11071
imp 11072 89
imp 2356 2321
imp 11073 11074
all 11075
all 11076
imp 3844 1254
imp 1201 3862
all 11079
all 11080
imp 11081 1388
imp 11082 89
imp 11083 89
imp 283 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
imp 11092 1402
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
= 3882 17
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 1408 11102
imp 3178 11103
imp 11104 89
imp 11097 11105
imp 11106 89
imp 11107 89
imp 1372 11108
imp 11109 89
imp 11110 89
imp 11078 11111
imp 11112 89
imp 10303 1301
imp 11113 11114
all 11115
all 11116
all 11117
spec 1430 142 2443
spec 11118 127 11119
spec 11077 17 11120
spec 11059 5 11121
spec 11043 1 11122
mp 1424 11123 2443
mp 1245 11124 2443
mp 1301 11041 11125
intro 11126
intro 11127
gen 11128
intro 11129
gen 11130
gen 11131
gen 11132
gen 11133
mp 1483 11040 11134
intro 11135
mp 1448 2443 2443
mp 1255 11137 2443
intro 11138
mp 1456 11139 10935
intro 11140
mp 1444 11141 10943
intro 11142
mp 1459 11143 10951
intro 11144
mp 1438 11145 10956
intro 11146
mp 1462 11147 10964
intro 11148
mp 1437 11149 10972
intro 11150
mp 1465 11151 2443
intro 11152
intro 11153
intro 11154
gen 11155
gen 11156
gen 11157
gen 11158
mp 1476 11136 11159
intro 11160
intro 11125
gen 11162
intro 11163
gen 11164
gen 11165
gen 11166
gen 11167
mp 1471 11161 11168
intro 11169
= 5972 142
imp 1375 1220
imp 11172 89
imp 11173 89
imp 283 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
= 670 1319
imp 11183 89
all 11184
imp 11185 89
+ 1324 142
= 17 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11186 11192
imp 11193 89
imp 11194 89
imp 1551 11195
imp 11196 89
imp 11197 89
imp 283 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 1562 119
imp 11206 11207
imp 10239 5836
imp 11209 89
imp 11210 89
imp 283 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 10250 119
imp 11219 11220
all 11221
imp 10292 1103
imp 11223 89
imp 11224 89
imp 283 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
imp 10303 119
imp 11233 11234
all 11235
all 11236
spec 1119 303 2443
spec 11237 127 11238
spec 11222 1 11239
spec 11208 5 11240
mp 1399 11241 2443
mp 11182 11242 2443
subst 1563 1 5 11243 2443
intro 11244
mp 1401 2443 2443
intro 11246
intro 11247
mp 1403 2443 11248
intro 11249
dne 11250
mp 1401 11245 11251
intro 11252
mp 1399 2443 2443
intro 11254
intro 11255
mp 1403 2443 11256
intro 11257
dne 11258
mp 1399 11253 11259
intro 11260
mp 1404 11261 2443
mp 11171 2443 11262
intro 11263
gen 11264
mp 1406 2443 11265
intro 11266
dne 11267
intro 11268
mp 1415 2443 2443
intro 11270
intro 11271
mp 1417 2443 11272
intro 11273
dne 11274
mp 1415 11269 11275
intro 11276
mp 1407 2443 2443
intro 11278
intro 11279
mp 1417 2443 11280
intro 11281
dne 11282
mp 1407 11277 11283
intro 11284
mp 1418 2443 2443
intro 11286
intro 11287
mp 1420 2443 11288
intro 11289
dne 11290
mp 1418 11285 11291
intro 11292
mp 1372 2443 2443
intro 11294
intro 11295
mp 1420 2443 11296
intro 11297
dne 11298
mp 1372 11293 11299
intro 11300
mp 1421 2443 2443
intro 11302
intro 11303
mp 1423 2443 11304
intro 11305
dne 11306
mp 1421 11301 11307
intro 11308
mp 1370 2443 2443
intro 11310
intro 11311
mp 1423 2443 11312
intro 11313
dne 11314
mp 1370 11309 11315
intro 11316
mp 1424 11317 2443
intro 11318
intro 11319
gen 11320
gen 11321
gen 11322
gen 11323
gen 11324
mp 1431 11170 11325
intro 11326
imp 1300 89
all 11328
imp 791 1548
all 11330
all 11331
imp 11332 885
imp 11333 89
imp 11334 89
imp 283 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
spec 943 142 2443
spec 11346 5 11347
imp 2646 1548
all 11349
all 11350
imp 11351 2666
imp 11352 89
imp 11353 89
imp 283 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
all 11363
imp 791 2141
all 11365
all 11366
imp 11367 885
imp 11368 89
imp 11369 89
imp 283 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
spec 943 303 2443
spec 11381 142 11382
= 8921 303
imp 11384 89
all 11385
imp 11386 89
= 2163 127
imp 11388 89
all 11389
imp 11390 89
= 8921 2019
imp 11392 89
all 11393
imp 11394 89
* 9085 1
= 11396 163
imp 11397 89
all 11398
imp 11399 89
imp 11400 4583
imp 1255 11401
* 161 1
= 11403 1797
imp 11404 89
all 11405
imp 11406 89
imp 11407 948
imp 1408 11408
all 11409
spec 1264 5 2443
spec 11410 620 11411
spec 11402 17 11412
subst 6955 5972 142 2443 6961
subst 7942 5972 0 6959 11414
mp 1530 2443 11415
intro 11416
mp 2297 11413 11417
= 11396 5
imp 11419 89
all 11420
imp 11421 89
subst 11422 142 5972 11414 2443
mp 11395 11418 11423
mp 11391 2443 11424
intro 11425
= 8921 5
imp 11427 89
all 11428
imp 11429 89
= 11396 17
imp 11431 89
all 11432
imp 11433 89
imp 948 11422
imp 11434 11435
* 9267 1
= 11437 17
imp 11438 89
all 11439
imp 11440 89
= 11437 5
imp 11442 89
all 11443
imp 11444 89
imp 948 11445
imp 11441 11446
all 11447
spec 956 958 2443
spec 11448 1 11449
spec 11436 142 11450
= 184 2650
imp 11452 89
all 11453
imp 11454 89
imp 11455 1548
all 11456
all 11457
s 9267
+ 11459 1
s 897
* 11461 5
s 11462
= 11460 11463
imp 11464 89
all 11465
imp 11466 89
* 1 11463
+ 11468 9267
= 17 11469
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
imp 11467 11474
imp 11475 89
imp 11476 89
imp 11458 11477
imp 11478 89
imp 11479 89
imp 283 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
= 670 620
imp 11489 89
all 11490
imp 11491 89
= 7973 627
imp 11493 89
all 11494
imp 11495 89
= 184 2541
imp 11497 89
all 11498
imp 11499 89
imp 11500 2141
all 11501
all 11502
* 303 1270
s 11504
+ 11505 1
s 1317
* 11507 5
s 11508
= 11506 11509
imp 11510 89
all 11511
imp 11512 89
* 1 11509
+ 11514 11504
= 17 11515
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
imp 11513 11520
imp 11521 89
imp 11522 89
imp 11503 11523
imp 11524 89
imp 11525 89
imp 283 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 2520 2141
all 11535
all 11536
imp 11537 2557
imp 11538 89
imp 11539 89
imp 283 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
imp 11548 11422
imp 11534 11549
imp 11496 11550
= 8026 798
imp 11552 89
all 11553
imp 11554 89
= 184 2883
imp 11556 89
all 11557
imp 11558 89
imp 11559 4555
all 11560
all 11561
s 2650
* 11563 5
s 11564
= 670 11565
imp 11566 89
all 11567
imp 11568 89
* 1 11565
+ 11570 142
= 17 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 11569 11576
imp 11577 89
imp 11578 89
imp 11562 11579
imp 11580 89
imp 11581 89
imp 283 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 2862 4555
all 11591
all 11592
imp 11593 2899
imp 11594 89
imp 11595 89
imp 283 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
imp 11604 948
imp 11590 11605
imp 11555 11606
all 11607
= 8039 127
imp 11609 89
all 11610
imp 11611 89
s 1532
= 184 11613
imp 11614 89
all 11615
imp 11616 89
imp 11617 3862
all 11618
all 11619
s 2541
* 11621 5
s 11622
= 670 11623
imp 11624 89
all 11625
imp 11626 89
* 1 11623
+ 11628 142
= 17 11629
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 11627 11634
imp 11635 89
imp 11636 89
imp 11620 11637
imp 11638 89
imp 11639 89
imp 283 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 10337 948
imp 11648 11649
imp 11612 11650
all 11651
all 11652
imp 1201 2537
all 11654
all 11655
imp 11656 1220
imp 11657 89
imp 11658 89
imp 283 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 3916 948
imp 11667 11668
imp 147 11669
all 11670
all 11671
all 11672
spec 1252 620 2443
spec 11673 407 11674
spec 11653 303 11675
spec 11608 958 11676
spec 11551 1 11677
= 1524 142
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
spec 10602 127 10603
mp 11683 11684 2443
mp 11492 11678 11685
imp 1201 1548
all 11687
all 11688
imp 11689 1220
imp 11690 89
imp 11691 89
imp 283 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
* 127 1270
s 11701
+ 11702 1
= 11703 11509
imp 11704 89
all 11705
imp 11706 89
+ 11514 11701
= 17 11708
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
imp 11707 11713
imp 11714 89
imp 11715 89
imp 11503 11716
imp 11717 89
imp 11718 89
imp 283 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 2155 11727
imp 791 4555
all 11729
all 11730
imp 11731 885
imp 11732 89
imp 11733 89
imp 283 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 901 4555
all 11743
all 11744
* 127 1532
s 11746
+ 11747 1
= 11748 910
imp 11749 89
all 11750
imp 11751 89
+ 915 11746
= 17 11753
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
imp 11752 11758
imp 11759 89
imp 11760 89
imp 11745 11761
imp 11762 89
imp 11763 89
imp 283 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11742 11772
all 11773
spec 938 620 2443
spec 11774 127 11775
spec 11728 5 11776
mp 11700 11777 2443
mp 11488 11686 11778
mp 11362 11779 2443
mp 11430 11451 11780
imp 11548 1999
spec 11782 1 2443
mp 11362 11783 2443
mp 476 11781 11784
mp 11387 11426 11785
intro 11786
imp 2155 1563
spec 11788 5 2443
mp 11700 11789 2443
mp 11171 11787 11790
mp 89 2443 11791
intro 11792
gen 11793
mp 11364 11383 11794
intro 11795
dne 11796
mp 89 2443 11797
intro 11798
gen 11799
mp 11329 11348 11800
intro 11801
dne 11802
intro 11803
dne 11804
intro 11805
mp 1351 2443 11806
imp 11689 1388
imp 11808 89
imp 11809 89
imp 283 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
spec 11381 17 11382
imp 948 1453
imp 9572 11822
all 11823
spec 956 5 2443
spec 11824 1 11825
spec 954 142 11826
imp 11351 5836
imp 11828 89
imp 11829 89
imp 283 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
= 2118 303
imp 11839 89
all 11840
imp 11841 89
= 7973 2543
imp 11843 89
all 11844
imp 11845 89
+ 2548 303
= 17 11847
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 11846 11852
imp 11853 89
imp 11854 89
imp 11537 11855
imp 11856 89
imp 11857 89
imp 283 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 2155 952
imp 11866 11867
imp 11842 11868
= 4534 620
imp 11870 89
all 11871
imp 11872 89
= 670 2885
imp 11874 89
all 11875
imp 11876 89
+ 2890 142
= 17 11878
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 11877 11883
imp 11884 89
imp 11885 89
imp 11593 11886
imp 11887 89
imp 11888 89
imp 283 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
imp 5823 2666
imp 11898 89
imp 11899 89
imp 283 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11908 948
imp 11897 11909
imp 11873 11910
all 11911
= 3840 127
imp 11913 89
all 11914
imp 11915 89
= 184 3023
imp 11917 89
all 11918
imp 11919 89
imp 11920 3862
all 11921
all 11922
* 11613 5
s 11924
= 670 11925
imp 11926 89
all 11927
imp 11928 89
* 1 11925
+ 11930 142
= 17 11931
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
imp 11929 11936
imp 11937 89
imp 11938 89
imp 11923 11939
imp 11940 89
imp 11941 89
imp 283 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 11649
imp 11916 11951
all 11952
all 11953
spec 11673 303 11674
spec 11954 127 11955
spec 11912 5 11956
spec 11869 1 11957
mp 11682 11958 2443
mp 11838 11959 2443
mp 11818 11960 2443
mp 948 11827 11961
spec 474 17 2443
spec 11788 1 2443
mp 11818 11964 2443
mp 1401 11963 11965
intro 11966
mp 476 11962 11967
mp 8385 2443 11968
intro 11969
gen 11970
mp 11820 11821 11971
intro 11972
dne 11973
intro 11974
gen 11975
intro 11976
mp 1352 11807 11977
intro 11978
intro 11979
intro 11980
intro 11981
intro 11982
gen 11983
gen 11984
gen 11985
gen 11986
gen 11987
mp 1364 11327 11988
intro 11989
spec 364 1 2443
= 142 208
imp 11992 89
all 11993
spec 213 127 2443
mp 1408 11995 2443
= 163 17
* 163 208
= 11998 235
* 161 208
* 127 208
= 12000 12001
= 161 127
imp 12002 12003
* 1159 208
= 12005 236
= 1159 5
imp 12006 12007
all 12008
spec 244 163 2443
spec 12009 17 12010
spec 12004 1 12011
= 11403 362
* 161 303
= 12014 1
* 2219 17
= 12016 1
= 1304 8132
spec 66 142 2443
spec 12018 17 12019
subst 12017 161 2014 12020 2443
= 1 12016
* 6779 17
= 12023 1
* 142 2009
= 12025 1
* 5946 142
spec 6049 142 6050
= 12014 8132
spec 6009 5 6010
refl 7012
law 12031
subst 12029 163 5946 12030 12032
= 1 12014
* 142 70
= 11403 12035
spec 6036 5 6037
spec 12036 142 12037
subst 12034 7012 7003 12038 12032
subst 12026 7012 12027 12033 12039
subst 12026 12027 5968 12028 12040
* 142 6846
= 12042 1449
spec 12018 5 12019
refl 7026
law 12045
subst 12043 1797 6016 12044 12046
* 6779 1
* 142 1304
= 12048 12049
spec 6036 142 6037
spec 12050 5 12051
subst 12024 7026 7003 12047 12052
subst 12024 7003 5968 12041 12053
= 12016 1400
spec 12018 127 12019
refl 6986
law 12057
subst 12055 1891 5967 12056 12058
subst 12017 7000 5968 12054 12059
subst 12022 6986 5968 12060 12058
subst 12015 12027 5968 12028 12033
subst 12015 5968 6986 12061 12062
subst 12015 6986 2014 12021 12063
subst 12013 142 208 2443 12064
mp 11999 12012 12065
mp 11997 2443 12066
intro 12067
gen 12068
mp 11994 11996 12069
intro 12070
dne 12071
mp 945 11991 12072
intro 12073
mp 366 2443 12074
intro 12075
gen 12076
mp 1259 2443 12077
intro 12078
dne 12079
intro 12080
intro 12081
gen 12082
gen 12083
gen 12084
mp 1265 11990 12085
intro 12086
spec 11381 1 11382
= 7973 1319
imp 12089 89
all 12090
imp 12091 89
+ 1324 303
= 17 12093
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 12092 12098
imp 12099 89
imp 12100 89
imp 1551 12101
imp 12102 89
imp 12103 89
imp 283 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
= 5789 1319
imp 12113 89
all 12114
imp 12115 89
+ 1324 5787
= 17 12117
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
imp 12116 12122
imp 12123 89
imp 12124 89
imp 1551 12125
imp 12126 89
imp 12127 89
imp 283 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
all 12134
imp 12135 89
* 627 142
s 12137
+ 12138 1
= 12139 2652
imp 12140 89
all 12141
imp 12142 89
+ 2657 12137
= 17 12144
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 12143 12149
imp 12150 89
imp 12151 89
imp 10239 12152
imp 12153 89
imp 12154 89
imp 283 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 10250 9526
imp 12163 12164
= 670 2543
imp 12166 89
all 12167
imp 12168 89
+ 2548 142
= 17 12170
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 12169 12175
imp 12176 89
imp 12177 89
imp 10515 12178
imp 12179 89
imp 12180 89
imp 283 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
imp 10526 119
imp 12189 12190
all 12191
imp 10326 1103
imp 12193 89
imp 12194 89
imp 283 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 10337 119
imp 12203 12204
all 12205
all 12206
spec 1119 620 2443
spec 12207 142 12208
spec 12192 362 12209
spec 12165 17 12210
imp 619 2141
all 12212
all 12213
s 7978
= 12139 12215
imp 12216 89
all 12217
imp 12218 89
* 1 12215
+ 12220 12137
= 17 12221
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
imp 12219 12226
imp 12227 89
imp 12228 89
imp 12214 12229
imp 12230 89
imp 12231 89
imp 283 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
+ 1532 627
= 184 12241
imp 12242 89
all 12243
imp 12244 89
imp 12245 2141
all 12246
all 12247
s 8724
+ 12249 1
+ 831 303
s 12251
* 12252 5
s 12253
= 12250 12254
imp 12255 89
all 12256
imp 12257 89
* 1 12254
+ 12259 8724
= 17 12260
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
imp 12258 12265
imp 12266 89
imp 12267 89
imp 12248 12268
imp 12269 89
imp 12270 89
imp 283 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 2356 12279
imp 5783 4555
all 12281
all 12282
s 4398
+ 12284 1
= 12285 5793
imp 12286 89
all 12287
imp 12288 89
+ 5798 4398
= 17 12290
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
imp 12289 12295
imp 12296 89
imp 12297 89
imp 12283 12298
imp 12299 89
imp 12300 89
imp 283 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
imp 11742 12309
all 12310
= 8026 2652
imp 12312 89
all 12313
imp 12314 89
+ 2657 620
= 17 12316
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
imp 12315 12321
imp 12322 89
imp 12323 89
imp 11351 12324
imp 12325 89
imp 12326 89
imp 283 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
all 12333
imp 12334 89
imp 791 3862
all 12336
all 12337
imp 12338 885
imp 12339 89
imp 12340 89
imp 283 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 5866 3862
all 12350
all 12351
imp 12352 5887
imp 12353 89
imp 12354 89
imp 283 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
imp 12349 12363
all 12364
all 12365
imp 11548 12366
imp 1155 2537
all 12368
all 12369
imp 12370 1179
imp 12371 89
imp 12372 89
imp 283 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 5778 12381
all 12382
all 12383
imp 11742 12384
all 12385
spec 1196 620 2443
spec 12386 303 12387
spec 12367 127 12388
mp 12335 12389 2443
spec 12311 5 12390
spec 12280 1 12391
mp 11343 12392 2443
subst 12240 583 142 2443 12393
mp 12136 12211 12394
mp 12112 12395 2443
= 362 362
= 1449 1797
imp 12398 89
spec 12399 1 2443
mp 12397 12400 6912
intro 12401
subst 1308 362 17 12396 12402
mp 1823 2443 12403
intro 12404
gen 12405
mp 11345 12088 12406
intro 12407
dne 12408
mp 366 2443 12409
intro 12410
gen 12411
mp 146 2443 12412
intro 12413
dne 12414
intro 12415
intro 12416
intro 12417
gen 12418
gen 12419
gen 12420
gen 12421
gen 12422
mp 1253 12087 12423
intro 12424
imp 901 1136
all 12426
all 12427
imp 12428 1017
imp 12429 89
imp 12430 89
imp 283 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
+ 798 897
= 184 12440
imp 12441 89
all 12442
imp 12443 89
imp 12444 1136
all 12445
all 12446
+ 620 669
s 12448
* 12449 5
s 12450
= 1161 12451
imp 12452 89
all 12453
imp 12454 89
* 1 12451
+ 12456 1159
= 17 12457
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
imp 12455 12462
imp 12463 89
imp 12464 89
imp 12447 12465
imp 12466 89
imp 12467 89
imp 283 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
imp 12439 12476
all 12477
imp 1192 12478
all 12479
imp 287 1048
all 12481
all 12482
imp 12483 989
imp 12484 89
imp 12485 89
imp 283 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
+ 627 0
= 184 12495
imp 12496 89
all 12497
imp 12498 89
imp 12499 1048
all 12500
all 12501
+ 303 0
s 12503
* 12504 5
s 12505
= 5709 12506
imp 12507 89
all 12508
imp 12509 89
* 1 12506
+ 12511 1891
= 17 12512
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 12510 12517
imp 12518 89
imp 12519 89
imp 12502 12520
imp 12521 89
imp 12522 89
imp 283 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12494 12531
all 12532
ind 1192
+ 798 0
= 184 12535
imp 12536 89
all 12537
imp 12538 89
imp 12539 1136
all 12540
all 12541
+ 620 0
s 12543
* 12544 5
s 12545
= 773 12546
imp 12547 89
all 12548
imp 12549 89
* 1 12546
+ 12551 127
= 17 12552
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
imp 12550 12557
imp 12558 89
imp 12559 89
imp 12542 12560
imp 12561 89
imp 12562 89
imp 283 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
= 1 69
imp 287 1136
all 12573
all 12574
imp 12575 989
imp 12576 89
imp 12577 89
imp 283 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
imp 12586 1001
spec 1003 127 2443
spec 12587 1 12588
mp 12494 12589 2443
subst 262 1 51 12590 3968
spec 53 5 2443
subst 7120 51 1 12591 12592
refl 59
law 12594
subst 12572 59 5 12593 12595
imp 619 1136
all 12597
all 12598
= 7973 12215
imp 12600 89
all 12601
imp 12602 89
+ 12220 303
= 17 12604
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
imp 12603 12609
imp 12610 89
imp 12611 89
imp 12599 12612
imp 12613 89
imp 12614 89
imp 283 12615
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
+ 17 0
= 1 7555
add0 17
law 12626
refl 12624
law 12628
subst 12625 12624 17 12627 12629
subst 12623 17 12624 12630 2443
subst 12571 5 59 12596 12631
intro 12632
gen 12633
mp 12533 12534 12634
= 5 8132
imp 12636 89
imp 1300 12637
imp 12638 89
imp 12639 89
all 12640
= 184 1317
imp 12642 89
all 12643
imp 12644 89
imp 12645 1286
all 12646
all 12647
s 671
* 12649 5
s 12650
= 773 12651
imp 12652 89
all 12653
imp 12654 89
* 1 12651
+ 12656 127
= 17 12657
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
imp 12655 12662
imp 12663 89
imp 12664 89
imp 12648 12665
imp 12666 89
imp 12667 89
imp 283 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
= 5 3737
imp 12677 89
imp 11818 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12676 12683
imp 901 1548
all 12685
all 12686
imp 12687 1017
imp 12688 89
imp 12689 89
imp 283 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
= 5 3739
imp 12699 89
imp 2356 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12698 12705
all 12706
spec 1089 142 2443
spec 12707 5 12708
spec 12684 1 12709
mp 12439 12710 2443
+ 831 1317
= 184 12712
imp 12713 89
all 12714
imp 12715 89
imp 12716 1286
all 12717
all 12718
* 620 142
s 12720
+ 12721 1
+ 627 671
s 12723
* 12724 5
s 12725
= 12722 12726
imp 12727 89
all 12728
imp 12729 89
* 1 12726
+ 12731 12720
= 17 12732
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
imp 12730 12737
imp 12738 89
imp 12739 89
imp 12719 12740
imp 12741 89
imp 12742 89
imp 283 12743
imp 12744 89
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
+ 1270 2650
= 184 12752
imp 12753 89
all 12754
imp 12755 89
imp 12756 1548
all 12757
all 12758
s 12440
* 12760 5
s 12761
= 773 12762
imp 12763 89
all 12764
imp 12765 89
* 1 12762
+ 12767 127
= 17 12768
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
imp 12766 12773
imp 12774 89
imp 12775 89
imp 12759 12776
imp 12777 89
imp 12778 89
imp 283 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
* 362 303
* 1797 620
= 12789 1
* 127 8132
* 142 958
= 12792 1449
subst 1643 5 8132 2443 3800
refl 12791
law 12795
subst 12793 8132 5 12794 12796
* 1 905
= 1 12792
= 12792 1
* 1079 303
spec 6019 303 6020
= 12789 3737
refl 12788
law 12804
subst 12803 362 1079 6025 12805
= 1 12789
spec 6032 303 6038
subst 12807 12788 12791 12808 12805
subst 12800 12788 12801 12806 12809
subst 12800 12801 12798 12802 12810
subst 12799 12791 12798 12811 12796
subst 12790 12801 12798 12802 12806
subst 12790 12798 12791 12812 12813
subst 12790 12791 163 12797 12814
imp 619 1548
all 12816
all 12817
* 12137 831
s 12819
+ 12820 1
= 12821 12215
imp 12822 89
all 12823
imp 12824 89
+ 12220 12819
= 17 12826
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
imp 12825 12831
imp 12832 89
imp 12833 89
imp 12818 12834
imp 12835 89
imp 12836 89
imp 283 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
s 148
+ 142 183
+ 303 127
s 12848
= 12849 1
+ 51 2453
+ 303 407
= 1 12852
= 12852 1
+ 51 17
+ 142 12855
+ 51 127
+ 303 12857
= 12858 1
+ 51 148
+ 51 12848
= 12861 340
spec 8861 17 8862
refl 12860
law 12864
subst 12862 148 2453 12863 12865
+ 303 340
+ 51 1365
= 12867 12868
spec 9105 51 9106
spec 12869 17 12870
subst 12859 12860 12851 12866 12871
= 12852 1365
= 407 1
+ 17 51
spec 9149 51 9150
+ 127 51
= 1 12877
= 12877 1
s 12624
s 7555
= 12881 208
refl 12880
law 12883
subst 12882 12624 17 12627 12884
addS 17 0
law 12886
subst 12879 12880 183 12885 12887
refl 12875
law 12889
subst 12878 12875 183 12888 12890
subst 12874 12875 12855 12876 12891
refl 12847
law 12893
subst 12873 183 12855 12892 12894
subst 12854 12856 12851 12872 12895
subst 12853 12847 12851 12896 12894
+ 2453 51
+ 2448 51
= 12899 1
+ 51 142
+ 17 12901
+ 127 340
+ 51 128
= 12903 12904
+ 142 8
+ 5 143
= 12906 12907
all 12908
spec 34 17 2443
spec 12909 51 12910
spec 12905 142 12911
+ 142 51
+ 17 12913
+ 303 51
+ 127 12915
= 12916 128
spec 8861 51 8862
refl 12914
law 12919
subst 12917 12913 12901 12918 12920
+ 127 1365
= 2456 12922
= 9627 12906
all 12924
spec 23 17 2443
spec 12925 142 12926
spec 12923 51 12927
subst 12900 12914 12902 12921 12928
subst 12900 12902 12851 12912 12929
s 2453
= 1 12899
+ 2453 0
s 12933
+ 2448 0
s 12935
= 12936 208
add0 2453
law 12938
refl 12934
law 12940
subst 12937 12933 2453 12939 12941
addS 2453 0
law 12943
subst 12900 12934 12931 12942 12944
refl 12898
law 12946
subst 12932 12898 12931 12945 12947
= 12849 208
refl 12846
law 12950
subst 12949 148 2453 12863 12951
subst 12850 12931 12898 12948 12952
subst 12850 12898 12851 12930 12953
subst 12850 12851 12847 12897 12954
+ 831 627
= 184 12956
imp 12957 89
all 12958
imp 12959 89
imp 12960 1286
all 12961
all 12962
+ 627 303
s 12964
* 12965 5
s 12966
= 5789 12967
imp 12968 89
all 12969
imp 12970 89
* 1 12967
+ 12972 5787
= 17 12973
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
imp 12971 12978
imp 12979 89
imp 12980 89
imp 12963 12981
imp 12982 89
imp 12983 89
imp 283 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
+ 1270 798
= 184 12993
imp 12994 89
all 12995
imp 12996 89
imp 12997 1548
all 12998
all 12999
s 1151
* 13001 5
s 13002
= 773 13003
imp 13004 89
all 13005
imp 13006 89
* 1 13003
+ 13008 127
= 17 13009
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
imp 13007 13014
imp 13015 89
imp 13016 89
imp 13000 13017
imp 13018 89
imp 13019 89
imp 283 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
s 12993
= 184 13029
imp 13030 89
all 13031
imp 13032 89
imp 13033 1548
all 13034
all 13035
s 9229
+ 13037 1
s 13001
* 13039 5
s 13040
= 13038 13041
imp 13042 89
all 13043
imp 13044 89
* 1 13041
+ 13046 9229
= 17 13047
imp 13048 89
all 13049
imp 13050 89
imp 13051 89
imp 13045 13052
imp 13053 89
imp 13054 89
imp 13036 13055
imp 13056 89
imp 13057 89
imp 283 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 13028 13066
imp 901 2141
all 13068
all 13069
= 11703 910
imp 13071 89
all 13072
imp 13073 89
+ 915 11701
= 17 13075
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
imp 13074 13080
imp 13081 89
imp 13082 89
imp 13070 13083
imp 13084 89
imp 13085 89
imp 283 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 11378 13094
all 13095
spec 938 303 2443
spec 13096 148 13097
spec 13067 362 13098
= 12250 13003
imp 13100 89
all 13101
imp 13102 89
+ 13008 8724
= 17 13104
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
imp 13103 13109
imp 13110 89
imp 13111 89
imp 13000 13112
imp 13113 89
imp 13114 89
imp 283 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 11818 13123
spec 13124 1 2443
mp 1300 13125 2443
mp 12992 13099 13126
subst 12845 12846 12847 12955 13127
subst 12787 12788 163 12815 13128
intro 13129
mp 12636 2443 2443
intro 13131
intro 13132
mp 12638 2443 13133
intro 13134
dne 13135
mp 12636 13130 13136
intro 13137
mp 1300 2443 2443
intro 13139
intro 13140
mp 12638 2443 13141
intro 13142
dne 13143
mp 1300 13138 13144
intro 13145
mp 12639 13146 2443
mp 12751 2443 13147
intro 13148
gen 13149
mp 12641 12711 13150
intro 13151
dne 13152
intro 13153
gen 13154
intro 13155
gen 13156
mp 12480 12635 13157
intro 13158
gen 13159
gen 13160
gen 13161
mp 1197 12425 13162
intro 13163
imp 12645 1048
all 13165
all 13166
= 670 12651
imp 13168 89
all 13169
imp 13170 89
+ 12656 142
= 17 13172
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
imp 13171 13177
imp 13178 89
imp 13179 89
imp 13167 13180
imp 13181 89
imp 13182 89
imp 283 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
imp 13167 12665
imp 13192 89
imp 13193 89
imp 283 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 119
imp 13191 13203
all 13204
all 13205
imp 1118 13206
all 13207
imp 287 881
all 13209
all 13210
= 670 270
imp 13212 89
all 13213
imp 13214 89
+ 275 142
= 17 13216
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
imp 13215 13221
imp 13222 89
imp 13223 89
imp 13211 13224
imp 13225 89
imp 13226 89
imp 283 13227
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
imp 13211 989
imp 13236 89
imp 13237 89
imp 283 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13246 119
imp 13235 13247
all 13248
all 13249
ind 1118
imp 12494 1001
spec 1003 17 2443
spec 13252 1 13253
mp 13246 13254 2443
subst 262 1 51 13255 3968
spec 13252 5 13253
mp 13235 13257 2443
subst 1906 51 1 13256 13258
intro 13259
intro 13260
gen 13261
gen 13262
mp 13250 13251 13263
= 17 6008
imp 13265 89
imp 4224 13266
imp 13267 89
imp 13268 89
all 13269
imp 11455 1136
all 13271
all 13272
= 773 11463
imp 13274 89
all 13275
imp 13276 89
+ 11468 127
= 17 13278
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
imp 13277 13283
imp 13284 89
imp 13285 89
imp 13273 13286
imp 13287 89
imp 13288 89
imp 283 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 1344 12637
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13297 13302
imp 901 1286
all 13304
all 13305
imp 13306 1017
imp 13307 89
imp 13308 89
imp 283 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 1607 12678
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13317 13322
all 13323
spec 1089 127 2443
spec 13324 17 13325
spec 13303 5 13326
mp 13191 13327 2443
= 17 8132
imp 13329 89
imp 1344 13330
imp 13331 89
imp 13332 89
all 13333
= 670 11463
imp 13335 89
all 13336
imp 13337 89
+ 11468 142
= 17 13339
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 13338 13344
imp 13345 89
imp 13346 89
imp 13273 13347
imp 13348 89
imp 13349 89
imp 283 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 11500 1286
all 13359
all 13360
= 773 11509
imp 13362 89
all 13363
imp 13364 89
+ 11514 127
= 17 13366
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
imp 13365 13371
imp 13372 89
imp 13373 89
imp 13361 13374
imp 13375 89
imp 13376 89
imp 283 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
imp 11362 12678
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
imp 13385 13390
spec 12707 127 12708
spec 13391 5 13392
mp 13358 13393 2443
= 8735 1
mp 13329 2443 2443
intro 13396
intro 13397
mp 13331 2443 13398
intro 13399
dne 13400
subst 1680 17 8132 13401 3962
= 8735 3737
imp 1316 11195
imp 13404 89
imp 13405 89
imp 283 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
= 7973 2652
imp 13415 89
all 13416
imp 13417 89
+ 2657 303
= 17 13419
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
imp 13418 13424
imp 13425 89
imp 13426 89
imp 11351 13427
imp 13428 89
imp 13429 89
imp 283 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
imp 11362 1906
imp 13438 13439
imp 11537 12178
imp 13441 89
imp 13442 89
imp 283 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 11548 119
imp 13451 13452
all 13453
spec 13454 5 2443
spec 13440 1 13455
= 127 304
imp 13457 89
imp 13414 13458
mp 13414 2443 2443
intro 13460
intro 13461
mp 13459 2443 13462
intro 13463
dne 13464
mp 13414 13456 13465
mp 1344 2443 2443
intro 13467
intro 13468
mp 13331 2443 13469
intro 13470
dne 13471
mp 1344 13466 13472
refl 304
law 13474
subst 13403 5 1 13473 13475
subst 13395 8132 17 13402 13476
mp 13457 2443 2443
intro 13478
intro 13479
mp 13459 2443 13480
intro 13481
dne 13482
subst 3810 304 17 13477 13483
mp 4326 2443 13484
intro 13485
gen 13486
mp 13334 13394 13487
intro 13488
dne 13489
mp 37 2443 13490
intro 13491
gen 13492
mp 13270 13328 13493
intro 13494
dne 13495
intro 13496
intro 13497
gen 13498
gen 13499
intro 13500
gen 13501
mp 13208 13264 13502
gen 13503
mp 1120 13164 13504
intro 13505
imp 13270 89
= 127 8132
imp 13508 89
imp 1344 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
* 671 17
s 13515
= 7 13516
imp 13517 89
all 13518
imp 13519 89
* 1 13516
+ 13521 5
= 127 13522
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 13520 13527
imp 13528 89
imp 13529 89
all 13530
= 303 295
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
imp 293 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
all 13541
spec 444 5 2443
spec 13542 1 13543
spec 442 127 13544
= 142 3737
imp 13546 89
imp 11362 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
spec 13550 1 2443
= 142 276
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 274 13558
imp 13559 89
= 620 295
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 293 13565
imp 13566 89
= 620 1128
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
imp 1127 13572
imp 13573 89
imp 13567 13574
imp 1201 13575
all 13576
all 13577
= 184 1206
imp 13579 89
all 13580
imp 13581 89
+ 1211 17
= 142 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13582 13588
imp 13589 89
imp 13590 89
imp 13578 13591
imp 13592 89
imp 13593 89
imp 13560 13594
imp 13595 89
imp 13596 89
all 13597
imp 13598 89
spec 1342 17 2443
* 51 17
s 13601
= 268 13602
imp 13603 89
all 13604
imp 13605 89
* 1 13602
+ 13607 51
= 127 13608
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
imp 13606 13613
imp 13614 89
* 307 142
s 13616
= 1035 13617
imp 13618 89
all 13619
imp 13620 89
* 1 13617
+ 13622 1033
= 303 13623
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
imp 13621 13628
imp 13629 89
imp 855 13630
imp 1032 13631
all 13632
all 13633
imp 13634 13530
imp 13635 89
imp 13636 89
imp 13615 13637
imp 13638 89
spec 13597 5 2443
mp 13615 2443 2443
= 773 2650
imp 13642 89
all 13643
imp 13644 89
= 7 492
imp 13646 89
all 13647
imp 13648 89
* 1 492
+ 13650 5
= 620 13651
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 13649 13656
imp 13657 89
s 407
* 13659 303
s 13660
= 1123 13661
imp 13662 89
all 13663
imp 13664 89
* 1 13661
+ 13666 1121
= 620 13667
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
imp 13665 13672
imp 13673 89
imp 13658 13674
imp 13645 13675
* 307 620
s 13677
= 1273 13678
imp 13679 89
all 13680
imp 13681 89
* 1 13678
+ 13683 1271
= 627 13684
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
imp 13682 13689
imp 13690 89
imp 636 13691
imp 11500 13692
all 13693
spec 13694 5 2443
spec 13676 1 13695
= 2118 1317
imp 13697 89
all 13698
imp 13699 89
= 4534 5
imp 13701 89
all 13702
imp 13703 89
imp 13704 7193
imp 4381 13705
= 670 17
imp 13707 89
all 13708
imp 13709 89
imp 123 7885
imp 13710 13711
all 13712
spec 140 6 2443
spec 13713 620 13714
spec 13706 897 13715
mp 1032 13716 2443
spec 117 620 2443
mp 13700 13717 13718
mp 12645 13696 13719
mp 855 13720 2443
intro 13721
intro 13722
gen 13723
gen 13724
mp 13634 2443 13725
mp 13529 13726 2443
intro 13727
mp 13636 13641 13728
intro 13729
mp 13639 13640 13730
intro 13731
mp 13599 13600 13732
intro 13733
mp 1344 2443 13734
* 12649 17
s 13736
= 960 13737
imp 13738 89
all 13739
imp 13740 89
* 1 13737
+ 13742 958
= 127 13743
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
imp 13741 13748
imp 13749 89
= 670 13737
imp 13751 89
all 13752
imp 13753 89
+ 13742 142
= 127 13755
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
imp 13754 13760
imp 13761 89
* 11461 127
s 13763
= 7973 13764
imp 13765 89
all 13766
imp 13767 89
* 1 13764
+ 13769 303
= 142 13770
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
imp 13768 13775
imp 13776 89
= 7 13764
imp 13778 89
all 13779
imp 13780 89
+ 13769 5
= 142 13782
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13781 13787
imp 13788 89
imp 13789 3810
imp 13777 13790
* 11507 142
s 13792
= 184 13793
imp 13794 89
all 13795
imp 13796 89
* 1 13793
+ 13798 17
= 303 13799
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
imp 13797 13804
imp 13805 89
= 7 13793
imp 13807 89
all 13808
imp 13809 89
+ 13798 5
= 303 13811
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 13810 13816
imp 13817 89
imp 13818 119
imp 13806 13819
all 13820
= 184 492
imp 13822 89
all 13823
imp 13824 89
+ 13650 17
= 620 13826
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
imp 13825 13831
imp 13832 89
imp 13658 119
imp 13833 13834
all 13835
all 13836
= 627 570
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 568 13842
imp 13843 89
= 627 725
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
imp 724 13849
imp 13850 89
imp 13851 119
imp 13844 13852
all 13853
all 13854
all 13855
spec 738 17 2443
spec 13856 5 13857
spec 13837 669 13858
spec 13821 127 13859
spec 13791 8132 13860
mp 13762 13861 2443
= 7973 671
imp 13863 89
all 13864
imp 13865 89
= 8026 897
imp 13867 89
all 13868
imp 13869 89
* 897 127
s 13871
= 7 13872
imp 13873 89
all 13874
imp 13875 89
* 1 13872
+ 13877 5
= 142 13878
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 13876 13883
imp 13884 89
= 868 13764
imp 13886 89
all 13887
imp 13888 89
+ 13769 866
= 142 13890
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
imp 13889 13895
imp 13896 89
imp 13885 13897
imp 13870 13898
imp 12645 13631
all 13900
spec 13901 142 2443
spec 13899 1 13902
spec 107 669 2443
mp 13866 13903 13904
mp 13529 13905 2443
mp 13750 13862 13906
mp 13508 13735 13907
intro 13908
mp 13511 13553 13909
intro 13910
mp 13552 2443 13911
intro 13912
gen 13913
mp 13531 13545 13914
intro 13915
dne 13916
intro 13917
mp 1016 2443 2443
intro 13919
intro 13920
mp 1018 2443 13921
intro 13922
dne 13923
mp 1016 13918 13924
intro 13925
mp 904 2443 2443
intro 13927
intro 13928
mp 1018 2443 13929
intro 13930
dne 13931
mp 904 13926 13932
intro 13933
mp 1019 2443 2443
intro 13935
intro 13936
mp 1021 2443 13937
intro 13938
dne 13939
mp 1019 13934 13940
intro 13941
mp 283 2443 2443
intro 13943
intro 13944
mp 1021 2443 13945
intro 13946
dne 13947
mp 283 13942 13948
intro 13949
mp 1022 13950 2443
mp 13514 2443 13951
intro 13952
gen 13953
mp 1024 2443 13954
intro 13955
dne 13956
mp 13507 2443 13957
intro 13958
gen 13959
mp 1027 2443 13960
intro 13961
dne 13962
intro 13963
gen 13964
gen 13965
gen 13966
mp 1090 13506 13967
intro 13968
= 5 51
= 17 51
= 670 13602
imp 13972 89
all 13973
imp 13974 89
+ 13607 142
= 127 13976
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
imp 13975 13981
imp 13982 89
= 7 13602
imp 13984 89
all 13985
imp 13986 89
+ 13607 5
= 127 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13987 13993
imp 13994 89
imp 13995 2442
imp 13983 13996
* 51 127
s 13998
= 184 13999
imp 14000 89
all 14001
imp 14002 89
* 1 13999
+ 14004 17
= 142 14005
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
imp 14003 14010
imp 14011 89
= 7 13999
imp 14013 89
all 14014
imp 14015 89
+ 14004 5
= 142 14017
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
imp 14016 14022
imp 14023 89
imp 14024 119
imp 14012 14025
all 14026
= 620 570
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
imp 568 14032
imp 14033 89
= 620 725
imp 14035 89
all 14036
imp 14037 89
imp 14038 89
imp 724 14039
imp 14040 89
imp 14041 119
imp 14034 14042
all 14043
all 14044
all 14045
spec 738 5 2443
spec 14046 1 14047
spec 736 0 14048
spec 14027 17 14049
spec 13997 51 14050
mp 988 14051 2443
mp 283 14052 2443
intro 14053
mp 988 2443 2443
intro 14055
intro 14056
mp 990 2443 14057
intro 14058
dne 14059
mp 988 14054 14060
intro 14061
mp 976 2443 2443
intro 14063
intro 14064
mp 990 2443 14065
intro 14066
dne 14067
mp 976 14062 14068
intro 14069
mp 991 2443 2443
intro 14071
intro 14072
mp 993 2443 14073
intro 14074
dne 14075
mp 991 14070 14076
intro 14077
mp 993 2443 13945
intro 14079
dne 14080
mp 283 14078 14081
intro 14082
mp 994 14083 2443
mp 13971 2443 14084
intro 14085
gen 14086
mp 996 2443 14087
intro 14088
dne 14089
mp 13970 2443 14090
intro 14091
gen 14092
mp 999 2443 14093
intro 14094
dne 14095
intro 14096
gen 14097
gen 14098
mp 1004 13969 14099
intro 14100
= 6031 17
spec 9604 59 2443
* 303 69
= 14104 1
* 6846 5
= 14106 1
= 14106 64
refl 6030
law 14109
subst 14108 1797 127 2443 14110
subst 14107 362 17 2443 14111
= 1 14106
* 303 70
= 6847 14114
* 4365 1
* 620 59
= 14116 14117
all 14118
spec 86 142 2443
spec 14119 5 14120
spec 14115 1 14121
subst 14113 6030 6031 14122 14110
subst 14105 6030 17 14112 14123
mp 14102 14103 14124
intro 14125
mp 9606 2443 14126
intro 14127
gen 14128
mp 365 2443 14129
intro 14130
dne 14131
mp 9572 2443 14132
intro 14133
gen 14134
mp 365 2443 14135
intro 14136
dne 14137
intro 14138
intro 14139
gen 14140
gen 14141
gen 14142
mp 957 14101 14143
intro 14144
imp 1028 89
all 14146
imp 14147 89
imp 942 14148
all 14149
imp 1000 89
all 14151
imp 14152 89
ind 942
spec 14151 51 2443
spec 338 1 2443
mp 338 14155 14156
intro 14157
mp 14153 14154 14158
imp 13202 89
all 14160
imp 14161 89
spec 14160 1400 2443
s 6692
+ 14164 1
= 14165 12651
imp 14166 89
all 14167
imp 14168 89
+ 12656 6692
= 17 14170
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
imp 14169 14175
imp 14176 89
imp 14177 89
imp 13167 14178
imp 14179 89
imp 14180 89
imp 283 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 1078 14189
s 8798
+ 14191 1
= 14192 910
imp 14193 89
all 14194
imp 14195 89
+ 915 8798
= 17 14197
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
imp 14196 14202
imp 14203 89
imp 14204 89
imp 12428 14205
imp 14206 89
imp 14207 89
imp 283 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
imp 1150 14216
all 14217
spec 938 17 2443
spec 14218 5 14219
spec 14190 1 14220
mp 896 14221 2443
mp 935 14163 14222
intro 14223
mp 14162 2443 14224
intro 14225
gen 14226
mp 941 2443 14227
intro 14228
dne 14229
intro 14230
gen 14231
mp 14150 14159 14232
gen 14233
mp 944 14145 14234
intro 14235
s 6706
+ 14237 1
= 14238 12651
imp 14239 89
all 14240
imp 14241 89
+ 12656 6706
= 17 14243
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
imp 14242 14248
imp 14249 89
imp 14250 89
imp 13167 14251
imp 14252 89
imp 14253 89
imp 283 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
all 14260
imp 14261 89
s 6804
+ 14263 1
= 14264 11463
imp 14265 89
all 14266
imp 14267 89
+ 11468 6804
= 17 14269
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
imp 14268 14274
imp 14275 89
imp 14276 89
imp 13273 14277
imp 14278 89
imp 14279 89
imp 283 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
= 7 489
imp 14289 89
all 14290
imp 14291 89
* 1 489
+ 14293 5
= 620 14294
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
imp 14292 14299
imp 14300 89
imp 14301 302
imp 11455 14302
all 14303
all 14304
imp 14305 89
imp 14276 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
all 14312
imp 636 302
imp 11500 14314
all 14315
all 14316
imp 14317 89
imp 13373 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
all 14324
imp 14325 89
= 831 800
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
imp 797 14331
imp 14332 89
imp 14333 302
imp 791 14334
all 14335
all 14336
imp 14337 89
imp 787 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
all 14346
all 14347
spec 823 5 2443
spec 14348 1 14349
spec 821 407 14350
spec 14326 2014 14351
* 620 798
s 14353
+ 14354 1
= 14355 11509
imp 14356 89
all 14357
imp 14358 89
+ 11514 14353
= 17 14360
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
imp 14359 14365
imp 14366 89
imp 14367 89
imp 13361 14368
imp 14369 89
imp 14370 89
imp 283 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
all 14377
imp 14378 89
imp 11559 1548
all 14380
all 14381
* 627 831
s 14383
+ 14384 1
= 14385 11565
imp 14386 89
all 14387
imp 14388 89
+ 11570 14383
= 17 14390
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
imp 14389 14395
imp 14396 89
imp 14397 89
imp 14382 14398
imp 14399 89
imp 14400 89
imp 283 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
= 127 276
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
imp 274 14414
imp 14415 89
= 303 1278
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
imp 1277 14421
imp 14422 89
imp 13538 14423
imp 11500 14424
all 14425
all 14426
= 127 14360
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
imp 14359 14432
imp 14433 89
imp 14434 89
imp 14427 14435
imp 14436 89
imp 14437 89
imp 14416 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
spec 14407 5 2443
spec 14441 1 2443
= 268 13999
imp 14446 89
all 14447
imp 14448 89
+ 14004 51
= 142 14450
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
imp 14449 14455
imp 14456 89
= 340 897
imp 14458 89
all 14459
imp 14460 89
= 340 1317
imp 14462 89
all 14463
imp 14464 89
* 51 142
s 14466
= 7 14467
imp 14468 89
all 14469
imp 14470 89
* 1 14467
+ 14472 5
= 303 14473
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
imp 14471 14478
imp 14479 89
imp 14480 13995
imp 14465 14481
spec 14304 0 2443
spec 14482 51 14483
spec 344 303 2443
mp 14461 14484 14485
mp 14457 14486 2443
mp 283 2443 14487
= 5 627
imp 14489 89
* 307 303
s 14491
= 1123 14492
imp 14493 89
all 14494
imp 14495 89
* 1 14492
+ 14497 1121
= 620 14498
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
imp 14496 14503
imp 14504 89
+ 307 1
= 14506 2650
imp 14507 89
all 14508
imp 14509 89
+ 13659 1
= 14511 2541
imp 14512 89
all 14513
imp 14514 89
* 13659 620
s 14516
= 7 14517
imp 14518 89
all 14519
imp 14520 89
* 1 14517
+ 14522 5
= 627 14523
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
imp 14521 14528
imp 14529 89
* 13659 142
s 14531
= 7 14532
imp 14533 89
all 14534
imp 14535 89
* 1 14532
+ 14537 5
= 303 14538
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
imp 14536 14543
imp 14544 89
imp 14530 14545
imp 14515 14546
imp 807 14301
imp 11559 14548
all 14549
spec 14550 6 2443
spec 14547 9122 14551
= 14511 6
imp 14553 89
all 14554
imp 14555 89
imp 7193 14556
spec 190 6 2443
spec 14557 627 14558
mp 1201 14559 2443
mp 14510 14552 14560
* 407 620
s 14562
= 7 14563
imp 14564 89
all 14565
imp 14566 89
* 1 14563
+ 14568 5
= 627 14569
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
imp 14567 14574
imp 14575 89
= 1273 14517
imp 14577 89
all 14578
imp 14579 89
+ 14522 1271
= 627 14581
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 14580 14586
imp 14587 89
imp 14576 14588
imp 4397 14589
* 307 627
s 14591
= 1535 14592
imp 14593 89
all 14594
imp 14595 89
* 1 14592
+ 14597 1533
= 798 14598
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 14596 14603
imp 14604 89
imp 807 14605
imp 2646 14606
all 14607
spec 14608 5 2443
spec 14590 1 14609
mp 1201 14610 2443
all 14550
imp 11617 841
all 14613
all 14614
= 773 2541
imp 14616 89
all 14617
imp 14618 89
imp 732 14576
imp 14619 14620
imp 14615 14621
s 2125
= 184 14623
imp 14624 89
all 14625
imp 14626 89
* 183 831
s 14628
= 7 14629
imp 14630 89
all 14631
imp 14632 89
* 1 14629
+ 14634 5
= 1270 14635
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
imp 14633 14640
imp 14641 89
imp 14642 807
imp 14627 14643
all 14644
all 14645
imp 14301 807
imp 11559 14647
imp 14646 14648
all 14649
* 183 1270
s 14651
= 7 14652
imp 14653 89
all 14654
imp 14655 89
* 1 14652
+ 14657 5
= 1532 14658
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
imp 14656 14663
imp 14664 89
imp 14665 840
imp 619 14666
all 14667
all 14668
imp 636 840
imp 848 14670
imp 14669 14671
all 14672
all 14673
* 183 1532
s 14675
= 7 14676
imp 14677 89
all 14678
imp 14679 89
* 1 14676
+ 14681 5
= 2125 14682
imp 14683 89
all 14684
imp 14685 89
imp 14686 89
imp 14680 14687
imp 14688 89
= 1270 629
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
imp 626 14694
imp 14695 89
imp 14689 14696
imp 619 14697
all 14698
all 14699
= 798 751
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
imp 749 14705
imp 14706 89
imp 14707 14642
imp 848 14708
imp 14700 14709
all 14710
all 14711
all 14712
* 183 2125
s 14714
= 7 14715
imp 14716 89
all 14717
imp 14718 89
* 1 14715
+ 14720 5
= 3023 14721
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
imp 14719 14726
imp 14727 89
imp 14728 636
imp 619 14729
all 14730
all 14731
imp 855 14665
imp 848 14733
imp 14732 14734
all 14735
all 14736
all 14737
all 14738
= 3201 833
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
imp 830 14744
imp 14745 89
imp 14746 636
imp 619 14747
all 14748
all 14749
= 2125 629
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
imp 626 14755
imp 14756 89
imp 855 14757
imp 848 14758
imp 14750 14759
all 14760
all 14761
all 14762
all 14763
all 14764
spec 864 303 2443
spec 14765 142 14766
spec 14739 127 14767
spec 14713 17 14768
spec 14674 1317 14769
spec 14650 5 14770
spec 14622 1 14771
mp 14612 14772 2443
mp 11455 14773 2443
mp 302 14774 2443
mp 14301 14611 14775
mp 14505 14561 14776
intro 14777
= 25 798
imp 14779 89
all 14780
imp 14781 89
imp 1907 7193
imp 136 14783
spec 225 5 2443
spec 14784 627 14785
= 773 6
imp 14787 89
all 14788
imp 14789 89
imp 14790 136
spec 376 5 2443
spec 14791 627 14792
mp 11455 14793 2443
mp 14782 14786 14794
mp 14490 14795 2443
mp 1201 14778 14796
mp 1135 2443 14797
intro 14798
* 17 1270
s 14800
+ 14801 1
s 6
* 14803 142
s 14804
= 14802 14805
imp 14806 89
all 14807
imp 14808 89
* 1 14805
+ 14810 14800
= 303 14811
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
imp 14809 14816
imp 14817 89
subst 1643 5 627 2443 3800
* 11621 142
s 14820
= 1273 14821
imp 14822 89
all 14823
imp 14824 89
* 1 14821
+ 14826 1271
= 303 14827
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
imp 14825 14832
imp 14833 89
* 2650 127
s 14835
= 7 14836
imp 14837 89
all 14838
imp 14839 89
* 1 14836
+ 14841 5
= 142 14842
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
imp 14840 14847
imp 14848 89
= 8039 14836
imp 14850 89
all 14851
imp 14852 89
+ 14841 627
= 142 14854
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 14853 14859
imp 14860 89
+ 2650 1
* 2541 142
s 14863
= 14862 14864
imp 14865 89
all 14866
imp 14867 89
* 1 14864
+ 14869 798
= 303 14870
imp 14871 89
all 14872
imp 14873 89
imp 14874 89
imp 14868 14875
imp 14876 89
= 7 14864
imp 14878 89
all 14879
imp 14880 89
+ 14869 5
= 303 14882
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
imp 14881 14887
imp 14888 89
imp 14889 8072
imp 14877 14890
* 2883 303
s 14892
= 184 14893
imp 14894 89
all 14895
imp 14896 89
* 1 14893
+ 14898 17
= 620 14899
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 14897 14904
imp 14905 89
= 7 14893
imp 14907 89
all 14908
imp 14909 89
+ 14898 5
= 620 14911
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
imp 14910 14916
imp 14917 89
imp 14918 119
imp 14906 14919
all 14920
= 184 14563
imp 14922 89
all 14923
imp 14924 89
+ 14568 17
= 627 14926
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
imp 14925 14931
imp 14932 89
imp 14576 119
imp 14933 14934
all 14935
all 14936
= 798 570
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
imp 568 14942
imp 14943 89
= 798 725
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
imp 724 14949
imp 14950 89
imp 14951 119
imp 14944 14952
all 14953
all 14954
all 14955
spec 738 127 2443
spec 14956 17 14957
spec 14937 627 14958
spec 14921 620 14959
spec 14891 1 14960
* 2650 303
s 14962
= 8039 14963
imp 14964 89
all 14965
imp 14966 89
* 1 14963
+ 14968 627
= 620 14969
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 14967 14974
imp 14975 89
= 14862 2650
imp 14977 89
all 14978
imp 14979 89
+ 2541 1
= 14981 2541
imp 14982 89
all 14983
imp 14984 89
* 2541 620
s 14986
= 7 14987
imp 14988 89
all 14989
imp 14990 89
* 1 14987
+ 14992 5
= 627 14993
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
imp 14991 14998
imp 14999 89
imp 15000 14889
imp 14985 15001
spec 14550 627 2443
spec 15002 620 15003
spec 107 1317 2443
mp 14980 15004 15005
mp 14976 15006 2443
mp 14861 14961 15007
= 184 533
imp 15009 89
all 15010
imp 15011 89
* 1 533
+ 15013 17
= 303 15014
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 15012 15019
imp 15020 89
subst 15021 5 627 2443 2443
mp 14849 15008 15022
subst 14834 620 1 15023 2443
subst 14818 627 5 14819 15024
mp 1135 2443 15025
intro 15026
mp 14490 14799 15027
intro 15028
dne 15029
intro 15030
intro 15031
gen 15032
gen 15033
mp 13273 2443 15034
mp 14276 15035 2443
intro 15036
mp 14279 14488 15037
intro 15038
mp 14282 14445 15039
intro 15040
mp 14443 14444 15041
intro 15042
intro 15043
mp 14305 2443 2443
intro 15045
intro 15046
mp 14307 2443 15047
intro 15048
dne 15049
mp 14305 15044 15050
intro 15051
mp 14276 2443 2443
intro 15053
intro 15054
mp 14307 2443 15055
intro 15056
dne 15057
mp 14276 15052 15058
intro 15059
mp 14308 15060 2443
mp 14409 2443 15061
intro 15062
gen 15063
mp 14310 2443 15064
intro 15065
dne 15066
mp 14379 2443 15067
intro 15068
gen 15069
mp 14313 14352 15070
intro 15071
dne 15072
intro 15073
mp 787 2443 2443
intro 15075
intro 15076
mp 886 2443 15077
intro 15078
dne 15079
mp 787 15074 15080
intro 15081
mp 884 2443 2443
intro 15083
intro 15084
mp 886 2443 15085
intro 15086
dne 15087
mp 884 15082 15088
intro 15089
mp 887 2443 2443
intro 15091
intro 15092
mp 889 2443 15093
intro 15094
dne 15095
mp 887 15090 15096
intro 15097
mp 889 2443 13945
intro 15099
dne 15100
mp 283 15098 15101
intro 15102
mp 890 15103 2443
mp 14288 2443 15104
intro 15105
gen 15106
mp 892 2443 15107
intro 15108
dne 15109
mp 14262 2443 15110
intro 15111
gen 15112
mp 895 2443 15113
intro 15114
dne 15115
intro 15116
gen 15117
gen 15118
gen 15119
mp 939 14236 15120
intro 15121
* 407 627
s 15123
= 7 15124
imp 15125 89
all 15126
imp 15127 89
* 1 15124
+ 15129 5
= 798 15130
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
imp 15128 15135
imp 15136 89
imp 15137 89
all 15138
imp 840 89
all 15140
imp 15141 89
= 1270 295
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
imp 293 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
all 15152
spec 444 620 2443
spec 15153 303 15154
spec 15142 5 15155
= 184 15124
imp 15157 89
all 15158
imp 15159 89
+ 15129 17
= 798 15161
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 15160 15166
imp 15167 89
* 669 798
s 15169
= 7 15170
imp 15171 89
all 15172
imp 15173 89
* 1 15170
+ 15175 5
= 831 15176
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
imp 15174 15181
imp 15182 89
* 669 620
s 15184
= 184 15185
imp 15186 89
all 15187
imp 15188 89
* 1 15185
+ 15190 17
= 627 15191
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 15189 15196
imp 15197 89
= 7 15185
imp 15199 89
all 15200
imp 15201 89
+ 15190 5
= 627 15203
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
imp 15202 15208
imp 15209 89
imp 15210 119
imp 15198 15211
* 671 627
s 15213
= 184 15214
imp 15215 89
all 15216
imp 15217 89
* 1 15214
+ 15219 17
= 798 15220
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
imp 15218 15225
imp 15226 89
= 7 15214
imp 15228 89
all 15229
imp 15230 89
+ 15219 5
= 798 15232
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 15231 15237
imp 15238 89
imp 15239 119
imp 15227 15240
all 15241
* 407 798
s 15243
= 184 15244
imp 15245 89
all 15246
imp 15247 89
* 1 15244
+ 15249 17
= 831 15250
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
imp 15248 15255
imp 15256 89
= 7 15244
imp 15258 89
all 15259
imp 15260 89
+ 15249 5
= 831 15262
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
imp 15261 15267
imp 15268 89
imp 15269 119
imp 15257 15270
all 15271
all 15272
= 1270 570
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
imp 568 15278
imp 15279 89
= 1270 725
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
imp 724 15285
imp 15286 89
imp 15287 119
imp 15280 15288
all 15289
all 15290
all 15291
spec 738 303 2443
spec 15292 142 15293
spec 15273 17 15294
spec 15242 1 15295
spec 15212 5 15296
= 773 142
imp 15298 89
all 15299
imp 15300 89
= 670 303
imp 15302 89
all 15303
imp 15304 89
imp 15183 15210
imp 15305 15306
imp 791 14643
all 15308
spec 15309 17 2443
spec 15307 1 15310
mp 15301 15311 2443
mp 15137 15312 2443
mp 13658 15297 15313
mp 13833 15314 2443
subst 15183 1 5 15315 2443
mp 15168 2443 15316
intro 15317
gen 15318
mp 15139 15156 15319
intro 15320
dne 15321
intro 15322
intro 15323
intro 15324
gen 15325
gen 15326
gen 15327
gen 15328
gen 15329
gen 15330
gen 15331
mp 865 15122 15332
intro 15333
imp 472 392
imp 353 15335
all 15336
= 2490 5
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 15337 15342
imp 15343 89
imp 15344 89
imp 353 15345
imp 15346 89
imp 15347 89
all 15348
+ 620 127
+ 15350 1
= 15351 5
imp 15352 89
all 15353
imp 15354 89
imp 15355 89
imp 395 15356
imp 15357 89
imp 15358 89
imp 353 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
spec 405 128 2443
spec 15364 5 15365
imp 840 302
imp 1032 15367
all 15368
all 15369
imp 15370 89
imp 1102 15371
imp 15372 89
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 807 758
imp 791 15380
all 15381
all 15382
imp 15383 89
all 15384
imp 10485 392
imp 353 15386
all 15387
imp 840 758
imp 1032 15389
all 15390
all 15391
imp 15392 89
all 15393
imp 15394 89
imp 7937 15395
imp 15388 15396
imp 353 15397
imp 14642 758
imp 619 15399
all 15400
all 15401
imp 15402 89
all 15403
imp 15404 89
imp 10600 15405
imp 395 15406
imp 353 15407
all 15408
= 1532 629
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 626 15414
imp 15415 89
imp 15416 758
imp 619 15417
all 15418
all 15419
imp 15420 89
all 15421
imp 15422 89
imp 13704 15423
imp 395 15424
imp 353 15425
all 15426
all 15427
spec 771 142 2443
spec 15428 127 15429
spec 15409 17 15430
spec 15398 1 15431
mp 353 15432 2443
mp 15337 15433 2443
= 1524 15350
imp 15435 89
all 15436
imp 15437 89
imp 15355 7937
imp 15438 15439
imp 123 10600
imp 10564 15441
all 15442
spec 140 142 2443
spec 15443 2487 15444
spec 15440 1 15445
= 2487 2487
spec 2484 5 2443
refl 2487
law 15449
mp 15447 15448 15450
intro 15451
mp 2486 15446 15452
mp 15341 15453 2443
mp 9713 15434 15454
= 7973 1206
imp 15456 89
all 15457
imp 15458 89
+ 1211 303
= 17 15460
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
imp 15459 15465
imp 15466 89
imp 14642 302
imp 1201 15468
all 15469
all 15470
imp 15471 89
imp 15467 15472
imp 15473 89
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
* 671 127
s 15481
= 670 15482
imp 15483 89
all 15484
imp 15485 89
* 1 15482
+ 15487 142
= 5 15488
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
imp 15486 15493
imp 15494 89
= 142 14294
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
imp 14292 15500
imp 15501 89
= 127 14294
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
imp 14292 15507
imp 15508 89
imp 15502 15509
imp 1032 15510
all 15511
all 15512
imp 15513 89
imp 15495 15514
imp 15515 89
imp 15516 89
all 15517
imp 10485 524
imp 353 15519
all 15520
imp 7941 605
imp 353 15522
all 15523
* 897 142
s 15525
= 184 15526
imp 15527 89
all 15528
imp 15529 89
* 1 15526
+ 15531 17
= 5 15532
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
imp 15530 15537
imp 15538 89
= 303 629
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
imp 626 15544
imp 15545 89
imp 15546 643
imp 1201 15547
all 15548
all 15549
imp 15550 89
imp 15539 15551
imp 15552 89
imp 15553 89
all 15554
imp 15555 89
imp 388 15556
imp 15524 15557
imp 601 15558
imp 388 476
imp 353 15560
all 15561
= 5 13826
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
imp 13825 15567
imp 15568 89
= 620 800
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 797 15574
imp 15575 89
= 127 800
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 797 15581
imp 15582 89
imp 15576 15583
imp 619 15584
all 15585
all 15586
imp 15587 89
imp 15569 15588
imp 15589 89
imp 15590 89
all 15591
imp 15592 89
imp 472 15593
imp 15562 15594
imp 468 15595
all 15596
spec 659 1 2443
spec 658 5 15598
spec 15597 127 15599
spec 15559 17 15600
mp 349 15601 2443
mp 15521 15602 2443
= 15351 17
imp 15604 89
all 15605
imp 15606 89
= 128 15350
imp 15608 89
all 15609
imp 15610 89
+ 627 142
= 143 15612
imp 15613 89
all 15614
imp 15615 89
+ 15612 1
= 15617 5
imp 15618 89
all 15619
imp 15620 89
imp 15621 743
imp 15616 15622
imp 123 9713
imp 3829 15624
all 15625
spec 140 17 2443
spec 15626 2482 15627
spec 15623 5 15628
+ 17 303
= 15630 2482
spec 15609 303 2443
spec 9149 303 9150
mp 15631 15632 15633
intro 15634
mp 15611 15629 15635
mp 15607 15636 2443
mp 132 15603 15637
= 8026 1319
imp 15639 89
all 15640
imp 15641 89
+ 1324 620
= 17 15643
imp 15644 89
all 15645
imp 15646 89
imp 15647 89
imp 15642 15648
imp 15649 89
imp 14665 302
imp 1313 15651
all 15652
all 15653
imp 15654 89
imp 15650 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
spec 15661 1 2443
imp 840 15509
imp 1032 15665
all 15666
all 15667
imp 15668 89
imp 15495 15669
imp 15670 89
spec 15475 17 2443
mp 15495 2443 2443
= 303 14569
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
imp 14567 15678
imp 15679 89
= 142 14569
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
imp 14567 15685
imp 15686 89
imp 15680 15687
imp 4381 15688
= 303 800
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
imp 797 15694
imp 15695 89
imp 15576 15696
imp 1313 15697
all 15698
spec 15699 5 2443
spec 15689 1 15700
mp 1032 15701 2443
* 407 831
s 15703
= 7 15704
imp 15705 89
all 15706
imp 15707 89
* 1 15704
+ 15709 5
= 1270 15710
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
imp 15708 15715
imp 15716 89
imp 15717 15680
imp 4381 15718
imp 14665 15576
imp 1313 15720
all 15721
spec 15722 5 2443
spec 15719 1 15723
mp 1032 15724 2443
mp 840 15725 2443
mp 15502 15702 15726
intro 15727
intro 15728
gen 15729
gen 15730
mp 15668 15673 15731
intro 15732
mp 15671 15672 15733
intro 15734
mp 15477 15664 15735
intro 15736
intro 15737
mp 15513 2443 2443
intro 15739
intro 15740
mp 15515 2443 15741
intro 15742
dne 15743
mp 15513 15738 15744
intro 15745
intro 15673
intro 15747
mp 15515 2443 15748
intro 15749
dne 15750
mp 15495 15746 15751
intro 15752
mp 15516 15753 2443
mp 15663 2443 15754
intro 15755
gen 15756
mp 15518 15638 15757
intro 15758
dne 15759
mp 15480 2443 15760
intro 15761
gen 15762
mp 15385 15455 15763
intro 15764
dne 15765
intro 15766
mp 15341 2443 2443
intro 15768
intro 15769
mp 15343 2443 15770
intro 15771
dne 15772
mp 15341 15767 15773
intro 15774
mp 15337 2443 2443
intro 15776
intro 15777
mp 15343 2443 15778
intro 15779
dne 15780
mp 15337 15775 15781
intro 15782
mp 15344 2443 2443
intro 15784
intro 15785
mp 15346 2443 15786
intro 15787
dne 15788
mp 15344 15783 15789
intro 15790
mp 353 2443 2443
intro 15792
intro 15793
mp 15346 2443 15794
intro 15795
dne 15796
mp 353 15791 15797
intro 15798
mp 15347 15799 2443
mp 15379 2443 15800
intro 15801
gen 15802
mp 15349 15366 15803
intro 15804
dne 15805
gen 15806
gen 15807
gen 15808
gen 15809
mp 824 15334 15810
intro 15811
imp 807 15509
imp 1948 15813
all 15814
all 15815
imp 15816 89
all 15817
imp 15818 89
imp 388 15819
all 15820
spec 15820 5 2443
mp 7062 15822 7088
intro 15823
= 184 669
imp 15825 89
all 15826
imp 15827 89
imp 15828 15813
all 15829
all 15830
imp 15831 89
all 15832
imp 15833 89
imp 531 15834
imp 15820 15835
all 15836
= 2 17
imp 15838 89
all 15839
imp 15840 89
imp 287 759
all 15842
all 15843
imp 15844 89
all 15845
imp 15846 89
imp 15841 15847
ind 15820
= 0 295
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 293 15854
imp 15855 89
imp 14301 15856
imp 287 15857
all 15858
all 15859
spec 15845 0 2443
= 184 17
imp 15862 89
all 15863
imp 15864 89
spec 196 5 2443
= 773 0
imp 15867 89
all 15868
imp 15869 89
imp 112 7193
imp 15870 15871
spec 13713 0 13714
spec 15872 5 15873
mp 287 15874 2443
mp 15841 15875 3964
mp 15865 15866 15876
intro 15877
dne 15878
intro 15879
intro 15880
gen 15881
gen 15882
mp 15860 15861 15883
intro 15884
intro 15885
mp 15848 15849 15886
mp 388 2443 2443
= 184 671
imp 15889 89
all 15890
imp 15891 89
imp 840 643
imp 15892 15893
all 15894
all 15895
imp 15896 89
all 15897
imp 15898 89
imp 14576 89
all 15900
imp 807 89
all 15902
imp 15903 89
= 831 295
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
imp 293 15909
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
all 15914
spec 444 303 2443
spec 15915 142 15916
spec 15904 5 15917
imp 14642 15583
imp 901 15919
all 15920
all 15921
imp 15922 89
all 15923
imp 15924 89
* 669 303
s 15926
= 184 15927
imp 15928 89
all 15929
imp 15930 89
* 1 15927
+ 15932 17
= 5 15933
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
imp 15931 15938
imp 15939 89
imp 15696 15583
imp 791 15941
all 15942
all 15943
imp 15944 89
imp 15940 15945
imp 15946 89
imp 15947 89
all 15948
imp 10485 1999
imp 353 15950
all 15951
* 671 620
s 15953
= 184 15954
imp 15955 89
all 15956
imp 15957 89
* 1 15954
+ 15959 17
= 5 15960
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
imp 15958 15965
imp 15966 89
= 620 833
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
imp 830 15972
imp 15973 89
= 127 833
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
imp 830 15979
imp 15980 89
imp 15974 15981
imp 1032 15982
all 15983
all 15984
imp 15985 89
imp 15967 15986
imp 15987 89
imp 15988 89
all 15989
imp 15990 89
imp 10485 15991
imp 15952 15992
imp 7234 15993
imp 388 6867
imp 353 15995
all 15996
= 5 15161
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
imp 15160 16002
imp 16003 89
= 627 14635
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
imp 14633 16009
imp 16010 89
= 127 14635
imp 16012 89
all 16013
imp 16014 89
imp 16015 89
imp 14633 16016
imp 16017 89
imp 16011 16018
imp 619 16019
all 16020
all 16021
imp 16022 89
imp 16004 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
imp 7941 16028
imp 15997 16029
imp 4023 16030
all 16031
= 798 629
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
imp 626 16037
imp 16038 89
imp 16039 643
imp 619 16040
all 16041
all 16042
imp 16043 89
imp 615 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
imp 388 16049
imp 608 16050
imp 601 16051
all 16052
all 16053
spec 659 5 2443
spec 16054 127 16055
spec 16032 17 16056
spec 15994 1 16057
mp 468 16058 2443
= 8 627
imp 16060 89
all 16061
imp 16062 89
imp 16063 1999
imp 353 16064
spec 16065 1 2443
mp 353 16066 2443
= 143 620
imp 16068 89
all 16069
imp 16070 89
imp 9713 123
imp 3824 16072
spec 140 1 2443
spec 139 127 16074
spec 16073 303 16075
mp 472 16076 2443
mp 16071 16077 2443
mp 7941 16067 16078
intro 16079
intro 16080
gen 16081
mp 479 16059 16082
= 2118 142
imp 16084 89
all 16085
imp 16086 89
imp 13704 123
imp 14782 16088
spec 139 620 16074
spec 16089 127 16090
* 669 627
s 16092
= 7 16093
imp 16094 89
all 16095
imp 16096 89
* 1 16093
+ 16098 5
= 798 16099
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
imp 16097 16104
imp 16105 89
= 8 798
imp 16107 89
all 16108
imp 16109 89
imp 16106 16110
= 8 831
imp 16112 89
all 16113
imp 16114 89
imp 840 16115
all 16116
= 8 1270
imp 16118 89
all 16119
imp 16120 89
imp 15149 16121
all 16122
all 16123
spec 664 620 2443
spec 16124 303 16125
spec 16117 17 16126
spec 16111 1 16127
mp 14576 16128 2443
mp 16063 16091 16129
mp 16087 16130 2443
mp 472 16083 16131
imp 14665 15981
imp 12645 16133
all 16134
all 16135
imp 16136 89
all 16137
imp 16138 89
spec 16137 1 2443
= 5 303
imp 16141 89
= 773 627
imp 16143 89
all 16144
imp 16145 89
= 620 15262
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
imp 15261 16151
imp 16152 89
= 142 15262
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
imp 15261 16158
imp 16159 89
imp 16153 16160
imp 16146 16161
= 303 14635
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 14633 16167
imp 16168 89
imp 16011 16169
imp 1201 16170
all 16171
spec 16172 5 2443
spec 16162 1 16173
mp 791 16174 2443
* 407 1270
s 16176
= 7 16177
imp 16178 89
all 16179
imp 16180 89
* 1 16177
+ 16182 5
= 1532 16183
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
imp 16181 16188
imp 16189 89
imp 16190 16153
imp 16146 16191
imp 14689 16011
imp 1201 16193
all 16194
spec 16195 5 2443
spec 16192 1 16196
mp 791 16197 2443
mp 14642 16198 2443
mp 15696 16175 16199
intro 16200
spec 14784 303 14785
spec 14791 303 14792
mp 901 16203 2443
mp 7169 16202 16204
mp 16142 16205 2443
mp 791 16201 16206
mp 15583 2443 16207
intro 16208
* 6 798
s 16210
= 184 16211
imp 16212 89
all 16213
imp 16214 89
* 1 16211
+ 16216 17
= 142 16217
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
imp 16215 16222
imp 16223 89
subst 1643 5 303 2443 3800
* 897 831
s 16226
= 7 16227
imp 16228 89
all 16229
imp 16230 89
* 1 16227
+ 16232 5
= 1270 16233
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
imp 16231 16238
imp 16239 89
* 1317 798
s 16241
= 7 16242
imp 16243 89
all 16244
imp 16245 89
* 1 16242
+ 16247 5
= 142 16248
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
imp 16246 16253
imp 16254 89
= 670 16227
imp 16256 89
all 16257
imp 16258 89
+ 16232 142
= 1270 16260
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 16259 16265
imp 16266 89
* 1317 1270
s 16268
= 7973 16269
imp 16270 89
all 16271
imp 16272 89
* 1 16269
+ 16274 303
= 1532 16275
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
imp 16273 16280
imp 16281 89
= 7 16269
imp 16283 89
all 16284
imp 16285 89
+ 16274 5
= 1532 16287
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
imp 16286 16292
imp 16293 89
imp 16294 3810
imp 16282 16295
* 2650 1532
s 16297
= 184 16298
imp 16299 89
all 16300
imp 16301 89
* 1 16298
+ 16303 17
= 2125 16304
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 16302 16309
imp 16310 89
= 7 16298
imp 16312 89
all 16313
imp 16314 89
+ 16303 5
= 2125 16316
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
imp 16315 16321
imp 16322 89
imp 16323 119
imp 16311 16324
all 16325
* 407 2125
s 16327
= 184 16328
imp 16329 89
all 16330
imp 16331 89
* 1 16328
+ 16333 17
= 3023 16334
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 16332 16339
imp 16340 89
= 7 16328
imp 16342 89
all 16343
imp 16344 89
+ 16333 5
= 3023 16346
imp 16347 89
all 16348
imp 16349 89
imp 16350 89
imp 16345 16351
imp 16352 89
imp 16353 119
imp 16341 16354
all 16355
all 16356
= 3201 570
imp 16358 89
all 16359
imp 16360 89
imp 16361 89
imp 568 16362
imp 16363 89
= 3201 725
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
imp 724 16369
imp 16370 89
imp 16371 119
imp 16364 16372
all 16373
all 16374
all 16375
spec 738 831 2443
spec 16376 798 16377
spec 16357 303 16378
spec 16326 127 16379
spec 16296 1 16380
mp 16267 16381 2443
mp 16240 16382 2443
subst 16255 127 1 16383 2443
intro 16384
* 6 1270
s 16386
= 184 16387
imp 16388 89
all 16389
imp 16390 89
* 1 16387
+ 16392 17
= 1532 16393
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 16391 16398
imp 16399 89
refl 303
law 16401
subst 7634 303 5 16225 16402
subst 16400 5 303 16403 2443
mp 16240 16385 16404
subst 16224 303 5 16225 16405
mp 15583 2443 16406
intro 16407
mp 16142 16209 16408
intro 16409
dne 16410
intro 16411
intro 16412
gen 16413
gen 16414
mp 15922 16140 16415
intro 16416
intro 16417
mp 15944 2443 2443
intro 16419
intro 16420
mp 15946 2443 16421
intro 16422
dne 16423
mp 15944 16418 16424
intro 16425
mp 15940 2443 2443
intro 16427
intro 16428
mp 15946 2443 16429
intro 16430
dne 16431
mp 15940 16426 16432
intro 16433
mp 15947 16434 2443
mp 16139 2443 16435
intro 16436
gen 16437
mp 15949 16132 16438
intro 16439
dne 16440
mp 15925 2443 16441
intro 16442
gen 16443
mp 15901 15918 16444
intro 16445
dne 16446
mp 15899 2443 16447
intro 16448
gen 16449
mp 15818 15888 16450
intro 16451
dne 16452
intro 16453
= 25 183
imp 16455 89
all 16456
imp 16457 89
imp 201 123
imp 16458 16459
spec 139 208 16074
spec 16460 17 16461
spec 117 1 2443
mp 117 16462 16463
mp 531 16464 2443
mp 388 16454 16465
intro 16466
intro 16467
gen 16468
mp 15837 15887 16469
mp 15821 15824 16470
intro 16471
intro 16472
intro 16473
gen 16474
gen 16475
gen 16476
gen 16477
mp 772 15812 16478
intro 16479
+ 578 5
= 16481 303
imp 16482 89
all 16483
imp 16484 89
imp 16485 89
imp 724 16486
imp 16487 89
+ 578 17
= 16489 303
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 568 16494
imp 16495 89
= 773 15927
imp 16497 89
all 16498
imp 16499 89
* 15927 1
+ 16501 127
= 16502 620
imp 16503 89
all 16504
imp 16505 89
imp 16506 89
imp 16500 16507
imp 16508 89
= 7 15927
imp 16510 89
all 16511
imp 16512 89
+ 16501 5
= 16514 620
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
imp 16513 16519
imp 16520 89
imp 16521 1906
imp 16509 16522
* 15954 1
+ 16524 17
= 16525 627
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
imp 15958 16530
imp 16531 89
= 7 15954
imp 16533 89
all 16534
imp 16535 89
+ 16524 5
= 16537 627
imp 16538 89
all 16539
imp 16540 89
imp 16541 89
imp 16536 16542
imp 16543 89
imp 16544 119
imp 16532 16545
all 16546
= 695 798
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
imp 694 16552
imp 16553 89
= 413 798
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
imp 411 16559
imp 16560 89
imp 16561 119
imp 16554 16562
all 16563
all 16564
spec 714 142 2443
spec 16565 288 16566
spec 16547 5 16567
spec 16523 1 16568
+ 15932 5
= 620 16570
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
imp 16513 16575
imp 16576 89
imp 16577 16521
* 622 1
+ 16579 5
= 16580 627
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
imp 626 16585
imp 16586 89
imp 636 16587
all 16588
= 798 295
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
imp 293 16594
imp 16595 89
= 427 798
imp 16597 89
all 16598
imp 16599 89
imp 16600 89
imp 293 16601
imp 16602 89
imp 16596 16603
all 16604
all 16605
spec 719 142 2443
spec 16606 127 16607
spec 16589 17 16608
spec 16578 5 16609
mp 577 16610 2443
mp 16496 16569 16611
spec 16578 1 16609
mp 732 16613 2443
mp 16488 16612 16614
intro 16615
intro 16616
gen 16617
gen 16618
gen 16619
gen 16620
gen 16621
mp 739 16480 16622
intro 16623
mp 293 2443 2443
intro 16625
intro 16626
mp 301 2443 16627
intro 16628
dne 16629
mp 293 2443 16630
mp 299 2443 2443
intro 16632
intro 16633
mp 301 2443 16634
intro 16635
dne 16636
spec 16491 1 2443
* 536 5
+ 16639 17
= 16640 1
subst 2480 142 295 2443 8075
= 16640 42
= 578 569
spec 66 289 2443
spec 16644 1 16645
refl 427
law 16647
subst 16643 426 294 16646 16648
subst 16641 295 142 16642 16649
mp 428 16638 16650
intro 16651
mp 16493 2443 16652
intro 16653
gen 16654
mp 298 16637 16655
intro 16656
dne 16657
mp 431 16631 16658
intro 16659
intro 16660
gen 16661
gen 16662
gen 16663
gen 16664
mp 720 16624 16665
intro 16666
imp 681 89
all 16668
+ 676 17
= 677 16670
= 8061 9148
imp 16672 4351
spec 8067 17 8068
spec 16673 676 16674
+ 13515 142
= 16676 1
* 671 1
+ 16678 127
+ 13515 127
= 16679 16680
imp 388 1906
imp 136 16682
spec 229 5 2443
spec 16683 1 16684
= 773 671
imp 16686 89
all 16687
imp 16688 89
= 670 897
imp 16690 89
all 16691
imp 16692 89
+ 1052 127
= 16694 620
+ 16678 142
= 16696 620
imp 16697 219
imp 16695 16698
imp 16693 16699
= 7973 1317
imp 16701 89
all 16702
imp 16703 89
+ 1205 142
= 16705 627
* 897 1
+ 16707 303
= 16708 627
imp 16709 219
imp 16706 16710
imp 16704 16711
all 16712
= 8026 2650
imp 16714 89
all 16715
imp 16716 89
+ 1318 303
= 16718 798
* 1317 1
+ 16720 17
= 16721 798
imp 16722 219
imp 16719 16723
imp 16717 16724
all 16725
all 16726
= 670 2541
imp 16728 89
all 16729
imp 16730 89
+ 2651 127
= 16732 831
* 2650 1
+ 16734 17
= 16735 831
imp 16736 219
imp 16733 16737
imp 16731 16738
all 16739
all 16740
all 16741
all 7994
spec 689 303 2443
spec 16743 142 16744
spec 16742 17 16745
spec 16727 127 16746
spec 16713 1 16747
spec 16700 5 16748
mp 16689 16749 2443
mp 681 16750 2443
mp 678 16751 2443
mp 123 16685 16752
= 7973 897
imp 16754 89
all 16755
imp 16756 89
= 16676 620
= 16679 620
imp 16759 388
imp 16758 16760
imp 16757 16761
= 8026 1317
imp 16763 89
all 16764
imp 16765 89
+ 1205 303
= 16767 627
+ 16707 142
= 16769 627
imp 16770 219
imp 16768 16771
imp 16766 16772
all 16773
= 8039 2650
imp 16775 89
all 16776
imp 16777 89
+ 1318 620
= 16779 798
imp 16780 16723
imp 16778 16781
all 16782
all 16783
spec 16742 127 16745
spec 16784 17 16785
spec 16774 5 16786
spec 16762 1 16787
mp 675 16788 2443
mp 678 16789 2443
mp 681 16790 2443
mp 219 16753 16791
subst 1643 5 1 16792 3800
subst 262 1 5 16793 3968
refl 16670
law 16795
subst 16681 5 1 16794 16796
= 1 16694
refl 680
law 16799
subst 16798 680 303 2443 16800
subst 3610 680 16670 16797 16801
subst 16677 303 16670 16802 2443
mp 16671 16675 16803
mp 4326 2443 16804
intro 16805
gen 16806
mp 16669 2443 16807
intro 16808
dne 16809
mp 37 2443 16810
intro 16811
gen 16812
mp 698 2443 16813
intro 16814
dne 16815
intro 16816
mp 706 2443 2443
intro 16818
intro 16819
mp 708 2443 16820
intro 16821
dne 16822
mp 706 16817 16823
intro 16824
mp 411 2443 2443
intro 16826
intro 16827
mp 708 2443 16828
intro 16829
dne 16830
mp 411 16825 16831
intro 16832
mp 709 16833 2443
intro 16834
mp 699 2443 2443
intro 16836
intro 16837
mp 701 2443 16838
intro 16839
dne 16840
mp 699 16835 16841
intro 16842
intro 10153
intro 16844
mp 701 2443 16845
intro 16846
dne 16847
mp 694 16843 16848
intro 16849
mp 702 16850 2443
intro 16851
intro 16852
gen 16853
gen 16854
gen 16855
gen 16856
mp 715 16667 16857
intro 16858
s 16676
+ 16860 1
= 16861 16676
imp 16862 89
all 16863
imp 16864 89
spec 196 677 2443
+ 16694 1
= 16867 16676
imp 16868 89
all 16869
imp 16870 89
= 16861 16694
imp 16872 89
all 16873
imp 16874 89
+ 13871 303
s 16876
+ 16877 1
* 897 17
+ 16879 142
= 16878 16880
imp 16881 89
all 16882
imp 16883 89
+ 16880 1
= 16885 5
imp 16886 89
all 16887
imp 16888 89
= 16878 5
imp 16890 89
all 16891
imp 16892 89
imp 16889 16893
imp 16884 16894
* 1317 142
+ 16896 620
s 16897
+ 16898 1
= 16899 17
imp 16900 89
all 16901
imp 16902 89
= 16899 5
imp 16904 89
all 16905
imp 16906 89
imp 123 16907
imp 16903 16908
all 16909
s 677
spec 140 16911 2443
spec 16910 680 16912
spec 16895 677 16913
+ 13515 671
+ 16915 1
= 16916 16694
imp 16917 89
all 16918
imp 16919 89
= 16861 16915
imp 16921 89
all 16922
imp 16923 89
+ 13871 897
= 16878 16925
imp 16926 89
all 16927
imp 16928 89
+ 16925 1
= 16930 5
imp 16931 89
all 16932
imp 16933 89
imp 16934 16893
imp 16929 16935
+ 676 669
spec 16910 16937 16912
spec 16936 680 16938
+ 13515 669
+ 16940 1
= 16941 16915
imp 16942 89
all 16943
imp 16944 89
= 16861 16940
imp 16946 89
all 16947
imp 16948 89
+ 13871 671
= 16878 16950
imp 16951 89
all 16952
imp 16953 89
+ 16950 1
= 16955 5
imp 16956 89
all 16957
imp 16958 89
imp 16959 16893
imp 16954 16960
+ 676 407
spec 16910 16962 16912
spec 16961 16937 16963
= 16911 16962
= 16860 1
imp 16966 16893
spec 125 16911 2443
spec 16967 16962 16968
= 1 16940
addS 676 127
law 16971
refl 16962
law 16973
subst 16970 16962 16911 16972 16974
mp 16965 16969 16975
mp 16949 16964 16976
+ 13515 1
= 16978 13515
imp 16979 89
all 16980
imp 16981 89
+ 13871 1
= 16983 13871
imp 16984 89
all 16985
imp 16986 89
+ 13871 5
= 16955 16988
imp 16989 89
all 16990
imp 16991 89
imp 8131 16992
imp 16987 16993
+ 16896 1
= 16995 16896
imp 16996 89
all 16997
imp 16998 89
+ 16896 17
+ 17000 1
+ 16896 5
= 17001 17002
imp 17003 89
all 17004
imp 17005 89
imp 123 17006
imp 16999 17007
all 17008
+ 14962 1
= 17010 127
imp 17011 89
all 17012
imp 17013 89
+ 14962 17
+ 17015 1
= 17016 150
imp 17017 89
all 17018
imp 17019 89
imp 123 17020
imp 17014 17021
all 17022
all 17023
spec 159 676 2443
spec 17024 676 17025
spec 17009 407 17026
spec 16994 669 17027
spec 107 676 2443
mp 16982 17028 17029
mp 675 17030 2443
mp 16945 16977 17031
mp 16924 16939 17032
+ 1052 1
= 17034 16694
imp 17035 89
all 17036
imp 17037 89
= 16916 1052
imp 17039 89
all 17040
imp 17041 89
= 16930 16879
imp 17043 89
all 17044
imp 17045 89
+ 16879 1
= 17047 5
imp 17048 89
all 17049
imp 17050 89
imp 17051 16934
imp 17046 17052
+ 16896 1317
+ 17054 1
= 17055 17
imp 17056 89
all 17057
imp 17058 89
= 17055 5
imp 17060 89
all 17061
imp 17062 89
imp 123 17063
imp 17059 17064
all 17065
spec 140 16937 2443
spec 17066 679 17067
spec 17053 680 17068
* 671 183
+ 17070 1
= 17071 1052
imp 17072 89
all 17073
imp 17074 89
= 16916 17070
imp 17076 89
all 17077
imp 17078 89
* 897 407
= 16930 17080
imp 17081 89
all 17082
imp 17083 89
+ 17080 1
= 17085 5
imp 17086 89
all 17087
imp 17088 89
imp 17089 16934
imp 17084 17090
* 669 6
spec 17066 17092 17067
spec 17091 679 17093
= 16937 17092
= 16915 1
imp 17096 16934
spec 125 16937 2443
spec 17097 17092 17098
= 1 17070
mulS 669 5
law 17101
refl 17092
law 17103
subst 17100 17092 16937 17102 17104
mp 17095 17099 17105
mp 17079 17094 17106
= 17085 1205
imp 17108 89
all 17109
imp 17110 89
imp 7193 17111
imp 13870 17112
= 8039 1317
imp 17114 89
all 17115
imp 17116 89
* 1317 17
+ 17118 1
= 17119 1318
imp 17120 89
all 17121
imp 17122 89
imp 123 17123
imp 17117 17124
all 17125
= 14862 127
imp 17127 89
all 17128
imp 17129 89
* 2650 17
+ 17131 1
= 17132 163
imp 17133 89
all 17134
imp 17135 89
imp 123 17136
imp 17130 17137
all 17138
all 17139
spec 172 669 2443
spec 17140 669 17141
spec 17126 6 17142
spec 17113 1 17143
mp 13866 17144 13904
mp 201 17145 2443
mp 17075 17107 17146
mp 17042 17069 17147
= 680 680
spec 17036 17 2443
mp 17149 17150 16800
intro 17151
mp 17038 17148 17152
mp 16920 17033 17153
mp 16875 16914 17154
= 680 677
= 16694 1
imp 17157 16889
spec 125 680 2443
spec 17158 677 17159
= 1 16676
refl 677
law 17162
subst 17161 677 303 2443 17163
subst 17157 303 677 17164 2443
mp 17156 17160 17165
mp 16871 17155 17166
mp 16865 16866 17167
intro 17168
imp 219 89
spec 667 1 2443
spec 666 5 17171
mp 17170 17172 2443
mp 201 17169 17173
intro 17174
dne 17175
intro 17176
intro 17177
intro 17178
gen 17179
gen 17180
gen 17181
gen 17182
gen 17183
gen 17184
mp 690 16859 17185
intro 17186
imp 262 89
spec 225 1 2443
spec 224 5 17189
mp 219 17190 9862
imp 1906 136
spec 125 5 2443
spec 17192 1 17193
subst 262 1 5 2443 3968
mp 119 17194 17195
mp 123 2443 17196
intro 17197
mp 17188 17191 17198
intro 17199
gen 17200
gen 17201
mp 668 17187 17202
intro 17203
+ 5 294
= 17205 142
spec 3822 294 2443
* 5 536
+ 17 17208
= 17209 1
spec 7667 294 7668
subst 17210 295 142 16642 17211
mp 17206 17207 17212
intro 17213
mp 3824 2443 17214
intro 17215
gen 17216
mp 298 16637 17217
intro 17218
dne 17219
intro 17220
gen 17221
gen 17222
gen 17223
gen 17224
mp 665 17204 17225
intro 17226
s 8018
* 17228 1
* 15927 17
s 17230
= 17229 17231
imp 17232 89
all 17233
imp 17234 89
imp 1859 17235
all 17236
imp 17237 89
all 17238
imp 219 476
imp 353 17240
all 17241
* 6 620
s 17243
* 17244 1
* 14563 17
s 17246
= 17245 17247
imp 17248 89
all 17249
imp 17250 89
imp 531 17251
all 17252
imp 17253 89
all 17254
imp 17255 89
imp 17242 17256
imp 468 17257
spec 550 17 2443
spec 17258 5 17259
mp 601 17260 2443
mp 608 17261 2443
+ 15932 127
= 5 17263
imp 17264 89
all 17265
imp 17266 89
imp 17267 89
imp 16500 17268
imp 17269 89
imp 807 15583
imp 791 17271
all 17272
all 17273
imp 17274 89
imp 17270 17275
imp 17276 89
imp 17277 89
all 17278
imp 17279 89
s 16639
* 535 303
+ 17282 17
* 17281 17283
+ 303 17284
= 17285 570
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
imp 568 17290
imp 17291 89
* 15954 127
s 17293
* 15953 627
+ 17295 142
* 17294 17296
+ 627 17297
= 17298 629
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
imp 626 17303
imp 17304 89
imp 636 17305
imp 619 17306
all 17307
all 17308
imp 17309 89
imp 17292 17310
imp 17311 89
s 426
* 288 142
+ 17314 5
* 17313 17315
+ 142 17316
spec 17278 17317 2443
= 25 535
imp 17319 89
all 17320
imp 17321 89
imp 136 14790
spec 190 5 2443
spec 17323 288 17324
= 143 535
imp 17326 89
all 17327
imp 17328 89
imp 9713 136
imp 7929 17330
imp 123 743
imp 1350 17332
all 17333
spec 140 5 2443
spec 17334 127 17335
spec 17331 288 17336
mp 7082 17337 2443
+ 14466 1
= 17339 535
imp 17340 89
all 17341
imp 17342 89
= 143 14466
imp 17344 89
all 17345
imp 17346 89
* 51 303
= 1365 17348
imp 17349 89
all 17350
imp 17351 89
+ 17348 1
= 17353 5
imp 17354 89
all 17355
imp 17356 89
imp 17357 9713
imp 17352 17358
imp 123 7937
imp 10532 17360
all 17361
spec 140 127 2443
spec 17362 13998 17363
spec 17359 288 17364
= 127 13998
spec 9734 13998 9735
= 1 14466
spec 56 127 2443
refl 13998
law 17370
subst 17368 13998 127 17369 17371
mp 17366 17367 17372
mp 17347 17365 17373
= 143 142
imp 17375 89
all 17376
imp 17377 89
= 17353 676
imp 17379 89
all 17380
imp 17381 89
imp 9713 17382
imp 7881 17383
= 340 671
imp 17385 89
all 17386
imp 17387 89
+ 13601 1
= 17389 1052
imp 17390 89
all 17391
imp 17392 89
imp 123 17393
imp 17388 17394
all 17395
= 17389 163
imp 17397 89
all 17398
imp 17399 89
imp 123 17400
imp 601 17401
all 17402
all 17403
spec 172 51 2443
spec 17404 183 17405
spec 17396 127 17406
spec 17384 127 17407
spec 344 17 2443
mp 7877 17408 17409
spec 107 127 2443
mp 17378 17410 17411
mp 17343 17374 17412
mp 17329 17338 17413
mp 17322 17325 17414
mp 568 2443 17415
* 1 17315
+ 17417 142
* 17418 289
+ 17419 5
= 17317 17420
spec 17287 17418 2443
s 578
* 17423 17283
+ 303 17424
* 1 17283
+ 17426 303
* 17427 536
+ 17428 17
= 17425 17429
s 16501
* 15926 620
+ 17432 5
* 17431 17433
+ 620 17434
* 1 17433
+ 17436 620
* 17437 15927
+ 17438 5
= 17435 17439
all 17440
s 16524
* 15953 17
+ 17443 5
* 17442 17444
+ 17 17445
* 1 17444
+ 17447 17
* 17448 15954
+ 17449 5
= 17446 17450
all 17451
all 17452
spec 563 288 2443
spec 17453 142 17454
spec 17441 5 17455
spec 17430 1 17456
mp 17421 17422 17457
intro 17458
mp 17289 17416 17459
intro 17460
mp 17292 2443 17461
= 16579 17297
imp 17463 89
all 17464
imp 17465 89
* 15124 1
= 17467 5
imp 17468 89
all 17469
imp 17470 89
+ 798 5
= 17472 15161
imp 17473 89
all 17474
imp 17475 89
imp 17476 89
imp 15160 17477
imp 17478 89
imp 17471 17479
imp 15168 17480
+ 17432 127
* 17231 17482
= 184 15170
imp 17484 89
all 17485
imp 17486 89
+ 15175 17
= 831 17488
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
imp 17487 17493
imp 17494 89
* 15170 1
= 17496 5
imp 17497 89
all 17498
imp 17499 89
+ 831 5
= 17501 17488
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
imp 17487 17506
imp 17507 89
imp 17500 17508
imp 17495 17509
all 17510
= 184 15704
imp 17512 89
all 17513
imp 17514 89
+ 15709 17
= 1270 17516
imp 17517 89
all 17518
imp 17519 89
imp 17520 89
imp 17515 17521
imp 17522 89
* 15704 1
= 17524 5
imp 17525 89
all 17526
imp 17527 89
+ 1270 5
= 17529 17516
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
imp 17515 17534
imp 17535 89
imp 17528 17536
imp 17523 17537
all 17538
all 17539
= 1532 570
imp 17541 89
all 17542
imp 17543 89
imp 17544 89
imp 568 17545
imp 17546 89
+ 1532 5
= 17548 570
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
imp 568 17553
imp 17554 89
imp 582 17555
imp 17547 17556
all 17557
all 17558
all 17559
spec 596 620 2443
spec 17560 303 17561
spec 17540 5 17562
spec 17511 1 17563
spec 17481 17483 17564
mp 636 17565 2443
= 16579 17294
imp 17567 89
all 17568
imp 17569 89
* 897 627
s 17571
* 17572 142
s 17573
= 17467 17574
imp 17575 89
all 17576
imp 17577 89
* 17574 5
= 17467 17579
imp 17580 89
all 17581
imp 17582 89
imp 17578 17583
= 17496 17
imp 17585 89
all 17586
imp 17587 89
= 17496 69
imp 17589 89
all 17590
imp 17591 89
imp 17588 17592
all 17593
spec 373 17228 2443
spec 17594 17231 17595
spec 17584 17482 17596
* 6 627
s 17598
* 17599 1
= 17600 17574
imp 17601 89
all 17602
imp 17603 89
imp 4345 17604
spec 17605 5 2443
mp 619 17606 2443
mp 17570 17597 17607
mp 17466 17566 17608
intro 17609
intro 17610
gen 17611
gen 17612
mp 17309 17462 17613
intro 17614
mp 17312 17318 17615
intro 17616
mp 17280 2443 17617
intro 17618
gen 17619
mp 17239 17262 17620
intro 17621
dne 17622
intro 17623
intro 17624
intro 17625
gen 17626
gen 17627
gen 17628
gen 17629
mp 660 17227 17630
intro 17631
mp 568 2443 2443
intro 17633
intro 17634
mp 576 2443 17635
intro 17636
dne 17637
mp 568 2443 17638
mp 574 2443 2443
intro 17640
intro 17641
mp 576 2443 17642
intro 17643
dne 17644
= 5132 17263
imp 17646 89
all 17647
imp 17648 89
= 16501 17
imp 17650 89
all 17651
+ 627 127
+ 15959 142
= 17653 17654
imp 17655 89
all 17656
imp 17657 89
* 8 15927
+ 17659 127
= 5132 17660
spec 17656 8 2443
* 18 15954
+ 17663 142
= 9148 17664
* 5 15927
+ 17666 127
refl 620
law 17668
subst 2109 620 17667 2443 17669
* 17 15954
+ 17671 142
+ 17672 1
= 17673 17664
* 15954 5
= 1 17675
refl 16501
law 17677
subst 17676 16501 17 2443 17678
subst 1680 17 16501 17679 3962
+ 17672 17675
= 17681 1
* 1 6779
* 5 6779
+ 304 127
+ 17684 17685
+ 5 17686
+ 8132 17687
+ 17683 17688
+ 1 17689
= 1 17664
= 17664 1
+ 17684 304
+ 5 17693
+ 8132 17694
+ 17683 17695
+ 1 17696
+ 17697 127
* 5 6841
* 17 6841
+ 17700 8735
+ 17 17701
+ 958 17702
+ 17699 17703
+ 5 17704
+ 17705 142
= 17706 1
+ 17696 127
+ 1 17708
+ 17704 142
+ 5 17710
= 17711 8
= 17710 1
+ 17695 127
+ 17683 17714
+ 17703 142
+ 17699 17716
+ 17699 1
= 17717 17718
= 17716 1
+ 17694 127
+ 8132 17721
+ 17702 142
+ 958 17723
+ 958 1
= 17724 17725
= 17723 1
+ 17693 127
+ 5 17728
+ 17701 142
+ 17 17730
= 17731 25
+ 17701 1
+ 8735 1
+ 17700 17734
= 17733 17735
* 620 627
* 127 17737
+ 17738 5
+ 17739 1
+ 17738 8
= 17740 17741
all 17742
spec 23 17684 2443
spec 17743 304 17744
spec 17736 127 17745
refl 17729
law 17747
subst 17732 17728 17686 17746 17748
+ 17702 1
+ 17 17733
= 17750 17751
+ 127 8
= 174 17753
all 17754
spec 23 5 2443
spec 17755 17693 17756
spec 17752 127 17757
subst 17727 17729 17687 17749 17758
refl 17722
law 17760
subst 17726 17721 17687 17759 17761
+ 17703 1
+ 958 17750
= 17763 17764
+ 8870 5
+ 17766 1
+ 8870 8
= 17767 17768
all 17769
spec 23 8132 2443
spec 17770 17694 17771
spec 17765 127 17772
subst 17720 17722 17688 17762 17773
refl 17715
law 17775
subst 17719 17714 17688 17774 17776
+ 17704 1
+ 17699 17763
= 17778 17779
* 17 17737
+ 17781 5
+ 17782 1
+ 17781 8
= 17783 17784
all 17785
spec 23 17683 2443
spec 17786 17695 17787
spec 17780 127 17788
subst 17713 17715 17689 17777 17789
refl 17709
law 17791
subst 17712 17708 17689 17790 17792
+ 17705 1
+ 5 17778
= 17794 17795
spec 23 1 2443
spec 22 17696 17797
spec 17796 127 17798
subst 17707 17709 17690 17793 17799
= 17664 8061
= 17663 1
+ 6779 303
+ 51 17803
* 13 17804
+ 6841 620
+ 51 17806
* 9564 17807
= 17808 1
+ 17683 8132
+ 1 17810
+ 17811 17694
+ 17699 958
+ 5 17813
+ 17814 17702
= 17815 1
+ 17810 17694
+ 1 17817
+ 17813 17702
+ 5 17819
= 17820 8
+ 17813 1
+ 17699 17725
= 17822 17823
spec 17786 8132 17787
spec 17824 17694 17825
refl 17818
law 17827
subst 17821 17817 17696 17826 17828
+ 17814 1
+ 5 17822
= 17830 17831
spec 22 17810 17797
spec 17832 17694 17833
subst 17816 17818 17697 17829 17834
* 1 17804
* 5 17804
+ 17836 17837
* 5 17807
* 17 17807
+ 17839 17840
= 17841 1
+ 17811 17837
+ 17814 17840
= 17844 17830
= 17840 1
* 5 51
* 5 17803
+ 17847 17848
* 17 17806
+ 6544 17850
= 17851 1
+ 5 17848
+ 17 17850
= 17854 25
+ 6841 1
* 17 17856
+ 17700 70
= 17857 17858
* 127 8
+ 163 362
= 17860 17861
all 17862
spec 74 5 2443
spec 17863 6779 17864
spec 17859 303 17865
refl 17853
law 17867
subst 17855 17848 17693 17866 17868
+ 1 17850
= 17851 17870
refl 17849
law 17872
subst 17871 17847 5 12592 17873
subst 17852 17853 17694 17869 17874
* 17 340
+ 6544 70
= 17876 17877
spec 17863 51 17864
spec 17878 17803 17879
subst 17846 17849 17694 17875 17880
refl 17843
law 17882
subst 17845 17837 17694 17881 17883
+ 1 17840
= 17841 17885
= 17839 1
* 1 17803
+ 52 17888
* 5 17806
+ 17847 17890
= 17891 1
+ 1 17888
+ 5 17890
= 17894 8
* 5 17856
+ 17699 59
= 17896 17897
spec 74 1 2443
spec 73 6779 17899
spec 17898 303 17900
refl 17893
law 17902
subst 17895 17888 17810 17901 17903
+ 1 17890
= 17891 17905
spec 53 1 2443
refl 17889
law 17908
subst 17906 52 1 17907 17909
subst 17892 17893 17811 17904 17910
* 5 340
+ 17847 59
= 17912 17913
spec 73 51 17899
spec 17914 17803 17915
subst 17887 17889 17811 17911 17916
refl 17838
law 17918
subst 17886 17836 17811 17917 17919
subst 17842 17843 17812 17884 17920
* 9564 1
+ 59 70
= 17922 17923
spec 80 1 2443
spec 79 5 17925
spec 17924 17804 17926
subst 17809 17838 17812 17921 17927
subst 17809 17812 17697 17835 17928
* 13 15927
* 9564 15954
= 17931 17922
= 15954 1
+ 17803 51
+ 17806 51
= 17935 1
+ 51 303
+ 6779 17937
+ 6841 340
+ 51 17856
= 17939 17940
+ 17737 8
+ 17737 1
+ 5 17943
= 17942 17944
all 17945
spec 34 6779 2443
spec 17946 51 17947
spec 17941 303 17948
+ 6779 12915
+ 620 51
+ 6841 17951
= 17952 17856
spec 9220 51 9221
refl 17950
law 17955
subst 17953 12915 17937 17954 17956
+ 17806 1
+ 6841 1524
= 17958 17959
+ 17737 5
+ 17961 1
= 17962 17942
all 17963
spec 23 6779 2443
spec 17964 303 17965
spec 17960 51 17966
subst 17936 17950 17938 17957 17967
subst 17936 17938 17804 17949 17968
s 17803
= 1 17935
+ 17803 0
s 17972
+ 17806 0
s 17974
= 17975 208
add0 17803
law 17977
refl 17973
law 17979
subst 17976 17972 17803 17978 17980
addS 17803 0
law 17982
subst 17936 17973 17970 17981 17983
refl 17934
law 17985
subst 17971 17934 17970 17984 17986
= 15954 208
= 15953 1
* 12901 303
* 17937 620
= 17991 1
+ 303 6779
spec 9220 6779 9221
+ 17348 6779
* 51 620
+ 17996 6841
+ 1 6841
= 17997 17998
spec 56 303 2443
refl 17995
law 18001
subst 17999 17348 303 18000 18002
* 17937 1
+ 55 1304
= 18004 18005
+ 51 5
* 18007 1
+ 55 59
= 18008 18009
all 18010
spec 80 51 2443
spec 18011 142 18012
spec 18006 303 18013
subst 17992 17995 17993 18003 18014
subst 17992 17993 17803 17994 18015
= 15953 3737
= 671 1
= 1 12915
= 12915 1
+ 142 0
s 18021
= 12504 208
add0 142
law 18024
refl 18022
law 18026
subst 18023 18021 142 18025 18027
addS 142 0
law 18029
subst 18020 18022 669 18028 18030
refl 12913
law 18032
subst 18019 12913 669 18031 18033
subst 18018 12913 12901 12918 18034
refl 15926
law 18036
subst 18017 669 12901 18035 18037
subst 17989 17990 17803 18016 18038
refl 15927
law 18040
subst 17988 15926 17803 18039 18041
subst 17933 17970 17934 17987 18042
subst 17933 17934 17804 17969 18043
refl 17930
law 18045
subst 17932 15927 17804 18044 18046
= 17663 15959
refl 17659
law 18049
subst 18048 8 13 9590 18050
subst 17802 17930 17805 18047 18051
subst 17802 17805 17697 17929 18052
refl 17660
law 18054
subst 17801 17659 17697 18053 18055
subst 17692 17698 17690 17800 18056
subst 17691 17660 17690 18057 18055
+ 17687 17811
+ 8735 142
+ 17700 18060
+ 17 18061
+ 18062 17814
= 18063 1
+ 8132 17686
+ 17683 18065
+ 1 18066
+ 5 18067
+ 958 18061
+ 17699 18069
+ 5 18070
+ 17 18071
= 18072 1
+ 5 18066
+ 1 18074
+ 17 18070
+ 5 18076
= 18077 8
= 18076 1
+ 5 18065
+ 17683 18080
+ 17 18069
+ 17699 18082
= 18083 17718
+ 17 17725
+ 958 25
= 18085 18086
+ 5 128
= 17753 18088
all 18089
spec 34 5 2443
spec 18090 8132 18091
spec 18087 17686 18092
refl 18081
law 18094
subst 18084 18080 17688 18093 18095
+ 17 17718
+ 17699 25
= 18097 18098
spec 18090 17683 18091
spec 18099 18065 18100
subst 18079 18081 17689 18096 18101
refl 18075
law 18103
subst 18078 18074 17689 18102 18104
spec 18090 1 18091
spec 32 18066 18106
subst 18073 18075 17690 18105 18107
+ 17686 17811
+ 5 18109
+ 18061 17814
+ 17 18111
= 18112 25
= 18111 1
+ 8132 17685
+ 17683 18115
+ 1 18116
+ 17684 18117
+ 958 18060
+ 17699 18119
+ 5 18120
+ 17700 18121
= 18122 1
+ 17684 18116
+ 1 18124
+ 17700 18120
+ 5 18126
= 18127 8
= 18126 1
+ 17684 18115
+ 17683 18130
+ 17700 18119
+ 17699 18132
= 18133 17718
+ 17700 17725
+ 17700 1
+ 958 18136
= 18135 18137
+ 17738 1
+ 5 18139
= 17741 18140
all 18141
spec 34 17684 2443
spec 18142 8132 18143
spec 18138 17685 18144
refl 18131
law 18146
subst 18134 18130 18065 18145 18147
+ 17700 17718
+ 17699 18136
= 18149 18150
spec 18142 17683 18143
spec 18151 18115 18152
subst 18129 18131 18066 18148 18153
refl 18125
law 18155
subst 18128 18124 18066 18154 18156
+ 17700 8
+ 5 18136
= 18158 18159
spec 18142 1 18143
spec 18160 18116 18161
subst 18123 18125 18067 18157 18162
+ 17685 17811
+ 17684 18164
+ 18060 17814
+ 17700 18166
= 18167 18136
= 18166 1
+ 8132 127
+ 17683 18170
+ 1 18171
+ 304 18172
+ 958 142
+ 17699 18174
+ 5 18175
+ 8735 18176
= 18177 1
+ 304 18171
+ 1 18179
+ 8735 18175
+ 5 18181
= 18182 8
= 18181 1
+ 304 18170
+ 17683 18185
+ 8735 18174
+ 17699 18187
= 18188 17718
+ 8735 17725
+ 958 17734
= 18190 18191
+ 8798 8
+ 8798 1
+ 5 18194
= 18193 18195
all 18196
spec 34 304 2443
spec 18197 8132 18198
spec 18192 127 18199
refl 18186
law 18201
subst 18189 18185 18115 18200 18202
+ 8735 17718
+ 17699 17734
= 18204 18205
spec 18197 17683 18198
spec 18206 18170 18207
subst 18184 18186 18116 18203 18208
refl 18180
law 18210
subst 18183 18179 18116 18209 18211
+ 8735 8
+ 5 17734
= 18213 18214
spec 18197 1 18198
spec 18215 18171 18216
subst 18178 18180 18117 18212 18217
+ 127 17811
+ 304 18219
+ 142 17814
+ 8735 18221
= 18222 17734
= 18221 1
+ 127 17810
+ 1 18225
+ 142 17813
+ 5 18227
= 18228 8
= 18227 1
+ 127 8132
+ 17683 18231
+ 142 958
+ 17699 18233
= 18234 17718
spec 8743 8132 8744
refl 18232
law 18237
subst 18235 18231 18170 18236 18238
+ 142 17718
+ 17699 143
= 18240 18241
+ 303 8
+ 5 1365
= 18243 18244
all 18245
spec 34 127 2443
spec 18246 17683 18247
spec 18242 8132 18248
subst 18230 18232 18171 18239 18249
refl 18226
law 18251
subst 18229 18225 18171 18250 18252
spec 18246 1 18247
spec 12908 17810 18254
subst 18224 18226 18172 18253 18255
refl 18220
law 18257
subst 18223 18219 18172 18256 18258
+ 18060 1
+ 8735 143
= 18260 18261
+ 8798 5
+ 18263 1
= 18264 18193
all 18265
spec 23 304 2443
spec 18266 127 18267
spec 18262 17811 18268
subst 18169 18220 18173 18259 18269
subst 18169 18173 18117 18218 18270
refl 18165
law 18272
subst 18168 18164 18117 18271 18273
+ 18061 1
+ 17700 18260
= 18275 18276
spec 17743 17685 17744
spec 18277 17811 18278
subst 18114 18165 18118 18274 18279
subst 18114 18118 18067 18163 18280
refl 18110
law 18282
subst 18113 18109 18067 18281 18283
+ 18062 1
+ 17 18275
= 18285 18286
spec 17755 17686 17756
spec 18287 17811 18288
subst 18064 18110 18068 18284 18289
subst 18064 18068 17690 18108 18290
+ 17687 16501
+ 18062 17675
= 18293 18285
= 17675 1
* 17804 1
* 17807 5
= 18297 1
* 17803 1
+ 55 18299
* 17806 5
+ 269 18301
= 18302 1
+ 1 18299
+ 5 18301
= 18305 8
= 18301 1
+ 12048 1304
* 6841 5
+ 18309 4365
= 18310 1
+ 17683 1304
+ 17699 4365
= 18313 17718
= 1575 3737
spec 66 303 2443
spec 18315 1 18316
refl 18312
law 18318
subst 18314 1304 8132 18317 18319
= 18310 9882
= 18309 1
* 142 8132
* 303 958
= 18324 1
* 6008 303
* 304 1
* 5 1304
= 18327 18328
spec 85 142 5976
spec 18329 303 18330
* 1449 303
* 1765 620
= 18333 3737
spec 12018 1 12019
refl 18332
law 18336
subst 18334 1449 6008 18335 18337
= 1 18333
spec 14119 1 14120
spec 6035 303 18340
subst 18339 18332 18323 18341 18337
subst 18325 18332 18326 18338 18342
subst 18325 18326 17683 18331 18343
* 303 4365
= 18345 1304
refl 12049
law 18347
subst 18346 1304 8132 18317 18348
* 6841 1
* 303 1575
= 18350 18351
spec 14119 303 14120
spec 18352 1 18353
subst 18322 12049 18323 18349 18354
subst 18322 18323 17683 18344 18355
refl 18308
law 18357
subst 18321 12048 17683 18356 18358
subst 18311 18312 17810 18320 18359
* 17806 1
+ 18350 1575
= 18361 18362
* 17961 1
* 17737 1
+ 18365 59
= 18364 18366
all 18367
spec 80 6779 2443
spec 18368 303 18369
spec 18363 1 18370
subst 18307 18308 17810 18360 18371
refl 18304
law 18373
subst 18306 18299 17810 18372 18374
+ 1 18301
= 18302 18376
spec 56 1 2443
refl 18300
law 18379
subst 18377 55 1 18378 18380
subst 18303 18304 17811 18375 18381
* 17807 1
+ 55 18361
= 18383 18384
spec 18011 17803 18012
spec 18385 1 18386
subst 18298 18300 17811 18382 18387
= 17675 64
subst 18389 15927 17804 18044 17678
subst 18295 18296 17811 18388 18390
refl 18292
law 18392
subst 18294 16501 17811 18391 18393
+ 1 17675
= 17681 18395
= 17672 1
= 17672 8061
= 17671 1
= 17671 70
refl 17666
law 18401
subst 18400 15927 17804 18044 18402
subst 18399 17837 17694 17881 18403
refl 17667
law 18405
subst 18398 17666 17694 18404 18406
subst 18397 17721 17687 17759 18407
+ 17667 16501
refl 18409
law 18410
subst 18396 17667 17687 18408 18411
subst 17682 18292 18059 18394 18412
subst 17682 18059 17690 18291 18413
subst 17682 17690 17660 18058 18414
subst 17674 16501 17 17680 18415
subst 17665 17667 620 17670 18416
mp 17661 17662 18417
intro 18418
mp 17658 2443 18419
intro 18420
gen 18421
mp 17652 2443 18422
intro 18423
dne 18424
mp 17649 2443 18425
intro 18426
gen 18427
mp 573 17645 18428
intro 18429
dne 18430
mp 587 17639 18431
intro 18432
intro 18433
intro 18434
gen 18435
gen 18436
gen 18437
gen 18438
gen 18439
mp 597 17632 18440
intro 18441
* 774 1892
+ 127 18443
= 18444 1
* 127 127
* 17 18446
* 1 18447
+ 17 2019
+ 5 18449
+ 18448 18450
+ 5965 18451
+ 5956 18452
+ 64 18453
* 5 1892
+ 18455 127
* 18456 669
+ 18457 17
= 1 18458
= 18458 1
+ 18448 18449
+ 5965 18461
+ 5956 18462
+ 64 18463
+ 18464 5
* 5 2014
* 142 142
* 127 18467
* 5 18468
+ 127 5967
+ 18469 18470
+ 5968 18471
+ 18466 18472
+ 5972 18473
+ 18474 17
= 18475 1
+ 18463 5
+ 64 18477
+ 18473 17
+ 5972 18479
+ 5972 1
= 18480 18481
= 18479 1
+ 18462 5
+ 5956 18484
+ 18472 17
+ 18466 18486
+ 18466 1
= 18487 18488
= 18486 1
+ 18461 5
+ 5965 18491
+ 18471 17
+ 5968 18493
+ 5968 1
= 18494 18495
= 18493 1
+ 18449 5
+ 18448 18498
+ 18470 17
+ 18469 18500
+ 18469 1
= 18501 18502
= 18500 1
+ 5 2019
+ 17 18505
+ 127 25
+ 17 128
= 18507 18508
spec 12909 5 12910
spec 18509 2019 18510
+ 2019 5
+ 17 18512
+ 5967 17
+ 127 18514
= 18515 128
+ 5967 1
+ 1 5967
= 18517 18518
spec 15 2019 2443
spec 18519 5 18520
refl 18513
law 18522
subst 18516 18512 18505 18521 18523
+ 18470 1
+ 127 18517
= 18525 18526
spec 12925 2019 12926
spec 18527 5 18528
subst 18504 18513 18506 18524 18529
subst 18504 18506 18450 18511 18530
refl 18499
law 18532
subst 18503 18498 18450 18531 18533
+ 18471 1
+ 18469 18525
= 18535 18536
* 303 303
* 142 18538
* 17 18539
+ 18540 5
+ 18541 1
+ 18540 8
= 18542 18543
all 18544
spec 23 18448 2443
spec 18545 18449 18546
spec 18537 5 18547
subst 18497 18499 18451 18534 18548
refl 18492
law 18550
subst 18496 18491 18451 18549 18551
+ 18472 1
+ 5968 18535
= 18553 18554
* 17 6779
+ 18556 5
+ 18557 1
+ 18556 8
= 18558 18559
all 18560
spec 23 5965 2443
spec 18561 18461 18562
spec 18555 5 18563
subst 18490 18492 18452 18552 18564
refl 18485
law 18566
subst 18489 18484 18452 18565 18567
+ 18473 1
+ 18466 18553
= 18569 18570
* 17 905
+ 18572 5
+ 18573 1
+ 18572 8
= 18574 18575
all 18576
spec 23 5956 2443
spec 18577 18462 18578
spec 18571 5 18579
subst 18483 18485 18453 18568 18580
refl 18478
law 18582
subst 18482 18477 18453 18581 18583
+ 18474 1
+ 5972 18569
= 18585 18586
+ 18512 1
+ 2019 8
= 18588 18589
all 18590
spec 23 64 2443
spec 18591 18463 18592
spec 18587 5 18593
subst 18476 18478 18454 18584 18594
= 18458 42
= 18457 1
+ 5965 17
+ 64 18598
* 18599 12857
+ 5968 127
+ 5972 18601
* 18602 12901
= 18603 1
+ 64 5956
+ 18605 18462
+ 5972 18466
+ 18607 1
+ 5972 18488
= 18608 18609
spec 18591 5956 18592
spec 18610 18462 18611
* 64 12857
* 18598 12857
+ 18613 18614
* 5972 12901
* 18601 12901
+ 18616 18617
= 18618 1
+ 18605 18614
+ 18607 18617
= 18621 18608
= 18617 1
+ 5965 18448
+ 18624 18449
+ 5968 18469
+ 18626 1
+ 5968 18502
= 18627 18628
spec 18561 18448 18562
spec 18629 18449 18630
* 5965 12857
* 17 12857
+ 18632 18633
* 5968 12901
* 127 12901
+ 18635 18636
= 18637 1
+ 18624 18633
+ 18626 18636
= 18640 18627
= 18636 1
+ 6544 2019
* 127 51
+ 18644 5967
= 18645 18518
refl 18643
law 18647
subst 18646 6544 17 6545 18648
* 127 340
+ 18644 362
= 18650 18651
* 142 8
+ 1797 1449
= 18653 18654
all 18655
spec 74 17 2443
spec 18656 51 18657
spec 18652 127 18658
subst 18642 18643 18449 18649 18659
refl 18639
law 18661
subst 18641 18633 18449 18660 18662
+ 1 18636
= 18637 18664
= 18635 1
* 5965 51
* 5965 127
+ 18667 18668
* 5968 51
* 5968 142
+ 18670 18671
= 18672 1
+ 5965 18668
+ 5968 18671
= 18675 18495
= 18671 1
* 2019 127
* 1 18678
* 5967 142
* 5 18680
= 18681 59
spec 7033 127 7034
refl 18679
law 18684
subst 18682 18678 18447 18683 18685
* 5968 1
* 5 7031
= 18687 18688
spec 85 2019 5976
spec 18689 127 18690
subst 18677 18679 18448 18686 18691
refl 18674
law 18693
subst 18676 18668 18448 18692 18694
+ 1 18671
= 18672 18696
spec 53 5965 2443
refl 18669
law 18699
subst 18697 18667 5965 18698 18700
subst 18673 18674 18624 18695 18701
* 5968 340
+ 18670 18687
= 18703 18704
* 18556 8
* 18556 5
* 18556 1
+ 18707 18708
= 18706 18709
all 18710
spec 74 5965 2443
spec 18711 51 18712
spec 18705 127 18713
subst 18666 18669 18624 18702 18714
refl 18634
law 18716
subst 18665 18632 18624 18715 18717
subst 18638 18639 18625 18663 18718
* 18601 1
+ 18687 362
= 18720 18721
* 18557 1
+ 18708 59
= 18723 18724
all 18725
spec 80 5965 2443
spec 18726 17 18727
spec 18722 12857 18728
subst 18623 18634 18625 18719 18729
subst 18623 18625 18462 18631 18730
refl 18620
law 18732
subst 18622 18614 18462 18731 18733
+ 1 18617
= 18618 18735
= 18616 1
* 64 51
* 64 127
+ 18738 18739
* 5972 51
* 5972 142
+ 18741 18742
= 18743 1
+ 64 18739
+ 5972 18742
= 18746 18481
spec 5975 127 5977
refl 18745
law 18749
subst 18747 18739 5956 18748 18750
+ 1 18742
= 18743 18752
spec 53 64 2443
refl 18740
law 18755
subst 18753 18738 64 18754 18756
subst 18744 18745 18605 18751 18757
* 5972 340
+ 18741 5973
= 18759 18760
* 2019 8
* 2019 5
+ 18763 6999
= 18762 18764
all 18765
spec 74 64 2443
spec 18766 51 18767
spec 18761 127 18768
subst 18737 18740 18605 18758 18769
refl 18615
law 18771
subst 18736 18613 18605 18770 18772
subst 18619 18620 18606 18734 18773
* 18602 1
+ 5973 18720
= 18775 18776
* 18512 1
+ 6999 59
= 18778 18779
all 18780
spec 80 64 2443
spec 18781 18598 18782
spec 18777 12857 18783
subst 18604 18615 18606 18774 18784
subst 18604 18606 18464 18612 18785
* 18599 407
* 18602 669
= 18788 18775
= 669 1
spec 8743 51 8744
= 1 12913
= 12913 1
= 18022 208
refl 12881
law 18795
subst 18794 7555 127 7557 18796
addS 127 0
law 18798
subst 18793 12881 407 18797 18799
refl 12877
law 18801
subst 18792 12877 407 18800 18802
subst 18790 12877 12857 18791 18803
refl 18787
law 18805
subst 18789 407 12857 18804 18806
* 1 669
= 18457 18808
= 18456 1
+ 64 5965
+ 18811 17
+ 5972 5968
+ 18813 1
+ 5972 18495
= 18814 18815
spec 18591 5965 18592
spec 18816 17 18817
= 18456 9148
= 18455 1
* 1 18505
* 5 25
+ 5972 59
= 18822 18823
spec 73 5 17899
spec 18824 2019 18825
= 18455 59
= 1892 1
= 1892 42
refl 553
law 18830
subst 18829 457 2019 6011 18831
subst 18828 18512 18505 18521 18832
refl 556
law 18834
subst 18827 553 18505 18833 18835
subst 18820 18821 18811 18826 18836
refl 557
law 18838
subst 18819 556 18811 18837 18839
subst 18810 18812 18599 18818 18840
refl 558
law 18842
subst 18809 557 18599 18841 18843
subst 18597 18787 18600 18807 18844
subst 18597 18600 18464 18786 18845
refl 559
law 18847
subst 18596 558 18464 18846 18848
subst 18460 18465 18454 18595 18849
subst 18459 559 18454 18850 18848
+ 18448 18505
+ 5965 18852
+ 5956 18853
+ 64 18854
+ 17 18855
+ 17 5967
+ 18469 18857
+ 5968 18858
+ 18466 18859
+ 5972 18860
+ 127 18861
= 18862 1
+ 17 18854
+ 64 18864
+ 127 18860
+ 5972 18866
= 18867 18481
= 18866 1
+ 17 18853
+ 5956 18870
+ 127 18859
+ 18466 18872
= 18873 18488
= 18872 1
+ 17 18852
+ 5965 18876
+ 127 18858
+ 5968 18878
= 18879 18495
= 18878 1
+ 18448 18506
+ 127 18857
+ 18469 18883
= 18884 18502
refl 18882
law 18886
subst 18885 18506 18450 18511 18887
+ 127 18502
+ 18469 128
= 18889 18890
spec 12909 18448 12910
spec 18891 18505 18892
subst 18881 18882 18451 18888 18893
refl 18877
law 18895
subst 18880 18876 18451 18894 18896
+ 127 18495
+ 5968 128
= 18898 18899
spec 12909 5965 12910
spec 18900 18852 18901
subst 18875 18877 18452 18897 18902
refl 18871
law 18904
subst 18874 18870 18452 18903 18905
+ 127 18488
+ 18466 128
= 18907 18908
spec 12909 5956 12910
spec 18909 18853 18910
subst 18869 18871 18453 18906 18911
refl 18865
law 18913
subst 18868 18864 18453 18912 18914
+ 127 18481
+ 5972 128
= 18916 18917
spec 12909 64 12910
spec 18918 18854 18919
subst 18863 18865 18454 18915 18920
= 18444 128
= 18443 1
+ 1 1079
+ 51 18924
* 18925 18505
+ 5 6016
+ 51 18927
* 18928 18857
= 18929 1
+ 5956 18624
+ 64 18931
+ 18505 18932
+ 18466 18626
+ 5972 18934
+ 18857 18935
= 18936 1
+ 18448 2019
+ 5965 18938
+ 5956 18939
+ 64 18940
+ 5 18941
+ 18469 5967
+ 5968 18943
+ 18466 18944
+ 5972 18945
+ 17 18946
= 18947 1
+ 5 18940
+ 64 18949
+ 17 18945
+ 5972 18951
= 18952 18481
= 18951 1
+ 5 18939
+ 5956 18955
+ 17 18944
+ 18466 18957
= 18958 18488
= 18957 1
+ 5 18938
+ 5965 18961
+ 17 18943
+ 5968 18963
= 18964 18495
+ 17 18502
+ 18469 25
= 18966 18967
spec 18090 18448 18091
spec 18968 2019 18969
refl 18962
law 18971
subst 18965 18961 18852 18970 18972
+ 17 18495
+ 5968 25
= 18974 18975
spec 18090 5965 18091
spec 18976 18938 18977
subst 18960 18962 18853 18973 18978
refl 18956
law 18980
subst 18959 18955 18853 18979 18981
+ 17 18488
+ 18466 25
= 18983 18984
spec 18090 5956 18091
spec 18985 18939 18986
subst 18954 18956 18854 18982 18987
refl 18950
law 18989
subst 18953 18949 18854 18988 18990
+ 17 18481
+ 5972 25
= 18992 18993
spec 18090 64 18091
spec 18994 18940 18995
subst 18948 18950 18855 18991 18996
+ 2019 18932
+ 5 18998
+ 5967 18935
+ 17 19000
= 19001 25
= 19000 1
+ 2019 18931
+ 64 19004
+ 5967 18934
+ 5972 19006
= 19007 18481
= 19006 1
+ 2019 18624
+ 5956 19010
+ 5967 18626
+ 18466 19012
= 19013 18488
= 19012 1
+ 2019 18448
+ 5965 19016
+ 5967 18469
+ 5968 19018
= 19019 18495
spec 18519 18448 18520
refl 19017
law 19022
subst 19020 19016 18938 19021 19023
+ 5967 18495
+ 5968 18517
= 19025 19026
+ 6779 8
+ 6779 1
+ 5 19029
= 19028 19030
all 19031
spec 34 2019 2443
spec 19032 5965 19033
spec 19027 18448 19034
subst 19015 19017 18939 19024 19035
refl 19011
law 19037
subst 19014 19010 18939 19036 19038
+ 5967 18488
+ 18466 18517
= 19040 19041
spec 19032 5956 19033
spec 19042 18624 19043
subst 19009 19011 18940 19039 19044
refl 19005
law 19046
subst 19008 19004 18940 19045 19047
+ 5967 18481
+ 5972 18517
= 19049 19050
spec 19032 64 19033
spec 19051 18931 19052
subst 19003 19005 18941 19048 19053
refl 18999
law 19055
subst 19002 18998 18941 19054 19056
+ 18857 1
+ 17 18517
= 19058 19059
spec 17755 2019 17756
spec 19060 18932 19061
subst 18937 18999 18942 19057 19062
subst 18937 18942 18855 18997 19063
* 51 18505
* 18924 18505
+ 19065 19066
* 51 18857
* 18927 18857
+ 19068 19069
= 19070 1
+ 18505 19066
+ 18857 19069
= 19073 19058
= 19069 1
+ 5956 18448
+ 18811 19076
+ 18466 18469
+ 18813 19078
= 19079 1
+ 5965 19076
+ 64 19081
+ 5968 19078
+ 5972 19083
= 19084 18481
+ 5968 18488
+ 18466 18495
= 19086 19087
+ 18556 1
+ 5 19089
= 18559 19090
all 19091
spec 34 5965 2443
spec 19092 5956 19093
spec 19088 18448 19094
refl 19082
law 19096
subst 19085 19081 18931 19095 19097
spec 18816 19076 18817
subst 19080 19082 18932 19098 19099
* 1079 18505
+ 18821 19101
* 5 18857
* 6016 18857
+ 19103 19104
= 19105 1
+ 18811 19101
+ 18813 19104
= 19108 18814
= 19104 1
* 1079 5
* 1079 2019
+ 19111 19112
* 6016 17
* 6016 5967
+ 19114 19115
= 19116 1
+ 5956 19112
+ 18466 19115
= 19119 18488
= 19115 1
* 127 2019
* 1 19122
* 142 5967
* 5 19124
= 19125 59
= 19124 1
* 457 127
* 1891 142
= 19129 6008
refl 19128
law 19131
subst 19130 457 2019 6011 19132
= 1 19129
* 142 362
= 6980 19135
spec 6036 17 6037
spec 19136 127 19137
subst 19134 19128 19122 19138 19132
subst 19127 19128 18678 19133 19139
subst 19127 18678 18447 18683 19140
refl 19123
law 19142
subst 19126 19122 18447 19141 19143
spec 6019 2019 6020
subst 19121 19123 18448 19144 19145
refl 19118
law 19147
subst 19120 19112 18448 19146 19148
+ 1 19115
= 19116 19150
= 19114 1
* 5 161
= 19153 59
refl 4930
law 19155
subst 19154 163 5946 12030 19156
spec 6019 5 6020
subst 19152 4930 5956 19157 19158
refl 19113
law 19160
subst 19151 19111 5956 19159 19161
subst 19117 19118 19076 19149 19162
* 6016 25
+ 19114 6017
= 19164 19165
* 2009 8
* 2009 5
* 2009 1
+ 19168 19169
= 19167 19170
all 19171
spec 74 1079 2443
spec 19172 5 19173
spec 19166 2019 19174
subst 19110 19113 19076 19163 19175
refl 19107
law 19177
subst 19109 19101 19076 19176 19178
+ 1 19104
= 19105 19180
refl 19102
law 19182
subst 19181 18821 18811 18826 19183
subst 19106 19107 19077 19179 19184
* 18927 1
+ 59 6017
= 19186 19187
spec 79 1079 17925
spec 19188 18505 19189
subst 19075 19102 19077 19185 19190
subst 19075 19077 18932 19100 19191
refl 19072
law 19193
subst 19074 19066 18932 19192 19194
+ 1 19069
= 19070 19196
= 19068 1
* 51 2019
+ 269 19199
* 51 5967
+ 13601 19201
= 19202 1
+ 5 19199
+ 17 19201
= 19205 25
spec 56 2019 2443
refl 19204
law 19208
subst 19206 19199 2019 19207 19209
+ 1 19201
= 19202 19211
spec 56 5 2443
refl 19200
law 19214
subst 19212 269 5 19213 19215
subst 19203 19204 18505 19210 19216
* 51 25
+ 13601 55
= 19218 19219
* 51 8
+ 269 55
= 19221 19222
all 19223
spec 74 51 2443
spec 19224 5 19225
spec 19220 2019 19226
subst 19198 19200 18505 19217 19227
refl 19067
law 19229
subst 19197 19065 18505 19228 19230
subst 19071 19072 18933 19195 19231
* 18928 1
+ 55 19186
= 19233 19234
spec 18011 18924 18012
spec 19235 18505 19236
subst 18930 19067 18933 19232 19237
subst 18930 18933 18855 19064 19238
* 18925 553
* 18928 1892
= 19241 19233
refl 19240
law 19243
subst 19242 553 18505 18833 19244
* 1 1892
= 18443 19246
= 774 1
+ 18924 51
+ 18927 51
= 19250 1
+ 51 1079
+ 1 19252
+ 5 340
+ 51 8
= 19254 19255
spec 34 1 2443
spec 33 51 19257
spec 19256 1079 19258
+ 1079 51
+ 1 19260
+ 6016 51
+ 5 19262
= 19263 8
+ 6016 1
+ 1 6016
= 19265 19266
spec 15 1079 2443
spec 19267 51 19268
refl 19261
law 19270
subst 19264 19260 19252 19269 19271
+ 18927 1
+ 5 19265
= 19273 19274
spec 22 1079 17797
spec 19275 51 19276
subst 19251 19261 19253 19272 19277
subst 19251 19253 18925 19259 19278
s 18924
= 1 19250
+ 18924 0
s 19282
+ 18927 0
s 19284
= 19285 208
add0 18924
law 19287
refl 19283
law 19289
subst 19286 19282 18924 19288 19290
addS 18924 0
law 19292
subst 19251 19283 19280 19291 19293
refl 19249
law 19295
subst 19281 19249 19280 19294 19296
= 774 208
= 676 1
* 12857 1
* 12901 5
= 19301 1
+ 55 362
+ 269 1797
= 19304 1
+ 1 362
+ 5 1797
= 19307 8
refl 19306
law 19309
subst 19308 362 1079 6025 19310
+ 1 1797
= 19304 19312
refl 19303
law 19314
subst 19313 55 1 18378 19315
subst 19305 19306 18924 19311 19316
* 12901 1
+ 55 1449
= 19318 19319
spec 18011 127 18012
spec 19320 1 19321
subst 19302 19303 18924 19317 19322
= 676 64
refl 412
law 19325
subst 19324 407 12857 18804 19326
subst 19299 19300 18924 19323 19327
refl 552
law 19329
subst 19298 412 18924 19328 19330
subst 19248 19280 19249 19297 19331
subst 19248 19249 18925 19279 19332
refl 554
law 19334
subst 19247 552 18925 19333 19335
subst 18923 19240 18926 19245 19336
subst 18923 18926 18855 19239 19337
refl 555
law 19339
subst 18922 554 18855 19338 19340
subst 18445 18856 18454 18921 19341
subst 18445 18454 559 18851 19342
gen 19343
gen 19344
gen 19345
gen 19346
mp 564 18442 19347
intro 19348
imp 531 17235
all 19350
imp 19351 89
all 19352
imp 19353 89
imp 219 19354
all 19355
spec 19355 1 2443
spec 107 1 2443
mp 107 19357 19358
intro 19359
imp 411 17235
all 19361
imp 19362 89
all 19363
imp 19364 89
imp 487 19365
imp 19355 19366
all 19367
= 7 0
imp 19369 89
all 19370
imp 19371 89
imp 19372 542
all 19373
imp 19374 89
all 19375
imp 19376 89
imp 112 19377
ind 19355
s 7951
* 19380 1
* 289 0
s 19382
= 19381 19383
imp 19384 89
all 19385
imp 19386 89
imp 19372 19387
all 19388
spec 19375 0 2443
spec 196 1 2443
imp 112 201
imp 287 19392
spec 7196 0 7197
spec 19393 1 19394
mp 19372 19395 2443
mp 112 19396 8170
mp 195 19391 19397
intro 19398
dne 19399
intro 19400
gen 19401
mp 19389 19390 19402
intro 19403
intro 19404
mp 19378 19379 19405
spec 16460 5 16461
mp 117 19407 16463
mp 487 19408 2443
mp 219 2443 19409
* 15954 17
s 19411
= 17245 19412
imp 19413 89
all 19414
imp 19415 89
imp 7177 19416
all 19417
imp 19418 89
all 19419
imp 19420 89
* 492 5
= 19422 17431
imp 19423 89
all 19424
imp 19425 89
imp 19426 89
all 19427
* 622 5
= 19429 17442
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
all 19434
imp 19435 89
imp 1859 19436
imp 17378 19437
imp 15952 19438
imp 7234 19439
imp 7941 6867
imp 353 19441
all 19442
* 793 5
s 17467
= 19444 19445
imp 19446 89
all 19447
imp 19448 89
imp 19449 89
all 19450
imp 19451 89
imp 487 19452
imp 3824 19453
imp 19443 19454
imp 4023 19455
all 19456
imp 472 2108
imp 353 19458
all 19459
* 826 5
* 15244 1
s 19462
= 19461 19463
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
imp 487 19470
imp 483 19471
imp 19460 19472
imp 3545 19473
all 19474
all 19475
spec 508 127 2443
spec 19476 17 19477
spec 19457 17 19478
spec 19440 5 19479
mp 468 19480 2443
mp 479 19481 2443
spec 107 17 2443
mp 7066 19482 19483
mp 848 19484 2443
* 17572 17
s 19486
= 17600 19487
imp 19488 89
all 19489
imp 19490 89
imp 10137 19491
all 19492
imp 19493 89
all 19494
imp 19495 89
= 7 897
imp 19497 89
all 19498
imp 19499 89
* 16211 1
* 16242 17
s 19502
= 19501 19503
imp 19504 89
all 19505
imp 19506 89
imp 19500 19507
all 19508
imp 19509 89
all 19510
imp 19511 89
* 142 19487
+ 19513 17
* 17572 19514
s 19515
= 17600 19516
imp 19517 89
all 19518
imp 19519 89
imp 10137 19520
all 19521
* 17 17431
+ 19523 1
spec 19510 19524 2443
* 826 1
= 19526 5
imp 19527 89
all 19528
imp 19529 89
s 17675
* 17294 19531
* 127 19531
+ 19533 5
* 15954 19534
s 19535
= 1 19516
* 17572 1
s 19538
* 142 19539
+ 19540 1
* 17572 19541
s 19542
* 17574 19539
= 19543 19544
* 16242 1
s 19546
* 5 19547
+ 19548 1
* 16242 19549
s 19550
* 16242 5
s 19552
* 19553 19547
= 19551 19554
all 19555
spec 519 15954 2443
spec 19556 127 19557
spec 19545 5 19558
refl 19536
law 19560
subst 19537 19536 19532 19559 19561
imp 6439 89
* 17574 19487
= 17600 19564
imp 19565 89
all 19566
imp 19567 89
* 16242 303
s 19569
= 19526 19570
imp 19571 89
all 19572
imp 19573 89
* 19570 5
= 19526 19575
imp 19576 89
all 19577
imp 19578 89
imp 19574 19579
= 17524 17
imp 19581 89
all 19582
imp 19583 89
= 17524 69
imp 19585 89
all 19586
imp 19587 89
imp 19584 19588
all 19589
* 208 620
s 19591
spec 373 19592 2443
spec 19590 17294 19593
spec 19580 19531 19594
= 19501 19570
imp 19596 89
all 19597
imp 19598 89
imp 4345 19599
spec 19600 1 2443
spec 224 142 17189
spec 375 142 7178
mp 10137 19603 2443
mp 10485 19602 19604
mp 19563 19605 2443
mp 1900 19601 19606
mp 17604 19595 19607
mp 19568 2443 19608
intro 19609
* 16242 127
s 19611
* 19570 19612
= 19501 19613
imp 19614 89
all 19615
imp 19616 89
subst 262 1 142 2443 3968
* 897 798
s 19619
* 19620 1
= 19621 5
imp 19622 89
all 19623
imp 19624 89
* 19531 17294
= 1 19564
* 17574 1
* 1 17574
= 19628 19629
spec 66 17294 2443
spec 19630 19531 19631
refl 19532
law 19633
subst 19627 19532 19626 19632 19634
* 15214 1
= 19636 19487
imp 19637 89
all 19638
imp 19639 89
= 19621 19612
imp 19641 89
all 19642
imp 19643 89
* 19612 5
= 19621 19645
imp 19646 89
all 19647
imp 19648 89
imp 19644 19649
* 1317 831
s 19651
* 19652 1
= 19653 17
imp 19654 89
all 19655
imp 19656 89
= 19653 69
imp 19658 89
all 19659
imp 19660 89
imp 19657 19661
all 19662
spec 373 15185 2443
spec 19663 19531 19664
spec 19650 17294 19665
* 15185 17
= 19667 19531
spec 19638 17 2443
mp 19668 19669 2443
intro 19670
mp 19640 19666 19671
subst 19625 19626 19532 19635 19672
subst 19617 142 1 19618 19673
mp 19568 2443 19674
intro 19675
mp 19563 19610 19676
intro 19677
dne 19678
subst 19530 19532 19536 19562 19679
intro 19680
gen 19681
mp 19522 19525 19682
intro 19683
mp 19512 2443 19684
intro 19685
gen 19686
mp 19425 2443 19687
intro 19688
dne 19689
mp 19496 2443 19690
intro 19691
gen 19692
mp 19428 19485 19693
intro 19694
dne 19695
mp 19421 2443 19696
intro 19697
gen 19698
mp 19353 19410 19699
intro 19700
dne 19701
intro 19702
intro 19703
gen 19704
mp 19368 19406 19705
mp 19356 19360 19706
intro 19707
intro 19708
gen 19709
gen 19710
mp 551 19349 19711
intro 19712
s 163
* 17 19714
+ 19715 5
* 127 19716
s 19717
= 19718 1
* 17 17
* 5 19720
* 1 19721
+ 1400 5972
+ 19722 19723
+ 51 19724
s 457
* 19726 19714
= 1 19727
= 19727 1
+ 51 5972
+ 51 1400
* 19730 19731
+ 51 2019
+ 51 5946
* 19733 19734
= 19735 1
+ 19722 5972
+ 19731 19737
* 5 18447
+ 19739 2019
+ 19734 19740
= 19741 1
+ 1400 19737
+ 51 19743
+ 5946 19740
+ 51 19745
= 19746 340
+ 19739 1
+ 5946 19748
+ 5946 1
+ 19739 19750
= 19749 19751
+ 2014 8
+ 2014 1
+ 5 19754
= 19753 19755
all 19756
spec 34 1400 2443
spec 19757 19722 19758
spec 19752 5972 19759
refl 19744
law 19761
subst 19747 19743 19724 19760 19762
+ 19734 1
+ 51 19750
= 19764 19765
+ 18007 1
= 19767 19255
all 19768
spec 23 51 2443
spec 19769 1400 19770
spec 19766 19737 19771
subst 19742 19744 19725 19763 19772
* 51 19731
* 5972 19731
+ 19774 19775
* 51 19734
* 2019 19734
+ 19777 19778
= 19779 1
+ 19731 19775
+ 19734 19778
= 19782 19764
= 19778 1
+ 5972 19722
+ 2019 1
+ 1 2019
= 19786 19787
spec 15 5972 2443
spec 19788 19722 19789
* 5972 1400
+ 18741 19791
* 2019 51
* 2019 5946
+ 19793 19794
= 19795 1
+ 5972 19791
+ 2019 19794
= 19798 19786
= 19794 1
* 1 19720
* 5 19801
* 5 18446
* 17 19803
= 19804 1
* 64 19720
spec 5975 19720 5977
* 59 19720
* 69 18446
* 1 18446
= 19809 19810
refl 19808
law 19812
subst 19811 59 64 5985 19813
= 1 19809
spec 84 19720 5995
subst 19815 19808 19802 19816 19813
subst 19805 19808 19806 19814 19817
subst 19805 19806 19722 19807 19818
* 17 1400
* 5 19820
* 127 5946
* 17 19822
= 19823 70
= 19822 1
* 1400 17
spec 7008 17 7009
* 70 17
* 163 127
= 19829 1079
refl 19828
law 19831
subst 19830 70 1400 6631 19832
= 1 19829
spec 5992 17 7020
subst 19834 19828 19820 19835 19832
subst 19825 19828 19826 19833 19836
subst 19825 19826 19801 19827 19837
refl 19821
law 19839
subst 19824 19820 19801 19838 19840
spec 8874 1400 8875
subst 19800 19821 19802 19841 19842
subst 19800 19802 19722 19819 19843
refl 19797
law 19845
subst 19799 19791 19722 19844 19846
+ 1 19794
= 19795 19848
spec 53 5972 2443
refl 19792
law 19851
subst 19849 18741 5972 19850 19852
subst 19796 19797 19785 19847 19853
* 2019 340
+ 19793 6999
= 19855 19856
* 5967 8
+ 7000 7031
= 19858 19859
all 19860
spec 74 5972 2443
spec 19861 51 19862
spec 19857 1400 19863
subst 19784 19792 19785 19854 19864
subst 19784 19785 19737 19790 19865
refl 19781
law 19867
subst 19783 19775 19737 19866 19868
+ 1 19778
= 19779 19870
= 19777 1
* 51 51
* 51 1400
+ 19873 19874
* 51 5946
+ 19873 19876
= 19877 1
+ 51 19874
+ 51 19876
= 19880 340
spec 56 1400 2443
refl 19879
law 19883
subst 19881 19874 1400 19882 19884
+ 1 19876
= 19877 19886
spec 56 51 2443
refl 19875
law 19889
subst 19887 19873 51 19888 19890
subst 19878 19879 19731 19885 19891
* 51 340
+ 19873 55
= 19893 19894
spec 19224 51 19225
spec 19895 1400 19896
subst 19872 19875 19731 19892 19897
refl 19776
law 19899
subst 19871 19774 19731 19898 19900
subst 19780 19781 19738 19869 19901
* 19733 1
+ 55 6999
= 19903 19904
spec 18011 5972 18012
spec 19905 19731 19906
subst 19736 19776 19738 19902 19907
subst 19736 19738 19725 19773 19908
* 19730 510
* 19733 19714
= 19911 19903
= 19714 1
+ 1400 51
+ 1 5946
= 19750 19915
spec 15 1400 2443
spec 19916 51 19917
s 1400
+ 5946 51
= 1 19920
= 19920 1
+ 1400 0
s 19923
+ 5946 0
s 19925
= 19926 208
add0 1400
law 19928
refl 19924
law 19930
subst 19927 19923 1400 19929 19931
addS 1400 0
law 19933
subst 19922 19924 19919 19932 19934
refl 19914
law 19936
subst 19921 19914 19919 19935 19937
= 19714 208
refl 510
law 19940
subst 19939 70 1400 6631 19941
subst 19913 19919 19914 19938 19942
subst 19913 19914 19731 19918 19943
refl 19910
law 19945
subst 19912 510 19731 19944 19946
* 1 19714
= 19727 19948
= 19726 1
+ 5972 51
spec 19788 51 19789
s 5972
+ 2019 51
= 1 19954
= 19954 1
+ 5972 0
s 19957
+ 2019 0
s 19959
= 19960 208
add0 5972
law 19962
refl 19958
law 19964
subst 19961 19957 5972 19963 19965
addS 5972 0
law 19967
subst 19956 19958 19953 19966 19968
refl 19951
law 19970
subst 19955 19951 19953 19969 19971
= 19726 208
refl 515
law 19974
subst 19973 69 5972 6512 19975
subst 19950 19953 19951 19972 19976
subst 19950 19951 19730 19952 19977
refl 516
law 19979
subst 19949 515 19730 19978 19980
subst 19729 19910 19732 19947 19981
subst 19729 19732 19725 19909 19982
subst 19728 516 19725 19983 19980
+ 19724 51
+ 5946 2019
+ 19739 19986
+ 19987 51
= 19988 1
+ 51 19723
+ 19722 19990
+ 19739 340
+ 51 19748
= 19992 19993
* 17 18468
+ 19995 8
+ 19995 1
+ 5 19997
= 19996 19998
all 19999
spec 34 19722 2443
spec 20000 51 20001
spec 19994 19723 20002
+ 19723 51
+ 19722 20004
+ 19986 51
+ 19739 20006
= 20007 19748
= 20006 1
+ 1400 19730
+ 5946 340
= 20011 19765
spec 19757 51 19758
spec 20012 5972 20013
+ 1400 19951
+ 5946 19954
= 20016 19750
refl 20015
law 20018
subst 20017 19951 19730 19952 20019
+ 19986 1
+ 5946 19786
= 20021 20022
+ 2014 5
+ 20024 1
= 20025 19753
all 20026
spec 23 1400 2443
spec 20027 5972 20028
spec 20023 51 20029
subst 20009 20015 20010 20020 20030
subst 20009 20010 19990 20014 20031
refl 20005
law 20033
subst 20008 20004 19990 20032 20034
+ 19987 1
+ 19739 20021
= 20036 20037
+ 19995 5
+ 20039 1
= 20040 19996
all 20041
spec 23 19722 2443
spec 20042 19723 20043
spec 20038 51 20044
subst 19989 20005 19991 20035 20045
subst 19989 19991 19725 20003 20046
s 19724
= 1 19988
+ 19724 0
s 20050
+ 19987 0
s 20052
= 20053 208
add0 19724
law 20055
refl 20051
law 20057
subst 20054 20050 19724 20056 20058
addS 19724 0
law 20060
subst 19989 20051 20048 20059 20061
refl 19985
law 20063
subst 20049 19985 20048 20062 20064
= 19718 208
= 19717 1
* 1 5972
+ 20068 5
+ 1 20069
* 17 20070
+ 5962 17
+ 5 20072
* 127 20073
= 20074 1
* 17 20069
+ 70 20076
* 127 20072
+ 163 20078
= 20079 1
+ 1400 20076
+ 5946 20078
= 20082 19750
= 20078 1
* 17 20068
+ 20085 69
* 127 5962
+ 20087 457
= 20088 1
+ 19722 69
+ 19739 457
= 20091 19748
refl 20090
law 20093
subst 20092 69 5972 6512 20094
+ 1 457
= 20088 20096
= 20087 1
* 17 5972
* 1 20099
* 5 19122
= 20101 59
= 19122 1
* 5972 17
spec 8874 17 8875
* 69 17
= 19128 1079
refl 20106
law 20108
subst 20107 69 5972 6512 20109
= 1 19128
spec 8884 17 8885
subst 20111 20106 20099 20112 20109
subst 20103 20106 20104 20110 20113
subst 20103 20104 19721 20105 20114
refl 20100
law 20116
subst 20102 20099 19721 20115 20117
* 1400 5972
spec 7008 5972 7009
* 70 5972
* 163 2019
= 20122 5965
refl 20121
law 20124
subst 20123 70 1400 6631 20125
= 1 20122
spec 5992 5972 7020
subst 20127 20121 20085 20128 20125
subst 20098 20121 20119 20126 20129
subst 20098 20119 20100 20120 20130
subst 20098 20100 19722 20118 20131
refl 20086
law 20133
subst 20097 20085 19722 20132 20134
subst 20089 20090 19737 20095 20135
+ 5962 1
* 127 20137
+ 20087 362
= 20138 20139
spec 18656 20068 18657
spec 20140 5 20141
subst 20084 20086 19737 20136 20142
refl 20081
law 20144
subst 20083 20076 19737 20143 20145
+ 1 20078
= 20079 20147
refl 20077
law 20149
subst 20148 70 1400 6631 20150
subst 20080 20081 19743 20146 20151
spec 18656 1 18657
spec 17862 20069 20153
subst 20075 20077 19743 20152 20154
subst 20075 19743 19724 19760 20155
= 19717 362
= 19716 1
+ 20069 1
+ 20072 5
= 20160 1
+ 20068 13
+ 5962 8
+ 5 20137
= 20163 20164
* 17 5967
+ 20166 8
+ 20166 1
+ 5 20168
= 20167 20169
all 20170
spec 34 20068 2443
spec 20171 1 20172
spec 20165 5 20173
+ 20068 8
+ 5962 18
= 20176 20137
refl 20175
law 20178
subst 20177 8 13 9590 20179
+ 20072 1
+ 5962 25
= 20181 20182
+ 20166 5
+ 20184 1
= 20185 20167
all 20186
spec 23 20068 2443
spec 20187 5 20188
spec 20183 1 20189
subst 20161 20175 20162 20180 20190
subst 20161 20162 20070 20174 20191
= 19716 13
= 19715 1
* 5 19731
* 17 19734
= 20196 1
+ 5 20068
spec 7667 20068 7668
* 5 1400
+ 17847 20200
* 17 5946
+ 6544 20202
= 20203 1
+ 5 20200
+ 17 20202
= 20206 25
= 20202 1
* 64 17
spec 5975 17 5977
* 59 17
* 69 127
= 20212 1079
refl 20211
law 20214
subst 20213 59 64 5985 20215
= 1 20212
spec 84 17 5995
subst 20217 20211 20200 20218 20215
subst 20208 20211 20209 20216 20219
subst 20208 20209 20068 20210 20220
refl 20205
law 20222
subst 20207 20200 20068 20221 20223
+ 1 20202
= 20203 20225
refl 20201
law 20227
subst 20226 17847 5 12592 20228
subst 20204 20205 20198 20224 20229
spec 17878 1400 17879
subst 20197 20201 20198 20230 20231
subst 20197 20198 20069 20199 20232
= 19715 70
refl 511
law 20235
subst 20234 510 19731 19944 20236
subst 20194 20195 20069 20233 20237
refl 512
law 20239
subst 20193 511 20069 20238 20240
subst 20158 20159 20070 20192 20241
refl 513
law 20243
subst 20157 512 20070 20242 20244
subst 20067 20071 19724 20156 20245
refl 514
law 20247
subst 20066 513 19724 20246 20248
subst 19719 20048 19985 20065 20249
subst 19719 19985 19725 20047 20250
subst 19719 19725 516 19984 20251
gen 20252
gen 20253
gen 20254
mp 520 19713 20255
intro 20256
* 14563 5
* 15185 1
s 20259
= 20258 20260
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
all 20265
imp 20266 89
= 58 303
imp 20268 89
all 20269
spec 15951 208 2443
spec 344 1 2443
mp 344 20271 20272
spec 7185 127 7198
+ 208 5
= 20275 17
spec 529 5 2443
+ 6 17
= 20278 1
+ 51 13
+ 183 5
= 1 20281
= 20281 1
+ 12855 5
= 20284 1
+ 51 18
= 20286 340
refl 19255
law 20288
subst 20287 8 13 9590 20289
+ 12855 1
+ 51 25
= 20291 20292
spec 19769 5 19770
spec 20293 1 20294
subst 20285 19255 20280 20290 20295
= 20281 13
= 183 1
+ 5 51
spec 7667 51 7668
= 1 12875
= 12875 1
s 8659
= 12880 208
refl 20303
law 20305
subst 20304 8659 5 8661 20306
addS 5 0
law 20308
subst 20302 20303 6 20307 20309
refl 20299
law 20311
subst 20301 20299 6 20310 20312
subst 20298 20299 18007 20300 20313
refl 7
law 20315
subst 20297 6 18007 20314 20316
subst 20283 19767 20280 20296 20317
subst 20282 7 20280 20318 20316
+ 340 5
spec 19769 1 19770
spec 19768 5 20321
= 20278 42
= 6 1
+ 1 51
spec 15 1 2443
spec 14 51 20326
= 1 20299
= 20299 1
s 3749
= 20303 208
add0 1
law 20332
refl 20330
law 20334
subst 20331 3749 1 20333 20335
addS 1 0
law 20337
subst 20329 20330 208 20336 20338
refl 20325
law 20340
subst 20328 20325 208 20339 20341
subst 20324 20325 340 20327 20342
refl 20275
law 20344
subst 20323 208 340 20343 20345
subst 20279 20320 20280 20322 20346
subst 20279 20280 7 20319 20347
subst 20279 7 17 2443 20348
mp 20276 20277 20349
intro 20350
mp 531 20274 20351
mp 3814 20352 2443
mp 1859 20273 20353
* 16093 5
s 19636
= 20355 20356
imp 20357 89
all 20358
imp 20359 89
imp 20360 89
all 20361
imp 20362 89
* 14563 1
* 14562 14562
* 14562 20365
s 20366
= 20364 20367
imp 20368 89
all 20369
= 340 14562
imp 20371 89
all 20372
imp 20373 89
spec 455 488 2443
= 340 676
imp 20376 89
all 20377
imp 20378 89
imp 353 20379
imp 7881 20380
spec 360 183 2443
spec 20381 303 20382
mp 7877 20383 17409
mp 4023 20384 2443
mp 20374 20375 20385
* 671 798
s 20387
* 20388 5
s 19621
= 20389 20390
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
* 669 17
* 669 16092
* 20398 20399
+ 20400 5
* 16093 20401
= 20402 20356
imp 20403 89
all 20404
imp 20405 89
* 407 14562
* 7978 20407
+ 20408 1
spec 20395 20409 2443
* 14563 20409
* 15185 20408
s 20412
= 20411 20413
spec 20404 20408 2443
= 20402 1
* 14563 20408
+ 20417 20364
* 16093 20400
+ 20419 20355
= 20420 1
+ 20417 20367
* 16092 16092
* 16092 20423
s 20424
+ 20419 20425
= 20426 1
* 621 20408
s 20428
+ 20417 20429
* 15123 20400
s 20431
+ 20419 20432
= 20433 1
+ 14563 621
* 20435 20408
s 20436
+ 16093 15123
* 20438 20400
s 20439
* 1 20400
s 20441
= 20440 20442
= 1 15214
= 15214 1
+ 407 183
* 20446 620
s 20447
+ 669 407
* 20449 627
s 20450
= 20451 1
+ 14562 621
s 20453
= 1 20438
+ 16093 1
+ 16092 1
s 20457
= 20456 20458
spec 11 14562 2443
spec 20459 621 20460
refl 20435
law 20462
subst 20455 20435 20454 20461 20463
= 20451 208
* 20449 1
+ 679 412
= 20466 20467
+ 671 5
* 20469 1
+ 16678 59
= 20470 20471
all 20472
spec 80 407 2443
spec 20473 183 20474
spec 20468 620 20475
refl 20448
law 20477
subst 20465 20447 20453 20476 20478
subst 20452 20454 20435 20464 20479
s 3739
= 15214 20481
+ 407 17
s 20483
= 1 20449
addS 407 17
law 20486
refl 20446
law 20488
subst 20485 20446 20484 20487 20489
= 671 208
+ 669 127
= 1 20492
refl 20483
law 20494
subst 20493 20483 142 2443 20495
refl 669
law 20497
subst 20491 142 20483 20496 20498
subst 18018 20484 20446 20490 20499
refl 15185
law 20501
subst 20482 669 20446 20500 20502
subst 20445 20448 20435 20480 20503
subst 20444 15185 20435 20504 20502
refl 20437
law 20506
subst 20443 20435 15185 20505 20507
+ 20417 20428
s 20509
+ 20419 20431
s 20511
= 20512 208
= 1 20439
* 20438 1
* 16093 1
* 15123 1
+ 20516 20517
= 20515 20518
+ 20388 5
* 20520 1
* 20388 1
+ 20522 59
= 20521 20523
all 20524
spec 80 14563 2443
spec 20525 621 20526
spec 20519 20408 20527
refl 20436
law 20529
subst 20514 20436 20509 20528 20530
refl 20510
law 20532
subst 20513 20509 20436 20531 20533
addS 20417 20428
law 20535
subst 20434 20510 20437 20534 20536
subst 20434 20437 20413 20508 20537
+ 20419 208
= 20426 20539
= 1 20431
= 20431 1
* 183 7978
* 620 20407
* 20543 20544
* 627 20399
* 1 20546
= 20547 20424
* 407 20398
= 1 20549
= 20549 1
* 407 7963
* 407 17
* 669 20553
= 20554 679
refl 20552
law 20556
subst 20555 7963 620 2443 20557
+ 5962 5946
+ 5972 20559
+ 5 20560
= 1 20554
= 20554 1
+ 5 5972
* 12857 20564
* 12901 18449
= 20566 1
+ 20564 20559
+ 18449 1
+ 17 19786
= 20569 20570
spec 17755 5972 17756
spec 20571 20559 20572
* 51 20564
* 127 20564
+ 20574 20575
* 51 18449
* 142 18449
+ 20577 20578
= 20579 1
+ 20564 20575
+ 18449 20578
= 20582 20569
= 20578 1
+ 5946 5962
+ 1 2014
= 19754 20586
spec 15 5946 2443
spec 20587 5962 20588
* 127 5972
+ 163 20590
* 142 2019
+ 161 20592
= 20593 1
+ 5946 20590
+ 2014 20592
= 20596 19754
= 20592 1
* 5 457
* 17 1891
= 20600 70
refl 20599
law 20602
subst 20601 457 2019 6011 20603
* 5946 17
spec 6049 17 6050
* 163 17
* 161 127
= 20608 1079
refl 20607
law 20610
subst 20609 163 5946 12030 20611
= 1 20608
spec 12036 17 12037
subst 20613 20607 20590 20614 20611
subst 20598 20607 20605 20612 20615
subst 20598 20605 20599 20606 20616
subst 20598 20599 5962 20604 20617
refl 20595
law 20619
subst 20597 20590 5962 20618 20620
+ 1 20592
= 20593 20622
refl 20591
law 20624
subst 20623 163 5946 12030 20625
subst 20594 20595 20585 20621 20626
* 142 25
+ 161 1449
= 20628 20629
* 303 8
+ 1765 1304
= 20631 20632
all 20633
spec 74 127 2443
spec 20634 5 20635
spec 20630 5972 20636
subst 20584 20591 20585 20627 20637
subst 20584 20585 20559 20589 20638
refl 20581
law 20640
subst 20583 20575 20559 20639 20641
+ 1 20578
= 20579 20643
= 20577 1
* 51 5972
+ 269 20646
+ 13601 19199
= 20648 1
+ 5 20646
+ 17 19199
= 20651 25
spec 56 5972 2443
refl 20650
law 20654
subst 20652 20646 5972 20653 20655
+ 1 19199
= 20648 20657
refl 20647
law 20659
subst 20658 269 5 19213 20660
subst 20649 20650 20564 20656 20661
spec 19220 5972 19226
subst 20645 20647 20564 20662 20663
refl 20576
law 20665
subst 20644 20574 20564 20664 20666
subst 20580 20581 20568 20642 20667
spec 19320 20564 19321
subst 20567 20576 20568 20668 20669
subst 20567 20568 20561 20573 20670
* 12857 7963
* 12901 20553
= 20673 19318
= 20553 1
* 12855 5
* 12857 17
= 20677 1
+ 269 69
+ 13601 457
= 20680 1
+ 5 69
+ 17 457
= 20683 25
refl 20682
law 20685
subst 20684 69 5972 6512 20686
= 20680 20096
refl 20679
law 20689
subst 20688 269 5 19213 20690
subst 20681 20682 20564 20687 20691
= 19300 19303
spec 18011 17 18012
spec 20693 5 20694
subst 20678 20679 20564 20692 20695
= 20553 1400
refl 7963
law 20698
subst 20697 183 12855 12892 20699
subst 20675 20676 20564 20696 20700
refl 20672
law 20702
subst 20674 7963 20564 20701 20703
* 1 20553
= 20554 20705
subst 20706 407 12857 18804 20557
subst 20563 20672 20565 20704 20707
subst 20563 20565 20561 20671 20708
subst 20562 20552 20561 20709 20557
+ 5 5946
* 12855 20711
+ 17 2014
* 12857 20713
= 20714 1
+ 5972 5962
+ 20711 20716
+ 2019 20166
+ 20713 20718
= 20719 1
+ 5946 20716
+ 5 20721
+ 2014 20718
+ 17 20723
= 20724 25
= 20723 1
+ 5972 20585
+ 2014 20166
+ 2019 20728
= 20729 19786
refl 20727
law 20731
subst 20730 20585 20559 20589 20732
+ 2014 19786
+ 2019 19754
= 20734 20735
+ 905 8
+ 905 1
+ 5 20738
= 20737 20739
all 20740
spec 34 5946 2443
spec 20741 5972 20742
spec 20736 5962 20743
subst 20726 20727 20560 20733 20744
refl 20722
law 20746
subst 20725 20721 20560 20745 20747
+ 20713 1
+ 17 19754
= 20749 20750
spec 17755 5946 17756
spec 20751 20716 20752
subst 20720 20722 20561 20748 20753
* 51 20711
* 17 20711
+ 20755 20756
* 51 20713
* 127 20713
+ 20758 20759
= 20760 1
+ 20711 20756
+ 20713 20759
= 20763 20749
= 20759 1
+ 69 20202
* 127 2014
+ 457 20767
= 20768 1
+ 5972 20202
+ 2019 20767
= 20771 19786
= 20767 1
* 5972 127
spec 8874 127 8875
* 457 142
= 20776 6008
refl 20212
law 20778
subst 20777 69 5972 6512 20779
= 1 20776
spec 8884 127 8885
subst 20781 20212 20202 20782 20779
subst 20773 20212 20774 20780 20783
subst 20773 20774 5962 20775 20784
refl 20770
law 20786
subst 20772 20202 5962 20785 20787
+ 1 20767
= 20768 20789
refl 20766
law 20791
subst 20790 69 5972 6512 20792
subst 20769 20770 20716 20788 20793
* 127 25
+ 457 362
= 20795 20796
spec 18656 5 18657
spec 20797 5946 20798
subst 20765 20766 20716 20794 20799
refl 20762
law 20801
subst 20764 20756 20716 20800 20802
+ 1 20759
= 20760 20804
= 20758 1
+ 269 19876
* 51 2014
+ 13601 20808
= 20809 1
+ 5 19876
+ 17 20808
= 20812 25
spec 56 5946 2443
refl 20811
law 20815
subst 20813 19876 5946 20814 20816
+ 1 20808
= 20809 20818
refl 20807
law 20820
subst 20819 269 5 19213 20821
subst 20810 20811 20711 20817 20822
spec 19220 5946 19226
subst 20806 20807 20711 20823 20824
refl 20757
law 20826
subst 20805 20755 20711 20825 20827
subst 20761 20762 20717 20803 20828
spec 20693 20711 20694
subst 20715 20757 20717 20829 20830
subst 20715 20717 20561 20754 20831
* 12855 7978
* 12857 20398
= 20834 19300
= 20398 1
* 12857 5
* 12901 17
= 20838 1
+ 269 163
+ 13601 161
= 20841 1
+ 5 163
+ 17 161
= 20844 25
refl 20843
law 20846
subst 20845 163 5946 12030 20847
+ 1 161
= 20841 20849
refl 20840
law 20851
subst 20850 269 5 19213 20852
subst 20842 20843 20711 20848 20853
spec 19320 5 19321
subst 20839 20840 20711 20854 20855
= 20398 1400
refl 7978
law 20858
subst 20857 407 12857 18804 20859
subst 20836 20837 20711 20856 20860
refl 20833
law 20862
subst 20835 7978 20711 20861 20863
* 1 20398
= 20549 20865
refl 20543
law 20867
subst 20866 183 12855 12892 20868
subst 20551 20833 20712 20864 20869
subst 20551 20712 20561 20832 20870
subst 20551 20561 20552 20710 20871
subst 20551 20552 14562 20558 20872
subst 20550 20543 14562 20873 20868
* 16092 1
= 20875 20424
= 1 20546
= 20546 1
* 620 407
* 20879 14562
* 627 669
* 20881 16092
* 1 16092
= 20882 20883
spec 3740 407 3741
refl 20880
law 20886
subst 20884 20879 14562 20885 20887
= 1 20882
* 20881 1
* 627 679
= 20890 20891
spec 8777 407 8778
spec 20892 14562 20893
subst 20889 20880 20544 20894 20887
subst 20878 20880 20365 20888 20895
refl 20544
law 20897
subst 20877 20544 20365 20896 20898
refl 20366
law 20900
subst 20876 20365 20544 20899 20901
subst 20548 14562 20543 20874 20902
* 20398 1
* 15123 20904
* 20549 2163
= 20905 20906
* 15169 59
* 676 4579
= 20908 20909
all 20910
* 13515 59
* 1052 70
= 20912 20913
all 20914
all 20915
spec 463 183 2443
spec 20916 620 20917
spec 20911 7978 20918
spec 20907 20407 20919
subst 20542 20545 20366 20903 20920
refl 20428
law 20922
subst 20541 20428 20366 20921 20923
refl 20422
law 20925
subst 20540 20366 20428 20924 20926
subst 20427 20430 20413 20538 20927
+ 20419 1
= 20420 20929
refl 20418
law 20931
subst 20930 20364 20367 2443 20932
subst 20421 20422 20413 20928 20933
+ 20400 1
* 16093 20935
+ 20419 20516
= 20936 20937
* 20388 8
+ 20389 20522
= 20939 20940
all 20941
spec 74 14563 2443
spec 20942 20408 20943
spec 20938 1 20944
subst 20416 20418 20413 20934 20945
mp 20414 20415 20946
intro 20947
mp 20406 20410 20948
intro 20949
mp 20397 2443 20950
intro 20951
gen 20952
mp 20370 20386 20953
intro 20954
dne 20955
mp 20363 2443 20956
intro 20957
gen 20958
mp 20270 20354 20959
intro 20960
dne 20961
mp 20267 2443 20962
intro 20963
gen 20964
mp 486 2443 20965
intro 20966
dne 20967
intro 20968
intro 20969
intro 20970
intro 20971
gen 20972
gen 20973
gen 20974
gen 20975
mp 509 20257 20976
intro 20977
* 1891 69
= 20979 1
* 127 83
* 127 69
* 142 20982
= 20983 1
* 127 5974
* 161 163
= 1 20986
spec 12036 70 12037
refl 459
law 20989
subst 20987 459 20985 20988 20990
= 20983 1449
= 20982 1
* 17 163
= 1 20994
= 20994 1
= 20994 70
refl 5974
law 20998
subst 20997 70 1400 6631 20999
subst 20996 20200 20068 20221 21000
subst 20995 5974 20068 21001 20999
* 17 64
= 20590 1
= 20599 59
refl 2259
law 21006
subst 21005 69 5972 6512 21007
* 1400 5
spec 7008 5 7009
* 70 5
= 20607 1400
refl 21011
law 21013
subst 21012 70 1400 6631 21014
= 1 20607
spec 5992 5 7020
subst 21016 21011 21003 21017 21014
subst 21004 21011 21009 21015 21018
subst 21004 21009 2259 21010 21019
subst 21004 2259 20068 21008 21020
= 20982 362
refl 83
law 21023
subst 21022 59 64 5985 21024
subst 20993 21003 20068 21021 21025
subst 20993 20068 5974 21002 21026
refl 20981
law 21028
subst 20992 83 5974 21027 21029
subst 20984 20985 459 20991 21030
spec 19136 59 19137
subst 20980 20981 459 21031 21032
gen 21033
gen 21034
gen 21035
gen 21036
mp 464 20978 21037
intro 21038
* 17 19720
s 21040
= 7966 21041
imp 21042 89
all 21043
imp 21044 89
s 59
* 6 21046
= 21047 450
spec 21043 21046 2443
s 64
* 208 21050
* 1 1
* 1 21052
s 21053
= 21051 21054
* 6 5
s 21056
* 14803 21057
= 21058 1
+ 21052 21053
+ 21052 21060
+ 21052 21061
+ 1 21062
+ 1 21063
+ 1 21064
+ 51 21065
+ 51 21066
* 208 208
* 208 21068
s 21069
* 6 6
* 6 21071
s 21072
= 1 21073
= 21073 1
+ 21066 51
+ 448 449
+ 448 21077
+ 448 21078
+ 5 21079
+ 5 21080
+ 5 21081
+ 51 21082
+ 21083 51
= 21084 1
+ 21065 51
+ 51 21086
+ 21082 51
+ 51 21088
= 21089 340
= 21088 1
+ 51 21064
+ 1 21092
spec 19256 21064 19258
+ 21064 51
+ 1 21095
+ 21081 51
+ 5 21097
= 21098 8
= 21097 1
+ 51 21063
+ 1 21101
spec 19256 21063 19258
+ 21063 51
+ 1 21104
+ 21080 51
+ 5 21106
= 21107 8
= 21106 1
+ 51 21062
+ 1 21110
spec 19256 21062 19258
+ 21062 51
+ 1 21113
+ 21079 51
+ 5 21115
= 21116 8
= 21115 1
+ 51 21061
+ 21052 21119
+ 448 340
+ 448 1
+ 51 21122
= 21121 21123
+ 19720 8
+ 19720 1
+ 5 21126
= 21125 21127
all 21128
spec 34 21052 2443
spec 21129 51 21130
spec 21124 21061 21131
+ 21061 51
+ 21052 21133
+ 21078 51
+ 448 21135
= 21136 21122
= 21135 1
+ 51 21060
+ 21052 21139
spec 21124 21060 21131
+ 21060 51
+ 21052 21142
+ 21077 51
+ 448 21144
= 21145 21122
= 21144 1
+ 51 21053
+ 21052 21148
spec 21124 21053 21131
+ 21053 51
+ 21052 21151
+ 449 51
+ 448 21153
= 21154 21122
+ 449 1
+ 1 449
= 21156 21157
spec 15 21053 2443
spec 21158 51 21159
refl 21152
law 21161
subst 21155 21151 21148 21160 21162
+ 21077 1
+ 448 21156
= 21164 21165
+ 19720 5
+ 21167 1
= 21168 21125
all 21169
spec 23 21052 2443
spec 21170 21053 21171
spec 21166 51 21172
subst 21147 21152 21149 21163 21173
subst 21147 21149 21139 21150 21174
refl 21143
law 21176
subst 21146 21142 21139 21175 21177
+ 21078 1
+ 448 21164
= 21179 21180
spec 21170 21060 21171
spec 21181 51 21182
subst 21138 21143 21140 21178 21183
subst 21138 21140 21119 21141 21184
refl 21134
law 21186
subst 21137 21133 21119 21185 21187
+ 21079 1
+ 448 21179
= 21189 21190
spec 21170 21061 21171
spec 21191 51 21192
subst 21118 21134 21120 21188 21193
subst 21118 21120 21110 21132 21194
refl 21114
law 21196
subst 21117 21113 21110 21195 21197
+ 21080 1
+ 5 21189
= 21199 21200
spec 22 21062 17797
spec 21201 51 21202
subst 21109 21114 21111 21198 21203
subst 21109 21111 21101 21112 21204
refl 21105
law 21206
subst 21108 21104 21101 21205 21207
+ 21081 1
+ 5 21199
= 21209 21210
spec 22 21063 17797
spec 21211 51 21212
subst 21100 21105 21102 21208 21213
subst 21100 21102 21092 21103 21214
refl 21096
law 21216
subst 21099 21095 21092 21215 21217
+ 21082 1
+ 5 21209
= 21219 21220
spec 22 21064 17797
spec 21221 51 21222
subst 21091 21096 21093 21218 21223
subst 21091 21093 21066 21094 21224
refl 21087
law 21226
subst 21090 21086 21066 21225 21227
+ 21083 1
+ 51 21219
= 21229 21230
spec 19769 21065 19770
spec 21231 51 21232
subst 21085 21087 21067 21228 21233
s 21066
= 1 21084
+ 21066 0
s 21237
+ 21083 0
s 21239
= 21240 208
add0 21066
law 21242
refl 21238
law 21244
subst 21241 21237 21066 21243 21245
addS 21066 0
law 21247
subst 21085 21238 21235 21246 21248
refl 21076
law 21250
subst 21236 21076 21235 21249 21251
= 21073 208
= 21072 1
+ 1 21052
+ 1 21255
+ 51 21256
* 340 21257
+ 5 448
+ 5 21259
+ 51 21260
* 18007 21261
= 21262 1
+ 1 21061
+ 21257 21264
+ 5 21078
+ 21261 21266
= 21267 1
+ 21256 21264
+ 51 21269
+ 21260 21266
+ 51 21271
= 21272 340
= 21271 1
+ 21255 21264
+ 1 21275
+ 21259 21266
+ 5 21277
= 21278 8
= 21277 1
+ 21052 21264
+ 1 21281
+ 448 21266
+ 5 21283
= 21284 8
+ 448 8
+ 5 21122
= 21286 21287
spec 21129 1 21130
spec 21288 21061 21289
refl 21282
law 21291
subst 21285 21281 21063 21290 21292
+ 21259 1
= 21294 21287
spec 22 21052 17797
spec 21295 21264 21296
subst 21280 21282 21064 21293 21297
refl 21276
law 21299
subst 21279 21275 21064 21298 21300
+ 21260 1
+ 5 21294
= 21302 21303
spec 22 21255 17797
spec 21304 21264 21305
subst 21274 21276 21065 21301 21306
refl 21270
law 21308
subst 21273 21269 21065 21307 21309
+ 21261 1
+ 51 21302
= 21311 21312
spec 19769 21256 19770
spec 21313 21264 21314
subst 21268 21270 21066 21310 21315
* 51 21257
* 1 21257
+ 21317 21318
* 51 21261
* 5 21261
+ 21320 21321
= 21322 1
+ 21257 21318
+ 21261 21321
= 21325 21311
= 21321 1
* 1 21256
+ 52 21328
* 5 21260
+ 17847 21330
= 21331 1
+ 1 21328
+ 5 21330
= 21334 8
= 21330 1
* 1 21255
+ 21052 21337
* 5 21259
+ 448 21339
= 21340 21122
* 5 8
+ 448 59
= 21342 21343
spec 73 1 17899
spec 21344 21052 21345
refl 21338
law 21347
subst 21341 21337 21060 21346 21348
spec 21344 21255 21345
subst 21336 21338 21061 21349 21350
refl 21333
law 21352
subst 21335 21328 21061 21351 21353
+ 1 21330
= 21331 21355
refl 21329
law 21357
subst 21356 52 1 17907 21358
subst 21332 21333 21264 21354 21359
spec 17914 21256 17915
subst 21327 21329 21264 21360 21361
refl 21324
law 21363
subst 21326 21318 21264 21362 21364
+ 1 21321
= 21322 21366
= 21320 1
* 51 21256
+ 19873 21369
* 51 21260
+ 19873 21371
= 21372 1
+ 51 21369
+ 51 21371
= 21375 340
= 21371 1
* 51 21255
+ 55 21378
* 51 21259
+ 269 21380
= 21381 1
+ 1 21378
+ 5 21380
= 21384 8
= 21380 1
* 51 21052
+ 55 21387
* 51 448
+ 269 21389
= 21390 1
+ 1 21387
+ 5 21389
= 21393 8
spec 56 21052 2443
refl 21392
law 21396
subst 21394 21387 21052 21395 21397
+ 1 21389
= 21390 21399
refl 21388
law 21401
subst 21400 55 1 18378 21402
subst 21391 21392 21255 21398 21403
spec 19224 1 19225
spec 19223 21052 21405
subst 21386 21388 21255 21404 21406
refl 21383
law 21408
subst 21385 21378 21255 21407 21409
+ 1 21380
= 21381 21411
refl 21379
law 21413
subst 21412 55 1 18378 21414
subst 21382 21383 21256 21410 21415
spec 19223 21255 21405
subst 21377 21379 21256 21416 21417
refl 21374
law 21419
subst 21376 21369 21256 21418 21420
+ 1 21371
= 21372 21422
refl 21370
law 21424
subst 21423 19873 51 19888 21425
subst 21373 21374 21257 21421 21426
spec 19895 21256 19896
subst 21368 21370 21257 21427 21428
refl 21319
law 21430
subst 21367 21317 21257 21429 21431
subst 21323 21324 21265 21365 21432
spec 18011 1 18012
spec 18010 21257 21434
subst 21263 21319 21265 21433 21435
subst 21263 21265 21066 21316 21436
* 340 21068
* 18007 21071
= 21439 18008
= 21071 1
* 340 340
* 18007 18007
= 21443 1
+ 340 21255
spec 19768 21255 20321
* 1 340
+ 19893 21447
* 51 18007
* 5 18007
+ 21449 21450
= 21451 1
+ 340 21447
+ 18007 21450
= 21454 19767
= 21450 1
+ 52 21052
+ 17847 448
+ 1 448
= 21458 21459
refl 21457
law 21461
subst 21460 52 1 17907 21462
spec 17914 1 17915
subst 21456 21457 21255 21463 21464
refl 21453
law 21466
subst 21455 21447 21255 21465 21467
+ 1 21450
= 21451 21469
= 21449 1
+ 19873 269
= 21472 1
+ 51 55
+ 51 269
= 21475 340
refl 21474
law 21477
subst 21476 55 1 18378 21478
+ 1 269
= 21472 21480
refl 19894
law 21482
subst 21481 19873 51 19888 21483
subst 21473 21474 340 21479 21484
spec 19895 1 19896
subst 21471 19894 340 21485 21486
refl 21448
law 21488
subst 21470 19893 340 21487 21489
subst 21452 21453 21445 21468 21490
spec 18010 340 21434
subst 21444 21448 21445 21491 21492
subst 21444 21445 21257 21446 21493
* 340 208
* 18007 6
= 21496 18008
refl 21495
law 21498
subst 21497 208 340 20343 21499
* 1 6
= 21071 21501
refl 21068
law 21503
subst 21502 208 340 20343 21504
subst 21441 21495 21442 21500 21505
subst 21441 21442 21257 21494 21506
refl 21438
law 21508
subst 21440 21068 21257 21507 21509
* 1 21071
= 21072 21511
refl 21069
law 21513
subst 21512 208 340 20343 21514
subst 21254 21438 21258 21510 21515
subst 21254 21258 21066 21437 21516
refl 21070
law 21518
subst 21253 21069 21066 21517 21519
subst 21075 21235 21076 21252 21520
subst 21075 21076 21067 21234 21521
subst 21074 21070 21067 21522 21519
+ 51 340
+ 51 21255
* 21524 21525
+ 51 18007
+ 51 21259
* 21527 21528
= 21529 1
+ 1 21264
+ 51 21531
+ 21525 21532
+ 5 21266
+ 51 21534
+ 21528 21535
= 21536 1
+ 21255 21532
+ 51 21538
+ 21259 21535
+ 51 21540
= 21541 340
= 21540 1
+ 21052 21532
+ 1 21544
+ 448 21535
+ 5 21546
= 21547 8
= 21546 1
+ 21052 21531
+ 51 21550
+ 448 21534
+ 51 21552
= 21553 340
= 21552 1
spec 21288 21264 21289
subst 21555 21282 21064 21293 21556
refl 21551
law 21558
subst 21554 21550 21064 21557 21559
spec 21124 21531 21131
subst 21549 21551 21092 21560 21561
refl 21545
law 21563
subst 21548 21544 21092 21562 21564
spec 21295 21532 21296
subst 21543 21545 21093 21565 21566
subst 21543 21093 21066 21094 21567
refl 21539
law 21569
subst 21542 21538 21066 21568 21570
+ 21528 1
+ 51 21294
= 21572 21573
spec 19769 21255 19770
spec 21574 21532 21575
subst 21537 21539 21067 21571 21576
* 51 21525
* 340 21525
+ 21578 21579
* 51 21528
* 18007 21528
+ 21581 21582
= 21583 1
+ 21525 21579
+ 21528 21582
= 21586 21572
= 21582 1
+ 1 21060
+ 21525 21589
+ 5 21077
+ 21528 21591
= 21592 1
+ 21255 21589
+ 51 21594
+ 21259 21591
+ 51 21596
= 21597 340
= 21596 1
+ 21052 21589
+ 1 21600
+ 448 21591
+ 5 21602
= 21603 8
spec 21288 21060 21289
refl 21601
law 21606
subst 21604 21600 21264 21605 21607
spec 21295 21589 21296
subst 21599 21601 21531 21608 21609
refl 21595
law 21611
subst 21598 21594 21531 21610 21612
spec 21574 21589 21575
subst 21593 21595 21532 21613 21614
* 1 21525
+ 21578 21616
* 5 21528
+ 21581 21618
= 21619 1
+ 21525 21616
+ 21528 21618
= 21622 21572
= 21618 1
+ 52 21337
+ 17847 21339
= 21626 1
+ 1 21337
+ 5 21339
= 21629 8
refl 21628
law 21631
subst 21630 21337 21060 21346 21632
+ 1 21339
= 21626 21634
refl 21625
law 21636
subst 21635 52 1 17907 21637
subst 21627 21628 21589 21633 21638
spec 17914 21255 17915
subst 21624 21625 21589 21639 21640
refl 21621
law 21642
subst 21623 21616 21589 21641 21643
+ 1 21618
= 21619 21645
= 21581 1
+ 19873 21378
+ 19873 21380
= 21649 1
+ 51 21378
+ 51 21380
= 21652 340
refl 21651
law 21654
subst 21653 21378 21255 21407 21655
= 21649 21411
refl 21648
law 21658
subst 21657 19873 51 19888 21659
subst 21650 21651 21525 21656 21660
spec 19895 21255 19896
subst 21647 21648 21525 21661 21662
refl 21617
law 21664
subst 21646 21578 21525 21663 21665
subst 21620 21621 21590 21644 21666
spec 18010 21525 21434
subst 21588 21617 21590 21667 21668
subst 21588 21590 21532 21615 21669
refl 21585
law 21671
subst 21587 21579 21532 21670 21672
+ 1 21582
= 21583 21674
refl 21580
law 21676
subst 21675 21578 21525 21663 21677
subst 21584 21585 21533 21673 21678
* 21527 1
+ 55 18008
= 21680 21681
spec 18011 340 18012
spec 21682 21525 21683
subst 21530 21580 21533 21679 21684
subst 21530 21533 21067 21577 21685
* 208 1
s 21687
* 21524 21688
* 21527 21057
= 21690 21680
= 21057 1
+ 21255 51
+ 21259 51
= 21694 1
+ 51 21052
+ 1 21696
spec 19256 21052 19258
+ 21052 51
+ 1 21699
+ 448 51
+ 5 21701
= 21702 8
= 21122 21459
spec 15 21052 2443
spec 21704 51 21705
refl 21700
law 21707
subst 21703 21699 21696 21706 21708
spec 21295 51 21296
subst 21695 21700 21697 21709 21710
subst 21695 21697 21525 21698 21711
s 21255
= 1 21694
+ 21255 0
s 21715
+ 21259 0
s 21717
= 21718 208
add0 21255
law 21720
refl 21716
law 21722
subst 21719 21715 21255 21721 21723
addS 21255 0
law 21725
subst 21695 21716 21713 21724 21726
refl 21693
law 21728
subst 21714 21693 21713 21727 21729
= 21057 208
= 21056 1
* 340 1
* 18007 5
= 21734 1
+ 55 21052
+ 269 448
= 21737 21459
refl 21736
law 21739
subst 21738 55 1 18378 21740
spec 18010 1 21434
subst 21735 21736 21255 21741 21742
= 21056 64
refl 21687
law 21745
subst 21744 208 340 20343 21746
subst 21732 21733 21255 21743 21747
refl 21688
law 21749
subst 21731 21687 21255 21748 21750
subst 21692 21713 21693 21730 21751
subst 21692 21693 21525 21712 21752
refl 21689
law 21754
subst 21691 21688 21525 21753 21755
* 1 21057
= 21058 21757
s 208
= 14803 1
+ 340 51
+ 18007 51
= 21762 1
+ 51 20325
+ 51 20299
= 21765 340
refl 21764
law 21767
subst 21766 20325 340 20327 21768
spec 19768 51 20321
subst 21763 21764 21524 21769 21770
s 340
= 1 21762
+ 340 0
s 21774
+ 18007 0
s 21776
= 21777 208
add0 340
law 21779
refl 21775
law 21781
subst 21778 21774 340 21780 21782
addS 340 0
law 21784
subst 21763 21775 21772 21783 21785
refl 21761
law 21787
subst 21773 21761 21772 21786 21788
= 14803 208
refl 21759
law 21791
subst 21790 208 340 20343 21792
subst 21760 21772 21761 21789 21793
subst 21760 21761 21524 21771 21794
* 21759 21688
refl 21796
law 21797
subst 21758 21759 21524 21795 21798
subst 21059 21689 21526 21756 21799
subst 21059 21526 21067 21686 21800
subst 21059 21067 21070 21523 21801
subst 21055 208 5 10106 21802
mp 21048 21049 21803
intro 21804
mp 21045 2443 21805
intro 21806
gen 21807
mp 211 10099 21808
intro 21809
dne 21810
intro 21811
gen 21812
mp 456 21039 21813
intro 21814
spec 213 1 2443
mp 207 21816 8235
intro 21817
gen 21818
mp 447 21815 21819
intro 21820
imp 434 89
all 21822
= 16481 17
imp 21824 89
all 21825
imp 21826 89
imp 21827 89
imp 724 21828
imp 21829 89
imp 21830 89
all 21831
imp 21832 89
* 208 5
spec 424 21834 2443
spec 21833 17 21835
imp 732 89
all 21837
imp 21838 89
spec 21837 1 2443
imp 16488 732
* 489 1
+ 21842 5
= 21843 620
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
imp 14292 21848
imp 21849 89
imp 21850 14301
all 21851
= 427 627
imp 21853 89
all 21854
imp 21855 89
imp 21856 89
imp 293 21857
imp 21858 89
= 627 295
imp 21860 89
all 21861
imp 21862 89
imp 21863 89
imp 293 21864
imp 21865 89
imp 21859 21866
all 21867
all 21868
spec 438 127 2443
spec 21869 17 21870
spec 21852 5 21871
spec 21841 1 21872
mp 434 21873 2443
mp 302 21840 21874
intro 21875
mp 21839 2443 21876
intro 21877
gen 21878
mp 21823 21836 21879
intro 21880
dne 21881
gen 21882
gen 21883
gen 21884
mp 445 21821 21885
intro 21886
mp 433 2443 16627
intro 21888
dne 21889
mp 293 2443 21890
mp 431 2443 2443
intro 21892
intro 21893
mp 433 2443 21894
intro 21895
dne 21896
spec 572 1 2443
= 1 16640
subst 21899 427 142 2443 16648
subst 7942 427 295 16649 21900
mp 296 21898 21901
intro 21902
mp 574 2443 21903
intro 21904
gen 21905
mp 430 21897 21906
intro 21907
dne 21908
mp 299 21891 21909
intro 21910
intro 21911
gen 21912
gen 21913
gen 21914
gen 21915
mp 439 21887 21916
intro 21917
= 413 183
imp 21919 89
all 21920
imp 21921 89
imp 21922 89
imp 411 21923
imp 21924 89
imp 21925 89
all 21926
imp 21927 89
imp 423 21928
all 21929
= 10111 0
imp 21931 89
all 21932
imp 21933 89
imp 21934 89
imp 10110 21935
imp 21936 89
imp 21937 89
all 21938
imp 21939 89
ind 423
+ 58 0
= 21942 0
imp 21943 89
all 21944
imp 21945 89
imp 21946 89
imp 344 21947
imp 21948 89
spec 21938 0 2443
mp 344 2443 20272
* 208 0
+ 21952 0
= 21953 0
spec 21944 0 2443
* 6 0
+ 21956 0
= 21957 1
mul0 208
law 21959
add0 21952
law 21961
subst 21958 21952 0 21960 21962
mp 21954 21955 21963
intro 21964
mp 21946 21951 21965
intro 21966
mp 21949 21950 21967
intro 21968
mp 21940 21941 21969
+ 679 5
= 21971 407
imp 21972 89
all 21973
imp 21974 89
imp 21975 89
imp 7177 21976
imp 21977 89
imp 21978 89
all 21979
imp 21980 89
mp 417 2443 2443
intro 21982
intro 21983
mp 419 2443 21984
intro 21985
dne 21986
+ 16678 5
= 21988 669
imp 21989 89
all 21990
imp 21991 89
imp 21992 89
imp 10137 21993
imp 21994 89
imp 21995 89
all 21996
imp 21997 89
= 6 407
imp 21999 89
= 14506 669
imp 22001 89
all 22002
imp 22003 89
+ 679 183
= 22005 407
imp 22006 89
all 22007
imp 22008 89
imp 22009 89
imp 22004 22010
imp 22011 89
spec 21996 6 2443
imp 20298 89
= 14511 5
imp 22015 89
all 22016
imp 22017 89
imp 22014 22018
imp 7193 22019
spec 225 6 2443
spec 22020 407 22021
mp 15828 22022 2443
mp 22000 22023 2443
mp 22004 2443 22024
+ 412 6
= 22026 183
spec 22007 1 2443
+ 676 183
= 22029 1
s 413
s 16670
= 22032 208
refl 22031
law 22034
subst 22033 413 17 2443 22035
addS 412 5
law 22037
subst 22030 22031 183 22036 22038
mp 22027 22028 22039
intro 22040
mp 22009 22025 22041
intro 22042
mp 22012 22013 22043
intro 22044
mp 21998 2443 22045
intro 22046
+ 679 0
= 22048 407
imp 22049 89
all 22050
imp 22051 89
imp 22052 89
imp 7881 22053
imp 22054 89
spec 21996 0 2443
spec 344 127 2443
mp 7881 2443 22057
* 407 208
+ 22059 0
= 22060 183
spec 22050 208 2443
+ 17092 0
= 22063 1
+ 412 407
= 16937 1
+ 64 1
+ 64 183
= 22067 22068
= 1 669
= 1 183
refl 6
law 22072
subst 22071 6 407 2443 22073
refl 407
law 22075
subst 22070 407 6 22074 22076
+ 58 6
refl 22078
law 22079
subst 22069 6 407 22077 22080
subst 22066 22026 183 22039 22081
mulS 407 1
law 22083
add0 22059
law 22085
subst 22064 22059 22065 22084 22086
subst 22064 22065 183 22082 22087
mp 22061 22062 22088
intro 22089
mp 22052 22058 22090
intro 22091
mp 22055 22056 22092
intro 22093
mp 21998 2443 22094
intro 22095
mp 22000 22047 22096
intro 22097
dne 22098
mp 21998 2443 22099
intro 22100
gen 22101
mp 416 21987 22102
intro 22103
dne 22104
intro 22105
mp 419 2443 16828
intro 22107
dne 22108
mp 411 22106 22109
mp 21981 2443 22110
intro 22111
gen 22112
mp 422 2443 22113
intro 22114
dne 22115
intro 22116
gen 22117
mp 21930 21970 22118
gen 22119
mp 425 21918 22120
intro 22121
= 8 407
imp 22123 89
all 22124
imp 22125 89
imp 22126 392
imp 353 22127
all 22128
imp 22129 396
imp 22130 89
imp 22131 89
imp 353 22132
imp 22133 89
imp 22134 89
all 22135
imp 22136 89
imp 404 22137
all 22138
imp 1653 392
imp 353 22140
all 22141
imp 22142 215
imp 22143 89
imp 22144 89
imp 353 22145
imp 22146 89
imp 22147 89
all 22148
imp 22149 89
ind 404
= 59 183
imp 22152 89
all 22153
imp 22154 89
imp 1653 22155
imp 353 22156
all 22157
imp 117 89
imp 22158 22159
imp 22160 89
imp 22161 89
imp 344 22162
imp 22163 89
spec 22148 208 2443
= 340 0
imp 22166 89
all 22167
imp 22168 89
spec 196 0 2443
spec 7890 1 7891
spec 7889 0 22171
mp 353 22172 2443
mp 1653 22173 2443
mp 22169 22170 22174
intro 22175
dne 22176
intro 22177
intro 22178
gen 22179
mp 22158 2443 22180
mp 117 22181 16463
intro 22182
mp 22161 21951 22183
intro 22184
mp 22164 22165 22185
intro 22186
mp 22150 22151 22187
= 8 669
imp 22189 89
all 22190
imp 22191 89
imp 22192 392
imp 353 22193
all 22194
imp 743 89
imp 22195 22196
imp 22197 89
imp 22198 89
imp 353 22199
imp 22200 89
imp 22201 89
all 22202
imp 22203 89
* 5 183
= 340 22205
imp 22206 89
all 22207
imp 22208 89
* 17 407
= 59 22210
imp 22211 89
all 22212
imp 22213 89
imp 22126 22214
imp 353 22215
all 22216
= 128 22205
imp 22218 89
all 22219
imp 22220 89
imp 22221 89
imp 22217 22222
imp 22223 89
imp 22224 89
imp 22209 22225
imp 22226 89
spec 22202 21501 2443
spec 360 1 2443
spec 359 6 22229
mp 353 22230 2443
spec 344 5 2443
mp 8255 22231 22232
mp 22209 2443 22233
imp 22071 89
spec 6529 183 6531
imp 472 524
imp 353 22237
spec 22238 1 2443
mp 353 22239 2443
spec 375 17 7178
spec 224 183 17189
mp 22126 22242 2443
mp 22235 22243 2443
mp 411 22241 22244
mp 388 22240 22245
mp 392 22236 22246
mp 22214 2443 22247
intro 22248
= 64 22205
spec 22212 5 2443
= 1400 22210
subst 262 1 183 2443 3968
* 1 407
= 412 22254
spec 66 183 2443
spec 22255 5 22256
subst 22252 183 1 22253 22257
mp 22250 22251 22258
intro 22259
mp 22214 2443 22260
intro 22261
mp 22235 22249 22262
intro 22263
dne 22264
intro 22265
intro 22266
gen 22267
mp 22217 2443 22268
= 8 22205
imp 22270 89
all 22271
imp 22272 89
spec 15626 1 15627
spec 17333 21501 22274
mp 136 22275 2443
spec 383 1 2443
spec 382 6 22277
mp 8255 22278 22232
mp 22273 22276 22279
mp 22221 22269 22280
intro 22281
mp 22224 22234 22282
intro 22283
mp 22227 22228 22284
intro 22285
intro 22286
mp 136 2443 2443
intro 22288
intro 22289
mp 397 2443 22290
intro 22291
dne 22292
mp 136 22287 22293
intro 22294
mp 395 2443 2443
intro 22296
intro 22297
mp 397 2443 22298
intro 22299
dne 22300
mp 395 22295 22301
intro 22302
mp 398 2443 2443
intro 22304
intro 22305
mp 400 2443 22306
intro 22307
dne 22308
mp 398 22303 22309
intro 22310
mp 400 2443 15794
intro 22312
dne 22313
mp 353 22311 22314
intro 22315
mp 401 22316 2443
mp 22204 2443 22317
intro 22318
gen 22319
mp 403 2443 22320
intro 22321
dne 22322
intro 22323
gen 22324
mp 22139 22188 22325
gen 22326
mp 406 22122 22327
intro 22328
+ 6544 1
= 22330 69
imp 22331 89
all 22332
imp 22333 89
= 25 6544
imp 22335 89
all 22336
imp 22337 89
= 128 18644
imp 22339 89
all 22340
imp 22341 89
+ 18644 1
= 22343 5
imp 22344 89
all 22345
imp 22346 89
imp 22347 136
imp 22342 22348
spec 17334 17847 17335
spec 22349 59 22350
= 5 17847
spec 17192 17847 17193
= 1 6544
refl 17847
law 22355
subst 22354 17847 5 12592 22356
mp 22352 22353 22357
mp 22338 22351 22358
= 22343 163
imp 22360 89
all 22361
imp 22362 89
imp 353 22363
imp 7066 22364
= 162 1797
imp 22366 89
all 22367
imp 22368 89
imp 123 22369
imp 17378 22370
all 22371
= 7596 163
imp 22373 89
all 22374
imp 22375 89
imp 123 22376
imp 7933 22377
all 22378
all 22379
spec 172 5 2443
spec 22380 5 22381
spec 22372 51 22382
spec 22365 1 22383
mp 7062 22384 7088
mp 353 22385 2443
mp 22334 22359 22386
intro 22387
gen 22388
gen 22389
mp 384 22329 22390
intro 22391
+ 12875 1
= 22393 20299
imp 22394 89
all 22395
imp 22396 89
= 9627 18
imp 22398 89
all 22399
imp 22400 89
imp 22401 1350
all 22402
spec 181 5 2443
spec 22403 1 22404
spec 179 51 22405
= 184 20299
imp 22407 89
all 22408
imp 22409 89
= 22393 183
imp 22411 89
all 22412
imp 22413 89
+ 12877 1
= 22415 407
imp 22416 89
all 22417
imp 22418 89
= 22415 5
imp 22420 89
all 22421
imp 22422 89
imp 7193 22423
imp 22419 22424
+ 12913 1
= 22426 17
imp 22427 89
all 22428
imp 22429 89
= 22426 5
imp 22431 89
all 22432
imp 22433 89
imp 123 22434
imp 22430 22435
all 22436
spec 140 20299 2443
spec 22437 6 22438
spec 22425 20325 22439
= 20299 6
imp 20302 22423
spec 125 20299 2443
spec 22442 6 22443
subst 22071 6 18007 20314 22073
subst 20302 18007 6 22445 20300
mp 22441 22444 22446
mp 22414 22440 22447
= 7 20299
imp 22449 89
all 22450
imp 22451 89
imp 201 7193
imp 7950 22453
spec 13713 208 13714
spec 22454 20325 22455
mp 188 22456 2443
= 208 20325
imp 20324 201
spec 125 208 2443
spec 22459 20325 22460
subst 20328 20325 340 20327 20341
subst 20324 340 20325 22462 20343
mp 22458 22461 22463
mp 22452 22457 22464
mp 22410 22448 22465
mp 22397 22406 22466
intro 22467
gen 22468
gen 22469
mp 377 22392 22470
intro 22471
= 1449 457
imp 22473 89
all 22474
imp 22475 89
* 127 64
= 22477 69
spec 22474 64 2443
* 142 5972
= 22480 1
* 362 5
* 1797 17
= 22483 1400
refl 22482
law 22485
subst 22484 362 17 2443 22486
= 1 22483
spec 6032 5 6038
subst 22488 22482 22477 22489 22486
subst 22481 22482 69 22487 22490
mp 22478 22479 22491
intro 22492
mp 22476 2443 22493
intro 22494
gen 22495
mp 365 2443 22496
intro 22497
dne 22498
intro 22499
gen 22500
gen 22501
gen 22502
mp 374 22472 22503
intro 22504
+ 19873 1
= 22506 69
imp 22507 89
all 22508
imp 22509 89
= 340 19873
imp 22511 89
all 22512
imp 22513 89
= 22506 5
imp 22515 89
all 22516
imp 22517 89
imp 22518 353
imp 22514 22519
spec 7890 19873 7891
spec 22520 59 22521
= 51 19873
= 51 1
imp 22524 353
spec 125 51 2443
spec 22525 19873 22526
= 1 19873
refl 19873
law 22529
subst 22528 19873 51 19888 22530
mp 22523 22527 22531
mp 22514 22522 22532
= 22506 163
imp 22534 89
all 22535
imp 22536 89
imp 353 22537
imp 601 22538
= 17389 1797
imp 22540 89
all 22541
imp 22542 89
imp 123 22543
imp 468 22544
all 22545
spec 17404 5 17405
spec 22546 51 22547
spec 22539 1 22548
mp 349 22549 2443
mp 353 22550 2443
mp 22510 22533 22551
intro 22552
intro 22553
gen 22554
gen 22555
mp 361 22505 22556
intro 22557
gen 8261
mp 345 22558 22559
intro 22560
= 51 276
imp 22562 89
all 22563
imp 22564 89
imp 22565 89
imp 274 22566
imp 22567 89
= 51 295
imp 22569 89
all 22570
imp 22571 89
imp 22572 89
imp 293 22573
imp 22574 89
s 6016
+ 22576 1
= 22577 309
imp 22578 89
all 22579
imp 22580 89
+ 314 6016
= 51 22582
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
imp 22581 22587
imp 22588 89
imp 22575 22589
imp 287 22590
all 22591
all 22592
imp 22568 89
imp 22593 22594
imp 22595 89
imp 22596 89
imp 22568 22597
imp 22598 89
imp 22599 89
all 22600
imp 22601 89
spec 336 51 2443
s 19873
= 268 22604
imp 22605 89
all 22606
imp 22607 89
* 1 22604
+ 22609 51
= 51 22610
imp 22611 89
all 22612
imp 22613 89
imp 22614 89
imp 22608 22615
imp 22616 89
* 183 51
s 22618
= 7 22619
imp 22620 89
all 22621
imp 22622 89
* 1 22619
+ 22624 5
= 51 22625
imp 22626 89
all 22627
imp 22628 89
imp 22629 89
imp 22623 22630
imp 22631 89
s 5946
+ 22633 1
* 307 51
s 22635
= 22634 22636
imp 22637 89
all 22638
imp 22639 89
* 1 22636
+ 22641 5946
= 51 22642
imp 22643 89
all 22644
imp 22645 89
imp 22646 89
imp 22640 22647
imp 22648 89
imp 22632 22649
imp 287 22650
all 22651
all 22652
imp 22617 89
imp 22653 22654
imp 22655 89
imp 22656 89
imp 22617 22657
imp 22658 89
spec 22600 51 2443
+ 267 0
= 22661 22604
spec 22606 0 2443
= 22661 1
+ 51 51
= 1 22604
= 22604 1
= 1 22665
= 22665 1
+ 51 0
s 22670
= 22671 208
add0 51
law 22673
refl 22671
law 22675
subst 22672 22670 51 22674 22676
addS 51 0
law 22678
subst 22669 22671 267 22677 22679
refl 22665
law 22681
subst 22668 22665 267 22680 22682
= 22604 208
refl 22604
law 22685
subst 22684 19873 51 19888 22686
subst 22667 267 22665 22683 22687
subst 22666 22604 22665 22688 22686
+ 22665 0
add0 22665
law 22691
= 22661 3749
refl 22661
law 22694
subst 22693 267 22665 22683 22695
subst 22664 22690 22665 22692 22696
subst 22664 22665 22604 22689 22697
mp 22662 22663 22698
intro 22699
mp 22608 2443 22700
* 0 22604
+ 22702 51
= 51 22703
spec 22612 0 2443
= 1 22703
= 22703 1
+ 0 51
spec 3 51 2443
= 22703 20325
= 22702 1
* 0 22665
spec 49 22665 2443
= 22702 48
refl 22702
law 22715
subst 22714 22604 22665 22688 22716
subst 22711 22712 0 22713 22717
refl 22703
law 22719
subst 22710 22702 0 22718 22720
subst 22707 22708 51 22709 22721
subst 22706 22703 51 22722 22720
mp 22704 22705 22723
intro 22724
mp 22614 22701 22725
intro 22726
mp 22617 2443 22727
mp 22653 2443 15883
mp 22617 22729 22727
intro 22730
mp 22656 22728 22731
intro 22732
mp 22659 22660 22733
intro 22734
mp 22602 22603 22735
intro 22736
gen 22737
mp 339 22561 22738
intro 22739
= 13 42
imp 22741 1943
spec 46 1 2443
spec 45 5 22743
spec 22742 17 22744
mp 252 2443 2443
intro 22746
intro 22747
mp 260 2443 22748
intro 22749
dne 22750
= 18 18
spec 248 5 2443
refl 18
law 22754
mp 22752 22753 22755
intro 22756
mp 250 22751 22757
mp 251 22745 22758
intro 22759
gen 22760
gen 22761
gen 22762
mp 266 22740 22763
intro 22764
imp 132 89
= 236 235
= 235 12001
imp 22768 7229
imp 3814 22769
= 12001 236
imp 22771 1631
imp 1350 22772
all 22773
spec 241 5 2443
spec 22774 17 22775
spec 22770 1 22776
imp 22196 472
spec 221 17 2443
spec 22778 5 22779
mp 22766 22780 2443
mp 483 22777 22781
* 127 6
= 1 22783
refl 235
law 22785
subst 22784 235 236 2443 22786
mp 22767 22782 22787
subst 1643 5 17 22788 3800
mp 37 2443 22789
intro 22790
= 12001 235
imp 22792 4326
imp 147 22793
* 142 208
= 22795 236
imp 22796 2447
imp 3829 22797
all 22798
spec 241 17 2443
spec 22799 5 22800
spec 22794 1 22801
mp 132 22802 2443
mp 237 22803 2443
mp 37 2443 22804
intro 22805
mp 22766 22791 22806
intro 22807
dne 22808
intro 22809
gen 22810
gen 22811
gen 22812
mp 245 22765 22813
intro 22814
= 21501 0
= 142 143
= 1 18021
refl 7555
law 22819
subst 22818 7555 127 7557 22820
subst 22817 0 1 8233 22821
subst 3810 128 17 2443 22822
intro 22823
= 22067 0
= 18481 0
imp 22826 206
spec 233 64 2443
spec 22827 1 22828
+ 5972 5
= 22830 1
= 1 22205
mulS 1 5
law 22833
refl 21501
law 22835
subst 22832 21501 22067 22834 22836
subst 22831 21501 0 2443 22837
mp 22825 22829 22838
mp 206 22824 22839
intro 22840
+ 22783 21501
+ 22783 0
= 22842 22843
+ 1 22205
= 22845 3749
= 22205 0
imp 22846 22847
+ 1 22210
= 22849 13
= 22210 5
imp 22850 22851
all 22852
spec 46 21501 2443
spec 22853 0 22854
spec 22848 22783 22855
* 142 183
+ 22857 22205
= 22858 1
* 128 6
* 2487 183
= 22861 1
* 17 6
* 127 183
= 22864 1
+ 22857 0
= 1 22866
add0 22783
law 22868
refl 22843
law 22870
subst 22867 22843 22783 22869 22871
= 1 22857
refl 22783
law 22874
subst 22873 22783 22863 2443 22875
subst 22865 22783 22843 22872 22876
* 1 183
= 22861 22878
refl 22860
law 22880
subst 22879 128 17 2443 22881
subst 22862 22863 22843 22877 22882
+ 5946 127
+ 64 22884
+ 1 22885
= 1 22861
* 9148 18007
+ 5 142
* 22889 12855
= 22890 1
+ 1 64
+ 22892 22884
+ 20564 1
+ 5 18481
= 22894 22895
spec 22 64 17797
spec 22896 22884 22897
* 1 18007
* 127 18007
+ 22899 22900
* 5 12855
* 142 12855
+ 22902 22903
= 22904 1
+ 22892 22900
+ 20564 22903
= 22907 22894
= 22903 1
+ 127 5946
spec 8743 5946 8744
+ 18644 163
+ 6576 161
= 22913 1
+ 127 163
+ 142 161
= 22916 143
refl 22915
law 22918
subst 22917 163 5946 12030 22919
= 22913 20849
spec 53 127 2443
refl 22912
law 22923
subst 22921 18644 127 22922 22924
subst 22914 22915 22910 22920 22925
* 142 340
+ 6576 1449
= 22927 22928
spec 20634 51 20635
spec 22929 5 22930
subst 22909 22912 22910 22926 22931
subst 22909 22910 22884 22911 22932
refl 22906
law 22934
subst 22908 22900 22884 22933 22935
+ 1 22903
= 22904 22937
= 22902 1
+ 52 64
+ 17847 5972
+ 1 5972
= 22941 22942
refl 22940
law 22944
subst 22943 52 1 17907 22945
spec 17914 5 17915
subst 22939 22940 22892 22946 22947
refl 22901
law 22949
subst 22938 22899 22892 22948 22950
subst 22905 22906 22893 22936 22951
* 22889 1
+ 59 1449
= 22953 22954
spec 79 127 17925
spec 22955 18007 22956
subst 22891 22901 22893 22952 22957
subst 22891 22893 22886 22898 22958
* 9148 6
* 22889 183
= 22961 22953
refl 22960
law 22963
subst 22962 6 18007 20314 22964
spec 8743 1 8744
subst 22879 128 9148 22966 22881
subst 22862 22960 22888 22965 22967
subst 22862 22888 22886 22959 22968
subst 22887 22860 22886 22969 22881
+ 22884 22892
+ 2014 142
+ 22972 20564
= 22973 1
+ 64 127
+ 1 22975
+ 5946 22976
+ 5972 142
+ 5 22978
+ 2014 22979
= 22980 1
+ 5946 22975
+ 1 22982
+ 2014 22978
+ 5 22984
= 22985 8
+ 2014 18481
+ 5972 19754
= 22987 22988
spec 20741 64 20742
spec 22989 127 22990
refl 22983
law 22992
subst 22986 22982 22885 22991 22993
spec 20741 1 20742
spec 19756 22975 22995
subst 22981 22983 22886 22994 22996
+ 127 22892
+ 5946 22998
+ 142 20564
+ 2014 23000
= 23001 19754
= 23000 1
+ 127 64
+ 1 23004
+ 142 5972
+ 5 23006
= 23007 8
spec 8743 64 8744
refl 23005
law 23010
subst 23008 23004 22975 23009 23011
spec 12908 64 18254
subst 23003 23005 22976 23012 23013
refl 22999
law 23015
subst 23002 22998 22976 23014 23016
+ 22972 1
+ 2014 143
= 23018 23019
+ 905 5
+ 23021 1
= 23022 20737
all 23023
spec 23 5946 2443
spec 23024 127 23025
spec 23020 22892 23026
subst 22974 22999 22977 23017 23027
subst 22974 22977 22886 22997 23028
+ 22884 21501
+ 22972 22205
= 23031 23018
= 22205 1
= 22205 59
subst 23034 6 18007 20314 22836
subst 23033 22899 22892 22948 23035
refl 23030
law 23037
subst 23032 21501 22892 23036 23038
= 22858 22845
= 22857 1
= 22857 1449
subst 23042 6 18007 20314 22875
subst 23041 22900 22884 22933 23043
refl 22842
law 23045
subst 23040 22783 22884 23044 23046
subst 22859 23030 22971 23039 23047
subst 22859 22971 22886 23029 23048
subst 22859 22886 22860 22970 23049
subst 22859 22860 22843 22883 23050
mp 22844 22856 23051
mp 22816 22841 23052
mp 4326 2443 23053
intro 23054
gen 23055
mp 131 2443 23056
intro 23057
dne 23058
intro 23059
intro 23060
gen 23061
gen 23062
gen 23063
mp 242 22815 23064
intro 23065
+ 5 208
= 23067 0
= 208 0
imp 23068 23069
imp 232 23070
all 23071
= 3749 0
imp 23073 1489
ind 232
mp 23074 23075 4177
= 9 0
nz 8
law 23078
s 18
= 23080 1
+ 17 6
= 1 23082
addS 5 1
law 23084
refl 23067
law 23086
subst 23083 23067 9 23085 23087
subst 23081 23067 0 2443 23088
mp 23077 23079 23089
intro 23090
dne 23091
intro 23092
intro 23093
gen 23094
mp 23072 23076 23095
gen 23096
mp 234 23066 23097
intro 23098
spec 13713 1 13714
spec 7195 5 23100
spec 14784 1 14785
mp 123 23102 2443
mp 202 23103 2443
mp 201 23101 23104
mp 219 23105 2443
mp 15865 15866 23106
intro 23107
dne 23108
intro 23109
intro 23110
gen 23111
gen 23112
mp 230 23099 23113
intro 23114
mp 207 21816 2443
= 670 127
imp 23117 89
all 23118
imp 23119 89
spec 23118 1 2443
+ 669 5
= 23122 1
= 1 148
refl 150
law 23125
subst 23124 150 17 2443 23126
subst 1680 17 150 23127 3962
= 23122 143
+ 51 9148
+ 127 208
+ 142 6
= 1 23132
= 23132 1
+ 142 18007
= 23135 1
+ 51 2487
= 23137 340
refl 12904
law 23139
subst 23138 128 9148 22966 23140
+ 142 340
+ 51 143
= 23142 23143
spec 18246 51 18247
spec 23144 1 23145
subst 23136 12904 23130 23141 23146
= 23132 143
refl 23131
law 23149
subst 23148 208 340 20343 23150
subst 23134 12903 23130 23147 23151
subst 23133 23131 23130 23152 23150
+ 12857 1
+ 12901 5
= 23155 1
+ 12901 1
= 23157 23143
spec 19769 127 19770
spec 23158 1 23159
subst 23156 12904 23130 23141 23160
= 23122 13
refl 773
law 23163
subst 23162 407 12857 18804 23164
subst 23123 23154 23130 23161 23165
subst 23123 23130 23131 23153 23166
subst 23129 208 5 10106 23167
subst 23123 150 17 23128 23168
mp 7186 23121 23169
intro 23170
mp 23120 2443 23171
intro 23172
gen 23173
mp 211 23116 23174
intro 23175
dne 23176
mp 7189 2443 23177
intro 23178
= 127 128
subst 23180 0 1 8233 12630
subst 2442 25 5 2443 23181
mp 37 2443 23182
intro 23183
dne 23184
mp 7189 2443 23185
intro 23186
mp 207 23179 23187
intro 23188
dne 23189
mp 7189 2443 23190
intro 23191
gen 23192
mp 122 2443 23193
intro 23194
dne 23195
intro 23196
intro 23197
gen 23198
gen 23199
mp 226 23115 23200
intro 23201
imp 201 89
= 8 183
imp 23204 89
all 23205
imp 23206 89
imp 23203 23207
all 23208
imp 221 23209
all 23210
imp 112 89
imp 23212 1653
all 23213
ind 221
mp 112 2443 8170
intro 23216
dne 23217
intro 23218
gen 23219
mp 23214 23215 23220
spec 190 1 2443
spec 189 17 23222
spec 22778 1 2443
imp 743 7913
spec 190 17 2443
spec 23225 1 23226
mp 136 23227 2443
subst 7885 208 5 10106 23228
mp 7189 2443 23229
intro 23230
mp 396 23224 23231
mp 388 23223 23232
subst 22192 208 5 10106 23233
mp 7097 2443 23234
intro 23235
gen 23236
mp 211 23116 23237
intro 23238
dne 23239
mp 23207 2443 23240
intro 23241
spec 112 6 2443
subst 22126 0 1 8233 23243
mp 23207 2443 23244
intro 23245
mp 207 23242 23246
intro 23247
dne 23248
intro 23249
gen 23250
intro 23251
gen 23252
mp 23211 23221 23253
mp 222 23202 23254
intro 23255
imp 23069 89
= 6 208
imp 23258 89
all 23259
imp 23260 89
imp 23257 23261
imp 213 23262
all 23263
= 0 208
imp 23265 89
all 23266
imp 23267 89
imp 1502 23268
ind 213
dne 10985
intro 23271
mp 23269 23270 23272
= 208 208
spec 23259 1 2443
refl 208
law 23276
mp 23274 23275 23277
intro 23278
intro 23279
intro 23280
gen 23281
mp 23264 23273 23282
mp 214 23256 23283
intro 23284
mp 201 23101 2443
spec 125 1 2443
spec 124 5 23287
subst 1643 5 1 2443 3800
mp 262 23288 23289
mp 219 23286 23290
mp 15865 15866 23291
intro 23292
intro 23293
gen 23294
gen 23295
mp 205 23285 23296
intro 23297
nz 1
law 23299
= 23067 8659
+ 1 6
= 23302 3749
= 6 0
imp 23303 23304
+ 1 183
= 23306 13
= 183 5
imp 23307 23308
all 23309
spec 46 208 2443
spec 23310 0 23311
spec 23305 5 23312
= 23082 1
= 1 12624
refl 8659
law 23316
subst 23315 8659 5 8661 23317
subst 20283 5 8659 23318 2443
+ 17 18007
= 23320 1
+ 17 340
= 23322 20292
spec 18090 51 18091
spec 23323 1 23324
subst 23321 19255 20280 20290 23325
= 23082 25
subst 23327 208 340 20343 23087
subst 23314 19254 20280 23326 23328
subst 23314 20280 7 20319 23329
subst 23314 7 8659 23319 23330
mp 23301 23313 23331
mp 23069 23300 23332
mp 89 2443 23333
intro 23334
gen 23335
mp 194 2443 23336
intro 23337
dne 23338
intro 23339
gen 23340
mp 197 23298 23341
intro 23342
spec 7948 1 2443
+ 407 5
= 23345 208
= 1 150
refl 25
law 23348
subst 23347 25 5 2443 23349
subst 1643 5 25 23350 3800
= 23345 1
+ 51 42
s 25
s 150
= 1 23355
= 23355 1
+ 42 51
+ 9113 51
= 23359 1
+ 1 12855
spec 19256 17 19258
+ 1 12875
+ 5 12877
= 23364 8
refl 23363
law 23366
subst 23365 12875 12855 12876 23367
+ 9113 1
= 23369 18088
spec 22 17 17797
spec 23370 51 23371
subst 23360 23363 23361 23368 23372
subst 23360 23361 23353 23362 23373
s 42
= 1 23359
+ 42 0
s 23377
+ 9113 0
s 23379
= 23380 208
add0 42
law 23382
refl 23378
law 23384
subst 23381 23377 42 23383 23385
addS 42 0
law 23387
subst 23360 23378 23375 23386 23388
refl 23358
law 23390
subst 23376 23358 23375 23389 23391
= 23355 208
refl 23354
law 23394
subst 23393 25 42 9151 23395
subst 23357 23375 23358 23392 23396
subst 23357 23358 23353 23374 23397
subst 23356 23354 23353 23398 23395
+ 12857 5
= 23400 1
+ 51 150
= 23402 340
refl 20292
law 23404
subst 23403 25 42 9151 23405
= 23154 12904
spec 19769 17 19770
spec 23407 1 23408
subst 23401 20292 23353 23406 23409
= 23345 13
refl 184
law 23412
subst 23411 183 12855 12892 23413
subst 23352 20291 23353 23410 23414
subst 23352 23353 23354 23399 23415
subst 23346 25 5 23351 23416
mp 185 23344 23417
intro 23418
mp 7950 2443 23419
intro 23420
gen 23421
mp 122 2443 23422
intro 23423
dne 23424
intro 23425
gen 23426
gen 23427
mp 191 23343 23428
intro 23429
spec 145 1 2443
+ 128 5
= 23432 18
= 9627 128
= 2487 127
imp 23434 23435
= 2490 8
= 2482 5
imp 23437 23438
all 23439
spec 40 128 2443
spec 23440 17 23441
spec 23436 5 23442
+ 2487 17
= 23444 1
+ 1 9113
+ 148 5
= 1 23447
= 23447 1
+ 2453 5
= 23450 1
+ 5 9148
spec 32 127 18106
+ 17 2487
= 23454 25
refl 18088
law 23456
subst 23455 128 9148 22966 23457
+ 2453 1
+ 17 143
= 23459 23460
spec 17755 127 17756
spec 23461 1 23462
subst 23451 18088 23452 23458 23463
subst 23451 23452 23446 23453 23464
= 23447 13
refl 174
law 23467
subst 23466 150 9113 9437 23468
subst 23449 23369 23446 23465 23469
subst 23448 174 23446 23470 23468
+ 9148 5
+ 22889 17
= 23473 1
+ 1 150
+ 5 148
= 23476 8
refl 23475
law 23478
subst 23477 150 9113 9437 23479
+ 22889 1
= 23481 12907
spec 22 127 17797
spec 23482 5 23483
subst 23474 23475 23446 23480 23484
= 23444 42
refl 23432
law 23487
subst 23486 128 9148 22966 23488
subst 23445 23472 23446 23485 23489
subst 23445 23446 174 23471 23490
subst 23445 174 18 2443 23491
mp 23433 23443 23492
mp 129 23431 23493
intro 23494
mp 147 2443 23495
intro 23496
gen 23497
mp 177 2443 23498
intro 23499
dne 23500
intro 23501
gen 23502
gen 23503
gen 23504
mp 182 23430 23505
intro 23506
= 4346 161
imp 23508 89
all 23509
imp 23510 89
+ 12720 1
= 23512 1159
imp 23513 89
all 23514
imp 23515 89
+ 5946 1449
+ 1159 23517
= 23518 161
spec 23514 23517 2443
+ 2014 64
+ 12720 23521
= 23522 1079
= 1 5132
refl 583
law 23525
subst 23524 583 142 2443 23526
subst 2480 142 583 23527 8075
* 5132 5
+ 2014 23529
+ 12720 23530
* 5132 1
= 23531 23532
= 1 2487
refl 128
law 23535
subst 23534 128 17 2443 23536
subst 1680 17 128 23537 3962
= 23531 1
+ 5946 905
+ 8132 23540
+ 64 23541
* 583 128
* 5132 2487
= 1 23544
= 23544 1
+ 5 303
* 23547 9148
+ 17 620
* 23549 22889
= 23550 1
+ 64 5946
+ 8132 905
+ 23552 23553
+ 5972 2014
+ 958 6706
+ 23555 23556
= 23557 1
+ 5946 23553
+ 64 23559
+ 2014 23556
+ 5972 23561
= 23562 18481
+ 2014 17725
+ 958 19754
= 23564 23565
spec 20741 8132 20742
spec 23566 905 23567
refl 23560
law 23569
subst 23563 23559 23541 23568 23570
+ 23555 1
= 23572 22988
spec 18591 5946 18592
spec 23573 23553 23574
subst 23558 23560 23542 23571 23575
* 5 9148
* 303 9148
+ 23577 23578
* 17 22889
* 620 22889
+ 23580 23581
= 23582 1
+ 23552 23578
+ 23555 23581
= 23585 23572
= 23581 1
+ 1304 1159
+ 4365 12720
= 23589 1
+ 8132 1159
+ 958 12720
= 23592 17725
spec 18315 127 18316
refl 23591
law 23595
subst 23593 1159 905 23594 23596
+ 1 12720
= 23589 23598
refl 23588
law 23600
subst 23599 1304 8132 18317 23601
subst 23590 23591 23553 23597 23602
* 620 8
+ 4365 1575
= 23604 23605
spec 9913 1 9914
spec 23606 127 23607
subst 23587 23588 23553 23603 23608
refl 23584
law 23610
subst 23586 23578 23553 23609 23611
+ 1 23581
= 23582 23613
= 23580 1
+ 59 5946
+ 69 2014
= 23617 20586
refl 23616
law 23619
subst 23618 59 64 5985 23620
spec 17863 1 17864
spec 72 127 23622
subst 23615 23616 23552 23621 23623
refl 23579
law 23625
subst 23614 23577 23552 23624 23626
subst 23583 23584 23554 23612 23627
* 23549 1
+ 70 1575
= 23629 23630
* 150 1
+ 362 59
= 23632 23633
all 23634
spec 80 5 2443
spec 23635 303 23636
spec 23631 9148 23637
subst 23551 23579 23554 23628 23638
subst 23551 23554 23542 23576 23639
* 23547 128
* 23549 2487
= 23642 23629
refl 23641
law 23644
subst 23643 128 9148 22966 23645
* 1 2487
= 23544 23647
spec 9220 5 9221
refl 23543
law 23650
subst 23648 583 23547 23649 23651
subst 23546 23641 23548 23646 23652
subst 23546 23548 23542 23640 23653
subst 23545 23543 23542 23654 23651
+ 8132 5946
+ 64 23656
+ 905 23657
+ 958 2014
+ 5972 23659
+ 6706 23660
= 23661 1
+ 905 23656
+ 64 23663
+ 6706 23659
+ 5972 23665
= 23666 18481
= 23665 1
+ 905 5946
+ 8132 23669
+ 6706 2014
+ 958 23671
= 23672 17725
+ 6706 1
+ 1 6706
= 23674 23675
spec 15 905 2443
spec 23676 5946 23677
refl 23670
law 23679
subst 23673 23669 23540 23678 23680
+ 6706 17725
+ 958 23674
= 23682 23683
+ 6804 8
+ 6804 1
+ 5 23686
= 23685 23687
all 23688
spec 34 905 2443
spec 23689 8132 23690
spec 23684 5946 23691
subst 23668 23670 23541 23681 23692
refl 23664
law 23694
subst 23667 23663 23541 23693 23695
+ 6706 18481
+ 5972 23674
= 23697 23698
spec 23689 64 23690
spec 23699 23656 23700
subst 23662 23664 23542 23696 23701
* 583 1
+ 5946 23703
+ 905 23704
+ 6706 23530
= 23706 23674
= 23530 1
+ 64 8132
+ 5946 23709
+ 5972 958
+ 2014 23711
= 23712 1
+ 5946 8132
+ 64 23714
+ 2014 958
+ 5972 23716
= 23717 18481
spec 20587 8132 20588
refl 23715
law 23720
subst 23718 23714 23656 23719 23721
spec 22989 8132 22990
subst 23713 23715 23657 23722 23723
= 23530 19754
= 23529 1
* 23547 1
* 23549 5
= 23728 1
+ 59 1304
+ 69 4365
= 23731 1
+ 64 1304
+ 5972 4365
= 23734 18481
refl 23733
law 23736
subst 23735 1304 8132 18317 23737
= 23731 9882
refl 23730
law 23740
subst 23739 59 64 5985 23741
subst 23732 23733 23709 23738 23742
spec 23631 1 23637
subst 23729 23730 23709 23743 23744
= 23529 64
refl 23703
law 23747
subst 23746 583 23547 23649 23748
subst 23726 23727 23709 23745 23749
refl 23704
law 23751
subst 23725 23703 23709 23750 23752
subst 23708 23710 23657 23724 23753
refl 23705
law 23755
subst 23707 23704 23657 23754 23756
+ 1 23530
= 23531 23758
+ 1159 23704
refl 23760
law 23761
subst 23759 1159 905 23594 23762
subst 23539 23705 23658 23757 23763
subst 23539 23658 23542 23702 23764
subst 23539 23542 23543 23655 23765
subst 23533 128 17 23538 23766
subst 23523 583 142 23528 23767
mp 23519 23520 23768
intro 23769
mp 23516 2443 23770
intro 23771
gen 23772
mp 131 2443 23773
intro 23774
dne 23775
mp 23511 2443 23776
intro 23777
gen 23778
mp 146 2443 23779
intro 23780
dne 23781
intro 23782
intro 23783
gen 23784
gen 23785
gen 23786
gen 23787
mp 173 23507 23788
intro 23789
+ 12848 1
= 23791 148
imp 23792 89
all 23793
imp 23794 89
+ 1162 1
= 23796 12848
imp 23797 89
all 23798
imp 23799 89
+ 12848 8
= 23801 148
spec 23798 8 2443
+ 1162 18
= 23804 9148
+ 5132 1
= 23804 23806
= 23804 1
+ 5 2448
+ 1 23809
+ 583 128
+ 5132 2487
= 1 23812
= 23812 1
+ 23547 9148
+ 23549 22889
= 23816 1
+ 1 2448
+ 5 23818
spec 32 2448 18106
+ 303 9148
+ 5 23821
+ 620 22889
+ 17 23823
= 23824 25
= 23823 1
+ 1 12848
+ 5 1162
= 23828 8
spec 9220 127 9221
refl 23827
law 23831
subst 23829 12848 2448 23830 23832
+ 627 8
+ 5 2118
= 23834 23835
all 23836
spec 34 303 2443
spec 23837 1 23838
spec 9104 127 23839
subst 23826 23827 23818 23833 23840
refl 23822
law 23842
subst 23825 23821 23818 23841 23843
+ 23549 1
+ 17 1524
= 23845 23846
spec 17755 303 17756
spec 23847 9148 23848
subst 23817 23822 23819 23844 23849
subst 23817 23819 23810 23820 23850
+ 23547 128
+ 23549 2487
= 23853 23845
refl 23852
law 23855
subst 23854 128 9148 22966 23856
+ 1 2487
= 23812 23858
refl 23811
law 23860
subst 23859 583 23547 23649 23861
subst 23814 23852 23815 23857 23862
subst 23814 23815 23810 23851 23863
subst 23813 23811 23810 23864 23861
+ 2448 13
+ 2465 9564
= 23867 1
+ 1 23547
+ 127 23869
+ 5 23549
+ 142 23871
= 23872 1
+ 127 23547
+ 1 23874
+ 142 23549
+ 5 23876
= 23877 8
+ 142 25
= 23879 23460
spec 18246 5 18247
spec 23880 303 23881
refl 23875
law 23883
subst 23878 23874 23809 23882 23884
spec 12908 23547 18254
subst 23873 23875 23810 23885 23886
+ 303 13
+ 127 23888
+ 620 9564
+ 142 23890
= 23891 143
= 23890 1
+ 1 583
+ 5 5132
= 23895 8
refl 23894
law 23897
subst 23896 583 23547 23649 23898
spec 9104 5 23839
subst 23893 23894 23869 23899 23900
refl 23889
law 23902
subst 23892 23888 23869 23901 23903
+ 142 1524
= 2471 23905
= 9638 18243
all 23907
spec 23 127 2443
spec 23908 303 23909
spec 23906 13 23910
subst 23868 23889 23870 23904 23911
subst 23868 23870 23810 23887 23912
+ 2448 8
+ 2465 18
= 23915 2471
refl 23914
law 23917
subst 23916 8 13 9590 23918
+ 1 18
= 23804 23920
refl 23801
law 23922
subst 23921 12848 2448 23830 23923
subst 23808 23914 23866 23919 23924
subst 23808 23866 23810 23913 23925
subst 23808 23810 23811 23865 23926
subst 23807 128 17 23538 23927
subst 23805 583 142 23528 23928
mp 23802 23803 23929
intro 23930
mp 23800 2443 23931
intro 23932
gen 23933
mp 131 2443 23934
intro 23935
dne 23936
mp 23795 2443 23937
intro 23938
gen 23939
mp 146 2443 23940
intro 23941
dne 23942
intro 23943
intro 23944
gen 23945
gen 23946
gen 23947
gen 23948
mp 160 23790 23949
intro 23950
= 12906 17
spec 7931 8 2443
+ 303 18
= 23954 1
= 23954 13
= 1 2482
subst 23957 2487 127 2443 15450
refl 127
law 23959
subst 6439 127 2487 23958 23960
+ 1 22889
+ 2482 5
= 1 23963
= 23963 1
+ 15630 5
= 23966 1
+ 5 8061
spec 32 142 18106
+ 17 583
= 23970 25
spec 8861 1 8862
refl 12907
law 23973
subst 23971 143 8061 23972 23974
+ 15630 1
+ 17 1365
= 23976 23977
spec 17755 142 17756
spec 23978 1 23979
subst 23967 12907 23968 23975 23980
subst 23967 23968 23962 23969 23981
= 23963 13
spec 8861 5 8862
refl 9627
law 23985
subst 23983 2487 22889 23984 23986
subst 23965 23481 23962 23982 23987
subst 23964 9627 23962 23988 23986
+ 142 13
+ 303 9564
= 23991 1
+ 5 2482
= 23993 8
refl 23858
law 23995
subst 23994 2487 22889 23984 23996
spec 9105 1 9106
spec 18245 5 23998
subst 23992 23858 23962 23997 23999
= 23954 1365
refl 12906
law 24002
subst 24001 8 13 9590 24003
subst 23955 23990 23962 24000 24004
subst 23955 23962 9627 23989 24005
subst 23956 2487 127 23961 24006
subst 23955 128 17 23538 24007
mp 23952 23953 24008
intro 24009
mp 7933 2443 24010
intro 24011
gen 24012
mp 131 2443 24013
intro 24014
dne 24015
mp 1350 2443 24016
intro 24017
gen 24018
mp 131 2443 24019
intro 24020
dne 24021
intro 24022
intro 24023
gen 24024
gen 24025
gen 24026
mp 141 23951 24027
intro 24028
= 8659 1
spec 121 0 2443
= 12624 1
subst 24032 5 1 2443 8661
mp 24030 24031 24033
intro 24034
intro 24035
gen 24036
gen 24037
mp 126 24029 24038
intro 24039
= 20325 208
spec 115 51 2443
= 1 6
subst 24043 208 340 20343 23277
subst 20329 340 208 24044 20327
mp 24041 24042 24045
intro 24046
gen 24047
mp 118 24040 24048
intro 24049
spec 110 1 2443
mp 3 24051 7743
intro 24052
gen 24053
mp 113 24050 24054
intro 24055
= 3749 1
spec 105 0 2443
mp 24057 24058 20333
intro 24059
gen 24060
mp 108 24056 24061
intro 24062
* 1 0
= 24064 0
spec 100 0 2443
mul0 1
law 24067
mp 24065 24066 24068
intro 24069
gen 24070
mp 103 24063 24071
intro 24072
spec 95 1 2443
mp 56 24074 18378
intro 24075
gen 24076
mp 98 24073 24077
intro 24078
spec 90 51 2443
mp 53 24080 17907
intro 24081
gen 24082
mp 93 24079 24083
intro 24084
* 69 208
* 17 236
= 24086 24087
imp 84 24088
all 24089
* 59 0
* 5 24064
= 24091 24092
ind 84
* 69 0
= 24095 1
= 4106 70
= 1 4179
refl 24064
law 24099
subst 24098 24064 0 24068 24100
refl 4179
law 24102
subst 24097 0 24064 24101 24103
= 1 4106
subst 24105 4179 0 4194 24103
subst 3720 4179 24092 24104 24106
mul0 59
law 24108
subst 24096 0 24092 24107 24109
mp 24093 24094 24110
* 457 6
= 24112 1
+ 82 69
* 457 5
+ 24115 457
= 24116 1
+ 83 69
+ 20982 457
= 24119 1
+ 59 5
* 17 24121
+ 69 17
* 127 24123
= 24124 362
= 1 22863
mulS 5 1
law 24127
refl 236
law 24129
subst 24126 236 24121 24128 24130
refl 24122
law 24132
subst 24125 24121 236 24131 24133
= 1 24124
* 127 1666
+ 20982 362
= 24136 24137
spec 18656 59 18657
spec 24138 5 24139
subst 24135 24122 24118 24140 24133
subst 24120 24122 24087 24134 24141
= 24116 20096
refl 24114
law 24144
subst 24143 82 83 2443 24145
subst 24117 24118 24087 24142 24146
mulS 69 1
law 24148
subst 24113 24114 24087 24147 24149
intro 24150
gen 24151
mp 24090 24111 24152
gen 24153
gen 24154
mp 87 24085 24155
intro 24156
* 246 5
= 24158 1
* 1 18
* 5 246
= 24161 1
+ 1400 64
+ 5946 5972
= 24164 1
+ 70 64
+ 163 5972
= 24167 2393
spec 66 1 2443
spec 65 5 24169
refl 24166
law 24171
subst 24168 64 59 24170 24172
= 24164 22942
spec 65 17 24169
refl 24163
law 24176
subst 24174 1400 70 24175 24177
subst 24165 24166 77 24173 24178
* 5 128
+ 5946 59
= 24180 24181
spec 73 17 17899
spec 24182 5 24183
subst 24162 24163 77 24179 24184
* 246 1
* 1 246
= 24186 24187
spec 66 18 2443
spec 24188 1 24189
subst 24159 24160 77 24185 24190
gen 24191
gen 24192
gen 24193
mp 81 24157 24194
intro 24195
* 17 23067
+ 69 235
= 24197 24198
imp 72 24199
all 24200
* 5 3749
+ 59 4179
= 24202 24203
ind 72
* 17 8659
= 24206 1
= 69 1
+ 59 0
+ 69 0
= 24210 1666
refl 24209
law 24212
subst 24211 0 4179 24106 24213
= 1 24210
add0 59
law 24216
subst 24215 24209 59 24217 24213
subst 24208 24209 24203 24214 24218
= 24206 70
refl 24202
law 24221
subst 24220 3749 1 20333 24222
subst 24207 59 24203 24219 24223
mp 24204 24205 24224
* 127 23082
= 24226 1
* 17 9
* 127 23080
= 24229 1
+ 68 17
* 127 18
+ 24232 127
= 24233 1
+ 71 17
+ 457 163
+ 24236 127
= 24237 1
+ 70 17
+ 69 24239
+ 163 127
+ 457 24241
= 24242 1860
mulS 17 1
law 24244
subst 22784 235 24239 24245 22786
refl 24240
law 24247
subst 24243 24239 235 24246 24248
+ 24236 1
+ 457 2393
= 24250 24251
+ 4328 1
+ 1891 8
= 24253 24254
all 24255
spec 23 69 2443
spec 24256 70 24257
spec 24252 17 24258
subst 24238 24240 24198 24249 24259
= 24233 9148
refl 24231
law 24262
subst 24261 68 71 2443 24263
subst 24234 24235 24198 24260 24264
mulS 17 8
law 24266
subst 24230 24231 24198 24265 24267
= 24226 362
refl 24197
law 24270
subst 24269 23067 9 23085 24271
subst 24227 24228 24198 24268 24272
intro 24273
gen 24274
mp 24201 24225 24275
gen 24276
gen 24277
mp 75 24196 24278
intro 24279
= 236 21834
imp 65 24281
all 24282
= 24064 48
ind 65
= 4179 1
subst 4518 48 0 4516 4520
subst 24286 0 48 24287 24068
mp 24284 24285 24288
= 22863 1
= 24123 1
+ 64 5
* 6 17
= 1 24293
spec 62 1 2443
spec 61 5 24295
refl 21834
law 24297
subst 24294 21834 24292 24296 24298
= 24123 42
refl 24121
law 24301
subst 24300 59 64 2443 24302
subst 24291 24292 21834 24299 24303
subst 24290 24121 21834 24304 24128
intro 24305
gen 24306
mp 24283 24289 24307
gen 24308
mp 67 24280 24309
intro 24310
* 6 208
+ 236 208
= 24312 24313
imp 61 24314
all 24315
+ 24064 0
= 21952 24317
ind 61
= 21956 1
= 1 4180
add0 24064
law 24322
refl 24317
law 24324
subst 24321 24317 24064 24323 24325
subst 3720 24064 24317 24326 24101
subst 24320 0 24317 24327 21960
mp 24318 24319 24328
* 183 6
= 24330 1
+ 7963 183
= 24332 1
+ 60 6
+ 69 5
+ 24335 183
= 24336 1
+ 60 5
s 24338
+ 24335 17
s 24340
= 24341 1
+ 24121 1
s 24343
+ 24123 5
s 24345
= 24346 1
+ 24121 208
+ 24123 6
= 24349 23302
refl 24348
law 24351
subst 24350 24121 236 24131 24352
= 1 24349
addS 24121 1
law 24355
subst 24354 24348 24344 24356 24352
subst 24347 24348 24313 24353 24357
= 24341 208
+ 24335 1
+ 1666 5
= 24360 24361
+ 553 1
+ 1860 5
= 24363 24364
all 24365
spec 29 59 2443
spec 24366 1 24367
spec 24362 5 24368
refl 24339
law 24370
subst 24359 24338 24343 24369 24371
subst 24342 24344 24313 24358 24372
addS 60 5
law 24374
subst 24337 24339 24313 24373 24375
= 24332 23306
subst 24377 58 60 2443 22080
subst 24333 24334 24313 24376 24378
mulS 6 1
law 24380
subst 24331 22078 24313 24379 24381
intro 24382
gen 24383
mp 24316 24329 24384
gen 24385
mp 63 24311 24386
intro 24387
* 51 208
= 24389 208
imp 56 24390
all 24391
* 51 0
= 24393 0
ind 56
mul0 51
law 24396
mp 24394 24395 24397
* 51 6
= 24399 1
+ 55 51
+ 269 51
= 24402 1
+ 55 0
s 24404
+ 269 0
s 24406
= 24407 1
s 55
= 270 208
refl 24409
law 24411
subst 24410 55 1 2443 24412
= 24407 208
add0 55
law 24415
refl 24405
law 24417
subst 24414 24404 55 24416 24418
subst 24408 24409 208 24413 24419
addS 55 0
law 24421
subst 24403 24405 208 24420 24422
mulS 51 1
law 24424
subst 24400 24401 208 24423 24425
intro 24426
gen 24427
mp 24392 24398 24428
mp 57 24388 24429
intro 24430
= 17847 1
+ 24064 1
+ 4179 5
= 24434 1
= 24434 13
refl 24433
law 24437
subst 24436 24064 0 24068 24438
subst 24435 2 1 7743 24439
mulS 1 0
law 24441
subst 24432 24433 1 24440 24442
gen 24443
mp 54 24431 24444
intro 24445
* 0 208
= 24447 0
imp 49 24448
all 24449
* 0 0
= 24451 0
ind 49
mul0 0
law 24454
mp 24452 24453 24455
* 0 6
= 24457 1
+ 48 0
+ 4517 0
= 24460 1
add0 48
law 24462
subst 24461 48 0 2443 24463
mulS 0 1
law 24465
subst 24458 24459 0 24464 24466
intro 24467
gen 24468
mp 24450 24456 24469
mp 50 24446 24470
intro 24471
= 128 25
imp 24473 4326
= 143 8
imp 24475 2447
all 24476
spec 40 17 2443
spec 24477 5 24478
spec 24474 1 24479
= 150 1
= 9113 1
spec 14 5 20326
subst 24482 13 8 24483 2443
subst 24481 42 8 24484 9151
mp 36 24480 24485
intro 24486
gen 24487
gen 24488
gen 24489
mp 47 24472 24490
intro 24491
+ 17 208
= 24493 23067
imp 24494 37
imp 38 24495
all 24496
= 8659 3749
imp 24498 119
ind 38
subst 24032 3749 1 20333 2443
subst 1906 8659 1 24501 23318
intro 24502
mp 24499 24500 24503
= 23354 9
inj 25 8
law 24506
+ 127 6
= 24508 1
subst 24509 23067 9 23085 2443
= 1 24508
addS 17 1
law 24512
refl 24493
law 24514
subst 24511 24493 23354 24513 24515
subst 23357 24493 9 24510 24516
mp 24505 24507 24517
mp 36 2443 24518
intro 24519
intro 24520
gen 24521
mp 24497 24504 24522
gen 24523
gen 24524
mp 41 24492 24525
intro 24526
+ 127 18
= 24528 1
+ 246 5
= 24530 1
+ 9564 1
+ 9687 1
= 24533 18508
spec 17755 17 17756
spec 24534 1 24535
= 24530 13
spec 9149 5 9150
refl 19
law 24539
subst 24537 18 9564 24538 24540
subst 24531 24532 31 24536 24541
= 1 24530
= 253 18507
spec 12925 5 12926
spec 24544 1 24545
subst 24543 19 20 24546 24540
subst 24529 19 31 24542 24547
gen 24548
gen 24549
gen 24550
mp 35 24527 24551
intro 24552
+ 17 13
+ 150 17
= 1 24555
spec 12925 1 12926
spec 17754 5 24557
refl 26
law 24559
subst 24556 26 24554 24558 24560
= 24528 128
refl 20
law 24563
subst 24562 8 13 9590 24564
subst 24529 24554 26 24561 24565
subst 24531 20 26 24566 24546
gen 24567
gen 24568
gen 24569
mp 30 24553 24570
intro 24571
+ 18 208
+ 17 23067
= 24573 24574
imp 21 24575
all 24576
+ 8 0
+ 5 3749
= 24578 24579
ind 21
+ 18 0
= 24582 1
= 18 25
= 1 8659
refl 3749
law 24586
subst 24585 3749 1 20333 24587
refl 8
law 24589
subst 24584 1 3749 24588 24590
add0 8
law 24592
subst 24583 8 24579 24591 24593
mp 24580 24581 24594
+ 246 6
= 24596 1
s 19
s 24530
= 24599 1
s 20
s 24528
= 24602 1
+ 17 9
+ 127 23080
= 24605 128
refl 24604
law 24607
subst 24606 9 23067 23088 24608
= 1 24605
addS 17 8
law 24611
subst 24610 24604 24601 24612 24608
subst 24603 24604 24574 24609 24613
= 24599 208
refl 24598
law 24616
subst 24615 19 20 2443 24617
subst 24600 24601 24574 24614 24618
addS 18 1
law 24620
subst 24597 24598 24574 24619 24621
intro 24622
gen 24623
mp 24577 24595 24624
gen 24625
gen 24626
mp 24 24572 24627
intro 24628
= 23067 20275
imp 14 24630
all 24631
= 3749 2
ind 14
= 1 9628
refl 2
law 24636
subst 24635 2 1 7743 24637
subst 24030 1 2 24638 20333
mp 24633 24634 24639
s 13
= 1 20278
spec 11 1 2443
spec 10 5 24643
subst 24642 20275 24641 24644 20345
= 23080 208
refl 9
law 24647
subst 24646 8 13 2443 24648
subst 23081 24641 20275 24645 24649
subst 23314 9 20275 24650 23085
intro 24651
gen 24652
mp 24632 24640 24653
gen 24654
mp 16 24629 24655
intro 24656
+ 6 208
s 23067
= 24658 24659
imp 10 24660
all 24661
+ 208 0
= 24663 20330
ind 10
+ 6 0
= 24666 1
subst 23258 1 3749 24588 23277
add0 208
law 24669
subst 24667 208 20330 24668 24670
mp 24664 24665 24671
+ 183 6
= 24673 1
s 7
s 20281
= 24676 1
s 9
s 23080
= 24679 208
refl 24678
law 24681
subst 24680 9 23067 23088 24682
= 24676 208
refl 24675
law 24685
subst 24684 7 9 2443 24686
subst 24677 24678 24659 24683 24687
addS 6 1
law 24689
subst 24674 24675 24659 24688 24690
intro 24691
gen 24692
mp 24662 24672 24693
gen 24694
mp 12 24657 24695
intro 24696
+ 0 208
= 24698 208
imp 3 24699
all 24700
= 4189 0
ind 3
mp 24702 24703 4191
+ 0 6
= 24705 1
s 2
s 9628
= 24708 208
refl 24707
law 24710
subst 24709 2 1 2443 24711
addS 0 1
law 24713
subst 24706 24707 208 24712 24714
intro 24715
gen 24716
mp 24701 24704 24717
mp 4 24697 24718"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 9 result13
    (link Peanis.Theory.pa target part13.rest 7 result14
    (link Peanis.Theory.pa target part14.rest 6 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n2 = 0) → (n3 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((((n2 * n3) + n8) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n8 : Nat, ((((((∀ n9 : Nat, (((n0 + n9) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → (((((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 * n8) = n3) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n9 : Nat, (((n0 * n9) = n8) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, ((((((∀ n9 : Nat, (((n0 + n9) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 * n8) = n1) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n9 : Nat, (((n0 * n9) = n8) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, ((((((∀ n9 : Nat, (((n0 + n9) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 * n8) = n2) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n9 : Nat, (((n0 * n9) = n8) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, (((n6 + n8) = n5) → False)) → False) → ((n6 + n7) = n5)) → ((((∀ n8 : Nat, (((n5 + n8) = n6) → False)) → False) → (n7 = 0)) → False)) → False) → (n4 = n7)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n2)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) ∧ (((n2 * n3) + n8) = n1))))) → ((∃ n8 : Nat, (((∃ n9 : Nat, ((n0 + n9) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n9)))))))) ∧ ((n9 * n8) = n3))) ∧ ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n0)) → (((n3 = 0) → False) → ((∃ n9 : Nat, ((n0 * n9) = n8)) → False))))))) → ((∃ n8 : Nat, (((∃ n9 : Nat, ((n0 + n9) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)))))))) ∧ ((n9 * n8) = n1))) ∧ ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n0)) → (((n1 = 0) → False) → ((∃ n9 : Nat, ((n0 * n9) = n8)) → False))))))) → ((∃ n8 : Nat, (((∃ n9 : Nat, ((n0 + n9) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n2 = 0) → (n6 = 0)) ∧ ((∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ ((n9 * n8) = n2))) ∧ ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n0)) → (((n2 = 0) → False) → ((∃ n9 : Nat, ((n0 * n9) = n8)) → False))))))) → ((((∃ n8 : Nat, ((n6 + n8) = n5)) → ((n6 + n7) = n5)) ∧ ((∃ n8 : Nat, ((n5 + n8) = n6)) → (n7 = 0))) → (n4 = n7)))))))))))))))) :=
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
