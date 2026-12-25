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
= 12 5
imp 27 7
all 28
imp 29 7
imp 30 18
imp 17 31
all 32
v n2
* 34 3
= 35 11
imp 36 7
all 37
imp 38 7
= 13 0
= 34 0
imp 40 41
+ 1 3
v n5
= 43 44
imp 45 7
all 46
imp 47 7
s 11
+ 49 3
v n6
= 50 51
imp 52 7
all 53
imp 54 7
* 44 5
+ 56 3
= 57 13
imp 58 7
imp 55 59
imp 60 7
imp 61 7
all 62
imp 63 7
imp 48 64
imp 65 7
imp 42 66
imp 67 7
v n7
+ 69 3
= 70 1
imp 71 7
all 72
imp 73 7
imp 74 41
= 5 0
imp 76 41
* 1 11
s 78
= 4 79
imp 80 7
all 81
imp 82 7
* 3 79
+ 84 1
= 34 85
imp 86 7
all 87
imp 88 7
imp 89 7
imp 83 90
imp 91 7
s 34
+ 93 3
v n8
= 94 95
imp 96 7
all 97
imp 98 7
* 93 5
s 100
= 50 101
imp 102 7
all 103
imp 104 7
* 3 101
+ 106 11
= 13 107
imp 108 7
all 109
imp 110 7
imp 111 7
imp 105 112
imp 113 7
v n12
* 11 115
s 116
+ 117 3
s 93
* 119 5
s 120
= 118 121
imp 122 7
all 123
imp 124 7
* 3 121
+ 126 116
= 13 127
imp 128 7
all 129
imp 130 7
imp 131 7
imp 125 132
imp 133 7
imp 114 134
imp 99 135
all 136
all 137
s 5
+ 139 3
s 51
* 141 11
s 142
= 140 143
imp 144 7
all 145
imp 146 7
* 3 143
+ 148 5
= 34 149
imp 150 7
all 151
imp 152 7
imp 153 7
imp 147 154
imp 155 7
imp 156 7
imp 138 157
imp 158 7
imp 159 7
imp 92 160
imp 161 7
imp 162 7
all 163
imp 164 7
imp 165 7
all 166
imp 167 7
* 3 11
= 169 13
imp 170 7
imp 168 171
imp 172 7
imp 173 7
all 174
imp 175 7
= 4 69
imp 177 7
all 178
imp 179 7
imp 76 7
* 69 3
= 182 11
imp 183 7
all 184
imp 185 7
imp 186 7
imp 181 187
imp 180 188
imp 189 7
imp 176 190
imp 191 7
imp 192 7
imp 77 193
imp 194 7
imp 195 7
imp 75 196
imp 197 7
imp 198 7
all 199
imp 200 7
= 11 0
imp 74 202
imp 40 202
= 94 69
imp 205 7
all 206
imp 207 7
imp 208 135
all 209
all 210
s 44
* 212 11
s 213
= 140 214
imp 215 7
all 216
imp 217 7
* 3 214
+ 219 5
= 34 220
imp 221 7
all 222
imp 223 7
imp 224 7
imp 218 225
imp 226 7
imp 227 7
imp 211 228
imp 229 7
imp 230 7
imp 92 231
imp 232 7
imp 233 7
all 234
imp 235 7
imp 236 7
all 237
imp 238 7
= 169 44
imp 240 7
imp 239 241
imp 242 7
imp 243 7
all 244
imp 245 7
imp 40 7
imp 247 187
imp 180 248
imp 249 7
imp 246 250
imp 251 7
imp 252 7
imp 204 253
imp 254 7
imp 255 7
imp 203 256
imp 257 7
imp 258 7
all 259
imp 260 7
= 11 3
imp 261 262
imp 201 263
imp 68 264
all 265
all 266
all 267
imp 39 268
imp 33 269
imp 26 270
all 271
all 272
all 273"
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
imp 188 123
all 246
all 247
s 51
+ 249 1
* 51 5
s 251
= 250 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 51
= 17 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
= 184 0
imp 266 89
all 267
imp 268 89
* 183 127
s 270
= 7 271
imp 272 89
all 273
imp 274 89
* 1 271
+ 276 5
= 142 277
imp 278 89
all 279
imp 280 89
imp 281 89
imp 275 282
imp 283 89
v n5
* 5 285
s 286
+ 287 1
s 183
* 289 127
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 286
= 142 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 284 304
imp 269 305
all 306
all 307
imp 265 89
imp 308 309
imp 310 89
imp 311 89
imp 265 312
imp 313 89
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
s 142
+ 322 1
= 323 127
imp 324 89
all 325
imp 326 89
+ 51 1
= 328 17
imp 329 89
all 330
imp 331 89
s 161
+ 333 1
= 334 163
imp 335 89
all 336
imp 337 89
imp 123 338
imp 332 339
imp 327 340
all 341
all 342
all 343
all 344
= 7 17
imp 346 89
all 347
imp 348 89
imp 215 349
all 350
all 351
= 328 6
imp 353 89
all 354
imp 355 89
all 356
= 328 5
imp 358 89
all 359
imp 360 89
= 328 69
imp 362 89
all 363
imp 364 89
imp 361 365
imp 332 366
all 367
all 368
* 127 1
= 370 17
imp 371 89
all 372
imp 373 89
= 370 69
imp 375 89
all 376
imp 377 89
imp 374 378
all 379
all 380
all 381
= 25 69
imp 383 89
all 384
imp 385 89
imp 361 386
all 387
all 388
= 8 127
imp 390 89
all 391
imp 392 89
= 59 17
imp 394 89
all 395
imp 396 89
imp 393 397
imp 361 398
all 399
imp 136 89
imp 400 401
imp 402 89
imp 403 89
imp 361 404
imp 405 89
imp 406 89
all 407
imp 408 89
all 409
all 410
s 127
= 7 412
imp 413 89
all 414
imp 415 89
* 412 1
+ 417 5
= 418 17
imp 419 89
all 420
imp 421 89
imp 422 89
imp 416 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
* 271 1
+ 431 5
= 432 142
imp 433 89
all 434
imp 435 89
imp 436 89
imp 275 437
imp 438 89
imp 439 284
all 440
all 441
all 442
all 443
imp 284 89
all 445
imp 446 89
all 447
all 448
all 449
imp 361 212
all 451
* 5 5
* 5 453
s 454
= 58 455
imp 456 89
all 457
imp 458 89
imp 361 459
all 460
* 127 17
* 462 59
* 163 70
= 463 464
all 465
all 466
all 467
all 468
= 328 142
imp 470 89
all 471
imp 472 89
= 8 142
imp 474 89
all 475
imp 476 89
= 59 285
imp 478 89
all 479
imp 480 89
imp 477 481
imp 361 482
all 483
= 25 127
imp 485 89
all 486
imp 487 89
* 183 285
s 489
* 490 5
* 412 285
s 492
* 493 1
s 494
= 491 495
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 349 502
imp 488 503
imp 484 504
imp 473 505
all 506
all 507
all 508
all 509
s 70
* 5 511
+ 512 1
* 17 513
s 514
s 69
* 516 511
= 515 517
all 518
all 519
all 520
= 59 127
imp 522 89
all 523
imp 524 89
imp 219 525
imp 361 526
all 527
= 7 127
imp 529 89
all 530
imp 531 89
* 6 142
s 533
* 534 1
* 412 142
s 536
* 537 17
s 538
= 535 539
imp 540 89
all 541
imp 542 89
imp 532 543
all 544
imp 545 89
all 546
imp 547 89
imp 528 548
imp 332 549
all 550
all 551
s 417
+ 462 5
* 553 554
+ 17 555
* 1 554
+ 557 17
* 558 412
+ 559 5
= 556 560
all 561
all 562
all 563
all 564
= 184 537
imp 566 89
all 567
imp 568 89
* 1 537
+ 570 17
= 285 571
imp 572 89
all 573
imp 574 89
imp 575 89
imp 569 576
imp 577 89
* 537 1
= 579 5
imp 580 89
all 581
imp 582 89
+ 285 5
= 584 571
imp 585 89
all 586
imp 587 89
imp 588 89
imp 569 589
imp 590 89
imp 583 591
imp 578 592
all 593
all 594
all 595
all 596
all 597
= 328 127
imp 599 89
all 600
imp 601 89
= 59 142
imp 603 89
all 604
imp 605 89
imp 393 606
imp 361 607
all 608
= 5 571
imp 610 89
all 611
imp 612 89
imp 613 89
imp 569 614
imp 615 89
= 184 285
imp 617 89
all 618
imp 619 89
v n6
* 183 621
s 622
= 7 623
imp 624 89
all 625
imp 626 89
v n7
* 1 623
+ 629 5
= 628 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 627 635
imp 636 89
= 127 630
imp 638 89
all 639
imp 640 89
imp 641 89
imp 627 642
imp 643 89
imp 637 644
imp 620 645
all 646
all 647
imp 648 89
imp 616 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 393 654
imp 609 655
imp 602 656
all 657
all 658
all 659
all 660
imp 284 477
all 662
all 663
all 664
all 665
s 285
= 323 667
imp 668 89
all 669
imp 670 89
* 322 5
+ 672 127
= 673 285
* 322 1
+ 675 17
= 676 285
imp 677 219
imp 674 678
imp 671 679
all 680
all 681
all 682
all 683
all 684
all 685
= 184 412
imp 687 89
all 688
imp 689 89
+ 417 17
= 691 142
imp 692 89
all 693
imp 694 89
imp 695 89
imp 690 696
imp 697 89
= 418 142
imp 699 89
all 700
imp 701 89
imp 702 89
imp 416 703
imp 704 89
imp 705 119
imp 698 706
all 707
all 708
all 709
all 710
imp 284 439
all 712
all 713
all 714
all 715
= 7 537
imp 717 89
all 718
imp 719 89
+ 570 5
= 285 721
imp 722 89
all 723
imp 724 89
imp 725 89
imp 720 726
imp 727 89
imp 728 119
imp 578 729
all 730
all 731
all 732
all 733
all 734
= 143 5
imp 736 89
all 737
imp 738 89
* 183 142
s 740
= 7 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 5
= 127 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
imp 637 754
imp 620 755
all 756
all 757
imp 758 89
all 759
imp 760 89
imp 739 761
imp 400 762
imp 361 763
all 764
all 765
all 766
all 767
+ 412 1
s 672
= 769 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 127
= 17 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
= 184 621
imp 784 89
all 785
imp 786 89
* 183 628
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n8
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 284
imp 787 804
all 805
all 806
imp 807 89
imp 783 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
all 816
all 817
all 818
all 819
* 183 794
s 821
= 7 822
imp 823 89
all 824
imp 825 89
v n9
* 1 822
+ 828 5
= 827 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 826 834
imp 835 89
imp 836 637
imp 620 837
all 838
all 839
= 184 127
imp 841 89
all 842
imp 843 89
= 285 747
imp 845 89
all 846
imp 847 89
imp 848 89
imp 745 849
imp 850 89
imp 851 637
imp 844 852
imp 840 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
* 5 628
s 862
+ 863 1
= 864 291
imp 865 89
all 866
imp 867 89
+ 296 862
= 142 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 868 874
imp 875 89
imp 284 876
imp 787 877
all 878
all 879
imp 783 89
imp 880 881
imp 882 89
imp 883 89
imp 265 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
s 621
= 184 893
imp 894 89
all 895
imp 896 89
imp 897 877
all 898
all 899
* 127 285
s 901
+ 902 1
s 322
* 904 5
s 905
= 903 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 901
= 17 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
imp 919 89
imp 900 920
imp 921 89
imp 922 89
imp 265 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 892 931
all 932
all 933
all 934
= 143 51
imp 936 89
all 937
imp 938 89
= 5 0
imp 939 940
= 17 0
imp 942 940
= 184 628
imp 944 89
all 945
imp 946 89
* 5 827
s 948
+ 949 1
= 950 291
imp 951 89
all 952
imp 953 89
+ 296 948
= 142 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 284 962
imp 947 963
all 964
all 965
* 667 5
s 967
= 769 968
imp 969 89
all 970
imp 971 89
* 1 968
+ 973 127
= 17 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 972 979
imp 980 89
imp 981 89
imp 966 982
imp 983 89
imp 984 89
imp 265 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
= 64 127
imp 994 89
imp 993 995
imp 996 89
imp 997 89
all 998
imp 999 89
= 250 142
imp 1001 89
all 1002
imp 1003 89
imp 942 89
* 142 1
= 1006 5
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1005 1011
imp 1004 1012
imp 1013 89
imp 1000 1014
imp 1015 89
imp 1016 89
imp 943 1017
imp 1018 89
imp 1019 89
imp 941 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
all 1028
all 1029
imp 488 216
imp 132 206
imp 1032 89
imp 1031 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
all 1038
all 1039
+ 127 17
= 128 1041
imp 1042 89
all 1043
imp 1044 89
= 25 18
imp 1045 1046
+ 1041 1
= 1048 127
imp 1049 89
all 1050
imp 1051 89
imp 1052 206
imp 1053 89
imp 1047 1054
imp 1055 89
= 1 5
imp 1056 1057
all 1058
all 1059
all 1060
imp 892 89
all 1062
imp 1063 89
all 1064
all 1065
= 70 5
imp 1067 89
all 1068
imp 1069 89
= 370 5
imp 1071 89
all 1072
imp 1073 89
imp 1070 1074
imp 374 1075
all 1076
all 1077
all 1078
* 5 621
s 1080
+ 1081 1
= 1082 291
imp 1083 89
all 1084
imp 1085 89
+ 296 1080
= 142 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1086 1092
imp 1093 89
imp 284 1094
imp 269 1095
all 1096
all 1097
= 769 252
imp 1099 89
all 1100
imp 1101 89
+ 257 127
= 17 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 1102 1108
imp 1109 89
imp 1110 89
imp 1098 1111
imp 1112 89
imp 1113 89
imp 265 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
= 1 51
imp 1122 1123
all 1124
all 1125
= 769 906
imp 1127 89
all 1128
imp 1129 89
+ 911 127
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1130 1136
imp 1137 89
imp 1138 89
imp 900 1139
imp 1140 89
imp 1141 89
imp 265 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
* 5 794
s 1151
+ 1152 1
= 1153 291
imp 1154 89
all 1155
imp 1156 89
+ 296 1151
= 142 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1157 1163
imp 1164 89
imp 284 1165
imp 947 1166
all 1167
all 1168
imp 1169 982
imp 1170 89
imp 1171 89
imp 265 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
* 1 127
= 5 1181
imp 1182 89
imp 1180 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1150 1188
all 1189
all 1190
all 1191
= 323 968
imp 1193 89
all 1194
imp 1195 89
+ 973 142
= 17 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1196 1202
imp 1203 89
imp 1204 89
imp 1169 1205
imp 1206 89
imp 1207 89
imp 265 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1180 119
imp 1216 1217
all 1218
all 1219
all 1220
all 1221
imp 787 963
all 1223
all 1224
imp 1225 881
imp 1226 89
imp 1227 89
imp 265 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
+ 794 621
= 184 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 963
all 1242
all 1243
* 285 127
s 1245
+ 1246 1
+ 621 142
s 1248
* 1249 5
s 1250
= 1247 1251
imp 1252 89
all 1253
imp 1254 89
* 1 1251
+ 1256 1245
= 17 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1255 1262
imp 1263 89
imp 1264 89
imp 1244 1265
imp 1266 89
imp 1267 89
imp 265 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1236 1276
all 1277
all 1278
imp 892 1279
all 1280
all 1281
all 1282
= 184 794
imp 1284 89
all 1285
imp 1286 89
imp 1287 963
all 1288
all 1289
* 893 5
s 1291
= 323 1292
imp 1293 89
all 1294
imp 1295 89
* 1 1292
+ 1297 142
= 17 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1296 1303
imp 1304 89
imp 1305 89
imp 1290 1306
imp 1307 89
imp 1308 89
imp 265 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 993 1070
imp 1317 1318
imp 147 1319
all 1320
all 1321
all 1322
all 1323
all 1324
* 462 1
= 1326 163
imp 1327 89
all 1328
imp 1329 89
imp 1330 1070
imp 1005 1331
all 1332
all 1333
all 1334
= 250 285
imp 1336 89
all 1337
imp 1338 89
v n10
* 5 1340
s 1341
+ 1342 1
= 1343 291
imp 1344 89
all 1345
imp 1346 89
+ 296 1341
= 142 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1347 1353
imp 1354 89
imp 284 1355
imp 947 1356
all 1357
all 1358
imp 1359 982
imp 1360 89
imp 1361 89
imp 265 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 994
all 1371
* 285 1
= 1373 5
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
= 184 827
imp 1379 89
all 1380
imp 1381 89
imp 1382 1356
all 1383
all 1384
s 628
* 1386 5
s 1387
= 769 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 127
= 17 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
imp 1401 89
imp 1385 1402
imp 1403 89
imp 1404 89
imp 265 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 606
all 1414
= 143 17
imp 1416 89
all 1417
imp 1418 89
imp 1415 1419
imp 1419 1415
imp 1421 89
imp 1420 1422
imp 1423 89
imp 1378 1424
imp 1372 1425
imp 1005 1426
imp 1339 1427
all 1428
all 1429
all 1430
all 1431
all 1432
+ 285 1
= 1434 51
imp 1435 89
all 1436
imp 1437 89
imp 1438 942
= 127 0
imp 1440 942
imp 1287 1356
all 1442
all 1443
= 769 1292
imp 1445 89
all 1446
imp 1447 89
+ 1297 127
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1448 1454
imp 1455 89
imp 1456 89
imp 1444 1457
imp 1458 89
imp 1459 89
imp 265 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
* 1 17
= 1469 142
imp 1470 89
imp 1468 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1440 89
= 1373 17
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1477 1482
imp 1339 1483
imp 1484 89
imp 1476 1485
imp 1486 89
imp 1487 89
imp 1441 1488
imp 1489 89
imp 1490 89
imp 1439 1491
imp 1492 89
imp 993 994
imp 1493 1494
all 1495
all 1496
all 1497
all 1498
all 1499
all 1494
imp 1022 1501
all 1502
all 1503
all 1504
all 1505
imp 1022 1013
all 1507
all 1508
all 1509
all 1510
imp 993 606
all 1512
imp 1022 1513
all 1514
all 1515
all 1516
all 1517
= 128 51
imp 1519 89
all 1520
imp 1521 89
imp 1522 940
= 0 0
imp 1524 940
= 64 0
imp 1526 89
imp 1180 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
= 250 127
imp 1533 89
all 1534
imp 1535 89
imp 1524 89
imp 1074 89
imp 1537 1538
imp 1536 1539
imp 1540 89
imp 1532 1541
imp 1542 89
imp 1543 89
imp 1525 1544
imp 1545 89
imp 1546 89
imp 1523 1547
imp 1548 89
imp 1549 940
all 1550
all 1551
all 1552
imp 1022 941
all 1554
all 1555
all 1556
all 1557
+ 621 1
= 1559 51
imp 1560 89
all 1561
imp 1562 89
imp 1563 1440
= 142 0
imp 1565 1440
v n11
* 5 1567
s 1568
+ 1569 1
= 1570 291
imp 1571 89
all 1572
imp 1573 89
+ 296 1568
= 142 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1574 1580
imp 1581 89
imp 284 1582
imp 1382 1583
all 1584
all 1585
imp 1586 1402
imp 1587 89
imp 1588 89
imp 265 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
= 1181 285
imp 1598 89
imp 1597 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
= 250 621
imp 1605 89
all 1606
imp 1607 89
imp 1565 89
* 621 1
= 1610 127
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 1609 1615
imp 1608 1616
imp 1617 89
imp 1604 1618
imp 1619 89
imp 1620 89
imp 1566 1621
imp 1622 89
imp 1623 89
imp 1564 1624
imp 1625 89
imp 1563 940
imp 1565 940
imp 947 1583
all 1629
all 1630
imp 1631 982
imp 1632 89
imp 1633 89
imp 265 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
= 64 285
imp 1643 89
imp 1642 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
= 1610 5
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1609 1654
imp 1608 1655
imp 1656 89
imp 1649 1657
imp 1658 89
imp 1659 89
imp 1628 1660
imp 1661 89
imp 1662 89
imp 1627 1663
imp 1664 89
= 127 5
imp 1665 1666
imp 1626 1667
all 1668
all 1669
all 1670
all 1671
all 1672
all 1673
imp 1665 89
all 1675
imp 1676 89
= 1 17
imp 1677 1678
all 1679
imp 1022 1680
all 1681
all 1682
all 1683
all 1684
imp 231 89
all 1686
imp 1687 89
imp 1688 206
all 1689
imp 397 397
imp 102 1691
all 1692
imp 1693 89
imp 92 1694
imp 1695 89
imp 1696 89
imp 102 1697
imp 1698 89
all 1699
+ 69 1
= 1701 127
imp 1702 89
imp 532 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 361 1711
all 1712
all 1713
= 1 127
imp 942 1715
+ 370 5
= 1717 142
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 532 1722
imp 1723 89
imp 602 1724
imp 1725 89
imp 1716 1726
imp 1727 89
imp 1705 1728
all 1729
all 1730
all 1731
all 1732
imp 940 1678
+ 70 5
= 1735 127
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 349 1740
imp 1741 89
imp 332 1742
imp 1743 89
imp 1734 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
all 1749
all 1750
imp 525 397
imp 606 1752
all 1753
imp 1754 89
imp 397 1755
imp 1756 89
imp 1757 89
imp 525 1758
imp 1759 89
imp 606 397
imp 525 1761
all 1762
imp 1763 89
imp 525 1764
imp 1765 89
imp 1766 89
imp 397 1767
imp 1768 89
imp 1760 1769
all 1770
all 1771
all 1772
= 370 18
imp 1774 89
all 1775
imp 1776 89
imp 1777 1074
imp 374 1778
all 1779
all 1780
all 1781
imp 1777 374
imp 1074 1783
all 1784
all 1785
all 1786
+ 17 163
+ 0 370
= 1788 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 1070
all 1797
all 1798
* 285 5
+ 142 1800
+ 127 1373
= 1801 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
+ 127 1800
+ 17 1373
= 1810 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
= 1801 1811
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1818 1825
imp 1809 1826
all 1827
all 1828
all 1829
all 1830
* 142 5
+ 127 1832
+ 17 1006
= 1833 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
+ 17 1832
+ 127 1006
= 1842 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1841 1850
all 1851
all 1852
all 1853
= 1006 127
imp 1855 89
all 1856
imp 1857 89
imp 1841 1818
imp 1858 1859
all 1860
all 1861
all 1862
all 1863
imp 1070 1796
all 1865
all 1866
imp 481 397
imp 606 1868
all 1869
imp 1870 89
imp 606 1871
imp 1872 89
imp 1873 89
imp 525 1874
imp 1875 89
imp 525 1868
all 1877
imp 1878 89
imp 606 1879
imp 1880 89
imp 1881 89
imp 397 1882
imp 1883 89
imp 1876 1884
imp 1809 1885
all 1886
all 1887
all 1888
all 1889
= 7 142
imp 1891 89
all 1892
imp 1893 89
+ 462 1
= 1895 142
imp 1896 89
imp 1894 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 602 1902
imp 1903 89
imp 943 1904
imp 1905 89
imp 1705 1906
all 1907
all 1908
all 1909
all 1910
imp 940 206
imp 332 1708
imp 1913 89
imp 1912 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
all 1919
all 1920
= 769 285
imp 1922 89
all 1923
imp 1924 89
* 142 127
+ 1926 17
= 1927 285
imp 1928 89
imp 1925 1929
imp 1930 89
= 7 285
imp 1932 89
all 1933
imp 1934 89
+ 1832 1
= 1936 285
imp 1937 89
imp 1935 1938
imp 1939 89
= 17 1
imp 1941 89
imp 1666 1942
imp 1943 89
imp 1940 1944
imp 1931 1945
all 1946
all 1947
all 1948
all 1949
all 1950
all 1951
imp 1728 1705
imp 1906 1953
imp 602 1954
all 1955
all 1956
all 1957
all 1958
imp 1728 1702
imp 1906 1960
all 1961
all 1962
all 1963
all 1964
+ 142 370
= 1788 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1746 1973
all 1974
all 1975
all 1976
= 5 17
imp 1440 1978
= 184 142
imp 1980 89
all 1981
imp 1982 89
+ 1006 17
= 1984 127
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1983 1989
imp 1990 89
imp 473 1991
imp 1992 89
imp 1979 1993
imp 1994 89
imp 481 1761
all 1996
imp 1997 89
imp 525 1998
imp 1999 89
imp 2000 89
imp 606 2001
imp 2002 89
imp 1884 2003
imp 1995 2004
all 2005
all 2006
all 2007
all 2008
imp 1760 89
all 2010
imp 2011 89
imp 488 2012
all 2013
all 2014
all 2015
all 2012
all 2017
imp 1070 1330
all 2019
all 2020
all 2021
= 370 285
imp 2023 89
all 2024
imp 2025 89
= 370 142
imp 2027 89
all 2028
imp 2029 89
= 59 621
imp 2031 89
all 2032
imp 2033 89
imp 481 606
imp 2034 2035
all 2036
imp 2037 89
imp 2030 2038
imp 2039 89
imp 2040 89
imp 2026 2041
imp 2042 89
* 17 285
= 59 2044
imp 2045 89
all 2046
imp 2047 89
* 17 142
= 59 2049
imp 2050 89
all 2051
imp 2052 89
* 17 127
= 59 2054
imp 2055 89
all 2056
imp 2057 89
imp 2053 2058
imp 2048 2059
imp 2043 2060
all 2061
all 2062
all 2063
all 2064
all 2065
imp 119 1070
all 2067
all 2068
imp 397 1123
imp 525 2070
all 2071
= 55 17
imp 2073 89
all 2074
imp 2075 89
= 59 51
imp 2077 89
all 2078
imp 2079 89
imp 397 2080
imp 525 2081
all 2082
imp 2083 89
imp 97 2084
imp 2085 89
imp 2086 89
imp 2076 2087
imp 2088 89
imp 2072 2089
all 2090
all 2091
imp 525 1123
imp 397 2093
all 2094
= 59 462
imp 2096 89
all 2097
imp 2098 89
imp 2099 525
imp 525 2099
imp 2101 89
imp 2100 2102
imp 2103 89
imp 2095 2104
all 2105
all 2106
all 2107
imp 606 1123
imp 397 2109
all 2110
imp 2099 397
imp 397 2099
imp 2113 89
imp 2112 2114
imp 2115 89
imp 2111 2116
all 2117
all 2118
all 2119
imp 1123 89
imp 2121 1715
imp 606 2122
all 2123
imp 2124 89
imp 1536 2125
imp 2126 89
imp 374 89
imp 378 89
imp 1538 2129
imp 2128 2130
imp 2127 2131
all 2132
all 2133
all 2134
= 250 628
imp 2136 89
all 2137
imp 2138 89
= 59 794
imp 2140 89
all 2141
imp 2142 89
= 1 628
imp 2121 2144
imp 2143 2145
all 2146
imp 2147 89
imp 2139 2148
imp 2149 89
= 285 0
imp 2151 89
+ 628 1
= 2153 51
imp 2154 89
all 2155
imp 2156 89
imp 2157 1440
imp 2151 1440
v n12
* 5 2160
s 2161
+ 2162 1
= 2163 291
imp 2164 89
all 2165
imp 2166 89
+ 296 2161
= 142 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2167 2173
imp 2174 89
imp 284 2175
imp 1382 2176
all 2177
all 2178
imp 2179 1402
imp 2180 89
imp 2181 89
imp 265 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
= 1469 621
imp 2191 89
imp 2190 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
* 628 1
= 2198 17
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2152 2203
imp 2139 2204
imp 2205 89
imp 2197 2206
imp 2207 89
imp 2208 89
imp 2159 2209
imp 2210 89
imp 2211 89
imp 2158 2212
imp 2213 89
imp 2157 942
imp 1565 942
imp 1287 2176
all 2217
all 2218
imp 2219 1457
imp 2220 89
imp 2221 89
imp 265 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 1644
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
= 2198 5
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 1609 2240
imp 2139 2241
imp 2242 89
imp 2235 2243
imp 2244 89
imp 2245 89
imp 2216 2246
imp 2247 89
imp 2248 89
imp 2215 2249
imp 2250 89
= 1041 0
imp 2157 2252
* 285 142
= 2254 0
imp 2255 2252
+ 827 794
= 184 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 2176
all 2262
all 2263
+ 628 621
s 2265
* 2266 5
s 2267
= 769 2268
imp 2269 89
all 2270
imp 2271 89
* 1 2268
+ 2273 127
= 17 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2272 2279
imp 2280 89
imp 2281 89
imp 2264 2282
imp 2283 89
imp 2284 89
imp 265 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
* 1 69
* 621 285
= 2294 2295
imp 2296 89
imp 2293 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2255 89
= 2198 69
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2303 2308
imp 2139 2309
imp 2310 89
imp 2302 2311
imp 2312 89
imp 2313 89
imp 2256 2314
imp 2315 89
imp 2316 89
imp 2253 2317
imp 2318 89
imp 2251 2319
imp 2214 2320
imp 1609 2321
imp 2152 2322
imp 2150 2323
all 2324
all 2325
all 2326
all 2327
all 2328
all 2329
all 2330
imp 940 89
imp 2255 1440
= 64 2295
imp 2334 89
imp 2190 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2303 2240
imp 2139 2341
imp 2342 89
imp 2340 2343
imp 2344 89
imp 2345 89
imp 2333 2346
imp 2347 89
imp 2348 89
imp 2158 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2151 942
= 64 621
imp 2356 89
imp 2230 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2152 2240
imp 2139 2363
imp 2364 89
imp 2362 2365
imp 2366 89
imp 2367 89
imp 2355 2368
imp 2369 89
imp 2370 89
imp 2215 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2157 940
imp 947 2176
all 2378
all 2379
imp 2380 982
imp 2381 89
imp 2382 89
imp 265 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 1644
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 2243
imp 2397 89
imp 2398 89
imp 1628 2399
imp 2400 89
imp 2401 89
imp 2377 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
= 17 8
imp 2407 2408
imp 2376 2409
imp 2354 2410
all 2411
all 2412
all 2413
imp 207 2414
imp 2332 2415
imp 2127 2416
all 2417
all 2418
all 2419
= 48 5
imp 2421 89
all 2422
imp 2423 89
imp 2424 206
all 2425
imp 942 206
+ 163 1
= 2428 142
imp 2429 89
imp 1894 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 602 2435
imp 2436 89
imp 2427 2437
imp 2438 89
imp 2439 119
imp 1906 2440
all 2441
all 2442
all 2443
all 2444
imp 1549 89
all 2446
imp 2447 89
imp 2448 206
all 2449
all 2450
= 1701 0
imp 2452 89
imp 532 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 332 2458
imp 2459 89
imp 1912 2460
imp 2461 89
imp 2462 206
all 2463
all 2464
imp 1035 1032
all 2466
all 2467
all 2468
imp 2151 1565
= 328 621
imp 2471 89
all 2472
imp 2473 89
= 7 628
imp 2475 89
all 2476
imp 2477 89
+ 2295 1
= 2479 628
imp 2480 89
imp 2478 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2474 2486
imp 2487 89
imp 2470 2488
imp 2489 89
+ 827 1
= 2491 51
imp 2492 89
all 2493
imp 2494 89
imp 2495 1565
= 184 1340
imp 2497 89
all 2498
imp 2499 89
v n14
* 5 2501
s 2502
+ 2503 1
= 2504 291
imp 2505 89
all 2506
imp 2507 89
+ 296 2502
= 142 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2508 2514
imp 2515 89
imp 284 2516
imp 2500 2517
all 2518
all 2519
s 794
* 2521 5
s 2522
= 769 2523
imp 2524 89
all 2525
imp 2526 89
* 1 2523
+ 2528 127
= 17 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 2527 2534
imp 2535 89
imp 2536 89
imp 2520 2537
imp 2538 89
imp 2539 89
imp 265 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 2357
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
= 250 827
imp 2554 89
all 2555
imp 2556 89
* 827 1
= 2558 5
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2152 2563
imp 2557 2564
imp 2565 89
imp 2553 2566
imp 2567 89
imp 2568 89
imp 2470 2569
imp 2570 89
imp 2571 89
imp 2496 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2495 1440
= 628 0
imp 2579 1440
imp 1382 2517
all 2581
all 2582
imp 2583 1402
imp 2584 89
imp 2585 89
imp 265 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
= 64 794
imp 2595 89
imp 2594 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2579 89
imp 2602 2563
imp 2557 2603
imp 2604 89
imp 2601 2605
imp 2606 89
imp 2607 89
imp 2580 2608
imp 2609 89
imp 2610 89
imp 2578 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2495 942
= 621 0
imp 2618 942
imp 1287 2517
all 2620
all 2621
imp 2622 1457
imp 2623 89
imp 2624 89
imp 265 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
= 64 628
imp 2634 89
imp 2633 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2618 89
imp 2641 2563
imp 2557 2642
imp 2643 89
imp 2640 2644
imp 2645 89
imp 2646 89
imp 2619 2647
imp 2648 89
imp 2649 89
imp 2617 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
= 127 1
imp 1035 2656
imp 2655 2657
imp 2616 2658
imp 2577 2659
imp 2490 2660
all 2661
all 2662
all 2663
all 2664
all 2665
imp 397 2666
imp 2127 2667
all 2668
all 2669
all 2670
= 2 17
imp 2672 89
all 2673
imp 2674 89
imp 2675 109
= 25 0
imp 2677 89
all 2678
imp 2679 89
imp 2680 206
imp 2681 89
imp 2676 2682
imp 2683 89
imp 2684 1057
all 2685
all 2686
imp 1070 89
imp 1025 206
all 2689
imp 2688 2690
all 2691
all 2692
= 250 17
imp 2694 89
all 2695
imp 2696 89
imp 2121 1678
imp 525 2698
all 2699
imp 2700 89
imp 2697 2701
imp 2702 89
imp 2072 2688
imp 2688 2072
imp 2705 89
imp 2704 2706
imp 2707 89
imp 2703 2708
all 2709
all 2710
+ 794 1
= 2712 51
imp 2713 89
all 2714
imp 2715 89
imp 2716 940
imp 2618 940
v n13
* 5 2719
s 2720
+ 2721 1
= 2722 291
imp 2723 89
all 2724
imp 2725 89
+ 296 2720
= 142 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2726 2732
imp 2733 89
imp 284 2734
imp 947 2735
all 2736
all 2737
imp 2738 982
imp 2739 89
imp 2740 89
imp 265 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 2635
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
= 250 794
imp 2755 89
all 2756
imp 2757 89
* 794 1
= 2759 5
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2641 2764
imp 2758 2765
imp 2766 89
imp 2754 2767
imp 2768 89
imp 2769 89
imp 2718 2770
imp 2771 89
imp 2772 89
imp 2717 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2495 940
imp 947 2517
all 2782
all 2783
imp 2784 982
imp 2785 89
imp 2786 89
imp 265 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 995
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 1005 2563
imp 2557 2801
imp 2802 89
imp 2800 2803
imp 2804 89
imp 2805 89
imp 943 2806
imp 2807 89
imp 2808 89
imp 2781 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
hyp
spec 1029 285 2818
spec 2817 142 2819
= 25 142
imp 2821 89
all 2822
imp 2823 89
imp 2824 390
imp 1419 206
imp 2826 89
imp 2825 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
spec 1039 5 2818
spec 2832 1 2833
= 127 17
= 142 1
= 2 127
imp 2837 89
all 2838
imp 2839 89
imp 2840 2672
= 128 0
imp 2842 89
all 2843
imp 2844 89
imp 2845 206
imp 2846 89
imp 2841 2847
imp 2848 89
= 2 142
imp 2850 89
all 2851
imp 2852 89
imp 2853 2837
= 143 0
imp 2855 89
all 2856
imp 2857 89
imp 2858 206
imp 2859 89
imp 2854 2860
imp 2861 89
imp 2862 1715
spec 2686 17 2818
spec 2863 1 2864
= 13 127
imp 477 2866
imp 739 940
imp 2868 89
imp 2867 2869
imp 2870 89
imp 2579 942
imp 2633 2596
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 2605
imp 2878 89
imp 2879 89
imp 2872 2880
imp 2881 89
imp 2882 89
imp 2617 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
+ 1340 1
= 2889 51
imp 2890 89
all 2891
imp 2892 89
imp 2893 940
= 794 0
imp 2895 940
v n15
* 5 2897
s 2898
+ 2899 1
= 2900 291
imp 2901 89
all 2902
imp 2903 89
+ 296 2898
= 142 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2904 2910
imp 2911 89
imp 284 2912
imp 947 2913
all 2914
all 2915
imp 2916 982
imp 2917 89
imp 2918 89
imp 265 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
= 64 827
imp 2928 89
imp 2927 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
= 250 1340
imp 2935 89
all 2936
imp 2937 89
imp 2895 89
* 1340 1
= 2940 5
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2939 2945
imp 2938 2946
imp 2947 89
imp 2934 2948
imp 2949 89
imp 2950 89
imp 2896 2951
imp 2952 89
imp 2953 89
imp 2894 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 206
= 2759 628
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
+ 1567 1
= 2966 51
imp 2967 89
all 2968
imp 2969 89
imp 2970 940
v n16
* 5 2972
s 2973
+ 2974 1
= 2975 291
imp 2976 89
all 2977
imp 2978 89
+ 296 2973
= 142 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2979 2985
imp 2986 89
imp 284 2987
imp 947 2988
all 2989
all 2990
imp 2991 982
imp 2992 89
imp 2993 89
imp 265 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 995
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
= 250 1567
imp 3008 89
all 3009
imp 3010 89
* 1567 1
= 3012 5
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 1005 3017
imp 3011 3018
imp 3019 89
imp 3007 3020
imp 3021 89
imp 3022 89
imp 943 3023
imp 3024 89
imp 3025 89
imp 2971 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 206
all 3032
imp 2563 3033
spec 2692 628 2818
spec 3034 621 3035
= 59 827
imp 3037 89
all 3038
imp 3039 89
imp 2143 1123
imp 3040 3041
all 3042
imp 3043 2965
imp 2965 3043
imp 3045 89
imp 3044 3046
= 1 794
imp 2121 3048
imp 3040 3049
all 3050
imp 3051 89
imp 2758 3052
imp 3053 89
= 59 1340
imp 3055 89
all 3056
imp 3057 89
= 1 827
imp 2121 3059
imp 3058 3060
all 3061
imp 3062 89
imp 2557 3063
imp 3064 89
imp 3058 2070
all 3066
imp 3067 2563
imp 2563 3067
imp 3069 89
imp 3068 3070
imp 3071 89
imp 3065 3072
spec 2710 628 2818
spec 3073 621 3074
mp 3054 3075 2818
mp 3044 2818 2818
intro 3077
intro 3078
mp 3047 3076 3079
intro 3080
dne 3081
mp 3043 3082 2818
mp 2965 3036 3083
spec 2960 5 3084
mp 2888 3085 2818
subst 2871 5 0 3086 2818
mp 2849 2865 3087
imp 2618 1440
imp 2594 2635
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 2644
imp 3095 89
imp 3096 89
imp 3089 3097
imp 3098 89
imp 3099 89
imp 2578 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 2618 1565
= 328 628
imp 3107 89
all 3108
imp 3109 89
= 7 794
imp 3111 89
all 3112
imp 3113 89
* 628 285
+ 3115 1
= 3116 621
imp 3117 89
imp 3114 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3110 3123
imp 3124 89
imp 3106 3125
imp 3126 89
imp 2579 2151
= 328 794
imp 3129 89
all 3130
imp 3131 89
= 7 827
imp 3133 89
all 3134
imp 3135 89
* 794 621
+ 3137 1
= 3138 628
imp 3139 89
imp 3136 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3132 3145
imp 3146 89
imp 3128 3147
imp 3148 89
imp 2893 2151
imp 2618 2151
= 184 1567
imp 3152 89
all 3153
imp 3154 89
imp 3155 2913
all 3156
all 3157
s 827
* 3159 5
s 3160
= 769 3161
imp 3162 89
all 3163
imp 3164 89
* 1 3161
+ 3166 127
= 17 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 3165 3172
imp 3173 89
imp 3174 89
imp 3158 3175
imp 3176 89
imp 3177 89
imp 265 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 2635
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 2641 2945
imp 2938 3192
imp 3193 89
imp 3191 3194
imp 3195 89
imp 3196 89
imp 3151 3197
imp 3198 89
imp 3199 89
imp 3150 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 2893 1565
imp 2579 1565
imp 2500 2913
all 3208
all 3209
imp 3210 2537
imp 3211 89
imp 3212 89
imp 265 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 2596
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 2602 2945
imp 2938 3227
imp 3228 89
imp 3226 3229
imp 3230 89
imp 3231 89
imp 3207 3232
imp 3233 89
imp 3234 89
imp 3206 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 2893 1440
imp 2895 1440
imp 1382 2913
all 3243
all 3244
imp 3245 1402
imp 3246 89
imp 3247 89
imp 265 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 2929
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 2948
imp 3262 89
imp 3263 89
imp 3242 3264
imp 3265 89
imp 3266 89
imp 3241 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
= 128 142
imp 3273 89
all 3274
imp 3275 89
imp 3276 485
imp 147 206
imp 3278 89
imp 3277 3279
imp 3280 89
imp 3281 2836
imp 3272 3282
imp 3240 3283
imp 3205 3284
imp 3149 3285
imp 2895 2618
= 328 827
imp 3288 89
all 3289
imp 3290 89
= 7 1340
imp 3292 89
all 3293
imp 3294 89
* 827 628
+ 3296 1
= 3297 794
imp 3298 89
imp 3295 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3291 3304
imp 3305 89
imp 3287 3306
imp 3307 89
imp 2970 2618
imp 2579 2618
= 184 2160
imp 3311 89
all 3312
imp 3313 89
imp 3314 2988
all 3315
all 3316
s 1340
* 3318 5
s 3319
= 769 3320
imp 3321 89
all 3322
imp 3323 89
* 1 3320
+ 3325 127
= 17 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3324 3331
imp 3332 89
imp 3333 89
imp 3317 3334
imp 3335 89
imp 3336 89
imp 265 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 2596
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 2602 3017
imp 3011 3351
imp 3352 89
imp 3350 3353
imp 3354 89
imp 3355 89
imp 3310 3356
imp 3357 89
imp 3358 89
imp 3309 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 2970 2151
imp 2895 2151
imp 3155 2988
all 3367
all 3368
imp 3369 3175
imp 3370 89
imp 3371 89
imp 265 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 2929
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 2939 3017
imp 3011 3386
imp 3387 89
imp 3385 3388
imp 3389 89
imp 3390 89
imp 3366 3391
imp 3392 89
imp 3393 89
imp 3365 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 2970 942
= 827 0
imp 3401 942
imp 1287 2988
all 3403
all 3404
imp 3405 1457
imp 3406 89
imp 3407 89
imp 265 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
= 64 1340
imp 3417 89
imp 3416 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3401 89
imp 3424 3017
imp 3011 3425
imp 3426 89
imp 3423 3427
imp 3428 89
imp 3429 89
imp 3402 3430
imp 3431 89
imp 3432 89
imp 3400 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
= 25 285
imp 3439 89
all 3440
imp 3441 89
imp 3442 474
= 1434 17
imp 3444 89
all 3445
imp 3446 89
imp 3447 206
imp 3448 89
imp 3443 3449
imp 3450 89
= 285 1
imp 3451 3452
imp 3438 3453
imp 3399 3454
imp 3364 3455
imp 3308 3456
all 3457
imp 3401 2579
= 328 1340
imp 3460 89
all 3461
imp 3462 89
= 7 1567
imp 3464 89
all 3465
imp 3466 89
* 1340 794
+ 3468 1
= 3469 827
imp 3470 89
imp 3467 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3463 3476
imp 3477 89
imp 3459 3478
imp 3479 89
+ 2160 1
= 3481 51
imp 3482 89
all 3483
imp 3484 89
imp 3485 2579
imp 2895 2579
= 184 2719
imp 3488 89
all 3489
imp 3490 89
v n17
* 5 3492
s 3493
+ 3494 1
= 3495 291
imp 3496 89
all 3497
imp 3498 89
+ 296 3493
= 142 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3499 3505
imp 3506 89
imp 284 3507
imp 3491 3508
all 3509
all 3510
s 1567
* 3512 5
s 3513
= 769 3514
imp 3515 89
all 3516
imp 3517 89
* 1 3514
+ 3519 127
= 17 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3518 3525
imp 3526 89
imp 3527 89
imp 3511 3528
imp 3529 89
imp 3530 89
imp 265 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 2929
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
= 250 2160
imp 3545 89
all 3546
imp 3547 89
* 2160 1
= 3549 5
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 2939 3554
imp 3548 3555
imp 3556 89
imp 3544 3557
imp 3558 89
imp 3559 89
imp 3487 3560
imp 3561 89
imp 3562 89
imp 3486 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3485 1440
imp 3401 1440
imp 1382 3508
all 3571
all 3572
imp 3573 1402
imp 3574 89
imp 3575 89
imp 265 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 3418
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3424 3554
imp 3548 3590
imp 3591 89
imp 3589 3592
imp 3593 89
imp 3594 89
imp 3570 3595
imp 3596 89
imp 3597 89
imp 3569 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3485 942
= 1340 0
imp 3605 942
imp 1287 3508
all 3607
all 3608
imp 3609 1457
imp 3610 89
imp 3611 89
imp 265 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
= 64 1567
imp 3621 89
imp 3620 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3605 89
imp 3628 3554
imp 3548 3629
imp 3630 89
imp 3627 3631
imp 3632 89
imp 3633 89
imp 3606 3634
imp 3635 89
imp 3636 89
imp 3604 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
= 621 1
imp 1035 3643
imp 3642 3644
imp 3603 3645
imp 3568 3646
imp 3480 3647
all 3648
all 3649
imp 3605 2895
= 328 1567
imp 3652 89
all 3653
imp 3654 89
= 7 2160
imp 3656 89
all 3657
imp 3658 89
* 1567 827
+ 3660 1
= 3661 1340
imp 3662 89
imp 3659 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3655 3668
imp 3669 89
imp 3651 3670
imp 3671 89
+ 2719 1
= 3673 51
imp 3674 89
all 3675
imp 3676 89
imp 3677 1565
imp 3401 1565
v n18
* 5 3680
s 3681
+ 3682 1
= 3683 291
imp 3684 89
all 3685
imp 3686 89
+ 296 3681
= 142 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3687 3693
imp 3694 89
imp 284 3695
imp 2500 3696
all 3697
all 3698
imp 3699 2537
imp 3700 89
imp 3701 89
imp 265 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 3418
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
= 250 2719
imp 3716 89
all 3717
imp 3718 89
* 2719 1
= 3720 5
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3424 3725
imp 3719 3726
imp 3727 89
imp 3715 3728
imp 3729 89
imp 3730 89
imp 3679 3731
imp 3732 89
imp 3733 89
imp 3678 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3677 1440
imp 3605 1440
imp 1382 3696
all 3742
all 3743
imp 3744 1402
imp 3745 89
imp 3746 89
imp 265 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 3622
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3628 3725
imp 3719 3761
imp 3762 89
imp 3760 3763
imp 3764 89
imp 3765 89
imp 3741 3766
imp 3767 89
imp 3768 89
imp 3740 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3677 942
= 1567 0
imp 3776 942
imp 1287 3696
all 3778
all 3779
imp 3780 1457
imp 3781 89
imp 3782 89
imp 265 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
= 64 2160
imp 3792 89
imp 3791 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3776 89
imp 3799 3725
imp 3719 3800
imp 3801 89
imp 3798 3802
imp 3803 89
imp 3804 89
imp 3777 3805
imp 3806 89
imp 3807 89
imp 3775 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 2657
imp 3774 3814
imp 3739 3815
imp 3672 3816
all 3817
all 3818
all 3819
imp 3776 1565
= 328 2160
imp 3822 89
all 3823
imp 3824 89
= 7 2719
imp 3826 89
all 3827
imp 3828 89
* 2160 285
+ 3830 1
= 3831 1567
imp 3832 89
imp 3829 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3825 3838
imp 3839 89
imp 3821 3840
imp 3841 89
+ 2501 1
= 3843 51
imp 3844 89
all 3845
imp 3846 89
imp 3847 1565
v n19
* 5 3849
s 3850
+ 3851 1
= 3852 291
imp 3853 89
all 3854
imp 3855 89
+ 296 3850
= 142 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3856 3862
imp 3863 89
imp 284 3864
imp 2500 3865
all 3866
all 3867
imp 3868 2537
imp 3869 89
imp 3870 89
imp 265 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 2357
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
= 250 2501
imp 3885 89
all 3886
imp 3887 89
* 2501 1
= 3889 5
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 2152 3894
imp 3888 3895
imp 3896 89
imp 3884 3897
imp 3898 89
imp 3899 89
imp 2470 3900
imp 3901 89
imp 3902 89
imp 3848 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3847 1440
imp 3776 1440
imp 1382 3865
all 3911
all 3912
imp 3913 1402
imp 3914 89
imp 3915 89
imp 265 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 3793
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3799 3894
imp 3888 3930
imp 3931 89
imp 3929 3932
imp 3933 89
imp 3934 89
imp 3910 3935
imp 3936 89
imp 3937 89
imp 3909 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3847 942
= 2160 0
imp 3945 942
imp 1287 3865
all 3947
all 3948
imp 3949 1457
imp 3950 89
imp 3951 89
imp 265 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
= 64 2719
imp 3961 89
imp 3960 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3945 89
imp 3968 3894
imp 3888 3969
imp 3970 89
imp 3967 3971
imp 3972 89
imp 3973 89
imp 3946 3974
imp 3975 89
imp 3976 89
imp 3944 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 2657
imp 3943 3983
imp 3908 3984
imp 3842 3985
all 3986
all 3987
all 3988
all 3989
= 2198 621
imp 3991 89
all 3992
imp 3993 89
= 59 628
imp 3995 89
all 3996
imp 3997 89
= 2479 2160
imp 3999 89
imp 2478 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 2474 4005
imp 4006 89
imp 2470 4007
imp 4008 89
+ 2897 1
= 4010 51
imp 4011 89
all 4012
imp 4013 89
imp 4014 1565
v n20
* 5 4016
s 4017
+ 4018 1
= 4019 291
imp 4020 89
all 4021
imp 4022 89
+ 296 4017
= 142 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
imp 284 4031
imp 2500 4032
all 4033
all 4034
imp 4035 2537
imp 4036 89
imp 4037 89
imp 265 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 2357
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
= 250 2897
imp 4052 89
all 4053
imp 4054 89
* 2897 1
= 4056 5
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 2152 4061
imp 4055 4062
imp 4063 89
imp 4051 4064
imp 4065 89
imp 4066 89
imp 2470 4067
imp 4068 89
imp 4069 89
imp 4015 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4014 1440
imp 3945 1440
imp 1382 4032
all 4078
all 4079
imp 4080 1402
imp 4081 89
imp 4082 89
imp 265 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 3962
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 3968 4061
imp 4055 4097
imp 4098 89
imp 4096 4099
imp 4100 89
imp 4101 89
imp 4077 4102
imp 4103 89
imp 4104 89
imp 4076 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4014 942
imp 1287 4032
all 4112
all 4113
imp 4114 1457
imp 4115 89
imp 4116 89
imp 265 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 2635
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 2641 4061
imp 4055 4131
imp 4132 89
imp 4130 4133
imp 4134 89
imp 4135 89
imp 2619 4136
imp 4137 89
imp 4138 89
imp 4111 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 2657
imp 4110 4145
imp 4075 4146
imp 4009 4147
all 4148
all 4149
all 4150
all 4151
all 4152
imp 3998 4153
imp 3065 4154
= 59 1567
imp 4156 89
all 4157
imp 4158 89
= 1 1340
imp 2121 4160
imp 4159 4161
all 4162
imp 4163 89
imp 2938 4164
imp 4165 89
+ 2972 1
= 4167 51
imp 4168 89
all 4169
imp 4170 89
imp 4171 1565
v n21
* 5 4173
s 4174
+ 4175 1
= 4176 291
imp 4177 89
all 4178
imp 4179 89
+ 296 4174
= 142 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4180 4186
imp 4187 89
imp 284 4188
imp 2500 4189
all 4190
all 4191
imp 4192 2537
imp 4193 89
imp 4194 89
imp 265 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 2357
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
= 250 2972
imp 4209 89
all 4210
imp 4211 89
* 2972 1
= 4213 5
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 2152 4218
imp 4212 4219
imp 4220 89
imp 4208 4221
imp 4222 89
imp 4223 89
imp 2470 4224
imp 4225 89
imp 4226 89
imp 4172 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4171 1440
imp 1382 4189
all 4234
all 4235
imp 4236 1402
imp 4237 89
imp 4238 89
imp 265 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 2596
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 2602 4218
imp 4212 4253
imp 4254 89
imp 4252 4255
imp 4256 89
imp 4257 89
imp 2580 4258
imp 4259 89
imp 4260 89
imp 4233 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4171 942
imp 1287 4189
all 4268
all 4269
imp 4270 1457
imp 4271 89
imp 4272 89
imp 265 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 2635
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 2641 4218
imp 4212 4287
imp 4288 89
imp 4286 4289
imp 4290 89
imp 4291 89
imp 2619 4292
imp 4293 89
imp 4294 89
imp 4267 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 2657
imp 4266 4301
imp 4232 4302
imp 2490 4303
all 4304
all 4305
all 4306
all 4307
all 4308
imp 397 4309
imp 4166 4310
all 4311
spec 2670 628 2818
spec 4312 285 4313
spec 4155 621 4314
mp 3054 4315 2818
mp 3994 4316 2818
spec 3990 142 4317
spec 3820 127 4318
spec 3650 17 4319
spec 3458 5 4320
spec 3286 1 4321
mp 3127 4322 2818
mp 2577 4323 2818
mp 3105 4324 2818
mp 2888 4325 2818
mp 1035 4326 2818
subst 2836 1 17 3088 4327
mp 2835 2818 4328
intro 4329
gen 4330
mp 1037 2834 4331
intro 4332
dne 4333
mp 37 2818 4334
intro 4335
gen 4336
mp 2780 2820 4337
intro 4338
dne 4339
intro 4340
intro 4341
intro 4342
gen 4343
gen 4344
gen 4345
intro 4346
intro 4347
intro 4348
gen 4349
gen 4350
gen 4351
intro 4352
= 5 51
= 51 5
= 250 5
imp 4356 89
all 4357
imp 4358 89
= 51 1
imp 4360 89
imp 4359 4361
spec 204 51 2818
spec 4362 5 4363
mp 2697 2818 2818
intro 4365
intro 4366
mp 2702 2818 4367
intro 4368
dne 4369
mp 2697 4364 4370
refl 5
law 4372
subst 1678 5 51 2818 4373
mp 4355 4371 4374
intro 4375
= 70 17
imp 4377 89
all 4378
imp 4379 89
spec 2071 5 2818
spec 92 5 2818
mp 4380 4381 4382
mp 1070 4383 2818
mp 4354 4376 4384
intro 4385
intro 4386
mp 2704 2818 4387
mp 2124 2818 2818
intro 4389
intro 4390
mp 2126 2818 4391
intro 4392
dne 4393
spec 2123 1 4394
mp 525 4395 2818
mp 2121 4396 2818
subst 525 1 17 4397 2818
mp 374 2818 4398
intro 4399
dne 4400
intro 4401
intro 4402
gen 4403
intro 4404
mp 2705 4388 4405
intro 4406
intro 4407
gen 4408
gen 4409
mp 2711 4353 4410
intro 4411
imp 939 1524
imp 942 1524
imp 269 963
all 4415
all 4416
imp 4417 1111
imp 4418 89
imp 4419 89
imp 265 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
= 1181 127
imp 4429 89
imp 4428 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 1858 89
imp 1005 4436
imp 1004 4437
imp 4438 89
imp 4435 4439
imp 4440 89
imp 4441 89
imp 4414 4442
imp 4443 89
imp 4444 89
imp 4413 4445
imp 4446 89
imp 1438 1524
imp 1440 1524
imp 269 1356
all 4450
all 4451
imp 4452 1111
imp 4453 89
imp 4454 89
imp 265 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
= 64 142
imp 4464 89
imp 4463 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 1477 1378
imp 1339 4471
imp 4472 89
imp 4470 4473
imp 4474 89
imp 4475 89
imp 4449 4476
imp 4477 89
imp 4478 89
imp 4448 4479
imp 4480 89
imp 4481 942
imp 1493 4482
imp 2157 1565
imp 2500 2176
all 4485
all 4486
imp 4487 2537
imp 4488 89
imp 4489 89
imp 265 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
= 1181 621
imp 4499 89
imp 4498 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
= 2198 127
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 2152 4510
imp 2139 4511
imp 4512 89
imp 4505 4513
imp 4514 89
imp 4515 89
imp 2470 4516
imp 4517 89
imp 4518 89
imp 4484 4519
imp 4520 89
imp 2151 940
imp 2391 2357
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 2365
imp 4528 89
imp 4529 89
imp 4522 4530
imp 4531 89
imp 4532 89
imp 2377 4533
imp 4534 89
= 142 5
imp 4535 4536
imp 4521 4537
all 4538
all 4539
imp 2716 1440
imp 1382 2735
all 4542
all 4543
imp 4544 1402
imp 4545 89
imp 4546 89
imp 265 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
= 1181 628
imp 4556 89
imp 4555 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
= 2759 127
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 2641 4567
imp 2758 4568
imp 4569 89
imp 4562 4570
imp 4571 89
imp 4572 89
imp 3089 4573
imp 4574 89
imp 4575 89
imp 4541 4576
imp 4577 89
imp 2775 1666
imp 4578 4579
all 4580
all 4581
all 4582
imp 2594 1599
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
= 2558 127
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 1609 4593
imp 2557 4594
imp 4595 89
imp 4588 4596
imp 4597 89
imp 4598 89
imp 1566 4599
imp 4600 89
imp 4601 89
imp 2578 4602
imp 4603 89
imp 2795 1644
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 1609 2563
imp 2557 4610
imp 4611 89
imp 4609 4612
imp 4613 89
imp 4614 89
imp 1628 4615
imp 4616 89
imp 4617 89
imp 2781 4618
imp 4619 89
imp 4620 1666
imp 4604 4621
all 4622
all 4623
all 4624
all 4625
spec 1673 127 2818
spec 4626 17 4627
spec 4583 5 4628
spec 4540 1 4629
spec 1669 0 4630
spec 4483 17 4631
mp 1022 4632 2818
refl 0
law 4634
intro 4635
mp 4413 2818 4636
mp 4414 2818 4636
imp 269 1166
all 4639
all 4640
imp 4641 309
imp 4642 89
imp 4643 89
imp 265 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
* 51 17
= 4653 17
imp 4654 89
imp 4652 4655
imp 4656 89
spec 4433 51 2818
spec 320 127 2818
mp 4652 2818 4659
spec 56 17 2818
mp 4654 4660 4661
intro 4662
mp 4657 4658 4663
intro 4664
mp 4435 2818 4665
intro 2818
intro 4667
mp 4438 4666 4668
intro 4669
mp 4441 4638 4670
intro 4671
mp 4444 4637 4672
intro 4673
mp 4447 4633 4674
mp 940 2818 4675
intro 4676
gen 4677
mp 1024 2818 4678
intro 4679
dne 4680
intro 4681
gen 4682
intro 4683
gen 4684
gen 4685
mp 2693 4412 4686
intro 4687
mp 2676 2818 2818
intro 4689
intro 4690
mp 2683 2818 4691
intro 4692
dne 4693
spec 112 5 2818
mp 2675 4694 4695
+ 0 5
= 1 4697
spec 3 1 2818
refl 2
law 4700
subst 4698 2 1 4699 4701
subst 119 2 5 4696 4702
intro 4703
gen 4704
gen 4705
mp 2687 4688 4706
intro 4707
= 1610 628
imp 4709 89
all 4710
+ 127 285
= 128 4712
imp 4713 89
all 4714
imp 4715 89
+ 17 142
= 18 4717
imp 4716 4718
+ 4712 1
= 4720 127
imp 4721 89
all 4722
imp 4723 89
imp 4724 940
imp 4725 89
imp 4719 4726
imp 4727 89
+ 142 621
= 143 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 4713
+ 4729 1
= 4735 142
imp 4736 89
all 4737
imp 4738 89
imp 4739 206
imp 4740 89
imp 4734 4741
imp 4742 89
= 1 285
imp 4743 4744
+ 285 17
= 1434 4746
imp 4747 89
all 4748
imp 4749 89
+ 142 5
= 143 4751
imp 4750 4752
+ 4746 1
= 4754 285
imp 4755 89
all 4756
imp 4757 89
imp 4758 206
imp 4759 89
imp 4753 4760
imp 4761 89
imp 4762 1057
all 4763
spec 1060 17 2818
spec 4764 142 4765
spec 4745 5 4766
= 1041 1
imp 739 4768
imp 477 942
imp 4770 89
imp 4769 4771
imp 4772 89
imp 3256 2596
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 3229
imp 4779 89
imp 4780 89
imp 2580 4781
imp 4782 89
imp 4783 89
imp 3241 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
* 628 621
= 4790 0
imp 4791 1565
* 794 628
= 64 4793
imp 4794 89
imp 3221 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4791 89
imp 4801 2945
imp 2938 4802
imp 4803 89
imp 4800 4804
imp 4805 89
imp 4806 89
imp 4792 4807
imp 4808 89
imp 4809 89
imp 3206 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
= 4793 0
imp 4816 2151
* 827 794
= 64 4818
imp 4819 89
imp 3380 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4816 89
imp 4826 3017
imp 3011 4827
imp 4828 89
imp 4825 4829
imp 4830 89
imp 4831 89
imp 4817 4832
imp 4833 89
imp 4834 89
imp 3365 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 2970 1565
imp 2895 1565
imp 2500 2988
all 4843
all 4844
imp 4845 2537
imp 4846 89
imp 4847 89
imp 265 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 2929
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 3388
imp 4862 89
imp 4863 89
imp 4842 4864
imp 4865 89
imp 4866 89
imp 4841 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 2579 940
imp 3002 2596
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 3353
imp 4879 89
imp 4880 89
imp 4873 4881
imp 4882 89
imp 4883 89
imp 2971 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
= 142 128
imp 4889 4890
imp 4872 4891
imp 4840 4892
imp 3485 2618
= 4818 0
imp 4895 2618
imp 3314 3508
all 4897
all 4898
imp 4899 3334
imp 4900 89
imp 4901 89
imp 265 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
* 1340 827
= 64 4911
imp 4912 89
imp 4910 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4895 89
imp 4919 3554
imp 3548 4920
imp 4921 89
imp 4918 4922
imp 4923 89
imp 4924 89
imp 4896 4925
imp 4926 89
imp 4927 89
imp 4894 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 3620 3418
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 3592
imp 4939 89
imp 4940 89
imp 3402 4941
imp 4942 89
imp 4943 89
imp 3604 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 3485 940
imp 947 3508
all 4951
all 4952
imp 4953 982
imp 4954 89
imp 4955 89
imp 265 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 2929
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 3557
imp 4970 89
imp 4971 89
imp 2896 4972
imp 4973 89
imp 4974 89
imp 4950 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
= 285 8
imp 4980 4981
imp 4949 4982
imp 4933 4983
all 4984
= 4911 0
imp 4986 1440
* 1567 1340
= 64 4988
imp 4989 89
imp 3755 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4986 89
imp 4996 3725
imp 3719 4997
imp 4998 89
imp 4995 4999
imp 5000 89
imp 5001 89
imp 4987 5002
imp 5003 89
imp 5004 89
imp 3740 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 3791 3622
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 3763
imp 5016 89
imp 5017 89
imp 3606 5018
imp 5019 89
imp 5020 89
imp 3775 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 3677 940
imp 3401 940
imp 947 3696
all 5029
all 5030
imp 5031 982
imp 5032 89
imp 5033 89
imp 265 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 3418
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 3728
imp 5048 89
imp 5049 89
imp 5028 5050
imp 5051 89
imp 5052 89
imp 5027 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 2408
imp 5026 5059
imp 5010 5060
all 5061
all 5062
* 1567 142
= 5064 0
imp 5065 1440
= 64 3830
imp 5067 89
imp 3924 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5065 89
imp 5074 3894
imp 3888 5075
imp 5076 89
imp 5073 5077
imp 5078 89
imp 5079 89
imp 5066 5080
imp 5081 89
imp 5082 89
imp 3909 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 3960 3793
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 3932
imp 5094 89
imp 5095 89
imp 3777 5096
imp 5097 89
imp 5098 89
imp 3944 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 3847 940
imp 947 3865
all 5106
all 5107
imp 5108 982
imp 5109 89
imp 5110 89
imp 265 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 1644
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 1609 3894
imp 3888 5125
imp 5126 89
imp 5124 5127
imp 5128 89
imp 5129 89
imp 1628 5130
imp 5131 89
imp 5132 89
imp 5105 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 2408
imp 5104 5139
imp 5088 5140
all 5141
all 5142
all 5143
imp 207 5144
imp 2602 5145
imp 4166 5146
= 59 2160
imp 5148 89
all 5149
imp 5150 89
= 1 1567
imp 2121 5152
imp 5151 5153
all 5154
imp 5155 89
imp 3011 5156
imp 5157 89
imp 4091 2335
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 2303 4061
imp 4055 5164
imp 5165 89
imp 5163 5166
imp 5167 89
imp 5168 89
imp 2333 5169
imp 5170 89
imp 5171 89
imp 4076 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 4125 2357
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 4064
imp 5183 89
imp 5184 89
imp 2355 5185
imp 5186 89
imp 5187 89
imp 4111 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 4014 940
imp 947 4032
all 5195
all 5196
imp 5197 982
imp 5198 89
imp 5199 89
imp 265 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 1644
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 1609 4061
imp 4055 5214
imp 5215 89
imp 5213 5216
imp 5217 89
imp 5218 89
imp 1628 5219
imp 5220 89
imp 5221 89
imp 5194 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 2408
imp 5193 5228
imp 5177 5229
all 5230
all 5231
all 5232
imp 207 5233
imp 2332 5234
imp 5158 5235
all 5236
spec 2419 794 2818
spec 5237 621 5238
spec 5147 285 5239
mp 3065 5240 2818
= 48 794
imp 5242 89
all 5243
imp 5244 89
spec 2425 628 2818
subst 3040 621 0 2818 2818
mp 5245 5246 5247
mp 2579 2818 5248
intro 5249
mp 2641 5241 5250
= 794 1
= 4790 1
* 621 0
mul0 621
law 5255
= 4790 2198
refl 2295
law 5258
subst 5257 285 0 2818 5259
subst 5253 5254 0 5256 5260
= 1 4790
imp 2618 206
* 628 5
+ 5264 1
= 5265 794
imp 5266 89
imp 3114 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 3110 5272
imp 5273 89
imp 5263 5274
imp 5275 89
+ 4790 1
= 5277 794
imp 5278 89
imp 3114 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 3110 5284
imp 5285 89
imp 3151 5286
imp 5287 89
+ 4793 1
= 5289 827
imp 5290 89
imp 3136 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 3132 5296
imp 5297 89
imp 3310 5298
imp 5299 89
imp 2579 206
* 794 5
+ 5302 1
= 5303 827
imp 5304 89
imp 3136 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 3132 5310
imp 5311 89
imp 5301 5312
imp 5313 89
imp 5314 3643
imp 5300 5315
* 827 17
+ 5317 1
= 5318 1340
imp 5319 89
imp 3295 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 3291 5325
imp 5326 89
imp 2896 5327
imp 5328 89
imp 2895 206
* 827 5
+ 5331 1
= 5332 1340
imp 5333 89
imp 3295 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 3291 5339
imp 5340 89
imp 5330 5341
imp 5342 89
imp 5343 119
imp 5329 5344
all 5345
= 1895 1567
imp 5347 89
imp 1894 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 602 5353
imp 5354 89
imp 943 5355
imp 5356 89
= 2428 1567
imp 5358 89
imp 1894 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 602 5364
imp 5365 89
imp 2427 5366
imp 5367 89
imp 5368 119
imp 5357 5369
all 5370
all 5371
spec 2444 628 2818
spec 5372 621 5373
spec 5346 285 5374
spec 5316 1 5375
mp 5288 5376 2818
+ 1610 0
= 5378 628
imp 5379 89
imp 3110 5380
imp 5381 89
* 794 17
+ 5383 1
= 5384 827
imp 5385 89
imp 3136 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 3132 5391
imp 5392 89
imp 4873 5393
imp 5394 89
imp 5269 5395
imp 5307 5329
all 5397
= 1701 1340
imp 5399 89
imp 532 5400
imp 5401 89
imp 5402 5357
all 5403
all 5404
spec 1910 628 2818
spec 5405 621 5406
spec 5398 1 5407
spec 5396 0 5408
= 0 621
imp 5410 89
= 2 628
imp 5412 89
all 5413
imp 5414 89
= 0 1
imp 5416 89
imp 5417 361
imp 112 5418
spec 225 0 2818
spec 5419 621 5420
spec 112 621 2818
mp 5415 5421 5422
subst 206 0 621 2818 4635
mp 2618 5250 5424
intro 5425
mp 5411 5423 5426
mp 3110 2818 5427
+ 5264 0
= 5429 1
* 1 621
= 1 5264
* 1 628
= 2198 5433
spec 66 621 2818
spec 5434 1 5435
refl 1610
law 5437
subst 5432 1610 5431 5436 5438
+ 5431 0
add0 5431
law 5441
+ 1 0
= 5429 5443
refl 5378
law 5445
subst 5444 1610 5431 5436 5446
subst 5430 5440 5431 5442 5447
subst 5430 5431 1610 5439 5448
subst 5430 1610 628 2818 5449
mp 5379 5428 5450
intro 5451
mp 5382 5409 5452
mp 5276 5377 5453
subst 5257 285 1 5454 5259
subst 5253 1610 628 2818 5455
subst 5262 2295 628 5456 5259
subst 5252 2295 0 5261 5457
mp 2579 2818 5458
intro 5459
mp 2152 5251 5460
spec 5063 127 5461
spec 4985 17 5462
spec 4893 142 5463
imp 940 2151
= 64 17
imp 5466 89
imp 3380 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 2332 3017
imp 3011 5473
imp 5474 89
imp 5472 5475
imp 5476 89
imp 5477 89
imp 5465 5478
imp 5479 89
imp 5480 89
imp 3365 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
subst 5486 628 2295 5457 2818
mp 4815 5464 5487
mp 4789 5488 2818
mp 3205 5489 2818
subst 4773 127 4717 5490 2818
mp 4728 4767 5491
subst 1678 5 142 5492 4373
mp 4536 2818 5493
intro 5494
gen 5495
mp 4711 2818 5496
intro 5497
dne 5498
mp 2656 2818 5499
intro 5500
imp 3281 3278
imp 3451 3448
all 5503
spec 2468 17 2818
spec 5504 5 5505
spec 5502 1 5506
mp 1035 5507 2818
imp 1524 1440
imp 2594 1527
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 1537 2563
imp 2557 5515
imp 5516 89
imp 5514 5517
imp 5518 89
imp 5519 89
imp 5509 5520
imp 5521 89
imp 5522 89
imp 2578 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 2927 1527
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 1537 2945
imp 2938 5534
imp 5535 89
imp 5533 5536
imp 5537 89
imp 5538 89
imp 1525 5539
imp 5540 89
imp 5541 89
imp 2894 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 206
spec 2450 628 2818
spec 5548 17 5549
imp 940 1565
imp 3221 5467
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 2332 2945
imp 2938 5557
imp 5558 89
imp 5556 5559
imp 5560 89
imp 5561 89
imp 5551 5562
imp 5563 89
imp 5564 89
imp 3206 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
subst 5570 621 0 2818 2818
mp 5528 5550 5571
refl 17
law 5573
subst 1715 17 0 5572 5574
subst 393 0 17 5575 4695
mp 132 5508 5576
refl 1
law 5578
subst 1057 1 0 5577 5579
imp 1524 1565
imp 2548 1527
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 5517
imp 5587 89
imp 5588 89
imp 5581 5589
imp 5590 89
imp 5591 89
imp 2496 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
spec 5548 127 5549
imp 3186 5467
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 5559
imp 5604 89
imp 5605 89
imp 5465 5606
imp 5607 89
imp 5608 89
imp 3150 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
= 2479 0
imp 5615 89
imp 2478 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 2474 5621
imp 5622 89
imp 2470 5623
imp 5624 89
= 5265 0
imp 5626 89
imp 3114 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 3110 5632
imp 5633 89
imp 5263 5634
imp 5635 89
imp 5636 206
spec 2464 285 2818
spec 5637 142 5638
= 5277 5
imp 5640 89
imp 3114 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 3110 5646
imp 5647 89
imp 3151 5648
imp 5649 89
subst 5650 621 0 2818 2818
mp 5625 5639 5651
subst 5614 142 0 5652 2818
mp 5597 5598 5653
subst 2836 0 1 5580 5654
mp 2656 2818 5655
intro 5656
mp 2641 5501 5657
intro 5658
dne 5659
intro 5660
intro 5661
intro 5662
intro 5663
intro 5664
gen 5665
gen 5666
gen 5667
gen 5668
gen 5669
intro 5670
intro 5671
gen 5672
gen 5673
gen 5674
mp 2671 4708 5675
intro 5676
mp 1032 2818 2818
intro 5678
intro 5679
mp 1034 2818 5680
intro 5681
dne 5682
mp 132 5683 2818
intro 5684
intro 5685
gen 5686
gen 5687
gen 5688
mp 2469 5677 5689
intro 5690
imp 940 1524
* 17 0
+ 5693 1
= 5694 0
imp 5695 89
imp 532 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 332 5701
imp 5702 89
imp 5692 5703
imp 5704 89
= 1895 0
imp 5706 89
imp 1894 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 602 5712
imp 5713 89
imp 943 5714
imp 5715 89
= 2428 0
imp 5717 89
imp 1894 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 602 5723
imp 5724 89
imp 2427 5725
imp 5726 89
imp 5727 119
imp 5716 5728
imp 1440 940
= 162 0
imp 5731 89
imp 1935 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 473 5737
imp 5738 89
imp 5730 5739
imp 5740 89
imp 1440 206
= 1936 0
imp 5743 89
imp 1935 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 473 5749
imp 5750 89
imp 5742 5751
imp 5752 89
imp 5753 119
imp 5741 5754
all 5755
all 5729
all 5757
spec 2444 0 2818
spec 5758 5 5759
spec 5756 1 5760
spec 5729 0 5761
mp 2462 5762 2818
mp 5692 2818 4636
* 5 0
+ 5765 0
= 5766 0
imp 5767 89
imp 332 5768
imp 5769 89
spec 5699 0 2818
mp 332 2818 2818
+ 5693 0
= 5773 1
+ 0 0
add0 0
law 5776
= 5773 5443
mul0 5
law 5779
refl 5766
law 5781
subst 5778 5765 0 5780 5782
subst 5774 5775 0 5777 5783
mp 5767 5772 5784
intro 5785
mp 5770 5771 5786
intro 5787
intro 5788
mp 5702 5764 5789
intro 5790
mp 5705 5763 5791
intro 5792
gen 5793
gen 5794
mp 2465 5691 5795
intro 5796
imp 939 942
imp 1524 942
imp 1290 1457
imp 5800 89
imp 5801 89
imp 265 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 1527
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 1537 1011
imp 1004 5816
imp 5817 89
imp 5815 5818
imp 5819 89
imp 5820 89
imp 5799 5821
imp 5822 89
imp 5823 89
imp 5798 5824
imp 5825 89
imp 5826 942
imp 1438 940
imp 1370 1527
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 1537 1378
imp 1339 5834
imp 5835 89
imp 5833 5836
imp 5837 89
imp 5838 89
imp 1525 5839
imp 5840 89
imp 5841 89
imp 5828 5842
imp 5843 89
imp 5844 940
all 5845
spec 1552 17 2818
spec 5846 5 5847
spec 5827 1 5848
mp 1549 5849 2818
mp 940 2818 5850
intro 5851
gen 5852
mp 2447 2818 5853
intro 5854
dne 5855
intro 5856
gen 5857
gen 5858
mp 2451 5797 5859
intro 5860
mp 1903 2818 2818
intro 5862
intro 5863
mp 1905 2818 5864
intro 5865
dne 5866
= 0 17
imp 5868 89
spec 5419 17 5420
spec 112 17 2818
mp 2840 5870 5871
subst 206 0 17 2818 4635
mp 942 2818 5873
intro 5874
mp 5869 5872 5875
mp 602 5867 5876
= 162 285
imp 5878 89
imp 1935 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 473 5884
imp 5885 89
imp 5730 5886
mp 5885 2818 2818
intro 5888
intro 5889
mp 5887 2818 5890
intro 5891
dne 5892
= 0 127
imp 5894 89
spec 5419 127 5420
spec 112 127 2818
mp 2853 5896 5897
subst 206 0 127 2818 4635
mp 1440 2818 5899
intro 5900
mp 5895 5898 5901
mp 473 5893 5902
imp 2835 202
+ 1926 5
= 5905 285
imp 5906 89
imp 620 5907
imp 5908 89
= 769 621
imp 5910 89
all 5911
imp 5912 89
+ 2254 17
= 5914 621
imp 5915 89
imp 5913 5916
imp 5917 89
= 7 621
imp 5919 89
all 5920
imp 5921 89
+ 1245 1
= 5923 621
imp 5924 89
imp 5922 5925
imp 5926 89
= 142 127
imp 5928 1942
imp 5929 89
imp 5927 5930
imp 5918 5931
= 323 628
imp 5933 89
all 5934
imp 5935 89
+ 2295 127
= 5937 628
imp 5938 89
imp 5936 5939
imp 5940 89
* 621 5
+ 5942 1
= 5943 628
imp 5944 89
imp 2478 5945
imp 5946 89
= 285 5
imp 2656 89
imp 5948 5949
imp 5950 89
imp 5947 5951
imp 5941 5952
all 5953
= 769 794
imp 5955 89
all 5956
imp 5957 89
+ 4790 17
= 5959 794
imp 5960 89
imp 5958 5961
imp 5962 89
= 621 5
imp 5964 1942
imp 5965 89
imp 5269 5966
imp 5963 5967
all 5968
all 5969
= 769 827
imp 5971 89
all 5972
imp 5973 89
* 794 127
+ 5975 17
= 5976 827
imp 5977 89
imp 5974 5978
imp 5979 89
imp 5307 1944
imp 5980 5981
all 5982
all 5983
all 5984
= 1927 1340
imp 5986 89
imp 1925 5987
imp 5988 89
= 1936 1340
imp 5990 89
imp 1935 5991
imp 5992 89
imp 5993 1944
imp 5989 5994
all 5995
all 5996
all 5997
all 5998
spec 1951 285 2818
spec 5999 142 6000
spec 5985 127 6001
spec 5970 5 6002
spec 5954 17 6003
spec 5932 1 6004
mp 5909 6005 2818
mp 5881 6006 2818
mp 2835 2818 2818
intro 6008
intro 6009
mp 5904 6007 6010
intro 6011
dne 6012
intro 6013
mp 5878 2818 2818
intro 6015
intro 6016
mp 5880 2818 6017
intro 6018
dne 6019
mp 5878 6014 6020
intro 6021
mp 1935 2818 2818
intro 6023
intro 6024
mp 5880 2818 6025
intro 6026
dne 6027
mp 1935 6022 6028
intro 6029
mp 5881 6030 2818
mp 2835 2818 6031
intro 6032
gen 6033
mp 5883 5903 6034
intro 6035
dne 6036
intro 6037
mp 1896 2818 2818
intro 6039
intro 6040
mp 1898 2818 6041
intro 6042
dne 6043
mp 1896 6038 6044
intro 6045
mp 1894 2818 2818
intro 6047
intro 6048
mp 1898 2818 6049
intro 6050
dne 6051
mp 1894 6046 6052
intro 6053
mp 1899 6054 2818
mp 37 2818 6055
intro 6056
gen 6057
mp 1901 5877 6058
intro 6059
dne 6060
mp 119 2818 6061
intro 6062
mp 2427 2818 2818
intro 6064
intro 6065
mp 2438 2818 6066
intro 6067
dne 6068
mp 942 6069 2818
subst 1057 1 0 6070 5579
mp 943 2818 2818
intro 6072
intro 6073
mp 1905 2818 6074
intro 6075
dne 6076
mp 942 6077 2818
subst 1941 0 1 6071 6078
mp 119 2818 6079
intro 6080
mp 1005 6063 6081
intro 6082
dne 6083
intro 6084
intro 6085
gen 6086
gen 6087
gen 6088
gen 6089
mp 2445 5861 6090
intro 6091
spec 49 1 2818
* 0 5
= 1 6094
refl 48
law 6096
subst 6095 48 5 2818 6097
subst 1941 48 0 6093 6098
mp 940 2818 6099
intro 6100
gen 6101
mp 2423 2818 6102
intro 6103
dne 6104
intro 6105
gen 6106
mp 2426 6092 6107
intro 6108
= 127 18
imp 2716 942
imp 1287 2735
all 6112
all 6113
imp 6114 1457
imp 6115 89
imp 6116 89
imp 265 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 2357
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 2152 2764
imp 2758 6131
imp 6132 89
imp 6130 6133
imp 6134 89
imp 6135 89
imp 2355 6136
imp 6137 89
imp 6138 89
imp 6111 6139
imp 6140 89
imp 6141 89
all 6142
= 142 1041
imp 2495 2151
imp 4791 2151
imp 3155 2517
all 6147
all 6148
imp 6149 3175
imp 6150 89
imp 6151 89
imp 265 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 4795
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 4801 2563
imp 2557 6166
imp 6167 89
imp 6165 6168
imp 6169 89
imp 6170 89
imp 6146 6171
imp 6172 89
imp 6173 89
imp 6145 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 4816 940
imp 2927 4820
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 4826 2945
imp 2938 6186
imp 6187 89
imp 6185 6188
imp 6189 89
imp 6190 89
imp 6180 6191
imp 6192 89
imp 6193 89
imp 2894 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
+ 142 127
= 1 6200
imp 6199 6201
imp 2716 2252
= 2295 0
imp 6204 2252
imp 2261 2735
all 6206
all 6207
imp 6208 2282
imp 6209 89
imp 6210 89
imp 265 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
= 2294 4790
imp 6220 89
imp 6219 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6204 89
= 2759 69
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6227 6232
imp 2758 6233
imp 6234 89
imp 6226 6235
imp 6236 89
imp 6237 89
imp 6205 6238
imp 6239 89
imp 6240 89
imp 6203 6241
imp 6242 89
= 6200 0
imp 2495 6244
imp 4791 6244
+ 1340 827
= 184 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 2517
all 6252
all 6253
+ 794 628
s 6255
* 6256 5
s 6257
= 769 6258
imp 6259 89
all 6260
imp 6261 89
* 1 6258
+ 6263 127
= 17 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6262 6269
imp 6270 89
imp 6271 89
imp 6254 6272
imp 6273 89
imp 6274 89
imp 265 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 4795
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 6168
imp 6289 89
imp 6290 89
imp 6246 6291
imp 6292 89
imp 6293 89
imp 6245 6294
imp 6295 89
imp 4895 940
imp 3002 4913
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 4919 3017
imp 3011 6303
imp 6304 89
imp 6302 6305
imp 6306 89
imp 6307 89
imp 6297 6308
imp 6309 89
imp 6310 89
imp 2971 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
+ 285 142
= 1 6317
imp 6316 6318
all 6319
imp 6296 6320
imp 4986 940
imp 4964 4990
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 4996 3554
imp 3548 6328
imp 6329 89
imp 6327 6330
imp 6331 89
imp 6332 89
imp 6322 6333
imp 6334 89
imp 6335 89
imp 4950 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 1678
all 6342
imp 6196 6343
all 6344
imp 5042 1644
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 1609 3725
imp 3719 6351
imp 6352 89
imp 6350 6353
imp 6354 89
imp 6355 89
imp 1628 6356
imp 6357 89
imp 6358 89
imp 5027 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 1678
all 6365
imp 3028 6366
all 6367
all 6368
spec 1684 628 2818
spec 6369 2295 6370
spec 6345 1041 6371
spec 6321 59 6372
= 1469 628
imp 6374 89
imp 4555 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
= 2759 17
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 2641 6385
imp 2758 6386
imp 6387 89
imp 6380 6388
imp 6389 89
imp 6390 89
imp 3089 6391
imp 6392 89
imp 6393 89
imp 4541 6394
imp 6395 89
= 1181 794
imp 6397 89
imp 2548 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 2602 4593
imp 2557 6404
imp 6405 89
imp 6403 6406
imp 6407 89
imp 6408 89
imp 3207 6409
imp 6410 89
imp 6411 89
imp 2496 6412
imp 6413 89
* 1 163
= 6415 4793
imp 6416 89
imp 6283 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
= 2558 163
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 4801 6427
imp 2557 6428
imp 6429 89
imp 6422 6430
imp 6431 89
imp 6432 89
imp 6246 6433
imp 6434 89
imp 6435 89
imp 6245 6436
imp 6437 89
imp 3102 6438
imp 6414 6439
imp 2641 6440
imp 2602 6441
imp 3065 6442
= 1469 827
imp 6444 89
imp 3186 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
= 2940 17
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 2939 6455
imp 2938 6456
imp 6457 89
imp 6450 6458
imp 6459 89
imp 6460 89
imp 3366 6461
imp 6462 89
imp 6463 89
imp 3150 6464
imp 6465 89
= 6317 0
imp 2893 6467
imp 4816 6467
+ 1567 1340
= 184 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 2913
all 6475
all 6476
s 2257
* 6478 5
s 6479
= 769 6480
imp 6481 89
all 6482
imp 6483 89
* 1 6480
+ 6485 127
= 17 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6484 6491
imp 6492 89
imp 6493 89
imp 6477 6494
imp 6495 89
imp 6496 89
imp 265 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
= 2294 4818
imp 6506 89
imp 6505 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
= 2940 69
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 4826 6517
imp 2938 6518
imp 6519 89
imp 6512 6520
imp 6521 89
imp 6522 89
imp 6469 6523
imp 6524 89
imp 6525 89
imp 6468 6526
imp 6527 89
imp 3237 6528
imp 6466 6529
imp 2602 6530
imp 2939 6531
imp 4166 6532
all 6533
imp 3401 2618
= 1469 1340
imp 6536 89
imp 3345 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
= 3012 17
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 3424 6547
imp 3011 6548
imp 6549 89
imp 6542 6550
imp 6551 89
imp 6552 89
imp 6535 6553
imp 6554 89
imp 6555 89
imp 3309 6556
imp 6557 89
imp 2895 942
imp 3416 2929
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 3388
imp 6565 89
imp 6566 89
imp 6559 6567
imp 6568 89
imp 6569 89
imp 3400 6570
imp 6571 89
+ 621 17
= 6573 0
imp 2970 6574
imp 4895 6574
+ 2160 794
= 184 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 2988
all 6582
all 6583
+ 1340 621
s 6585
* 6586 5
s 6587
= 769 6588
imp 6589 89
all 6590
imp 6591 89
* 1 6588
+ 6593 127
= 17 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 6592 6599
imp 6600 89
imp 6601 89
imp 6584 6602
imp 6603 89
imp 6604 89
imp 265 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
= 2294 4911
imp 6614 89
imp 6613 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
= 3012 69
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 4919 6625
imp 3011 6626
imp 6627 89
imp 6620 6628
imp 6629 89
imp 6630 89
imp 6576 6631
imp 6632 89
imp 6633 89
imp 6575 6634
imp 6635 89
imp 6572 6636
imp 6558 6637
imp 2939 6638
imp 3424 6639
imp 5158 6640
all 6641
all 6642
= 59 2719
imp 6644 89
all 6645
imp 6646 89
= 1 2160
imp 2121 6648
imp 6647 6649
all 6650
imp 6651 89
imp 3548 6652
imp 6653 89
= 1469 1567
imp 6655 89
imp 3584 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
= 3549 17
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 3628 6666
imp 3548 6667
imp 6668 89
imp 6661 6669
imp 6670 89
imp 6671 89
imp 3741 6672
imp 6673 89
imp 6674 89
imp 3569 6675
imp 6676 89
imp 3485 2252
imp 4986 2252
imp 2261 3508
all 6680
all 6681
imp 6682 2282
imp 6683 89
imp 6684 89
imp 265 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
= 2294 4988
imp 6694 89
imp 6693 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
= 3549 69
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 4996 6705
imp 3548 6706
imp 6707 89
imp 6700 6708
imp 6709 89
imp 6710 89
imp 6679 6711
imp 6712 89
imp 6713 89
imp 6678 6714
imp 6715 89
imp 4946 6716
imp 6677 6717
imp 3424 6718
imp 3628 6719
imp 6654 6720
all 6721
all 6722
all 6723
= 59 2501
imp 6725 89
all 6726
imp 6727 89
= 1 2719
imp 2121 6729
imp 6728 6730
all 6731
imp 6732 89
imp 3719 6733
imp 6734 89
= 1469 2160
imp 6736 89
imp 3755 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
= 3720 17
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 3799 6747
imp 3719 6748
imp 6749 89
imp 6742 6750
imp 6751 89
imp 6752 89
imp 3910 6753
imp 6754 89
imp 6755 89
imp 3740 6756
imp 6757 89
imp 3791 1644
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 6353
imp 6764 89
imp 6765 89
imp 2216 6766
imp 6767 89
imp 6768 89
imp 3775 6769
imp 6770 89
imp 3677 2252
imp 5065 2252
imp 2261 3696
all 6774
all 6775
imp 6776 2282
imp 6777 89
imp 6778 89
imp 265 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
= 2294 3830
imp 6788 89
imp 6787 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
= 3720 69
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 5074 6799
imp 3719 6800
imp 6801 89
imp 6794 6802
imp 6803 89
imp 6804 89
imp 6773 6805
imp 6806 89
imp 6807 89
imp 6772 6808
imp 6809 89
imp 6771 6810
imp 6758 6811
imp 1609 6812
imp 3799 6813
imp 6735 6814
all 6815
all 6816
all 6817
all 6818
= 59 2897
imp 6820 89
all 6821
imp 6822 89
= 1 2501
imp 2121 6824
imp 6823 6825
all 6826
imp 6827 89
imp 3888 6828
imp 6829 89
imp 3924 2192
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
= 3889 17
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 2152 6840
imp 3888 6841
imp 6842 89
imp 6835 6843
imp 6844 89
imp 6845 89
imp 2159 6846
imp 6847 89
imp 6848 89
imp 3909 6849
imp 6850 89
imp 3960 1644
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 5127
imp 6857 89
imp 6858 89
imp 2216 6859
imp 6860 89
imp 6861 89
imp 3944 6862
imp 6863 89
imp 3847 2252
imp 2261 3865
all 6866
all 6867
imp 6868 2282
imp 6869 89
imp 6870 89
imp 265 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 2297
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
= 3889 69
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 2303 6889
imp 3888 6890
imp 6891 89
imp 6884 6892
imp 6893 89
imp 6894 89
imp 2256 6895
imp 6896 89
imp 6897 89
imp 6865 6898
imp 6899 89
imp 6864 6900
imp 6851 6901
imp 1609 6902
imp 2152 6903
imp 6830 6904
all 6905
all 6906
all 6907
all 6908
all 6909
spec 2330 628 2818
spec 6910 621 6911
spec 6819 285 6912
spec 6724 127 6913
spec 6643 17 6914
spec 6534 5 6915
spec 6443 1 6916
mp 3054 6917 2818
mp 2641 6918 2818
mp 2152 6919 2818
mp 6396 6920 2818
mp 6141 6921 2818
mp 6243 6373 6922
spec 6202 142 6923
mp 6179 6924 2818
mp 6144 2818 6925
intro 6926
gen 6927
mp 6143 2818 6928
intro 6929
dne 6930
mp 6110 2818 6931
intro 6932
gen 6933
mp 2375 2818 6934
intro 6935
dne 6936
intro 6937
intro 6938
intro 6939
gen 6940
gen 6941
gen 6942
intro 6943
intro 6944
intro 6945
gen 6946
gen 6947
gen 6948
mp 2420 6109 6949
intro 6950
imp 2716 6244
imp 6204 6244
imp 6251 2735
all 6954
all 6955
imp 6956 6272
imp 6957 89
imp 6958 89
imp 265 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
* 1 462
= 6968 4790
imp 6969 89
imp 6967 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
= 2759 462
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6227 6980
imp 2758 6981
imp 6982 89
imp 6975 6983
imp 6984 89
imp 6985 89
imp 6953 6986
imp 6987 89
imp 6988 89
imp 6952 6989
imp 6990 89
imp 4555 2192
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 2152 6385
imp 2758 6997
imp 6998 89
imp 6996 6999
imp 7000 89
imp 7001 89
imp 2159 7002
imp 7003 89
imp 7004 89
imp 4541 7005
imp 7006 89
imp 2495 6467
imp 4791 6467
imp 6474 2517
all 7010
all 7011
imp 7012 6494
imp 7013 89
imp 7014 89
imp 265 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
* 1 1926
= 7024 4793
imp 7025 89
imp 7023 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
= 2558 1926
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 4801 7036
imp 2557 7037
imp 7038 89
imp 7031 7039
imp 7040 89
imp 7041 89
imp 7009 7042
imp 7043 89
imp 7044 89
imp 7008 7045
imp 7046 89
= 250 51
imp 7048 89
all 7049
imp 7050 89
spec 196 51 2818
= 2889 5
imp 7053 89
all 7054
imp 7055 89
imp 7056 4359
imp 2938 7057
imp 123 4359
imp 2697 7059
all 7060
spec 140 249 2818
spec 7061 794 7062
spec 7058 51 7063
mp 2557 2818 2818
intro 7065
intro 7066
mp 3064 2818 7067
intro 7068
dne 7069
mp 2557 7064 7070
mp 2495 7071 2818
mp 7051 7052 7072
intro 7073
dne 7074
intro 7075
mp 7008 2818 7076
= 0 4790
= 328 4793
imp 7079 89
all 7080
imp 7081 89
imp 361 5417
spec 204 0 2818
spec 7083 4790 7084
= 328 5331
imp 7086 89
all 7087
imp 7088 89
imp 361 7089
imp 3291 7090
spec 368 628 2818
spec 7091 621 7092
= 0 628
imp 7094 89
= 2 794
imp 7096 89
all 7097
imp 7098 89
spec 5419 628 5420
spec 112 628 2818
mp 7099 7100 7101
subst 206 0 628 2818 4635
mp 2579 2818 7103
intro 7104
mp 7095 7102 7105
mp 3132 7093 7106
mp 2618 2818 5424
intro 7108
mp 5411 5423 7109
mp 3110 7107 7110
mp 7082 7085 7111
= 1 4793
refl 4790
law 7114
subst 7113 4790 0 2818 7115
mp 7078 7112 7116
intro 7117
mp 4791 7118 2818
intro 7119
dne 7120
intro 7121
mp 7009 2818 7122
s 1926
+ 7124 1
= 7125 6258
imp 7126 89
all 7127
imp 7128 89
+ 6263 1926
= 17 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7129 7135
imp 7136 89
imp 7137 89
imp 6956 7138
imp 7139 89
imp 7140 89
imp 265 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
* 59 462
= 7150 4790
imp 7151 89
imp 7149 7152
imp 7153 89
spec 7029 59 2818
= 1247 6480
imp 7156 89
all 7157
imp 7158 89
+ 6485 1245
= 17 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7159 7165
imp 7166 89
imp 7167 89
imp 7012 7168
imp 7169 89
imp 7170 89
imp 265 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 2548 7179
imp 787 2913
all 7181
all 7182
imp 7183 881
imp 7184 89
imp 7185 89
imp 265 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
+ 2160 621
= 184 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 2913
all 7200
all 7201
* 621 127
s 7203
+ 7204 1
+ 1340 142
s 7206
* 7207 5
s 7208
= 7205 7209
imp 7210 89
all 7211
imp 7212 89
* 1 7209
+ 7214 7203
= 17 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7213 7220
imp 7221 89
imp 7222 89
imp 7202 7223
imp 7224 89
imp 7225 89
imp 265 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7194 7234
all 7235
imp 2500 2735
all 7237
all 7238
= 323 2523
imp 7240 89
all 7241
imp 7242 89
+ 2528 142
= 17 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7243 7249
imp 7250 89
imp 7251 89
imp 7239 7252
imp 7253 89
imp 7254 89
imp 265 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 787 2988
all 7264
all 7265
imp 7266 881
imp 7267 89
imp 7268 89
imp 265 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
+ 2719 621
= 184 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 2988
all 7283
all 7284
+ 1567 142
s 7286
* 7287 5
s 7288
= 1247 7289
imp 7290 89
all 7291
imp 7292 89
* 1 7289
+ 7294 1245
= 17 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7293 7300
imp 7301 89
imp 7302 89
imp 7285 7303
imp 7304 89
imp 7305 89
imp 265 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7277 7314
all 7315
all 7316
imp 6160 7317
imp 787 3508
all 7319
all 7320
imp 7321 881
imp 7322 89
imp 7323 89
imp 265 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 1241 3508
all 7333
all 7334
imp 7335 1265
imp 7336 89
imp 7337 89
imp 265 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7332 7346
all 7347
all 7348
imp 7194 7349
all 7350
spec 1282 794 2818
spec 7351 285 7352
spec 7318 5 7353
mp 7263 7354 2818
spec 7236 142 7355
spec 7180 1 7356
mp 4555 7357 2818
mp 7149 2818 7358
* 69 1926
= 7360 1
* 5 127
* 7362 1469
* 2049 7362
= 7364 1
* 628 1469
* 794 7362
= 7367 2759
refl 7366
law 7369
subst 7368 1469 621 2818 7370
* 1 7362
= 7364 7372
refl 7363
law 7374
subst 7373 7362 628 2818 7375
subst 7365 7366 4790 7371 7376
* 5 2054
* 1 7378
= 1 7364
* 1 2054
* 5 7381
* 127 142
* 5 7383
* 17 7384
= 7385 1
* 64 2054
* 5 17
* 7388 1
* 5 70
= 7389 7390
spec 86 1 2818
spec 85 5 7392
spec 7391 2054 7393
* 59 2054
* 69 7383
* 1 7383
= 7396 7397
= 70 1469
spec 66 5 2818
spec 7399 1 7400
refl 7395
law 7402
subst 7398 59 64 7401 7403
= 1 7396
* 163 1
* 127 59
= 7406 7407
all 7408
spec 86 5 2818
spec 7409 1 7410
spec 84 2054 7411
subst 7405 7395 7382 7412 7403
subst 7386 7395 7387 7404 7413
subst 7386 7387 7379 7394 7414
* 127 1469
* 5 7416
* 142 7362
* 17 7418
= 7419 70
= 7418 1
* 5 1926
= 7422 59
* 1 142
= 1006 7424
spec 66 127 2818
spec 7425 17 7426
refl 6968
law 7428
subst 7423 462 2054 7427 7429
* 1181 17
* 5 142
* 7432 1
* 5 1006
= 7433 7434
spec 85 127 7392
spec 7435 17 7436
* 370 17
* 1832 127
= 7439 1181
spec 7425 1 7426
refl 7438
law 7442
subst 7440 370 1181 7441 7443
= 1 7439
* 1832 1
* 142 59
= 7446 7447
* 1800 1
* 285 59
= 7449 7450
all 7451
spec 86 127 2818
spec 7452 1 7453
spec 7448 17 7454
subst 7445 7438 7416 7455 7443
subst 7421 7438 7431 7444 7456
subst 7421 7431 6968 7437 7457
subst 7421 6968 7381 7430 7458
refl 7417
law 7460
subst 7420 7416 7381 7459 7461
* 2049 1
* 17 1006
= 7463 7464
spec 7409 127 7410
spec 7465 1469 7466
subst 7365 7417 7382 7462 7467
subst 7365 7382 7379 7415 7468
subst 7380 7363 7379 7469 7375
* 64 462
* 7388 1926
= 7472 7389
refl 7471
law 7474
subst 7473 462 2054 7427 7475
= 7360 7024
refl 7150
law 7478
subst 7477 59 64 7401 7479
subst 7361 7471 7387 7476 7480
subst 7361 7387 7379 7394 7481
subst 7361 7379 7363 7470 7482
subst 7361 7363 4790 7377 7483
mp 7151 7359 7484
intro 7485
mp 7154 7155 7486
intro 7487
mp 7031 2818 7488
= 2558 142
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
= 2940 285
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
= 2940 1800
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 2945 7504
imp 7499 7505
imp 4166 7506
imp 3017 6625
imp 6547 7508
imp 5158 7509
all 7510
spec 2134 794 2818
spec 7511 127 7512
spec 7507 17 7513
mp 3065 7514 2818
= 7424 794
imp 7516 89
imp 6160 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 2602 7494
imp 2557 7523
imp 7524 89
imp 7522 7525
imp 7526 89
imp 7527 89
imp 3128 7528
imp 7529 89
imp 7530 89
imp 6145 7531
imp 7532 89
imp 2893 2618
imp 3314 2913
all 7535
all 7536
imp 7537 3334
imp 7538 89
imp 7539 89
imp 265 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7548 2929
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7553 2948
imp 7554 89
imp 7555 89
imp 3287 7556
imp 7557 89
imp 7558 89
imp 7534 7559
imp 7560 89
imp 7561 2947
imp 3002 3418
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 3427
imp 7568 89
imp 7569 89
imp 5028 7570
imp 7571 89
imp 7572 89
imp 2971 7573
imp 7574 89
imp 7575 3426
all 7576
imp 4964 995
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 1005 3554
imp 3548 7583
imp 7584 89
imp 7582 7585
imp 7586 89
imp 7587 89
imp 943 7588
imp 7589 89
imp 7590 89
imp 4950 7591
imp 7592 89
imp 7593 7584
all 7594
all 7595
spec 1510 794 2818
spec 7596 628 7597
spec 7577 285 7598
spec 7562 127 7599
mp 7533 7600 2818
mp 2557 7601 7070
mp 2602 7602 2818
mp 7494 7515 7603
imp 2548 4557
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 2641 4593
imp 2557 7610
imp 7611 89
imp 7609 7612
imp 7613 89
imp 7614 89
imp 3106 7615
imp 7616 89
imp 7617 89
imp 2496 7618
imp 7619 89
imp 3186 2596
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 3229
imp 7626 89
imp 7627 89
imp 3128 7628
imp 7629 89
imp 7630 89
imp 3150 7631
imp 7632 89
imp 7633 3228
imp 3002 2929
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 3388
imp 7640 89
imp 7641 89
imp 2896 7642
imp 7643 89
imp 7644 89
imp 2971 7645
imp 7646 89
imp 7647 3387
all 7648
spec 7596 621 7597
spec 7649 142 7650
spec 7634 17 7651
mp 7620 7652 2818
mp 2557 7653 7070
mp 2641 7654 2818
mp 4593 7604 7655
intro 7656
intro 7657
mp 7038 7489 7658
intro 7659
mp 7041 7123 7660
intro 7661
mp 7044 7077 7662
intro 7663
intro 7664
mp 2191 2818 2818
intro 7666
intro 7667
mp 6992 2818 7668
intro 7669
dne 7670
mp 2191 7665 7671
intro 7672
mp 4555 2818 2818
intro 7674
intro 7675
mp 6992 2818 7676
intro 7677
dne 7678
mp 4555 7673 7679
intro 7680
mp 6993 7681 2818
mp 7047 2818 7682
intro 7683
gen 7684
mp 6995 2818 7685
intro 7686
dne 7687
intro 7688
mp 6998 2818 2818
intro 7690
intro 7691
mp 7000 2818 7692
intro 7693
dne 7694
mp 6998 7689 7695
intro 7696
mp 6996 2818 2818
intro 7698
intro 7699
mp 7000 2818 7700
intro 7701
dne 7702
mp 6996 7697 7703
intro 7704
mp 7001 2818 2818
intro 7706
intro 7707
mp 7003 2818 7708
intro 7709
dne 7710
mp 7001 7705 7711
intro 7712
mp 2159 2818 2818
intro 7714
intro 7715
mp 7003 2818 7716
intro 7717
dne 7718
mp 2159 7713 7719
intro 7720
mp 7004 2818 2818
intro 7722
intro 7723
mp 7006 2818 7724
intro 7725
dne 7726
mp 7004 7721 7727
intro 7728
mp 4541 2818 2818
intro 7730
intro 7731
mp 7006 2818 7732
intro 7733
dne 7734
mp 4541 7729 7735
intro 7736
mp 7007 7737 2818
intro 7738
mp 2193 2818 7668
intro 7740
dne 7741
mp 2191 7739 7742
intro 7743
mp 2190 2818 2818
intro 7745
intro 7746
mp 2193 2818 7747
intro 7748
dne 7749
mp 2190 7744 7750
intro 7751
mp 2194 7752 2818
mp 6991 2818 7753
intro 7754
gen 7755
mp 2196 2818 7756
intro 7757
dne 7758
intro 7759
mp 2205 2818 2818
intro 7761
intro 7762
mp 2207 2818 7763
intro 7764
dne 7765
mp 2205 7760 7766
intro 7767
mp 2197 2818 2818
intro 7769
intro 7770
mp 2207 2818 7771
intro 7772
dne 7773
mp 2197 7768 7774
intro 7775
mp 2208 2818 2818
intro 7777
intro 7778
mp 2210 2818 7779
intro 7780
dne 7781
mp 2208 7776 7782
intro 7783
mp 2210 2818 7716
intro 7785
dne 7786
mp 2159 7784 7787
intro 7788
mp 2211 2818 2818
intro 7790
intro 7791
mp 2213 2818 7792
intro 7793
dne 7794
mp 2211 7789 7795
intro 7796
mp 2158 2818 2818
intro 7798
intro 7799
mp 2213 2818 7800
intro 7801
dne 7802
mp 2158 7797 7803
intro 7804
mp 2214 7805 2818
intro 7806
intro 7807
intro 7808
intro 7809
intro 7810
gen 7811
gen 7812
gen 7813
gen 7814
gen 7815
gen 7816
gen 7817
mp 2331 6951 7818
intro 7819
imp 378 1074
imp 1074 378
imp 7822 89
imp 7821 7823
imp 606 2093
all 7825
imp 481 1123
imp 397 7827
all 7828
= 59 161
imp 7830 89
all 7831
imp 7832 89
imp 7833 397
imp 397 7833
imp 7835 89
imp 7834 7836
imp 7837 89
imp 7829 7838
all 7839
spec 2119 5 2818
spec 7840 1 7841
spec 2117 17 7842
= 1 142
imp 2121 7844
imp 481 7845
all 7846
imp 7847 89
imp 1004 7848
mp 7847 2818 2818
intro 7850
intro 7851
mp 7849 2818 7852
intro 7853
dne 7854
spec 7846 1 7855
mp 606 7856 2818
mp 2121 7857 2818
subst 606 1 127 7858 2818
mp 1858 2818 7859
intro 7860
dne 7861
intro 7862
intro 7863
gen 7864
mp 7826 7843 7865
mp 7821 2818 2818
intro 7867
intro 7868
mp 7824 7866 7869
intro 7870
dne 7871
mp 378 7872 2818
mp 1074 2818 7873
intro 7874
intro 7875
intro 7876
intro 7877
gen 7878
gen 7879
gen 7880
mp 2135 7820 7881
intro 7882
imp 2058 397
imp 397 2058
imp 7885 89
imp 7884 7886
= 59 7383
imp 7888 89
all 7889
imp 7890 89
imp 7891 525
imp 525 7891
imp 7893 89
imp 7892 7894
imp 7895 89
imp 7829 7896
imp 7833 606
imp 606 7833
imp 7899 89
imp 7898 7900
imp 7901 89
imp 2095 7902
all 7903
spec 2107 5 2818
spec 7904 17 7905
spec 7897 1 7906
mp 2111 7907 2818
mp 7884 2818 2818
intro 7909
intro 7910
mp 7887 7908 7911
intro 7912
dne 7913
= 370 1181
spec 66 17 2818
spec 7915 5 7916
subst 1070 69 7388 7917 2818
mp 2058 7914 7918
intro 7919
mp 2112 2818 7920
= 1 462
refl 69
law 7923
subst 7922 69 7388 7917 7924
= 70 127
imp 7926 89
all 7927
imp 7928 89
= 70 163
imp 7930 89
all 7931
imp 7932 89
imp 7929 7933
spec 381 1 2818
spec 380 5 7935
spec 7934 17 7936
mp 397 7937 2818
subst 1070 7388 69 7925 7938
intro 7939
mp 2113 7921 7940
intro 7941
intro 7942
gen 7943
gen 7944
gen 7945
mp 2120 7883 7946
intro 7947
* 17 51
spec 53 17 2818
= 59 163
imp 7951 89
all 7952
imp 7953 89
imp 525 2080
imp 397 7955
all 7956
imp 7957 89
imp 2076 7958
imp 7959 89
imp 7960 89
imp 97 7961
imp 7962 89
= 55 127
imp 7964 89
all 7965
imp 7966 89
imp 606 2080
imp 525 7968
all 7969
imp 7970 89
imp 7967 7971
imp 7972 89
imp 7973 89
imp 2076 7974
imp 7975 89
= 59 1926
imp 7977 89
all 7978
imp 7979 89
* 142 51
= 59 7981
imp 7982 89
all 7983
imp 7984 89
imp 7980 7985
imp 7833 7986
imp 7976 7987
= 55 142
imp 7989 89
all 7990
imp 7991 89
imp 481 2080
imp 606 7993
all 7994
imp 7995 89
imp 7992 7996
imp 7997 89
imp 7998 89
imp 7967 7999
imp 8000 89
= 59 7949
imp 8002 89
all 8003
imp 8004 89
imp 2053 8005
imp 2058 8006
imp 8001 8007
all 8008
imp 2034 606
imp 481 8010
all 8011
imp 8012 89
imp 2026 8013
imp 8014 89
imp 8015 89
imp 2030 8016
imp 8017 89
imp 2048 2058
imp 2053 8019
imp 8018 8020
all 8021
all 8022
spec 2065 1 2818
spec 2064 5 8024
spec 8023 51 8025
spec 8009 17 8026
spec 7988 1 8027
spec 2091 1 2818
spec 2090 5 8029
mp 2095 8030 2818
mp 7963 8028 8031
= 1469 70
spec 7952 17 2818
= 1 163
spec 7915 1 7916
refl 70
law 8037
subst 8035 70 1469 8036 8038
mp 8033 8034 8039
intro 8040
mp 7954 8032 8041
mp 2099 8042 2818
subst 1070 7949 17 7950 8043
intro 8044
mp 2100 2818 8045
= 70 142
imp 8047 89
all 8048
imp 8049 89
= 70 1832
imp 8051 89
all 8052
imp 8053 89
imp 8050 8054
spec 380 17 7935
spec 8055 5 8056
mp 525 8057 2818
intro 8058
mp 2101 8046 8059
intro 8060
intro 8061
gen 8062
gen 8063
gen 8064
mp 2108 7948 8065
intro 8066
spec 97 5 2818
mp 2076 2818 8068
spec 97 1 2818
mp 97 2818 8070
spec 2068 1 2818
spec 2067 51 8072
spec 7825 1 2818
mp 525 8074 2818
mp 397 8075 2818
mp 1123 8073 8076
intro 8077
intro 8078
gen 8079
mp 2083 8071 8080
intro 8081
mp 2086 8069 8082
intro 8083
intro 8084
gen 8085
gen 8086
mp 2092 8067 8087
intro 8088
subst 1074 5 1 2818 4382
intro 8090
gen 8091
gen 8092
mp 2069 8089 8093
intro 8094
* 127 621
= 59 8096
imp 8097 89
all 8098
imp 8099 89
= 59 901
imp 8101 89
all 8102
imp 8103 89
* 142 628
= 59 8105
imp 8106 89
all 8107
imp 8108 89
* 142 621
= 59 8110
imp 8111 89
all 8112
imp 8113 89
imp 8114 397
imp 8109 8115
all 8116
imp 8117 89
imp 8104 8118
imp 8119 89
imp 8120 89
imp 8100 8121
imp 8122 89
imp 8123 89
all 8124
* 285 794
= 59 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 1752
all 8131
imp 8132 89
imp 397 8133
imp 8134 89
imp 8135 89
imp 8109 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
spec 2017 7432 2818
spec 8141 7362 8142
= 70 7383
imp 8144 89
all 8145
imp 8146 89
= 370 901
imp 8148 89
all 8149
imp 8150 89
= 370 8096
imp 8152 89
all 8153
imp 8154 89
mp 8120 2818 2818
intro 8156
intro 8157
mp 8122 2818 8158
intro 8159
dne 8160
mp 8117 2818 2818
intro 8162
intro 8163
mp 8119 8161 8164
intro 8165
dne 8166
spec 8116 17 8167
= 2044 2044
spec 8153 285 2818
refl 2044
law 8171
mp 8169 8170 8172
intro 8173
mp 8155 8168 8174
= 2049 2049
spec 8149 142 2818
refl 2049
law 8178
mp 8176 8177 8179
intro 8180
mp 8151 8175 8181
* 142 285
= 370 8183
imp 8184 89
all 8185
imp 8186 89
= 70 8183
imp 8188 89
all 8189
imp 8190 89
imp 1074 1010
imp 1858 8192
imp 1070 1377
imp 1481 8194
all 8195
spec 1078 17 2818
spec 8196 5 8197
spec 8193 7383 8198
= 370 8110
imp 8200 89
all 8201
imp 8202 89
= 370 8105
imp 8204 89
all 8205
imp 8206 89
* 285 628
= 59 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 525
imp 8130 8213
= 70 8110
imp 8215 89
all 8216
imp 8217 89
all 8214
imp 8219 89
imp 8218 8220
= 70 8105
imp 8222 89
all 8223
imp 8224 89
imp 8221 89
imp 8226 89
imp 8225 8227
mp 8226 2818 2818
intro 8229
intro 8230
mp 8228 2818 8231
intro 8232
dne 8233
mp 8219 2818 2818
intro 8235
intro 8236
mp 8221 8234 8237
intro 8238
dne 8239
spec 8214 17 8240
mp 8207 8241 2818
mp 8203 8242 2818
mp 374 8199 8243
* 285 621
= 59 8245
imp 8246 89
all 8247
imp 8248 89
* 285 17
* 8250 1
= 8251 1800
imp 8252 89
all 8253
imp 8254 89
imp 1070 8255
* 621 17
* 8257 1
= 8258 5942
imp 8259 89
all 8260
imp 8261 89
imp 1070 8262
all 8263
spec 2021 127 2818
spec 8264 1 8265
spec 8256 142 8266
imp 3998 2034
imp 2143 8268
= 1373 621
imp 8270 89
all 8271
imp 8272 89
all 8269
imp 8274 89
imp 8273 8275
= 1373 628
imp 8277 89
all 8278
imp 8279 89
imp 8276 89
imp 8281 89
imp 8280 8282
mp 8281 2818 2818
intro 8284
intro 8285
mp 8283 2818 8286
intro 8287
dne 8288
mp 8274 2818 2818
intro 8290
intro 8291
mp 8276 8289 8292
intro 8293
dne 8294
spec 8269 1 8295
= 7446 8105
imp 8297 89
all 8298
imp 8299 89
imp 8255 1070
imp 1609 8301
imp 8262 1070
imp 2152 8303
all 8304
spec 1334 127 2818
spec 8305 1 8306
spec 8302 621 8307
mp 1477 8308 2818
= 1 1832
refl 370
law 8311
subst 8310 370 5 2818 8312
mp 8225 2818 2818
intro 8314
intro 8315
mp 8228 2818 8316
intro 8317
dne 8318
subst 8130 5 370 8313 8319
mp 8300 8309 8320
mp 3998 8296 8321
= 7446 8110
imp 8323 89
all 8324
imp 8325 89
spec 8302 285 8307
mp 1477 8327 2818
mp 8218 2818 2818
intro 8329
intro 8330
mp 8221 8234 8331
intro 8332
dne 8333
subst 8212 5 370 8313 8334
mp 8326 8328 8335
mp 2034 8322 8336
mp 481 8267 8337
subst 8249 370 5 2818 8338
mp 8191 8244 8339
mp 8187 2818 8340
intro 8341
gen 8342
mp 1073 8182 8343
intro 8344
dne 8345
mp 8147 2818 8346
intro 8347
gen 8348
mp 8125 8143 8349
intro 8350
dne 8351
mp 2058 2818 8352
intro 8353
= 1 2054
= 1181 0
subst 1678 5 0 2818 4373
spec 49 17 2818
subst 8356 0 5 8357 8358
refl 7388
law 8360
subst 8355 7388 0 8359 8361
spec 102 1 2818
subst 1070 0 7388 8362 8363
mp 2058 2818 8364
intro 8365
mp 2332 8354 8366
intro 8367
dne 8368
intro 8369
intro 8370
intro 8371
gen 8372
gen 8373
gen 8374
gen 8375
gen 8376
mp 2066 8095 8377
intro 8378
* 1926 1
= 8380 161
imp 8381 89
all 8382
imp 8383 89
spec 8382 1 2818
* 1926 5
= 8386 1
* 127 70
* 142 163
= 8389 1006
refl 8388
law 8391
subst 8390 70 5 2818 8392
= 1 8389
= 8389 1
subst 8390 70 1469 8036 8392
subst 8395 7416 7381 7459 8396
subst 8394 8388 7381 8397 8392
* 2054 1
* 7383 5
= 8400 1
* 17 1181
* 127 7432
= 8403 1
* 1469 127
* 7362 1
* 5 370
= 8406 8407
spec 85 17 7392
spec 8408 127 8409
* 70 127
* 163 142
= 8412 7424
refl 8411
law 8414
subst 8413 70 1469 8036 8415
= 1 8412
all 7448
spec 86 17 2818
spec 8418 1 8419
spec 7408 127 8420
subst 8417 8411 8402 8421 8415
subst 8404 8411 8405 8416 8422
subst 8404 8405 7381 8410 8423
* 17 370
* 127 1832
= 8426 370
refl 8425
law 8428
subst 8427 370 1181 7441 8429
* 7383 1
* 127 1006
= 8431 8432
spec 8418 127 8419
spec 8433 1 8434
subst 8401 8425 8402 8430 8435
subst 8401 8402 7381 8424 8436
= 8386 64
refl 1326
law 8439
subst 8438 462 2054 7427 8440
subst 8387 8399 7381 8437 8441
subst 8387 7381 8388 8398 8442
subst 8387 8388 163 8393 8443
mp 1327 8385 8444
intro 8445
mp 8384 2818 8446
intro 8447
gen 8448
mp 1069 2818 8449
intro 8450
dne 8451
intro 8452
gen 8453
gen 8454
gen 8455
mp 2022 8379 8456
intro 8457
= 25 17
imp 8459 89
all 8460
imp 8461 89
= 128 127
imp 8463 89
all 8464
imp 8465 89
imp 481 1752
all 8467
imp 8468 89
imp 397 8469
imp 8470 89
imp 8471 89
imp 606 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8466 8477
imp 2824 2012
all 8479
spec 2015 5 2818
spec 8480 5 8481
spec 8478 1 8482
spec 107 5 2818
mp 8462 8483 8484
gen 8485
gen 8486
mp 2018 8458 8487
intro 8488
= 25 412
imp 8490 89
all 8491
imp 8492 89
imp 8493 2012
all 8494
all 8495
imp 2015 8496
all 8497
imp 2680 2012
all 8499
all 8500
ind 2015
imp 525 1691
all 8503
imp 8504 89
imp 92 8505
imp 8506 89
imp 8507 89
imp 397 8508
imp 8509 89
spec 2010 1 2818
imp 525 525
imp 397 8512
all 8513
imp 8514 89
imp 4380 8515
imp 8516 89
imp 8517 89
imp 1070 8518
imp 8519 89
spec 1689 5 2818
mp 2680 8521 2818
subst 1678 5 0 8522 4373
spec 1699 1 2818
subst 8520 0 5 8523 8524
mp 8510 8511 8525
intro 8526
intro 8527
gen 8528
gen 8529
mp 8501 8502 8530
imp 942 1057
= 1717 17
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
imp 532 8537
imp 8538 89
imp 602 8539
imp 8540 89
imp 8532 8541
imp 8542 89
imp 8543 89
all 8544
spec 1750 1 2818
spec 1749 5 8546
imp 2003 89
all 8548
imp 8549 89
imp 1884 89
all 8551
imp 3442 2012
= 25 621
imp 8554 89
all 8555
imp 8556 89
imp 8557 2012
all 8558
spec 8559 1 2818
spec 8553 17 8560
= 7 322
imp 8562 89
all 8563
imp 8564 89
spec 247 1 2818
spec 246 127 8566
= 128 322
imp 8568 89
all 8569
imp 8570 89
imp 739 201
imp 1983 8572
= 769 17
imp 8574 89
all 8575
imp 8576 89
= 769 5
imp 8578 89
all 8579
imp 8580 89
imp 123 8581
imp 8577 8582
all 8583
spec 140 208 2818
spec 8584 17 8585
spec 8573 412 8586
mp 8540 2818 2818
intro 8588
intro 8589
mp 8542 2818 8590
intro 8591
dne 8592
mp 602 8593 5876
mp 532 2818 2818
intro 8595
intro 8596
mp 8538 8594 8597
intro 8598
dne 8599
mp 532 8587 8600
mp 8571 8601 2818
mp 8565 8567 8602
mp 477 8561 8603
imp 2034 1868
all 8605
imp 8606 89
imp 606 8607
imp 8608 89
imp 8609 89
imp 481 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
spec 8613 1 2818
= 17 127
imp 1565 8617
= 328 285
imp 8619 89
all 8620
imp 8621 89
+ 1373 127
= 8623 142
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 1925 8628
imp 8629 89
imp 8622 8630
imp 8631 89
imp 8618 8632
imp 8633 89
imp 2034 397
imp 606 8635
all 8636
imp 8637 89
imp 481 8638
imp 8639 89
imp 8640 89
imp 525 8641
imp 8642 89
imp 8643 8612
imp 8634 8644
= 5 142
imp 2151 8646
+ 1610 17
= 8648 285
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 787 8653
imp 8654 89
imp 2474 8655
imp 8656 89
imp 8647 8657
imp 8658 89
imp 3998 397
imp 525 8660
all 8661
imp 8662 89
imp 2034 8663
imp 8664 89
imp 8665 89
imp 397 8666
imp 8667 89
imp 3998 8635
all 8669
imp 8670 89
imp 481 8671
imp 8672 89
imp 8673 89
imp 2034 8674
imp 8675 89
imp 8668 8676
imp 8659 8677
all 8678
imp 2618 1978
+ 2198 17
= 8681 127
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 947 8686
imp 8687 89
imp 3110 8688
imp 8689 89
imp 8680 8690
imp 8691 89
imp 2143 397
imp 525 8693
all 8694
imp 8695 89
imp 3998 8696
imp 8697 89
imp 8698 89
imp 397 8699
imp 8700 89
imp 2143 1761
all 8702
imp 8703 89
imp 525 8704
imp 8705 89
imp 8706 89
imp 3998 8707
imp 8708 89
imp 8701 8709
imp 8692 8710
all 8711
all 8712
spec 2008 127 2818
spec 8713 17 8714
spec 8679 5 8715
spec 8645 1 8716
mp 1995 8717 2818
mp 1884 8718 2818
mp 2003 8616 8719
intro 8720
mp 8615 2818 8721
intro 8722
gen 8723
mp 8552 8604 8724
intro 8725
dne 8726
mp 8550 2818 8727
intro 8728
gen 8729
mp 8545 8547 8730
intro 8731
dne 8732
mp 2012 2818 8733
intro 8734
subst 8520 0 5 8357 8524
mp 8510 8511 8736
intro 8737
mp 2012 2818 8738
intro 8739
mp 2332 8735 8740
intro 8741
dne 8742
intro 8743
gen 8744
gen 8745
intro 8746
gen 8747
mp 8498 8531 8748
mp 2016 8489 8749
intro 8750
imp 481 8635
all 8752
imp 8753 89
imp 481 8754
imp 8755 89
imp 8756 89
imp 606 8757
imp 8758 89
imp 8759 8612
imp 2034 1752
all 8761
imp 8762 89
imp 397 8763
imp 8764 89
imp 8765 89
imp 481 8766
imp 8767 89
imp 525 8635
all 8769
imp 8770 89
imp 481 8771
imp 8772 89
imp 8773 89
imp 397 8774
imp 8775 89
imp 8768 8776
all 8777
spec 1772 17 2818
spec 8778 127 8779
spec 8760 1 8780
+ 142 1373
= 1810 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
+ 142 5942
+ 285 1610
= 8790 8791
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8643 8759
imp 8798 8799
+ 285 5264
+ 127 2198
= 8801 8802
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 481 8660
all 8810
imp 8811 89
imp 2034 8812
imp 8813 89
imp 8814 89
imp 606 8815
imp 8816 89
imp 8817 8668
imp 8809 8818
all 8819
+ 142 5302
+ 127 2759
= 8821 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 606 8693
all 8830
imp 8831 89
imp 3998 8832
imp 8833 89
imp 8834 89
imp 525 8835
imp 8836 89
imp 8837 8701
imp 8829 8838
all 8839
all 8840
spec 1889 127 2818
spec 8841 5 8842
spec 8820 17 8843
spec 8800 1 8844
imp 1565 1715
+ 1373 5
= 8847 142
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 1935 8852
imp 8853 89
imp 8622 8854
imp 8855 89
imp 8846 8856
imp 8857 89
+ 17 5942
= 8859 8791
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8858 8866
imp 940 7844
= 1735 285
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 349 8873
imp 8874 89
imp 332 8875
imp 8876 89
imp 8868 8877
imp 8878 89
+ 621 370
= 1788 8880
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8879 8887
all 8888
spec 1976 17 2818
spec 8889 127 8890
spec 8867 5 8891
mp 1995 8892 2818
mp 8789 8845 8893
mp 1884 8894 2818
mp 1876 8781 8895
intro 8896
intro 8897
gen 8898
gen 8899
gen 8900
gen 8901
mp 2009 8751 8902
intro 8903
imp 2439 89
all 8905
= 1701 285
imp 8907 89
imp 532 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 332 8913
imp 8914 89
imp 1912 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
spec 1920 17 2818
spec 8920 5 8921
+ 285 1006
= 1833 8923
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
spec 8928 1 2818
+ 5 70
+ 127 5693
= 8932 8933
spec 1968 0 2818
= 1788 1
+ 163 17
= 8937 1
* 127 0
+ 142 8939
= 1 8940
= 8940 1
+ 127 0
add0 127
law 8944
= 8940 143
mul0 17
law 8947
refl 8933
law 8949
subst 8946 5693 0 8948 8950
subst 8942 8943 127 8945 8951
subst 8941 8933 127 8952 8950
= 5 127
imp 942 8954
+ 370 17
= 8956 142
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
imp 844 8961
imp 8962 89
imp 602 8963
imp 8964 89
imp 8955 8965
imp 8966 89
imp 5887 89
imp 1440 7844
+ 1006 5
= 8970 285
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
imp 1894 8975
imp 8976 89
imp 473 8977
imp 8978 89
imp 8969 8979
imp 8980 89
imp 8981 2429
imp 8968 8982
+ 8250 1
= 8984 621
imp 8985 89
imp 5922 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8622 8991
imp 8992 89
imp 1628 8993
imp 8994 89
imp 1565 4744
= 8847 621
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 1935 9001
imp 9002 89
imp 8622 9003
imp 9004 89
imp 8996 9005
imp 9006 89
imp 9007 1937
imp 8995 9008
all 9009
= 1895 628
imp 9011 89
imp 1894 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 602 9017
imp 9018 89
imp 943 9019
imp 9020 89
= 1 621
imp 942 9022
= 1717 628
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 532 9028
imp 9029 89
imp 602 9030
imp 9031 89
imp 9023 9032
imp 9033 89
= 1701 621
imp 9034 9035
imp 9021 9036
all 9037
all 9038
spec 1964 127 2818
spec 9039 17 9040
spec 9010 1 9041
spec 8983 5 9042
mp 2439 9043 2818
mp 8967 9044 2818
subst 8938 127 8933 8953 9045
+ 1469 5
= 1 8937
= 8937 42
refl 1735
law 9050
subst 9049 70 1469 8036 9051
subst 9048 1735 9047 9052 9051
+ 5 1469
= 25 42
spec 15 5 2818
spec 9055 1469 9056
= 1788 25
refl 8932
law 9059
subst 9058 70 1469 8036 9060
subst 8936 9054 9047 9057 9061
subst 8936 9047 1735 9053 9062
subst 8936 1735 8933 9046 9063
mp 8934 8935 9064
intro 9065
mp 1970 8931 9066
intro 9067
mp 8930 2818 9068
intro 9069
gen 9070
mp 8906 8922 9071
intro 9072
dne 9073
intro 9074
gen 9075
gen 9076
gen 9077
mp 1977 8904 9078
intro 9079
+ 1926 1
= 9081 285
imp 9082 89
imp 1935 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 473 9088
imp 9089 89
imp 1441 9090
imp 9091 89
imp 8981 1899
imp 9092 9093
imp 473 9094
imp 9007 1940
imp 8995 9096
imp 8622 9097
all 9098
imp 9035 89
imp 532 9100
imp 9101 89
imp 9034 9102
imp 9021 9103
imp 602 9104
all 9105
all 9106
spec 1958 127 2818
spec 9107 17 9108
spec 9099 5 9109
spec 9095 1 9110
mp 602 9111 5876
mp 1906 9112 2818
mp 1728 9113 2818
mp 1702 2818 2818
intro 9115
intro 9116
mp 1704 9114 9117
intro 9118
dne 9119
mp 1702 2818 9120
intro 9121
= 554 1
mp 1716 2818 2818
intro 9124
intro 9125
mp 1727 2818 9126
intro 9127
dne 9128
mp 942 9129 2818
= 554 13
= 462 1
spec 49 5 2818
= 462 1469
subst 9134 17 0 2818 7924
subst 9132 6094 0 9133 9135
refl 1701
law 9137
subst 9131 69 0 9136 9138
subst 9123 2 1 4699 9139
subst 9123 1 127 9130 9140
mp 1702 2818 9141
intro 9142
mp 1005 9122 9143
intro 9144
dne 9145
intro 9146
intro 9147
gen 9148
gen 9149
gen 9150
gen 9151
mp 1965 9080 9152
intro 9153
mp 602 5867 2818
= 554 142
imp 9156 89
imp 1983 9157
imp 9158 89
= 1984 285
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 1983 9164
imp 9165 89
imp 1925 9161
imp 9167 89
+ 2254 1
= 9169 621
imp 9170 89
imp 5922 9171
imp 9172 89
imp 1978 89
imp 2656 9174
+ 1800 1
= 9176 621
imp 9177 89
imp 5922 9178
imp 9179 89
imp 4536 1942
imp 9181 89
imp 9180 9182
imp 5918 9183
spec 5954 1 6003
spec 9184 17 9185
mp 5909 9186 2818
mp 9168 9187 2818
mp 1978 2818 2818
intro 9189
intro 9190
mp 9175 9188 9191
intro 9192
dne 9193
subst 9173 5 17 9194 2818
intro 9195
mp 1925 2818 2818
mp 9160 9197 2818
intro 9198
mp 9168 9196 9199
mp 1931 2818 9200
intro 9201
gen 9202
mp 9162 2818 9203
intro 9204
dne 9205
intro 9206
mp 9163 2818 2818
intro 9208
intro 9209
mp 9165 2818 9210
intro 9211
dne 9212
mp 9163 9207 9213
intro 9214
mp 1983 2818 2818
intro 9216
intro 9217
mp 9165 2818 9218
intro 9219
dne 9220
mp 1983 9215 9221
intro 9222
imp 1440 8646
imp 473 9166
imp 9225 89
imp 9224 9226
mp 9225 2818 2818
intro 9228
intro 9229
mp 9227 2818 9230
intro 9231
dne 9232
mp 473 9233 2818
mp 9166 9223 9234
intro 9235
mp 1896 9236 6044
intro 9237
mp 1894 9238 6052
intro 9239
mp 1899 9240 2818
mp 9159 2818 9241
intro 9242
gen 9243
mp 1901 9155 9244
intro 9245
dne 9246
intro 9247
intro 9248
intro 9249
gen 9250
gen 9251
gen 9252
gen 9253
mp 1959 9154 9254
intro 9255
= 285 208
imp 9257 89
all 9258
spec 451 142 2818
= 328 412
imp 9261 89
all 9262
imp 9263 89
= 328 322
imp 9265 89
all 9266
imp 9267 89
= 323 5
imp 9269 89
all 9270
imp 9271 89
imp 9272 361
imp 9268 9273
imp 123 361
imp 332 9275
all 9276
spec 140 51 2818
spec 9277 183 9278
spec 9274 142 9279
imp 112 356
spec 190 0 2818
spec 9281 17 9282
mp 2840 9283 5871
mp 9264 9280 9284
intro 9197
intro 9286
mp 1930 2818 9287
intro 9288
dne 9289
mp 1925 9285 9290
mp 8622 9260 9291
= 142 17
imp 1666 89
imp 9293 9294
imp 9295 89
= 323 6
imp 9297 89
all 9298
imp 9299 89
* 208 142
+ 9301 127
= 9302 621
imp 9303 89
imp 9300 9304
imp 9305 89
* 208 17
+ 9307 5
= 9308 621
imp 9309 89
imp 188 9310
imp 9311 89
= 128 285
imp 9313 89
all 9314
imp 9315 89
= 1434 127
imp 9317 89
all 9318
imp 9319 89
= 1559 5
imp 9321 89
all 9322
imp 9323 89
= 8 621
imp 9325 89
all 9326
imp 9327 89
imp 9328 3452
imp 9324 9329
spec 229 142 2818
spec 9330 17 9331
= 769 183
imp 9333 89
all 9334
imp 9335 89
* 6 127
+ 9337 17
= 9338 628
+ 58 142
= 9340 628
imp 9341 477
imp 9339 9342
imp 9336 9343
= 323 412
imp 9345 89
all 9346
imp 9347 89
* 183 5
+ 9349 127
= 9350 794
* 183 1
+ 9352 285
= 9353 794
imp 9354 219
imp 9351 9355
imp 9348 9356
all 9357
+ 667 1
= 9359 322
imp 9360 89
all 9361
imp 9362 89
* 412 5
+ 9364 142
= 9365 827
= 691 827
imp 9367 219
imp 9366 9368
imp 9363 9369
all 9370
all 9371
= 673 1340
= 676 1340
imp 9374 219
imp 9373 9375
imp 671 9376
all 9377
all 9378
all 9379
= 673 1567
= 676 1567
imp 9382 219
imp 9381 9383
imp 671 9384
all 9385
all 9386
all 9387
all 9388
spec 685 621 2818
spec 9389 1 9390
spec 9380 5 9391
spec 9372 127 9392
spec 9358 17 9393
spec 9344 142 9394
mp 188 9395 2818
mp 9309 9396 2818
mp 9303 9397 2818
mp 9320 9332 9398
= 9359 183
imp 9400 89
all 9401
imp 9402 89
* 6 285
+ 9404 142
= 9405 628
+ 58 17
= 9407 628
imp 9408 9328
imp 9406 9409
imp 9403 9410
+ 893 1
= 9412 412
imp 9413 89
all 9414
imp 9415 89
+ 9349 285
= 9417 794
+ 9352 127
= 9419 794
imp 9420 219
imp 9418 9421
imp 9416 9422
all 9423
+ 1386 1
= 9425 322
imp 9426 89
all 9427
imp 9428 89
+ 9364 621
= 9430 827
imp 9431 9368
imp 9429 9432
all 9433
all 9434
spec 9380 127 9391
spec 9435 5 9436
spec 9424 142 9437
spec 9411 17 9438
mp 9300 9439 2818
mp 9303 9440 2818
mp 9309 9441 2818
mp 9316 9399 9442
mp 9293 2818 9443
+ 9301 5
= 9302 9445
+ 1 142
= 9447 42
imp 9448 9293
+ 1 285
= 9450 13
imp 9451 5948
all 9452
spec 46 127 2818
spec 9453 5 9454
spec 9449 9301 9455
= 9405 1
= 628 1
= 9338 9407
refl 142
law 9460
subst 4744 142 17 9443 9461
refl 9308
law 9463
subst 9459 17 142 9462 9464
= 1 9338
subst 9466 9308 621 2818 9464
subst 9458 9308 9445 9465 9467
subst 9457 621 9445 9468 2818
mp 9446 9456 9469
mp 1666 9444 9470
intro 9471
intro 9472
mp 9309 2818 2818
intro 9474
intro 9475
mp 9311 2818 9476
intro 9477
dne 9478
mp 9309 9473 9479
intro 9480
mp 188 2818 2818
intro 9482
intro 9483
mp 9311 2818 9484
intro 9485
dne 9486
mp 188 9481 9487
intro 9488
+ 1181 17
= 9490 628
imp 9491 89
imp 8581 9492
imp 9493 89
subst 9494 285 208 2818 2818
mp 9312 9489 9495
intro 9496
mp 9303 2818 2818
intro 9498
intro 9499
mp 9305 2818 9500
intro 9501
dne 9502
mp 9303 9497 9503
intro 9504
mp 9300 2818 2818
intro 9506
intro 9507
mp 9305 2818 9508
intro 9509
dne 9510
mp 9300 9505 9511
intro 9512
= 9359 5
imp 9514 89
all 9515
imp 9516 89
* 1 285
+ 9518 142
= 9519 628
imp 9520 89
imp 9517 9521
imp 9522 89
subst 9523 285 208 2818 2818
mp 9306 9513 9524
mp 9296 2818 9525
intro 9526
gen 9527
mp 9259 9292 9528
intro 9529
dne 9530
intro 9531
intro 9532
gen 9533
gen 9534
gen 9535
gen 9536
gen 9537
gen 9538
mp 1952 9256 9539
intro 9540
= 1701 142
imp 9542 89
imp 532 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 361 9551
spec 1713 5 2818
spec 9552 1 9553
spec 5419 1 5420
spec 112 1 2818
mp 112 9555 9556
subst 206 0 1 2818 4635
mp 206 2818 9558
intro 9559
mp 5417 9557 9560
mp 361 9554 9561
imp 8906 89
imp 1940 89
all 9564
imp 9565 89
imp 473 9566
imp 9567 89
imp 5742 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
spec 9571 5 2818
imp 1899 9092
imp 1940 8995
all 9576
imp 9102 9021
all 9578
all 9579
spec 1910 127 2818
spec 9580 17 9581
spec 9577 5 9582
spec 9575 1 9583
mp 1705 9584 2818
mp 1906 9574 9585
intro 9586
mp 9573 2818 9587
intro 9588
gen 9589
mp 1707 2818 9590
intro 9591
dne 9592
mp 9563 2818 9593
intro 9594
gen 9595
mp 1710 9562 9596
intro 9597
dne 9598
mp 1919 2818 9599
intro 9600
imp 206 1524
+ 5765 1
= 9603 17
imp 9604 89
imp 349 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 361 9610
imp 9611 89
imp 9602 9612
imp 9613 89
spec 1917 0 2818
mp 9602 2818 4636
spec 7083 1 7084
mp 361 9617 2818
subst 1057 1 0 2818 5579
mp 5416 9618 9619
intro 9620
dne 9621
intro 9622
mp 9611 9616 9623
intro 9624
mp 9614 9615 9625
intro 9626
mp 1919 2818 9627
intro 9628
mp 207 9601 9629
intro 9630
dne 9631
gen 9632
gen 9633
mp 1921 9541 9634
intro 9635
spec 7083 17 7084
= 328 183
imp 9638 89
all 9639
imp 9640 89
imp 201 361
imp 9641 9642
spec 9277 208 9278
spec 9643 17 9644
spec 9281 1 9282
mp 112 9646 9556
mp 356 9645 9647
mp 1704 2818 8597
intro 9649
dne 9650
mp 532 9648 9651
mp 602 9637 9652
subst 1715 17 0 2818 5574
mp 5868 9653 9654
intro 9655
dne 9656
intro 9657
mp 943 2818 9658
spec 1900 1 2818
mp 1705 9660 2818
intro 9661
intro 9662
mp 1903 9659 9663
intro 9664
intro 9665
gen 9666
gen 9667
gen 9668
gen 9669
mp 1911 9636 9670
intro 9671
+ 127 69
+ 0 70
= 9673 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
spec 1798 1 2818
spec 1797 5 9682
+ 142 69
= 9684 9674
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
+ 142 70
= 9673 9692
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
+ 142 163
+ 285 370
= 9700 9701
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
+ 285 163
+ 17 370
= 9709 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
= 9700 9710
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9717 9724
imp 9708 9725
+ 285 1832
= 9727 1843
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
= 9727 1834
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
imp 1841 9741
imp 9734 9742
all 9743
spec 1830 1 2818
spec 1829 5 9745
spec 9744 17 9746
spec 9726 0 9747
+ 127 70
= 9684 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
= 1788 9701
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9717 9763
spec 1853 1 2818
spec 1852 17 9765
spec 9764 5 9766
= 70 285
imp 9768 89
all 9769
imp 9770 89
+ 285 5942
+ 17 1610
= 9772 9773
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 9717
imp 9771 9781
= 370 621
imp 9783 89
all 9784
imp 9785 89
+ 127 5264
+ 17 2198
= 9787 9788
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 1841
imp 9786 9796
all 9797
spec 1863 1 2818
spec 1862 127 9799
spec 9798 17 9800
spec 9782 5 9801
mp 1873 2818 2818
intro 9803
intro 9804
mp 1875 2818 9805
intro 9806
dne 9807
mp 606 2818 2818
intro 9809
intro 9810
mp 1872 9808 9811
intro 9812
dne 9813
mp 606 9802 9814
mp 1809 9815 2818
mp 9756 9767 9816
mp 9699 9748 9817
spec 1866 1 2818
spec 1865 17 9819
mp 525 2818 2818
intro 9821
intro 9822
mp 1875 2818 9823
intro 9824
dne 9825
mp 525 9820 9826
mp 9691 9818 9827
mp 9681 9683 9828
mp 397 2818 9829
mp 606 2818 9814
imp 2034 525
imp 481 9832
all 9833
imp 9834 89
imp 9771 9835
imp 9836 89
imp 9837 89
imp 8050 9838
mp 9837 2818 2818
intro 9840
intro 9841
mp 9839 2818 9842
intro 9843
dne 9844
mp 9834 2818 2818
intro 9846
intro 9847
mp 9836 9845 9848
intro 9849
dne 9850
spec 9833 1 9851
+ 285 69
= 9853 9674
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
spec 1797 127 9682
= 9853 9692
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
+ 621 163
= 9869 9701
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
= 9869 9710
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9717 9883
imp 9876 9884
+ 628 1832
= 9886 1843
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
= 9886 1834
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 1841 9900
imp 9893 9901
all 9902
spec 1829 127 9745
spec 9903 17 9904
spec 9885 0 9905
+ 285 70
= 9684 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
spec 9764 127 9766
= 70 621
imp 9916 89
all 9917
imp 9918 89
= 8801 9788
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 9717
imp 9919 9927
= 370 628
imp 9929 89
all 9930
imp 9931 89
+ 127 5302
+ 17 2759
= 9933 9934
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 1841
imp 9932 9942
all 9943
spec 1862 142 9799
spec 9944 17 9945
spec 9928 127 9946
mp 481 9947 2818
+ 142 1610
= 9772 9949
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
+ 621 5264
= 9957 9788
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
+ 17 5264
+ 621 2198
= 9965 9966
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 9964 9973
+ 17 5302
= 9975 8822
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9941 9982
all 9983
spec 1853 142 2818
spec 9984 127 9985
spec 9974 17 9986
mp 9956 9987 2818
mp 8798 9948 9988
mp 9914 9915 9989
mp 9868 9906 9990
mp 525 9820 2818
mp 9691 9991 9992
mp 9860 9861 9993
mp 606 9852 9994
mp 481 9995 2818
intro 9996
intro 9997
gen 9998
mp 1878 9831 9999
intro 10000
mp 1881 9830 10001
intro 10002
intro 10003
intro 10004
gen 10005
gen 10006
gen 10007
gen 10008
mp 1890 9672 10009
intro 10010
+ 0 1006
= 1833 10012
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
+ 17 8939
= 10020 1789
imp 10021 89
all 10022
imp 10023 89
spec 10017 0 2818
+ 5 5693
= 10026 9674
spec 10022 1 2818
= 10020 1
= 163 1
+ 0 163
= 1 10031
= 10031 1
+ 0 1469
spec 3 1469 2818
= 10031 2
refl 9674
law 10037
subst 10036 70 1469 8036 10038
subst 10033 10034 1469 10035 10039
subst 10032 9674 1469 10040 10038
subst 10030 1469 9674 10041 8036
subst 8035 70 5 2818 8038
subst 1941 70 9674 10042 10043
+ 5 0
add0 5
law 10046
= 10020 25
refl 10026
law 10049
subst 10048 5693 0 8948 10050
subst 10029 10045 5 10047 10051
subst 10029 5 9674 10044 10052
mp 10027 10028 10053
intro 10054
mp 10024 10025 10055
intro 10056
mp 10019 2818 10057
intro 10058
gen 10059
mp 1069 2818 10060
intro 10061
dne 10062
intro 10063
gen 10064
gen 10065
mp 1867 10011 10066
intro 10067
+ 127 1610
= 8790 10069
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
+ 142 2198
= 8801 10077
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
+ 621 5302
+ 285 2759
= 10085 10086
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
* 628 462
+ 285 10094
= 10095 10077
imp 10096 89
all 10097
imp 10098 89
spec 10091 69 2818
* 621 69
+ 142 10101
* 621 70
+ 127 10103
= 10102 10104
spec 10097 70 2818
= 10095 1
* 8257 5
+ 142 10108
* 628 127
* 10110 17
+ 285 10111
= 10112 1
+ 285 8257
= 10114 1
= 8790 1
+ 127 8258
* 10110 5
+ 142 10118
= 10119 1
* 17 621
* 1 10121
+ 10122 127
* 628 163
+ 142 10124
= 1 10125
= 10125 1
+ 127 10122
= 143 9447
spec 15 127 2818
spec 10129 10122 10130
= 10125 143
= 10124 1
* 621 1469
* 628 7362
= 10135 1
* 1 8257
* 5 10110
= 10138 59
spec 5434 17 5435
refl 10137
law 10141
subst 10139 8257 10121 10140 10142
* 5431 17
* 862 1
* 5 2198
= 10145 10146
spec 85 621 7392
spec 10147 17 10148
* 1610 17
* 5264 127
= 10151 1181
refl 10150
law 10153
subst 10152 1610 5431 5436 10154
= 1 10151
* 5264 1
* 628 59
= 10157 10158
* 5302 1
* 794 59
= 10160 10161
all 10162
spec 86 621 2818
spec 10163 1 10164
spec 10159 17 10165
subst 10156 10150 10134 10166 10154
subst 10136 10150 10144 10155 10167
subst 10136 10144 10137 10149 10168
subst 10136 10137 10122 10143 10169
= 10124 2198
refl 10103
law 10172
subst 10171 70 1469 8036 10173
subst 10133 10134 10122 10170 10174
refl 10104
law 10176
subst 10132 10103 10122 10175 10177
subst 10127 10128 10123 10131 10178
subst 10126 10104 10123 10179 10177
= 10119 143
= 10118 1
* 10121 1
* 127 628
* 10184 5
= 10185 1
* 17 5431
* 127 862
= 10188 1
* 1469 621
spec 8408 621 8409
* 70 621
* 163 628
= 10193 5433
refl 10192
law 10195
subst 10194 70 1469 8036 10196
= 1 10193
spec 7408 621 8420
subst 10198 10192 10187 10199 10196
subst 10189 10192 10190 10197 10200
subst 10189 10190 10122 10191 10201
* 17 1610
* 127 5264
= 10204 370
refl 10203
law 10206
subst 10205 1610 5431 5436 10207
* 10184 1
* 127 2198
= 10209 10210
spec 8418 621 8419
spec 10211 1 10212
subst 10186 10203 10187 10208 10213
subst 10186 10187 10122 10202 10214
= 10118 64
refl 8258
law 10217
subst 10216 8257 10121 10140 10218
subst 10182 10183 10122 10215 10219
refl 10117
law 10221
subst 10181 8258 10122 10220 10222
subst 10120 10128 10123 10131 10223
subst 10120 10123 10104 10180 10224
+ 142 64
= 8790 10226
= 1 10110
refl 8257
law 10229
subst 10228 8257 285 2818 10230
refl 1802
law 10232
subst 10227 285 8257 10231 10233
subst 10116 10117 10104 10225 10234
subst 10115 1802 10104 10235 2818
+ 285 1469
= 10112 10237
refl 10109
law 10239
subst 10238 8257 285 2818 10240
subst 10113 1801 10104 10236 10241
* 5 10121
+ 10243 142
= 1 10112
+ 142 10243
= 1434 9450
spec 15 142 2818
spec 10247 10243 10248
= 10112 1434
= 10111 1
* 10121 5
* 10184 17
= 10253 1
* 17 1080
* 17 628
* 127 10256
= 10257 1
* 7388 621
= 8399 8425
spec 7409 17 7410
spec 10260 621 10261
* 69 621
* 462 628
= 10264 5433
refl 10263
law 10266
subst 10265 69 7388 7917 10267
= 1 10264
= 1326 8388
spec 8418 5 8419
spec 10270 621 10271
subst 10269 10263 10255 10272 10267
subst 10258 10263 10259 10268 10273
subst 10258 10259 10243 10262 10274
* 17 5942
* 628 17
* 127 10277
= 10278 370
spec 5434 5 5435
refl 10276
law 10281
subst 10279 5942 1080 10280 10282
spec 10211 5 10212
subst 10254 10276 10255 10283 10284
subst 10254 10255 10243 10275 10285
= 10111 1469
refl 10108
law 10288
subst 10287 8257 10121 10140 10289
subst 10251 10252 10243 10286 10290
subst 10250 10108 10243 10291 10240
subst 10113 10246 10244 10249 10292
subst 10245 10109 10244 10293 10240
= 10095 1434
= 10094 1
* 621 7388
* 628 2054
= 10298 1
* 5 8257
* 17 10110
= 10301 70
refl 10300
law 10303
subst 10302 8257 10121 10140 10304
* 1080 17
* 10256 1
* 17 2198
= 10307 10308
spec 7409 621 7410
spec 10309 17 10310
* 5942 17
* 10277 127
= 10313 1181
refl 10312
law 10315
subst 10314 5942 1080 10280 10316
= 1 10313
* 10277 1
* 628 70
= 10319 10320
spec 10163 5 10164
spec 10321 17 10322
subst 10318 10312 10297 10323 10316
subst 10299 10312 10306 10317 10324
subst 10299 10306 10300 10311 10325
subst 10299 10300 10243 10305 10326
= 10094 2198
refl 10101
law 10329
subst 10328 69 7388 7917 10330
subst 10296 10297 10243 10327 10331
refl 10102
law 10333
subst 10295 10101 10243 10332 10334
subst 10107 10246 10244 10249 10335
subst 10107 10244 10109 10294 10336
subst 10107 10109 10104 10242 10337
mp 10105 10106 10338
intro 10339
mp 10099 10100 10340
intro 10341
mp 10093 2818 10342
intro 10343
gen 10344
mp 1805 2818 10345
intro 10346
dne 10347
mp 10084 2818 10348
intro 10349
gen 10350
mp 1808 2818 10351
intro 10352
dne 10353
mp 10076 2818 10354
intro 10355
gen 10356
mp 1857 2818 10357
intro 10358
dne 10359
intro 10360
intro 10361
gen 10362
gen 10363
gen 10364
gen 10365
mp 1864 10068 10366
intro 10367
spec 8796 1 2818
= 1834 1833
spec 8784 5 2818
+ 142 8250
= 1 10372
refl 1833
law 10374
subst 10373 1833 1834 2818 10375
mp 10370 10371 10376
intro 10377
mp 8786 10369 10378
intro 10379
mp 8798 2818 10380
intro 10381
gen 10382
mp 1837 2818 10383
intro 10384
dne 10385
mp 8789 2818 10386
intro 10387
gen 10388
mp 1840 2818 10389
intro 10390
dne 10391
intro 10392
gen 10393
gen 10394
gen 10395
mp 1854 10368 10396
intro 10397
= 9772 10069
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
= 9957 10077
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
+ 628 5302
= 10413 10086
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
+ 794 5331
+ 621 2558
= 10421 10422
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
* 794 148
+ 628 10430
= 10431 10086
imp 10432 89
all 10433
imp 10434 89
spec 10427 150 2818
* 628 150
+ 621 10437
* 628 25
+ 142 10439
= 10438 10440
spec 10433 25 2818
= 10431 1
+ 621 10110
+ 10444 5264
* 794 142
+ 628 10446
+ 10447 5383
= 10448 1
+ 285 10277
+ 10450 5264
+ 621 5975
+ 10452 5383
= 10453 1
+ 8801 10277
+ 621 5383
+ 10456 5975
= 10457 1
+ 10077 10277
+ 285 5302
+ 10460 5975
= 10461 1
+ 10256 142
+ 5433 10463
* 794 150
+ 285 10465
= 1 10466
= 10466 1
+ 5433 10256
+ 142 10469
* 127 794
+ 1151 10471
+ 285 10472
= 10473 1
+ 142 10256
+ 5433 10475
+ 285 10471
+ 1151 10477
+ 1151 1
= 10478 10479
spec 10247 10256 10248
refl 10476
law 10482
subst 10480 10475 10463 10481 10483
+ 285 10479
+ 1151 1434
= 10485 10486
+ 621 8
+ 5 1559
= 10488 10489
all 10490
spec 34 142 2818
spec 10491 5433 10492
spec 10487 10256 10493
subst 10474 10476 10464 10484 10494
= 10466 1434
= 10465 1
* 628 42
+ 5 127
* 794 10499
= 10500 1
+ 2198 10277
+ 5302 5975
= 10503 1
+ 5433 10277
+ 1151 5975
= 10506 10479
* 1 794
= 2759 10508
spec 66 628 2818
spec 10509 17 10510
refl 10505
law 10512
subst 10507 10277 10256 10511 10513
+ 1 5975
= 10503 10515
spec 10509 1 10510
refl 10502
law 10518
subst 10516 2198 5433 10517 10519
subst 10504 10505 10469 10514 10520
* 794 8
+ 5302 2759
= 10522 10523
* 827 8
+ 5331 2558
= 10525 10526
all 10527
spec 74 628 2818
spec 10528 1 10529
spec 10524 17 10530
subst 10501 10502 10469 10521 10531
= 10465 2759
+ 1 127
= 128 10534
spec 15 17 2818
spec 10535 1 10536
refl 10439
law 10538
subst 10533 25 42 10537 10539
subst 10497 10498 10469 10532 10540
refl 10440
law 10542
subst 10496 10439 10469 10541 10543
subst 10468 10470 10464 10495 10544
subst 10467 10440 10464 10545 10543
+ 5433 142
+ 10547 10256
+ 1151 285
+ 10549 10471
= 10550 1
+ 10549 1
= 10552 10486
* 17 827
+ 10554 5
+ 10555 1
+ 10554 8
= 10556 10557
all 10558
spec 23 5433 2818
spec 10559 142 10560
spec 10553 10256 10561
subst 10551 10476 10464 10484 10562
+ 10547 10277
+ 10549 5975
= 10565 10552
refl 10564
law 10567
subst 10566 10277 10256 10511 10568
= 10461 10515
= 10460 1
+ 142 5433
spec 10247 5433 10248
= 10460 1434
refl 10077
law 10575
subst 10574 2198 5433 10517 10576
subst 10571 10572 10547 10573 10577
refl 10459
law 10579
subst 10570 10077 10547 10578 10580
subst 10462 10564 10548 10569 10581
subst 10462 10548 10464 10563 10582
subst 10462 10464 10440 10546 10583
= 10457 10515
refl 10455
law 10586
subst 10585 8801 10077 2818 10587
subst 10458 10459 10440 10584 10588
+ 10256 285
+ 862 10590
= 1 10457
+ 862 285
+ 10593 10256
* 17 794
+ 10595 621
+ 10596 10471
= 10597 1
+ 285 10256
+ 862 10599
+ 621 10471
+ 10595 10601
+ 10595 1
= 10602 10603
+ 1 621
= 1559 10605
spec 15 285 2818
spec 10606 10256 10607
refl 10600
law 10609
subst 10604 10599 10590 10608 10610
+ 10596 1
+ 10595 1559
= 10612 10613
* 127 827
+ 10615 5
+ 10616 1
+ 10615 8
= 10617 10618
all 10619
spec 23 862 2818
spec 10620 285 10621
spec 10614 10256 10622
subst 10598 10600 10591 10611 10623
+ 10593 10277
+ 10596 5975
= 10626 10612
refl 10625
law 10628
subst 10627 10277 10256 10511 10629
= 10456 1
+ 285 862
spec 10606 862 10607
= 10456 1559
spec 10509 5 10510
refl 8801
law 10636
subst 10634 5264 862 10635 10637
subst 10631 10632 10593 10633 10638
subst 10585 8801 10593 10639 10587
subst 10458 10625 10594 10630 10640
subst 10458 10594 10591 10624 10641
subst 10592 10455 10591 10642 10587
+ 10590 862
+ 10471 621
+ 10645 10595
= 10646 1
+ 10256 10593
+ 10471 10603
+ 10471 1
+ 10595 10650
= 10649 10651
* 142 827
+ 10653 8
+ 10653 1
+ 5 10655
= 10654 10656
all 10657
spec 34 10256 2818
spec 10658 862 10659
spec 10652 285 10660
+ 10256 10632
+ 621 10595
+ 10471 10663
= 10664 10650
refl 10662
law 10666
subst 10665 10632 10593 10633 10667
+ 10645 1
+ 10471 1559
= 10669 10670
+ 10653 5
+ 10672 1
= 10673 10654
all 10674
spec 23 10256 2818
spec 10675 285 10676
spec 10671 862 10677
subst 10647 10662 10648 10668 10678
subst 10647 10648 10591 10661 10679
+ 10590 5264
+ 10645 5383
= 10682 10669
refl 10681
law 10684
subst 10683 5264 862 10635 10685
+ 1 5383
= 10453 10687
= 10452 1
= 10452 1559
refl 10450
law 10691
subst 10690 10277 10256 10511 10692
subst 10689 10599 10590 10608 10693
refl 10451
law 10695
subst 10688 10450 10590 10694 10696
subst 10454 10681 10644 10686 10697
subst 10454 10644 10591 10680 10698
subst 10454 10591 10455 10643 10699
subst 10454 10455 10440 10589 10700
= 10448 10687
refl 10445
law 10703
subst 10702 10444 10450 2818 10704
subst 10449 10451 10440 10701 10705
+ 10184 621
+ 862 10707
= 1 10448
+ 10707 862
* 142 794
+ 10711 628
+ 10712 10595
= 10713 1
+ 862 621
+ 10184 10715
+ 10711 10603
+ 10711 1
+ 10595 10718
= 10717 10719
* 285 827
+ 10721 8
+ 10721 1
+ 5 10723
= 10722 10724
all 10725
spec 34 10184 2818
spec 10726 862 10727
spec 10720 621 10728
+ 621 862
+ 10184 10730
+ 628 10595
+ 10711 10732
= 10733 10718
+ 1 628
= 2153 10735
spec 15 621 2818
spec 10736 862 10737
refl 10731
law 10739
subst 10734 10730 10715 10738 10740
+ 10712 1
+ 10711 2153
= 10742 10743
+ 10721 5
+ 10745 1
= 10746 10722
all 10747
spec 23 10184 2818
spec 10748 621 10749
spec 10744 862 10750
subst 10714 10731 10716 10741 10751
subst 10714 10716 10708 10729 10752
+ 10707 5264
+ 10712 5383
= 10755 10742
refl 10754
law 10757
subst 10756 5264 862 10635 10758
= 10447 1
+ 621 10184
spec 10736 10184 10737
= 10447 2153
spec 10509 127 10510
refl 10444
law 10765
subst 10763 10110 10184 10764 10766
subst 10760 10761 10707 10762 10767
subst 10702 10444 10707 10768 10704
subst 10449 10754 10710 10759 10769
subst 10449 10710 10708 10753 10770
subst 10709 10445 10708 10771 10704
+ 862 10184
+ 621 10773
+ 10595 10711
+ 628 10775
= 10776 1
+ 862 10761
+ 628 10711
+ 10595 10779
= 10780 10603
refl 10778
law 10782
subst 10781 10761 10707 10762 10783
+ 628 10603
+ 10595 2153
= 10785 10786
+ 794 8
+ 5 2712
= 10788 10789
all 10790
spec 34 621 2818
spec 10791 862 10792
spec 10787 10184 10793
subst 10777 10778 10708 10784 10794
= 10431 2153
= 10430 1
* 628 10499
* 794 4717
= 10799 1
+ 5264 10110
+ 5383 10446
= 10802 1
+ 862 10110
+ 10595 10446
= 10805 10603
refl 10804
law 10807
subst 10806 10110 10184 10764 10808
+ 1 10446
= 10802 10810
refl 10801
law 10812
subst 10811 5264 862 10635 10813
subst 10803 10804 10773 10809 10814
* 794 25
+ 5383 2759
= 10816 10817
spec 10528 5 10529
spec 10818 127 10819
subst 10800 10801 10773 10815 10820
= 10430 2759
spec 10129 5 10130
refl 10437
law 10824
subst 10822 150 10499 10823 10825
subst 10797 10798 10773 10821 10826
refl 10438
law 10828
subst 10796 10437 10773 10827 10829
subst 10443 10774 10708 10795 10830
subst 10443 10708 10445 10772 10831
subst 10443 10445 10440 10706 10832
mp 10441 10442 10833
intro 10834
mp 10435 10436 10835
intro 10836
mp 10429 2818 10837
intro 10838
gen 10839
mp 10080 2818 10840
intro 10841
dne 10842
mp 10420 2818 10843
intro 10844
gen 10845
mp 10083 2818 10846
intro 10847
dne 10848
mp 10412 2818 10849
intro 10850
gen 10851
mp 1805 2818 10852
intro 10853
dne 10854
mp 10405 2818 10855
intro 10856
gen 10857
mp 1808 2818 10858
intro 10859
dne 10860
intro 10861
intro 10862
gen 10863
gen 10864
gen 10865
gen 10866
mp 1831 10398 10867
intro 10868
+ 127 161
= 1006 10870
imp 10871 89
all 10872
imp 10873 89
= 1006 161
imp 10875 89
all 10876
imp 10877 89
= 1373 4751
imp 10879 89
all 10880
imp 10881 89
= 1373 142
imp 10883 89
all 10884
imp 10885 89
imp 10882 10886
imp 1377 10887
= 1610 18
imp 10889 89
all 10890
imp 10891 89
= 1610 17
imp 10893 89
all 10894
imp 10895 89
imp 10892 10896
imp 1653 10897
all 10898
spec 1786 127 2818
spec 10899 17 10900
spec 10888 163 10901
= 163 163
spec 10876 5 2818
refl 163
law 10905
mp 10903 10904 10906
intro 10907
mp 10878 10902 10908
= 370 1788
spec 10872 1 2818
= 1832 1
= 1 10870
refl 1788
law 10914
subst 10913 1788 1789 2818 10915
+ 0 1832
= 1 10917
= 10917 1
+ 0 1181
spec 3 1181 2818
= 10917 2
refl 1789
law 10923
subst 10922 370 1181 7441 10924
subst 10919 10920 1181 10921 10925
subst 10918 1789 1181 10926 10924
subst 10912 1181 1789 10927 7441
subst 10912 1789 1788 10916 10928
mp 10910 10911 10929
intro 10930
mp 10874 10909 10931
mp 1858 2818 10932
intro 10933
gen 10934
mp 1792 2818 10935
intro 10936
dne 10937
mp 374 2818 10938
intro 10939
gen 10940
mp 1795 2818 10941
intro 10942
dne 10943
intro 10944
gen 10945
gen 10946
mp 1799 10869 10947
intro 10948
+ 5 17
= 370 10950
imp 10951 89
all 10952
imp 10953 89
= 1006 17
imp 10955 89
all 10956
imp 10957 89
= 1006 18
imp 10959 89
all 10960
imp 10961 89
imp 10962 1010
imp 10958 10963
= 1373 18
imp 10965 89
all 10966
imp 10967 89
imp 10968 1377
imp 1481 10969
all 10970
spec 1781 17 2818
spec 10971 1 10972
spec 10964 5 10973
mp 1074 10974 2818
spec 9055 1 9056
subst 1010 8 13 10976 2818
mp 10954 10975 10977
intro 10978
intro 10979
gen 10980
gen 10981
gen 10982
mp 1787 10949 10983
intro 10984
= 1006 1041
imp 10986 89
all 10987
= 1373 127
imp 10989 89
all 10990
imp 10991 89
+ 6200 1
= 10993 142
imp 10994 89
all 10995
imp 10996 89
spec 102 142 2818
subst 1653 0 17 9654 10998
intro 10999
spec 1689 17 2818
+ 127 142
+ 11002 1
+ 0 142
= 11003 11004
imp 11005 89
all 11006
imp 11007 89
+ 4751 1
= 11009 4697
imp 11010 89
all 11011
imp 11012 89
imp 11013 2858
+ 584 1
= 11015 18
imp 11016 89
all 11017
imp 11018 89
imp 11019 3447
all 11020
spec 181 17 2818
spec 11021 0 11022
spec 11014 127 11023
= 10993 11004
imp 11025 89
all 11026
imp 11027 89
= 11003 6200
imp 11029 89
all 11030
imp 11031 89
+ 142 285
+ 11033 1
= 11034 6317
imp 11035 89
all 11036
imp 11037 89
+ 6317 1
= 11039 5
imp 11040 89
all 11041
imp 11042 89
= 11034 5
imp 11044 89
all 11045
imp 11046 89
imp 11043 11047
imp 11038 11048
+ 0 127
+ 285 621
+ 11051 1
= 11052 17
imp 11053 89
all 11054
imp 11055 89
= 11052 5
imp 11057 89
all 11058
imp 11059 89
imp 123 11060
imp 11056 11061
all 11062
+ 17 127
spec 140 11064 2818
spec 11063 1041 11065
spec 11049 11050 11066
= 11064 1041
= 11002 1
imp 11069 11047
spec 125 11064 2818
spec 11070 1041 11071
spec 10129 17 10130
refl 1041
law 11074
subst 6201 1041 11064 11073 11075
mp 11068 11072 11076
mp 11032 11067 11077
= 143 11004
imp 11079 89
all 11080
imp 11081 89
= 11039 285
imp 11083 89
all 11084
imp 11085 89
= 1434 5
imp 11087 89
all 11088
imp 11089 89
imp 11090 11043
imp 11086 11091
+ 621 285
+ 11093 1
= 11094 17
imp 11095 89
all 11096
imp 11097 89
= 11094 5
imp 11099 89
all 11100
imp 11101 89
imp 123 11102
imp 11098 11103
all 11104
spec 140 1041 2818
spec 11105 127 11106
spec 11092 11050 11107
mp 10997 11108 2818
= 127 11050
imp 2836 11090
spec 125 127 2818
spec 11111 11050 11112
= 1 11004
spec 3 127 2818
refl 11050
law 11116
subst 11114 11050 127 11115 11117
mp 11110 11113 11118
mp 11082 11109 11119
mp 11028 11078 11120
mp 11008 11024 11121
mp 2845 11001 11122
mp 942 11000 11123
intro 11124
= 9176 142
imp 11126 89
all 11127
imp 11128 89
= 10993 1800
imp 11130 89
all 11131
imp 11132 89
= 11039 8257
imp 11134 89
all 11135
imp 11136 89
+ 8257 1
= 11138 5
imp 11139 89
all 11140
imp 11141 89
imp 11142 11043
imp 11137 11143
spec 11105 1006 11106
spec 11144 127 11145
= 1041 1006
= 6200 1
imp 11148 11043
spec 125 1041 2818
spec 11149 1006 11150
= 1 1800
refl 1006
law 11153
subst 11152 1006 1041 2818 11154
mp 11147 11151 11155
mp 11133 11146 11156
= 8984 142
imp 11158 89
all 11159
imp 11160 89
= 9176 8250
imp 11162 89
all 11163
imp 11164 89
= 11138 7203
imp 11166 89
all 11167
imp 11168 89
+ 7203 1
= 11170 5
imp 11171 89
all 11172
imp 11173 89
imp 11174 11142
imp 11169 11175
+ 10110 1
= 11177 17
imp 11178 89
all 11179
imp 11180 89
= 11177 5
imp 11182 89
all 11183
imp 11184 89
imp 123 11185
imp 11181 11186
all 11187
spec 140 1006 2818
spec 11188 1832 11189
spec 11176 127 11190
= 1434 285
imp 11192 89
all 11193
imp 11194 89
= 1559 621
imp 11196 89
all 11197
imp 11198 89
= 11138 5942
imp 11200 89
all 11201
imp 11202 89
imp 123 11203
imp 11199 11204
= 2153 628
imp 11206 89
all 11207
imp 11208 89
+ 10277 1
= 11210 5264
imp 11211 89
all 11212
imp 11213 89
imp 123 11214
imp 11209 11215
all 11216
= 2712 127
imp 11218 89
all 11219
imp 11220 89
= 5384 163
imp 11222 89
all 11223
imp 11224 89
imp 123 11225
imp 11221 11226
all 11227
all 11228
spec 172 142 2818
spec 11229 142 11230
spec 11217 1 11231
spec 11205 5 11232
spec 107 142 2818
mp 11195 11233 11234
imp 401 393
spec 221 5 2818
spec 11236 1 11237
mp 215 11238 2818
mp 219 11235 11239
mp 11165 11191 11240
= 1832 127
= 8250 1
imp 11243 11174
spec 125 1832 2818
spec 11244 127 11245
mp 11242 11246 2818
mp 11161 11241 11247
mp 11129 11157 11248
mp 10997 11125 11249
mp 10992 2818 11250
intro 11251
= 1610 142
imp 11253 89
all 11254
imp 11255 89
spec 11254 1 2818
= 8782 6200
+ 1 5942
= 11259 9447
= 5942 142
imp 11260 11261
+ 1 10277
= 11263 13
= 10277 5
imp 11264 11265
all 11266
spec 46 1373 2818
spec 11267 127 11268
spec 11262 142 11269
= 9772 1
+ 8250 1373
+ 7203 5942
= 11273 1
* 285 25
* 621 150
= 11276 1
= 11276 1610
refl 11275
law 11279
subst 11278 25 5 2818 11280
subst 11277 1800 6200 2818 11281
= 1 11276
* 621 128
+ 7203 1610
= 11284 11285
* 628 8
+ 5264 2198
= 11287 11288
all 11289
spec 74 285 2818
spec 11290 17 11291
spec 11286 1 11292
subst 11283 11275 11272 11293 11280
subst 11274 11275 6200 11282 11294
= 9772 11259
= 1 7203
refl 8250
law 11298
subst 11297 8250 142 2818 11299
refl 8782
law 11301
subst 11296 142 8250 11300 11302
subst 11271 11272 6200 11295 11303
mp 11258 11270 11304
mp 10989 11257 11305
intro 11306
mp 11256 2818 11307
intro 11308
gen 11309
mp 122 2818 11310
intro 11311
dne 11312
mp 10992 2818 11313
intro 11314
mp 215 11252 11315
intro 11316
dne 11317
mp 10992 2818 11318
intro 11319
gen 11320
mp 10988 2818 11321
intro 11322
dne 11323
mp 10958 2818 11324
intro 11325
gen 11326
mp 373 2818 11327
intro 11328
dne 11329
intro 11330
intro 11331
gen 11332
gen 11333
gen 11334
mp 1782 10985 11335
intro 11336
mp 1757 2818 2818
intro 11338
intro 11339
mp 1759 2818 11340
intro 11341
dne 11342
mp 397 2818 2818
intro 11344
intro 11345
mp 1756 11343 11346
intro 11347
dne 11348
mp 397 2818 11349
mp 1759 2818 9823
intro 11351
dne 11352
mp 525 2818 11353
imp 606 525
imp 481 11355
all 11356
imp 11357 89
imp 7929 11358
imp 11359 89
imp 11360 89
imp 8050 11361
mp 11360 2818 2818
intro 11363
intro 11364
mp 11362 2818 11365
intro 11366
dne 11367
mp 11357 2818 2818
intro 11369
intro 11370
mp 11359 11368 11371
intro 11372
dne 11373
spec 11356 1 11374
mp 606 11375 2818
mp 525 11376 2818
intro 11377
intro 11378
gen 11379
mp 1763 11354 11380
intro 11381
mp 1766 11350 11382
intro 11383
intro 11384
gen 11385
gen 11386
gen 11387
mp 1773 11337 11388
intro 11389
imp 1728 89
all 11391
imp 11392 89
imp 8981 89
all 11394
imp 11395 89
spec 11394 1 2818
imp 1899 8981
imp 1940 9007
all 11399
imp 9102 9034
all 11401
all 11402
spec 1732 127 2818
spec 11403 17 11404
spec 11400 5 11405
spec 11398 1 11406
mp 1705 11407 2818
mp 1728 11397 11408
intro 11409
mp 11396 2818 11410
intro 11411
gen 11412
mp 1707 2818 11413
intro 11414
dne 11415
mp 11393 2818 11416
intro 11417
gen 11418
mp 1710 9562 11419
intro 11420
dne 11421
mp 1749 2818 11422
intro 11423
= 5 5
imp 206 11425
+ 59 17
= 11427 17
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
imp 201 11432
imp 11433 89
imp 361 11434
imp 11435 89
imp 11426 11436
imp 11437 89
spec 1747 5 2818
intro 4373
mp 11426 2818 11440
mp 11435 11441 9623
intro 11442
mp 11438 11439 11443
intro 11444
mp 1749 2818 11445
intro 11446
mp 207 11424 11447
intro 11448
dne 11449
gen 11450
gen 11451
mp 1751 11390 11452
intro 11453
mp 1716 2818 9658
mp 532 2818 9651
spec 1719 5 2818
mp 1704 2818 9117
intro 11458
dne 11459
mp 1702 11457 11460
intro 11461
mp 1721 11456 11462
intro 11463
intro 11464
mp 1725 11455 11465
intro 11466
intro 11467
gen 11468
gen 11469
gen 11470
gen 11471
mp 1733 11454 11472
intro 11473
spec 451 1 2818
mp 361 11475 2818
imp 2435 89
all 11477
imp 11478 89
imp 8913 89
all 11480
imp 11481 89
subst 1678 5 208 2818 4373
= 7 183
imp 11484 89
all 11485
imp 11486 89
+ 9352 5
= 11488 142
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
imp 11487 11493
imp 11494 89
imp 11495 89
all 11496
spec 429 1 2818
spec 428 17 11498
+ 9364 1
= 11500 285
imp 11501 89
imp 8565 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
= 7 667
imp 11511 89
all 11512
imp 11513 89
+ 672 1
= 11515 621
imp 11516 89
imp 11514 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
spec 11523 1 2818
imp 690 11490
imp 11527 89
spec 11505 5 2818
mp 690 2818 2818
mp 11489 11530 2818
intro 11531
mp 11528 11529 11532
intro 11533
mp 11507 11526 11534
intro 11535
mp 11525 2818 11536
intro 11537
gen 11538
mp 11491 2818 11539
intro 11540
dne 11541
intro 11542
mp 11492 2818 2818
intro 11544
intro 11545
mp 11494 2818 11546
intro 11547
dne 11548
mp 11492 11543 11549
intro 11550
mp 11487 2818 2818
intro 11552
intro 11553
mp 11494 2818 11554
intro 11555
dne 11556
mp 11487 11551 11557
intro 11558
mp 11495 11559 2818
mp 11510 2818 11560
intro 11561
gen 11562
mp 11497 11499 11563
intro 11564
dne 11565
subst 11482 208 5 11483 11566
mp 11479 2818 11567
intro 11568
gen 11569
mp 211 11476 11570
intro 11571
dne 11572
intro 11573
gen 11574
gen 11575
mp 1714 11474 11576
intro 11577
mp 102 2818 8363
spec 92 1 2818
mp 92 2818 11580
gen 4668
mp 1693 11581 11582
intro 11583
mp 1696 11579 11584
intro 11585
gen 11586
mp 1700 11578 11587
intro 11588
spec 229 1 2818
spec 228 0 11590
mp 1688 11591 2818
mp 112 11592 9556
intro 11593
gen 11594
mp 1690 11589 11595
intro 11596
imp 2230 2192
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
imp 11602 2206
imp 11603 89
imp 11604 89
imp 2355 11605
imp 11606 89
imp 11607 89
imp 2215 11608
imp 11609 89
imp 4498 2357
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 11615 2365
imp 11616 89
imp 11617 89
imp 2470 11618
imp 11619 89
imp 11620 89
imp 4484 11621
imp 11622 89
= 17 142
imp 11623 11624
imp 11610 11625
imp 2795 2596
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11631 2605
imp 11632 89
imp 11633 89
imp 4873 11634
imp 11635 89
imp 11636 89
imp 2781 11637
imp 11638 89
imp 11639 4536
imp 6414 11640
all 11641
all 11642
= 1181 827
imp 11644 89
imp 3256 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
= 2940 127
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 2939 11655
imp 2938 11656
imp 11657 89
imp 11650 11658
imp 11659 89
imp 11660 89
imp 3242 11661
imp 11662 89
imp 11663 89
imp 3241 11664
imp 11665 89
imp 2956 1666
imp 11666 11667
all 11668
all 11669
all 11670
imp 2970 1440
imp 1382 2988
all 11673
all 11674
imp 11675 1402
imp 11676 89
imp 11677 89
imp 265 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11686 1599
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
= 3012 127
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 1609 11696
imp 3011 11697
imp 11698 89
imp 11691 11699
imp 11700 89
imp 11701 89
imp 1566 11702
imp 11703 89
imp 11704 89
imp 11672 11705
imp 11706 89
imp 3002 1644
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
imp 1609 3017
imp 3011 11713
imp 11714 89
imp 11712 11715
imp 11716 89
imp 11717 89
imp 1628 11718
imp 11719 89
imp 11720 89
imp 2971 11721
imp 11722 89
imp 11723 1666
imp 11707 11724
all 11725
all 11726
all 11727
all 11728
spec 1673 285 2818
spec 11729 142 11730
spec 11671 5 11731
spec 11643 1 11732
spec 4581 127 11733
spec 11626 17 11734
mp 1665 11735 2818
mp 1626 11736 2818
mp 8954 2818 11737
intro 11738
gen 11739
mp 1676 2818 11740
intro 11741
dne 11742
intro 11743
gen 11744
intro 11745
gen 11746
gen 11747
gen 11748
gen 11749
mp 1685 11597 11750
intro 11751
imp 1563 89
= 8 285
imp 11754 89
all 11755
imp 11756 89
imp 11757 2836
imp 11090 11758
spec 229 127 2818
spec 11759 5 11760
imp 1597 2034
all 11762
imp 11763 1419
imp 1419 11763
imp 11765 89
imp 11764 11766
imp 1642 1643
all 11768
imp 2230 2356
all 11770
imp 4498 3998
all 11772
imp 11773 9320
imp 9320 11773
imp 11775 89
imp 11774 11776
imp 11777 89
imp 2240 11778
imp 11771 11779
imp 2152 11780
imp 2139 11781
imp 2749 2634
all 11783
imp 3155 2735
all 11785
all 11786
imp 11787 3175
imp 11788 89
imp 11789 89
imp 265 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 2143
all 11799
= 1559 17
imp 11801 89
all 11802
imp 11803 89
imp 11800 11804
imp 11804 11800
imp 11806 89
imp 11805 11807
imp 11808 89
imp 2764 11809
imp 11784 11810
imp 2641 11811
imp 2758 11812
all 11813
imp 2795 994
all 11815
imp 3314 2517
all 11817
all 11818
imp 11819 3334
imp 11820 89
imp 11821 89
imp 265 11822
imp 11823 89
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 11830 606
all 11831
= 2153 17
imp 11833 89
all 11834
imp 11835 89
imp 11832 11836
imp 11836 11832
imp 11838 89
imp 11837 11839
imp 11840 89
imp 2563 11841
imp 11816 11842
imp 1005 11843
imp 2557 11844
all 11845
all 11846
imp 2927 994
all 11848
imp 3256 606
all 11850
imp 11851 1419
imp 1419 11851
imp 11853 89
imp 11852 11854
imp 11855 89
imp 2945 11856
imp 11849 11857
imp 1005 11858
imp 2938 11859
all 11860
all 11861
all 11862
spec 1432 285 2818
spec 11863 127 11864
spec 11847 142 11865
spec 11814 5 11866
spec 11782 1 11867
= 2153 5
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
imp 11873 2478
spec 351 285 2818
spec 11874 51 11875
mp 11753 11876 2818
mp 1608 11868 11877
mp 1609 11878 2818
imp 2373 11771
imp 2775 11784
all 11881
imp 2811 11816
all 11883
all 11884
spec 1505 285 2818
spec 11885 142 11886
spec 11882 5 11887
spec 11880 1 11888
mp 1665 11889 2818
mp 11769 11879 11890
imp 2373 2364
imp 2775 2766
all 11893
imp 2811 2802
all 11895
all 11896
spec 1510 285 2818
spec 11897 142 11898
spec 11894 5 11899
spec 11892 1 11900
mp 1665 11901 2818
mp 1608 11902 11877
mp 1609 11903 2818
mp 1654 11891 11904
mp 11764 2818 2818
intro 11906
intro 11907
mp 11767 11905 11908
intro 11909
dne 11910
imp 11623 11773
imp 2749 2143
all 11913
imp 2775 11914
all 11915
imp 2795 606
all 11917
imp 2811 11918
all 11919
all 11920
spec 1517 285 2818
spec 11921 142 11922
spec 11916 127 11923
spec 11912 17 11924
mp 1626 11925 2818
mp 11763 11911 11926
mp 1419 11761 11927
imp 1642 2034
all 11929
imp 11930 2824
imp 2824 11930
imp 11932 89
imp 11931 11933
imp 1597 1598
all 11935
imp 4498 2356
all 11937
imp 2230 3998
all 11939
imp 11940 9316
imp 9316 11940
imp 11942 89
imp 11941 11943
imp 11944 89
imp 2240 11945
imp 11938 11946
imp 2152 11947
imp 2139 11948
imp 4555 2143
all 11950
imp 11951 1419
imp 1419 11951
imp 11953 89
imp 11952 11954
imp 11955 89
imp 2764 11956
imp 11784 11957
imp 2641 11958
imp 2758 11959
all 11960
imp 2548 606
all 11962
imp 11963 3447
imp 3447 11963
imp 11965 89
imp 11964 11966
imp 11967 89
imp 2563 11968
imp 11816 11969
imp 1005 11970
imp 2557 11971
all 11972
all 11973
spec 11863 5 11864
spec 11974 142 11975
spec 11961 127 11976
spec 11949 17 11977
mp 1608 11978 11877
mp 1609 11979 2818
imp 11623 11938
spec 11882 127 11887
spec 11981 17 11982
mp 1626 11983 2818
mp 11936 11980 11984
imp 11623 2364
spec 11894 127 11899
spec 11986 17 11987
mp 1626 11988 2818
mp 1608 11989 11877
mp 1609 11990 2818
mp 1615 11985 11991
mp 11931 2818 2818
intro 11993
intro 11994
mp 11934 11992 11995
intro 11996
dne 11997
imp 2373 11940
spec 11916 5 11923
spec 11999 1 12000
mp 1665 12001 2818
mp 11930 11998 12002
mp 2824 11928 12003
mp 1666 2818 12004
intro 12005
imp 1642 1527
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 1537 1654
imp 1608 12012
imp 12013 89
imp 12011 12014
imp 12015 89
imp 12016 89
imp 1525 12017
imp 12018 89
imp 12019 89
imp 1627 12020
imp 12021 89
imp 2230 1527
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 1537 2240
imp 2139 12028
imp 12029 89
imp 12027 12030
imp 12031 89
imp 12032 89
imp 5799 12033
imp 12034 89
imp 12035 89
imp 2215 12036
imp 12037 89
imp 12038 942
imp 2749 1527
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 1537 2764
imp 2758 12045
imp 12046 89
imp 12044 12047
imp 12048 89
imp 12049 89
imp 1525 12050
imp 12051 89
imp 12052 89
imp 2717 12053
imp 12054 89
imp 12055 940
all 12056
spec 1552 285 2818
spec 12057 5 12058
spec 12039 1 12059
imp 206 942
= 1469 5
imp 12062 89
imp 2230 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 207 2203
imp 2139 12069
imp 12070 89
imp 12068 12071
imp 12072 89
imp 12073 89
imp 12061 12074
imp 12075 89
imp 12076 89
imp 2215 12077
imp 12078 89
subst 12079 142 0 2818 2818
mp 12022 12060 12080
subst 1678 5 0 12081 4373
imp 8356 89
imp 1597 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 1537 1615
imp 1608 12089
imp 12090 89
imp 12088 12091
imp 12092 89
imp 12093 89
imp 5509 12094
imp 12095 89
imp 12096 89
imp 1564 12097
imp 12098 89
imp 4498 1527
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
imp 12104 12030
imp 12105 89
imp 12106 89
imp 5581 12107
imp 12108 89
imp 12109 89
imp 4484 12110
imp 12111 89
imp 12112 1565
spec 12057 127 12058
spec 12113 17 12114
imp 206 1565
= 7424 5
imp 12117 89
imp 4498 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
= 2198 142
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
imp 207 12128
imp 2139 12129
imp 12130 89
imp 12123 12131
imp 12132 89
imp 12133 89
imp 12116 12134
imp 12135 89
imp 12136 89
imp 4484 12137
imp 12138 89
subst 12139 142 0 2818 2818
mp 12099 12115 12140
subst 2836 0 5 12082 12141
mp 1666 2818 12142
intro 12143
mp 1609 12006 12144
intro 12145
dne 12146
mp 1666 2818 12147
intro 12148
imp 2373 2215
imp 2775 2717
all 12151
imp 2811 2781
all 12153
all 12154
spec 1557 285 2818
spec 12155 142 12156
spec 12152 5 12157
spec 12150 1 12158
mp 1665 12159 2818
mp 1563 12160 2818
subst 1678 5 0 12161 4373
imp 11623 4484
spec 12152 127 12157
spec 12163 17 12164
mp 1626 12165 2818
mp 1563 12166 2818
subst 2836 0 5 12162 12167
mp 1666 2818 12168
intro 12169
mp 11753 12149 12170
intro 12171
dne 12172
intro 12173
intro 12174
gen 12175
gen 12176
gen 12177
gen 12178
gen 12179
gen 12180
mp 1674 11752 12181
intro 12182
mp 939 2818 2818
intro 12184
mp 1013 2818 2818
intro 12186
intro 12187
mp 1015 2818 12188
intro 12189
dne 12190
mp 1013 12185 12191
intro 12192
mp 1000 2818 2818
intro 12194
intro 12195
mp 1015 2818 12196
intro 12197
dne 12198
mp 1000 12193 12199
intro 12200
mp 1016 2818 2818
intro 12202
intro 12203
mp 1018 2818 12204
intro 12205
dne 12206
mp 1016 12201 12207
intro 12208
mp 1018 2818 6074
intro 12210
dne 12211
mp 943 12209 12212
intro 12213
mp 1019 2818 2818
intro 12215
intro 12216
mp 1021 2818 12217
intro 12218
dne 12219
mp 1019 12214 12220
intro 12221
mp 941 2818 2818
intro 12223
intro 12224
mp 1021 2818 12225
intro 12226
dne 12227
mp 941 12222 12228
intro 12229
mp 1022 12230 2818
intro 12231
intro 12232
gen 12233
gen 12234
gen 12235
gen 12236
mp 1558 12183 12237
intro 12238
mp 1524 2818 4635
intro 12240
mp 1540 2818 2818
intro 12242
intro 12243
mp 1542 2818 12244
intro 12245
dne 12246
mp 1540 12241 12247
intro 12248
mp 1532 2818 2818
intro 12250
intro 12251
mp 1542 2818 12252
intro 12253
dne 12254
mp 1532 12249 12255
intro 12256
mp 1543 2818 2818
intro 12258
intro 12259
mp 1545 2818 12260
intro 12261
dne 12262
mp 1543 12257 12263
intro 12264
mp 1525 2818 2818
intro 12266
intro 12267
mp 1545 2818 12268
intro 12269
dne 12270
mp 1525 12265 12271
intro 12272
mp 1546 2818 2818
intro 12274
intro 12275
mp 1548 2818 12276
intro 12277
dne 12278
mp 1546 12273 12279
intro 12280
mp 1523 2818 2818
intro 12282
intro 12283
mp 1548 2818 12284
intro 12285
dne 12286
mp 1523 12281 12287
intro 12288
mp 1549 12289 2818
intro 12290
gen 12291
gen 12292
gen 12293
mp 1553 12239 12294
intro 12295
spec 604 5 2818
imp 1468 1470
imp 1626 12298
imp 4498 2192
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 12304 2206
imp 12305 89
imp 12306 89
imp 2470 12307
imp 12308 89
imp 12309 89
imp 4484 12310
imp 12311 89
imp 1597 1643
imp 12312 12313
all 12314
imp 6125 6375
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
imp 12320 6388
imp 12321 89
imp 12322 89
imp 2619 12323
imp 12324 89
imp 12325 89
imp 6111 12326
imp 12327 89
imp 2391 2356
imp 12328 12329
all 12330
all 12331
imp 2633 1471
imp 12333 89
imp 12334 89
all 12335
imp 12336 89
= 2558 17
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
imp 1477 12342
imp 2557 12343
imp 12344 89
imp 12337 12345
imp 12346 89
imp 12347 89
imp 1441 12348
imp 12349 89
imp 12350 89
imp 2617 12351
imp 12352 89
imp 2749 994
imp 12353 12354
all 12355
all 12356
all 12357
spec 1499 142 2818
spec 12358 127 12359
spec 12332 17 12360
spec 12315 5 12361
spec 12299 1 12362
mp 1493 12363 2818
mp 993 12364 2818
mp 994 12297 12365
intro 12366
intro 12367
gen 12368
intro 12369
gen 12370
gen 12371
gen 12372
gen 12373
mp 1518 12296 12374
intro 12375
mp 1004 2818 2818
mp 1005 12377 2818
intro 12378
mp 1013 12379 12191
intro 12380
mp 1000 12381 12199
intro 12382
mp 1016 12383 12207
intro 12384
mp 943 12385 12212
intro 12386
mp 1019 12387 12220
intro 12388
mp 941 12389 12228
intro 12390
mp 1022 12391 2818
intro 12392
intro 12393
intro 12394
gen 12395
gen 12396
gen 12397
gen 12398
mp 1511 12376 12399
intro 12400
intro 12365
gen 12402
intro 12403
gen 12404
gen 12405
gen 12406
gen 12407
mp 1506 12401 12408
intro 12409
= 7388 142
imp 1444 1306
imp 12412 89
imp 12413 89
imp 265 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
= 323 1388
imp 12423 89
all 12424
imp 12425 89
+ 1393 142
= 17 12427
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
imp 12426 12432
imp 12433 89
imp 12434 89
imp 1586 12435
imp 12436 89
imp 12437 89
imp 265 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
imp 1597 119
imp 12446 12447
imp 4487 7252
imp 12449 89
imp 12450 89
imp 265 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 4498 119
imp 12459 12460
all 12461
imp 2738 1205
imp 12463 89
imp 12464 89
imp 265 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 2749 119
imp 12473 12474
all 12475
all 12476
spec 1221 285 2818
spec 12477 127 12478
spec 12462 1 12479
spec 12448 5 12480
mp 1468 12481 2818
mp 12422 12482 2818
subst 1598 1 5 12483 2818
intro 12484
mp 1470 2818 2818
intro 12486
intro 12487
mp 1472 2818 12488
intro 12489
dne 12490
mp 1470 12485 12491
intro 12492
mp 1468 2818 2818
intro 12494
intro 12495
mp 1472 2818 12496
intro 12497
dne 12498
mp 1468 12493 12499
intro 12500
mp 1473 12501 2818
mp 12411 2818 12502
intro 12503
gen 12504
mp 1475 2818 12505
intro 12506
dne 12507
intro 12508
mp 1484 2818 2818
intro 12510
intro 12511
mp 1486 2818 12512
intro 12513
dne 12514
mp 1484 12509 12515
intro 12516
mp 1476 2818 2818
intro 12518
intro 12519
mp 1486 2818 12520
intro 12521
dne 12522
mp 1476 12517 12523
intro 12524
mp 1487 2818 2818
intro 12526
intro 12527
mp 1489 2818 12528
intro 12529
dne 12530
mp 1487 12525 12531
intro 12532
mp 1441 2818 2818
intro 12534
intro 12535
mp 1489 2818 12536
intro 12537
dne 12538
mp 1441 12533 12539
intro 12540
mp 1490 2818 2818
intro 12542
intro 12543
mp 1492 2818 12544
intro 12545
dne 12546
mp 1490 12541 12547
intro 12548
mp 1439 2818 2818
intro 12550
intro 12551
mp 1492 2818 12552
intro 12553
dne 12554
mp 1439 12549 12555
intro 12556
mp 1493 12557 2818
intro 12558
intro 12559
gen 12560
gen 12561
gen 12562
gen 12563
gen 12564
mp 1500 12410 12565
intro 12566
imp 1370 89
all 12568
imp 787 1583
all 12570
all 12571
imp 12572 881
imp 12573 89
imp 12574 89
imp 265 12575
imp 12576 89
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
spec 1065 142 2818
spec 12586 5 12587
imp 2500 1583
all 12589
all 12590
imp 12591 2537
imp 12592 89
imp 12593 89
imp 265 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
all 12603
imp 787 2176
all 12605
all 12606
imp 12607 881
imp 12608 89
imp 12609 89
imp 265 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
spec 1065 285 2818
spec 12621 142 12622
= 10307 285
imp 12624 89
all 12625
imp 12626 89
= 10307 2054
imp 12628 89
all 12629
imp 12630 89
* 10471 1
= 12632 163
imp 12633 89
all 12634
imp 12635 89
imp 12636 2763
imp 1005 12637
* 161 1
= 12639 1832
imp 12640 89
all 12641
imp 12642 89
imp 12643 1070
imp 1477 12644
all 12645
spec 1334 5 2818
spec 12646 621 12647
spec 12638 17 12648
subst 8355 7388 142 2818 8361
subst 3452 7388 0 8359 12650
mp 1565 2818 12651
intro 12652
mp 2332 12649 12653
= 12632 5
imp 12655 89
all 12656
imp 12657 89
subst 12658 142 7388 12650 2818
mp 12631 12654 12659
mp 4509 2818 12660
intro 12661
= 10307 5
imp 12663 89
all 12664
imp 12665 89
= 12632 17
imp 12667 89
all 12668
imp 12669 89
imp 1070 12658
imp 12670 12671
* 10653 1
= 12673 17
imp 12674 89
all 12675
imp 12676 89
= 12673 5
imp 12678 89
all 12679
imp 12680 89
imp 1070 12681
imp 12677 12682
all 12683
spec 1078 1080 2818
spec 12684 1 12685
spec 12672 142 12686
= 184 2521
imp 12688 89
all 12689
imp 12690 89
imp 12691 1583
all 12692
all 12693
s 10653
+ 12695 1
s 893
* 12697 5
s 12698
= 12696 12699
imp 12700 89
all 12701
imp 12702 89
* 1 12699
+ 12704 10653
= 17 12705
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 12703 12710
imp 12711 89
imp 12712 89
imp 12694 12713
imp 12714 89
imp 12715 89
imp 265 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
= 323 621
imp 12725 89
all 12726
imp 12727 89
= 9359 628
imp 12729 89
all 12730
imp 12731 89
= 184 3159
imp 12733 89
all 12734
imp 12735 89
imp 12736 2176
all 12737
all 12738
* 285 1340
s 12740
+ 12741 1
s 1386
* 12743 5
s 12744
= 12742 12745
imp 12746 89
all 12747
imp 12748 89
* 1 12745
+ 12750 12740
= 17 12751
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
imp 12749 12756
imp 12757 89
imp 12758 89
imp 12739 12759
imp 12760 89
imp 12761 89
imp 265 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 3155 2176
all 12771
all 12772
imp 12773 3175
imp 12774 89
imp 12775 89
imp 265 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12784 12658
imp 12770 12785
imp 12732 12786
= 9412 794
imp 12788 89
all 12789
imp 12790 89
= 184 3318
imp 12792 89
all 12793
imp 12794 89
imp 12795 2735
all 12796
all 12797
s 2521
* 12799 5
s 12800
= 323 12801
imp 12802 89
all 12803
imp 12804 89
* 1 12801
+ 12806 142
= 17 12807
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
imp 12805 12812
imp 12813 89
imp 12814 89
imp 12798 12815
imp 12816 89
imp 12817 89
imp 265 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 3314 2735
all 12827
all 12828
imp 12829 3334
imp 12830 89
imp 12831 89
imp 265 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 12840 1070
imp 12826 12841
imp 12791 12842
all 12843
= 9425 127
imp 12845 89
all 12846
imp 12847 89
= 184 3512
imp 12849 89
all 12850
imp 12851 89
imp 12852 2517
all 12853
all 12854
s 3159
* 12856 5
s 12857
= 323 12858
imp 12859 89
all 12860
imp 12861 89
* 1 12858
+ 12863 142
= 17 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12862 12869
imp 12870 89
imp 12871 89
imp 12855 12872
imp 12873 89
imp 12874 89
imp 265 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
imp 2795 1070
imp 12883 12884
imp 12848 12885
all 12886
all 12887
imp 1287 2913
all 12889
all 12890
imp 12891 1306
imp 12892 89
imp 12893 89
imp 265 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 2927 1070
imp 12902 12903
imp 147 12904
all 12905
all 12906
all 12907
spec 1324 621 2818
spec 12908 412 12909
spec 12888 285 12910
spec 12844 1080 12911
spec 12787 1 12912
= 1559 142
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
spec 11874 127 11875
mp 12918 12919 2818
mp 12728 12913 12920
imp 1287 1583
all 12922
all 12923
imp 12924 1306
imp 12925 89
imp 12926 89
imp 265 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
* 127 1340
s 12936
+ 12937 1
= 12938 12745
imp 12939 89
all 12940
imp 12941 89
+ 12750 12936
= 17 12943
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
imp 12942 12948
imp 12949 89
imp 12950 89
imp 12739 12951
imp 12952 89
imp 12953 89
imp 265 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 2190 12962
imp 787 2735
all 12964
all 12965
imp 12966 881
imp 12967 89
imp 12968 89
imp 265 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
imp 897 2735
all 12978
all 12979
* 127 1567
s 12981
+ 12982 1
= 12983 906
imp 12984 89
all 12985
imp 12986 89
+ 911 12981
= 17 12988
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
imp 12987 12993
imp 12994 89
imp 12995 89
imp 12980 12996
imp 12997 89
imp 12998 89
imp 265 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 12977 13007
all 13008
spec 934 621 2818
spec 13009 127 13010
spec 12963 5 13011
mp 12935 13012 2818
mp 12724 12921 13013
mp 12602 13014 2818
mp 12666 12687 13015
imp 12784 2034
spec 13017 1 2818
mp 12602 13018 2818
mp 481 13016 13019
mp 12627 12662 13020
intro 13021
imp 2190 1598
spec 13023 5 2818
mp 12935 13024 2818
mp 12411 13022 13025
mp 89 2818 13026
intro 13027
gen 13028
mp 12604 12623 13029
intro 13030
dne 13031
mp 89 2818 13032
intro 13033
gen 13034
mp 12569 12588 13035
intro 13036
dne 13037
intro 13038
dne 13039
intro 13040
mp 1420 2818 13041
imp 12924 1457
imp 13043 89
imp 13044 89
imp 265 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
all 13054
spec 12621 17 12622
imp 1070 1010
imp 10958 13057
all 13058
spec 1078 5 2818
spec 13059 1 13060
spec 1076 142 13061
imp 12591 7252
imp 13063 89
imp 13064 89
imp 265 13065
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
= 2153 285
imp 13074 89
all 13075
imp 13076 89
= 9359 3161
imp 13078 89
all 13079
imp 13080 89
+ 3166 285
= 17 13082
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
imp 13081 13087
imp 13088 89
imp 13089 89
imp 12773 13090
imp 13091 89
imp 13092 89
imp 265 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 2190 1074
imp 13101 13102
imp 13077 13103
= 2712 621
imp 13105 89
all 13106
imp 13107 89
= 323 3320
imp 13109 89
all 13110
imp 13111 89
+ 3325 142
= 17 13113
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
imp 13112 13118
imp 13119 89
imp 13120 89
imp 12829 13121
imp 13122 89
imp 13123 89
imp 265 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 7239 2537
imp 13133 89
imp 13134 89
imp 265 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
all 13141
imp 13142 89
imp 13143 1070
imp 13132 13144
imp 13108 13145
all 13146
= 2491 127
imp 13148 89
all 13149
imp 13150 89
imp 3491 2517
all 13152
all 13153
= 323 3514
imp 13155 89
all 13156
imp 13157 89
+ 3519 142
= 17 13159
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
imp 13158 13164
imp 13165 89
imp 13166 89
imp 13154 13167
imp 13168 89
imp 13169 89
imp 265 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
imp 13178 12884
imp 13151 13179
all 13180
all 13181
spec 12908 285 12909
spec 13182 127 13183
spec 13147 5 13184
spec 13104 1 13185
mp 12917 13186 2818
mp 13073 13187 2818
mp 13053 13188 2818
mp 1070 13062 13189
spec 479 17 2818
spec 13023 1 2818
mp 13053 13192 2818
mp 1470 13191 13193
intro 13194
mp 481 13190 13195
mp 9771 2818 13196
intro 13197
gen 13198
mp 13055 13056 13199
intro 13200
dne 13201
intro 13202
gen 13203
intro 13204
mp 1421 13042 13205
intro 13206
intro 13207
intro 13208
intro 13209
intro 13210
gen 13211
gen 13212
gen 13213
gen 13214
gen 13215
mp 1433 12567 13216
intro 13217
spec 372 1 2818
= 142 208
imp 13220 89
all 13221
spec 213 127 2818
mp 1477 13223 2818
= 163 17
* 163 208
= 13226 235
* 161 208
* 127 208
= 13228 13229
= 161 127
imp 13230 13231
* 1245 208
= 13233 236
= 1245 5
imp 13234 13235
all 13236
spec 244 163 2818
spec 13237 17 13238
spec 13232 1 13239
= 12639 370
* 161 285
= 13242 1
* 2254 17
= 13244 1
= 1373 9518
spec 66 142 2818
spec 13246 17 13247
subst 13245 161 2049 13248 2818
= 1 13244
* 8183 17
= 13251 1
* 142 2044
= 13253 1
* 7362 142
spec 7465 142 7466
= 13242 9518
spec 7425 5 7426
refl 8412
law 13259
subst 13257 163 7362 13258 13260
= 1 13242
* 142 70
= 12639 13263
spec 7452 5 7453
spec 13264 142 13265
subst 13262 8412 8403 13266 13260
subst 13254 8412 13255 13261 13267
subst 13254 13255 7384 13256 13268
* 142 8250
= 13270 1006
spec 13246 5 13247
refl 8426
law 13273
subst 13271 1832 7432 13272 13274
* 8183 1
* 142 1373
= 13276 13277
spec 7452 142 7453
spec 13278 5 13279
subst 13252 8426 8403 13275 13280
subst 13252 8403 7384 13269 13281
= 13244 1469
spec 13246 127 13247
refl 8386
law 13285
subst 13283 1926 7383 13284 13286
subst 13245 8400 7384 13282 13287
subst 13250 8386 7384 13288 13286
subst 13243 13255 7384 13256 13261
subst 13243 7384 8386 13289 13290
subst 13243 8386 2049 13249 13291
subst 13241 142 208 2818 13292
mp 13227 13240 13293
mp 13225 2818 13294
intro 13295
gen 13296
mp 13222 13224 13297
intro 13298
dne 13299
mp 1067 13219 13300
intro 13301
mp 374 2818 13302
intro 13303
gen 13304
mp 1329 2818 13305
intro 13306
dne 13307
intro 13308
intro 13309
gen 13310
gen 13311
gen 13312
mp 1335 13218 13313
intro 13314
spec 12621 1 12622
= 9359 1388
imp 13317 89
all 13318
imp 13319 89
+ 1393 285
= 17 13321
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 13320 13326
imp 13327 89
imp 13328 89
imp 1586 13329
imp 13330 89
imp 13331 89
imp 265 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
= 7205 1388
imp 13341 89
all 13342
imp 13343 89
+ 1393 7203
= 17 13345
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
imp 13344 13350
imp 13351 89
imp 13352 89
imp 1586 13353
imp 13354 89
imp 13355 89
imp 265 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
* 628 142
s 13365
+ 13366 1
= 13367 2523
imp 13368 89
all 13369
imp 13370 89
+ 2528 13365
= 17 13372
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 13371 13377
imp 13378 89
imp 13379 89
imp 4487 13380
imp 13381 89
imp 13382 89
imp 265 13383
imp 13384 89
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
imp 4498 10912
imp 13391 13392
= 323 3161
imp 13394 89
all 13395
imp 13396 89
+ 3166 142
= 17 13398
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
imp 13397 13403
imp 13404 89
imp 13405 89
imp 11787 13406
imp 13407 89
imp 13408 89
imp 265 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 11798 119
imp 13417 13418
all 13419
imp 2784 1205
imp 13421 89
imp 13422 89
imp 265 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
imp 2795 119
imp 13431 13432
all 13433
all 13434
spec 1221 621 2818
spec 13435 142 13436
spec 13420 370 13437
spec 13393 17 13438
imp 620 2176
all 13440
all 13441
s 9364
= 13367 13443
imp 13444 89
all 13445
imp 13446 89
* 1 13443
+ 13448 13365
= 17 13449
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
imp 13447 13454
imp 13455 89
imp 13456 89
imp 13442 13457
imp 13458 89
imp 13459 89
imp 265 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
+ 1567 628
= 184 13469
imp 13470 89
all 13471
imp 13472 89
imp 13473 2176
all 13474
all 13475
s 10110
+ 13477 1
+ 827 285
s 13479
* 13480 5
s 13481
= 13478 13482
imp 13483 89
all 13484
imp 13485 89
* 1 13482
+ 13487 10110
= 17 13488
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
imp 13486 13493
imp 13494 89
imp 13495 89
imp 13476 13496
imp 13497 89
imp 13498 89
imp 265 13499
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
imp 2391 13507
imp 7199 2735
all 13509
all 13510
s 5975
+ 13512 1
= 13513 7209
imp 13514 89
all 13515
imp 13516 89
+ 7214 5975
= 17 13518
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
imp 13517 13523
imp 13524 89
imp 13525 89
imp 13511 13526
imp 13527 89
imp 13528 89
imp 265 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
imp 12977 13537
all 13538
= 9412 2523
imp 13540 89
all 13541
imp 13542 89
+ 2528 621
= 17 13544
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 13543 13549
imp 13550 89
imp 13551 89
imp 12591 13552
imp 13553 89
imp 13554 89
imp 265 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 787 2517
all 13564
all 13565
imp 13566 881
imp 13567 89
imp 13568 89
imp 265 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 7282 2517
all 13578
all 13579
imp 13580 7303
imp 13581 89
imp 13582 89
imp 265 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13577 13591
all 13592
all 13593
imp 12784 13594
imp 1241 2913
all 13596
all 13597
imp 13598 1265
imp 13599 89
imp 13600 89
imp 265 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
imp 7194 13609
all 13610
all 13611
imp 12977 13612
all 13613
spec 1282 621 2818
spec 13614 285 13615
spec 13595 127 13616
mp 13563 13617 2818
spec 13539 5 13618
spec 13508 1 13619
mp 12583 13620 2818
subst 13468 584 142 2818 13621
mp 13364 13439 13622
mp 13340 13623 2818
= 370 370
= 1006 1832
imp 13626 89
spec 13627 1 2818
mp 13625 13628 8312
intro 13629
subst 1377 370 17 13624 13630
mp 1858 2818 13631
intro 13632
gen 13633
mp 12585 13316 13634
intro 13635
dne 13636
mp 374 2818 13637
intro 13638
gen 13639
mp 146 2818 13640
intro 13641
dne 13642
intro 13643
intro 13644
intro 13645
gen 13646
gen 13647
gen 13648
gen 13649
gen 13650
mp 1325 13315 13651
intro 13652
imp 897 963
all 13654
all 13655
imp 13656 1139
imp 13657 89
imp 13658 89
imp 265 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
+ 794 893
= 184 13668
imp 13669 89
all 13670
imp 13671 89
imp 13672 963
all 13673
all 13674
+ 621 322
s 13676
* 13677 5
s 13678
= 1247 13679
imp 13680 89
all 13681
imp 13682 89
* 1 13679
+ 13684 1245
= 17 13685
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
imp 13683 13690
imp 13691 89
imp 13692 89
imp 13675 13693
imp 13694 89
imp 13695 89
imp 265 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
imp 13667 13704
all 13705
imp 1278 13706
all 13707
imp 4641 1111
imp 13709 89
imp 13710 89
imp 265 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
+ 628 0
= 184 13720
imp 13721 89
all 13722
imp 13723 89
imp 13724 1166
all 13725
all 13726
+ 285 0
s 13728
* 13729 5
s 13730
= 7125 13731
imp 13732 89
all 13733
imp 13734 89
* 1 13731
+ 13736 1926
= 17 13737
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
imp 13735 13742
imp 13743 89
imp 13744 89
imp 13727 13745
imp 13746 89
imp 13747 89
imp 265 13748
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
imp 13719 13756
all 13757
ind 1278
+ 794 0
= 184 13760
imp 13761 89
all 13762
imp 13763 89
imp 13764 963
all 13765
all 13766
+ 621 0
s 13768
* 13769 5
s 13770
= 769 13771
imp 13772 89
all 13773
imp 13774 89
* 1 13771
+ 13776 127
= 17 13777
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
imp 13775 13782
imp 13783 89
imp 13784 89
imp 13767 13785
imp 13786 89
imp 13787 89
imp 265 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
= 1 69
imp 4428 1123
spec 1125 127 2818
spec 13798 1 13799
mp 13719 13800 2818
subst 1057 1 51 13801 5579
spec 53 5 2818
subst 4377 51 1 13802 13803
refl 59
law 13805
subst 13797 59 5 13804 13806
imp 620 963
all 13808
all 13809
= 9359 13443
imp 13811 89
all 13812
imp 13813 89
+ 13448 285
= 17 13815
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 13814 13820
imp 13821 89
imp 13822 89
imp 13810 13823
imp 13824 89
imp 13825 89
imp 265 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
all 13832
imp 13833 89
+ 17 0
= 1 8943
add0 17
law 13837
refl 13835
law 13839
subst 13836 13835 17 13838 13840
subst 13834 17 13835 13841 2818
subst 13796 5 59 13807 13842
intro 13843
gen 13844
mp 13758 13759 13845
= 5 9518
imp 13847 89
imp 1370 13848
imp 13849 89
imp 13850 89
all 13851
= 184 1386
imp 13853 89
all 13854
imp 13855 89
imp 13856 1356
all 13857
all 13858
s 667
* 13860 5
s 13861
= 769 13862
imp 13863 89
all 13864
imp 13865 89
* 1 13862
+ 13867 127
= 17 13868
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
imp 13866 13873
imp 13874 89
imp 13875 89
imp 13859 13876
imp 13877 89
imp 13878 89
imp 265 13879
imp 13880 89
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
all 13885
imp 13886 89
= 5 5431
imp 13888 89
imp 13053 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 13887 13894
imp 897 1583
all 13896
all 13897
imp 13898 1139
imp 13899 89
imp 13900 89
imp 265 13901
imp 13902 89
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
all 13907
imp 13908 89
= 5 5433
imp 13910 89
imp 2391 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 13909 13916
all 13917
spec 1191 142 2818
spec 13918 5 13919
spec 13895 1 13920
mp 13667 13921 2818
+ 827 1386
= 184 13923
imp 13924 89
all 13925
imp 13926 89
imp 13927 1356
all 13928
all 13929
* 621 142
s 13931
+ 13932 1
+ 628 667
s 13934
* 13935 5
s 13936
= 13933 13937
imp 13938 89
all 13939
imp 13940 89
* 1 13937
+ 13942 13931
= 17 13943
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 13941 13948
imp 13949 89
imp 13950 89
imp 13930 13951
imp 13952 89
imp 13953 89
imp 265 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
+ 1340 2521
= 184 13963
imp 13964 89
all 13965
imp 13966 89
imp 13967 1583
all 13968
all 13969
s 13668
* 13971 5
s 13972
= 769 13973
imp 13974 89
all 13975
imp 13976 89
* 1 13973
+ 13978 127
= 17 13979
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
imp 13977 13984
imp 13985 89
imp 13986 89
imp 13970 13987
imp 13988 89
imp 13989 89
imp 265 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
* 370 285
* 1832 621
= 14000 1
* 127 9518
* 142 1080
= 14003 1006
subst 1678 5 9518 2818 4373
refl 14002
law 14006
subst 14004 9518 5 14005 14007
* 1 901
= 1 14003
= 14003 1
* 1181 285
spec 7435 285 7436
= 14000 5431
refl 13999
law 14015
subst 14014 370 1181 7441 14016
= 1 14000
spec 7448 285 7454
subst 14018 13999 14002 14019 14016
subst 14011 13999 14012 14017 14020
subst 14011 14012 14009 14013 14021
subst 14010 14002 14009 14022 14007
subst 14001 14012 14009 14013 14017
subst 14001 14009 14002 14023 14024
subst 14001 14002 163 14008 14025
imp 620 1583
all 14027
all 14028
* 13365 827
s 14030
+ 14031 1
= 14032 13443
imp 14033 89
all 14034
imp 14035 89
+ 13448 14030
= 17 14037
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 14036 14042
imp 14043 89
imp 14044 89
imp 14029 14045
imp 14046 89
imp 14047 89
imp 265 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
s 148
+ 142 183
+ 285 127
s 14059
= 14060 1
+ 51 4717
+ 285 412
= 1 14063
= 14063 1
+ 51 17
+ 142 14066
+ 51 127
+ 285 14068
= 14069 1
+ 51 148
+ 51 14059
= 14072 328
spec 10247 17 10248
refl 14071
law 14075
subst 14073 148 4717 14074 14076
+ 285 328
+ 51 1434
= 14078 14079
spec 10491 51 10492
spec 14080 17 14081
subst 14070 14071 14062 14077 14082
= 14063 1434
= 412 1
+ 17 51
spec 10535 51 10536
+ 127 51
= 1 14088
= 14088 1
s 13835
s 8943
= 14092 208
refl 14091
law 14094
subst 14093 13835 17 13838 14095
addS 17 0
law 14097
subst 14090 14091 183 14096 14098
refl 14086
law 14100
subst 14089 14086 183 14099 14101
subst 14085 14086 14066 14087 14102
refl 14058
law 14104
subst 14084 183 14066 14103 14105
subst 14065 14067 14062 14083 14106
subst 14064 14058 14062 14107 14105
+ 4717 51
+ 4712 51
= 14110 1
+ 51 142
+ 17 14112
+ 127 328
+ 51 128
= 14114 14115
+ 142 8
+ 5 143
= 14117 14118
all 14119
spec 34 17 2818
spec 14120 51 14121
spec 14116 142 14122
+ 142 51
+ 17 14124
+ 285 51
+ 127 14126
= 14127 128
spec 10247 51 10248
refl 14125
law 14130
subst 14128 14124 14112 14129 14131
+ 127 1434
= 4720 14133
= 11009 14117
all 14135
spec 23 17 2818
spec 14136 142 14137
spec 14134 51 14138
subst 14111 14125 14113 14132 14139
subst 14111 14113 14062 14123 14140
s 4717
= 1 14110
+ 4717 0
s 14144
+ 4712 0
s 14146
= 14147 208
add0 4717
law 14149
refl 14145
law 14151
subst 14148 14144 4717 14150 14152
addS 4717 0
law 14154
subst 14111 14145 14142 14153 14155
refl 14109
law 14157
subst 14143 14109 14142 14156 14158
= 14060 208
refl 14057
law 14161
subst 14160 148 4717 14074 14162
subst 14061 14142 14109 14159 14163
subst 14061 14109 14062 14141 14164
subst 14061 14062 14058 14108 14165
+ 827 628
= 184 14167
imp 14168 89
all 14169
imp 14170 89
imp 14171 1356
all 14172
all 14173
+ 628 285
s 14175
* 14176 5
s 14177
= 7205 14178
imp 14179 89
all 14180
imp 14181 89
* 1 14178
+ 14183 7203
= 17 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 14182 14189
imp 14190 89
imp 14191 89
imp 14174 14192
imp 14193 89
imp 14194 89
imp 265 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
+ 1340 794
= 184 14204
imp 14205 89
all 14206
imp 14207 89
imp 14208 1583
all 14209
all 14210
s 1237
* 14212 5
s 14213
= 769 14214
imp 14215 89
all 14216
imp 14217 89
* 1 14214
+ 14219 127
= 17 14220
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
imp 14218 14225
imp 14226 89
imp 14227 89
imp 14211 14228
imp 14229 89
imp 14230 89
imp 265 14231
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
s 14204
= 184 14240
imp 14241 89
all 14242
imp 14243 89
imp 14244 1583
all 14245
all 14246
s 10615
+ 14248 1
s 14212
* 14250 5
s 14251
= 14249 14252
imp 14253 89
all 14254
imp 14255 89
* 1 14252
+ 14257 10615
= 17 14258
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
imp 14256 14263
imp 14264 89
imp 14265 89
imp 14247 14266
imp 14267 89
imp 14268 89
imp 265 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14239 14277
imp 897 2176
all 14279
all 14280
= 12938 906
imp 14282 89
all 14283
imp 14284 89
+ 911 12936
= 17 14286
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
imp 14285 14291
imp 14292 89
imp 14293 89
imp 14281 14294
imp 14295 89
imp 14296 89
imp 265 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 12618 14305
all 14306
spec 934 285 2818
spec 14307 148 14308
spec 14278 370 14309
= 13478 14214
imp 14311 89
all 14312
imp 14313 89
+ 14219 10110
= 17 14315
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 14314 14320
imp 14321 89
imp 14322 89
imp 14211 14323
imp 14324 89
imp 14325 89
imp 265 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
imp 13053 14334
spec 14335 1 2818
mp 1370 14336 2818
mp 14203 14310 14337
subst 14056 14057 14058 14166 14338
subst 13998 13999 163 14026 14339
intro 14340
mp 13847 2818 2818
intro 14342
intro 14343
mp 13849 2818 14344
intro 14345
dne 14346
mp 13847 14341 14347
intro 14348
mp 1370 2818 2818
intro 14350
intro 14351
mp 13849 2818 14352
intro 14353
dne 14354
mp 1370 14349 14355
intro 14356
mp 13850 14357 2818
mp 13962 2818 14358
intro 14359
gen 14360
mp 13852 13922 14361
intro 14362
dne 14363
intro 14364
gen 14365
intro 14366
gen 14367
mp 13708 13846 14368
intro 14369
gen 14370
gen 14371
gen 14372
mp 1283 13653 14373
intro 14374
imp 13856 1166
all 14376
all 14377
= 323 13862
imp 14379 89
all 14380
imp 14381 89
+ 13867 142
= 17 14383
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
imp 14382 14388
imp 14389 89
imp 14390 89
imp 14378 14391
imp 14392 89
imp 14393 89
imp 265 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
all 14400
imp 14401 89
imp 14378 13876
imp 14403 89
imp 14404 89
imp 265 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
imp 14413 119
imp 14402 14414
all 14415
all 14416
imp 1220 14417
all 14418
imp 269 877
all 14420
all 14421
= 323 252
imp 14423 89
all 14424
imp 14425 89
+ 257 142
= 17 14427
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
imp 14426 14432
imp 14433 89
imp 14434 89
imp 14422 14435
imp 14436 89
imp 14437 89
imp 265 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14422 1111
imp 14447 89
imp 14448 89
imp 265 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 14457 119
imp 14446 14458
all 14459
all 14460
ind 1220
imp 13719 1123
spec 1125 17 2818
spec 14463 1 14464
mp 14457 14465 2818
subst 1057 1 51 14466 5579
spec 14463 5 14464
mp 14446 14468 2818
subst 1941 51 1 14467 14469
intro 14470
intro 14471
gen 14472
gen 14473
mp 14461 14462 14474
= 17 7424
imp 14476 89
imp 5810 14477
imp 14478 89
imp 14479 89
all 14480
imp 12691 963
all 14482
all 14483
= 769 12699
imp 14485 89
all 14486
imp 14487 89
+ 12704 127
= 17 14489
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
imp 14488 14494
imp 14495 89
imp 14496 89
imp 14484 14497
imp 14498 89
imp 14499 89
imp 265 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
imp 1413 13848
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14508 14513
imp 897 1356
all 14515
all 14516
imp 14517 1139
imp 14518 89
imp 14519 89
imp 265 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 1642 13889
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
imp 14528 14533
all 14534
spec 1191 127 2818
spec 14535 17 14536
spec 14514 5 14537
mp 14402 14538 2818
= 17 9518
imp 14540 89
imp 1413 14541
imp 14542 89
imp 14543 89
all 14544
= 323 12699
imp 14546 89
all 14547
imp 14548 89
+ 12704 142
= 17 14550
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 14549 14555
imp 14556 89
imp 14557 89
imp 14484 14558
imp 14559 89
imp 14560 89
imp 265 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 12736 1356
all 14570
all 14571
= 769 12745
imp 14573 89
all 14574
imp 14575 89
+ 12750 127
= 17 14577
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
imp 14576 14582
imp 14583 89
imp 14584 89
imp 14572 14585
imp 14586 89
imp 14587 89
imp 265 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 12602 13889
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 14596 14601
spec 13918 127 13919
spec 14602 5 14603
mp 14569 14604 2818
= 10121 1
mp 14540 2818 2818
intro 14607
intro 14608
mp 14542 2818 14609
intro 14610
dne 14611
subst 1715 17 9518 14612 5574
= 10121 5431
imp 1385 12435
imp 14615 89
imp 14616 89
imp 265 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
= 9359 2523
imp 14626 89
all 14627
imp 14628 89
+ 2528 285
= 17 14630
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
imp 14629 14635
imp 14636 89
imp 14637 89
imp 12591 14638
imp 14639 89
imp 14640 89
imp 265 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
imp 12602 1941
imp 14649 14650
imp 12773 13406
imp 14652 89
imp 14653 89
imp 265 14654
imp 14655 89
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
imp 12784 119
imp 14662 14663
all 14664
spec 14665 5 2818
spec 14651 1 14666
= 127 286
imp 14668 89
imp 14625 14669
mp 14625 2818 2818
intro 14671
intro 14672
mp 14670 2818 14673
intro 14674
dne 14675
mp 14625 14667 14676
mp 1413 2818 2818
intro 14678
intro 14679
mp 14542 2818 14680
intro 14681
dne 14682
mp 1413 14677 14683
refl 286
law 14685
subst 14614 5 1 14684 14686
subst 14606 9518 17 14613 14687
mp 14668 2818 2818
intro 14689
intro 14690
mp 14670 2818 14691
intro 14692
dne 14693
subst 2836 286 17 14688 14694
mp 2835 2818 14695
intro 14696
gen 14697
mp 14545 14605 14698
intro 14699
dne 14700
mp 37 2818 14701
intro 14702
gen 14703
mp 14481 14539 14704
intro 14705
dne 14706
intro 14707
intro 14708
gen 14709
gen 14710
intro 14711
gen 14712
mp 14419 14475 14713
gen 14714
mp 1222 14375 14715
intro 14716
imp 14481 89
= 127 9518
imp 14719 89
imp 1413 14720
imp 14721 89
imp 14722 89
all 14723
imp 14724 89
* 667 17
s 14726
= 7 14727
imp 14728 89
all 14729
imp 14730 89
* 1 14727
+ 14732 5
= 127 14733
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
imp 14731 14738
imp 14739 89
imp 14740 89
all 14741
= 285 277
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
imp 275 14747
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
all 14752
spec 449 5 2818
spec 14753 1 14754
spec 447 127 14755
= 142 5431
imp 14757 89
imp 12602 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
spec 14761 1 2818
= 142 258
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
imp 256 14769
imp 14770 89
= 621 277
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 275 14776
imp 14777 89
= 621 955
imp 14779 89
all 14780
imp 14781 89
imp 14782 89
imp 954 14783
imp 14784 89
imp 14778 14785
imp 1287 14786
all 14787
all 14788
= 184 1292
imp 14790 89
all 14791
imp 14792 89
+ 1297 17
= 142 14794
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
imp 14793 14799
imp 14800 89
imp 14801 89
imp 14789 14802
imp 14803 89
imp 14804 89
imp 14771 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
spec 1411 17 2818
s 4653
= 250 14812
imp 14813 89
all 14814
imp 14815 89
* 1 14812
+ 14817 51
= 127 14818
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
imp 14816 14823
imp 14824 89
* 289 142
s 14826
= 1153 14827
imp 14828 89
all 14829
imp 14830 89
* 1 14827
+ 14832 1151
= 285 14833
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
imp 14831 14838
imp 14839 89
imp 851 14840
imp 947 14841
all 14842
all 14843
imp 14844 14741
imp 14845 89
imp 14846 89
imp 14825 14847
imp 14848 89
spec 14808 5 2818
mp 14825 2818 2818
= 769 2521
imp 14852 89
all 14853
imp 14854 89
= 7 493
imp 14856 89
all 14857
imp 14858 89
* 1 493
+ 14860 5
= 621 14861
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
imp 14859 14866
imp 14867 89
s 412
* 14869 285
s 14870
= 950 14871
imp 14872 89
all 14873
imp 14874 89
* 1 14871
+ 14876 948
= 621 14877
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
imp 14875 14882
imp 14883 89
imp 14868 14884
imp 14855 14885
* 289 621
s 14887
= 1343 14888
imp 14889 89
all 14890
imp 14891 89
* 1 14888
+ 14893 1341
= 628 14894
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
imp 14892 14899
imp 14900 89
imp 637 14901
imp 12736 14902
all 14903
spec 14904 5 2818
spec 14886 1 14905
= 2153 1386
imp 14907 89
all 14908
imp 14909 89
= 2712 5
imp 14911 89
all 14912
imp 14913 89
imp 14914 8581
imp 5958 14915
= 323 17
imp 14917 89
all 14918
imp 14919 89
imp 123 9272
imp 14920 14921
all 14922
spec 140 6 2818
spec 14923 621 14924
spec 14916 893 14925
mp 947 14926 2818
spec 117 621 2818
mp 14910 14927 14928
mp 13856 14906 14929
mp 851 14930 2818
intro 14931
intro 14932
gen 14933
gen 14934
mp 14844 2818 14935
mp 14740 14936 2818
intro 14937
mp 14846 14851 14938
intro 14939
mp 14849 14850 14940
intro 14941
mp 14810 14811 14942
intro 14943
mp 1413 2818 14944
* 13860 17
s 14946
= 1082 14947
imp 14948 89
all 14949
imp 14950 89
* 1 14947
+ 14952 1080
= 127 14953
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
imp 14951 14958
imp 14959 89
= 323 14947
imp 14961 89
all 14962
imp 14963 89
+ 14952 142
= 127 14965
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
imp 14964 14970
imp 14971 89
* 12697 127
s 14973
= 9359 14974
imp 14975 89
all 14976
imp 14977 89
* 1 14974
+ 14979 285
= 142 14980
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
imp 14978 14985
imp 14986 89
= 7 14974
imp 14988 89
all 14989
imp 14990 89
+ 14979 5
= 142 14992
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
imp 14991 14997
imp 14998 89
imp 14999 2836
imp 14987 15000
* 12743 142
s 15002
= 184 15003
imp 15004 89
all 15005
imp 15006 89
* 1 15003
+ 15008 17
= 285 15009
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
imp 15007 15014
imp 15015 89
= 7 15003
imp 15017 89
all 15018
imp 15019 89
+ 15008 5
= 285 15021
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
imp 15020 15026
imp 15027 89
imp 15028 119
imp 15016 15029
all 15030
= 184 493
imp 15032 89
all 15033
imp 15034 89
+ 14860 17
= 621 15036
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 15035 15041
imp 15042 89
imp 14868 119
imp 15043 15044
all 15045
all 15046
= 628 571
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 569 15052
imp 15053 89
= 628 721
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
imp 720 15059
imp 15060 89
imp 15061 119
imp 15054 15062
all 15063
all 15064
all 15065
spec 734 17 2818
spec 15066 5 15067
spec 15047 322 15068
spec 15031 127 15069
spec 15001 9518 15070
mp 14972 15071 2818
= 9359 667
imp 15073 89
all 15074
imp 15075 89
= 9412 893
imp 15077 89
all 15078
imp 15079 89
* 893 127
s 15081
= 7 15082
imp 15083 89
all 15084
imp 15085 89
* 1 15082
+ 15087 5
= 142 15088
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
imp 15086 15093
imp 15094 89
= 864 14974
imp 15096 89
all 15097
imp 15098 89
+ 14979 862
= 142 15100
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
imp 15099 15105
imp 15106 89
imp 15095 15107
imp 15080 15108
imp 13856 14841
all 15110
spec 15111 142 2818
spec 15109 1 15112
spec 107 322 2818
mp 15076 15113 15114
mp 14740 15115 2818
mp 14960 15072 15116
mp 14719 14945 15117
intro 15118
mp 14722 14764 15119
intro 15120
mp 14763 2818 15121
intro 15122
gen 15123
mp 14742 14756 15124
intro 15125
dne 15126
intro 15127
mp 1138 2818 2818
intro 15129
intro 15130
mp 1140 2818 15131
intro 15132
dne 15133
mp 1138 15128 15134
intro 15135
mp 900 2818 2818
intro 15137
intro 15138
mp 1140 2818 15139
intro 15140
dne 15141
mp 900 15136 15142
intro 15143
mp 1141 2818 2818
intro 15145
intro 15146
mp 1143 2818 15147
intro 15148
dne 15149
mp 1141 15144 15150
intro 15151
mp 265 2818 2818
intro 15153
intro 15154
mp 1143 2818 15155
intro 15156
dne 15157
mp 265 15152 15158
intro 15159
mp 1144 15160 2818
mp 14725 2818 15161
intro 15162
gen 15163
mp 1146 2818 15164
intro 15165
dne 15166
mp 14718 2818 15167
intro 15168
gen 15169
mp 1149 2818 15170
intro 15171
dne 15172
intro 15173
gen 15174
gen 15175
gen 15176
mp 1192 14717 15177
intro 15178
= 17 51
= 323 14812
imp 15181 89
all 15182
imp 15183 89
+ 14817 142
= 127 15185
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
imp 15184 15190
imp 15191 89
= 7 14812
imp 15193 89
all 15194
imp 15195 89
+ 14817 5
= 127 15197
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
imp 15196 15202
imp 15203 89
imp 15204 2656
imp 15192 15205
* 51 127
s 15207
= 184 15208
imp 15209 89
all 15210
imp 15211 89
* 1 15208
+ 15213 17
= 142 15214
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
imp 15212 15219
imp 15220 89
= 7 15208
imp 15222 89
all 15223
imp 15224 89
+ 15213 5
= 142 15226
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 15225 15231
imp 15232 89
imp 15233 119
imp 15221 15234
all 15235
= 621 571
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
imp 569 15241
imp 15242 89
= 621 721
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
imp 720 15248
imp 15249 89
imp 15250 119
imp 15243 15251
all 15252
all 15253
all 15254
spec 734 5 2818
spec 15255 1 15256
spec 732 0 15257
spec 15236 17 15258
spec 15206 51 15259
mp 1110 15260 2818
mp 265 15261 2818
intro 15262
mp 1110 2818 2818
intro 15264
intro 15265
mp 1112 2818 15266
intro 15267
dne 15268
mp 1110 15263 15269
intro 15270
mp 1098 2818 2818
intro 15272
intro 15273
mp 1112 2818 15274
intro 15275
dne 15276
mp 1098 15271 15277
intro 15278
mp 1113 2818 2818
intro 15280
intro 15281
mp 1115 2818 15282
intro 15283
dne 15284
mp 1113 15279 15285
intro 15286
mp 1115 2818 15155
intro 15288
dne 15289
mp 265 15287 15290
intro 15291
mp 1116 15292 2818
mp 15180 2818 15293
intro 15294
gen 15295
mp 1118 2818 15296
intro 15297
dne 15298
mp 4354 2818 15299
intro 15300
gen 15301
mp 1121 2818 15302
intro 15303
dne 15304
intro 15305
gen 15306
gen 15307
mp 1126 15179 15308
intro 15309
= 7447 17
spec 10990 59 2818
* 285 69
= 15313 1
* 8250 5
= 15315 1
= 15315 64
refl 7446
law 15318
subst 15317 1832 127 2818 15319
subst 15316 370 17 2818 15320
= 1 15315
* 285 70
= 8251 15323
* 5942 1
* 621 59
= 15325 15326
all 15327
spec 86 142 2818
spec 15328 5 15329
spec 15324 1 15330
subst 15322 7446 7447 15331 15319
subst 15314 7446 17 15321 15332
mp 15311 15312 15333
intro 15334
mp 10992 2818 15335
intro 15336
gen 15337
mp 373 2818 15338
intro 15339
dne 15340
mp 10958 2818 15341
intro 15342
gen 15343
mp 373 2818 15344
intro 15345
dne 15346
intro 15347
intro 15348
gen 15349
gen 15350
gen 15351
mp 1079 15310 15352
intro 15353
imp 1150 89
all 15355
imp 15356 89
imp 1064 15357
all 15358
imp 1122 89
all 15360
imp 15361 89
ind 1064
spec 15360 51 2818
spec 320 1 2818
mp 320 15364 15365
intro 15366
mp 15362 15363 15367
imp 14413 89
all 15369
imp 15370 89
spec 15369 1469 2818
s 8096
+ 15373 1
= 15374 13862
imp 15375 89
all 15376
imp 15377 89
+ 13867 8096
= 17 15379
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
imp 15378 15384
imp 15385 89
imp 15386 89
imp 14378 15387
imp 15388 89
imp 15389 89
imp 265 15390
imp 15391 89
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
imp 1180 15398
s 10184
+ 15400 1
= 15401 906
imp 15402 89
all 15403
imp 15404 89
+ 911 10184
= 17 15406
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
imp 15405 15411
imp 15412 89
imp 15413 89
imp 13656 15414
imp 15415 89
imp 15416 89
imp 265 15417
imp 15418 89
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
imp 1236 15425
all 15426
spec 934 17 2818
spec 15427 5 15428
spec 15399 1 15429
mp 892 15430 2818
mp 931 15372 15431
intro 15432
mp 15371 2818 15433
intro 15434
gen 15435
mp 1063 2818 15436
intro 15437
dne 15438
intro 15439
gen 15440
mp 15359 15368 15441
gen 15442
mp 1066 15354 15443
intro 15444
= 13 42
imp 15446 1978
spec 46 1 2818
spec 45 5 15448
spec 15447 17 15449
mp 1047 2818 2818
intro 15451
intro 15452
mp 1055 2818 15453
intro 15454
dne 15455
= 18 18
spec 1043 5 2818
refl 18
law 15459
mp 15457 15458 15460
intro 15461
mp 1045 15456 15462
mp 1046 15450 15463
intro 15464
gen 15465
gen 15466
gen 15467
mp 1061 15445 15468
intro 15469
imp 3281 89
all 15471
imp 15472 89
spec 15471 1 2818
mp 1031 2818 4667
mp 132 2818 2818
intro 15476
dne 15477
intro 15478
mp 1032 15475 15479
intro 15480
mp 1035 15474 15481
intro 15482
mp 15473 2818 15483
intro 15484
gen 15485
mp 218 11239 15486
intro 15487
dne 15488
mp 1038 2818 15489
intro 15490
= 5443 5
imp 219 15492
imp 123 1524
imp 15494 89
imp 15493 15495
imp 15496 89
spec 1036 0 2818
= 10045 1
spec 228 5 11590
mp 219 15500 2818
mp 123 15501 2818
add0 1
law 15503
subst 15499 1 5 15502 15504
intro 15505
mp 15493 2818 15506
mp 15494 15507 4636
intro 15508
mp 15497 15498 15509
intro 15510
mp 1038 2818 15511
intro 15512
mp 215 15491 15513
intro 15514
dne 15515
gen 15516
gen 15517
mp 1040 15470 15518
intro 15519
imp 1370 995
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
imp 1005 1378
imp 1339 15526
imp 15527 89
imp 15525 15528
imp 15529 89
imp 15530 89
imp 943 15531
imp 15532 89
imp 15533 89
imp 5828 15534
imp 15535 89
imp 15536 89
all 15537
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
spec 1029 5 2818
spec 15542 1 15543
imp 1370 4465
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 15549 4473
imp 15550 89
imp 15551 89
imp 5730 15552
imp 15553 89
imp 15554 89
imp 5828 15555
imp 15556 89
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
all 15561
imp 15562 89
imp 1677 89
all 15564
imp 15565 89
imp 1468 4465
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
imp 15571 4473
imp 15572 89
imp 15573 89
imp 1441 15574
imp 15575 89
imp 15576 89
imp 1439 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
spec 15564 5 2818
spec 15580 1 2818
mp 1022 15584 2818
intro 15585
mp 15582 15583 15586
intro 15587
mp 15566 2818 15588
intro 15589
gen 15590
mp 1024 2818 15591
intro 15592
dne 15593
mp 15563 2818 15594
intro 15595
gen 15596
mp 1027 15544 15597
intro 15598
dne 15599
gen 15600
gen 15601
mp 1030 15520 15602
intro 15603
imp 349 15542
all 15605
all 15606
= 7 6
imp 15608 89
all 15609
imp 15610 89
imp 11487 15542
imp 1642 995
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
imp 1005 1654
imp 1608 15618
imp 15619 89
imp 15617 15620
imp 15621 89
imp 15622 89
imp 943 15623
imp 15624 89
imp 15625 89
imp 1627 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
all 15632
imp 15633 89
imp 349 15634
all 15635
spec 15636 208 2818
spec 15612 1 15637
spec 107 208 2818
mp 15611 15638 15639
gen 15640
intro 15641
all 15612
imp 15606 15643
all 15644
= 7 0
imp 15646 89
all 15647
imp 15648 89
imp 15649 1028
all 15650
ind 15606
spec 196 1 2818
imp 112 201
imp 269 15654
spec 8584 0 8585
spec 15655 1 15656
mp 15649 15657 2818
mp 112 15658 9556
mp 195 15653 15659
intro 15660
dne 15661
intro 15662
gen 15663
mp 15651 15652 15664
imp 1522 89
imp 4428 5467
imp 15667 89
imp 15668 89
all 15669
imp 15670 89
imp 2332 1011
imp 1004 15672
imp 15673 89
imp 15671 15674
imp 15675 89
imp 15676 89
imp 5692 15677
imp 15678 89
imp 15679 89
imp 4413 15680
imp 15681 89
imp 15682 89
all 15683
imp 15684 89
spec 15540 0 2818
imp 1522 1524
= 64 5
imp 15688 89
imp 13719 15689
imp 15690 89
imp 15691 89
all 15692
imp 15693 89
imp 207 1538
imp 1536 15695
imp 15696 89
imp 15694 15697
imp 15698 89
imp 15699 89
imp 9602 15700
imp 15701 89
imp 15702 89
imp 15687 15703
imp 15704 89
spec 15683 1 2818
mp 15687 2818 4636
imp 14422 309
imp 15708 89
imp 15709 89
imp 265 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
imp 56 89
imp 15718 15719
imp 15720 89
spec 15692 51 2818
spec 320 17 2818
mp 15718 2818 15723
spec 56 1 2818
mp 56 15724 15725
intro 15726
mp 15721 15722 15727
intro 15728
mp 15694 2818 15729
mp 15696 15730 4668
intro 15731
mp 15699 9616 15732
intro 15733
mp 15702 15707 15734
intro 15735
mp 15705 15706 15736
intro 15737
mp 15685 15686 15738
intro 15739
mp 15542 2818 15740
intro 15741
imp 1642 4465
imp 15743 89
imp 15744 89
all 15745
imp 15746 89
imp 1477 1654
imp 1608 15748
imp 15749 89
imp 15747 15750
imp 15751 89
imp 15752 89
imp 5730 15753
imp 15754 89
imp 15755 89
imp 1627 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
imp 2391 995
imp 15765 89
imp 15766 89
all 15767
imp 15768 89
imp 1005 2240
imp 2139 15770
imp 15771 89
imp 15769 15772
imp 15773 89
imp 15774 89
imp 943 15775
imp 15776 89
imp 15777 89
imp 2377 15778
imp 15779 89
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
all 15784
imp 15785 89
imp 532 15786
spec 15787 1 2818
+ 252 1
= 15789 17
imp 15790 89
all 15791
imp 15792 89
= 7 252
imp 15794 89
all 15795
imp 15796 89
= 184 14812
imp 15798 89
all 15799
imp 15800 89
+ 14812 1
= 15802 5
imp 15803 89
all 15804
imp 15805 89
imp 15806 201
imp 15801 15807
s 55
spec 8584 15809 8585
spec 15808 5 15810
= 208 15809
= 6 1
imp 15813 201
spec 125 208 2818
spec 15814 15809 15815
= 1 252
= 252 1
+ 1 51
spec 15 1 2818
spec 14 51 15820
+ 5 51
= 1 15822
= 15822 1
s 5443
s 10045
= 15826 208
refl 15825
law 15828
subst 15827 5443 1 15504 15829
addS 1 0
law 15831
subst 15824 15825 208 15830 15832
refl 15819
law 15834
subst 15823 15819 208 15833 15835
= 252 208
refl 15809
law 15838
subst 15837 55 1 15725 15839
subst 15818 208 15819 15836 15840
subst 15818 15819 328 15821 15841
subst 15817 15809 328 15842 15839
subst 15813 15819 328 15821 15836
subst 15813 328 15809 15843 15844
mp 15812 15816 15845
mp 15797 15811 15846
= 1936 17
imp 15848 89
all 15849
imp 15850 89
= 15789 1832
imp 15852 89
all 15853
imp 15854 89
= 15802 8250
imp 15856 89
all 15857
imp 15858 89
= 8984 5
imp 15860 89
all 15861
imp 15862 89
imp 15863 15806
imp 15859 15864
+ 15208 1
= 15866 17
imp 15867 89
all 15868
imp 15869 89
= 15866 5
imp 15871 89
all 15872
imp 15873 89
imp 123 15874
imp 15870 15875
all 15876
spec 140 15809 2818
spec 15877 370 15878
spec 15865 5 15879
= 15802 1800
imp 15881 89
all 15882
imp 15883 89
imp 123 15884
imp 332 15885
imp 1339 15886
= 15802 5942
imp 15888 89
all 15889
imp 15890 89
imp 123 15891
imp 332 15892
imp 1608 15893
all 15894
= 15802 163
imp 15896 89
all 15897
imp 15898 89
imp 123 15899
imp 332 15900
imp 1536 15901
all 15902
all 15903
spec 344 51 2818
spec 15904 127 15905
spec 15895 1 15906
spec 15887 1 15907
imp 939 89
imp 11090 89
imp 15910 1935
spec 351 127 2818
spec 15911 51 15912
mp 15909 15913 2818
mp 1004 15908 15914
= 1006 0
mul0 127
law 15917
subst 15916 0 1 9619 15918
subst 1941 370 0 15919 8313
mp 940 2818 15920
intro 15921
mp 206 15922 9558
intro 15923
mp 5417 9557 15924
mp 361 15915 15925
spec 107 1 2818
mp 107 15926 15927
mp 15855 15880 15928
imp 10912 15863
spec 125 370 2818
spec 15930 5 15931
mp 1071 15932 2818
mp 15851 15929 15933
mp 15793 15847 15934
mp 349 15788 15935
imp 2407 89
all 15937
imp 15938 89
imp 2749 2357
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
imp 15944 6133
imp 15945 89
imp 15946 89
imp 4522 15947
imp 15948 89
imp 15949 89
imp 2717 15950
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
imp 2795 2635
imp 15959 89
imp 15960 89
all 15961
imp 15962 89
imp 15963 2644
imp 15964 89
imp 15965 89
imp 2718 15966
imp 15967 89
imp 15968 89
imp 2781 15969
imp 15970 89
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
= 412 0
imp 2716 15978
imp 2151 15978
imp 12736 2735
all 15981
all 15982
imp 15983 14585
imp 15984 89
imp 15985 89
imp 265 15986
imp 15987 89
imp 15988 89
all 15989
imp 15990 89
imp 15991 89
all 15992
imp 15993 89
imp 15994 2357
imp 15995 89
imp 15996 89
all 15997
imp 15998 89
imp 15999 6133
imp 16000 89
imp 16001 89
imp 15980 16002
imp 16003 89
imp 16004 89
imp 15979 16005
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
spec 15975 183 2818
= 183 0
imp 2157 16012
imp 1565 16012
imp 12691 2176
all 16015
all 16016
imp 16017 14497
imp 16018 89
imp 16019 89
imp 265 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
= 1469 285
imp 16029 89
imp 16028 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
imp 1609 2203
imp 2139 16036
imp 16037 89
imp 16035 16038
imp 16039 89
imp 16040 89
imp 16014 16041
imp 16042 89
imp 16043 89
imp 16013 16044
imp 16045 89
spec 16008 5 2818
mp 2157 2818 2818
intro 16048
dne 16049
intro 16050
mp 16013 2818 16051
mp 1565 2818 2818
intro 16053
dne 16054
intro 16055
mp 16014 2818 16056
imp 13856 1583
all 16058
all 16059
= 14249 13862
imp 16061 89
all 16062
imp 16063 89
+ 13867 10615
= 17 16065
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 16064 16070
imp 16071 89
imp 16072 89
imp 16060 16073
imp 16074 89
imp 16075 89
imp 265 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
* 5431 5
= 16085 142
imp 16086 89
imp 16084 16087
imp 16088 89
spec 16033 5431 2818
= 12938 12699
imp 16091 89
all 16092
imp 16093 89
+ 12704 12936
= 17 16095
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
imp 16094 16100
imp 16101 89
imp 16102 89
imp 16017 16103
imp 16104 89
imp 16105 89
imp 265 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
all 16112
imp 16113 89
imp 2230 16114
spec 13009 17 13010
spec 16115 1 16116
mp 1642 16117 2818
mp 16084 2818 16118
* 862 17
= 16120 1
* 621 64
* 628 7388
= 16123 1
= 16123 2198
refl 16122
law 16126
subst 16125 64 127 2818 16127
subst 16124 7203 142 2818 16128
* 1 1080
= 1 16123
* 1 5942
* 5 10277
= 16133 59
refl 16132
law 16135
subst 16134 5942 1080 10280 16136
spec 10147 5 10148
* 1610 5
* 5264 17
= 16140 1469
refl 16139
law 16142
subst 16141 1610 5431 5436 16143
= 1 16140
spec 10159 5 10165
subst 16145 16139 16122 16146 16143
subst 16124 16139 16085 16144 16147
subst 16124 16085 16132 16138 16148
subst 16124 16132 16130 16137 16149
subst 16131 16122 16130 16150 16127
subst 16121 16132 16130 16137 16138
subst 16121 16130 16122 16151 16152
subst 16121 16122 142 16129 16153
mp 16086 16119 16154
intro 16155
mp 16089 16090 16156
intro 16157
mp 16035 2818 16158
mp 2139 2818 2818
= 2198 0
refl 127
law 16162
subst 7844 127 0 2818 16163
subst 16161 0 127 16164 5256
= 1 13365
refl 7203
law 16167
subst 16166 7203 142 2818 16168
subst 3452 7203 0 16165 16169
mp 1565 2818 16170
intro 16171
mp 1477 16160 16172
intro 16173
intro 16174
mp 16037 16159 16175
intro 16176
mp 16040 16057 16177
intro 16178
mp 16043 16052 16179
intro 16180
mp 16046 16047 16181
intro 16182
mp 16010 16011 16183
intro 16184
intro 16185
mp 994 2818 2818
intro 16187
intro 16188
mp 15613 2818 16189
intro 16190
dne 16191
mp 994 16186 16192
intro 16193
mp 1642 2818 2818
intro 16195
intro 16196
mp 15613 2818 16197
intro 16198
dne 16199
mp 1642 16194 16200
intro 16201
mp 15614 16202 2818
mp 15977 2818 16203
intro 16204
gen 16205
mp 15616 2818 16206
intro 16207
dne 16208
intro 16209
mp 15619 2818 2818
intro 16211
intro 16212
mp 15621 2818 16213
intro 16214
dne 16215
mp 15619 16210 16216
intro 16217
mp 15617 2818 2818
intro 16219
intro 16220
mp 15621 2818 16221
intro 16222
dne 16223
mp 15617 16218 16224
intro 16225
mp 15622 2818 2818
intro 16227
intro 16228
mp 15624 2818 16229
intro 16230
dne 16231
mp 15622 16226 16232
intro 16233
mp 15624 2818 6074
intro 16235
dne 16236
mp 943 16234 16237
intro 16238
mp 15625 2818 2818
intro 16240
intro 16241
mp 15627 2818 16242
intro 16243
dne 16244
mp 15625 16239 16245
intro 16246
mp 1627 2818 2818
intro 16248
intro 16249
mp 15627 2818 16250
intro 16251
dne 16252
mp 1627 16247 16253
intro 16254
mp 15628 16255 2818
mp 15958 2818 16256
intro 16257
gen 16258
mp 15630 2818 16259
intro 16260
dne 16261
mp 15939 2818 16262
intro 16263
gen 16264
mp 15633 15936 16265
intro 16266
dne 16267
mp 15764 2818 16268
intro 16269
gen 16270
mp 1073 2818 16271
intro 16272
dne 16273
mp 15542 2818 16274
intro 16275
mp 1538 15742 16276
intro 16277
dne 16278
mp 15542 2818 16279
intro 16280
mp 206 2818 2818
intro 16282
dne 16283
intro 16284
intro 16285
mp 15696 15730 16286
intro 16287
mp 15699 9616 16288
intro 16289
mp 15702 15707 16290
intro 16291
mp 15705 15706 16292
intro 16293
mp 15685 15686 16294
intro 16295
mp 15542 2818 16296
intro 16297
mp 207 16281 16298
intro 16299
dne 16300
mp 15542 2818 16301
intro 16302
imp 739 4359
imp 1004 16304
spec 7061 17 7062
spec 16305 51 16306
mp 1536 16307 2818
mp 1522 16308 2818
mp 7051 7052 16309
intro 16310
dne 16311
intro 16312
intro 16313
mp 15696 15730 16314
intro 16315
mp 15699 9616 16316
intro 16317
mp 15702 15707 16318
intro 16319
mp 15705 15706 16320
intro 16321
mp 15685 15686 16322
intro 16323
mp 15542 2818 16324
intro 16325
mp 15666 16303 16326
intro 16327
dne 16328
intro 16329
imp 1894 15786
spec 16331 1 2818
imp 136 201
imp 844 16333
spec 8584 5 8585
spec 16334 17 16335
mp 349 16336 2818
= 769 6
imp 16338 89
all 16339
imp 16340 89
imp 16341 136
spec 247 5 2818
spec 16342 17 16343
mp 690 16344 2818
mp 488 16337 16345
mp 532 16332 16346
intro 16347
gen 16348
mp 15636 16330 16349
intro 16350
gen 16351
intro 16352
gen 16353
mp 15645 15665 16354
mp 15607 15642 16355
gen 16356
mp 1030 15604 16357
intro 16358
s 8110
+ 16360 1
= 16361 13862
imp 16362 89
all 16363
imp 16364 89
+ 13867 8110
= 17 16366
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
imp 16365 16371
imp 16372 89
imp 16373 89
imp 14378 16374
imp 16375 89
imp 16376 89
imp 265 16377
imp 16378 89
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
all 16383
imp 16384 89
s 8208
+ 16386 1
= 16387 12699
imp 16388 89
all 16389
imp 16390 89
+ 12704 8208
= 17 16392
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
imp 16391 16397
imp 16398 89
imp 16399 89
imp 14484 16400
imp 16401 89
imp 16402 89
imp 265 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
= 7 490
imp 16412 89
all 16413
imp 16414 89
* 1 490
+ 16416 5
= 621 16417
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
imp 16415 16422
imp 16423 89
imp 16424 284
imp 12691 16425
all 16426
all 16427
imp 16428 89
imp 16399 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 16434 89
all 16435
imp 637 284
imp 12736 16437
all 16438
all 16439
imp 16440 89
imp 14584 16441
imp 16442 89
imp 16443 89
all 16444
imp 16445 89
imp 16446 89
all 16447
imp 16448 89
= 827 796
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
imp 793 16454
imp 16455 89
imp 16456 284
imp 787 16457
all 16458
all 16459
imp 16460 89
imp 783 16461
imp 16462 89
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
all 16469
all 16470
spec 819 5 2818
spec 16471 1 16472
spec 817 412 16473
spec 16449 2049 16474
* 621 794
s 16476
+ 16477 1
= 16478 12745
imp 16479 89
all 16480
imp 16481 89
+ 12750 16476
= 17 16483
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
imp 16482 16488
imp 16489 89
imp 16490 89
imp 14572 16491
imp 16492 89
imp 16493 89
imp 265 16494
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
imp 12795 1583
all 16503
all 16504
* 628 827
s 16506
+ 16507 1
= 16508 12801
imp 16509 89
all 16510
imp 16511 89
+ 12806 16506
= 17 16513
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
imp 16512 16518
imp 16519 89
imp 16520 89
imp 16505 16521
imp 16522 89
imp 16523 89
imp 265 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
= 127 258
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
imp 256 16537
imp 16538 89
= 285 1348
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 1347 16544
imp 16545 89
imp 14749 16546
imp 12736 16547
all 16548
all 16549
= 127 16483
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
imp 16482 16555
imp 16556 89
imp 16557 89
imp 16550 16558
imp 16559 89
imp 16560 89
imp 16539 16561
imp 16562 89
imp 16563 89
all 16564
imp 16565 89
spec 16530 5 2818
spec 16564 1 2818
= 250 15208
imp 16569 89
all 16570
imp 16571 89
+ 15213 51
= 142 16573
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
imp 16572 16578
imp 16579 89
= 328 893
imp 16581 89
all 16582
imp 16583 89
= 328 1386
imp 16585 89
all 16586
imp 16587 89
* 51 142
s 16589
= 7 16590
imp 16591 89
all 16592
imp 16593 89
* 1 16590
+ 16595 5
= 285 16596
imp 16597 89
all 16598
imp 16599 89
imp 16600 89
imp 16594 16601
imp 16602 89
imp 16603 15204
imp 16588 16604
spec 16427 0 2818
spec 16605 51 16606
spec 356 285 2818
mp 16584 16607 16608
mp 16580 16609 2818
mp 265 2818 16610
= 5 628
imp 16612 89
* 289 285
s 16614
= 950 16615
imp 16616 89
all 16617
imp 16618 89
* 1 16615
+ 16620 948
= 621 16621
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
imp 16619 16626
imp 16627 89
+ 289 1
= 16629 2521
imp 16630 89
all 16631
imp 16632 89
+ 14869 1
= 16634 3159
imp 16635 89
all 16636
imp 16637 89
* 14869 621
s 16639
= 7 16640
imp 16641 89
all 16642
imp 16643 89
* 1 16640
+ 16645 5
= 628 16646
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
imp 16644 16651
imp 16652 89
* 14869 142
s 16654
= 7 16655
imp 16656 89
all 16657
imp 16658 89
* 1 16655
+ 16660 5
= 285 16661
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
imp 16659 16666
imp 16667 89
imp 16653 16668
imp 16638 16669
imp 803 16424
imp 12795 16671
all 16672
spec 16673 6 2818
spec 16670 10508 16674
= 16634 6
imp 16676 89
all 16677
imp 16678 89
imp 8581 16679
spec 190 6 2818
spec 16680 628 16681
mp 1287 16682 2818
mp 16633 16675 16683
* 412 621
s 16685
= 7 16686
imp 16687 89
all 16688
imp 16689 89
* 1 16686
+ 16691 5
= 628 16692
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
imp 16690 16697
imp 16698 89
= 1343 16640
imp 16700 89
all 16701
imp 16702 89
+ 16645 1341
= 628 16704
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
imp 16703 16709
imp 16710 89
imp 16699 16711
imp 5974 16712
* 289 628
s 16714
= 1570 16715
imp 16716 89
all 16717
imp 16718 89
* 1 16715
+ 16720 1568
= 794 16721
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
imp 16719 16726
imp 16727 89
imp 803 16728
imp 2500 16729
all 16730
spec 16731 5 2818
spec 16713 1 16732
mp 1287 16733 2818
all 16673
imp 12852 837
all 16736
all 16737
= 769 3159
imp 16739 89
all 16740
imp 16741 89
imp 728 16699
imp 16742 16743
imp 16738 16744
s 2160
= 184 16746
imp 16747 89
all 16748
imp 16749 89
* 183 827
s 16751
= 7 16752
imp 16753 89
all 16754
imp 16755 89
* 1 16752
+ 16757 5
= 1340 16758
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
imp 16756 16763
imp 16764 89
imp 16765 803
imp 16750 16766
all 16767
all 16768
imp 16424 803
imp 12795 16770
imp 16769 16771
all 16772
* 183 1340
s 16774
= 7 16775
imp 16776 89
all 16777
imp 16778 89
* 1 16775
+ 16780 5
= 1567 16781
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
imp 16779 16786
imp 16787 89
imp 16788 836
imp 620 16789
all 16790
all 16791
imp 637 836
imp 844 16793
imp 16792 16794
all 16795
all 16796
* 183 1567
s 16798
= 7 16799
imp 16800 89
all 16801
imp 16802 89
* 1 16799
+ 16804 5
= 2160 16805
imp 16806 89
all 16807
imp 16808 89
imp 16809 89
imp 16803 16810
imp 16811 89
= 1340 630
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
imp 627 16817
imp 16818 89
imp 16812 16819
imp 620 16820
all 16821
all 16822
= 794 747
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
imp 745 16828
imp 16829 89
imp 16830 16765
imp 844 16831
imp 16823 16832
all 16833
all 16834
all 16835
* 183 2160
s 16837
= 7 16838
imp 16839 89
all 16840
imp 16841 89
* 1 16838
+ 16843 5
= 2719 16844
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
imp 16842 16849
imp 16850 89
imp 16851 637
imp 620 16852
all 16853
all 16854
imp 851 16788
imp 844 16856
imp 16855 16857
all 16858
all 16859
all 16860
all 16861
= 2501 829
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
imp 826 16867
imp 16868 89
imp 16869 637
imp 620 16870
all 16871
all 16872
= 2160 630
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
imp 627 16878
imp 16879 89
imp 851 16880
imp 844 16881
imp 16873 16882
all 16883
all 16884
all 16885
all 16886
all 16887
spec 860 285 2818
spec 16888 142 16889
spec 16862 127 16890
spec 16836 17 16891
spec 16797 1386 16892
spec 16773 5 16893
spec 16745 1 16894
mp 16735 16895 2818
mp 12691 16896 2818
mp 284 16897 2818
mp 16424 16734 16898
mp 16628 16684 16899
intro 16900
= 25 794
imp 16902 89
all 16903
imp 16904 89
imp 1942 8581
imp 136 16906
spec 225 5 2818
spec 16907 628 16908
spec 16342 628 16343
mp 12691 16910 2818
mp 16905 16909 16911
mp 16613 16912 2818
mp 1287 16901 16913
mp 962 2818 16914
intro 16915
* 17 1340
s 16917
+ 16918 1
s 6
* 16920 142
s 16921
= 16919 16922
imp 16923 89
all 16924
imp 16925 89
* 1 16922
+ 16927 16917
= 285 16928
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
imp 16926 16933
imp 16934 89
subst 1678 5 628 2818 4373
* 12856 142
s 16937
= 1343 16938
imp 16939 89
all 16940
imp 16941 89
* 1 16938
+ 16943 1341
= 285 16944
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
imp 16942 16949
imp 16950 89
* 2521 127
s 16952
= 7 16953
imp 16954 89
all 16955
imp 16956 89
* 1 16953
+ 16958 5
= 142 16959
imp 16960 89
all 16961
imp 16962 89
imp 16963 89
imp 16957 16964
imp 16965 89
= 9425 16953
imp 16967 89
all 16968
imp 16969 89
+ 16958 628
= 142 16971
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
imp 16970 16976
imp 16977 89
+ 2521 1
* 3159 142
s 16980
= 16979 16981
imp 16982 89
all 16983
imp 16984 89
* 1 16981
+ 16986 794
= 285 16987
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
imp 16985 16992
imp 16993 89
= 7 16981
imp 16995 89
all 16996
imp 16997 89
+ 16986 5
= 285 16999
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
imp 16998 17004
imp 17005 89
imp 17006 9458
imp 16994 17007
* 3318 285
s 17009
= 184 17010
imp 17011 89
all 17012
imp 17013 89
* 1 17010
+ 17015 17
= 621 17016
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
imp 17014 17021
imp 17022 89
= 7 17010
imp 17024 89
all 17025
imp 17026 89
+ 17015 5
= 621 17028
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
imp 17027 17033
imp 17034 89
imp 17035 119
imp 17023 17036
all 17037
= 184 16686
imp 17039 89
all 17040
imp 17041 89
+ 16691 17
= 628 17043
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
imp 17042 17048
imp 17049 89
imp 16699 119
imp 17050 17051
all 17052
all 17053
= 794 571
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
imp 569 17059
imp 17060 89
= 794 721
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
imp 720 17066
imp 17067 89
imp 17068 119
imp 17061 17069
all 17070
all 17071
all 17072
spec 734 127 2818
spec 17073 17 17074
spec 17054 628 17075
spec 17038 621 17076
spec 17008 1 17077
* 2521 285
s 17079
= 9425 17080
imp 17081 89
all 17082
imp 17083 89
* 1 17080
+ 17085 628
= 621 17086
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
imp 17084 17091
imp 17092 89
= 16979 2521
imp 17094 89
all 17095
imp 17096 89
+ 3159 1
= 17098 3159
imp 17099 89
all 17100
imp 17101 89
* 3159 621
s 17103
= 7 17104
imp 17105 89
all 17106
imp 17107 89
* 1 17104
+ 17109 5
= 628 17110
imp 17111 89
all 17112
imp 17113 89
imp 17114 89
imp 17108 17115
imp 17116 89
imp 17117 17006
imp 17102 17118
spec 16673 628 2818
spec 17119 621 17120
spec 107 1386 2818
mp 17097 17121 17122
mp 17093 17123 2818
mp 16978 17078 17124
= 184 534
imp 17126 89
all 17127
imp 17128 89
* 1 534
+ 17130 17
= 285 17131
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
imp 17129 17136
imp 17137 89
subst 17138 5 628 2818 2818
mp 16966 17125 17139
subst 16951 621 1 17140 2818
subst 16935 628 5 16936 17141
mp 962 2818 17142
intro 17143
mp 16613 16916 17144
intro 17145
dne 17146
intro 17147
intro 17148
gen 17149
gen 17150
mp 14484 2818 17151
mp 16399 17152 2818
intro 17153
mp 16402 16611 17154
intro 17155
mp 16405 16568 17156
intro 17157
mp 16566 16567 17158
intro 17159
intro 17160
mp 16428 2818 2818
intro 17162
intro 17163
mp 16430 2818 17164
intro 17165
dne 17166
mp 16428 17161 17167
intro 17168
mp 16399 2818 2818
intro 17170
intro 17171
mp 16430 2818 17172
intro 17173
dne 17174
mp 16399 17169 17175
intro 17176
mp 16431 17177 2818
mp 16532 2818 17178
intro 17179
gen 17180
mp 16433 2818 17181
intro 17182
dne 17183
mp 16502 2818 17184
intro 17185
gen 17186
mp 16436 16475 17187
intro 17188
dne 17189
intro 17190
mp 783 2818 2818
intro 17192
intro 17193
mp 882 2818 17194
intro 17195
dne 17196
mp 783 17191 17197
intro 17198
mp 880 2818 2818
intro 17200
intro 17201
mp 882 2818 17202
intro 17203
dne 17204
mp 880 17199 17205
intro 17206
mp 883 2818 2818
intro 17208
intro 17209
mp 885 2818 17210
intro 17211
dne 17212
mp 883 17207 17213
intro 17214
mp 885 2818 15155
intro 17216
dne 17217
mp 265 17215 17218
intro 17219
mp 886 17220 2818
mp 16411 2818 17221
intro 17222
gen 17223
mp 888 2818 17224
intro 17225
dne 17226
mp 16385 2818 17227
intro 17228
gen 17229
mp 891 2818 17230
intro 17231
dne 17232
intro 17233
gen 17234
gen 17235
gen 17236
mp 935 16359 17237
intro 17238
* 412 628
s 17240
= 7 17241
imp 17242 89
all 17243
imp 17244 89
* 1 17241
+ 17246 5
= 794 17247
imp 17248 89
all 17249
imp 17250 89
imp 17251 89
imp 17245 17252
imp 17253 89
imp 17254 89
all 17255
imp 836 89
all 17257
imp 17258 89
= 1340 277
imp 17260 89
all 17261
imp 17262 89
imp 17263 89
imp 275 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
all 17269
spec 449 621 2818
spec 17270 285 17271
spec 17259 5 17272
= 184 17241
imp 17274 89
all 17275
imp 17276 89
+ 17246 17
= 794 17278
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
imp 17277 17283
imp 17284 89
* 322 794
s 17286
= 7 17287
imp 17288 89
all 17289
imp 17290 89
* 1 17287
+ 17292 5
= 827 17293
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
imp 17291 17298
imp 17299 89
* 322 621
s 17301
= 184 17302
imp 17303 89
all 17304
imp 17305 89
* 1 17302
+ 17307 17
= 628 17308
imp 17309 89
all 17310
imp 17311 89
imp 17312 89
imp 17306 17313
imp 17314 89
= 7 17302
imp 17316 89
all 17317
imp 17318 89
+ 17307 5
= 628 17320
imp 17321 89
all 17322
imp 17323 89
imp 17324 89
imp 17319 17325
imp 17326 89
imp 17327 119
imp 17315 17328
* 667 628
s 17330
= 184 17331
imp 17332 89
all 17333
imp 17334 89
* 1 17331
+ 17336 17
= 794 17337
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
imp 17335 17342
imp 17343 89
= 7 17331
imp 17345 89
all 17346
imp 17347 89
+ 17336 5
= 794 17349
imp 17350 89
all 17351
imp 17352 89
imp 17353 89
imp 17348 17354
imp 17355 89
imp 17356 119
imp 17344 17357
all 17358
* 412 794
s 17360
= 184 17361
imp 17362 89
all 17363
imp 17364 89
* 1 17361
+ 17366 17
= 827 17367
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
imp 17365 17372
imp 17373 89
= 7 17361
imp 17375 89
all 17376
imp 17377 89
+ 17366 5
= 827 17379
imp 17380 89
all 17381
imp 17382 89
imp 17383 89
imp 17378 17384
imp 17385 89
imp 17386 119
imp 17374 17387
all 17388
all 17389
= 1340 571
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
imp 569 17395
imp 17396 89
= 1340 721
imp 17398 89
all 17399
imp 17400 89
imp 17401 89
imp 720 17402
imp 17403 89
imp 17404 119
imp 17397 17405
all 17406
all 17407
all 17408
spec 734 285 2818
spec 17409 142 17410
spec 17390 17 17411
spec 17359 1 17412
spec 17329 5 17413
= 769 142
imp 17415 89
all 17416
imp 17417 89
= 323 285
imp 17419 89
all 17420
imp 17421 89
imp 17300 17327
imp 17422 17423
imp 787 16766
all 17425
spec 17426 17 2818
spec 17424 1 17427
mp 17418 17428 2818
mp 17254 17429 2818
mp 14868 17414 17430
mp 15043 17431 2818
subst 17300 1 5 17432 2818
mp 17285 2818 17433
intro 17434
gen 17435
mp 17256 17273 17436
intro 17437
dne 17438
intro 17439
intro 17440
intro 17441
gen 17442
gen 17443
gen 17444
gen 17445
gen 17446
gen 17447
gen 17448
mp 861 17239 17449
intro 17450
imp 477 397
imp 361 17452
all 17453
= 4754 5
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
imp 17454 17459
imp 17460 89
imp 17461 89
imp 361 17462
imp 17463 89
imp 17464 89
all 17465
+ 621 127
+ 17467 1
= 17468 5
imp 17469 89
all 17470
imp 17471 89
imp 17472 89
imp 400 17473
imp 17474 89
imp 17475 89
imp 361 17476
imp 17477 89
imp 17478 89
all 17479
imp 17480 89
spec 410 128 2818
spec 17481 5 17482
imp 836 284
imp 947 17484
all 17485
all 17486
imp 17487 89
imp 1204 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
all 17494
imp 17495 89
imp 803 754
imp 787 17497
all 17498
all 17499
imp 17500 89
all 17501
imp 11757 397
imp 361 17503
all 17504
imp 836 754
imp 947 17506
all 17507
all 17508
imp 17509 89
all 17510
imp 17511 89
imp 9324 17512
imp 17505 17513
imp 361 17514
imp 16765 754
imp 620 17516
all 17517
all 17518
imp 17519 89
all 17520
imp 17521 89
imp 11872 17522
imp 400 17523
imp 361 17524
all 17525
= 1567 630
imp 17527 89
all 17528
imp 17529 89
imp 17530 89
imp 627 17531
imp 17532 89
imp 17533 754
imp 620 17534
all 17535
all 17536
imp 17537 89
all 17538
imp 17539 89
imp 14914 17540
imp 400 17541
imp 361 17542
all 17543
all 17544
spec 767 142 2818
spec 17545 127 17546
spec 17526 17 17547
spec 17515 1 17548
mp 361 17549 2818
mp 17454 17550 2818
= 1559 17467
imp 17552 89
all 17553
imp 17554 89
imp 17472 9324
imp 17555 17556
imp 123 11872
imp 11836 17558
all 17559
spec 140 142 2818
spec 17560 4751 17561
spec 17557 1 17562
= 4751 4751
spec 4748 5 2818
refl 4751
law 17566
mp 17564 17565 17567
intro 17568
mp 4750 17563 17569
mp 17458 17570 2818
mp 11090 17551 17571
= 9359 1292
imp 17573 89
all 17574
imp 17575 89
+ 1297 285
= 17 17577
imp 17578 89
all 17579
imp 17580 89
imp 17581 89
imp 17576 17582
imp 17583 89
imp 16765 284
imp 1287 17585
all 17586
all 17587
imp 17588 89
imp 17584 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
* 667 127
s 17598
= 323 17599
imp 17600 89
all 17601
imp 17602 89
* 1 17599
+ 17604 142
= 5 17605
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
imp 17603 17610
imp 17611 89
= 142 16417
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
imp 16415 17617
imp 17618 89
= 127 16417
imp 17620 89
all 17621
imp 17622 89
imp 17623 89
imp 16415 17624
imp 17625 89
imp 17619 17626
imp 947 17627
all 17628
all 17629
imp 17630 89
imp 17612 17631
imp 17632 89
imp 17633 89
all 17634
imp 11757 525
imp 361 17636
all 17637
imp 9328 606
imp 361 17639
all 17640
* 893 142
s 17642
= 184 17643
imp 17644 89
all 17645
imp 17646 89
* 1 17643
+ 17648 17
= 5 17649
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
imp 17647 17654
imp 17655 89
= 285 630
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
imp 627 17661
imp 17662 89
imp 17663 644
imp 1287 17664
all 17665
all 17666
imp 17667 89
imp 17656 17668
imp 17669 89
imp 17670 89
all 17671
imp 17672 89
imp 393 17673
imp 17641 17674
imp 602 17675
imp 393 481
imp 361 17677
all 17678
= 5 15036
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
imp 15035 17684
imp 17685 89
= 621 796
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
imp 793 17691
imp 17692 89
= 127 796
imp 17694 89
all 17695
imp 17696 89
imp 17697 89
imp 793 17698
imp 17699 89
imp 17693 17700
imp 620 17701
all 17702
all 17703
imp 17704 89
imp 17686 17705
imp 17706 89
imp 17707 89
all 17708
imp 17709 89
imp 477 17710
imp 17679 17711
imp 473 17712
all 17713
spec 660 1 2818
spec 659 5 17715
spec 17714 127 17716
spec 17676 17 17717
mp 332 17718 2818
mp 17638 17719 2818
= 17468 17
imp 17721 89
all 17722
imp 17723 89
= 128 17467
imp 17725 89
all 17726
imp 17727 89
+ 628 142
= 143 17729
imp 17730 89
all 17731
imp 17732 89
+ 17729 1
= 17734 5
imp 17735 89
all 17736
imp 17737 89
imp 17738 739
imp 17733 17739
imp 123 11090
imp 3447 17741
all 17742
spec 140 17 2818
spec 17743 4746 17744
spec 17740 5 17745
+ 17 285
= 17747 4746
spec 17726 285 2818
spec 10535 285 10536
mp 17748 17749 17750
intro 17751
mp 17728 17746 17752
mp 17724 17753 2818
mp 132 17720 17754
= 9412 1388
imp 17756 89
all 17757
imp 17758 89
+ 1393 621
= 17 17760
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
imp 17759 17765
imp 17766 89
imp 16788 284
imp 1382 17768
all 17769
all 17770
imp 17771 89
imp 17767 17772
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
all 17778
imp 17779 89
spec 17778 1 2818
imp 836 17626
imp 947 17782
all 17783
all 17784
imp 17785 89
imp 17612 17786
imp 17787 89
spec 17592 17 2818
mp 17612 2818 2818
= 285 16692
imp 17791 89
all 17792
imp 17793 89
imp 17794 89
imp 16690 17795
imp 17796 89
= 142 16692
imp 17798 89
all 17799
imp 17800 89
imp 17801 89
imp 16690 17802
imp 17803 89
imp 17797 17804
imp 5958 17805
= 285 796
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
imp 793 17811
imp 17812 89
imp 17693 17813
imp 1382 17814
all 17815
spec 17816 5 2818
spec 17806 1 17817
mp 947 17818 2818
* 412 827
s 17820
= 7 17821
imp 17822 89
all 17823
imp 17824 89
* 1 17821
+ 17826 5
= 1340 17827
imp 17828 89
all 17829
imp 17830 89
imp 17831 89
imp 17825 17832
imp 17833 89
imp 17834 17797
imp 5958 17835
imp 16788 17693
imp 1382 17837
all 17838
spec 17839 5 2818
spec 17836 1 17840
mp 947 17841 2818
mp 836 17842 2818
mp 17619 17819 17843
intro 17844
intro 17845
gen 17846
gen 17847
mp 17785 17790 17848
intro 17849
mp 17788 17789 17850
intro 17851
mp 17594 17781 17852
intro 17853
intro 17854
mp 17630 2818 2818
intro 17856
intro 17857
mp 17632 2818 17858
intro 17859
dne 17860
mp 17630 17855 17861
intro 17862
intro 17790
intro 17864
mp 17632 2818 17865
intro 17866
dne 17867
mp 17612 17863 17868
intro 17869
mp 17633 17870 2818
mp 17780 2818 17871
intro 17872
gen 17873
mp 17635 17755 17874
intro 17875
dne 17876
mp 17597 2818 17877
intro 17878
gen 17879
mp 17502 17572 17880
intro 17881
dne 17882
intro 17883
mp 17458 2818 2818
intro 17885
intro 17886
mp 17460 2818 17887
intro 17888
dne 17889
mp 17458 17884 17890
intro 17891
mp 17454 2818 2818
intro 17893
intro 17894
mp 17460 2818 17895
intro 17896
dne 17897
mp 17454 17892 17898
intro 17899
mp 17461 2818 2818
intro 17901
intro 17902
mp 17463 2818 17903
intro 17904
dne 17905
mp 17461 17900 17906
intro 17907
mp 361 2818 2818
intro 17909
intro 17910
mp 17463 2818 17911
intro 17912
dne 17913
mp 361 17908 17914
intro 17915
mp 17464 17916 2818
mp 17496 2818 17917
intro 17918
gen 17919
mp 17466 17483 17920
intro 17921
dne 17922
gen 17923
gen 17924
gen 17925
gen 17926
mp 820 17451 17927
intro 17928
imp 803 17626
imp 1983 17930
all 17931
all 17932
imp 17933 89
all 17934
imp 17935 89
imp 393 17936
all 17937
spec 17937 5 2818
mp 8462 17939 8484
intro 17940
= 184 322
imp 17942 89
all 17943
imp 17944 89
imp 17945 17930
all 17946
all 17947
imp 17948 89
all 17949
imp 17950 89
imp 532 17951
imp 17937 17952
all 17953
imp 269 755
all 17955
all 17956
imp 17957 89
all 17958
imp 17959 89
imp 2675 17960
ind 17937
= 0 277
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
imp 275 17967
imp 17968 89
imp 16424 17969
imp 269 17970
all 17971
all 17972
spec 17958 0 2818
= 184 17
imp 17975 89
all 17976
imp 17977 89
spec 196 5 2818
= 769 0
imp 17980 89
all 17981
imp 17982 89
imp 112 8581
imp 17983 17984
spec 14923 0 14924
spec 17985 5 17986
mp 269 17987 2818
mp 2675 17988 4695
mp 17978 17979 17989
intro 17990
dne 17991
intro 17992
intro 17993
gen 17994
gen 17995
mp 17973 17974 17996
intro 17997
intro 17998
mp 17961 17962 17999
mp 393 2818 2818
= 184 667
imp 18002 89
all 18003
imp 18004 89
imp 836 644
imp 18005 18006
all 18007
all 18008
imp 18009 89
all 18010
imp 18011 89
imp 16699 89
all 18013
imp 803 89
all 18015
imp 18016 89
= 827 277
imp 18018 89
all 18019
imp 18020 89
imp 18021 89
imp 275 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
all 18027
spec 449 285 2818
spec 18028 142 18029
spec 18017 5 18030
imp 16765 17700
imp 897 18032
all 18033
all 18034
imp 18035 89
all 18036
imp 18037 89
* 322 285
s 18039
= 184 18040
imp 18041 89
all 18042
imp 18043 89
* 1 18040
+ 18045 17
= 5 18046
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
imp 18044 18051
imp 18052 89
imp 17813 17700
imp 787 18054
all 18055
all 18056
imp 18057 89
imp 18053 18058
imp 18059 89
imp 18060 89
all 18061
imp 11757 2034
imp 361 18063
all 18064
* 667 621
s 18066
= 184 18067
imp 18068 89
all 18069
imp 18070 89
* 1 18067
+ 18072 17
= 5 18073
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
imp 18071 18078
imp 18079 89
= 621 829
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
imp 826 18085
imp 18086 89
= 127 829
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
imp 826 18092
imp 18093 89
imp 18087 18094
imp 947 18095
all 18096
all 18097
imp 18098 89
imp 18080 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
imp 11757 18104
imp 18065 18105
imp 8622 18106
imp 393 3998
imp 361 18108
all 18109
= 5 17278
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
imp 17277 18115
imp 18116 89
= 628 16758
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
imp 16756 18122
imp 18123 89
= 127 16758
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
imp 16756 18129
imp 18130 89
imp 18124 18131
imp 620 18132
all 18133
all 18134
imp 18135 89
imp 18117 18136
imp 18137 89
imp 18138 89
all 18139
imp 18140 89
imp 9328 18141
imp 18110 18142
imp 2474 18143
all 18144
= 794 630
imp 18146 89
all 18147
imp 18148 89
imp 18149 89
imp 627 18150
imp 18151 89
imp 18152 644
imp 620 18153
all 18154
all 18155
imp 18156 89
imp 616 18157
imp 18158 89
imp 18159 89
all 18160
imp 18161 89
imp 393 18162
imp 609 18163
imp 602 18164
all 18165
all 18166
spec 660 5 2818
spec 18167 127 18168
spec 18145 17 18169
spec 18107 1 18170
mp 473 18171 2818
= 8 628
imp 18173 89
all 18174
imp 18175 89
imp 18176 2034
imp 361 18177
spec 18178 1 2818
mp 361 18179 2818
= 143 621
imp 18181 89
all 18182
imp 18183 89
imp 11090 123
imp 3442 18185
spec 140 1 2818
spec 139 127 18187
spec 18186 285 18188
mp 477 18189 2818
mp 18184 18190 2818
mp 9328 18180 18191
intro 18192
intro 18193
gen 18194
mp 484 18172 18195
= 2153 142
imp 18197 89
all 18198
imp 18199 89
imp 14914 123
imp 16905 18201
spec 139 621 18187
spec 18202 127 18203
* 322 628
s 18205
= 7 18206
imp 18207 89
all 18208
imp 18209 89
* 1 18206
+ 18211 5
= 794 18212
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
imp 18210 18217
imp 18218 89
= 8 794
imp 18220 89
all 18221
imp 18222 89
imp 18219 18223
= 8 827
imp 18225 89
all 18226
imp 18227 89
imp 836 18228
all 18229
= 8 1340
imp 18231 89
all 18232
imp 18233 89
imp 17266 18234
all 18235
all 18236
spec 665 621 2818
spec 18237 285 18238
spec 18230 17 18239
spec 18224 1 18240
mp 16699 18241 2818
mp 18176 18204 18242
mp 18200 18243 2818
mp 477 18196 18244
imp 16788 18094
imp 13856 18246
all 18247
all 18248
imp 18249 89
all 18250
imp 18251 89
spec 18250 1 2818
= 5 285
imp 18254 89
= 769 628
imp 18256 89
all 18257
imp 18258 89
= 621 17379
imp 18260 89
all 18261
imp 18262 89
imp 18263 89
imp 17378 18264
imp 18265 89
= 142 17379
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
imp 17378 18271
imp 18272 89
imp 18266 18273
imp 18259 18274
= 285 16758
imp 18276 89
all 18277
imp 18278 89
imp 18279 89
imp 16756 18280
imp 18281 89
imp 18124 18282
imp 1287 18283
all 18284
spec 18285 5 2818
spec 18275 1 18286
mp 787 18287 2818
* 412 1340
s 18289
= 7 18290
imp 18291 89
all 18292
imp 18293 89
* 1 18290
+ 18295 5
= 1567 18296
imp 18297 89
all 18298
imp 18299 89
imp 18300 89
imp 18294 18301
imp 18302 89
imp 18303 18266
imp 18259 18304
imp 16812 18124
imp 1287 18306
all 18307
spec 18308 5 2818
spec 18305 1 18309
mp 787 18310 2818
mp 16765 18311 2818
mp 17813 18288 18312
intro 18313
spec 16907 285 16908
spec 16342 285 16343
mp 897 18316 2818
mp 8557 18315 18317
mp 18255 18318 2818
mp 787 18314 18319
mp 17700 2818 18320
intro 18321
* 6 794
s 18323
= 184 18324
imp 18325 89
all 18326
imp 18327 89
* 1 18324
+ 18329 17
= 142 18330
imp 18331 89
all 18332
imp 18333 89
imp 18334 89
imp 18328 18335
imp 18336 89
subst 1678 5 285 2818 4373
* 893 827
s 18339
= 7 18340
imp 18341 89
all 18342
imp 18343 89
* 1 18340
+ 18345 5
= 1340 18346
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
imp 18344 18351
imp 18352 89
* 1386 794
s 18354
= 7 18355
imp 18356 89
all 18357
imp 18358 89
* 1 18355
+ 18360 5
= 142 18361
imp 18362 89
all 18363
imp 18364 89
imp 18365 89
imp 18359 18366
imp 18367 89
= 323 18340
imp 18369 89
all 18370
imp 18371 89
+ 18345 142
= 1340 18373
imp 18374 89
all 18375
imp 18376 89
imp 18377 89
imp 18372 18378
imp 18379 89
* 1386 1340
s 18381
= 9359 18382
imp 18383 89
all 18384
imp 18385 89
* 1 18382
+ 18387 285
= 1567 18388
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
imp 18386 18393
imp 18394 89
= 7 18382
imp 18396 89
all 18397
imp 18398 89
+ 18387 5
= 1567 18400
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 18399 18405
imp 18406 89
imp 18407 2836
imp 18395 18408
* 2521 1567
s 18410
= 184 18411
imp 18412 89
all 18413
imp 18414 89
* 1 18411
+ 18416 17
= 2160 18417
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
imp 18415 18422
imp 18423 89
= 7 18411
imp 18425 89
all 18426
imp 18427 89
+ 18416 5
= 2160 18429
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
imp 18428 18434
imp 18435 89
imp 18436 119
imp 18424 18437
all 18438
* 412 2160
s 18440
= 184 18441
imp 18442 89
all 18443
imp 18444 89
* 1 18441
+ 18446 17
= 2719 18447
imp 18448 89
all 18449
imp 18450 89
imp 18451 89
imp 18445 18452
imp 18453 89
= 7 18441
imp 18455 89
all 18456
imp 18457 89
+ 18446 5
= 2719 18459
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
imp 18458 18464
imp 18465 89
imp 18466 119
imp 18454 18467
all 18468
all 18469
= 2501 571
imp 18471 89
all 18472
imp 18473 89
imp 18474 89
imp 569 18475
imp 18476 89
= 2501 721
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
imp 720 18482
imp 18483 89
imp 18484 119
imp 18477 18485
all 18486
all 18487
all 18488
spec 734 827 2818
spec 18489 794 18490
spec 18470 285 18491
spec 18439 127 18492
spec 18409 1 18493
mp 18380 18494 2818
mp 18353 18495 2818
subst 18368 127 1 18496 2818
intro 18497
* 6 1340
s 18499
= 184 18500
imp 18501 89
all 18502
imp 18503 89
* 1 18500
+ 18505 17
= 1567 18506
imp 18507 89
all 18508
imp 18509 89
imp 18510 89
imp 18504 18511
imp 18512 89
refl 285
law 18514
subst 9022 285 5 18338 18515
subst 18513 5 285 18516 2818
mp 18353 18498 18517
subst 18337 285 5 18338 18518
mp 17700 2818 18519
intro 18520
mp 18255 18322 18521
intro 18522
dne 18523
intro 18524
intro 18525
gen 18526
gen 18527
mp 18035 18253 18528
intro 18529
intro 18530
mp 18057 2818 2818
intro 18532
intro 18533
mp 18059 2818 18534
intro 18535
dne 18536
mp 18057 18531 18537
intro 18538
mp 18053 2818 2818
intro 18540
intro 18541
mp 18059 2818 18542
intro 18543
dne 18544
mp 18053 18539 18545
intro 18546
mp 18060 18547 2818
mp 18252 2818 18548
intro 18549
gen 18550
mp 18062 18245 18551
intro 18552
dne 18553
mp 18038 2818 18554
intro 18555
gen 18556
mp 18014 18031 18557
intro 18558
dne 18559
mp 18012 2818 18560
intro 18561
gen 18562
mp 17935 18001 18563
intro 18564
dne 18565
intro 18566
= 25 183
imp 18568 89
all 18569
imp 18570 89
imp 201 123
imp 18571 18572
spec 139 208 18187
spec 18573 17 18574
spec 117 1 2818
mp 117 18575 18576
mp 532 18577 2818
mp 393 18567 18578
intro 18579
intro 18580
gen 18581
mp 17954 18000 18582
mp 17938 17941 18583
intro 18584
intro 18585
intro 18586
gen 18587
gen 18588
gen 18589
gen 18590
mp 768 17929 18591
intro 18592
+ 579 5
= 18594 285
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
imp 720 18599
imp 18600 89
+ 579 17
= 18602 285
imp 18603 89
all 18604
imp 18605 89
imp 18606 89
imp 569 18607
imp 18608 89
= 769 18040
imp 18610 89
all 18611
imp 18612 89
* 18040 1
+ 18614 127
= 18615 621
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
imp 18613 18620
imp 18621 89
= 7 18040
imp 18623 89
all 18624
imp 18625 89
+ 18614 5
= 18627 621
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
imp 18626 18632
imp 18633 89
imp 18634 1941
imp 18622 18635
* 18067 1
+ 18637 17
= 18638 628
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
imp 18071 18643
imp 18644 89
= 7 18067
imp 18646 89
all 18647
imp 18648 89
+ 18637 5
= 18650 628
imp 18651 89
all 18652
imp 18653 89
imp 18654 89
imp 18649 18655
imp 18656 89
imp 18657 119
imp 18645 18658
all 18659
= 691 794
imp 18661 89
all 18662
imp 18663 89
imp 18664 89
imp 690 18665
imp 18666 89
= 418 794
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
imp 416 18672
imp 18673 89
imp 18674 119
imp 18667 18675
all 18676
all 18677
spec 710 142 2818
spec 18678 270 18679
spec 18660 5 18680
spec 18636 1 18681
+ 18045 5
= 621 18683
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
imp 18626 18688
imp 18689 89
imp 18690 18634
* 623 1
+ 18692 5
= 18693 628
imp 18694 89
all 18695
imp 18696 89
imp 18697 89
imp 627 18698
imp 18699 89
imp 637 18700
all 18701
= 794 277
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
imp 275 18707
imp 18708 89
= 432 794
imp 18710 89
all 18711
imp 18712 89
imp 18713 89
imp 275 18714
imp 18715 89
imp 18709 18716
all 18717
all 18718
spec 715 142 2818
spec 18719 127 18720
spec 18702 17 18721
spec 18691 5 18722
mp 578 18723 2818
mp 18609 18682 18724
spec 18691 1 18722
mp 728 18726 2818
mp 18601 18725 18727
intro 18728
intro 18729
gen 18730
gen 18731
gen 18732
gen 18733
gen 18734
mp 735 18593 18735
intro 18736
mp 275 2818 2818
intro 18738
intro 18739
mp 283 2818 18740
intro 18741
dne 18742
mp 275 2818 18743
mp 281 2818 2818
intro 18745
intro 18746
mp 283 2818 18747
intro 18748
dne 18749
spec 18604 1 2818
* 537 5
+ 18752 17
= 18753 1
subst 4744 142 277 2818 9461
= 18753 42
= 579 570
spec 66 271 2818
spec 18757 1 18758
refl 432
law 18760
subst 18756 431 276 18759 18761
subst 18754 277 142 18755 18762
mp 433 18751 18763
intro 18764
mp 18606 2818 18765
intro 18766
gen 18767
mp 280 18750 18768
intro 18769
dne 18770
mp 436 18744 18771
intro 18772
intro 18773
gen 18774
gen 18775
gen 18776
gen 18777
mp 716 18737 18778
intro 18779
imp 677 89
all 18781
+ 672 17
= 673 18783
= 9447 10534
imp 18785 5928
spec 9453 17 9454
spec 18786 672 18787
+ 14726 142
= 18789 1
* 667 1
+ 18791 127
+ 14726 127
= 18792 18793
imp 393 1941
imp 136 18795
spec 229 5 2818
spec 18796 1 18797
= 769 667
imp 18799 89
all 18800
imp 18801 89
= 323 893
imp 18803 89
all 18804
imp 18805 89
+ 967 127
= 18807 621
+ 18791 142
= 18809 621
imp 18810 219
imp 18808 18811
imp 18806 18812
= 9359 1386
imp 18814 89
all 18815
imp 18816 89
+ 1291 142
= 18818 628
* 893 1
+ 18820 285
= 18821 628
imp 18822 219
imp 18819 18823
imp 18817 18824
all 18825
= 9412 2521
imp 18827 89
all 18828
imp 18829 89
+ 1387 285
= 18831 794
* 1386 1
+ 18833 17
= 18834 794
imp 18835 219
imp 18832 18836
imp 18830 18837
all 18838
all 18839
= 323 3159
imp 18841 89
all 18842
imp 18843 89
+ 2522 127
= 18845 827
* 2521 1
+ 18847 17
= 18848 827
imp 18849 219
imp 18846 18850
imp 18844 18851
all 18852
all 18853
all 18854
all 9380
spec 685 285 2818
spec 18856 142 18857
spec 18855 17 18858
spec 18840 127 18859
spec 18826 1 18860
spec 18813 5 18861
mp 18802 18862 2818
mp 677 18863 2818
mp 674 18864 2818
mp 123 18798 18865
= 9359 893
imp 18867 89
all 18868
imp 18869 89
= 18789 621
= 18792 621
imp 18872 393
imp 18871 18873
imp 18870 18874
= 9412 1386
imp 18876 89
all 18877
imp 18878 89
+ 1291 285
= 18880 628
+ 18820 142
= 18882 628
imp 18883 219
imp 18881 18884
imp 18879 18885
all 18886
= 9425 2521
imp 18888 89
all 18889
imp 18890 89
+ 1387 621
= 18892 794
imp 18893 18836
imp 18891 18894
all 18895
all 18896
spec 18855 127 18858
spec 18897 17 18898
spec 18887 5 18899
spec 18875 1 18900
mp 671 18901 2818
mp 674 18902 2818
mp 677 18903 2818
mp 219 18866 18904
subst 1678 5 1 18905 4373
subst 1057 1 5 18906 5579
refl 18783
law 18908
subst 18794 5 1 18907 18909
= 1 18807
refl 676
law 18912
subst 18911 676 285 2818 18913
subst 3643 676 18783 18910 18914
subst 18790 285 18783 18915 2818
mp 18784 18788 18916
mp 2835 2818 18917
intro 18918
gen 18919
mp 18782 2818 18920
intro 18921
dne 18922
mp 37 2818 18923
intro 18924
gen 18925
mp 694 2818 18926
intro 18927
dne 18928
intro 18929
mp 702 2818 2818
intro 18931
intro 18932
mp 704 2818 18933
intro 18934
dne 18935
mp 702 18930 18936
intro 18937
mp 416 2818 2818
intro 18939
intro 18940
mp 704 2818 18941
intro 18942
dne 18943
mp 416 18938 18944
intro 18945
mp 705 18946 2818
intro 18947
mp 695 2818 2818
intro 18949
intro 18950
mp 697 2818 18951
intro 18952
dne 18953
mp 695 18948 18954
intro 18955
intro 11530
intro 18957
mp 697 2818 18958
intro 18959
dne 18960
mp 690 18956 18961
intro 18962
mp 698 18963 2818
intro 18964
intro 18965
gen 18966
gen 18967
gen 18968
gen 18969
mp 711 18780 18970
intro 18971
s 18789
+ 18973 1
= 18974 18789
imp 18975 89
all 18976
imp 18977 89
spec 196 673 2818
+ 18807 1
= 18980 18789
imp 18981 89
all 18982
imp 18983 89
= 18974 18807
imp 18985 89
all 18986
imp 18987 89
+ 15081 285
s 18989
+ 18990 1
* 893 17
+ 18992 142
= 18991 18993
imp 18994 89
all 18995
imp 18996 89
+ 18993 1
= 18998 5
imp 18999 89
all 19000
imp 19001 89
= 18991 5
imp 19003 89
all 19004
imp 19005 89
imp 19002 19006
imp 18997 19007
* 1386 142
+ 19009 621
s 19010
+ 19011 1
= 19012 17
imp 19013 89
all 19014
imp 19015 89
= 19012 5
imp 19017 89
all 19018
imp 19019 89
imp 123 19020
imp 19016 19021
all 19022
s 673
spec 140 19024 2818
spec 19023 676 19025
spec 19008 673 19026
+ 14726 667
+ 19028 1
= 19029 18807
imp 19030 89
all 19031
imp 19032 89
= 18974 19028
imp 19034 89
all 19035
imp 19036 89
+ 15081 893
= 18991 19038
imp 19039 89
all 19040
imp 19041 89
+ 19038 1
= 19043 5
imp 19044 89
all 19045
imp 19046 89
imp 19047 19006
imp 19042 19048
+ 672 322
spec 19023 19050 19025
spec 19049 676 19051
+ 14726 322
+ 19053 1
= 19054 19028
imp 19055 89
all 19056
imp 19057 89
= 18974 19053
imp 19059 89
all 19060
imp 19061 89
+ 15081 667
= 18991 19063
imp 19064 89
all 19065
imp 19066 89
+ 19063 1
= 19068 5
imp 19069 89
all 19070
imp 19071 89
imp 19072 19006
imp 19067 19073
+ 672 412
spec 19023 19075 19025
spec 19074 19050 19076
= 19024 19075
= 18973 1
imp 19079 19006
spec 125 19024 2818
spec 19080 19075 19081
= 1 19053
addS 672 127
law 19084
refl 19075
law 19086
subst 19083 19075 19024 19085 19087
mp 19078 19082 19088
mp 19062 19077 19089
+ 14726 1
= 19091 14726
imp 19092 89
all 19093
imp 19094 89
+ 15081 1
= 19096 15081
imp 19097 89
all 19098
imp 19099 89
+ 15081 5
= 19068 19101
imp 19102 89
all 19103
imp 19104 89
imp 9517 19105
imp 19100 19106
+ 19009 1
= 19108 19009
imp 19109 89
all 19110
imp 19111 89
+ 19009 17
+ 19113 1
+ 19009 5
= 19114 19115
imp 19116 89
all 19117
imp 19118 89
imp 123 19119
imp 19112 19120
all 19121
+ 17079 1
= 19123 127
imp 19124 89
all 19125
imp 19126 89
+ 17079 17
+ 19128 1
= 19129 150
imp 19130 89
all 19131
imp 19132 89
imp 123 19133
imp 19127 19134
all 19135
all 19136
spec 159 672 2818
spec 19137 672 19138
spec 19122 412 19139
spec 19107 322 19140
spec 107 672 2818
mp 19095 19141 19142
mp 671 19143 2818
mp 19058 19090 19144
mp 19037 19052 19145
+ 967 1
= 19147 18807
imp 19148 89
all 19149
imp 19150 89
= 19029 967
imp 19152 89
all 19153
imp 19154 89
= 19043 18992
imp 19156 89
all 19157
imp 19158 89
+ 18992 1
= 19160 5
imp 19161 89
all 19162
imp 19163 89
imp 19164 19047
imp 19159 19165
+ 19009 1386
+ 19167 1
= 19168 17
imp 19169 89
all 19170
imp 19171 89
= 19168 5
imp 19173 89
all 19174
imp 19175 89
imp 123 19176
imp 19172 19177
all 19178
spec 140 19050 2818
spec 19179 675 19180
spec 19166 676 19181
* 667 183
+ 19183 1
= 19184 967
imp 19185 89
all 19186
imp 19187 89
= 19029 19183
imp 19189 89
all 19190
imp 19191 89
* 893 412
= 19043 19193
imp 19194 89
all 19195
imp 19196 89
+ 19193 1
= 19198 5
imp 19199 89
all 19200
imp 19201 89
imp 19202 19047
imp 19197 19203
* 322 6
spec 19179 19205 19180
spec 19204 675 19206
= 19050 19205
= 19028 1
imp 19209 19047
spec 125 19050 2818
spec 19210 19205 19211
= 1 19183
mulS 322 5
law 19214
refl 19205
law 19216
subst 19213 19205 19050 19215 19217
mp 19208 19212 19218
mp 19192 19207 19219
= 19198 1291
imp 19221 89
all 19222
imp 19223 89
imp 8581 19224
imp 15080 19225
= 9425 1386
imp 19227 89
all 19228
imp 19229 89
* 1386 17
+ 19231 1
= 19232 1387
imp 19233 89
all 19234
imp 19235 89
imp 123 19236
imp 19230 19237
all 19238
= 16979 127
imp 19240 89
all 19241
imp 19242 89
* 2521 17
+ 19244 1
= 19245 163
imp 19246 89
all 19247
imp 19248 89
imp 123 19249
imp 19243 19250
all 19251
all 19252
spec 172 322 2818
spec 19253 322 19254
spec 19239 6 19255
spec 19226 1 19256
mp 15076 19257 15114
mp 201 19258 2818
mp 19188 19220 19259
mp 19155 19182 19260
= 676 676
spec 19149 17 2818
mp 19262 19263 18913
intro 19264
mp 19151 19261 19265
mp 19033 19146 19266
mp 18988 19027 19267
= 676 673
= 18807 1
imp 19270 19002
spec 125 676 2818
spec 19271 673 19272
= 1 18789
refl 673
law 19275
subst 19274 673 285 2818 19276
subst 19270 285 673 19277 2818
mp 19269 19273 19278
mp 18984 19268 19279
mp 18978 18979 19280
intro 19281
imp 219 89
spec 351 1 2818
spec 350 5 19284
mp 19283 19285 2818
mp 201 19282 19286
intro 19287
dne 19288
intro 19289
intro 19290
intro 19291
gen 19292
gen 19293
gen 19294
gen 19295
gen 19296
gen 19297
mp 686 18972 19298
intro 19299
+ 5 276
= 19301 142
spec 3440 276 2818
* 5 537
+ 17 19304
= 19305 1
spec 9055 276 9056
subst 19306 277 142 18755 19307
mp 19302 19303 19308
intro 19309
mp 3442 2818 19310
intro 19311
gen 19312
mp 280 18750 19313
intro 19314
dne 19315
intro 19316
gen 19317
gen 19318
gen 19319
gen 19320
mp 666 19300 19321
intro 19322
s 9404
* 19324 1
* 18040 17
s 19326
= 19325 19327
imp 19328 89
all 19329
imp 19330 89
imp 1894 19331
all 19332
imp 19333 89
all 19334
imp 219 481
imp 361 19336
all 19337
* 6 621
s 19339
* 19340 1
* 16686 17
s 19342
= 19341 19343
imp 19344 89
all 19345
imp 19346 89
imp 532 19347
all 19348
imp 19349 89
all 19350
imp 19351 89
imp 19338 19352
imp 473 19353
spec 551 17 2818
spec 19354 5 19355
mp 602 19356 2818
mp 609 19357 2818
+ 18045 127
= 5 19359
imp 19360 89
all 19361
imp 19362 89
imp 19363 89
imp 18613 19364
imp 19365 89
imp 803 17700
imp 787 19367
all 19368
all 19369
imp 19370 89
imp 19366 19371
imp 19372 89
imp 19373 89
all 19374
imp 19375 89
s 18752
* 536 285
+ 19378 17
* 19377 19379
+ 285 19380
= 19381 571
imp 19382 89
all 19383
imp 19384 89
imp 19385 89
imp 569 19386
imp 19387 89
* 18067 127
s 19389
* 18066 628
+ 19391 142
* 19390 19392
+ 628 19393
= 19394 630
imp 19395 89
all 19396
imp 19397 89
imp 19398 89
imp 627 19399
imp 19400 89
imp 637 19401
imp 620 19402
all 19403
all 19404
imp 19405 89
imp 19388 19406
imp 19407 89
s 431
* 270 142
+ 19410 5
* 19409 19411
+ 142 19412
spec 19374 19413 2818
= 25 536
imp 19415 89
all 19416
imp 19417 89
imp 136 16341
spec 190 5 2818
spec 19419 270 19420
= 143 536
imp 19422 89
all 19423
imp 19424 89
imp 11090 136
imp 9316 19426
imp 123 739
imp 1419 19428
all 19429
spec 140 5 2818
spec 19430 127 19431
spec 19427 270 19432
mp 2824 19433 2818
+ 16589 1
= 19435 536
imp 19436 89
all 19437
imp 19438 89
= 143 16589
imp 19440 89
all 19441
imp 19442 89
* 51 285
= 1434 19444
imp 19445 89
all 19446
imp 19447 89
+ 19444 1
= 19449 5
imp 19450 89
all 19451
imp 19452 89
imp 19453 11090
imp 19448 19454
imp 123 9324
imp 11804 19456
all 19457
spec 140 127 2818
spec 19458 15207 19459
spec 19455 270 19460
= 127 15207
spec 11111 15207 11112
= 1 16589
spec 56 127 2818
refl 15207
law 19466
subst 19464 15207 127 19465 19467
mp 19462 19463 19468
mp 19443 19461 19469
= 143 142
imp 19471 89
all 19472
imp 19473 89
= 19449 672
imp 19475 89
all 19476
imp 19477 89
imp 11090 19478
imp 9268 19479
= 328 667
imp 19481 89
all 19482
imp 19483 89
+ 4653 1
= 19485 967
imp 19486 89
all 19487
imp 19488 89
imp 123 19489
imp 19484 19490
all 19491
= 19485 163
imp 19493 89
all 19494
imp 19495 89
imp 123 19496
imp 602 19497
all 19498
all 19499
spec 172 51 2818
spec 19500 183 19501
spec 19492 127 19502
spec 19480 127 19503
spec 356 17 2818
mp 9264 19504 19505
spec 107 127 2818
mp 19474 19506 19507
mp 19439 19470 19508
mp 19425 19434 19509
mp 19418 19421 19510
mp 569 2818 19511
* 1 19411
+ 19513 142
* 19514 271
+ 19515 5
= 19413 19516
spec 19383 19514 2818
s 579
* 19519 19379
+ 285 19520
* 1 19379
+ 19522 285
* 19523 537
+ 19524 17
= 19521 19525
s 18614
* 18039 621
+ 19528 5
* 19527 19529
+ 621 19530
* 1 19529
+ 19532 621
* 19533 18040
+ 19534 5
= 19531 19535
all 19536
s 18637
* 18066 17
+ 19539 5
* 19538 19540
+ 17 19541
* 1 19540
+ 19543 17
* 19544 18067
+ 19545 5
= 19542 19546
all 19547
all 19548
spec 564 270 2818
spec 19549 142 19550
spec 19537 5 19551
spec 19526 1 19552
mp 19517 19518 19553
intro 19554
mp 19385 19512 19555
intro 19556
mp 19388 2818 19557
= 18692 19393
imp 19559 89
all 19560
imp 19561 89
* 17241 1
= 19563 5
imp 19564 89
all 19565
imp 19566 89
+ 794 5
= 19568 17278
imp 19569 89
all 19570
imp 19571 89
imp 19572 89
imp 17277 19573
imp 19574 89
imp 19567 19575
imp 17285 19576
+ 19528 127
* 19327 19578
= 184 17287
imp 19580 89
all 19581
imp 19582 89
+ 17292 17
= 827 19584
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
imp 19583 19589
imp 19590 89
* 17287 1
= 19592 5
imp 19593 89
all 19594
imp 19595 89
+ 827 5
= 19597 19584
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
imp 19583 19602
imp 19603 89
imp 19596 19604
imp 19591 19605
all 19606
= 184 17821
imp 19608 89
all 19609
imp 19610 89
+ 17826 17
= 1340 19612
imp 19613 89
all 19614
imp 19615 89
imp 19616 89
imp 19611 19617
imp 19618 89
* 17821 1
= 19620 5
imp 19621 89
all 19622
imp 19623 89
+ 1340 5
= 19625 19612
imp 19626 89
all 19627
imp 19628 89
imp 19629 89
imp 19611 19630
imp 19631 89
imp 19624 19632
imp 19619 19633
all 19634
all 19635
= 1567 571
imp 19637 89
all 19638
imp 19639 89
imp 19640 89
imp 569 19641
imp 19642 89
+ 1567 5
= 19644 571
imp 19645 89
all 19646
imp 19647 89
imp 19648 89
imp 569 19649
imp 19650 89
imp 583 19651
imp 19643 19652
all 19653
all 19654
all 19655
spec 597 621 2818
spec 19656 285 19657
spec 19636 5 19658
spec 19607 1 19659
spec 19577 19579 19660
mp 637 19661 2818
= 18692 19390
imp 19663 89
all 19664
imp 19665 89
* 893 628
s 19667
* 19668 142
s 19669
= 19563 19670
imp 19671 89
all 19672
imp 19673 89
* 19670 5
= 19563 19675
imp 19676 89
all 19677
imp 19678 89
imp 19674 19679
= 19592 17
imp 19681 89
all 19682
imp 19683 89
= 19592 69
imp 19685 89
all 19686
imp 19687 89
imp 19684 19688
all 19689
spec 381 19324 2818
spec 19690 19327 19691
spec 19680 19578 19692
* 6 628
s 19694
* 19695 1
= 19696 19670
imp 19697 89
all 19698
imp 19699 89
imp 5922 19700
spec 19701 5 2818
mp 620 19702 2818
mp 19666 19693 19703
mp 19562 19662 19704
intro 19705
intro 19706
gen 19707
gen 19708
mp 19405 19558 19709
intro 19710
mp 19408 19414 19711
intro 19712
mp 19376 2818 19713
intro 19714
gen 19715
mp 19335 19358 19716
intro 19717
dne 19718
intro 19719
intro 19720
intro 19721
gen 19722
gen 19723
gen 19724
gen 19725
mp 661 19323 19726
intro 19727
mp 569 2818 2818
intro 19729
intro 19730
mp 577 2818 19731
intro 19732
dne 19733
mp 569 2818 19734
mp 575 2818 2818
intro 19736
intro 19737
mp 577 2818 19738
intro 19739
dne 19740
= 6573 19359
imp 19742 89
all 19743
imp 19744 89
= 18614 17
imp 19746 89
all 19747
+ 628 127
+ 18072 142
= 19749 19750
imp 19751 89
all 19752
imp 19753 89
* 8 18040
+ 19755 127
= 6573 19756
spec 19752 8 2818
* 18 18067
+ 19759 142
= 10534 19760
* 5 18040
+ 19762 127
refl 621
law 19764
subst 2144 621 19763 2818 19765
* 17 18067
+ 19767 142
+ 19768 1
= 19769 19760
* 18067 5
= 1 19771
refl 18614
law 19773
subst 19772 18614 17 2818 19774
subst 1715 17 18614 19775 5574
+ 19768 19771
= 19777 1
* 1 8183
* 5 8183
+ 286 127
+ 19780 19781
+ 5 19782
+ 9518 19783
+ 19779 19784
+ 1 19785
= 1 19760
= 19760 1
+ 19780 286
+ 5 19789
+ 9518 19790
+ 19779 19791
+ 1 19792
+ 19793 127
* 5 8245
* 17 8245
+ 19796 10121
+ 17 19797
+ 1080 19798
+ 19795 19799
+ 5 19800
+ 19801 142
= 19802 1
+ 19792 127
+ 1 19804
+ 19800 142
+ 5 19806
= 19807 8
= 19806 1
+ 19791 127
+ 19779 19810
+ 19799 142
+ 19795 19812
+ 19795 1
= 19813 19814
= 19812 1
+ 19790 127
+ 9518 19817
+ 19798 142
+ 1080 19819
+ 1080 1
= 19820 19821
= 19819 1
+ 19789 127
+ 5 19824
+ 19797 142
+ 17 19826
= 19827 25
+ 19797 1
+ 10121 1
+ 19796 19830
= 19829 19831
* 621 628
* 127 19833
+ 19834 5
+ 19835 1
+ 19834 8
= 19836 19837
all 19838
spec 23 19780 2818
spec 19839 286 19840
spec 19832 127 19841
refl 19825
law 19843
subst 19828 19824 19782 19842 19844
+ 19798 1
+ 17 19829
= 19846 19847
+ 127 8
= 174 19849
all 19850
spec 23 5 2818
spec 19851 19789 19852
spec 19848 127 19853
subst 19823 19825 19783 19845 19854
refl 19818
law 19856
subst 19822 19817 19783 19855 19857
+ 19799 1
+ 1080 19846
= 19859 19860
+ 10256 5
+ 19862 1
+ 10256 8
= 19863 19864
all 19865
spec 23 9518 2818
spec 19866 19790 19867
spec 19861 127 19868
subst 19816 19818 19784 19858 19869
refl 19811
law 19871
subst 19815 19810 19784 19870 19872
+ 19800 1
+ 19795 19859
= 19874 19875
* 17 19833
+ 19877 5
+ 19878 1
+ 19877 8
= 19879 19880
all 19881
spec 23 19779 2818
spec 19882 19791 19883
spec 19876 127 19884
subst 19809 19811 19785 19873 19885
refl 19805
law 19887
subst 19808 19804 19785 19886 19888
+ 19801 1
+ 5 19874
= 19890 19891
spec 23 1 2818
spec 22 19792 19893
spec 19892 127 19894
subst 19803 19805 19786 19889 19895
= 19760 9447
= 19759 1
+ 8183 285
+ 51 19899
* 13 19900
+ 8245 621
+ 51 19902
* 10950 19903
= 19904 1
+ 19779 9518
+ 1 19906
+ 19907 19790
+ 19795 1080
+ 5 19909
+ 19910 19798
= 19911 1
+ 19906 19790
+ 1 19913
+ 19909 19798
+ 5 19915
= 19916 8
+ 19909 1
+ 19795 19821
= 19918 19919
spec 19882 9518 19883
spec 19920 19790 19921
refl 19914
law 19923
subst 19917 19913 19792 19922 19924
+ 19910 1
+ 5 19918
= 19926 19927
spec 22 19906 19893
spec 19928 19790 19929
subst 19912 19914 19793 19925 19930
* 1 19900
* 5 19900
+ 19932 19933
* 5 19903
* 17 19903
+ 19935 19936
= 19937 1
+ 19907 19933
+ 19910 19936
= 19940 19926
= 19936 1
* 5 51
* 5 19899
+ 19943 19944
* 17 19902
+ 7949 19946
= 19947 1
+ 5 19944
+ 17 19946
= 19950 25
+ 8245 1
* 17 19952
+ 19796 70
= 19953 19954
* 127 8
+ 163 370
= 19956 19957
all 19958
spec 74 5 2818
spec 19959 8183 19960
spec 19955 285 19961
refl 19949
law 19963
subst 19951 19944 19789 19962 19964
+ 1 19946
= 19947 19966
refl 19945
law 19968
subst 19967 19943 5 13803 19969
subst 19948 19949 19790 19965 19970
* 17 328
+ 7949 70
= 19972 19973
spec 19959 51 19960
spec 19974 19899 19975
subst 19942 19945 19790 19971 19976
refl 19939
law 19978
subst 19941 19933 19790 19977 19979
+ 1 19936
= 19937 19981
= 19935 1
* 1 19899
+ 52 19984
* 5 19902
+ 19943 19986
= 19987 1
+ 1 19984
+ 5 19986
= 19990 8
* 5 19952
+ 19795 59
= 19992 19993
spec 74 1 2818
spec 73 8183 19995
spec 19994 285 19996
refl 19989
law 19998
subst 19991 19984 19906 19997 19999
+ 1 19986
= 19987 20001
spec 53 1 2818
refl 19985
law 20004
subst 20002 52 1 20003 20005
subst 19988 19989 19907 20000 20006
* 5 328
+ 19943 59
= 20008 20009
spec 73 51 19995
spec 20010 19899 20011
subst 19983 19985 19907 20007 20012
refl 19934
law 20014
subst 19982 19932 19907 20013 20015
subst 19938 19939 19908 19980 20016
* 10950 1
+ 59 70
= 20018 20019
spec 80 1 2818
spec 79 5 20021
spec 20020 19900 20022
subst 19905 19934 19908 20017 20023
subst 19905 19908 19793 19931 20024
* 13 18040
* 10950 18067
= 20027 20018
= 18067 1
+ 19899 51
+ 19902 51
= 20031 1
+ 51 285
+ 8183 20033
+ 8245 328
+ 51 19952
= 20035 20036
+ 19833 8
+ 19833 1
+ 5 20039
= 20038 20040
all 20041
spec 34 8183 2818
spec 20042 51 20043
spec 20037 285 20044
+ 8183 14126
+ 621 51
+ 8245 20047
= 20048 19952
spec 10606 51 10607
refl 20046
law 20051
subst 20049 14126 20033 20050 20052
+ 19902 1
+ 8245 1559
= 20054 20055
+ 19833 5
+ 20057 1
= 20058 20038
all 20059
spec 23 8183 2818
spec 20060 285 20061
spec 20056 51 20062
subst 20032 20046 20034 20053 20063
subst 20032 20034 19900 20045 20064
s 19899
= 1 20031
+ 19899 0
s 20068
+ 19902 0
s 20070
= 20071 208
add0 19899
law 20073
refl 20069
law 20075
subst 20072 20068 19899 20074 20076
addS 19899 0
law 20078
subst 20032 20069 20066 20077 20079
refl 20030
law 20081
subst 20067 20030 20066 20080 20082
= 18067 208
= 18066 1
* 14112 285
* 20033 621
= 20087 1
+ 285 8183
spec 10606 8183 10607
+ 19444 8183
* 51 621
+ 20092 8245
+ 1 8245
= 20093 20094
spec 56 285 2818
refl 20091
law 20097
subst 20095 19444 285 20096 20098
* 20033 1
+ 55 1373
= 20100 20101
+ 51 5
* 20103 1
+ 55 59
= 20104 20105
all 20106
spec 80 51 2818
spec 20107 142 20108
spec 20102 285 20109
subst 20088 20091 20089 20099 20110
subst 20088 20089 19899 20090 20111
= 18066 5431
= 667 1
= 1 14126
= 14126 1
+ 142 0
s 20117
= 13729 208
add0 142
law 20120
refl 20118
law 20122
subst 20119 20117 142 20121 20123
addS 142 0
law 20125
subst 20116 20118 322 20124 20126
refl 14124
law 20128
subst 20115 14124 322 20127 20129
subst 20114 14124 14112 14129 20130
refl 18039
law 20132
subst 20113 322 14112 20131 20133
subst 20085 20086 19899 20112 20134
refl 18040
law 20136
subst 20084 18039 19899 20135 20137
subst 20029 20066 20030 20083 20138
subst 20029 20030 19900 20065 20139
refl 20026
law 20141
subst 20028 18040 19900 20140 20142
= 19759 18072
refl 19755
law 20145
subst 20144 8 13 10976 20146
subst 19898 20026 19901 20143 20147
subst 19898 19901 19793 20025 20148
refl 19756
law 20150
subst 19897 19755 19793 20149 20151
subst 19788 19794 19786 19896 20152
subst 19787 19756 19786 20153 20151
+ 19783 19907
+ 10121 142
+ 19796 20156
+ 17 20157
+ 20158 19910
= 20159 1
+ 9518 19782
+ 19779 20161
+ 1 20162
+ 5 20163
+ 1080 20157
+ 19795 20165
+ 5 20166
+ 17 20167
= 20168 1
+ 5 20162
+ 1 20170
+ 17 20166
+ 5 20172
= 20173 8
= 20172 1
+ 5 20161
+ 19779 20176
+ 17 20165
+ 19795 20178
= 20179 19814
+ 17 19821
+ 1080 25
= 20181 20182
+ 5 128
= 19849 20184
all 20185
spec 34 5 2818
spec 20186 9518 20187
spec 20183 19782 20188
refl 20177
law 20190
subst 20180 20176 19784 20189 20191
+ 17 19814
+ 19795 25
= 20193 20194
spec 20186 19779 20187
spec 20195 20161 20196
subst 20175 20177 19785 20192 20197
refl 20171
law 20199
subst 20174 20170 19785 20198 20200
spec 20186 1 20187
spec 32 20162 20202
subst 20169 20171 19786 20201 20203
+ 19782 19907
+ 5 20205
+ 20157 19910
+ 17 20207
= 20208 25
= 20207 1
+ 9518 19781
+ 19779 20211
+ 1 20212
+ 19780 20213
+ 1080 20156
+ 19795 20215
+ 5 20216
+ 19796 20217
= 20218 1
+ 19780 20212
+ 1 20220
+ 19796 20216
+ 5 20222
= 20223 8
= 20222 1
+ 19780 20211
+ 19779 20226
+ 19796 20215
+ 19795 20228
= 20229 19814
+ 19796 19821
+ 19796 1
+ 1080 20232
= 20231 20233
+ 19834 1
+ 5 20235
= 19837 20236
all 20237
spec 34 19780 2818
spec 20238 9518 20239
spec 20234 19781 20240
refl 20227
law 20242
subst 20230 20226 20161 20241 20243
+ 19796 19814
+ 19795 20232
= 20245 20246
spec 20238 19779 20239
spec 20247 20211 20248
subst 20225 20227 20162 20244 20249
refl 20221
law 20251
subst 20224 20220 20162 20250 20252
+ 19796 8
+ 5 20232
= 20254 20255
spec 20238 1 20239
spec 20256 20212 20257
subst 20219 20221 20163 20253 20258
+ 19781 19907
+ 19780 20260
+ 20156 19910
+ 19796 20262
= 20263 20232
= 20262 1
+ 9518 127
+ 19779 20266
+ 1 20267
+ 286 20268
+ 1080 142
+ 19795 20270
+ 5 20271
+ 10121 20272
= 20273 1
+ 286 20267
+ 1 20275
+ 10121 20271
+ 5 20277
= 20278 8
= 20277 1
+ 286 20266
+ 19779 20281
+ 10121 20270
+ 19795 20283
= 20284 19814
+ 10121 19821
+ 1080 19830
= 20286 20287
+ 10184 8
+ 10184 1
+ 5 20290
= 20289 20291
all 20292
spec 34 286 2818
spec 20293 9518 20294
spec 20288 127 20295
refl 20282
law 20297
subst 20285 20281 20211 20296 20298
+ 10121 19814
+ 19795 19830
= 20300 20301
spec 20293 19779 20294
spec 20302 20266 20303
subst 20280 20282 20212 20299 20304
refl 20276
law 20306
subst 20279 20275 20212 20305 20307
+ 10121 8
+ 5 19830
= 20309 20310
spec 20293 1 20294
spec 20311 20267 20312
subst 20274 20276 20213 20308 20313
+ 127 19907
+ 286 20315
+ 142 19910
+ 10121 20317
= 20318 19830
= 20317 1
+ 127 19906
+ 1 20321
+ 142 19909
+ 5 20323
= 20324 8
= 20323 1
+ 127 9518
+ 19779 20327
+ 142 1080
+ 19795 20329
= 20330 19814
spec 10129 9518 10130
refl 20328
law 20333
subst 20331 20327 20266 20332 20334
+ 142 19814
+ 19795 143
= 20336 20337
+ 285 8
+ 5 1434
= 20339 20340
all 20341
spec 34 127 2818
spec 20342 19779 20343
spec 20338 9518 20344
subst 20326 20328 20267 20335 20345
refl 20322
law 20347
subst 20325 20321 20267 20346 20348
spec 20342 1 20343
spec 14119 19906 20350
subst 20320 20322 20268 20349 20351
refl 20316
law 20353
subst 20319 20315 20268 20352 20354
+ 20156 1
+ 10121 143
= 20356 20357
+ 10184 5
+ 20359 1
= 20360 20289
all 20361
spec 23 286 2818
spec 20362 127 20363
spec 20358 19907 20364
subst 20265 20316 20269 20355 20365
subst 20265 20269 20213 20314 20366
refl 20261
law 20368
subst 20264 20260 20213 20367 20369
+ 20157 1
+ 19796 20356
= 20371 20372
spec 19839 19781 19840
spec 20373 19907 20374
subst 20210 20261 20214 20370 20375
subst 20210 20214 20163 20259 20376
refl 20206
law 20378
subst 20209 20205 20163 20377 20379
+ 20158 1
+ 17 20371
= 20381 20382
spec 19851 19782 19852
spec 20383 19907 20384
subst 20160 20206 20164 20380 20385
subst 20160 20164 19786 20204 20386
+ 19783 18614
+ 20158 19771
= 20389 20381
= 19771 1
* 19900 1
* 19903 5
= 20393 1
* 19899 1
+ 55 20395
* 19902 5
+ 251 20397
= 20398 1
+ 1 20395
+ 5 20397
= 20401 8
= 20397 1
+ 13276 1373
* 8245 5
+ 20405 5942
= 20406 1
+ 19779 1373
+ 19795 5942
= 20409 19814
= 1610 5431
spec 66 285 2818
spec 20411 1 20412
refl 20408
law 20414
subst 20410 1373 9518 20413 20415
= 20406 11259
= 20405 1
* 142 9518
* 285 1080
= 20420 1
* 7424 285
* 286 1
* 5 1373
= 20423 20424
spec 85 142 7392
spec 20425 285 20426
* 1006 285
* 1800 621
= 20429 5431
spec 13246 1 13247
refl 20428
law 20432
subst 20430 1006 7424 20431 20433
= 1 20429
spec 15328 1 15329
spec 7451 285 20436
subst 20435 20428 20419 20437 20433
subst 20421 20428 20422 20434 20438
subst 20421 20422 19779 20427 20439
* 285 5942
= 20441 1373
refl 13277
law 20443
subst 20442 1373 9518 20413 20444
* 8245 1
* 285 1610
= 20446 20447
spec 15328 285 15329
spec 20448 1 20449
subst 20418 13277 20419 20445 20450
subst 20418 20419 19779 20440 20451
refl 20404
law 20453
subst 20417 13276 19779 20452 20454
subst 20407 20408 19906 20416 20455
* 19902 1
+ 20446 1610
= 20457 20458
* 20057 1
* 19833 1
+ 20461 59
= 20460 20462
all 20463
spec 80 8183 2818
spec 20464 285 20465
spec 20459 1 20466
subst 20403 20404 19906 20456 20467
refl 20400
law 20469
subst 20402 20395 19906 20468 20470
+ 1 20397
= 20398 20472
refl 20396
law 20474
subst 20473 55 1 15725 20475
subst 20399 20400 19907 20471 20476
* 19903 1
+ 55 20457
= 20478 20479
spec 20107 19899 20108
spec 20480 1 20481
subst 20394 20396 19907 20477 20482
= 19771 64
subst 20484 18040 19900 20140 19774
subst 20391 20392 19907 20483 20485
refl 20388
law 20487
subst 20390 18614 19907 20486 20488
+ 1 19771
= 19777 20490
= 19768 1
= 19768 9447
= 19767 1
= 19767 70
refl 19762
law 20496
subst 20495 18040 19900 20140 20497
subst 20494 19933 19790 19977 20498
refl 19763
law 20500
subst 20493 19762 19790 20499 20501
subst 20492 19817 19783 19855 20502
+ 19763 18614
refl 20504
law 20505
subst 20491 19763 19783 20503 20506
subst 19778 20388 20155 20489 20507
subst 19778 20155 19786 20387 20508
subst 19778 19786 19756 20154 20509
subst 19770 18614 17 19776 20510
subst 19761 19763 621 19766 20511
mp 19757 19758 20512
intro 20513
mp 19754 2818 20514
intro 20515
gen 20516
mp 19748 2818 20517
intro 20518
dne 20519
mp 19745 2818 20520
intro 20521
gen 20522
mp 574 19741 20523
intro 20524
dne 20525
mp 588 19735 20526
intro 20527
intro 20528
intro 20529
gen 20530
gen 20531
gen 20532
gen 20533
gen 20534
mp 598 19728 20535
intro 20536
* 770 1927
+ 127 20538
= 20539 1
* 127 127
* 17 20541
* 1 20542
+ 17 2054
+ 5 20544
+ 20543 20545
+ 7381 20546
+ 7372 20547
+ 64 20548
* 5 1927
+ 20550 127
* 20551 322
+ 20552 17
= 1 20553
= 20553 1
+ 20543 20544
+ 7381 20556
+ 7372 20557
+ 64 20558
+ 20559 5
* 5 2049
* 142 142
* 127 20562
* 5 20563
+ 127 7383
+ 20564 20565
+ 7384 20566
+ 20561 20567
+ 7388 20568
+ 20569 17
= 20570 1
+ 20558 5
+ 64 20572
+ 20568 17
+ 7388 20574
+ 7388 1
= 20575 20576
= 20574 1
+ 20557 5
+ 7372 20579
+ 20567 17
+ 20561 20581
+ 20561 1
= 20582 20583
= 20581 1
+ 20556 5
+ 7381 20586
+ 20566 17
+ 7384 20588
+ 7384 1
= 20589 20590
= 20588 1
+ 20544 5
+ 20543 20593
+ 20565 17
+ 20564 20595
+ 20564 1
= 20596 20597
= 20595 1
+ 5 2054
+ 17 20600
+ 127 25
+ 17 128
= 20602 20603
spec 14120 5 14121
spec 20604 2054 20605
+ 2054 5
+ 17 20607
+ 7383 17
+ 127 20609
= 20610 128
+ 7383 1
+ 1 7383
= 20612 20613
spec 15 2054 2818
spec 20614 5 20615
refl 20608
law 20617
subst 20611 20607 20600 20616 20618
+ 20565 1
+ 127 20612
= 20620 20621
spec 14136 2054 14137
spec 20622 5 20623
subst 20599 20608 20601 20619 20624
subst 20599 20601 20545 20606 20625
refl 20594
law 20627
subst 20598 20593 20545 20626 20628
+ 20566 1
+ 20564 20620
= 20630 20631
* 285 285
* 142 20633
* 17 20634
+ 20635 5
+ 20636 1
+ 20635 8
= 20637 20638
all 20639
spec 23 20543 2818
spec 20640 20544 20641
spec 20632 5 20642
subst 20592 20594 20546 20629 20643
refl 20587
law 20645
subst 20591 20586 20546 20644 20646
+ 20567 1
+ 7384 20630
= 20648 20649
* 17 8183
+ 20651 5
+ 20652 1
+ 20651 8
= 20653 20654
all 20655
spec 23 7381 2818
spec 20656 20556 20657
spec 20650 5 20658
subst 20585 20587 20547 20647 20659
refl 20580
law 20661
subst 20584 20579 20547 20660 20662
+ 20568 1
+ 20561 20648
= 20664 20665
* 17 901
+ 20667 5
+ 20668 1
+ 20667 8
= 20669 20670
all 20671
spec 23 7372 2818
spec 20672 20557 20673
spec 20666 5 20674
subst 20578 20580 20548 20663 20675
refl 20573
law 20677
subst 20577 20572 20548 20676 20678
+ 20569 1
+ 7388 20664
= 20680 20681
+ 20607 1
+ 2054 8
= 20683 20684
all 20685
spec 23 64 2818
spec 20686 20558 20687
spec 20682 5 20688
subst 20571 20573 20549 20679 20689
= 20553 42
= 20552 1
+ 7381 17
+ 64 20693
* 20694 14068
+ 7384 127
+ 7388 20696
* 20697 14112
= 20698 1
+ 64 7372
+ 20700 20557
+ 7388 20561
+ 20702 1
+ 7388 20583
= 20703 20704
spec 20686 7372 20687
spec 20705 20557 20706
* 64 14068
* 20693 14068
+ 20708 20709
* 7388 14112
* 20696 14112
+ 20711 20712
= 20713 1
+ 20700 20709
+ 20702 20712
= 20716 20703
= 20712 1
+ 7381 20543
+ 20719 20544
+ 7384 20564
+ 20721 1
+ 7384 20597
= 20722 20723
spec 20656 20543 20657
spec 20724 20544 20725
* 7381 14068
* 17 14068
+ 20727 20728
* 7384 14112
* 127 14112
+ 20730 20731
= 20732 1
+ 20719 20728
+ 20721 20731
= 20735 20722
= 20731 1
+ 7949 2054
* 127 51
+ 20739 7383
= 20740 20613
refl 20738
law 20742
subst 20741 7949 17 7950 20743
* 127 328
+ 20739 370
= 20745 20746
* 142 8
+ 1832 1006
= 20748 20749
all 20750
spec 74 17 2818
spec 20751 51 20752
spec 20747 127 20753
subst 20737 20738 20544 20744 20754
refl 20734
law 20756
subst 20736 20728 20544 20755 20757
+ 1 20731
= 20732 20759
= 20730 1
* 7381 51
* 7381 127
+ 20762 20763
* 7384 51
* 7384 142
+ 20765 20766
= 20767 1
+ 7381 20763
+ 7384 20766
= 20770 20590
= 20766 1
* 2054 127
* 1 20773
* 7383 142
* 5 20775
= 20776 59
spec 8433 127 8434
refl 20774
law 20779
subst 20777 20773 20542 20778 20780
* 7384 1
* 5 8431
= 20782 20783
spec 85 2054 7392
spec 20784 127 20785
subst 20772 20774 20543 20781 20786
refl 20769
law 20788
subst 20771 20763 20543 20787 20789
+ 1 20766
= 20767 20791
spec 53 7381 2818
refl 20764
law 20794
subst 20792 20762 7381 20793 20795
subst 20768 20769 20719 20790 20796
* 7384 328
+ 20765 20782
= 20798 20799
* 20651 8
* 20651 5
* 20651 1
+ 20802 20803
= 20801 20804
all 20805
spec 74 7381 2818
spec 20806 51 20807
spec 20800 127 20808
subst 20761 20764 20719 20797 20809
refl 20729
law 20811
subst 20760 20727 20719 20810 20812
subst 20733 20734 20720 20758 20813
* 20696 1
+ 20782 370
= 20815 20816
* 20652 1
+ 20803 59
= 20818 20819
all 20820
spec 80 7381 2818
spec 20821 17 20822
spec 20817 14068 20823
subst 20718 20729 20720 20814 20824
subst 20718 20720 20557 20726 20825
refl 20715
law 20827
subst 20717 20709 20557 20826 20828
+ 1 20712
= 20713 20830
= 20711 1
* 64 51
* 64 127
+ 20833 20834
* 7388 51
* 7388 142
+ 20836 20837
= 20838 1
+ 64 20834
+ 7388 20837
= 20841 20576
spec 7391 127 7393
refl 20840
law 20844
subst 20842 20834 7372 20843 20845
+ 1 20837
= 20838 20847
spec 53 64 2818
refl 20835
law 20850
subst 20848 20833 64 20849 20851
subst 20839 20840 20700 20846 20852
* 7388 328
+ 20836 7389
= 20854 20855
* 2054 8
* 2054 5
+ 20858 8399
= 20857 20859
all 20860
spec 74 64 2818
spec 20861 51 20862
spec 20856 127 20863
subst 20832 20835 20700 20853 20864
refl 20710
law 20866
subst 20831 20708 20700 20865 20867
subst 20714 20715 20701 20829 20868
* 20697 1
+ 7389 20815
= 20870 20871
* 20607 1
+ 8399 59
= 20873 20874
all 20875
spec 80 64 2818
spec 20876 20693 20877
spec 20872 14068 20878
subst 20699 20710 20701 20869 20879
subst 20699 20701 20559 20707 20880
* 20694 412
* 20697 322
= 20883 20870
= 322 1
spec 10129 51 10130
= 1 14124
= 14124 1
= 20118 208
refl 14092
law 20890
subst 20889 8943 127 8945 20891
addS 127 0
law 20893
subst 20888 14092 412 20892 20894
refl 14088
law 20896
subst 20887 14088 412 20895 20897
subst 20885 14088 14068 20886 20898
refl 20882
law 20900
subst 20884 412 14068 20899 20901
* 1 322
= 20552 20903
= 20551 1
+ 64 7381
+ 20906 17
+ 7388 7384
+ 20908 1
+ 7388 20590
= 20909 20910
spec 20686 7381 20687
spec 20911 17 20912
= 20551 10534
= 20550 1
* 1 20600
* 5 25
+ 7388 59
= 20917 20918
spec 73 5 19995
spec 20919 2054 20920
= 20550 59
= 1927 1
= 1927 42
refl 554
law 20925
subst 20924 462 2054 7427 20926
subst 20923 20607 20600 20616 20927
refl 557
law 20929
subst 20922 554 20600 20928 20930
subst 20915 20916 20906 20921 20931
refl 558
law 20933
subst 20914 557 20906 20932 20934
subst 20905 20907 20694 20913 20935
refl 559
law 20937
subst 20904 558 20694 20936 20938
subst 20692 20882 20695 20902 20939
subst 20692 20695 20559 20881 20940
refl 560
law 20942
subst 20691 559 20559 20941 20943
subst 20555 20560 20549 20690 20944
subst 20554 560 20549 20945 20943
+ 20543 20600
+ 7381 20947
+ 7372 20948
+ 64 20949
+ 17 20950
+ 17 7383
+ 20564 20952
+ 7384 20953
+ 20561 20954
+ 7388 20955
+ 127 20956
= 20957 1
+ 17 20949
+ 64 20959
+ 127 20955
+ 7388 20961
= 20962 20576
= 20961 1
+ 17 20948
+ 7372 20965
+ 127 20954
+ 20561 20967
= 20968 20583
= 20967 1
+ 17 20947
+ 7381 20971
+ 127 20953
+ 7384 20973
= 20974 20590
= 20973 1
+ 20543 20601
+ 127 20952
+ 20564 20978
= 20979 20597
refl 20977
law 20981
subst 20980 20601 20545 20606 20982
+ 127 20597
+ 20564 128
= 20984 20985
spec 14120 20543 14121
spec 20986 20600 20987
subst 20976 20977 20546 20983 20988
refl 20972
law 20990
subst 20975 20971 20546 20989 20991
+ 127 20590
+ 7384 128
= 20993 20994
spec 14120 7381 14121
spec 20995 20947 20996
subst 20970 20972 20547 20992 20997
refl 20966
law 20999
subst 20969 20965 20547 20998 21000
+ 127 20583
+ 20561 128
= 21002 21003
spec 14120 7372 14121
spec 21004 20948 21005
subst 20964 20966 20548 21001 21006
refl 20960
law 21008
subst 20963 20959 20548 21007 21009
+ 127 20576
+ 7388 128
= 21011 21012
spec 14120 64 14121
spec 21013 20949 21014
subst 20958 20960 20549 21010 21015
= 20539 128
= 20538 1
+ 1 1181
+ 51 21019
* 21020 20600
+ 5 7432
+ 51 21022
* 21023 20952
= 21024 1
+ 7372 20719
+ 64 21026
+ 20600 21027
+ 20561 20721
+ 7388 21029
+ 20952 21030
= 21031 1
+ 20543 2054
+ 7381 21033
+ 7372 21034
+ 64 21035
+ 5 21036
+ 20564 7383
+ 7384 21038
+ 20561 21039
+ 7388 21040
+ 17 21041
= 21042 1
+ 5 21035
+ 64 21044
+ 17 21040
+ 7388 21046
= 21047 20576
= 21046 1
+ 5 21034
+ 7372 21050
+ 17 21039
+ 20561 21052
= 21053 20583
= 21052 1
+ 5 21033
+ 7381 21056
+ 17 21038
+ 7384 21058
= 21059 20590
+ 17 20597
+ 20564 25
= 21061 21062
spec 20186 20543 20187
spec 21063 2054 21064
refl 21057
law 21066
subst 21060 21056 20947 21065 21067
+ 17 20590
+ 7384 25
= 21069 21070
spec 20186 7381 20187
spec 21071 21033 21072
subst 21055 21057 20948 21068 21073
refl 21051
law 21075
subst 21054 21050 20948 21074 21076
+ 17 20583
+ 20561 25
= 21078 21079
spec 20186 7372 20187
spec 21080 21034 21081
subst 21049 21051 20949 21077 21082
refl 21045
law 21084
subst 21048 21044 20949 21083 21085
+ 17 20576
+ 7388 25
= 21087 21088
spec 20186 64 20187
spec 21089 21035 21090
subst 21043 21045 20950 21086 21091
+ 2054 21027
+ 5 21093
+ 7383 21030
+ 17 21095
= 21096 25
= 21095 1
+ 2054 21026
+ 64 21099
+ 7383 21029
+ 7388 21101
= 21102 20576
= 21101 1
+ 2054 20719
+ 7372 21105
+ 7383 20721
+ 20561 21107
= 21108 20583
= 21107 1
+ 2054 20543
+ 7381 21111
+ 7383 20564
+ 7384 21113
= 21114 20590
spec 20614 20543 20615
refl 21112
law 21117
subst 21115 21111 21033 21116 21118
+ 7383 20590
+ 7384 20612
= 21120 21121
+ 8183 8
+ 8183 1
+ 5 21124
= 21123 21125
all 21126
spec 34 2054 2818
spec 21127 7381 21128
spec 21122 20543 21129
subst 21110 21112 21034 21119 21130
refl 21106
law 21132
subst 21109 21105 21034 21131 21133
+ 7383 20583
+ 20561 20612
= 21135 21136
spec 21127 7372 21128
spec 21137 20719 21138
subst 21104 21106 21035 21134 21139
refl 21100
law 21141
subst 21103 21099 21035 21140 21142
+ 7383 20576
+ 7388 20612
= 21144 21145
spec 21127 64 21128
spec 21146 21026 21147
subst 21098 21100 21036 21143 21148
refl 21094
law 21150
subst 21097 21093 21036 21149 21151
+ 20952 1
+ 17 20612
= 21153 21154
spec 19851 2054 19852
spec 21155 21027 21156
subst 21032 21094 21037 21152 21157
subst 21032 21037 20950 21092 21158
* 51 20600
* 21019 20600
+ 21160 21161
* 51 20952
* 21022 20952
+ 21163 21164
= 21165 1
+ 20600 21161
+ 20952 21164
= 21168 21153
= 21164 1
+ 7372 20543
+ 20906 21171
+ 20561 20564
+ 20908 21173
= 21174 1
+ 7381 21171
+ 64 21176
+ 7384 21173
+ 7388 21178
= 21179 20576
+ 7384 20583
+ 20561 20590
= 21181 21182
+ 20651 1
+ 5 21184
= 20654 21185
all 21186
spec 34 7381 2818
spec 21187 7372 21188
spec 21183 20543 21189
refl 21177
law 21191
subst 21180 21176 21026 21190 21192
spec 20911 21171 20912
subst 21175 21177 21027 21193 21194
* 1181 20600
+ 20916 21196
* 5 20952
* 7432 20952
+ 21198 21199
= 21200 1
+ 20906 21196
+ 20908 21199
= 21203 20909
= 21199 1
* 1181 5
* 1181 2054
+ 21206 21207
* 7432 17
* 7432 7383
+ 21209 21210
= 21211 1
+ 7372 21207
+ 20561 21210
= 21214 20583
= 21210 1
* 127 2054
* 1 21217
* 142 7383
* 5 21219
= 21220 59
= 21219 1
* 462 127
* 1926 142
= 21224 7424
refl 21223
law 21226
subst 21225 462 2054 7427 21227
= 1 21224
* 142 370
= 8380 21230
spec 7452 17 7453
spec 21231 127 21232
subst 21229 21223 21217 21233 21227
subst 21222 21223 20773 21228 21234
subst 21222 20773 20542 20778 21235
refl 21218
law 21237
subst 21221 21217 20542 21236 21238
spec 7435 2054 7436
subst 21216 21218 20543 21239 21240
refl 21213
law 21242
subst 21215 21207 20543 21241 21243
+ 1 21210
= 21211 21245
= 21209 1
* 5 161
= 21248 59
refl 6415
law 21250
subst 21249 163 7362 13258 21251
spec 7435 5 7436
subst 21247 6415 7372 21252 21253
refl 21208
law 21255
subst 21246 21206 7372 21254 21256
subst 21212 21213 21171 21244 21257
* 7432 25
+ 21209 7433
= 21259 21260
* 2044 8
* 2044 5
* 2044 1
+ 21263 21264
= 21262 21265
all 21266
spec 74 1181 2818
spec 21267 5 21268
spec 21261 2054 21269
subst 21205 21208 21171 21258 21270
refl 21202
law 21272
subst 21204 21196 21171 21271 21273
+ 1 21199
= 21200 21275
refl 21197
law 21277
subst 21276 20916 20906 20921 21278
subst 21201 21202 21172 21274 21279
* 21022 1
+ 59 7433
= 21281 21282
spec 79 1181 20021
spec 21283 20600 21284
subst 21170 21197 21172 21280 21285
subst 21170 21172 21027 21195 21286
refl 21167
law 21288
subst 21169 21161 21027 21287 21289
+ 1 21164
= 21165 21291
= 21163 1
* 51 2054
+ 251 21294
* 51 7383
+ 4653 21296
= 21297 1
+ 5 21294
+ 17 21296
= 21300 25
spec 56 2054 2818
refl 21299
law 21303
subst 21301 21294 2054 21302 21304
+ 1 21296
= 21297 21306
spec 56 5 2818
refl 21295
law 21309
subst 21307 251 5 21308 21310
subst 21298 21299 20600 21305 21311
* 51 25
+ 4653 55
= 21313 21314
* 51 8
+ 251 55
= 21316 21317
all 21318
spec 74 51 2818
spec 21319 5 21320
spec 21315 2054 21321
subst 21293 21295 20600 21312 21322
refl 21162
law 21324
subst 21292 21160 20600 21323 21325
subst 21166 21167 21028 21290 21326
* 21023 1
+ 55 21281
= 21328 21329
spec 20107 21019 20108
spec 21330 20600 21331
subst 21025 21162 21028 21327 21332
subst 21025 21028 20950 21159 21333
* 21020 554
* 21023 1927
= 21336 21328
refl 21335
law 21338
subst 21337 554 20600 20928 21339
* 1 1927
= 20538 21341
= 770 1
+ 21019 51
+ 21022 51
= 21345 1
+ 51 1181
+ 1 21347
+ 5 328
+ 51 8
= 21349 21350
spec 34 1 2818
spec 33 51 21352
spec 21351 1181 21353
+ 1181 51
+ 1 21355
+ 7432 51
+ 5 21357
= 21358 8
+ 7432 1
+ 1 7432
= 21360 21361
spec 15 1181 2818
spec 21362 51 21363
refl 21356
law 21365
subst 21359 21355 21347 21364 21366
+ 21022 1
+ 5 21360
= 21368 21369
spec 22 1181 19893
spec 21370 51 21371
subst 21346 21356 21348 21367 21372
subst 21346 21348 21020 21354 21373
s 21019
= 1 21345
+ 21019 0
s 21377
+ 21022 0
s 21379
= 21380 208
add0 21019
law 21382
refl 21378
law 21384
subst 21381 21377 21019 21383 21385
addS 21019 0
law 21387
subst 21346 21378 21375 21386 21388
refl 21344
law 21390
subst 21376 21344 21375 21389 21391
= 770 208
= 672 1
* 14068 1
* 14112 5
= 21396 1
+ 55 370
+ 251 1832
= 21399 1
+ 1 370
+ 5 1832
= 21402 8
refl 21401
law 21404
subst 21403 370 1181 7441 21405
+ 1 1832
= 21399 21407
refl 21398
law 21409
subst 21408 55 1 15725 21410
subst 21400 21401 21019 21406 21411
* 14112 1
+ 55 1006
= 21413 21414
spec 20107 127 20108
spec 21415 1 21416
subst 21397 21398 21019 21412 21417
= 672 64
refl 417
law 21420
subst 21419 412 14068 20899 21421
subst 21394 21395 21019 21418 21422
refl 553
law 21424
subst 21393 417 21019 21423 21425
subst 21343 21375 21344 21392 21426
subst 21343 21344 21020 21374 21427
refl 555
law 21429
subst 21342 553 21020 21428 21430
subst 21018 21335 21021 21340 21431
subst 21018 21021 20950 21334 21432
refl 556
law 21434
subst 21017 555 20950 21433 21435
subst 20540 20951 20549 21016 21436
subst 20540 20549 560 20946 21437
gen 21438
gen 21439
gen 21440
gen 21441
mp 565 20537 21442
intro 21443
imp 532 19331
all 21445
imp 21446 89
all 21447
imp 21448 89
imp 219 21449
all 21450
spec 21450 1 2818
mp 107 21452 15927
intro 21453
imp 416 19331
all 21455
imp 21456 89
all 21457
imp 21458 89
imp 349 21459
imp 21450 21460
all 21461
imp 15649 543
all 21463
imp 21464 89
all 21465
imp 21466 89
imp 112 21467
ind 21450
s 9337
* 21470 1
* 271 0
s 21472
= 21471 21473
imp 21474 89
all 21475
imp 21476 89
imp 15649 21477
all 21478
spec 21465 0 2818
mp 21479 21480 15664
intro 21481
intro 21482
mp 21468 21469 21483
spec 18573 5 18574
mp 117 21485 18576
mp 349 21486 2818
mp 219 2818 21487
* 18067 17
s 21489
= 19341 21490
imp 21491 89
all 21492
imp 21493 89
imp 8565 21494
all 21495
imp 21496 89
all 21497
imp 21498 89
* 493 5
= 21500 19527
imp 21501 89
all 21502
imp 21503 89
imp 21504 89
all 21505
* 623 5
= 21507 19538
imp 21508 89
all 21509
imp 21510 89
imp 21511 89
all 21512
imp 21513 89
imp 1894 21514
imp 19474 21515
imp 18065 21516
imp 8622 21517
imp 9328 3998
imp 361 21519
all 21520
* 789 5
s 19563
= 21522 21523
imp 21524 89
all 21525
imp 21526 89
imp 21527 89
all 21528
imp 21529 89
imp 349 21530
imp 3442 21531
imp 21521 21532
imp 2474 21533
all 21534
imp 477 2143
imp 361 21536
all 21537
* 822 5
* 17361 1
s 21540
= 21539 21541
imp 21542 89
all 21543
imp 21544 89
imp 21545 89
all 21546
imp 21547 89
imp 349 21548
imp 488 21549
imp 21538 21550
imp 3110 21551
all 21552
all 21553
spec 509 127 2818
spec 21554 17 21555
spec 21535 17 21556
spec 21518 5 21557
mp 473 21558 2818
mp 484 21559 2818
spec 107 17 2818
mp 8466 21560 21561
mp 844 21562 2818
* 19668 17
s 21564
= 19696 21565
imp 21566 89
all 21567
imp 21568 89
imp 11514 21569
all 21570
imp 21571 89
all 21572
imp 21573 89
= 7 893
imp 21575 89
all 21576
imp 21577 89
* 18324 1
* 18355 17
s 21580
= 21579 21581
imp 21582 89
all 21583
imp 21584 89
imp 21578 21585
all 21586
imp 21587 89
all 21588
imp 21589 89
* 142 21565
+ 21591 17
* 19668 21592
s 21593
= 19696 21594
imp 21595 89
all 21596
imp 21597 89
imp 11514 21598
all 21599
* 17 19527
+ 21601 1
spec 21588 21602 2818
* 822 1
= 21604 5
imp 21605 89
all 21606
imp 21607 89
s 19771
* 19390 21609
* 127 21609
+ 21611 5
* 18067 21612
s 21613
= 1 21594
* 19668 1
s 21616
* 142 21617
+ 21618 1
* 19668 21619
s 21620
* 19670 21617
= 21621 21622
* 18355 1
s 21624
* 5 21625
+ 21626 1
* 18355 21627
s 21628
* 18355 5
s 21630
* 21631 21625
= 21629 21632
all 21633
spec 520 18067 2818
spec 21634 127 21635
spec 21623 5 21636
refl 21614
law 21638
subst 21615 21614 21610 21637 21639
imp 7844 89
* 19670 21565
= 19696 21642
imp 21643 89
all 21644
imp 21645 89
* 18355 285
s 21647
= 21604 21648
imp 21649 89
all 21650
imp 21651 89
* 21648 5
= 21604 21653
imp 21654 89
all 21655
imp 21656 89
imp 21652 21657
= 19620 17
imp 21659 89
all 21660
imp 21661 89
= 19620 69
imp 21663 89
all 21664
imp 21665 89
imp 21662 21666
all 21667
* 208 621
s 21669
spec 381 21670 2818
spec 21668 19390 21671
spec 21658 21609 21672
= 21579 21648
imp 21674 89
all 21675
imp 21676 89
imp 5922 21677
spec 21678 1 2818
spec 225 1 2818
spec 224 142 21680
spec 246 142 8566
mp 11514 21682 2818
mp 11757 21681 21683
mp 21641 21684 2818
mp 1935 21679 21685
mp 19700 21673 21686
mp 21646 2818 21687
intro 21688
* 18355 127
s 21690
* 21648 21691
= 21579 21692
imp 21693 89
all 21694
imp 21695 89
subst 1057 1 142 2818 5579
* 893 794
s 21698
* 21699 1
= 21700 5
imp 21701 89
all 21702
imp 21703 89
* 21609 19390
= 1 21642
* 19670 1
* 1 19670
= 21707 21708
spec 66 19390 2818
spec 21709 21609 21710
refl 21610
law 21712
subst 21706 21610 21705 21711 21713
* 17331 1
= 21715 21565
imp 21716 89
all 21717
imp 21718 89
= 21700 21691
imp 21720 89
all 21721
imp 21722 89
* 21691 5
= 21700 21724
imp 21725 89
all 21726
imp 21727 89
imp 21723 21728
* 1386 827
s 21730
* 21731 1
= 21732 17
imp 21733 89
all 21734
imp 21735 89
= 21732 69
imp 21737 89
all 21738
imp 21739 89
imp 21736 21740
all 21741
spec 381 17302 2818
spec 21742 21609 21743
spec 21729 19390 21744
* 17302 17
= 21746 21609
spec 21717 17 2818
mp 21747 21748 2818
intro 21749
mp 21719 21745 21750
subst 21704 21705 21610 21714 21751
subst 21696 142 1 21697 21752
mp 21646 2818 21753
intro 21754
mp 21641 21689 21755
intro 21756
dne 21757
subst 21608 21610 21614 21640 21758
intro 21759
gen 21760
mp 21600 21603 21761
intro 21762
mp 21590 2818 21763
intro 21764
gen 21765
mp 21503 2818 21766
intro 21767
dne 21768
mp 21574 2818 21769
intro 21770
gen 21771
mp 21506 21563 21772
intro 21773
dne 21774
mp 21499 2818 21775
intro 21776
gen 21777
mp 21448 21488 21778
intro 21779
dne 21780
intro 21781
intro 21782
gen 21783
mp 21462 21484 21784
mp 21451 21454 21785
intro 21786
intro 21787
gen 21788
gen 21789
mp 552 21444 21790
intro 21791
s 163
* 17 21793
+ 21794 5
* 127 21795
s 21796
= 21797 1
* 17 17
* 5 21799
* 1 21800
+ 1469 7388
+ 21801 21802
+ 51 21803
s 462
* 21805 21793
= 1 21806
= 21806 1
+ 51 7388
+ 51 1469
* 21809 21810
+ 51 2054
+ 51 7362
* 21812 21813
= 21814 1
+ 21801 7388
+ 21810 21816
* 5 20542
+ 21818 2054
+ 21813 21819
= 21820 1
+ 1469 21816
+ 51 21822
+ 7362 21819
+ 51 21824
= 21825 328
+ 21818 1
+ 7362 21827
+ 7362 1
+ 21818 21829
= 21828 21830
+ 2049 8
+ 2049 1
+ 5 21833
= 21832 21834
all 21835
spec 34 1469 2818
spec 21836 21801 21837
spec 21831 7388 21838
refl 21823
law 21840
subst 21826 21822 21803 21839 21841
+ 21813 1
+ 51 21829
= 21843 21844
+ 20103 1
= 21846 21350
all 21847
spec 23 51 2818
spec 21848 1469 21849
spec 21845 21816 21850
subst 21821 21823 21804 21842 21851
* 51 21810
* 7388 21810
+ 21853 21854
* 51 21813
* 2054 21813
+ 21856 21857
= 21858 1
+ 21810 21854
+ 21813 21857
= 21861 21843
= 21857 1
+ 7388 21801
+ 2054 1
+ 1 2054
= 21865 21866
spec 15 7388 2818
spec 21867 21801 21868
* 7388 1469
+ 20836 21870
* 2054 51
* 2054 7362
+ 21872 21873
= 21874 1
+ 7388 21870
+ 2054 21873
= 21877 21865
= 21873 1
* 1 21799
* 5 21880
* 5 20541
* 17 21882
= 21883 1
* 64 21799
spec 7391 21799 7393
* 59 21799
* 69 20541
* 1 20541
= 21888 21889
refl 21887
law 21891
subst 21890 59 64 7401 21892
= 1 21888
spec 84 21799 7411
subst 21894 21887 21881 21895 21892
subst 21884 21887 21885 21893 21896
subst 21884 21885 21801 21886 21897
* 17 1469
* 5 21899
* 127 7362
* 17 21901
= 21902 70
= 21901 1
* 1469 17
spec 8408 17 8409
* 70 17
* 163 127
= 21908 1181
refl 21907
law 21910
subst 21909 70 1469 8036 21911
= 1 21908
spec 7408 17 8420
subst 21913 21907 21899 21914 21911
subst 21904 21907 21905 21912 21915
subst 21904 21905 21880 21906 21916
refl 21900
law 21918
subst 21903 21899 21880 21917 21919
spec 10260 1469 10261
subst 21879 21900 21881 21920 21921
subst 21879 21881 21801 21898 21922
refl 21876
law 21924
subst 21878 21870 21801 21923 21925
+ 1 21873
= 21874 21927
spec 53 7388 2818
refl 21871
law 21930
subst 21928 20836 7388 21929 21931
subst 21875 21876 21864 21926 21932
* 2054 328
+ 21872 8399
= 21934 21935
* 7383 8
+ 8400 8431
= 21937 21938
all 21939
spec 74 7388 2818
spec 21940 51 21941
spec 21936 1469 21942
subst 21863 21871 21864 21933 21943
subst 21863 21864 21816 21869 21944
refl 21860
law 21946
subst 21862 21854 21816 21945 21947
+ 1 21857
= 21858 21949
= 21856 1
* 51 51
* 51 1469
+ 21952 21953
* 51 7362
+ 21952 21955
= 21956 1
+ 51 21953
+ 51 21955
= 21959 328
spec 56 1469 2818
refl 21958
law 21962
subst 21960 21953 1469 21961 21963
+ 1 21955
= 21956 21965
spec 56 51 2818
refl 21954
law 21968
subst 21966 21952 51 21967 21969
subst 21957 21958 21810 21964 21970
* 51 328
+ 21952 55
= 21972 21973
spec 21319 51 21320
spec 21974 1469 21975
subst 21951 21954 21810 21971 21976
refl 21855
law 21978
subst 21950 21853 21810 21977 21979
subst 21859 21860 21817 21948 21980
* 21812 1
+ 55 8399
= 21982 21983
spec 20107 7388 20108
spec 21984 21810 21985
subst 21815 21855 21817 21981 21986
subst 21815 21817 21804 21852 21987
* 21809 511
* 21812 21793
= 21990 21982
= 21793 1
+ 1469 51
+ 1 7362
= 21829 21994
spec 15 1469 2818
spec 21995 51 21996
s 1469
+ 7362 51
= 1 21999
= 21999 1
+ 1469 0
s 22002
+ 7362 0
s 22004
= 22005 208
add0 1469
law 22007
refl 22003
law 22009
subst 22006 22002 1469 22008 22010
addS 1469 0
law 22012
subst 22001 22003 21998 22011 22013
refl 21993
law 22015
subst 22000 21993 21998 22014 22016
= 21793 208
refl 511
law 22019
subst 22018 70 1469 8036 22020
subst 21992 21998 21993 22017 22021
subst 21992 21993 21810 21997 22022
refl 21989
law 22024
subst 21991 511 21810 22023 22025
* 1 21793
= 21806 22027
= 21805 1
+ 7388 51
spec 21867 51 21868
s 7388
+ 2054 51
= 1 22033
= 22033 1
+ 7388 0
s 22036
+ 2054 0
s 22038
= 22039 208
add0 7388
law 22041
refl 22037
law 22043
subst 22040 22036 7388 22042 22044
addS 7388 0
law 22046
subst 22035 22037 22032 22045 22047
refl 22030
law 22049
subst 22034 22030 22032 22048 22050
= 21805 208
refl 516
law 22053
subst 22052 69 7388 7917 22054
subst 22029 22032 22030 22051 22055
subst 22029 22030 21809 22031 22056
refl 517
law 22058
subst 22028 516 21809 22057 22059
subst 21808 21989 21811 22026 22060
subst 21808 21811 21804 21988 22061
subst 21807 517 21804 22062 22059
+ 21803 51
+ 7362 2054
+ 21818 22065
+ 22066 51
= 22067 1
+ 51 21802
+ 21801 22069
+ 21818 328
+ 51 21827
= 22071 22072
* 17 20563
+ 22074 8
+ 22074 1
+ 5 22076
= 22075 22077
all 22078
spec 34 21801 2818
spec 22079 51 22080
spec 22073 21802 22081
+ 21802 51
+ 21801 22083
+ 22065 51
+ 21818 22085
= 22086 21827
= 22085 1
+ 1469 21809
+ 7362 328
= 22090 21844
spec 21836 51 21837
spec 22091 7388 22092
+ 1469 22030
+ 7362 22033
= 22095 21829
refl 22094
law 22097
subst 22096 22030 21809 22031 22098
+ 22065 1
+ 7362 21865
= 22100 22101
+ 2049 5
+ 22103 1
= 22104 21832
all 22105
spec 23 1469 2818
spec 22106 7388 22107
spec 22102 51 22108
subst 22088 22094 22089 22099 22109
subst 22088 22089 22069 22093 22110
refl 22084
law 22112
subst 22087 22083 22069 22111 22113
+ 22066 1
+ 21818 22100
= 22115 22116
+ 22074 5
+ 22118 1
= 22119 22075
all 22120
spec 23 21801 2818
spec 22121 21802 22122
spec 22117 51 22123
subst 22068 22084 22070 22114 22124
subst 22068 22070 21804 22082 22125
s 21803
= 1 22067
+ 21803 0
s 22129
+ 22066 0
s 22131
= 22132 208
add0 21803
law 22134
refl 22130
law 22136
subst 22133 22129 21803 22135 22137
addS 21803 0
law 22139
subst 22068 22130 22127 22138 22140
refl 22064
law 22142
subst 22128 22064 22127 22141 22143
= 21797 208
= 21796 1
* 1 7388
+ 22147 5
+ 1 22148
* 17 22149
+ 7378 17
+ 5 22151
* 127 22152
= 22153 1
* 17 22148
+ 70 22155
* 127 22151
+ 163 22157
= 22158 1
+ 1469 22155
+ 7362 22157
= 22161 21829
= 22157 1
* 17 22147
+ 22164 69
* 127 7378
+ 22166 462
= 22167 1
+ 21801 69
+ 21818 462
= 22170 21827
refl 22169
law 22172
subst 22171 69 7388 7917 22173
+ 1 462
= 22167 22175
= 22166 1
* 17 7388
* 1 22178
* 5 21217
= 22180 59
= 21217 1
* 7388 17
spec 10260 17 10261
* 69 17
= 21223 1181
refl 22185
law 22187
subst 22186 69 7388 7917 22188
= 1 21223
spec 10270 17 10271
subst 22190 22185 22178 22191 22188
subst 22182 22185 22183 22189 22192
subst 22182 22183 21800 22184 22193
refl 22179
law 22195
subst 22181 22178 21800 22194 22196
* 1469 7388
spec 8408 7388 8409
* 70 7388
* 163 2054
= 22201 7381
refl 22200
law 22203
subst 22202 70 1469 8036 22204
= 1 22201
spec 7408 7388 8420
subst 22206 22200 22164 22207 22204
subst 22177 22200 22198 22205 22208
subst 22177 22198 22179 22199 22209
subst 22177 22179 21801 22197 22210
refl 22165
law 22212
subst 22176 22164 21801 22211 22213
subst 22168 22169 21816 22174 22214
+ 7378 1
* 127 22216
+ 22166 370
= 22217 22218
spec 20751 22147 20752
spec 22219 5 22220
subst 22163 22165 21816 22215 22221
refl 22160
law 22223
subst 22162 22155 21816 22222 22224
+ 1 22157
= 22158 22226
refl 22156
law 22228
subst 22227 70 1469 8036 22229
subst 22159 22160 21822 22225 22230
spec 20751 1 20752
spec 19958 22148 22232
subst 22154 22156 21822 22231 22233
subst 22154 21822 21803 21839 22234
= 21796 370
= 21795 1
+ 22148 1
+ 22151 5
= 22239 1
+ 22147 13
+ 7378 8
+ 5 22216
= 22242 22243
* 17 7383
+ 22245 8
+ 22245 1
+ 5 22247
= 22246 22248
all 22249
spec 34 22147 2818
spec 22250 1 22251
spec 22244 5 22252
+ 22147 8
+ 7378 18
= 22255 22216
refl 22254
law 22257
subst 22256 8 13 10976 22258
+ 22151 1
+ 7378 25
= 22260 22261
+ 22245 5
+ 22263 1
= 22264 22246
all 22265
spec 23 22147 2818
spec 22266 5 22267
spec 22262 1 22268
subst 22240 22254 22241 22259 22269
subst 22240 22241 22149 22253 22270
= 21795 13
= 21794 1
* 5 21810
* 17 21813
= 22275 1
+ 5 22147
spec 9055 22147 9056
* 5 1469
+ 19943 22279
* 17 7362
+ 7949 22281
= 22282 1
+ 5 22279
+ 17 22281
= 22285 25
= 22281 1
* 64 17
spec 7391 17 7393
* 59 17
* 69 127
= 22291 1181
refl 22290
law 22293
subst 22292 59 64 7401 22294
= 1 22291
spec 84 17 7411
subst 22296 22290 22279 22297 22294
subst 22287 22290 22288 22295 22298
subst 22287 22288 22147 22289 22299
refl 22284
law 22301
subst 22286 22279 22147 22300 22302
+ 1 22281
= 22282 22304
refl 22280
law 22306
subst 22305 19943 5 13803 22307
subst 22283 22284 22277 22303 22308
spec 19974 1469 19975
subst 22276 22280 22277 22309 22310
subst 22276 22277 22148 22278 22311
= 21794 70
refl 512
law 22314
subst 22313 511 21810 22023 22315
subst 22273 22274 22148 22312 22316
refl 513
law 22318
subst 22272 512 22148 22317 22319
subst 22237 22238 22149 22271 22320
refl 514
law 22322
subst 22236 513 22149 22321 22323
subst 22146 22150 21803 22235 22324
refl 515
law 22326
subst 22145 514 21803 22325 22327
subst 21798 22127 22064 22144 22328
subst 21798 22064 21804 22126 22329
subst 21798 21804 517 22063 22330
gen 22331
gen 22332
gen 22333
mp 521 21792 22334
intro 22335
* 16686 5
* 17302 1
s 22338
= 22337 22339
imp 22340 89
all 22341
imp 22342 89
imp 22343 89
all 22344
imp 22345 89
= 58 285
imp 22347 89
all 22348
spec 18064 208 2818
spec 356 1 2818
mp 356 22350 22351
spec 8573 127 8586
+ 208 5
= 22354 17
spec 530 5 2818
+ 6 17
= 22357 1
+ 51 13
+ 183 5
= 1 22360
= 22360 1
+ 14066 5
= 22363 1
+ 51 18
= 22365 328
refl 21350
law 22367
subst 22366 8 13 10976 22368
+ 14066 1
+ 51 25
= 22370 22371
spec 21848 5 21849
spec 22372 1 22373
subst 22364 21350 22359 22369 22374
= 22360 13
= 183 1
spec 9055 51 9056
= 1 14086
= 14086 1
= 14091 208
refl 15826
law 22382
subst 22381 10045 5 10047 22383
addS 5 0
law 22385
subst 22380 15826 6 22384 22386
refl 15822
law 22388
subst 22379 15822 6 22387 22389
subst 22377 15822 20103 22378 22390
refl 7
law 22392
subst 22376 6 20103 22391 22393
subst 22362 21846 22359 22375 22394
subst 22361 7 22359 22395 22393
+ 328 5
spec 21848 1 21849
spec 21847 5 22398
= 22357 42
refl 22354
law 22401
subst 22400 208 328 15844 22402
subst 22358 22397 22359 22399 22403
subst 22358 22359 7 22396 22404
subst 22358 7 17 2818 22405
mp 22355 22356 22406
intro 22407
mp 532 22353 22408
mp 3276 22409 2818
mp 1894 22352 22410
* 18206 5
s 21715
= 22412 22413
imp 22414 89
all 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
* 16686 1
* 16685 16685
* 16685 22422
s 22423
= 22421 22424
imp 22425 89
all 22426
= 328 16685
imp 22428 89
all 22429
imp 22430 89
spec 460 489 2818
= 328 672
imp 22433 89
all 22434
imp 22435 89
imp 361 22436
imp 9268 22437
spec 368 183 2818
spec 22438 285 22439
mp 9264 22440 19505
mp 2474 22441 2818
mp 22431 22432 22442
* 667 794
s 22444
* 22445 5
s 21700
= 22446 22447
imp 22448 89
all 22449
imp 22450 89
imp 22451 89
all 22452
imp 22453 89
* 322 17
* 322 18205
* 22455 22456
+ 22457 5
* 18206 22458
= 22459 22413
imp 22460 89
all 22461
imp 22462 89
* 412 16685
* 9364 22464
+ 22465 1
spec 22452 22466 2818
* 16686 22466
* 17302 22465
s 22469
= 22468 22470
spec 22461 22465 2818
= 22459 1
* 16686 22465
+ 22474 22421
* 18206 22457
+ 22476 22412
= 22477 1
+ 22474 22424
* 18205 18205
* 18205 22480
s 22481
+ 22476 22482
= 22483 1
* 622 22465
s 22485
+ 22474 22486
* 17240 22457
s 22488
+ 22476 22489
= 22490 1
+ 16686 622
* 22492 22465
s 22493
+ 18206 17240
* 22495 22457
s 22496
* 1 22457
s 22498
= 22497 22499
= 1 17331
= 17331 1
+ 412 183
* 22503 621
s 22504
+ 322 412
* 22506 628
s 22507
= 22508 1
+ 16685 622
s 22510
= 1 22495
+ 18206 1
+ 18205 1
s 22514
= 22513 22515
spec 11 16685 2818
spec 22516 622 22517
refl 22492
law 22519
subst 22512 22492 22511 22518 22520
= 22508 208
* 22506 1
+ 675 417
= 22523 22524
+ 667 5
* 22526 1
+ 18791 59
= 22527 22528
all 22529
spec 80 412 2818
spec 22530 183 22531
spec 22525 621 22532
refl 22505
law 22534
subst 22522 22504 22510 22533 22535
subst 22509 22511 22492 22521 22536
s 5433
= 17331 22538
+ 412 17
s 22540
= 1 22506
addS 412 17
law 22543
refl 22503
law 22545
subst 22542 22503 22541 22544 22546
= 667 208
+ 322 127
= 1 22549
refl 22540
law 22551
subst 22550 22540 142 2818 22552
refl 322
law 22554
subst 22548 142 22540 22553 22555
subst 20114 22541 22503 22547 22556
refl 17302
law 22558
subst 22539 322 22503 22557 22559
subst 22502 22505 22492 22537 22560
subst 22501 17302 22492 22561 22559
refl 22494
law 22563
subst 22500 22492 17302 22562 22564
+ 22474 22485
s 22566
+ 22476 22488
s 22568
= 22569 208
= 1 22496
* 22495 1
* 18206 1
* 17240 1
+ 22573 22574
= 22572 22575
+ 22445 5
* 22577 1
* 22445 1
+ 22579 59
= 22578 22580
all 22581
spec 80 16686 2818
spec 22582 622 22583
spec 22576 22465 22584
refl 22493
law 22586
subst 22571 22493 22566 22585 22587
refl 22567
law 22589
subst 22570 22566 22493 22588 22590
addS 22474 22485
law 22592
subst 22491 22567 22494 22591 22593
subst 22491 22494 22470 22565 22594
+ 22476 208
= 22483 22596
= 1 22488
= 22488 1
* 183 9364
* 621 22464
* 22600 22601
* 628 22456
* 1 22603
= 22604 22481
* 412 22455
= 1 22606
= 22606 1
* 412 9349
* 412 17
* 322 22610
= 22611 675
refl 22609
law 22613
subst 22612 9349 621 2818 22614
+ 7378 7362
+ 7388 22616
+ 5 22617
= 1 22611
= 22611 1
+ 5 7388
* 14068 22621
* 14112 20544
= 22623 1
+ 22621 22616
+ 20544 1
+ 17 21865
= 22626 22627
spec 19851 7388 19852
spec 22628 22616 22629
* 51 22621
* 127 22621
+ 22631 22632
* 51 20544
* 142 20544
+ 22634 22635
= 22636 1
+ 22621 22632
+ 20544 22635
= 22639 22626
= 22635 1
+ 7362 7378
+ 1 2049
= 21833 22643
spec 15 7362 2818
spec 22644 7378 22645
* 127 7388
+ 163 22647
* 142 2054
+ 161 22649
= 22650 1
+ 7362 22647
+ 2049 22649
= 22653 21833
= 22649 1
* 5 462
* 17 1926
= 22657 70
refl 22656
law 22659
subst 22658 462 2054 7427 22660
* 7362 17
spec 7465 17 7466
* 163 17
* 161 127
= 22665 1181
refl 22664
law 22667
subst 22666 163 7362 13258 22668
= 1 22665
spec 13264 17 13265
subst 22670 22664 22647 22671 22668
subst 22655 22664 22662 22669 22672
subst 22655 22662 22656 22663 22673
subst 22655 22656 7378 22661 22674
refl 22652
law 22676
subst 22654 22647 7378 22675 22677
+ 1 22649
= 22650 22679
refl 22648
law 22681
subst 22680 163 7362 13258 22682
subst 22651 22652 22642 22678 22683
* 142 25
+ 161 1006
= 22685 22686
* 285 8
+ 1800 1373
= 22688 22689
all 22690
spec 74 127 2818
spec 22691 5 22692
spec 22687 7388 22693
subst 22641 22648 22642 22684 22694
subst 22641 22642 22616 22646 22695
refl 22638
law 22697
subst 22640 22632 22616 22696 22698
+ 1 22635
= 22636 22700
= 22634 1
* 51 7388
+ 251 22703
+ 4653 21294
= 22705 1
+ 5 22703
+ 17 21294
= 22708 25
spec 56 7388 2818
refl 22707
law 22711
subst 22709 22703 7388 22710 22712
+ 1 21294
= 22705 22714
refl 22704
law 22716
subst 22715 251 5 21308 22717
subst 22706 22707 22621 22713 22718
spec 21315 7388 21321
subst 22702 22704 22621 22719 22720
refl 22633
law 22722
subst 22701 22631 22621 22721 22723
subst 22637 22638 22625 22699 22724
spec 21415 22621 21416
subst 22624 22633 22625 22725 22726
subst 22624 22625 22618 22630 22727
* 14068 9349
* 14112 22610
= 22730 21413
= 22610 1
* 14066 5
* 14068 17
= 22734 1
+ 251 69
+ 4653 462
= 22737 1
+ 5 69
+ 17 462
= 22740 25
refl 22739
law 22742
subst 22741 69 7388 7917 22743
= 22737 22175
refl 22736
law 22746
subst 22745 251 5 21308 22747
subst 22738 22739 22621 22744 22748
= 21395 21398
spec 20107 17 20108
spec 22750 5 22751
subst 22735 22736 22621 22749 22752
= 22610 1469
refl 9349
law 22755
subst 22754 183 14066 14103 22756
subst 22732 22733 22621 22753 22757
refl 22729
law 22759
subst 22731 9349 22621 22758 22760
* 1 22610
= 22611 22762
subst 22763 412 14068 20899 22614
subst 22620 22729 22622 22761 22764
subst 22620 22622 22618 22728 22765
subst 22619 22609 22618 22766 22614
+ 5 7362
* 14066 22768
+ 17 2049
* 14068 22770
= 22771 1
+ 7388 7378
+ 22768 22773
+ 2054 22245
+ 22770 22775
= 22776 1
+ 7362 22773
+ 5 22778
+ 2049 22775
+ 17 22780
= 22781 25
= 22780 1
+ 7388 22642
+ 2049 22245
+ 2054 22785
= 22786 21865
refl 22784
law 22788
subst 22787 22642 22616 22646 22789
+ 2049 21865
+ 2054 21833
= 22791 22792
+ 901 8
+ 901 1
+ 5 22795
= 22794 22796
all 22797
spec 34 7362 2818
spec 22798 7388 22799
spec 22793 7378 22800
subst 22783 22784 22617 22790 22801
refl 22779
law 22803
subst 22782 22778 22617 22802 22804
+ 22770 1
+ 17 21833
= 22806 22807
spec 19851 7362 19852
spec 22808 22773 22809
subst 22777 22779 22618 22805 22810
* 51 22768
* 17 22768
+ 22812 22813
* 51 22770
* 127 22770
+ 22815 22816
= 22817 1
+ 22768 22813
+ 22770 22816
= 22820 22806
= 22816 1
+ 69 22281
* 127 2049
+ 462 22824
= 22825 1
+ 7388 22281
+ 2054 22824
= 22828 21865
= 22824 1
* 7388 127
spec 10260 127 10261
* 462 142
= 22833 7424
refl 22291
law 22835
subst 22834 69 7388 7917 22836
= 1 22833
spec 10270 127 10271
subst 22838 22291 22281 22839 22836
subst 22830 22291 22831 22837 22840
subst 22830 22831 7378 22832 22841
refl 22827
law 22843
subst 22829 22281 7378 22842 22844
+ 1 22824
= 22825 22846
refl 22823
law 22848
subst 22847 69 7388 7917 22849
subst 22826 22827 22773 22845 22850
* 127 25
+ 462 370
= 22852 22853
spec 20751 5 20752
spec 22854 7362 22855
subst 22822 22823 22773 22851 22856
refl 22819
law 22858
subst 22821 22813 22773 22857 22859
+ 1 22816
= 22817 22861
= 22815 1
+ 251 21955
* 51 2049
+ 4653 22865
= 22866 1
+ 5 21955
+ 17 22865
= 22869 25
spec 56 7362 2818
refl 22868
law 22872
subst 22870 21955 7362 22871 22873
+ 1 22865
= 22866 22875
refl 22864
law 22877
subst 22876 251 5 21308 22878
subst 22867 22868 22768 22874 22879
spec 21315 7362 21321
subst 22863 22864 22768 22880 22881
refl 22814
law 22883
subst 22862 22812 22768 22882 22884
subst 22818 22819 22774 22860 22885
spec 22750 22768 22751
subst 22772 22814 22774 22886 22887
subst 22772 22774 22618 22811 22888
* 14066 9364
* 14068 22455
= 22891 21395
= 22455 1
* 14068 5
* 14112 17
= 22895 1
+ 251 163
+ 4653 161
= 22898 1
+ 5 163
+ 17 161
= 22901 25
refl 22900
law 22903
subst 22902 163 7362 13258 22904
+ 1 161
= 22898 22906
refl 22897
law 22908
subst 22907 251 5 21308 22909
subst 22899 22900 22768 22905 22910
spec 21415 5 21416
subst 22896 22897 22768 22911 22912
= 22455 1469
refl 9364
law 22915
subst 22914 412 14068 20899 22916
subst 22893 22894 22768 22913 22917
refl 22890
law 22919
subst 22892 9364 22768 22918 22920
* 1 22455
= 22606 22922
refl 22600
law 22924
subst 22923 183 14066 14103 22925
subst 22608 22890 22769 22921 22926
subst 22608 22769 22618 22889 22927
subst 22608 22618 22609 22767 22928
subst 22608 22609 16685 22615 22929
subst 22607 22600 16685 22930 22925
* 18205 1
= 22932 22481
= 1 22603
= 22603 1
* 621 412
* 22936 16685
* 628 322
* 22938 18205
* 1 18205
= 22939 22940
spec 5434 412 5435
refl 22937
law 22943
subst 22941 22936 16685 22942 22944
= 1 22939
* 22938 1
* 628 675
= 22947 22948
spec 10163 412 10164
spec 22949 16685 22950
subst 22946 22937 22601 22951 22944
subst 22935 22937 22422 22945 22952
refl 22601
law 22954
subst 22934 22601 22422 22953 22955
refl 22423
law 22957
subst 22933 22422 22601 22956 22958
subst 22605 16685 22600 22931 22959
* 22455 1
* 17240 22961
* 22606 2198
= 22962 22963
* 17286 59
* 672 2759
= 22965 22966
all 22967
* 14726 59
* 967 70
= 22969 22970
all 22971
all 22972
spec 468 183 2818
spec 22973 621 22974
spec 22968 9364 22975
spec 22964 22464 22976
subst 22599 22602 22423 22960 22977
refl 22485
law 22979
subst 22598 22485 22423 22978 22980
refl 22479
law 22982
subst 22597 22423 22485 22981 22983
subst 22484 22487 22470 22595 22984
+ 22476 1
= 22477 22986
refl 22475
law 22988
subst 22987 22421 22424 2818 22989
subst 22478 22479 22470 22985 22990
+ 22457 1
* 18206 22992
+ 22476 22573
= 22993 22994
* 22445 8
+ 22446 22579
= 22996 22997
all 22998
spec 74 16686 2818
spec 22999 22465 23000
spec 22995 1 23001
subst 22473 22475 22470 22991 23002
mp 22471 22472 23003
intro 23004
mp 22463 22467 23005
intro 23006
mp 22454 2818 23007
intro 23008
gen 23009
mp 22427 22443 23010
intro 23011
dne 23012
mp 22420 2818 23013
intro 23014
gen 23015
mp 22349 22411 23016
intro 23017
dne 23018
mp 22346 2818 23019
intro 23020
gen 23021
mp 348 2818 23022
intro 23023
dne 23024
intro 23025
intro 23026
intro 23027
intro 23028
gen 23029
gen 23030
gen 23031
gen 23032
mp 510 22336 23033
intro 23034
* 1926 69
= 23036 1
* 127 83
* 127 69
* 142 23039
= 23040 1
* 127 7390
* 161 163
= 1 23043
spec 13264 70 13265
refl 464
law 23046
subst 23044 464 23042 23045 23047
= 23040 1006
= 23039 1
* 17 163
= 1 23051
= 23051 1
= 23051 70
refl 7390
law 23055
subst 23054 70 1469 8036 23056
subst 23053 22279 22147 22300 23057
subst 23052 7390 22147 23058 23056
* 17 64
= 22647 1
= 22656 59
refl 2294
law 23063
subst 23062 69 7388 7917 23064
* 1469 5
spec 8408 5 8409
* 70 5
= 22664 1469
refl 23068
law 23070
subst 23069 70 1469 8036 23071
= 1 22664
spec 7408 5 8420
subst 23073 23068 23060 23074 23071
subst 23061 23068 23066 23072 23075
subst 23061 23066 2294 23067 23076
subst 23061 2294 22147 23065 23077
= 23039 370
refl 83
law 23080
subst 23079 59 64 7401 23081
subst 23050 23060 22147 23078 23082
subst 23050 22147 7390 23059 23083
refl 23038
law 23085
subst 23049 83 7390 23084 23086
subst 23041 23042 464 23048 23087
spec 21231 59 21232
subst 23037 23038 464 23088 23089
gen 23090
gen 23091
gen 23092
gen 23093
mp 469 23035 23094
intro 23095
* 17 21799
s 23097
= 9352 23098
imp 23099 89
all 23100
imp 23101 89
s 59
* 6 23103
= 23104 455
spec 23100 23103 2818
s 64
* 208 23107
* 1 1
* 1 23109
s 23110
= 23108 23111
* 6 5
s 23113
* 16920 23114
= 23115 1
+ 23109 23110
+ 23109 23117
+ 23109 23118
+ 1 23119
+ 1 23120
+ 1 23121
+ 51 23122
+ 51 23123
* 208 208
* 208 23125
s 23126
* 6 6
* 6 23128
s 23129
= 1 23130
= 23130 1
+ 23123 51
+ 453 454
+ 453 23134
+ 453 23135
+ 5 23136
+ 5 23137
+ 5 23138
+ 51 23139
+ 23140 51
= 23141 1
+ 23122 51
+ 51 23143
+ 23139 51
+ 51 23145
= 23146 328
= 23145 1
+ 51 23121
+ 1 23149
spec 21351 23121 21353
+ 23121 51
+ 1 23152
+ 23138 51
+ 5 23154
= 23155 8
= 23154 1
+ 51 23120
+ 1 23158
spec 21351 23120 21353
+ 23120 51
+ 1 23161
+ 23137 51
+ 5 23163
= 23164 8
= 23163 1
+ 51 23119
+ 1 23167
spec 21351 23119 21353
+ 23119 51
+ 1 23170
+ 23136 51
+ 5 23172
= 23173 8
= 23172 1
+ 51 23118
+ 23109 23176
+ 453 328
+ 453 1
+ 51 23179
= 23178 23180
+ 21799 8
+ 21799 1
+ 5 23183
= 23182 23184
all 23185
spec 34 23109 2818
spec 23186 51 23187
spec 23181 23118 23188
+ 23118 51
+ 23109 23190
+ 23135 51
+ 453 23192
= 23193 23179
= 23192 1
+ 51 23117
+ 23109 23196
spec 23181 23117 23188
+ 23117 51
+ 23109 23199
+ 23134 51
+ 453 23201
= 23202 23179
= 23201 1
+ 51 23110
+ 23109 23205
spec 23181 23110 23188
+ 23110 51
+ 23109 23208
+ 454 51
+ 453 23210
= 23211 23179
+ 454 1
+ 1 454
= 23213 23214
spec 15 23110 2818
spec 23215 51 23216
refl 23209
law 23218
subst 23212 23208 23205 23217 23219
+ 23134 1
+ 453 23213
= 23221 23222
+ 21799 5
+ 23224 1
= 23225 23182
all 23226
spec 23 23109 2818
spec 23227 23110 23228
spec 23223 51 23229
subst 23204 23209 23206 23220 23230
subst 23204 23206 23196 23207 23231
refl 23200
law 23233
subst 23203 23199 23196 23232 23234
+ 23135 1
+ 453 23221
= 23236 23237
spec 23227 23117 23228
spec 23238 51 23239
subst 23195 23200 23197 23235 23240
subst 23195 23197 23176 23198 23241
refl 23191
law 23243
subst 23194 23190 23176 23242 23244
+ 23136 1
+ 453 23236
= 23246 23247
spec 23227 23118 23228
spec 23248 51 23249
subst 23175 23191 23177 23245 23250
subst 23175 23177 23167 23189 23251
refl 23171
law 23253
subst 23174 23170 23167 23252 23254
+ 23137 1
+ 5 23246
= 23256 23257
spec 22 23119 19893
spec 23258 51 23259
subst 23166 23171 23168 23255 23260
subst 23166 23168 23158 23169 23261
refl 23162
law 23263
subst 23165 23161 23158 23262 23264
+ 23138 1
+ 5 23256
= 23266 23267
spec 22 23120 19893
spec 23268 51 23269
subst 23157 23162 23159 23265 23270
subst 23157 23159 23149 23160 23271
refl 23153
law 23273
subst 23156 23152 23149 23272 23274
+ 23139 1
+ 5 23266
= 23276 23277
spec 22 23121 19893
spec 23278 51 23279
subst 23148 23153 23150 23275 23280
subst 23148 23150 23123 23151 23281
refl 23144
law 23283
subst 23147 23143 23123 23282 23284
+ 23140 1
+ 51 23276
= 23286 23287
spec 21848 23122 21849
spec 23288 51 23289
subst 23142 23144 23124 23285 23290
s 23123
= 1 23141
+ 23123 0
s 23294
+ 23140 0
s 23296
= 23297 208
add0 23123
law 23299
refl 23295
law 23301
subst 23298 23294 23123 23300 23302
addS 23123 0
law 23304
subst 23142 23295 23292 23303 23305
refl 23133
law 23307
subst 23293 23133 23292 23306 23308
= 23130 208
= 23129 1
+ 1 23109
+ 1 23312
+ 51 23313
* 328 23314
+ 5 453
+ 5 23316
+ 51 23317
* 20103 23318
= 23319 1
+ 1 23118
+ 23314 23321
+ 5 23135
+ 23318 23323
= 23324 1
+ 23313 23321
+ 51 23326
+ 23317 23323
+ 51 23328
= 23329 328
= 23328 1
+ 23312 23321
+ 1 23332
+ 23316 23323
+ 5 23334
= 23335 8
= 23334 1
+ 23109 23321
+ 1 23338
+ 453 23323
+ 5 23340
= 23341 8
+ 453 8
+ 5 23179
= 23343 23344
spec 23186 1 23187
spec 23345 23118 23346
refl 23339
law 23348
subst 23342 23338 23120 23347 23349
+ 23316 1
= 23351 23344
spec 22 23109 19893
spec 23352 23321 23353
subst 23337 23339 23121 23350 23354
refl 23333
law 23356
subst 23336 23332 23121 23355 23357
+ 23317 1
+ 5 23351
= 23359 23360
spec 22 23312 19893
spec 23361 23321 23362
subst 23331 23333 23122 23358 23363
refl 23327
law 23365
subst 23330 23326 23122 23364 23366
+ 23318 1
+ 51 23359
= 23368 23369
spec 21848 23313 21849
spec 23370 23321 23371
subst 23325 23327 23123 23367 23372
* 51 23314
* 1 23314
+ 23374 23375
* 51 23318
* 5 23318
+ 23377 23378
= 23379 1
+ 23314 23375
+ 23318 23378
= 23382 23368
= 23378 1
* 1 23313
+ 52 23385
* 5 23317
+ 19943 23387
= 23388 1
+ 1 23385
+ 5 23387
= 23391 8
= 23387 1
* 1 23312
+ 23109 23394
* 5 23316
+ 453 23396
= 23397 23179
* 5 8
+ 453 59
= 23399 23400
spec 73 1 19995
spec 23401 23109 23402
refl 23395
law 23404
subst 23398 23394 23117 23403 23405
spec 23401 23312 23402
subst 23393 23395 23118 23406 23407
refl 23390
law 23409
subst 23392 23385 23118 23408 23410
+ 1 23387
= 23388 23412
refl 23386
law 23414
subst 23413 52 1 20003 23415
subst 23389 23390 23321 23411 23416
spec 20010 23313 20011
subst 23384 23386 23321 23417 23418
refl 23381
law 23420
subst 23383 23375 23321 23419 23421
+ 1 23378
= 23379 23423
= 23377 1
* 51 23313
+ 21952 23426
* 51 23317
+ 21952 23428
= 23429 1
+ 51 23426
+ 51 23428
= 23432 328
= 23428 1
* 51 23312
+ 55 23435
* 51 23316
+ 251 23437
= 23438 1
+ 1 23435
+ 5 23437
= 23441 8
= 23437 1
* 51 23109
+ 55 23444
* 51 453
+ 251 23446
= 23447 1
+ 1 23444
+ 5 23446
= 23450 8
spec 56 23109 2818
refl 23449
law 23453
subst 23451 23444 23109 23452 23454
+ 1 23446
= 23447 23456
refl 23445
law 23458
subst 23457 55 1 15725 23459
subst 23448 23449 23312 23455 23460
spec 21319 1 21320
spec 21318 23109 23462
subst 23443 23445 23312 23461 23463
refl 23440
law 23465
subst 23442 23435 23312 23464 23466
+ 1 23437
= 23438 23468
refl 23436
law 23470
subst 23469 55 1 15725 23471
subst 23439 23440 23313 23467 23472
spec 21318 23312 23462
subst 23434 23436 23313 23473 23474
refl 23431
law 23476
subst 23433 23426 23313 23475 23477
+ 1 23428
= 23429 23479
refl 23427
law 23481
subst 23480 21952 51 21967 23482
subst 23430 23431 23314 23478 23483
spec 21974 23313 21975
subst 23425 23427 23314 23484 23485
refl 23376
law 23487
subst 23424 23374 23314 23486 23488
subst 23380 23381 23322 23422 23489
spec 20107 1 20108
spec 20106 23314 23491
subst 23320 23376 23322 23490 23492
subst 23320 23322 23123 23373 23493
* 328 23125
* 20103 23128
= 23496 20104
= 23128 1
* 328 328
* 20103 20103
= 23500 1
+ 328 23312
spec 21847 23312 22398
* 1 328
+ 21972 23504
* 51 20103
* 5 20103
+ 23506 23507
= 23508 1
+ 328 23504
+ 20103 23507
= 23511 21846
= 23507 1
+ 52 23109
+ 19943 453
+ 1 453
= 23515 23516
refl 23514
law 23518
subst 23517 52 1 20003 23519
spec 20010 1 20011
subst 23513 23514 23312 23520 23521
refl 23510
law 23523
subst 23512 23504 23312 23522 23524
+ 1 23507
= 23508 23526
= 23506 1
+ 21952 251
= 23529 1
+ 51 55
+ 51 251
= 23532 328
refl 23531
law 23534
subst 23533 55 1 15725 23535
+ 1 251
= 23529 23537
refl 21973
law 23539
subst 23538 21952 51 21967 23540
subst 23530 23531 328 23536 23541
spec 21974 1 21975
subst 23528 21973 328 23542 23543
refl 23505
law 23545
subst 23527 21972 328 23544 23546
subst 23509 23510 23502 23525 23547
spec 20106 328 23491
subst 23501 23505 23502 23548 23549
subst 23501 23502 23314 23503 23550
* 328 208
* 20103 6
= 23553 20104
refl 23552
law 23555
subst 23554 208 328 15844 23556
* 1 6
= 23128 23558
refl 23125
law 23560
subst 23559 208 328 15844 23561
subst 23498 23552 23499 23557 23562
subst 23498 23499 23314 23551 23563
refl 23495
law 23565
subst 23497 23125 23314 23564 23566
* 1 23128
= 23129 23568
refl 23126
law 23570
subst 23569 208 328 15844 23571
subst 23311 23495 23315 23567 23572
subst 23311 23315 23123 23494 23573
refl 23127
law 23575
subst 23310 23126 23123 23574 23576
subst 23132 23292 23133 23309 23577
subst 23132 23133 23124 23291 23578
subst 23131 23127 23124 23579 23576
+ 51 328
+ 51 23312
* 23581 23582
+ 51 20103
+ 51 23316
* 23584 23585
= 23586 1
+ 1 23321
+ 51 23588
+ 23582 23589
+ 5 23323
+ 51 23591
+ 23585 23592
= 23593 1
+ 23312 23589
+ 51 23595
+ 23316 23592
+ 51 23597
= 23598 328
= 23597 1
+ 23109 23589
+ 1 23601
+ 453 23592
+ 5 23603
= 23604 8
= 23603 1
+ 23109 23588
+ 51 23607
+ 453 23591
+ 51 23609
= 23610 328
= 23609 1
spec 23345 23321 23346
subst 23612 23339 23121 23350 23613
refl 23608
law 23615
subst 23611 23607 23121 23614 23616
spec 23181 23588 23188
subst 23606 23608 23149 23617 23618
refl 23602
law 23620
subst 23605 23601 23149 23619 23621
spec 23352 23589 23353
subst 23600 23602 23150 23622 23623
subst 23600 23150 23123 23151 23624
refl 23596
law 23626
subst 23599 23595 23123 23625 23627
+ 23585 1
+ 51 23351
= 23629 23630
spec 21848 23312 21849
spec 23631 23589 23632
subst 23594 23596 23124 23628 23633
* 51 23582
* 328 23582
+ 23635 23636
* 51 23585
* 20103 23585
+ 23638 23639
= 23640 1
+ 23582 23636
+ 23585 23639
= 23643 23629
= 23639 1
+ 1 23117
+ 23582 23646
+ 5 23134
+ 23585 23648
= 23649 1
+ 23312 23646
+ 51 23651
+ 23316 23648
+ 51 23653
= 23654 328
= 23653 1
+ 23109 23646
+ 1 23657
+ 453 23648
+ 5 23659
= 23660 8
spec 23345 23117 23346
refl 23658
law 23663
subst 23661 23657 23321 23662 23664
spec 23352 23646 23353
subst 23656 23658 23588 23665 23666
refl 23652
law 23668
subst 23655 23651 23588 23667 23669
spec 23631 23646 23632
subst 23650 23652 23589 23670 23671
* 1 23582
+ 23635 23673
* 5 23585
+ 23638 23675
= 23676 1
+ 23582 23673
+ 23585 23675
= 23679 23629
= 23675 1
+ 52 23394
+ 19943 23396
= 23683 1
+ 1 23394
+ 5 23396
= 23686 8
refl 23685
law 23688
subst 23687 23394 23117 23403 23689
+ 1 23396
= 23683 23691
refl 23682
law 23693
subst 23692 52 1 20003 23694
subst 23684 23685 23646 23690 23695
spec 20010 23312 20011
subst 23681 23682 23646 23696 23697
refl 23678
law 23699
subst 23680 23673 23646 23698 23700
+ 1 23675
= 23676 23702
= 23638 1
+ 21952 23435
+ 21952 23437
= 23706 1
+ 51 23435
+ 51 23437
= 23709 328
refl 23708
law 23711
subst 23710 23435 23312 23464 23712
= 23706 23468
refl 23705
law 23715
subst 23714 21952 51 21967 23716
subst 23707 23708 23582 23713 23717
spec 21974 23312 21975
subst 23704 23705 23582 23718 23719
refl 23674
law 23721
subst 23703 23635 23582 23720 23722
subst 23677 23678 23647 23701 23723
spec 20106 23582 23491
subst 23645 23674 23647 23724 23725
subst 23645 23647 23589 23672 23726
refl 23642
law 23728
subst 23644 23636 23589 23727 23729
+ 1 23639
= 23640 23731
refl 23637
law 23733
subst 23732 23635 23582 23720 23734
subst 23641 23642 23590 23730 23735
* 23584 1
+ 55 20104
= 23737 23738
spec 20107 328 20108
spec 23739 23582 23740
subst 23587 23637 23590 23736 23741
subst 23587 23590 23124 23634 23742
* 208 1
s 23744
* 23581 23745
* 23584 23114
= 23747 23737
= 23114 1
+ 23312 51
+ 23316 51
= 23751 1
+ 51 23109
+ 1 23753
spec 21351 23109 21353
+ 23109 51
+ 1 23756
+ 453 51
+ 5 23758
= 23759 8
= 23179 23516
spec 15 23109 2818
spec 23761 51 23762
refl 23757
law 23764
subst 23760 23756 23753 23763 23765
spec 23352 51 23353
subst 23752 23757 23754 23766 23767
subst 23752 23754 23582 23755 23768
s 23312
= 1 23751
+ 23312 0
s 23772
+ 23316 0
s 23774
= 23775 208
add0 23312
law 23777
refl 23773
law 23779
subst 23776 23772 23312 23778 23780
addS 23312 0
law 23782
subst 23752 23773 23770 23781 23783
refl 23750
law 23785
subst 23771 23750 23770 23784 23786
= 23114 208
= 23113 1
* 328 1
* 20103 5
= 23791 1
+ 55 23109
+ 251 453
= 23794 23516
refl 23793
law 23796
subst 23795 55 1 15725 23797
spec 20106 1 23491
subst 23792 23793 23312 23798 23799
= 23113 64
refl 23744
law 23802
subst 23801 208 328 15844 23803
subst 23789 23790 23312 23800 23804
refl 23745
law 23806
subst 23788 23744 23312 23805 23807
subst 23749 23770 23750 23787 23808
subst 23749 23750 23582 23769 23809
refl 23746
law 23811
subst 23748 23745 23582 23810 23812
* 1 23114
= 23115 23814
s 208
= 16920 1
+ 328 51
+ 20103 51
= 23819 1
+ 51 15819
+ 51 15822
= 23822 328
refl 23821
law 23824
subst 23823 15819 328 15821 23825
spec 21847 51 22398
subst 23820 23821 23581 23826 23827
s 328
= 1 23819
+ 328 0
s 23831
+ 20103 0
s 23833
= 23834 208
add0 328
law 23836
refl 23832
law 23838
subst 23835 23831 328 23837 23839
addS 328 0
law 23841
subst 23820 23832 23829 23840 23842
refl 23818
law 23844
subst 23830 23818 23829 23843 23845
= 16920 208
refl 23816
law 23848
subst 23847 208 328 15844 23849
subst 23817 23829 23818 23846 23850
subst 23817 23818 23581 23828 23851
* 23816 23745
refl 23853
law 23854
subst 23815 23816 23581 23852 23855
subst 23116 23746 23583 23813 23856
subst 23116 23583 23124 23743 23857
subst 23116 23124 23127 23580 23858
subst 23112 208 5 11483 23859
mp 23105 23106 23860
intro 23861
mp 23102 2818 23862
intro 23863
gen 23864
mp 211 11476 23865
intro 23866
dne 23867
intro 23868
gen 23869
mp 461 23096 23870
intro 23871
spec 213 1 2818
mp 207 23873 9621
intro 23874
gen 23875
mp 452 23872 23876
intro 23877
imp 439 89
all 23879
= 18594 17
imp 23881 89
all 23882
imp 23883 89
imp 23884 89
imp 720 23885
imp 23886 89
imp 23887 89
all 23888
imp 23889 89
* 208 5
spec 429 23891 2818
spec 23890 17 23892
imp 728 89
all 23894
imp 23895 89
spec 23894 1 2818
imp 18601 728
* 490 1
+ 23899 5
= 23900 621
imp 23901 89
all 23902
imp 23903 89
imp 23904 89
imp 16415 23905
imp 23906 89
imp 23907 16424
all 23908
= 432 628
imp 23910 89
all 23911
imp 23912 89
imp 23913 89
imp 275 23914
imp 23915 89
= 628 277
imp 23917 89
all 23918
imp 23919 89
imp 23920 89
imp 275 23921
imp 23922 89
imp 23916 23923
all 23924
all 23925
spec 443 127 2818
spec 23926 17 23927
spec 23909 5 23928
spec 23898 1 23929
mp 439 23930 2818
mp 284 23897 23931
intro 23932
mp 23896 2818 23933
intro 23934
gen 23935
mp 23880 23893 23936
intro 23937
dne 23938
gen 23939
gen 23940
gen 23941
mp 450 23878 23942
intro 23943
mp 438 2818 18740
intro 23945
dne 23946
mp 275 2818 23947
mp 436 2818 2818
intro 23949
intro 23950
mp 438 2818 23951
intro 23952
dne 23953
spec 573 1 2818
= 1 18753
subst 23956 432 142 2818 18761
subst 3452 432 277 18762 23957
mp 278 23955 23958
intro 23959
mp 575 2818 23960
intro 23961
gen 23962
mp 435 23954 23963
intro 23964
dne 23965
mp 281 23948 23966
intro 23967
intro 23968
gen 23969
gen 23970
gen 23971
gen 23972
mp 444 23944 23973
intro 23974
= 418 183
imp 23976 89
all 23977
imp 23978 89
imp 23979 89
imp 416 23980
imp 23981 89
imp 23982 89
all 23983
imp 23984 89
imp 428 23985
all 23986
= 11488 0
imp 23988 89
all 23989
imp 23990 89
imp 23991 89
imp 11487 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
ind 428
+ 58 0
= 23999 0
imp 24000 89
all 24001
imp 24002 89
imp 24003 89
imp 356 24004
imp 24005 89
spec 23995 0 2818
mp 356 2818 22351
* 208 0
+ 24009 0
= 24010 0
spec 24001 0 2818
* 6 0
+ 24013 0
= 24014 1
mul0 208
law 24016
add0 24009
law 24018
subst 24015 24009 0 24017 24019
mp 24011 24012 24020
intro 24021
mp 24003 24008 24022
intro 24023
mp 24006 24007 24024
intro 24025
mp 23997 23998 24026
+ 675 5
= 24028 412
imp 24029 89
all 24030
imp 24031 89
imp 24032 89
imp 8565 24033
imp 24034 89
imp 24035 89
all 24036
imp 24037 89
mp 422 2818 2818
intro 24039
intro 24040
mp 424 2818 24041
intro 24042
dne 24043
+ 18791 5
= 24045 322
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
imp 11514 24050
imp 24051 89
imp 24052 89
all 24053
imp 24054 89
= 6 412
imp 24056 89
= 16629 322
imp 24058 89
all 24059
imp 24060 89
+ 675 183
= 24062 412
imp 24063 89
all 24064
imp 24065 89
imp 24066 89
imp 24061 24067
imp 24068 89
spec 24053 6 2818
imp 22377 89
= 16634 5
imp 24072 89
all 24073
imp 24074 89
imp 24071 24075
imp 8581 24076
spec 225 6 2818
spec 24077 412 24078
mp 17945 24079 2818
mp 24057 24080 2818
mp 24061 2818 24081
+ 417 6
= 24083 183
spec 24064 1 2818
+ 672 183
= 24086 1
s 418
s 18783
= 24089 208
refl 24088
law 24091
subst 24090 418 17 2818 24092
addS 417 5
law 24094
subst 24087 24088 183 24093 24095
mp 24084 24085 24096
intro 24097
mp 24066 24082 24098
intro 24099
mp 24069 24070 24100
intro 24101
mp 24055 2818 24102
intro 24103
+ 675 0
= 24105 412
imp 24106 89
all 24107
imp 24108 89
imp 24109 89
imp 9268 24110
imp 24111 89
spec 24053 0 2818
spec 356 127 2818
mp 9268 2818 24114
* 412 208
+ 24116 0
= 24117 183
spec 24107 208 2818
+ 19205 0
= 24120 1
+ 417 412
= 19050 1
+ 64 1
+ 64 183
= 24124 24125
= 1 322
= 1 183
refl 6
law 24129
subst 24128 6 412 2818 24130
refl 412
law 24132
subst 24127 412 6 24131 24133
+ 58 6
refl 24135
law 24136
subst 24126 6 412 24134 24137
subst 24123 24083 183 24096 24138
mulS 412 1
law 24140
add0 24116
law 24142
subst 24121 24116 24122 24141 24143
subst 24121 24122 183 24139 24144
mp 24118 24119 24145
intro 24146
mp 24109 24115 24147
intro 24148
mp 24112 24113 24149
intro 24150
mp 24055 2818 24151
intro 24152
mp 24057 24104 24153
intro 24154
dne 24155
mp 24055 2818 24156
intro 24157
gen 24158
mp 421 24044 24159
intro 24160
dne 24161
intro 24162
mp 424 2818 18941
intro 24164
dne 24165
mp 416 24163 24166
mp 24038 2818 24167
intro 24168
gen 24169
mp 427 2818 24170
intro 24171
dne 24172
intro 24173
gen 24174
mp 23987 24027 24175
gen 24176
mp 430 23975 24177
intro 24178
= 8 412
imp 24180 89
all 24181
imp 24182 89
imp 24183 397
imp 361 24184
all 24185
imp 24186 401
imp 24187 89
imp 24188 89
imp 361 24189
imp 24190 89
imp 24191 89
all 24192
imp 24193 89
imp 409 24194
all 24195
imp 1688 397
imp 361 24197
all 24198
imp 24199 215
imp 24200 89
imp 24201 89
imp 361 24202
imp 24203 89
imp 24204 89
all 24205
imp 24206 89
ind 409
= 59 183
imp 24209 89
all 24210
imp 24211 89
imp 1688 24212
imp 361 24213
all 24214
imp 117 89
imp 24215 24216
imp 24217 89
imp 24218 89
imp 356 24219
imp 24220 89
spec 24205 208 2818
= 328 0
imp 24223 89
all 24224
imp 24225 89
spec 196 0 2818
spec 9277 1 9278
spec 9276 0 24228
mp 361 24229 2818
mp 1688 24230 2818
mp 24226 24227 24231
intro 24232
dne 24233
intro 24234
intro 24235
gen 24236
mp 24215 2818 24237
mp 117 24238 18576
intro 24239
mp 24218 24008 24240
intro 24241
mp 24221 24222 24242
intro 24243
mp 24207 24208 24244
= 8 322
imp 24246 89
all 24247
imp 24248 89
imp 24249 397
imp 361 24250
all 24251
imp 739 89
imp 24252 24253
imp 24254 89
imp 24255 89
imp 361 24256
imp 24257 89
imp 24258 89
all 24259
imp 24260 89
* 5 183
= 328 24262
imp 24263 89
all 24264
imp 24265 89
* 17 412
= 59 24267
imp 24268 89
all 24269
imp 24270 89
imp 24183 24271
imp 361 24272
all 24273
= 128 24262
imp 24275 89
all 24276
imp 24277 89
imp 24278 89
imp 24274 24279
imp 24280 89
imp 24281 89
imp 24266 24282
imp 24283 89
spec 24259 23558 2818
spec 368 1 2818
spec 367 6 24286
mp 361 24287 2818
spec 356 5 2818
mp 9641 24288 24289
mp 24266 2818 24290
imp 24128 89
spec 7934 183 7936
imp 477 525
imp 361 24294
spec 24295 1 2818
mp 361 24296 2818
spec 246 17 8566
spec 224 183 21680
mp 24183 24299 2818
mp 24292 24300 2818
mp 416 24298 24301
mp 393 24297 24302
mp 397 24293 24303
mp 24271 2818 24304
intro 24305
= 64 24262
spec 24269 5 2818
= 1469 24267
subst 1057 1 183 2818 5579
* 1 412
= 417 24311
spec 66 183 2818
spec 24312 5 24313
subst 24309 183 1 24310 24314
mp 24307 24308 24315
intro 24316
mp 24271 2818 24317
intro 24318
mp 24292 24306 24319
intro 24320
dne 24321
intro 24322
intro 24323
gen 24324
mp 24274 2818 24325
= 8 24262
imp 24327 89
all 24328
imp 24329 89
spec 17743 1 17744
spec 19429 23558 24331
mp 136 24332 2818
spec 388 1 2818
spec 387 6 24334
mp 9641 24335 24289
mp 24330 24333 24336
mp 24278 24326 24337
intro 24338
mp 24281 24291 24339
intro 24340
mp 24284 24285 24341
intro 24342
intro 24343
mp 136 2818 2818
intro 24345
intro 24346
mp 402 2818 24347
intro 24348
dne 24349
mp 136 24344 24350
intro 24351
mp 400 2818 2818
intro 24353
intro 24354
mp 402 2818 24355
intro 24356
dne 24357
mp 400 24352 24358
intro 24359
mp 403 2818 2818
intro 24361
intro 24362
mp 405 2818 24363
intro 24364
dne 24365
mp 403 24360 24366
intro 24367
mp 405 2818 17911
intro 24369
dne 24370
mp 361 24368 24371
intro 24372
mp 406 24373 2818
mp 24261 2818 24374
intro 24375
gen 24376
mp 408 2818 24377
intro 24378
dne 24379
intro 24380
gen 24381
mp 24196 24245 24382
gen 24383
mp 411 24179 24384
intro 24385
+ 7949 1
= 24387 69
imp 24388 89
all 24389
imp 24390 89
= 25 7949
imp 24392 89
all 24393
imp 24394 89
= 128 20739
imp 24396 89
all 24397
imp 24398 89
+ 20739 1
= 24400 5
imp 24401 89
all 24402
imp 24403 89
imp 24404 136
imp 24399 24405
spec 19430 19943 19431
spec 24406 59 24407
= 5 19943
imp 1941 136
spec 125 5 2818
spec 24410 19943 24411
= 1 7949
refl 19943
law 24414
subst 24413 19943 5 13803 24415
mp 24409 24412 24416
mp 24395 24408 24417
= 24400 163
imp 24419 89
all 24420
imp 24421 89
imp 361 24422
imp 8466 24423
= 162 1832
imp 24425 89
all 24426
imp 24427 89
imp 123 24428
imp 19474 24429
all 24430
= 8984 163
imp 24432 89
all 24433
imp 24434 89
imp 123 24435
imp 9320 24436
all 24437
all 24438
spec 172 5 2818
spec 24439 5 24440
spec 24431 51 24441
spec 24424 1 24442
mp 8462 24443 8484
mp 361 24444 2818
mp 24391 24418 24445
intro 24446
gen 24447
gen 24448
mp 389 24386 24449
intro 24450
= 1006 462
imp 24452 89
all 24453
imp 24454 89
* 127 64
= 24456 69
spec 24453 64 2818
* 142 7388
= 24459 1
* 370 5
* 1832 17
= 24462 1469
refl 24461
law 24464
subst 24463 370 17 2818 24465
= 1 24462
spec 7448 5 7454
subst 24467 24461 24456 24468 24465
subst 24460 24461 69 24466 24469
mp 24457 24458 24470
intro 24471
mp 24455 2818 24472
intro 24473
gen 24474
mp 373 2818 24475
intro 24476
dne 24477
intro 24478
gen 24479
gen 24480
gen 24481
mp 382 24451 24482
intro 24483
+ 21952 1
= 24485 69
imp 24486 89
all 24487
imp 24488 89
= 328 21952
imp 24490 89
all 24491
imp 24492 89
= 24485 5
imp 24494 89
all 24495
imp 24496 89
imp 24497 361
imp 24493 24498
spec 9277 21952 9278
spec 24499 59 24500
= 51 21952
imp 4360 361
spec 125 51 2818
spec 24503 21952 24504
= 1 21952
refl 21952
law 24507
subst 24506 21952 51 21967 24508
mp 24502 24505 24509
mp 24493 24501 24510
= 24485 163
imp 24512 89
all 24513
imp 24514 89
imp 361 24515
imp 602 24516
= 19485 1832
imp 24518 89
all 24519
imp 24520 89
imp 123 24521
imp 473 24522
all 24523
spec 19500 5 19501
spec 24524 51 24525
spec 24517 1 24526
mp 332 24527 2818
mp 361 24528 2818
mp 24489 24511 24529
intro 24530
intro 24531
gen 24532
gen 24533
mp 369 24484 24534
intro 24535
gen 9647
mp 357 24536 24537
intro 24538
imp 1057 89
spec 224 5 21680
mp 219 24541 11239
spec 24410 1 24411
subst 1057 1 5 2818 5579
mp 119 24543 24544
mp 123 2818 24545
intro 24546
mp 24540 24542 24547
intro 24548
gen 24549
gen 24550
mp 352 24539 24551
intro 24552
+ 22455 1
= 24554 163
imp 24555 89
all 24556
imp 24557 89
= 334 22455
imp 24559 89
all 24560
imp 24561 89
= 1247 17598
imp 24563 89
all 24564
imp 24565 89
+ 17598 1
= 24567 5
imp 24568 89
all 24569
imp 24570 89
= 1247 5
imp 24572 89
all 24573
imp 24574 89
imp 24571 24575
imp 24566 24576
= 13933 17
imp 24578 89
all 24579
imp 24580 89
= 13933 5
imp 24582 89
all 24583
imp 24584 89
imp 123 24585
imp 24581 24586
all 24587
spec 140 21793 2818
spec 24588 9364 24589
spec 24577 70 24590
+ 161 51
+ 24592 1
= 24593 22455
imp 24594 89
all 24595
imp 24596 89
= 334 24592
imp 24598 89
all 24599
imp 24600 89
+ 1245 51
= 1247 24602
imp 24603 89
all 24604
imp 24605 89
+ 24602 1
= 24607 5
imp 24608 89
all 24609
imp 24610 89
imp 24611 24575
imp 24606 24612
+ 163 51
spec 24588 24614 24589
spec 24613 9364 24615
= 21793 24614
= 333 1
imp 24618 24575
spec 125 21793 2818
spec 24619 24614 24620
= 1 24592
= 24592 1
spec 22644 51 22645
= 24592 15819
refl 24614
law 24626
subst 24625 163 7362 13258 24627
subst 24623 21999 21813 24624 24628
subst 24622 24614 21813 24629 24627
s 7362
+ 2049 51
= 1 24632
= 24632 1
+ 2049 0
s 24635
= 24636 208
add0 7362
law 24638
refl 22005
law 24640
subst 24637 22004 7362 24639 24641
addS 7362 0
law 24643
subst 24634 22005 24631 24642 24644
refl 21999
law 24646
subst 24633 21999 24631 24645 24647
= 333 208
refl 21793
law 24650
subst 24649 163 7362 13258 24651
subst 24618 24631 21999 24648 24652
subst 24618 21999 21813 24624 24653
subst 24618 21813 24614 24630 24654
mp 24617 24621 24655
mp 24601 24616 24656
+ 161 17
+ 24658 1
= 24659 22455
imp 24660 89
all 24661
imp 24662 89
= 24593 24658
imp 24664 89
all 24665
imp 24666 89
+ 1245 127
= 24607 24668
imp 24669 89
all 24670
imp 24671 89
+ 24668 1
= 24673 5
imp 24674 89
all 24675
imp 24676 89
imp 24677 24611
imp 24672 24678
+ 13931 51
+ 24680 1
= 24681 17
imp 24682 89
all 24683
imp 24684 89
= 24681 5
imp 24686 89
all 24687
imp 24688 89
imp 123 24689
imp 24685 24690
all 24691
+ 163 5
spec 140 24614 2818
spec 24692 24693 24694
spec 24679 9364 24695
= 162 161
imp 24697 89
all 24698
imp 24699 89
= 5923 1245
imp 24701 89
all 24702
imp 24703 89
+ 1245 5
= 24607 24705
imp 24706 89
all 24707
imp 24708 89
imp 361 24709
imp 24704 24710
+ 13931 1
= 24712 13931
imp 24713 89
all 24714
imp 24715 89
+ 13931 17
+ 24717 1
+ 13931 5
= 24718 24719
imp 24720 89
all 24721
imp 24722 89
imp 123 24723
imp 24716 24724
all 24725
= 3116 127
imp 24727 89
all 24728
imp 24729 89
+ 3115 17
+ 24731 1
= 24732 150
imp 24733 89
all 24734
imp 24735 89
imp 123 24736
imp 24730 24737
all 24738
all 24739
spec 159 163 2818
spec 24740 163 24741
spec 24726 51 24742
spec 24711 5 24743
spec 107 163 2818
mp 24700 24744 24745
mp 332 24746 2818
mp 24667 24696 24747
= 24693 9364
= 24658 1
imp 24750 24677
spec 125 24693 2818
spec 24751 9364 24752
= 1 22455
subst 24754 9364 22768 22918 22916
+ 7362 5
spec 22644 5 22645
= 24658 42
refl 24693
law 24759
subst 24758 163 7362 13258 24760
subst 24750 24756 22768 24757 24761
subst 24750 22768 9364 24755 24762
mp 24749 24753 24763
mp 24663 24748 24764
mp 24597 24657 24765
mp 24562 24591 24766
= 9359 142
imp 24768 89
all 24769
imp 24770 89
= 24567 1832
imp 24772 89
all 24773
imp 24774 89
imp 136 24775
imp 24771 24776
= 9412 285
imp 24778 89
all 24779
imp 24780 89
= 19160 1800
imp 24782 89
all 24783
imp 24784 89
imp 123 24785
imp 24781 24786
all 24787
= 19232 163
imp 24789 89
all 24790
imp 24791 89
imp 123 24792
imp 12848 24793
all 24794
all 24795
spec 172 412 2818
spec 24796 17 24797
spec 24788 5 24798
spec 24777 1 24799
mp 327 24800 2818
mp 123 24801 2818
mp 24558 24767 24802
intro 24803
intro 24804
intro 24805
gen 24806
gen 24807
gen 24808
gen 24809
mp 345 24553 24810
intro 24811
= 51 258
imp 24813 89
all 24814
imp 24815 89
imp 24816 89
imp 256 24817
imp 24818 89
= 51 277
imp 24820 89
all 24821
imp 24822 89
imp 24823 89
imp 275 24824
imp 24825 89
s 7432
+ 24827 1
= 24828 291
imp 24829 89
all 24830
imp 24831 89
+ 296 7432
= 51 24833
imp 24834 89
all 24835
imp 24836 89
imp 24837 89
imp 24832 24838
imp 24839 89
imp 24826 24840
imp 269 24841
all 24842
all 24843
imp 24819 89
imp 24844 24845
imp 24846 89
imp 24847 89
imp 24819 24848
imp 24849 89
imp 24850 89
all 24851
imp 24852 89
spec 318 51 2818
s 21952
= 250 24855
imp 24856 89
all 24857
imp 24858 89
* 1 24855
+ 24860 51
= 51 24861
imp 24862 89
all 24863
imp 24864 89
imp 24865 89
imp 24859 24866
imp 24867 89
* 183 51
s 24869
= 7 24870
imp 24871 89
all 24872
imp 24873 89
* 1 24870
+ 24875 5
= 51 24876
imp 24877 89
all 24878
imp 24879 89
imp 24880 89
imp 24874 24881
imp 24882 89
+ 24631 1
* 289 51
s 24885
= 24884 24886
imp 24887 89
all 24888
imp 24889 89
* 1 24886
+ 24891 7362
= 51 24892
imp 24893 89
all 24894
imp 24895 89
imp 24896 89
imp 24890 24897
imp 24898 89
imp 24883 24899
imp 269 24900
all 24901
all 24902
imp 24868 89
imp 24903 24904
imp 24905 89
imp 24906 89
imp 24868 24907
imp 24908 89
spec 24851 51 2818
+ 249 0
= 24911 24855
spec 24857 0 2818
= 24911 1
+ 51 51
= 1 24855
= 24855 1
= 1 24915
= 24915 1
+ 51 0
s 24920
= 24921 208
add0 51
law 24923
refl 24921
law 24925
subst 24922 24920 51 24924 24926
addS 51 0
law 24928
subst 24919 24921 249 24927 24929
refl 24915
law 24931
subst 24918 24915 249 24930 24932
= 24855 208
refl 24855
law 24935
subst 24934 21952 51 21967 24936
subst 24917 249 24915 24933 24937
subst 24916 24855 24915 24938 24936
+ 24915 0
add0 24915
law 24941
= 24911 5443
refl 24911
law 24944
subst 24943 249 24915 24933 24945
subst 24914 24940 24915 24942 24946
subst 24914 24915 24855 24939 24947
mp 24912 24913 24948
intro 24949
mp 24859 2818 24950
* 0 24855
+ 24952 51
= 51 24953
spec 24863 0 2818
= 1 24953
= 24953 1
+ 0 51
spec 3 51 2818
= 24953 15819
= 24952 1
* 0 24915
spec 49 24915 2818
= 24952 48
refl 24952
law 24965
subst 24964 24855 24915 24938 24966
subst 24961 24962 0 24963 24967
refl 24953
law 24969
subst 24960 24952 0 24968 24970
subst 24957 24958 51 24959 24971
subst 24956 24953 51 24972 24970
mp 24954 24955 24973
intro 24974
mp 24865 24951 24975
intro 24976
mp 24868 2818 24977
mp 24903 2818 17996
mp 24868 24979 24977
intro 24980
mp 24906 24978 24981
intro 24982
mp 24909 24910 24983
intro 24984
mp 24853 24854 24985
intro 24986
gen 24987
mp 321 24812 24988
intro 24989
+ 14086 1
= 24991 15822
imp 24992 89
all 24993
imp 24994 89
= 11009 18
imp 24996 89
all 24997
imp 24998 89
imp 24999 1419
all 25000
spec 181 5 2818
spec 25001 1 25002
spec 179 51 25003
= 184 15822
imp 25005 89
all 25006
imp 25007 89
= 24991 183
imp 25009 89
all 25010
imp 25011 89
+ 14088 1
= 25013 412
imp 25014 89
all 25015
imp 25016 89
= 25013 5
imp 25018 89
all 25019
imp 25020 89
imp 8581 25021
imp 25017 25022
+ 14124 1
= 25024 17
imp 25025 89
all 25026
imp 25027 89
= 25024 5
imp 25029 89
all 25030
imp 25031 89
imp 123 25032
imp 25028 25033
all 25034
spec 140 15822 2818
spec 25035 6 25036
spec 25023 15819 25037
= 15822 6
imp 22380 25021
spec 125 15822 2818
spec 25040 6 25041
subst 24128 6 20103 22391 24130
subst 22380 20103 6 25043 22378
mp 25039 25042 25044
mp 25012 25038 25045
= 7 15822
imp 25047 89
all 25048
imp 25049 89
imp 201 8581
imp 9336 25051
spec 14923 208 14924
spec 25052 15819 25053
mp 188 25054 2818
= 208 15819
spec 15814 15819 15815
subst 15823 15819 328 15821 15835
subst 15813 328 15819 25058 15844
mp 25056 25057 25059
mp 25050 25055 25060
mp 25008 25046 25061
mp 24995 25004 25062
intro 25063
gen 25064
gen 25065
mp 248 24990 25066
intro 25067
imp 132 89
= 236 235
= 235 13229
imp 25071 8617
imp 3276 25072
= 13229 236
imp 25074 1666
imp 1419 25075
all 25076
spec 241 5 2818
spec 25077 17 25078
spec 25073 1 25079
imp 24253 477
spec 221 17 2818
spec 25081 5 25082
mp 25069 25083 2818
mp 488 25080 25084
* 127 6
= 1 25086
refl 235
law 25088
subst 25087 235 236 2818 25089
mp 25070 25085 25090
subst 1678 5 17 25091 4373
mp 37 2818 25092
intro 25093
= 13229 235
imp 25095 2835
imp 147 25096
* 142 208
= 25098 236
imp 25099 4536
imp 3447 25100
all 25101
spec 241 17 2818
spec 25102 5 25103
spec 25097 1 25104
mp 132 25105 2818
mp 237 25106 2818
mp 37 2818 25107
intro 25108
mp 25069 25094 25109
intro 25110
dne 25111
intro 25112
gen 25113
gen 25114
gen 25115
mp 245 25068 25116
intro 25117
= 23558 0
= 142 143
= 1 20117
refl 8943
law 25122
subst 25121 8943 127 8945 25123
subst 25120 0 1 9619 25124
subst 2836 128 17 2818 25125
intro 25126
= 24124 0
= 20576 0
imp 25129 206
spec 233 64 2818
spec 25130 1 25131
+ 7388 5
= 25133 1
= 1 24262
mulS 1 5
law 25136
refl 23558
law 25138
subst 25135 23558 24124 25137 25139
subst 25134 23558 0 2818 25140
mp 25128 25132 25141
mp 206 25127 25142
intro 25143
+ 25086 23558
+ 25086 0
= 25145 25146
+ 1 24262
= 25148 5443
= 24262 0
imp 25149 25150
+ 1 24267
= 25152 13
= 24267 5
imp 25153 25154
all 25155
spec 46 23558 2818
spec 25156 0 25157
spec 25151 25086 25158
* 142 183
+ 25160 24262
= 25161 1
* 128 6
* 4751 183
= 25164 1
* 17 6
* 127 183
= 25167 1
+ 25160 0
= 1 25169
add0 25086
law 25171
refl 25146
law 25173
subst 25170 25146 25086 25172 25174
= 1 25160
refl 25086
law 25177
subst 25176 25086 25166 2818 25178
subst 25168 25086 25146 25175 25179
* 1 183
= 25164 25181
refl 25163
law 25183
subst 25182 128 17 2818 25184
subst 25165 25166 25146 25180 25185
+ 7362 127
+ 64 25187
+ 1 25188
= 1 25164
* 10534 20103
+ 5 142
* 25192 14066
= 25193 1
+ 1 64
+ 25195 25187
+ 22621 1
+ 5 20576
= 25197 25198
spec 22 64 19893
spec 25199 25187 25200
* 1 20103
* 127 20103
+ 25202 25203
* 5 14066
* 142 14066
+ 25205 25206
= 25207 1
+ 25195 25203
+ 22621 25206
= 25210 25197
= 25206 1
+ 127 7362
spec 10129 7362 10130
+ 20739 163
+ 7981 161
= 25216 1
+ 127 163
+ 142 161
= 25219 143
refl 25218
law 25221
subst 25220 163 7362 13258 25222
= 25216 22906
spec 53 127 2818
refl 25215
law 25226
subst 25224 20739 127 25225 25227
subst 25217 25218 25213 25223 25228
* 142 328
+ 7981 1006
= 25230 25231
spec 22691 51 22692
spec 25232 5 25233
subst 25212 25215 25213 25229 25234
subst 25212 25213 25187 25214 25235
refl 25209
law 25237
subst 25211 25203 25187 25236 25238
+ 1 25206
= 25207 25240
= 25205 1
+ 52 64
+ 19943 7388
+ 1 7388
= 25244 25245
refl 25243
law 25247
subst 25246 52 1 20003 25248
spec 20010 5 20011
subst 25242 25243 25195 25249 25250
refl 25204
law 25252
subst 25241 25202 25195 25251 25253
subst 25208 25209 25196 25239 25254
* 25192 1
+ 59 1006
= 25256 25257
spec 79 127 20021
spec 25258 20103 25259
subst 25194 25204 25196 25255 25260
subst 25194 25196 25189 25201 25261
* 10534 6
* 25192 183
= 25264 25256
refl 25263
law 25266
subst 25265 6 20103 22391 25267
spec 10129 1 10130
subst 25182 128 10534 25269 25184
subst 25165 25263 25191 25268 25270
subst 25165 25191 25189 25262 25271
subst 25190 25163 25189 25272 25184
+ 25187 25195
+ 2049 142
+ 25275 22621
= 25276 1
+ 64 127
+ 1 25278
+ 7362 25279
+ 7388 142
+ 5 25281
+ 2049 25282
= 25283 1
+ 7362 25278
+ 1 25285
+ 2049 25281
+ 5 25287
= 25288 8
+ 2049 20576
+ 7388 21833
= 25290 25291
spec 22798 64 22799
spec 25292 127 25293
refl 25286
law 25295
subst 25289 25285 25188 25294 25296
spec 22798 1 22799
spec 21835 25278 25298
subst 25284 25286 25189 25297 25299
+ 127 25195
+ 7362 25301
+ 142 22621
+ 2049 25303
= 25304 21833
= 25303 1
+ 127 64
+ 1 25307
+ 142 7388
+ 5 25309
= 25310 8
spec 10129 64 10130
refl 25308
law 25313
subst 25311 25307 25278 25312 25314
spec 14119 64 20350
subst 25306 25308 25279 25315 25316
refl 25302
law 25318
subst 25305 25301 25279 25317 25319
+ 25275 1
+ 2049 143
= 25321 25322
+ 901 5
+ 25324 1
= 25325 22794
all 25326
spec 23 7362 2818
spec 25327 127 25328
spec 25323 25195 25329
subst 25277 25302 25280 25320 25330
subst 25277 25280 25189 25300 25331
+ 25187 23558
+ 25275 24262
= 25334 25321
= 24262 1
= 24262 59
subst 25337 6 20103 22391 25139
subst 25336 25202 25195 25251 25338
refl 25333
law 25340
subst 25335 23558 25195 25339 25341
= 25161 25148
= 25160 1
= 25160 1006
subst 25345 6 20103 22391 25178
subst 25344 25203 25187 25236 25346
refl 25145
law 25348
subst 25343 25086 25187 25347 25349
subst 25162 25333 25274 25342 25350
subst 25162 25274 25189 25332 25351
subst 25162 25189 25163 25273 25352
subst 25162 25163 25146 25186 25353
mp 25147 25159 25354
mp 25119 25144 25355
mp 2835 2818 25356
intro 25357
gen 25358
mp 131 2818 25359
intro 25360
dne 25361
intro 25362
intro 25363
gen 25364
gen 25365
gen 25366
mp 242 25118 25367
intro 25368
+ 5 208
= 25370 0
= 208 0
imp 25371 25372
imp 232 25373
all 25374
= 5443 0
imp 25376 1524
ind 232
mp 25377 25378 4636
= 9 0
nz 8
law 25381
s 18
= 25383 1
+ 17 6
= 1 25385
addS 5 1
law 25387
refl 25370
law 25389
subst 25386 25370 9 25388 25390
subst 25384 25370 0 2818 25391
mp 25380 25382 25392
intro 25393
dne 25394
intro 25395
intro 25396
gen 25397
mp 25375 25379 25398
gen 25399
mp 234 25369 25400
intro 25401
spec 14923 1 14924
spec 8583 5 25403
spec 16907 1 16908
mp 123 25405 2818
mp 202 25406 2818
mp 201 25404 25407
mp 219 25408 2818
mp 17978 17979 25409
intro 25410
dne 25411
intro 25412
intro 25413
gen 25414
gen 25415
mp 230 25402 25416
intro 25417
mp 207 23873 2818
spec 325 1 2818
+ 322 5
= 25421 1
= 1 148
refl 150
law 25424
subst 25423 150 17 2818 25425
subst 1715 17 150 25426 5574
= 25421 143
+ 51 10534
+ 127 208
+ 142 6
= 1 25431
= 25431 1
+ 142 20103
= 25434 1
+ 51 4751
= 25436 328
refl 14115
law 25438
subst 25437 128 10534 25269 25439
+ 142 328
+ 51 143
= 25441 25442
spec 20342 51 20343
spec 25443 1 25444
subst 25435 14115 25429 25440 25445
= 25431 143
refl 25430
law 25448
subst 25447 208 328 15844 25449
subst 25433 14114 25429 25446 25450
subst 25432 25430 25429 25451 25449
+ 14068 1
+ 14112 5
= 25454 1
+ 14112 1
= 25456 25442
spec 21848 127 21849
spec 25457 1 25458
subst 25455 14115 25429 25440 25459
= 25421 13
refl 769
law 25462
subst 25461 412 14068 20899 25463
subst 25422 25453 25429 25460 25464
subst 25422 25429 25430 25452 25465
subst 25428 208 5 11483 25466
subst 25422 150 17 25427 25467
mp 8574 25420 25468
intro 25469
mp 327 2818 25470
intro 25471
gen 25472
mp 211 25419 25473
intro 25474
dne 25475
mp 8577 2818 25476
intro 25477
= 127 128
subst 25479 0 1 9619 13841
subst 2656 25 5 2818 25480
mp 37 2818 25481
intro 25482
dne 25483
mp 8577 2818 25484
intro 25485
mp 207 25478 25486
intro 25487
dne 25488
mp 8577 2818 25489
intro 25490
gen 25491
mp 122 2818 25492
intro 25493
dne 25494
intro 25495
intro 25496
gen 25497
gen 25498
mp 226 25418 25499
intro 25500
imp 201 89
= 8 183
imp 25503 89
all 25504
imp 25505 89
imp 25502 25506
all 25507
imp 221 25508
all 25509
imp 112 89
imp 25511 1688
all 25512
ind 221
mp 112 2818 9556
intro 25515
dne 25516
intro 25517
gen 25518
mp 25513 25514 25519
spec 190 1 2818
spec 189 17 25521
spec 25081 1 2818
imp 739 9300
spec 190 17 2818
spec 25524 1 25525
mp 136 25526 2818
subst 9272 208 5 11483 25527
mp 8577 2818 25528
intro 25529
mp 401 25523 25530
mp 393 25522 25531
subst 24249 208 5 11483 25532
mp 8493 2818 25533
intro 25534
gen 25535
mp 211 25419 25536
intro 25537
dne 25538
mp 25506 2818 25539
intro 25540
spec 112 6 2818
subst 24183 0 1 9619 25542
mp 25506 2818 25543
intro 25544
mp 207 25541 25545
intro 25546
dne 25547
intro 25548
gen 25549
intro 25550
gen 25551
mp 25510 25520 25552
mp 222 25501 25553
intro 25554
imp 25372 89
= 6 208
imp 25557 89
all 25558
imp 25559 89
imp 25556 25560
imp 213 25561
all 25562
= 0 208
imp 25564 89
all 25565
imp 25566 89
imp 1537 25567
ind 213
dne 12241
intro 25570
mp 25568 25569 25571
= 208 208
spec 25558 1 2818
refl 208
law 25575
mp 25573 25574 25576
intro 25577
intro 25578
intro 25579
gen 25580
mp 25563 25572 25581
mp 214 25555 25582
intro 25583
mp 201 25404 2818
spec 125 1 2818
spec 124 5 25586
subst 1678 5 1 2818 4373
mp 1057 25587 25588
mp 219 25585 25589
mp 17978 17979 25590
intro 25591
intro 25592
gen 25593
gen 25594
mp 205 25584 25595
intro 25596
nz 1
law 25598
= 25370 10045
+ 1 6
= 25601 5443
= 6 0
imp 25602 25603
+ 1 183
= 25605 13
= 183 5
imp 25606 25607
all 25608
spec 46 208 2818
spec 25609 0 25610
spec 25604 5 25611
= 25385 1
= 1 13835
refl 10045
law 25615
subst 25614 10045 5 10047 25616
subst 22362 5 10045 25617 2818
+ 17 20103
= 25619 1
+ 17 328
= 25621 22371
spec 20186 51 20187
spec 25622 1 25623
subst 25620 21350 22359 22369 25624
= 25385 25
subst 25626 208 328 15844 25390
subst 25613 21349 22359 25625 25627
subst 25613 22359 7 22396 25628
subst 25613 7 10045 25618 25629
mp 25600 25612 25630
mp 25372 25599 25631
mp 89 2818 25632
intro 25633
gen 25634
mp 194 2818 25635
intro 25636
dne 25637
intro 25638
gen 25639
mp 197 25597 25640
intro 25641
spec 9334 1 2818
+ 412 5
= 25644 208
= 1 150
refl 25
law 25647
subst 25646 25 5 2818 25648
subst 1678 5 25 25649 4373
= 25644 1
+ 51 42
s 25
s 150
= 1 25654
= 25654 1
+ 42 51
+ 10499 51
= 25658 1
+ 1 14066
spec 21351 17 21353
+ 1 14086
+ 5 14088
= 25663 8
refl 25662
law 25665
subst 25664 14086 14066 14087 25666
+ 10499 1
= 25668 20184
spec 22 17 19893
spec 25669 51 25670
subst 25659 25662 25660 25667 25671
subst 25659 25660 25652 25661 25672
s 42
= 1 25658
+ 42 0
s 25676
+ 10499 0
s 25678
= 25679 208
add0 42
law 25681
refl 25677
law 25683
subst 25680 25676 42 25682 25684
addS 42 0
law 25686
subst 25659 25677 25674 25685 25687
refl 25657
law 25689
subst 25675 25657 25674 25688 25690
= 25654 208
refl 25653
law 25693
subst 25692 25 42 10537 25694
subst 25656 25674 25657 25691 25695
subst 25656 25657 25652 25673 25696
subst 25655 25653 25652 25697 25694
+ 14068 5
= 25699 1
+ 51 150
= 25701 328
refl 22371
law 25703
subst 25702 25 42 10537 25704
= 25453 14115
spec 21848 17 21849
spec 25706 1 25707
subst 25700 22371 25652 25705 25708
= 25644 13
refl 184
law 25711
subst 25710 183 14066 14103 25712
subst 25651 22370 25652 25709 25713
subst 25651 25652 25653 25698 25714
subst 25645 25 5 25650 25715
mp 185 25643 25716
intro 25717
mp 9336 2818 25718
intro 25719
gen 25720
mp 122 2818 25721
intro 25722
dne 25723
intro 25724
gen 25725
gen 25726
mp 191 25642 25727
intro 25728
spec 145 1 2818
+ 128 5
= 25731 18
= 11009 128
= 4751 127
imp 25733 25734
= 4754 8
= 4746 5
imp 25736 25737
all 25738
spec 40 128 2818
spec 25739 17 25740
spec 25735 5 25741
+ 4751 17
= 25743 1
+ 1 10499
+ 148 5
= 1 25746
= 25746 1
+ 4717 5
= 25749 1
+ 5 10534
spec 32 127 20202
+ 17 4751
= 25753 25
refl 20184
law 25755
subst 25754 128 10534 25269 25756
+ 4717 1
+ 17 143
= 25758 25759
spec 19851 127 19852
spec 25760 1 25761
subst 25750 20184 25751 25757 25762
subst 25750 25751 25745 25752 25763
= 25746 13
refl 174
law 25766
subst 25765 150 10499 10823 25767
subst 25748 25668 25745 25764 25768
subst 25747 174 25745 25769 25767
+ 10534 5
+ 25192 17
= 25772 1
+ 1 150
+ 5 148
= 25775 8
refl 25774
law 25777
subst 25776 150 10499 10823 25778
+ 25192 1
= 25780 14118
spec 22 127 19893
spec 25781 5 25782
subst 25773 25774 25745 25779 25783
= 25743 42
refl 25731
law 25786
subst 25785 128 10534 25269 25787
subst 25744 25771 25745 25784 25788
subst 25744 25745 174 25770 25789
subst 25744 174 18 2818 25790
mp 25732 25742 25791
mp 129 25730 25792
intro 25793
mp 147 2818 25794
intro 25795
gen 25796
mp 177 2818 25797
intro 25798
dne 25799
intro 25800
gen 25801
gen 25802
gen 25803
mp 182 25729 25804
intro 25805
= 5923 161
imp 25807 89
all 25808
imp 25809 89
= 24712 1245
imp 25811 89
all 25812
imp 25813 89
+ 7362 1006
+ 1245 25815
= 25816 161
spec 25812 25815 2818
+ 2049 64
+ 13931 25819
= 25820 1181
= 1 6573
refl 584
law 25823
subst 25822 584 142 2818 25824
subst 4744 142 584 25825 9461
* 6573 5
+ 2049 25827
+ 13931 25828
* 6573 1
= 25829 25830
= 1 4751
refl 128
law 25833
subst 25832 128 17 2818 25834
subst 1715 17 128 25835 5574
= 25829 1
+ 7362 901
+ 9518 25838
+ 64 25839
* 584 128
* 6573 4751
= 1 25842
= 25842 1
+ 5 285
* 25845 10534
+ 17 621
* 25847 25192
= 25848 1
+ 64 7362
+ 9518 901
+ 25850 25851
+ 7388 2049
+ 1080 8110
+ 25853 25854
= 25855 1
+ 7362 25851
+ 64 25857
+ 2049 25854
+ 7388 25859
= 25860 20576
+ 2049 19821
+ 1080 21833
= 25862 25863
spec 22798 9518 22799
spec 25864 901 25865
refl 25858
law 25867
subst 25861 25857 25839 25866 25868
+ 25853 1
= 25870 25291
spec 20686 7362 20687
spec 25871 25851 25872
subst 25856 25858 25840 25869 25873
* 5 10534
* 285 10534
+ 25875 25876
* 17 25192
* 621 25192
+ 25878 25879
= 25880 1
+ 25850 25876
+ 25853 25879
= 25883 25870
= 25879 1
+ 1373 1245
+ 5942 13931
= 25887 1
+ 9518 1245
+ 1080 13931
= 25890 19821
spec 20411 127 20412
refl 25889
law 25893
subst 25891 1245 901 25892 25894
+ 1 13931
= 25887 25896
refl 25886
law 25898
subst 25897 1373 9518 20413 25899
subst 25888 25889 25851 25895 25900
* 621 8
+ 5942 1610
= 25902 25903
spec 11290 1 11291
spec 25904 127 25905
subst 25885 25886 25851 25901 25906
refl 25882
law 25908
subst 25884 25876 25851 25907 25909
+ 1 25879
= 25880 25911
= 25878 1
+ 59 7362
+ 69 2049
= 25915 22643
refl 25914
law 25917
subst 25916 59 64 7401 25918
spec 19959 1 19960
spec 72 127 25920
subst 25913 25914 25850 25919 25921
refl 25877
law 25923
subst 25912 25875 25850 25922 25924
subst 25881 25882 25852 25910 25925
* 25847 1
+ 70 1610
= 25927 25928
* 150 1
+ 370 59
= 25930 25931
all 25932
spec 80 5 2818
spec 25933 285 25934
spec 25929 10534 25935
subst 25849 25877 25852 25926 25936
subst 25849 25852 25840 25874 25937
* 25845 128
* 25847 4751
= 25940 25927
refl 25939
law 25942
subst 25941 128 10534 25269 25943
* 1 4751
= 25842 25945
spec 10606 5 10607
refl 25841
law 25948
subst 25946 584 25845 25947 25949
subst 25844 25939 25846 25944 25950
subst 25844 25846 25840 25938 25951
subst 25843 25841 25840 25952 25949
+ 9518 7362
+ 64 25954
+ 901 25955
+ 1080 2049
+ 7388 25957
+ 8110 25958
= 25959 1
+ 901 25954
+ 64 25961
+ 8110 25957
+ 7388 25963
= 25964 20576
= 25963 1
+ 901 7362
+ 9518 25967
+ 8110 2049
+ 1080 25969
= 25970 19821
+ 8110 1
+ 1 8110
= 25972 25973
spec 15 901 2818
spec 25974 7362 25975
refl 25968
law 25977
subst 25971 25967 25838 25976 25978
+ 8110 19821
+ 1080 25972
= 25980 25981
+ 8208 8
+ 8208 1
+ 5 25984
= 25983 25985
all 25986
spec 34 901 2818
spec 25987 9518 25988
spec 25982 7362 25989
subst 25966 25968 25839 25979 25990
refl 25962
law 25992
subst 25965 25961 25839 25991 25993
+ 8110 20576
+ 7388 25972
= 25995 25996
spec 25987 64 25988
spec 25997 25954 25998
subst 25960 25962 25840 25994 25999
* 584 1
+ 7362 26001
+ 901 26002
+ 8110 25828
= 26004 25972
= 25828 1
+ 64 9518
+ 7362 26007
+ 7388 1080
+ 2049 26009
= 26010 1
+ 7362 9518
+ 64 26012
+ 2049 1080
+ 7388 26014
= 26015 20576
spec 22644 9518 22645
refl 26013
law 26018
subst 26016 26012 25954 26017 26019
spec 25292 9518 25293
subst 26011 26013 25955 26020 26021
= 25828 21833
= 25827 1
* 25845 1
* 25847 5
= 26026 1
+ 59 1373
+ 69 5942
= 26029 1
+ 64 1373
+ 7388 5942
= 26032 20576
refl 26031
law 26034
subst 26033 1373 9518 20413 26035
= 26029 11259
refl 26028
law 26038
subst 26037 59 64 7401 26039
subst 26030 26031 26007 26036 26040
spec 25929 1 25935
subst 26027 26028 26007 26041 26042
= 25827 64
refl 26001
law 26045
subst 26044 584 25845 25947 26046
subst 26024 26025 26007 26043 26047
refl 26002
law 26049
subst 26023 26001 26007 26048 26050
subst 26006 26008 25955 26022 26051
refl 26003
law 26053
subst 26005 26002 25955 26052 26054
+ 1 25828
= 25829 26056
+ 1245 26002
refl 26058
law 26059
subst 26057 1245 901 25892 26060
subst 25837 26003 25956 26055 26061
subst 25837 25956 25840 26000 26062
subst 25837 25840 25841 25953 26063
subst 25831 128 17 25836 26064
subst 25821 584 142 25826 26065
mp 25817 25818 26066
intro 26067
mp 25814 2818 26068
intro 26069
gen 26070
mp 131 2818 26071
intro 26072
dne 26073
mp 25810 2818 26074
intro 26075
gen 26076
mp 146 2818 26077
intro 26078
dne 26079
intro 26080
intro 26081
gen 26082
gen 26083
gen 26084
gen 26085
mp 173 25806 26086
intro 26087
+ 14059 1
= 26089 148
imp 26090 89
all 26091
imp 26092 89
+ 1248 1
= 26094 14059
imp 26095 89
all 26096
imp 26097 89
+ 14059 8
= 26099 148
spec 26096 8 2818
+ 1248 18
= 26102 10534
+ 6573 1
= 26102 26104
= 26102 1
+ 5 4712
+ 1 26107
+ 584 128
+ 6573 4751
= 1 26110
= 26110 1
+ 25845 10534
+ 25847 25192
= 26114 1
+ 1 4712
+ 5 26116
spec 32 4712 20202
+ 285 10534
+ 5 26119
+ 621 25192
+ 17 26121
= 26122 25
= 26121 1
+ 1 14059
+ 5 1248
= 26126 8
spec 10606 127 10607
refl 26125
law 26129
subst 26127 14059 4712 26128 26130
+ 628 8
+ 5 2153
= 26132 26133
all 26134
spec 34 285 2818
spec 26135 1 26136
spec 10490 127 26137
subst 26124 26125 26116 26131 26138
refl 26120
law 26140
subst 26123 26119 26116 26139 26141
+ 25847 1
+ 17 1559
= 26143 26144
spec 19851 285 19852
spec 26145 10534 26146
subst 26115 26120 26117 26142 26147
subst 26115 26117 26108 26118 26148
+ 25845 128
+ 25847 4751
= 26151 26143
refl 26150
law 26153
subst 26152 128 10534 25269 26154
+ 1 4751
= 26110 26156
refl 26109
law 26158
subst 26157 584 25845 25947 26159
subst 26112 26150 26113 26155 26160
subst 26112 26113 26108 26149 26161
subst 26111 26109 26108 26162 26159
+ 4712 13
+ 4729 10950
= 26165 1
+ 1 25845
+ 127 26167
+ 5 25847
+ 142 26169
= 26170 1
+ 127 25845
+ 1 26172
+ 142 25847
+ 5 26174
= 26175 8
+ 142 25
= 26177 25759
spec 20342 5 20343
spec 26178 285 26179
refl 26173
law 26181
subst 26176 26172 26107 26180 26182
spec 14119 25845 20350
subst 26171 26173 26108 26183 26184
+ 285 13
+ 127 26186
+ 621 10950
+ 142 26188
= 26189 143
= 26188 1
+ 1 584
+ 5 6573
= 26193 8
refl 26192
law 26195
subst 26194 584 25845 25947 26196
spec 10490 5 26137
subst 26191 26192 26167 26197 26198
refl 26187
law 26200
subst 26190 26186 26167 26199 26201
+ 142 1559
= 4735 26203
= 11015 20339
all 26205
spec 23 127 2818
spec 26206 285 26207
spec 26204 13 26208
subst 26166 26187 26168 26202 26209
subst 26166 26168 26108 26185 26210
+ 4712 8
+ 4729 18
= 26213 4735
refl 26212
law 26215
subst 26214 8 13 10976 26216
+ 1 18
= 26102 26218
refl 26099
law 26220
subst 26219 14059 4712 26128 26221
subst 26106 26212 26164 26217 26222
subst 26106 26164 26108 26211 26223
subst 26106 26108 26109 26163 26224
subst 26105 128 17 25836 26225
subst 26103 584 142 25826 26226
mp 26100 26101 26227
intro 26228
mp 26098 2818 26229
intro 26230
gen 26231
mp 131 2818 26232
intro 26233
dne 26234
mp 26093 2818 26235
intro 26236
gen 26237
mp 146 2818 26238
intro 26239
dne 26240
intro 26241
intro 26242
gen 26243
gen 26244
gen 26245
gen 26246
mp 160 26088 26247
intro 26248
= 14117 17
spec 9318 8 2818
+ 285 18
= 26252 1
= 26252 13
= 1 4746
subst 26255 4751 127 2818 17567
subst 7844 127 4751 26256 16163
+ 1 25192
+ 4746 5
= 1 26259
= 26259 1
+ 17747 5
= 26262 1
+ 5 9447
spec 32 142 20202
+ 17 584
= 26266 25
spec 10247 1 10248
refl 14118
law 26269
subst 26267 143 9447 26268 26270
+ 17747 1
+ 17 1434
= 26272 26273
spec 19851 142 19852
spec 26274 1 26275
subst 26263 14118 26264 26271 26276
subst 26263 26264 26258 26265 26277
= 26259 13
spec 10247 5 10248
refl 11009
law 26281
subst 26279 4751 25192 26280 26282
subst 26261 25780 26258 26278 26283
subst 26260 11009 26258 26284 26282
+ 142 13
+ 285 10950
= 26287 1
+ 5 4746
= 26289 8
refl 26156
law 26291
subst 26290 4751 25192 26280 26292
spec 10491 1 10492
spec 20341 5 26294
subst 26288 26156 26258 26293 26295
= 26252 1434
refl 14117
law 26298
subst 26297 8 13 10976 26299
subst 26253 26286 26258 26296 26300
subst 26253 26258 11009 26285 26301
subst 26254 4751 127 26257 26302
subst 26253 128 17 25836 26303
mp 26250 26251 26304
intro 26305
mp 9320 2818 26306
intro 26307
gen 26308
mp 131 2818 26309
intro 26310
dne 26311
mp 1419 2818 26312
intro 26313
gen 26314
mp 131 2818 26315
intro 26316
dne 26317
intro 26318
intro 26319
gen 26320
gen 26321
gen 26322
mp 141 26249 26323
intro 26324
spec 121 0 2818
= 13835 1
subst 26327 5 1 2818 10047
mp 15499 26326 26328
intro 26329
intro 26330
gen 26331
gen 26332
mp 126 26325 26333
intro 26334
= 15819 208
spec 115 51 2818
= 1 6
subst 26338 208 328 15844 25576
subst 15824 328 208 26339 15821
mp 26336 26337 26340
intro 26341
gen 26342
mp 118 26335 26343
intro 26344
spec 110 1 2818
mp 3 26346 4699
intro 26347
gen 26348
mp 113 26345 26349
intro 26350
= 5443 1
spec 105 0 2818
mp 26352 26353 15504
intro 26354
gen 26355
mp 108 26351 26356
intro 26357
* 1 0
= 26359 0
spec 100 0 2818
mul0 1
law 26362
mp 26360 26361 26363
intro 26364
gen 26365
mp 103 26358 26366
intro 26367
spec 95 1 2818
mp 56 26369 15725
intro 26370
gen 26371
mp 98 26368 26372
intro 26373
spec 90 51 2818
mp 53 26375 20003
intro 26376
gen 26377
mp 93 26374 26378
intro 26379
* 69 208
* 17 236
= 26381 26382
imp 84 26383
all 26384
* 59 0
* 5 26359
= 26386 26387
ind 84
* 69 0
= 26390 1
= 5693 70
= 1 5765
refl 26359
law 26394
subst 26393 26359 0 26363 26395
refl 5765
law 26397
subst 26392 0 26359 26396 26398
= 1 5693
subst 26400 5765 0 5780 26398
subst 5416 5765 26387 26399 26401
mul0 59
law 26403
subst 26391 0 26387 26402 26404
mp 26388 26389 26405
* 462 6
= 26407 1
+ 82 69
* 462 5
+ 26410 462
= 26411 1
+ 83 69
+ 23039 462
= 26414 1
+ 59 5
* 17 26416
+ 69 17
* 127 26418
= 26419 370
= 1 25166
mulS 5 1
law 26422
refl 236
law 26424
subst 26421 236 26416 26423 26425
refl 26417
law 26427
subst 26420 26416 236 26426 26428
= 1 26419
* 127 1701
+ 23039 370
= 26431 26432
spec 20751 59 20752
spec 26433 5 26434
subst 26430 26417 26413 26435 26428
subst 26415 26417 26382 26429 26436
= 26411 22175
refl 26409
law 26439
subst 26438 82 83 2818 26440
subst 26412 26413 26382 26437 26441
mulS 69 1
law 26443
subst 26408 26409 26382 26442 26444
intro 26445
gen 26446
mp 26385 26406 26447
gen 26448
gen 26449
mp 87 26380 26450
intro 26451
* 1041 5
= 26453 1
* 1 18
* 5 1041
= 26456 1
+ 1469 64
+ 7362 7388
= 26459 1
+ 70 64
+ 163 7388
= 26462 2428
spec 66 1 2818
spec 65 5 26464
refl 26461
law 26466
subst 26463 64 59 26465 26467
= 26459 25245
spec 65 17 26464
refl 26458
law 26471
subst 26469 1469 70 26470 26472
subst 26460 26461 77 26468 26473
* 5 128
+ 7362 59
= 26475 26476
spec 73 17 19995
spec 26477 5 26478
subst 26457 26458 77 26474 26479
* 1041 1
* 1 1041
= 26481 26482
spec 66 18 2818
spec 26483 1 26484
subst 26454 26455 77 26480 26485
gen 26486
gen 26487
gen 26488
mp 81 26452 26489
intro 26490
* 17 25370
+ 69 235
= 26492 26493
imp 72 26494
all 26495
* 5 5443
+ 59 5765
= 26497 26498
ind 72
* 17 10045
= 26501 1
= 69 1
+ 59 0
+ 69 0
= 26505 1701
refl 26504
law 26507
subst 26506 0 5765 26401 26508
= 1 26505
add0 59
law 26511
subst 26510 26504 59 26512 26508
subst 26503 26504 26498 26509 26513
= 26501 70
refl 26497
law 26516
subst 26515 5443 1 15504 26517
subst 26502 59 26498 26514 26518
mp 26499 26500 26519
* 127 25385
= 26521 1
* 17 9
* 127 25383
= 26524 1
+ 68 17
* 127 18
+ 26527 127
= 26528 1
+ 71 17
+ 462 163
+ 26531 127
= 26532 1
+ 70 17
+ 69 26534
+ 163 127
+ 462 26536
= 26537 1895
mulS 17 1
law 26539
subst 25087 235 26534 26540 25089
refl 26535
law 26542
subst 26538 26534 235 26541 26543
+ 26531 1
+ 462 2428
= 26545 26546
+ 5905 1
+ 1926 8
= 26548 26549
all 26550
spec 23 69 2818
spec 26551 70 26552
spec 26547 17 26553
subst 26533 26535 26493 26544 26554
= 26528 10534
refl 26526
law 26557
subst 26556 68 71 2818 26558
subst 26529 26530 26493 26555 26559
mulS 17 8
law 26561
subst 26525 26526 26493 26560 26562
= 26521 370
refl 26492
law 26565
subst 26564 25370 9 25388 26566
subst 26522 26523 26493 26563 26567
intro 26568
gen 26569
mp 26496 26520 26570
gen 26571
gen 26572
mp 75 26491 26573
intro 26574
= 236 23891
imp 65 26576
all 26577
= 26359 48
ind 65
= 5765 1
subst 6095 48 0 6093 6097
subst 26581 0 48 26582 26363
mp 26579 26580 26583
= 25166 1
= 26418 1
+ 64 5
* 6 17
= 1 26588
spec 62 1 2818
spec 61 5 26590
refl 23891
law 26592
subst 26589 23891 26587 26591 26593
= 26418 42
refl 26416
law 26596
subst 26595 59 64 2818 26597
subst 26586 26587 23891 26594 26598
subst 26585 26416 23891 26599 26423
intro 26600
gen 26601
mp 26578 26584 26602
gen 26603
mp 67 26575 26604
intro 26605
* 6 208
+ 236 208
= 26607 26608
imp 61 26609
all 26610
+ 26359 0
= 24009 26612
ind 61
= 24013 1
= 1 5766
add0 26359
law 26617
refl 26612
law 26619
subst 26616 26612 26359 26618 26620
subst 5416 26359 26612 26621 26396
subst 26615 0 26612 26622 24017
mp 26613 26614 26623
* 183 6
= 26625 1
+ 9349 183
= 26627 1
+ 60 6
+ 69 5
+ 26630 183
= 26631 1
+ 60 5
s 26633
+ 26630 17
s 26635
= 26636 1
+ 26416 1
s 26638
+ 26418 5
s 26640
= 26641 1
+ 26416 208
+ 26418 6
= 26644 25601
refl 26643
law 26646
subst 26645 26416 236 26426 26647
= 1 26644
addS 26416 1
law 26650
subst 26649 26643 26639 26651 26647
subst 26642 26643 26608 26648 26652
= 26636 208
+ 26630 1
+ 1701 5
= 26655 26656
+ 554 1
+ 1895 5
= 26658 26659
all 26660
spec 29 59 2818
spec 26661 1 26662
spec 26657 5 26663
refl 26634
law 26665
subst 26654 26633 26638 26664 26666
subst 26637 26639 26608 26653 26667
addS 60 5
law 26669
subst 26632 26634 26608 26668 26670
= 26627 25605
subst 26672 58 60 2818 24137
subst 26628 26629 26608 26671 26673
mulS 6 1
law 26675
subst 26626 24135 26608 26674 26676
intro 26677
gen 26678
mp 26611 26624 26679
gen 26680
mp 63 26606 26681
intro 26682
* 51 208
= 26684 208
imp 56 26685
all 26686
* 51 0
= 26688 0
ind 56
mul0 51
law 26691
mp 26689 26690 26692
* 51 6
= 26694 1
+ 55 51
+ 251 51
= 26697 1
+ 55 0
s 26699
+ 251 0
s 26701
= 26702 1
subst 15837 55 1 2818 15839
= 26702 208
add0 55
law 26706
refl 26700
law 26708
subst 26705 26699 55 26707 26709
subst 26703 15809 208 26704 26710
addS 55 0
law 26712
subst 26698 26700 208 26711 26713
mulS 51 1
law 26715
subst 26695 26696 208 26714 26716
intro 26717
gen 26718
mp 26687 26693 26719
mp 57 26683 26720
intro 26721
= 19943 1
+ 26359 1
+ 5765 5
= 26725 1
= 26725 13
refl 26724
law 26728
subst 26727 26359 0 26363 26729
subst 26726 2 1 4699 26730
mulS 1 0
law 26732
subst 26723 26724 1 26731 26733
gen 26734
mp 54 26722 26735
intro 26736
* 0 208
= 26738 0
imp 49 26739
all 26740
* 0 0
= 26742 0
ind 49
mul0 0
law 26745
mp 26743 26744 26746
* 0 6
= 26748 1
+ 48 0
+ 6094 0
= 26751 1
add0 48
law 26753
subst 26752 48 0 2818 26754
mulS 0 1
law 26756
subst 26749 26750 0 26755 26757
intro 26758
gen 26759
mp 26741 26747 26760
mp 50 26737 26761
intro 26762
= 128 25
imp 26764 2835
= 143 8
imp 26766 4536
all 26767
spec 40 17 2818
spec 26768 5 26769
spec 26765 1 26770
= 150 1
= 10499 1
spec 14 5 15820
subst 26773 13 8 26774 2818
subst 26772 42 8 26775 10537
mp 36 26771 26776
intro 26777
gen 26778
gen 26779
gen 26780
mp 47 26763 26781
intro 26782
+ 17 208
= 26784 25370
imp 26785 37
imp 38 26786
all 26787
= 10045 5443
imp 26789 119
ind 38
subst 26327 5443 1 15504 2818
subst 1941 10045 1 26792 25617
intro 26793
mp 26790 26791 26794
= 25653 9
inj 25 8
law 26797
+ 127 6
= 26799 1
subst 26800 25370 9 25388 2818
= 1 26799
addS 17 1
law 26803
refl 26784
law 26805
subst 26802 26784 25653 26804 26806
subst 25656 26784 9 26801 26807
mp 26796 26798 26808
mp 36 2818 26809
intro 26810
intro 26811
gen 26812
mp 26788 26795 26813
gen 26814
gen 26815
mp 41 26783 26816
intro 26817
+ 127 18
= 26819 1
+ 1041 5
= 26821 1
+ 10950 1
+ 11064 1
= 26824 20603
spec 19851 17 19852
spec 26825 1 26826
= 26821 13
spec 10535 5 10536
refl 19
law 26830
subst 26828 18 10950 26829 26831
subst 26822 26823 31 26827 26832
= 1 26821
= 1048 20602
spec 14136 5 14137
spec 26835 1 26836
subst 26834 19 20 26837 26831
subst 26820 19 31 26833 26838
gen 26839
gen 26840
gen 26841
mp 35 26818 26842
intro 26843
+ 17 13
+ 150 17
= 1 26846
spec 14136 1 14137
spec 19850 5 26848
refl 26
law 26850
subst 26847 26 26845 26849 26851
= 26819 128
refl 20
law 26854
subst 26853 8 13 10976 26855
subst 26820 26845 26 26852 26856
subst 26822 20 26 26857 26837
gen 26858
gen 26859
gen 26860
mp 30 26844 26861
intro 26862
+ 18 208
+ 17 25370
= 26864 26865
imp 21 26866
all 26867
+ 8 0
+ 5 5443
= 26869 26870
ind 21
+ 18 0
= 26873 1
= 18 25
= 1 10045
refl 5443
law 26877
subst 26876 5443 1 15504 26878
refl 8
law 26880
subst 26875 1 5443 26879 26881
add0 8
law 26883
subst 26874 8 26870 26882 26884
mp 26871 26872 26885
+ 1041 6
= 26887 1
s 19
s 26821
= 26890 1
s 20
s 26819
= 26893 1
+ 17 9
+ 127 25383
= 26896 128
refl 26895
law 26898
subst 26897 9 25370 25391 26899
= 1 26896
addS 17 8
law 26902
subst 26901 26895 26892 26903 26899
subst 26894 26895 26865 26900 26904
= 26890 208
refl 26889
law 26907
subst 26906 19 20 2818 26908
subst 26891 26892 26865 26905 26909
addS 18 1
law 26911
subst 26888 26889 26865 26910 26912
intro 26913
gen 26914
mp 26868 26886 26915
gen 26916
gen 26917
mp 24 26863 26918
intro 26919
= 25370 22354
imp 14 26921
all 26922
= 5443 2
ind 14
subst 15499 1 2 4702 15504
mp 26924 26925 26926
s 13
= 1 22357
spec 11 1 2818
spec 10 5 26930
subst 26929 22354 26928 26931 22402
= 25383 208
refl 9
law 26934
subst 26933 8 13 2818 26935
subst 25384 26928 22354 26932 26936
subst 25613 9 22354 26937 25388
intro 26938
gen 26939
mp 26923 26927 26940
gen 26941
mp 16 26920 26942
intro 26943
+ 6 208
s 25370
= 26945 26946
imp 10 26947
all 26948
+ 208 0
= 26950 15825
ind 10
+ 6 0
= 26953 1
subst 25557 1 5443 26879 25576
add0 208
law 26956
subst 26954 208 15825 26955 26957
mp 26951 26952 26958
+ 183 6
= 26960 1
s 7
s 22360
= 26963 1
s 9
s 25383
= 26966 208
refl 26965
law 26968
subst 26967 9 25370 25391 26969
= 26963 208
refl 26962
law 26972
subst 26971 7 9 2818 26973
subst 26964 26965 26946 26970 26974
addS 6 1
law 26976
subst 26961 26962 26946 26975 26977
intro 26978
gen 26979
mp 26949 26959 26980
gen 26981
mp 12 26944 26982
intro 26983
+ 0 208
= 26985 208
imp 3 26986
all 26987
= 5775 0
ind 3
mp 26989 26990 5777
+ 0 6
= 26992 1
s 2
s 4697
= 26995 208
refl 26994
law 26997
subst 26996 2 1 2818 26998
addS 0 1
law 27000
subst 26993 26994 208 26999 27001
intro 27002
gen 27003
mp 26988 26991 27004
mp 4 26984 27005"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 12
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 8
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 12 result14
    (link Peanis.Theory.pa target part14.rest 8 result15
    (link Peanis.Theory.pa target part15.rest 4 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n1 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → ((((n1 * n3) + n6) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n3) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n2 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, ((n1 * n3) = n2)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (((n1 * n3) + n6) = n2))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = n3))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n3 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n2 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → (n4 = n5))))))))))))) :=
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
