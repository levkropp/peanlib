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
= 4 27
imp 28 7
all 29
imp 30 7
= 12 5
imp 32 7
all 33
imp 34 7
= 3 27
imp 19 36
imp 35 37
all 38
imp 39 7
imp 31 40
imp 41 7
= 27 11
imp 43 7
* 1 11
s 45
= 4 46
imp 47 7
all 48
imp 49 7
* 3 46
+ 51 1
= 27 52
imp 53 7
all 54
imp 55 7
imp 56 7
imp 50 57
imp 58 7
s 27
+ 60 3
v n7
= 61 62
imp 63 7
all 64
imp 65 7
s 11
+ 67 3
* 60 5
s 69
= 68 70
imp 71 7
all 72
imp 73 7
* 3 70
+ 75 11
= 13 76
imp 77 7
all 78
imp 79 7
imp 80 7
imp 74 81
imp 82 7
v n8
* 11 84
s 85
+ 86 3
s 60
* 88 5
s 89
= 87 90
imp 91 7
all 92
imp 93 7
* 3 90
+ 95 85
= 13 96
imp 97 7
all 98
imp 99 7
imp 100 7
imp 94 101
imp 102 7
imp 83 103
imp 66 104
all 105
all 106
s 13
+ 108 3
v n5
s 110
* 111 11
s 112
= 109 113
imp 114 7
all 115
imp 116 7
* 3 113
+ 118 13
= 27 119
imp 120 7
all 121
imp 122 7
imp 123 7
imp 117 124
imp 125 7
imp 126 7
imp 107 127
imp 128 7
imp 129 7
imp 59 130
imp 131 7
imp 132 7
all 133
imp 134 7
imp 135 7
all 136
imp 137 7
v n6
+ 139 3
= 140 1
imp 141 7
all 142
imp 143 7
= 11 0
imp 144 145
= 27 0
imp 147 145
v n11
* 11 149
s 150
+ 151 3
= 152 90
imp 153 7
all 154
imp 155 7
+ 95 150
= 13 157
imp 158 7
all 159
imp 160 7
imp 161 7
imp 156 162
imp 163 7
imp 83 164
imp 66 165
all 166
all 167
s 5
+ 169 3
= 170 113
imp 171 7
all 172
imp 173 7
+ 118 5
= 27 175
imp 176 7
all 177
imp 178 7
imp 179 7
imp 174 180
imp 181 7
imp 182 7
imp 168 183
imp 184 7
imp 185 7
imp 59 186
imp 187 7
imp 188 7
all 189
imp 190 7
imp 191 7
all 192
imp 193 7
* 3 11
= 195 5
imp 196 7
imp 194 197
imp 198 7
imp 199 7
all 200
imp 201 7
= 4 139
imp 203 7
all 204
imp 205 7
imp 147 7
* 139 3
= 208 11
imp 209 7
all 210
imp 211 7
imp 212 7
imp 207 213
imp 206 214
imp 215 7
imp 202 216
imp 217 7
imp 218 7
imp 148 219
imp 220 7
imp 221 7
imp 146 222
imp 223 7
imp 224 7
all 225
imp 226 7
= 3 0
imp 227 228
imp 138 229
all 230
all 231
imp 44 232
imp 42 233
imp 26 234
all 235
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
imp 892 89
all 1031
imp 1032 89
all 1033
all 1034
= 70 5
imp 1036 89
all 1037
imp 1038 89
= 370 5
imp 1040 89
all 1041
imp 1042 89
imp 1039 1043
imp 374 1044
all 1045
all 1046
all 1047
* 5 621
s 1049
+ 1050 1
= 1051 291
imp 1052 89
all 1053
imp 1054 89
+ 296 1049
= 142 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1055 1061
imp 1062 89
imp 284 1063
imp 269 1064
all 1065
all 1066
= 769 252
imp 1068 89
all 1069
imp 1070 89
+ 257 127
= 17 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 1079 89
imp 1067 1080
imp 1081 89
imp 1082 89
imp 265 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 1 51
imp 1091 1092
all 1093
all 1094
= 769 906
imp 1096 89
all 1097
imp 1098 89
+ 911 127
= 17 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1106 89
imp 1107 89
imp 900 1108
imp 1109 89
imp 1110 89
imp 265 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
* 5 794
s 1120
+ 1121 1
= 1122 291
imp 1123 89
all 1124
imp 1125 89
+ 296 1120
= 142 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1126 1132
imp 1133 89
imp 284 1134
imp 947 1135
all 1136
all 1137
imp 1138 982
imp 1139 89
imp 1140 89
imp 265 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
* 1 127
= 5 1150
imp 1151 89
imp 1149 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1119 1157
all 1158
all 1159
all 1160
= 323 968
imp 1162 89
all 1163
imp 1164 89
+ 973 142
= 17 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1165 1171
imp 1172 89
imp 1173 89
imp 1138 1174
imp 1175 89
imp 1176 89
imp 265 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1149 119
imp 1185 1186
all 1187
all 1188
all 1189
all 1190
imp 787 963
all 1192
all 1193
imp 1194 881
imp 1195 89
imp 1196 89
imp 265 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
+ 794 621
= 184 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 963
all 1211
all 1212
* 285 127
s 1214
+ 1215 1
+ 621 142
s 1217
* 1218 5
s 1219
= 1216 1220
imp 1221 89
all 1222
imp 1223 89
* 1 1220
+ 1225 1214
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1224 1231
imp 1232 89
imp 1233 89
imp 1213 1234
imp 1235 89
imp 1236 89
imp 265 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1205 1245
all 1246
all 1247
imp 892 1248
all 1249
all 1250
all 1251
= 184 794
imp 1253 89
all 1254
imp 1255 89
imp 1256 963
all 1257
all 1258
* 893 5
s 1260
= 323 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 142
= 17 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
imp 1274 89
imp 1259 1275
imp 1276 89
imp 1277 89
imp 265 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 993 1039
imp 1286 1287
imp 147 1288
all 1289
all 1290
all 1291
all 1292
all 1293
* 462 1
= 1295 163
imp 1296 89
all 1297
imp 1298 89
imp 1299 1039
imp 1005 1300
all 1301
all 1302
all 1303
= 250 285
imp 1305 89
all 1306
imp 1307 89
v n10
* 5 1309
s 1310
+ 1311 1
= 1312 291
imp 1313 89
all 1314
imp 1315 89
+ 296 1310
= 142 1317
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1316 1322
imp 1323 89
imp 284 1324
imp 947 1325
all 1326
all 1327
imp 1328 982
imp 1329 89
imp 1330 89
imp 265 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 994
all 1340
* 285 1
= 1342 5
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
= 184 827
imp 1348 89
all 1349
imp 1350 89
imp 1351 1325
all 1352
all 1353
s 628
* 1355 5
s 1356
= 769 1357
imp 1358 89
all 1359
imp 1360 89
* 1 1357
+ 1362 127
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1361 1368
imp 1369 89
imp 1370 89
imp 1354 1371
imp 1372 89
imp 1373 89
imp 265 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 606
all 1383
= 143 17
imp 1385 89
all 1386
imp 1387 89
imp 1384 1388
imp 1388 1384
imp 1390 89
imp 1389 1391
imp 1392 89
imp 1347 1393
imp 1341 1394
imp 1005 1395
imp 1308 1396
all 1397
all 1398
all 1399
all 1400
all 1401
+ 285 1
= 1403 51
imp 1404 89
all 1405
imp 1406 89
imp 1407 942
= 127 0
imp 1409 942
imp 1256 1325
all 1411
all 1412
= 769 1261
imp 1414 89
all 1415
imp 1416 89
+ 1266 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 265 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
* 1 17
= 1438 142
imp 1439 89
imp 1437 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1409 89
= 1342 17
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1446 1451
imp 1308 1452
imp 1453 89
imp 1445 1454
imp 1455 89
imp 1456 89
imp 1410 1457
imp 1458 89
imp 1459 89
imp 1408 1460
imp 1461 89
imp 993 994
imp 1462 1463
all 1464
all 1465
all 1466
all 1467
all 1468
all 1463
imp 1022 1470
all 1471
all 1472
all 1473
all 1474
imp 1022 1013
all 1476
all 1477
all 1478
all 1479
imp 993 606
all 1481
imp 1022 1482
all 1483
all 1484
all 1485
all 1486
= 128 51
imp 1488 89
all 1489
imp 1490 89
imp 1491 940
= 0 0
imp 1493 940
= 64 0
imp 1495 89
imp 1149 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
= 250 127
imp 1502 89
all 1503
imp 1504 89
imp 1493 89
imp 1043 89
imp 1506 1507
imp 1505 1508
imp 1509 89
imp 1501 1510
imp 1511 89
imp 1512 89
imp 1494 1513
imp 1514 89
imp 1515 89
imp 1492 1516
imp 1517 89
imp 1518 940
all 1519
all 1520
all 1521
imp 1022 941
all 1523
all 1524
all 1525
all 1526
+ 621 1
= 1528 51
imp 1529 89
all 1530
imp 1531 89
imp 1532 1409
= 142 0
imp 1534 1409
v n11
* 5 1536
s 1537
+ 1538 1
= 1539 291
imp 1540 89
all 1541
imp 1542 89
+ 296 1537
= 142 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1550 89
imp 284 1551
imp 1351 1552
all 1553
all 1554
imp 1555 1371
imp 1556 89
imp 1557 89
imp 265 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
= 1150 285
imp 1567 89
imp 1566 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
= 250 621
imp 1574 89
all 1575
imp 1576 89
imp 1534 89
* 621 1
= 1579 127
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1578 1584
imp 1577 1585
imp 1586 89
imp 1573 1587
imp 1588 89
imp 1589 89
imp 1535 1590
imp 1591 89
imp 1592 89
imp 1533 1593
imp 1594 89
imp 1532 940
imp 1534 940
imp 947 1552
all 1598
all 1599
imp 1600 982
imp 1601 89
imp 1602 89
imp 265 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
= 64 285
imp 1612 89
imp 1611 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
= 1579 5
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1578 1623
imp 1577 1624
imp 1625 89
imp 1618 1626
imp 1627 89
imp 1628 89
imp 1597 1629
imp 1630 89
imp 1631 89
imp 1596 1632
imp 1633 89
= 127 5
imp 1634 1635
imp 1595 1636
all 1637
all 1638
all 1639
all 1640
all 1641
all 1642
imp 1039 89
imp 1025 206
all 1645
imp 1644 1646
all 1647
all 1648
imp 207 123
imp 1039 1650
all 1651
all 1652
= 48 5
imp 1654 89
all 1655
imp 1656 89
imp 1657 206
all 1658
imp 397 119
imp 1039 1660
all 1661
all 1662
= 59 51
imp 1664 89
all 1665
imp 1666 89
imp 1667 1092
all 1668
= 25 51
imp 1670 89
all 1671
imp 1672 89
imp 1673 1646
all 1674
all 1675
= 51 0
imp 1677 940
= 64 51
imp 1679 89
imp 1149 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1677 89
imp 1686 1507
imp 1505 1687
imp 1688 89
imp 1685 1689
imp 1690 89
imp 1691 89
imp 1678 1692
imp 1693 89
imp 1694 89
imp 1492 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 206
all 1701
all 1702
imp 1634 89
all 1704
imp 1705 89
= 1 17
imp 1706 1707
all 1708
imp 1022 1709
all 1710
all 1711
all 1712
all 1713
imp 231 89
all 1715
imp 1716 89
imp 1717 206
all 1718
imp 397 397
imp 102 1720
all 1721
imp 1722 89
imp 92 1723
imp 1724 89
imp 1725 89
imp 102 1726
imp 1727 89
all 1728
+ 69 1
= 1730 127
imp 1731 89
imp 532 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 361 1740
all 1741
all 1742
= 1 127
imp 942 1744
+ 370 5
= 1746 142
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 532 1751
imp 1752 89
imp 602 1753
imp 1754 89
imp 1745 1755
imp 1756 89
imp 1734 1757
all 1758
all 1759
all 1760
all 1761
imp 940 1707
+ 70 5
= 1764 127
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 349 1769
imp 1770 89
imp 332 1771
imp 1772 89
imp 1763 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
all 1778
all 1779
imp 525 397
imp 606 1781
all 1782
imp 1783 89
imp 397 1784
imp 1785 89
imp 1786 89
imp 525 1787
imp 1788 89
imp 606 397
imp 525 1790
all 1791
imp 1792 89
imp 525 1793
imp 1794 89
imp 1795 89
imp 397 1796
imp 1797 89
imp 1789 1798
all 1799
all 1800
all 1801
= 370 18
imp 1803 89
all 1804
imp 1805 89
imp 1806 1043
imp 374 1807
all 1808
all 1809
all 1810
imp 1806 374
imp 1043 1812
all 1813
all 1814
all 1815
+ 17 163
+ 0 370
= 1817 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 1039
all 1826
all 1827
* 285 5
+ 142 1829
+ 127 1342
= 1830 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
+ 127 1829
+ 17 1342
= 1839 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
= 1830 1840
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1847 1854
imp 1838 1855
all 1856
all 1857
all 1858
all 1859
* 142 5
+ 127 1861
+ 17 1006
= 1862 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
+ 17 1861
+ 127 1006
= 1871 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1870 1879
all 1880
all 1881
all 1882
= 1006 127
imp 1884 89
all 1885
imp 1886 89
imp 1870 1847
imp 1887 1888
all 1889
all 1890
all 1891
all 1892
imp 1039 1825
all 1894
all 1895
imp 481 397
imp 606 1897
all 1898
imp 1899 89
imp 606 1900
imp 1901 89
imp 1902 89
imp 525 1903
imp 1904 89
imp 525 1897
all 1906
imp 1907 89
imp 606 1908
imp 1909 89
imp 1910 89
imp 397 1911
imp 1912 89
imp 1905 1913
imp 1838 1914
all 1915
all 1916
all 1917
all 1918
= 7 142
imp 1920 89
all 1921
imp 1922 89
+ 462 1
= 1924 142
imp 1925 89
imp 1923 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 602 1931
imp 1932 89
imp 943 1933
imp 1934 89
imp 1734 1935
all 1936
all 1937
all 1938
all 1939
imp 940 206
imp 332 1737
imp 1942 89
imp 1941 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
all 1948
all 1949
= 769 285
imp 1951 89
all 1952
imp 1953 89
* 142 127
+ 1955 17
= 1956 285
imp 1957 89
imp 1954 1958
imp 1959 89
= 7 285
imp 1961 89
all 1962
imp 1963 89
+ 1861 1
= 1965 285
imp 1966 89
imp 1964 1967
imp 1968 89
= 17 1
imp 1970 89
imp 1635 1971
imp 1972 89
imp 1969 1973
imp 1960 1974
all 1975
all 1976
all 1977
all 1978
all 1979
all 1980
imp 1757 1734
imp 1935 1982
imp 602 1983
all 1984
all 1985
all 1986
all 1987
imp 1757 1731
imp 1935 1989
all 1990
all 1991
all 1992
all 1993
+ 142 370
= 1817 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 1775 2002
all 2003
all 2004
all 2005
= 5 17
imp 1409 2007
= 184 142
imp 2009 89
all 2010
imp 2011 89
+ 1006 17
= 2013 127
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2012 2018
imp 2019 89
imp 473 2020
imp 2021 89
imp 2008 2022
imp 2023 89
imp 481 1790
all 2025
imp 2026 89
imp 525 2027
imp 2028 89
imp 2029 89
imp 606 2030
imp 2031 89
imp 1913 2032
imp 2024 2033
all 2034
all 2035
all 2036
all 2037
imp 1789 89
all 2039
imp 2040 89
imp 488 2041
all 2042
all 2043
all 2044
all 2041
all 2046
imp 1039 1299
all 2048
all 2049
all 2050
= 370 285
imp 2052 89
all 2053
imp 2054 89
= 370 142
imp 2056 89
all 2057
imp 2058 89
= 59 621
imp 2060 89
all 2061
imp 2062 89
imp 481 606
imp 2063 2064
all 2065
imp 2066 89
imp 2059 2067
imp 2068 89
imp 2069 89
imp 2055 2070
imp 2071 89
* 17 285
= 59 2073
imp 2074 89
all 2075
imp 2076 89
* 17 142
= 59 2078
imp 2079 89
all 2080
imp 2081 89
* 17 127
= 59 2083
imp 2084 89
all 2085
imp 2086 89
imp 2082 2087
imp 2077 2088
imp 2072 2089
all 2090
all 2091
all 2092
all 2093
all 2094
imp 119 1039
all 2096
all 2097
imp 397 1092
imp 525 2099
all 2100
= 55 17
imp 2102 89
all 2103
imp 2104 89
imp 397 1667
imp 525 2106
all 2107
imp 2108 89
imp 97 2109
imp 2110 89
imp 2111 89
imp 2105 2112
imp 2113 89
imp 2101 2114
all 2115
all 2116
imp 525 1092
imp 397 2118
all 2119
= 59 462
imp 2121 89
all 2122
imp 2123 89
imp 2124 525
imp 525 2124
imp 2126 89
imp 2125 2127
imp 2128 89
imp 2120 2129
all 2130
all 2131
all 2132
imp 606 1092
imp 397 2134
all 2135
imp 2124 397
imp 397 2124
imp 2138 89
imp 2137 2139
imp 2140 89
imp 2136 2141
all 2142
all 2143
all 2144
imp 1092 89
imp 2146 1744
imp 606 2147
all 2148
imp 2149 89
imp 1505 2150
imp 2151 89
imp 374 89
imp 378 89
imp 1507 2154
imp 2153 2155
imp 2152 2156
all 2157
all 2158
all 2159
= 250 628
imp 2161 89
all 2162
imp 2163 89
= 59 794
imp 2165 89
all 2166
imp 2167 89
= 1 628
imp 2146 2169
imp 2168 2170
all 2171
imp 2172 89
imp 2164 2173
imp 2174 89
= 285 0
imp 2176 89
+ 628 1
= 2178 51
imp 2179 89
all 2180
imp 2181 89
imp 2182 1409
imp 2176 1409
v n12
* 5 2185
s 2186
+ 2187 1
= 2188 291
imp 2189 89
all 2190
imp 2191 89
+ 296 2186
= 142 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2192 2198
imp 2199 89
imp 284 2200
imp 1351 2201
all 2202
all 2203
imp 2204 1371
imp 2205 89
imp 2206 89
imp 265 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
= 1438 621
imp 2216 89
imp 2215 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
* 628 1
= 2223 17
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2177 2228
imp 2164 2229
imp 2230 89
imp 2222 2231
imp 2232 89
imp 2233 89
imp 2184 2234
imp 2235 89
imp 2236 89
imp 2183 2237
imp 2238 89
imp 2182 942
imp 1534 942
imp 1256 2201
all 2242
all 2243
imp 2244 1426
imp 2245 89
imp 2246 89
imp 265 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 1613
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
= 2223 5
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 1578 2265
imp 2164 2266
imp 2267 89
imp 2260 2268
imp 2269 89
imp 2270 89
imp 2241 2271
imp 2272 89
imp 2273 89
imp 2240 2274
imp 2275 89
+ 127 17
= 2277 0
imp 2182 2278
* 285 142
= 2280 0
imp 2281 2278
+ 827 794
= 184 2283
imp 2284 89
all 2285
imp 2286 89
imp 2287 2201
all 2288
all 2289
+ 628 621
s 2291
* 2292 5
s 2293
= 769 2294
imp 2295 89
all 2296
imp 2297 89
* 1 2294
+ 2299 127
= 17 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2298 2305
imp 2306 89
imp 2307 89
imp 2290 2308
imp 2309 89
imp 2310 89
imp 265 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
* 1 69
* 621 285
= 2320 2321
imp 2322 89
imp 2319 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2281 89
= 2223 69
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2329 2334
imp 2164 2335
imp 2336 89
imp 2328 2337
imp 2338 89
imp 2339 89
imp 2282 2340
imp 2341 89
imp 2342 89
imp 2279 2343
imp 2344 89
imp 2276 2345
imp 2239 2346
imp 1578 2347
imp 2177 2348
imp 2175 2349
all 2350
all 2351
all 2352
all 2353
all 2354
all 2355
all 2356
imp 940 89
imp 2281 1409
= 64 2321
imp 2360 89
imp 2215 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2329 2265
imp 2164 2367
imp 2368 89
imp 2366 2369
imp 2370 89
imp 2371 89
imp 2359 2372
imp 2373 89
imp 2374 89
imp 2183 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2176 942
= 64 621
imp 2382 89
imp 2255 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2177 2265
imp 2164 2389
imp 2390 89
imp 2388 2391
imp 2392 89
imp 2393 89
imp 2381 2394
imp 2395 89
imp 2396 89
imp 2240 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2182 940
imp 947 2201
all 2404
all 2405
imp 2406 982
imp 2407 89
imp 2408 89
imp 265 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 1613
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 2268
imp 2423 89
imp 2424 89
imp 1597 2425
imp 2426 89
imp 2427 89
imp 2403 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
= 17 8
imp 2433 2434
imp 2402 2435
imp 2380 2436
all 2437
all 2438
all 2439
imp 207 2440
imp 2358 2441
imp 2152 2442
all 2443
all 2444
all 2445
imp 892 361
all 2447
all 2448
imp 361 2449
all 2450
= 184 1355
imp 2452 89
all 2453
imp 2454 89
imp 2455 1135
all 2456
all 2457
s 667
* 2459 5
s 2460
= 769 2461
imp 2462 89
all 2463
imp 2464 89
* 1 2461
+ 2466 127
= 17 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2465 2472
imp 2473 89
imp 2474 89
imp 2458 2475
imp 2476 89
imp 2477 89
imp 265 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
* 5 127
= 1 2487
imp 2486 2488
imp 1185 2489
all 2490
all 2491
all 2492
all 2493
imp 1518 89
all 2495
imp 2496 89
imp 2497 206
all 2498
all 2499
* 5 0
s 2501
+ 2502 1
= 2503 291
imp 2504 89
all 2505
imp 2506 89
+ 296 2501
= 142 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2507 2513
imp 2514 89
imp 284 2515
imp 897 2516
all 2517
all 2518
imp 2519 1108
imp 2520 89
imp 2521 89
imp 265 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 206
all 2531
all 2532
imp 966 1174
imp 2534 89
imp 2535 89
imp 265 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2417 995
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 1005 2265
imp 2164 2550
imp 2551 89
imp 2549 2552
imp 2553 89
imp 2554 89
imp 943 2555
imp 2556 89
imp 2557 89
imp 2403 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
= 1 2083
imp 2563 2564
imp 2544 2565
all 2566
all 2567
all 2568
imp 1025 2569
imp 2152 2570
all 2571
all 2572
all 2573
+ 667 1
= 2575 1261
imp 2576 89
all 2577
imp 2578 89
+ 1266 285
= 17 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2579 2585
imp 2586 89
imp 2587 89
imp 1259 2588
imp 2589 89
imp 2590 89
imp 265 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
= 64 142
imp 2600 89
imp 2255 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 1446 2265
imp 2164 2607
imp 2608 89
imp 2606 2609
imp 2610 89
imp 2611 89
imp 1410 2612
imp 2613 89
imp 2614 89
imp 2240 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2176 940
imp 2417 2383
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 2391
imp 2627 89
imp 2628 89
imp 2621 2629
imp 2630 89
imp 2631 89
imp 2403 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
= 5 370
imp 2637 2638
imp 2620 2639
imp 2599 2640
all 2641
all 2642
all 2643
imp 2152 2644
all 2645
all 2646
all 2647
= 250 17
imp 2649 89
all 2650
imp 2651 89
imp 2146 1707
imp 525 2653
all 2654
imp 2655 89
imp 2652 2656
imp 2657 89
= 250 5
imp 2659 89
all 2660
imp 2661 89
= 1 5
imp 2146 2663
imp 397 2664
all 2665
imp 2666 89
imp 2662 2667
imp 2668 89
imp 1039 119
imp 2096 89
imp 2670 2671
imp 2672 89
imp 2669 2673
imp 2658 2674
all 2675
all 2676
imp 202 1646
imp 2669 2678
imp 2658 2679
all 2680
all 2681
imp 2637 89
all 2683
+ 794 1
= 2685 51
imp 2686 89
all 2687
imp 2688 89
imp 2689 940
v n13
* 5 2691
s 2692
+ 2693 1
= 2694 291
imp 2695 89
all 2696
imp 2697 89
+ 296 2692
= 142 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 2698 2704
imp 2705 89
imp 284 2706
imp 947 2707
all 2708
all 2709
imp 2710 982
imp 2711 89
imp 2712 89
imp 265 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 995
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
= 250 794
imp 2727 89
all 2728
imp 2729 89
* 794 1
= 2731 5
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 1005 2736
imp 2730 2737
imp 2738 89
imp 2726 2739
imp 2740 89
imp 2741 89
imp 943 2742
imp 2743 89
imp 2744 89
imp 2690 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
hyp
spec 1029 142 2754
spec 2753 127 2755
= 1861 1
* 127 0
mul0 127
law 2759
= 1861 1006
= 621 0
imp 2762 940
= 64 628
imp 2764 89
imp 2721 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2762 89
imp 2771 2736
imp 2730 2772
imp 2773 89
imp 2770 2774
imp 2775 89
imp 2776 89
imp 2763 2777
imp 2778 89
imp 2779 89
imp 2690 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 206
= 285 142
imp 2787 89
= 1 285
imp 2146 2789
imp 2063 2790
all 2791
imp 2792 89
imp 1308 2793
imp 2794 89
= 59 628
imp 2796 89
all 2797
imp 2798 89
= 1 621
imp 2146 2800
imp 2799 2801
all 2802
imp 2803 89
imp 1577 2804
imp 2805 89
= 621 1
imp 2807 89
+ 827 1
= 2809 51
imp 2810 89
all 2811
imp 2812 89
imp 2813 940
v n14
* 5 2815
s 2816
+ 2817 1
= 2818 291
imp 2819 89
all 2820
imp 2821 89
+ 296 2816
= 142 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2822 2828
imp 2829 89
imp 284 2830
imp 947 2831
all 2832
all 2833
imp 2834 982
imp 2835 89
imp 2836 89
imp 265 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 995
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
= 250 827
imp 2851 89
all 2852
imp 2853 89
* 827 1
= 2855 5
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 1005 2860
imp 2854 2861
imp 2862 89
imp 2850 2863
imp 2864 89
imp 2865 89
imp 943 2866
imp 2867 89
imp 2868 89
imp 2814 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 206
all 2875
imp 2808 2876
imp 2669 2877
imp 2175 2878
spec 2681 285 2754
spec 2879 142 2880
mp 2806 2881 2754
mp 2795 2882 2754
mp 2788 2883 2754
spec 2786 1 2884
mp 2637 2885 2754
refl 370
law 2887
subst 2761 1 0 2886 2888
subst 2757 2758 0 2760 2889
+ 893 1
= 2891 1357
imp 2892 89
all 2893
imp 2894 89
+ 1362 621
= 17 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2895 2901
imp 2902 89
imp 2903 89
imp 1354 2904
imp 2905 89
imp 2906 89
imp 265 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2689 1409
imp 1351 2707
all 2917
all 2918
imp 2919 1371
imp 2920 89
imp 2921 89
imp 265 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 1613
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 1578 2736
imp 2730 2936
imp 2937 89
imp 2935 2938
imp 2939 89
imp 2940 89
imp 1535 2941
imp 2942 89
imp 2943 89
imp 2916 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
= 17 1006
imp 2785 2950
imp 2949 2951
imp 2915 2952
= 184 1309
imp 2954 89
all 2955
imp 2956 89
imp 2957 1552
all 2958
all 2959
+ 1355 1
s 794
* 2962 5
s 2963
= 2961 2964
imp 2965 89
all 2966
imp 2967 89
* 1 2964
+ 2969 628
= 17 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2968 2975
imp 2976 89
imp 2977 89
imp 2960 2978
imp 2979 89
imp 2980 89
imp 265 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2813 942
imp 1256 2831
all 2991
all 2992
imp 2993 1426
imp 2994 89
imp 2995 89
imp 265 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 2383
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 2177 2860
imp 2854 3010
imp 3011 89
imp 3009 3012
imp 3013 89
imp 3014 89
imp 2381 3015
imp 3016 89
imp 3017 89
imp 2990 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
= 628 0
imp 3024 940
= 64 794
imp 3026 89
imp 2845 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3024 89
imp 3033 2860
imp 2854 3034
imp 3035 89
imp 3032 3036
imp 3037 89
imp 3038 89
imp 3025 3039
imp 3040 89
imp 3041 89
imp 2814 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
= 5 1342
imp 3047 3048
imp 3023 3049
imp 2989 3050
all 3051
= 184 1536
imp 3053 89
all 3054
imp 3055 89
imp 3056 2201
all 3057
all 3058
s 827
* 3060 5
s 3061
= 2575 3062
imp 3063 89
all 3064
imp 3065 89
* 1 3062
+ 3067 285
= 17 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3066 3073
imp 3074 89
imp 3075 89
imp 3059 3076
imp 3077 89
imp 3078 89
imp 265 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
+ 1309 1
= 3088 51
imp 3089 89
all 3090
imp 3091 89
imp 3092 942
v n15
* 5 3094
s 3095
+ 3096 1
= 3097 291
imp 3098 89
all 3099
imp 3100 89
+ 296 3095
= 142 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3101 3107
imp 3108 89
imp 284 3109
imp 1256 3110
all 3111
all 3112
imp 3113 1426
imp 3114 89
imp 3115 89
imp 265 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 2601
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
= 250 1309
imp 3130 89
all 3131
imp 3132 89
* 1309 1
= 3134 5
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 1446 3139
imp 3133 3140
imp 3141 89
imp 3129 3142
imp 3143 89
imp 3144 89
imp 1410 3145
imp 3146 89
imp 3147 89
imp 3093 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3092 940
= 794 0
imp 3155 940
imp 947 3110
all 3157
all 3158
imp 3159 982
imp 3160 89
imp 3161 89
imp 265 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
= 64 827
imp 3171 89
imp 3170 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3155 89
imp 3178 3139
imp 3133 3179
imp 3180 89
imp 3177 3181
imp 3182 89
imp 3183 89
imp 3156 3184
imp 3185 89
imp 3186 89
imp 3154 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
= 5 1579
imp 3192 3193
imp 3153 3194
imp 3087 3195
all 3196
all 3197
imp 1256 2707
all 3199
all 3200
imp 3201 2588
imp 3202 89
imp 3203 89
imp 265 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
+ 1536 1
= 3213 51
imp 3214 89
all 3215
imp 3216 89
imp 3217 942
v n16
* 5 3219
s 3220
+ 3221 1
= 3222 291
imp 3223 89
all 3224
imp 3225 89
+ 296 3220
= 142 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3226 3232
imp 3233 89
imp 284 3234
imp 1256 3235
all 3236
all 3237
imp 3238 1426
imp 3239 89
imp 3240 89
imp 265 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 2601
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
= 250 1536
imp 3255 89
all 3256
imp 3257 89
* 1536 1
= 3259 5
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 1446 3264
imp 3258 3265
imp 3266 89
imp 3254 3267
imp 3268 89
imp 3269 89
imp 1410 3270
imp 3271 89
imp 3272 89
imp 3218 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3217 940
= 827 0
imp 3280 940
imp 947 3235
all 3282
all 3283
imp 3284 982
imp 3285 89
imp 3286 89
imp 265 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
= 64 1309
imp 3296 89
imp 3295 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3280 89
imp 3303 3264
imp 3258 3304
imp 3305 89
imp 3302 3306
imp 3307 89
imp 3308 89
imp 3281 3309
imp 3310 89
imp 3311 89
imp 3279 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 2638
imp 3278 3318
imp 3212 3319
all 3320
all 3321
all 3322
imp 2175 3323
= 59 827
imp 3325 89
all 3326
imp 3327 89
= 1 794
imp 2146 3329
imp 3328 3330
all 3331
imp 3332 89
imp 2730 3333
imp 3334 89
+ 2185 1
= 3336 51
imp 3337 89
all 3338
imp 3339 89
imp 3340 942
v n17
* 5 3342
s 3343
+ 3344 1
= 3345 291
imp 3346 89
all 3347
imp 3348 89
+ 296 3343
= 142 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3349 3355
imp 3356 89
imp 284 3357
imp 1256 3358
all 3359
all 3360
imp 3361 1426
imp 3362 89
imp 3363 89
imp 265 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 2601
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
= 250 2185
imp 3378 89
all 3379
imp 3380 89
* 2185 1
= 3382 5
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 1446 3387
imp 3381 3388
imp 3389 89
imp 3377 3390
imp 3391 89
imp 3392 89
imp 1410 3393
imp 3394 89
imp 3395 89
imp 3341 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3340 940
imp 947 3358
all 3403
all 3404
imp 3405 982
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
imp 3416 2383
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 2177 3387
imp 3381 3422
imp 3423 89
imp 3421 3424
imp 3425 89
imp 3426 89
imp 2621 3427
imp 3428 89
imp 3429 89
imp 3402 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 2638
imp 3401 3436
imp 2599 3437
all 3438
all 3439
all 3440
imp 3335 3441
all 3442
spec 2647 285 2754
spec 3443 142 3444
spec 3324 127 3445
mp 2806 3446 2754
spec 3198 17 3447
spec 3052 5 3448
spec 2953 1 3449
mp 2599 3450 2754
mp 2620 3451 2754
mp 2637 3452 2754
subst 1970 370 0 2890 3453
mp 940 2754 3454
intro 3455
gen 3456
mp 2684 2756 3457
intro 3458
dne 3459
intro 3460
intro 3461
gen 3462
gen 3463
intro 3464
intro 3465
intro 3466
gen 3467
gen 3468
gen 3469
intro 3470
imp 1407 940
imp 1339 995
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 1005 1347
imp 1308 3478
imp 3479 89
imp 3477 3480
imp 3481 89
imp 3482 89
imp 943 3483
imp 3484 89
imp 3485 89
imp 3472 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 206
all 3492
imp 1507 3493
spec 1648 5 2754
spec 3494 1 3495
imp 1043 1970
imp 1970 1043
imp 3498 89
imp 3497 3499
imp 3500 89
imp 2669 3501
imp 2152 3502
spec 2676 5 2754
spec 3503 1 3504
mp 2658 3505 2754
mp 2669 3506 2754
mp 2670 2754 2754
intro 3508
intro 3509
mp 2672 3507 3510
intro 3511
dne 3512
mp 1039 3513 2754
mp 119 2754 3514
intro 3515
mp 1644 3496 3516
intro 3517
intro 3518
intro 3519
gen 3520
gen 3521
mp 2682 3471 3522
intro 3523
= 5 51
imp 3525 89
mp 2666 2754 2754
intro 3527
intro 3528
mp 2668 2754 3529
intro 3530
dne 3531
spec 2665 5 3532
mp 1039 3533 2754
= 51 5
= 51 1
imp 3536 89
imp 2662 3537
spec 204 51 2754
spec 3538 5 3539
mp 2652 2754 2754
intro 3541
intro 3542
mp 2657 2754 3543
intro 3544
dne 3545
mp 2652 3540 3546
refl 5
law 3548
subst 1707 5 51 2754 3549
mp 3535 3547 3550
intro 3551
mp 3526 3534 3552
intro 3553
mp 2670 2754 3554
spec 92 5 2754
subst 1043 5 1 2754 3556
intro 3557
mp 2096 3555 3558
intro 3559
intro 3560
intro 3561
gen 3562
gen 3563
mp 2677 3524 3564
intro 3565
imp 2721 1613
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 2938
imp 3572 89
imp 3573 89
imp 1597 3574
imp 3575 89
imp 3576 89
imp 2690 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
= 1 1861
imp 3582 3583
imp 2915 3584
= 323 2964
imp 3586 89
all 3587
imp 3588 89
+ 2969 142
= 17 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3589 3595
imp 3596 89
imp 3597 89
imp 2960 3598
imp 3599 89
imp 3600 89
imp 265 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
* 285 17
= 1 3610
imp 2874 3611
imp 3609 3612
all 3613
imp 2406 1174
imp 3615 89
imp 3616 89
imp 265 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3170 995
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 1005 3139
imp 3133 3631
imp 3632 89
imp 3630 3633
imp 3634 89
imp 3635 89
imp 943 3636
imp 3637 89
imp 3638 89
imp 3154 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 2564
imp 3625 3645
all 3646
all 3647
imp 2710 1174
imp 3649 89
imp 3650 89
imp 265 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3295 995
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 1005 3264
imp 3258 3665
imp 3666 89
imp 3664 3667
imp 3668 89
imp 3669 89
imp 943 3670
imp 3671 89
imp 3672 89
imp 3279 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 2564
imp 3659 3679
all 3680
all 3681
all 3682
imp 2785 3683
imp 2175 3684
imp 3416 995
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 1005 3387
imp 3381 3691
imp 3692 89
imp 3690 3693
imp 3694 89
imp 3695 89
imp 943 3696
imp 3697 89
imp 3698 89
imp 3402 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 2564
imp 2544 3705
all 3706
all 3707
all 3708
imp 2874 3709
imp 3335 3710
all 3711
spec 2573 285 2754
spec 3712 142 3713
spec 3685 1 3714
mp 2806 3715 2754
mp 2637 3716 2754
spec 3648 127 3717
spec 3614 17 3718
spec 3585 5 3719
mp 2599 3720 2754
mp 2620 3721 2754
intro 3722
intro 3723
intro 3724
gen 3725
gen 3726
gen 3727
intro 3728
gen 3729
gen 3730
gen 3731
mp 2648 3566 3732
intro 3733
imp 2455 963
all 3735
all 3736
= 323 2461
imp 3738 89
all 3739
imp 3740 89
+ 2466 142
= 17 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3741 3747
imp 3748 89
imp 3749 89
imp 3737 3750
imp 3751 89
imp 3752 89
imp 265 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
= 1 270
imp 2563 3762
imp 3761 3763
all 3764
all 3765
imp 2568 3766
all 3767
imp 269 1135
all 3769
all 3770
= 323 252
imp 3772 89
all 3773
imp 3774 89
+ 257 142
= 17 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3775 3781
imp 3782 89
imp 3783 89
imp 3771 3784
imp 3785 89
imp 3786 89
imp 265 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 1611 995
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 1005 1623
imp 1577 3801
imp 3802 89
imp 3800 3803
imp 3804 89
imp 3805 89
imp 943 3806
imp 3807 89
imp 3808 89
imp 1596 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
* 0 17
= 1 3815
imp 3814 3816
imp 3795 3817
all 3818
all 3819
ind 2568
* 0 127
= 1 3822
spec 49 17 2754
refl 3815
law 3825
subst 3823 3815 0 3824 3826
imp 1611 1680
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 1686 1623
imp 1577 3833
imp 3834 89
imp 3832 3835
imp 3836 89
imp 3837 89
imp 1678 3838
imp 3839 89
imp 3840 89
imp 1596 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 2417 1680
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 1686 2265
imp 2164 3852
imp 3853 89
imp 3851 3854
imp 3855 89
imp 3856 89
imp 1678 3857
imp 3858 89
imp 3859 89
imp 2403 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 206
spec 1702 142 2754
spec 3866 1 3867
imp 940 942
= 64 17
imp 3870 89
imp 2255 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 2358 2265
imp 2164 3877
imp 3878 89
imp 3876 3879
imp 3880 89
imp 3881 89
imp 3869 3882
imp 3883 89
imp 3884 89
imp 2240 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 269 963
all 3891
all 3892
imp 3893 1080
imp 3894 89
imp 3895 89
imp 265 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 1092
spec 1094 127 2754
spec 3905 5 3906
mp 3795 3907 2754
subst 3890 5 51 3908 2754
mp 3846 3868 3909
subst 119 0 3815 3827 3910
intro 3911
intro 3912
gen 3913
gen 3914
mp 3820 3821 3915
imp 1437 89
all 3917
imp 787 1552
all 3919
all 3920
imp 3921 881
imp 3922 89
imp 3923 89
imp 265 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
spec 1034 142 2754
spec 3935 17 3936
= 5 536
imp 2874 89
all 3939
imp 3644 89
all 3941
imp 3942 89
spec 1029 621 2754
spec 3943 1 3944
* 322 285
= 17 3946
= 127 1
+ 1 285
+ 5 621
= 3950 1
* 142 285
+ 3952 285
* 667 621
= 1 3954
= 3954 1
+ 51 142
* 3957 285
+ 51 285
* 3959 621
= 3960 1
+ 285 3952
+ 1 621
= 1528 3963
spec 15 285 2754
spec 3964 3952 3965
* 51 285
+ 3967 3952
* 51 621
* 285 621
+ 3969 3970
+ 1 3970
= 3971 3972
spec 56 285 2754
refl 3968
law 3975
subst 3973 3967 285 3974 3976
* 3959 1
+ 55 1342
= 3978 3979
+ 51 5
* 3981 1
+ 55 59
= 3982 3983
all 3984
spec 80 51 2754
spec 3985 142 3986
spec 3980 285 3987
subst 3961 3968 3962 3977 3988
subst 3961 3962 3953 3966 3989
* 1 621
= 3954 3991
= 667 1
+ 142 51
= 1403 3949
spec 15 142 2754
spec 3995 51 3996
+ 285 51
= 1 3998
= 3998 1
+ 142 0
s 4001
+ 285 0
s 4003
= 4004 208
add0 142
law 4006
refl 4002
law 4008
subst 4005 4001 142 4007 4009
addS 142 0
law 4011
subst 4000 4002 322 4010 4012
refl 3994
law 4014
subst 3999 3994 322 4013 4015
subst 3993 3994 3957 3997 4016
refl 3946
law 4018
subst 3992 322 3957 4017 4019
subst 3956 3958 3953 3990 4020
subst 3955 3946 3953 4021 4019
= 3950 3963
= 323 1357
imp 4024 89
all 4025
imp 4026 89
+ 1362 142
= 17 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4027 4033
imp 4034 89
imp 4035 89
imp 1555 4036
imp 4037 89
imp 4038 89
imp 265 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 2957 2201
all 4048
all 4049
= 2575 2964
imp 4051 89
all 4052
imp 4053 89
+ 2969 285
= 17 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4054 4060
imp 4061 89
imp 4062 89
imp 4050 4063
imp 4064 89
imp 4065 89
imp 265 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 1409 940
imp 3170 2601
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 3142
imp 4081 89
imp 4082 89
imp 4075 4083
imp 4084 89
imp 4085 89
imp 3154 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
= 1 3970
imp 4091 4092
imp 4074 4093
imp 3056 2707
all 4095
all 4096
= 323 3062
imp 4098 89
all 4099
imp 4100 89
+ 3067 142
= 17 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4101 4107
imp 4108 89
imp 4109 89
imp 4097 4110
imp 4111 89
imp 4112 89
imp 265 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
* 621 628
= 1 4122
imp 3678 4123
imp 4121 4124
all 4125
spec 4126 5 2754
spec 4094 1 4127
mp 4047 4128 2754
mp 2874 4129 2754
refl 3949
law 4131
subst 4023 1 3952 4130 4132
subst 3951 3953 3946 4022 4133
imp 2813 2762
imp 3024 2762
= 184 2185
imp 4137 89
all 4138
imp 4139 89
imp 4140 2831
all 4141
all 4142
s 1309
* 4144 5
s 4145
= 769 4146
imp 4147 89
all 4148
imp 4149 89
* 1 4146
+ 4151 127
= 17 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 4150 4157
imp 4158 89
imp 4159 89
imp 4143 4160
imp 4161 89
imp 4162 89
imp 265 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 3027
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 3036
imp 4177 89
imp 4178 89
imp 4136 4179
imp 4180 89
imp 4181 89
imp 4135 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 2813 1409
* 17 628
= 4189 0
imp 4190 1409
imp 1351 2831
all 4192
all 4193
imp 4194 1371
imp 4195 89
imp 4196 89
imp 265 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
* 127 794
= 64 4206
imp 4207 89
imp 4205 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4190 89
imp 4214 2860
imp 2854 4215
imp 4216 89
imp 4213 4217
imp 4218 89
imp 4219 89
imp 4191 4220
imp 4221 89
imp 4222 89
imp 4188 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 3092 1534
= 4206 0
imp 4230 1534
imp 2957 3110
all 4232
all 4233
= 769 2964
imp 4235 89
all 4236
imp 4237 89
+ 2969 127
= 17 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4238 4244
imp 4245 89
imp 4246 89
imp 4234 4247
imp 4248 89
imp 4249 89
imp 265 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
* 142 827
= 64 4259
imp 4260 89
imp 4258 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4230 89
imp 4267 3139
imp 3133 4268
imp 4269 89
imp 4266 4270
imp 4271 89
imp 4272 89
imp 4231 4273
imp 4274 89
imp 4275 89
imp 4229 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
= 127 8
imp 3192 4282
imp 3153 4283
imp 4281 4284
imp 3217 2176
= 4259 0
imp 4287 2176
imp 3056 3235
all 4289
all 4290
= 769 3062
imp 4292 89
all 4293
imp 4294 89
+ 3067 127
= 17 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4295 4301
imp 4302 89
imp 4303 89
imp 4291 4304
imp 4305 89
imp 4306 89
imp 265 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
* 285 1309
= 64 4316
imp 4317 89
imp 4315 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4287 89
imp 4324 3264
imp 3258 4325
imp 4326 89
imp 4323 4327
imp 4328 89
imp 4329 89
imp 4288 4330
imp 4331 89
imp 4332 89
imp 4286 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 3249 1613
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 1578 3264
imp 3258 4344
imp 4345 89
imp 4343 4346
imp 4347 89
imp 4348 89
imp 2241 4349
imp 4350 89
imp 4351 89
imp 3218 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
= 142 8
imp 3317 4358
imp 4357 4359
imp 4338 4360
all 4361
imp 3340 1409
= 4316 0
imp 4364 1409
imp 1351 3358
all 4366
all 4367
imp 4368 1371
imp 4369 89
imp 4370 89
imp 265 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
* 621 1536
= 64 4380
imp 4381 89
imp 4379 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4364 89
imp 4388 3387
imp 3381 4389
imp 4390 89
imp 4387 4391
imp 4392 89
imp 4393 89
imp 4365 4394
imp 4395 89
imp 4396 89
imp 4363 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 3372 2383
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 3424
imp 4408 89
imp 4409 89
imp 2381 4410
imp 4411 89
imp 4412 89
imp 3341 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
= 1309 0
imp 4419 940
= 64 1536
imp 4421 89
imp 3416 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4419 89
imp 4428 3387
imp 3381 4429
imp 4430 89
imp 4427 4431
imp 4432 89
imp 4433 89
imp 4420 4434
imp 4435 89
imp 4436 89
imp 3402 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 2434
imp 4418 4443
imp 4402 4444
all 4445
all 4446
= 59 1309
imp 4448 89
all 4449
imp 4450 89
= 1 827
imp 2146 4452
imp 4451 4453
all 4454
imp 4455 89
imp 2854 4456
imp 4457 89
+ 2691 1
= 4459 51
imp 4460 89
all 4461
imp 4462 89
imp 4463 1409
* 621 142
= 4465 0
imp 4466 1409
v n18
* 5 4468
s 4469
+ 4470 1
= 4471 291
imp 4472 89
all 4473
imp 4474 89
+ 296 4469
= 142 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4475 4481
imp 4482 89
imp 284 4483
imp 1351 4484
all 4485
all 4486
imp 4487 1371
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
* 628 285
= 64 4499
imp 4500 89
imp 4498 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
= 250 2691
imp 4507 89
all 4508
imp 4509 89
imp 4466 89
* 2691 1
= 4512 5
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4511 4517
imp 4510 4518
imp 4519 89
imp 4506 4520
imp 4521 89
imp 4522 89
imp 4467 4523
imp 4524 89
imp 4525 89
imp 4464 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4463 942
imp 2762 942
imp 1256 4484
all 4534
all 4535
imp 4536 1426
imp 4537 89
imp 4538 89
imp 265 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 2765
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 2771 4517
imp 4510 4553
imp 4554 89
imp 4552 4555
imp 4556 89
imp 4557 89
imp 4533 4558
imp 4559 89
imp 4560 89
imp 4532 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4463 940
imp 947 4484
all 4568
all 4569
imp 4570 982
imp 4571 89
imp 4572 89
imp 265 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 1613
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 1578 4517
imp 4510 4587
imp 4588 89
imp 4586 4589
imp 4590 89
imp 4591 89
imp 1597 4592
imp 4593 89
imp 4594 89
imp 4567 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 2434
imp 4566 4601
imp 4531 4602
all 4603
all 4604
all 4605
imp 207 4606
imp 1005 4607
imp 4458 4608
= 59 1536
imp 4610 89
all 4611
imp 4612 89
= 1 1309
imp 2146 4614
imp 4613 4615
all 4616
imp 4617 89
imp 3133 4618
imp 4619 89
+ 2815 1
= 4621 51
imp 4622 89
all 4623
imp 4624 89
imp 4625 1409
v n19
* 5 4627
s 4628
+ 4629 1
= 4630 291
imp 4631 89
all 4632
imp 4633 89
+ 296 4628
= 142 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4634 4640
imp 4641 89
imp 284 4642
imp 1351 4643
all 4644
all 4645
imp 4646 1371
imp 4647 89
imp 4648 89
imp 265 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 2361
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
= 250 2815
imp 4663 89
all 4664
imp 4665 89
* 2815 1
= 4667 5
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 2329 4672
imp 4666 4673
imp 4674 89
imp 4662 4675
imp 4676 89
imp 4677 89
imp 2359 4678
imp 4679 89
imp 4680 89
imp 4626 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4625 942
imp 1256 4643
all 4688
all 4689
imp 4690 1426
imp 4691 89
imp 4692 89
imp 265 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 2383
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 2177 4672
imp 4666 4707
imp 4708 89
imp 4706 4709
imp 4710 89
imp 4711 89
imp 2381 4712
imp 4713 89
imp 4714 89
imp 4687 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4625 940
imp 947 4643
all 4722
all 4723
imp 4724 982
imp 4725 89
imp 4726 89
imp 265 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 1613
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 1578 4672
imp 4666 4741
imp 4742 89
imp 4740 4743
imp 4744 89
imp 4745 89
imp 1597 4746
imp 4747 89
imp 4748 89
imp 4721 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 2434
imp 4720 4755
imp 4686 4756
all 4757
all 4758
all 4759
imp 207 4760
imp 2358 4761
imp 4620 4762
all 4763
spec 2445 628 2754
spec 4764 5 4765
spec 4609 621 4766
mp 3335 4767 2754
= 0 5
= 0 1
imp 4770 89
imp 361 4771
spec 204 0 2754
spec 4772 5 4773
imp 4050 4247
imp 4775 89
imp 4776 89
imp 265 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 361
imp 787 2707
all 4787
all 4788
imp 4789 881
imp 4790 89
imp 4791 89
imp 265 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 361
all 4801
= 328 628
imp 4803 89
all 4804
imp 4805 89
spec 2450 621 2754
= 0 621
imp 4808 89
= 2 628
imp 4810 89
all 4811
imp 4812 89
imp 4771 361
imp 112 4814
spec 225 0 2754
spec 4815 621 4816
spec 112 621 2754
mp 4813 4817 4818
refl 0
law 4820
subst 206 0 621 2754 4821
mp 2762 2754 4822
intro 4823
mp 4809 4819 4824
mp 4806 4807 4825
spec 4802 142 4826
spec 4786 5 4827
mp 4047 4828 2754
mp 332 4774 4829
subst 1707 5 0 2754 3549
mp 4769 4830 4831
intro 4832
mp 2358 4768 4833
mp 2771 4834 2754
spec 4447 17 4835
spec 4362 1 4836
spec 4285 285 4837
imp 940 1534
imp 4258 3871
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 2358 3139
imp 3133 4845
imp 4846 89
imp 4844 4847
imp 4848 89
imp 4849 89
imp 4839 4850
imp 4851 89
imp 4852 89
imp 4229 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
= 184 3060
imp 4859 89
all 4860
imp 4861 89
imp 4862 1552
all 4863
all 4864
s 1355
* 4866 5
s 4867
= 2891 4868
imp 4869 89
all 4870
imp 4871 89
* 1 4868
+ 4873 621
= 17 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4872 4879
imp 4880 89
imp 4881 89
imp 4865 4882
imp 4883 89
imp 4884 89
imp 265 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
= 184 4144
imp 4894 89
all 4895
imp 4896 89
imp 4897 2201
all 4898
all 4899
s 2962
* 4901 5
s 4902
= 769 4903
imp 4904 89
all 4905
imp 4906 89
* 1 4903
+ 4908 127
= 17 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4907 4914
imp 4915 89
imp 4916 89
imp 4900 4917
imp 4918 89
imp 4919 89
imp 265 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
= 1 4189
imp 4928 4929
imp 4074 4930
s 1536
= 184 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 2707
all 4937
all 4938
s 3060
* 4940 5
s 4941
= 769 4942
imp 4943 89
all 4944
imp 4945 89
* 1 4942
+ 4947 127
= 17 4948
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4946 4953
imp 4954 89
imp 4955 89
imp 4939 4956
imp 4957 89
imp 4958 89
imp 265 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
= 1 1120
imp 4967 4968
imp 4121 4969
all 4970
imp 2834 1174
imp 4972 89
imp 4973 89
imp 265 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 2455 2831
all 4983
all 4984
imp 4985 2475
imp 4986 89
imp 4987 89
imp 265 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
= 1 948
imp 4996 4997
imp 4982 4998
all 4999
all 5000
spec 2493 621 2754
spec 5001 142 5002
spec 4971 5 5003
spec 4931 127 5004
mp 4047 5005 2754
mp 4893 5006 2754
subst 4858 127 1049 5007 2754
mp 4228 4838 5008
mp 2874 5009 2754
mp 4187 5010 2754
subst 3948 3949 3946 4134 5011
mp 3947 2754 5012
intro 5013
gen 5014
mp 3940 3945 5015
intro 5016
dne 5017
mp 3938 2754 5018
intro 5019
gen 5020
mp 3918 3937 5021
intro 5022
dne 5023
mp 3762 2754 5024
intro 5025
* 183 0
* 412 0
= 5028 417
= 1 142
imp 2182 1534
imp 1493 1534
imp 4785 1496
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 1506 2265
imp 2164 5038
imp 5039 89
imp 5037 5040
imp 5041 89
imp 5042 89
imp 5032 5043
imp 5044 89
imp 5045 89
imp 5031 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 2721 1496
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 1506 2736
imp 2730 5057
imp 5058 89
imp 5056 5059
imp 5060 89
imp 5061 89
imp 1494 5062
imp 5063 89
imp 5064 89
imp 2690 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 206
spec 2499 285 2754
spec 5071 127 5072
imp 2689 2176
imp 940 2176
imp 4097 4304
imp 5076 89
imp 5077 89
imp 265 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 3871
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 2358 2736
imp 2730 5092
imp 5093 89
imp 5091 5094
imp 5095 89
imp 5096 89
imp 5075 5097
imp 5098 89
imp 5099 89
imp 5074 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
subst 5105 142 0 2754 2754
mp 5051 5073 5106
refl 127
law 5108
subst 5030 127 0 5107 5109
refl 5027
law 5111
subst 5029 0 127 5110 5112
= 1 5028
= 5028 1
+ 51 17
* 5116 0
mul0 5116
law 5118
* 1 0
= 5028 5120
= 412 1
+ 17 51
+ 1 127
= 128 5124
spec 15 17 2754
spec 5125 51 5126
+ 127 51
= 1 5128
= 5128 1
+ 17 0
s 5131
+ 127 0
s 5133
= 5134 208
add0 17
law 5136
refl 5132
law 5138
subst 5135 5131 17 5137 5139
addS 17 0
law 5141
subst 5130 5132 183 5140 5142
refl 5123
law 5144
subst 5129 5123 183 5143 5145
subst 5122 5123 5116 5127 5146
subst 5121 183 5116 5147 5112
subst 5115 5117 0 5119 5148
subst 5114 5027 0 5149 5112
subst 4770 5027 270 5113 5150
imp 2417 1496
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 5040
imp 5157 89
imp 5158 89
imp 1494 5159
imp 5160 89
imp 5161 89
imp 2403 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
spec 5071 1 5072
imp 2689 942
imp 3201 1426
imp 5170 89
imp 5171 89
imp 265 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 3871
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 5094
imp 5186 89
imp 5187 89
imp 3869 5188
imp 5189 89
imp 5190 89
imp 5169 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 2455 2516
all 5197
all 5198
imp 5199 3750
imp 5200 89
imp 5201 89
imp 265 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
= 184 2962
imp 5211 89
all 5212
imp 5213 89
imp 5214 2516
all 5215
all 5216
s 893
* 5218 5
s 5219
= 769 5220
imp 5221 89
all 5222
imp 5223 89
* 1 5220
+ 5225 127
= 17 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5224 5231
imp 5232 89
imp 5233 89
imp 5217 5234
imp 5235 89
imp 5236 89
imp 265 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 206
spec 2532 17 2754
spec 5246 5 5247
imp 5214 305
all 5249
all 5250
= 2575 5220
imp 5252 89
all 5253
imp 5254 89
+ 5225 285
= 17 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
imp 5263 89
imp 5251 5264
imp 5265 89
imp 5266 89
imp 265 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
subst 5275 142 0 2754 2754
mp 5210 5248 5276
subst 5196 5 0 5277 2754
mp 5167 5168 5278
subst 119 0 270 5151 5279
mp 3762 2754 5280
intro 5281
mp 1578 5026 5282
intro 5283
dne 5284
intro 5285
intro 5286
gen 5287
gen 5288
intro 5289
gen 5290
mp 3768 3916 5291
intro 5292
intro 5293
gen 5294
gen 5295
gen 5296
mp 2574 3734 5297
intro 5298
imp 947 2516
all 5300
all 5301
imp 5302 982
imp 5303 89
imp 5304 89
imp 265 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
= 5 5120
imp 5314 89
imp 5313 5315
imp 5316 89
imp 5317 89
all 5318
imp 5199 2475
imp 5320 89
imp 5321 89
imp 265 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 1256 2516
all 5331
all 5332
imp 5333 1426
imp 5334 89
imp 5335 89
imp 265 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 5315
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5330 5349
imp 5319 89
imp 2530 5351
all 5352
spec 1160 0 2754
spec 5353 5 5354
spec 5350 1 5355
mp 2530 5356 2754
mul0 1
law 5358
subst 1970 5120 0 5359 2754
intro 5360
mp 5314 2754 2754
intro 5362
intro 5363
mp 5316 2754 5364
intro 5365
dne 5366
mp 5314 5361 5367
intro 5368
mp 5313 2754 2754
intro 5370
intro 5371
mp 5316 2754 5372
intro 5373
dne 5374
mp 5313 5369 5375
intro 5376
mp 5317 5377 2754
mp 940 2754 5378
intro 5379
gen 5380
mp 5319 5357 5381
intro 5382
dne 5383
intro 5384
gen 5385
gen 5386
mp 2533 5299 5387
intro 5388
imp 939 942
imp 1493 942
imp 1259 1426
imp 5392 89
imp 5393 89
imp 265 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 1496
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 1506 1011
imp 1004 5408
imp 5409 89
imp 5407 5410
imp 5411 89
imp 5412 89
imp 5391 5413
imp 5414 89
imp 5415 89
imp 5390 5416
imp 5417 89
imp 5418 942
imp 1339 1496
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 1506 1347
imp 1308 5425
imp 5426 89
imp 5424 5427
imp 5428 89
imp 5429 89
imp 1494 5430
imp 5431 89
imp 5432 89
imp 3472 5433
imp 5434 89
imp 5435 940
all 5436
spec 1521 17 2754
spec 5437 5 5438
spec 5419 1 5439
mp 1518 5440 2754
mp 940 2754 5441
intro 5442
gen 5443
mp 2496 2754 5444
intro 5445
dne 5446
intro 5447
gen 5448
gen 5449
mp 2500 5389 5450
intro 5451
* 142 621
s 5453
+ 5454 1
= 5455 2461
imp 5456 89
all 5457
imp 5458 89
+ 2466 5453
= 17 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5459 5465
imp 5466 89
imp 5467 89
imp 2458 5468
imp 5469 89
imp 5470 89
imp 265 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5214 963
all 5480
all 5481
= 323 5220
imp 5483 89
all 5484
imp 5485 89
+ 5225 142
= 17 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5486 5492
imp 5493 89
imp 5494 89
imp 5482 5495
imp 5496 89
imp 5497 89
imp 265 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5482 5234
imp 5507 89
imp 5508 89
imp 265 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 119
imp 5506 5518
imp 4862 1325
all 5520
all 5521
= 323 4868
imp 5523 89
all 5524
imp 5525 89
+ 4873 142
= 17 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5526 5532
imp 5533 89
imp 5534 89
imp 5522 5535
imp 5536 89
imp 5537 89
imp 265 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
= 769 4868
imp 5547 89
all 5548
imp 5549 89
+ 4873 127
= 17 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5550 5556
imp 5557 89
imp 5558 89
imp 5522 5559
imp 5560 89
imp 5561 89
imp 265 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 119
imp 5546 5571
all 5572
imp 1600 1174
imp 5574 89
imp 5575 89
imp 265 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 1611 119
imp 5584 5585
all 5586
all 5587
spec 1190 127 2754
spec 5588 183 5589
spec 5573 1 5590
spec 5519 2487 5591
mp 2486 5592 2754
* 127 628
s 5594
+ 5595 1
= 5596 5220
imp 5597 89
all 5598
imp 5599 89
+ 5225 5594
= 17 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5600 5606
imp 5607 89
imp 5608 89
imp 5482 5609
imp 5610 89
imp 5611 89
imp 265 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5402 5620
imp 787 1325
all 5622
all 5623
imp 5624 881
imp 5625 89
imp 5626 89
imp 265 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 897 1325
all 5636
all 5637
s 4206
+ 5639 1
= 5640 906
imp 5641 89
all 5642
imp 5643 89
+ 911 4206
= 17 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5644 5650
imp 5651 89
imp 5652 89
imp 5638 5653
imp 5654 89
imp 5655 89
imp 265 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5635 5664
all 5665
spec 934 127 2754
spec 5666 17 5667
spec 5621 5 5668
mp 1185 5669 2754
mp 5479 5593 5670
intro 5671
intro 5672
gen 5673
gen 5674
gen 5675
gen 5676
mp 2494 5452 5677
intro 5678
imp 1119 361
all 5680
imp 2448 5681
all 5682
imp 1091 361
all 5684
ind 2448
imp 269 877
all 5687
all 5688
imp 5689 1080
imp 5690 89
imp 5691 89
imp 265 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 1092
spec 1094 5 2754
spec 5701 1 5702
mp 1091 5703 2754
refl 1
law 5705
subst 2663 1 51 5704 5706
spec 107 51 2754
subst 361 51 1 5707 5708
intro 5709
gen 5710
mp 5685 5686 5711
* 1 142
= 5 5713
imp 5714 89
imp 5402 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 2486 5720
imp 897 963
all 5722
all 5723
imp 5724 1108
imp 5725 89
imp 5726 89
imp 265 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
* 1 285
= 5 5736
imp 5737 89
imp 1339 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5735 5743
all 5744
spec 1160 17 2754
spec 5745 5 5746
spec 5721 1 5747
mp 1119 5748 2754
mp 1151 2754 2754
intro 5750
intro 5751
mp 1153 2754 5752
intro 5753
dne 5754
subst 1707 5 1150 5755 3549
spec 368 1 2754
spec 367 127 5757
imp 5402 361
spec 5759 1 2754
mp 1149 2754 2754
intro 5761
intro 5762
mp 1153 2754 5763
intro 5764
dne 5765
mp 1149 5760 5766
mp 361 5758 5767
mp 473 5768 2754
subst 361 1150 5 5756 5769
mp 332 2754 5770
intro 5771
gen 5772
mp 1156 5749 5773
intro 5774
dne 5775
intro 5776
gen 5777
intro 5778
gen 5779
mp 5683 5712 5780
intro 5781
gen 5782
mp 2451 5679 5783
intro 5784
= 127 18
imp 5180 2383
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 2177 2736
imp 2730 5792
imp 5793 89
imp 5791 5794
imp 5795 89
imp 5796 89
imp 2381 5797
imp 5798 89
imp 5799 89
imp 5169 5800
imp 5801 89
imp 5802 89
all 5803
= 142 2277
imp 2813 2176
* 628 621
= 5807 0
imp 5808 2176
imp 3056 2831
all 5810
all 5811
imp 5812 4304
imp 5813 89
imp 5814 89
imp 265 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
* 794 628
= 64 5824
imp 5825 89
imp 5823 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5808 89
imp 5832 2860
imp 2854 5833
imp 5834 89
imp 5831 5835
imp 5836 89
imp 5837 89
imp 5809 5838
imp 5839 89
imp 5840 89
imp 5806 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
= 5824 0
imp 5847 940
* 827 794
= 64 5849
imp 5850 89
imp 3170 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5847 89
imp 5857 3139
imp 3133 5858
imp 5859 89
imp 5856 5860
imp 5861 89
imp 5862 89
imp 5848 5863
imp 5864 89
imp 5865 89
imp 3154 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
+ 142 127
= 1 5872
imp 5871 5873
imp 2689 2278
= 2321 0
imp 5876 2278
imp 2287 2707
all 5878
all 5879
imp 5880 2308
imp 5881 89
imp 5882 89
imp 265 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
= 2320 5807
imp 5892 89
imp 5891 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5876 89
= 2731 69
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5899 5904
imp 2730 5905
imp 5906 89
imp 5898 5907
imp 5908 89
imp 5909 89
imp 5877 5910
imp 5911 89
imp 5912 89
imp 5875 5913
imp 5914 89
= 5872 0
imp 2813 5916
imp 5808 5916
+ 1309 827
= 184 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 2831
all 5924
all 5925
+ 794 628
s 5927
* 5928 5
s 5929
= 769 5930
imp 5931 89
all 5932
imp 5933 89
* 1 5930
+ 5935 127
= 17 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5934 5941
imp 5942 89
imp 5943 89
imp 5926 5944
imp 5945 89
imp 5946 89
imp 265 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 5826
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 5835
imp 5961 89
imp 5962 89
imp 5918 5963
imp 5964 89
imp 5965 89
imp 5917 5966
imp 5967 89
= 5849 0
imp 5969 940
* 1309 827
= 64 5971
imp 5972 89
imp 3295 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5969 89
imp 5979 3264
imp 3258 5980
imp 5981 89
imp 5978 5982
imp 5983 89
imp 5984 89
imp 5970 5985
imp 5986 89
imp 5987 89
imp 3279 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
+ 285 142
= 1 5994
imp 5993 5995
all 5996
imp 5968 5997
= 5971 0
imp 5999 940
* 1536 1309
= 64 6001
imp 6002 89
imp 3416 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 5999 89
imp 6009 3387
imp 3381 6010
imp 6011 89
imp 6008 6012
imp 6013 89
imp 6014 89
imp 6000 6015
imp 6016 89
imp 6017 89
imp 3402 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 1707
all 6024
imp 5868 6025
all 6026
imp 4600 1707
all 6028
imp 3675 6029
all 6030
all 6031
spec 1713 628 2754
spec 6032 2321 6033
spec 6027 2277 6034
spec 5998 59 6035
imp 2762 1409
= 1438 628
imp 6038 89
imp 2930 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
= 2731 17
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 2771 6049
imp 2730 6050
imp 6051 89
imp 6044 6052
imp 6053 89
imp 6054 89
imp 6037 6055
imp 6056 89
imp 6057 89
imp 2916 6058
imp 6059 89
imp 2813 1534
imp 3024 1534
imp 2957 2831
all 6063
all 6064
imp 6065 4247
imp 6066 89
imp 6067 89
imp 265 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
= 1150 794
imp 6077 89
imp 6076 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
= 2855 127
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 3033 6088
imp 2854 6089
imp 6090 89
imp 6083 6091
imp 6092 89
imp 6093 89
imp 6062 6094
imp 6095 89
imp 6096 89
imp 6061 6097
imp 6098 89
imp 4205 2765
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 2771 2860
imp 2854 6105
imp 6106 89
imp 6104 6107
imp 6108 89
imp 6109 89
imp 6037 6110
imp 6111 89
imp 6112 89
imp 4188 6113
imp 6114 89
* 1 163
= 6116 5824
imp 6117 89
imp 5955 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
= 2855 163
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 5832 6128
imp 2854 6129
imp 6130 89
imp 6123 6131
imp 6132 89
imp 6133 89
imp 5918 6134
imp 6135 89
imp 6136 89
imp 5917 6137
imp 6138 89
imp 6115 6139
imp 6099 6140
imp 2771 6141
imp 3033 6142
imp 4458 6143
imp 3092 2176
imp 3155 2176
imp 3056 3110
all 6147
all 6148
imp 6149 4304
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
= 1438 827
imp 6161 89
imp 6160 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
= 3134 17
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 3178 6172
imp 3133 6173
imp 6174 89
imp 6167 6175
imp 6176 89
imp 6177 89
imp 6146 6178
imp 6179 89
imp 6180 89
imp 6145 6181
imp 6182 89
imp 4258 3027
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 3033 3139
imp 3133 6189
imp 6190 89
imp 6188 6191
imp 6192 89
imp 6193 89
imp 6062 6194
imp 6195 89
imp 6196 89
imp 4229 6197
imp 6198 89
= 5994 0
imp 3092 6200
imp 5847 6200
+ 1536 1309
= 184 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 3110
all 6208
all 6209
s 2283
* 6211 5
s 6212
= 769 6213
imp 6214 89
all 6215
imp 6216 89
* 1 6213
+ 6218 127
= 17 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6217 6224
imp 6225 89
imp 6226 89
imp 6210 6227
imp 6228 89
imp 6229 89
imp 265 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
= 2320 5849
imp 6239 89
imp 6238 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
= 3134 69
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 5857 6250
imp 3133 6251
imp 6252 89
imp 6245 6253
imp 6254 89
imp 6255 89
imp 6202 6256
imp 6257 89
imp 6258 89
imp 6201 6259
imp 6260 89
imp 6199 6261
imp 6183 6262
imp 3033 6263
imp 3178 6264
imp 4620 6265
all 6266
= 59 2185
imp 6268 89
all 6269
imp 6270 89
= 1 1536
imp 2146 6272
imp 6271 6273
all 6274
imp 6275 89
imp 3258 6276
imp 6277 89
imp 3217 2762
imp 3280 2762
imp 4140 3235
all 6281
all 6282
imp 6283 4160
imp 6284 89
imp 6285 89
imp 265 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
= 1438 1309
imp 6295 89
imp 6294 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
= 3259 17
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 3303 6306
imp 3258 6307
imp 6308 89
imp 6301 6309
imp 6310 89
imp 6311 89
imp 6280 6312
imp 6313 89
imp 6314 89
imp 6279 6315
imp 6316 89
imp 3155 942
imp 3249 3172
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 3178 3264
imp 3258 6324
imp 6325 89
imp 6323 6326
imp 6327 89
imp 6328 89
imp 6318 6329
imp 6330 89
imp 6331 89
imp 3218 6332
imp 6333 89
+ 621 17
= 6335 0
imp 3217 6336
imp 5969 6336
+ 2185 794
= 184 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 3235
all 6344
all 6345
+ 1309 621
s 6347
* 6348 5
s 6349
= 769 6350
imp 6351 89
all 6352
imp 6353 89
* 1 6350
+ 6355 127
= 17 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6354 6361
imp 6362 89
imp 6363 89
imp 6346 6364
imp 6365 89
imp 6366 89
imp 265 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
= 2320 5971
imp 6376 89
imp 6375 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
= 3259 69
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 5979 6387
imp 3258 6388
imp 6389 89
imp 6382 6390
imp 6391 89
imp 6392 89
imp 6338 6393
imp 6394 89
imp 6395 89
imp 6337 6396
imp 6397 89
imp 6334 6398
imp 6317 6399
imp 3178 6400
imp 3303 6401
imp 6278 6402
all 6403
all 6404
= 59 2691
imp 6406 89
all 6407
imp 6408 89
= 1 2185
imp 2146 6410
imp 6409 6411
all 6412
imp 6413 89
imp 3381 6414
imp 6415 89
imp 4419 1409
= 1438 1536
imp 6418 89
imp 4379 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
= 3382 17
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 4428 6429
imp 3381 6430
imp 6431 89
imp 6424 6432
imp 6433 89
imp 6434 89
imp 6417 6435
imp 6436 89
imp 6437 89
imp 4363 6438
imp 6439 89
imp 3280 942
imp 3372 3297
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 3303 3387
imp 3381 6447
imp 6448 89
imp 6446 6449
imp 6450 89
imp 6451 89
imp 6441 6452
imp 6453 89
imp 6454 89
imp 3341 6455
imp 6456 89
imp 3340 2278
imp 5999 2278
imp 2287 3358
all 6460
all 6461
imp 6462 2308
imp 6463 89
imp 6464 89
imp 265 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
= 2320 6001
imp 6474 89
imp 6473 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
= 3382 69
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 6009 6485
imp 3381 6486
imp 6487 89
imp 6480 6488
imp 6489 89
imp 6490 89
imp 6459 6491
imp 6492 89
imp 6493 89
imp 6458 6494
imp 6495 89
imp 6457 6496
imp 6440 6497
imp 3303 6498
imp 4428 6499
imp 6416 6500
all 6501
all 6502
all 6503
= 59 2815
imp 6505 89
all 6506
imp 6507 89
= 1 2691
imp 2146 6509
imp 6508 6510
all 6511
imp 6512 89
imp 4510 6513
imp 6514 89
= 1536 0
imp 6516 89
imp 6516 1409
= 1438 2185
imp 6519 89
imp 4498 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
= 4512 17
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 6517 6530
imp 4510 6531
imp 6532 89
imp 6525 6533
imp 6534 89
imp 6535 89
imp 6518 6536
imp 6537 89
imp 6538 89
imp 4464 6539
imp 6540 89
imp 4547 1613
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 4589
imp 6547 89
imp 6548 89
imp 2241 6549
imp 6550 89
imp 6551 89
imp 4532 6552
imp 6553 89
imp 4463 2278
* 1536 142
= 6556 0
imp 6557 2278
imp 2287 4484
all 6559
all 6560
imp 6561 2308
imp 6562 89
imp 6563 89
imp 265 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
* 2185 285
= 2320 6573
imp 6574 89
imp 6572 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6557 89
= 4512 69
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6581 6586
imp 4510 6587
imp 6588 89
imp 6580 6589
imp 6590 89
imp 6591 89
imp 6558 6592
imp 6593 89
imp 6594 89
imp 6555 6595
imp 6596 89
imp 6554 6597
imp 6541 6598
imp 1578 6599
imp 6517 6600
imp 6515 6601
all 6602
all 6603
all 6604
all 6605
= 59 3094
imp 6607 89
all 6608
imp 6609 89
= 1 2815
imp 2146 6611
imp 6610 6612
all 6613
imp 6614 89
imp 4666 6615
imp 6616 89
imp 4657 2217
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
= 4667 17
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 2177 6627
imp 4666 6628
imp 6629 89
imp 6622 6630
imp 6631 89
imp 6632 89
imp 2184 6633
imp 6634 89
imp 6635 89
imp 4626 6636
imp 6637 89
imp 4701 1613
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 4743
imp 6644 89
imp 6645 89
imp 2241 6646
imp 6647 89
imp 6648 89
imp 4687 6649
imp 6650 89
imp 4625 2278
imp 2287 4643
all 6653
all 6654
imp 6655 2308
imp 6656 89
imp 6657 89
imp 265 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 2323
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
= 4667 69
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 2329 6676
imp 4666 6677
imp 6678 89
imp 6671 6679
imp 6680 89
imp 6681 89
imp 2282 6682
imp 6683 89
imp 6684 89
imp 6652 6685
imp 6686 89
imp 6651 6687
imp 6638 6688
imp 1578 6689
imp 2177 6690
imp 6617 6691
all 6692
all 6693
all 6694
all 6695
all 6696
spec 2356 628 2754
spec 6697 621 6698
spec 6606 285 6699
spec 6504 127 6700
spec 6405 17 6701
spec 6267 5 6702
spec 6144 1 6703
mp 3335 6704 2754
mp 2771 6705 2754
mp 2177 6706 2754
mp 6060 6707 2754
mp 5802 6708 2754
mp 5915 6036 6709
spec 5874 142 6710
mp 5846 6711 2754
mp 5805 2754 6712
intro 6713
gen 6714
mp 5804 2754 6715
intro 6716
dne 6717
mp 5786 2754 6718
intro 6719
gen 6720
mp 2401 2754 6721
intro 6722
dne 6723
intro 6724
intro 6725
intro 6726
gen 6727
gen 6728
gen 6729
intro 6730
intro 6731
intro 6732
gen 6733
gen 6734
gen 6735
mp 2446 5785 6736
intro 6737
imp 2689 5916
imp 5876 5916
imp 5923 2707
all 6741
all 6742
imp 6743 5944
imp 6744 89
imp 6745 89
imp 265 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
* 1 462
= 6755 5807
imp 6756 89
imp 6754 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
= 2731 462
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 5899 6767
imp 2730 6768
imp 6769 89
imp 6762 6770
imp 6771 89
imp 6772 89
imp 6740 6773
imp 6774 89
imp 6775 89
imp 6739 6776
imp 6777 89
imp 2930 2217
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 2177 6049
imp 2730 6784
imp 6785 89
imp 6783 6786
imp 6787 89
imp 6788 89
imp 2184 6789
imp 6790 89
imp 6791 89
imp 2916 6792
imp 6793 89
imp 2813 6200
imp 5808 6200
imp 6207 2831
all 6797
all 6798
imp 6799 6227
imp 6800 89
imp 6801 89
imp 265 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
* 1 1955
= 6811 5824
imp 6812 89
imp 6810 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
= 2855 1955
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 5832 6823
imp 2854 6824
imp 6825 89
imp 6818 6826
imp 6827 89
imp 6828 89
imp 6796 6829
imp 6830 89
imp 6831 89
imp 6795 6832
imp 6833 89
= 250 51
imp 6835 89
all 6836
imp 6837 89
spec 196 51 2754
= 3088 5
imp 6840 89
all 6841
imp 6842 89
imp 6843 2662
imp 3133 6844
imp 123 2662
imp 2652 6846
all 6847
spec 140 249 2754
spec 6848 794 6849
spec 6845 51 6850
mp 2854 2754 2754
intro 6852
intro 6853
mp 4457 2754 6854
intro 6855
dne 6856
mp 2854 6851 6857
mp 2813 6858 2754
mp 6838 6839 6859
intro 6860
dne 6861
intro 6862
mp 6795 2754 6863
= 0 5807
= 328 5824
imp 6866 89
all 6867
imp 6868 89
spec 4772 5807 4773
= 328 794
imp 6871 89
all 6872
imp 6873 89
= 328 827
imp 6875 89
all 6876
imp 6877 89
* 827 5
= 328 6879
imp 6880 89
all 6881
imp 6882 89
imp 361 6883
imp 6878 6884
spec 368 628 2754
spec 6885 621 6886
= 0 628
imp 6888 89
= 2 794
imp 6890 89
all 6891
imp 6892 89
spec 4815 628 4816
spec 112 628 2754
mp 6893 6894 6895
subst 206 0 628 2754 4821
mp 3024 2754 6897
intro 6898
mp 6889 6896 6899
mp 6874 6887 6900
mp 4806 6901 4825
mp 6869 6870 6902
= 1 5824
refl 5807
law 6905
subst 6904 5807 0 2754 6906
mp 6865 6903 6907
intro 6908
mp 5808 6909 2754
intro 6910
dne 6911
intro 6912
mp 6796 2754 6913
s 1955
+ 6915 1
= 6916 5930
imp 6917 89
all 6918
imp 6919 89
+ 5935 1955
= 17 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6920 6926
imp 6927 89
imp 6928 89
imp 6743 6929
imp 6930 89
imp 6931 89
imp 265 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
* 59 462
= 6941 5807
imp 6942 89
imp 6940 6943
imp 6944 89
spec 6816 59 2754
= 1216 6213
imp 6947 89
all 6948
imp 6949 89
+ 6218 1214
= 17 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 6950 6956
imp 6957 89
imp 6958 89
imp 6799 6959
imp 6960 89
imp 6961 89
imp 265 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6076 6970
imp 787 3110
all 6972
all 6973
imp 6974 881
imp 6975 89
imp 6976 89
imp 265 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
+ 2185 621
= 184 6986
imp 6987 89
all 6988
imp 6989 89
imp 6990 3110
all 6991
all 6992
* 621 127
s 6994
+ 6995 1
+ 1309 142
s 6997
* 6998 5
s 6999
= 6996 7000
imp 7001 89
all 7002
imp 7003 89
* 1 7000
+ 7005 6994
= 17 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 7004 7011
imp 7012 89
imp 7013 89
imp 6993 7014
imp 7015 89
imp 7016 89
imp 265 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 6985 7025
all 7026
imp 2957 2707
all 7028
all 7029
imp 7030 3598
imp 7031 89
imp 7032 89
imp 265 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 787 3235
all 7042
all 7043
imp 7044 881
imp 7045 89
imp 7046 89
imp 265 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
+ 2691 621
= 184 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 3235
all 7061
all 7062
+ 1536 142
s 7064
* 7065 5
s 7066
= 1216 7067
imp 7068 89
all 7069
imp 7070 89
* 1 7067
+ 7072 1214
= 17 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7071 7078
imp 7079 89
imp 7080 89
imp 7063 7081
imp 7082 89
imp 7083 89
imp 265 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7055 7092
all 7093
all 7094
imp 5823 7095
imp 787 3358
all 7097
all 7098
imp 7099 881
imp 7100 89
imp 7101 89
imp 265 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 1210 3358
all 7111
all 7112
imp 7113 1234
imp 7114 89
imp 7115 89
imp 265 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7110 7124
all 7125
all 7126
imp 6985 7127
all 7128
spec 1251 794 2754
spec 7129 285 7130
spec 7096 5 7131
mp 7041 7132 2754
spec 7027 142 7133
spec 6971 1 7134
mp 2930 7135 2754
mp 6940 2754 7136
* 69 1955
= 7138 1
* 2487 1438
* 2078 2487
= 7141 1
* 628 1438
* 794 2487
= 7144 2731
refl 7143
law 7146
subst 7145 1438 621 2754 7147
* 1 2487
= 7141 7149
refl 7140
law 7151
subst 7150 2487 628 2754 7152
subst 7142 7143 5807 7148 7153
* 5 2083
* 1 7155
= 1 7141
* 1 2083
* 5 7158
* 127 142
* 5 7160
* 17 7161
= 7162 1
* 64 2083
* 5 17
* 7165 1
* 5 70
= 7166 7167
spec 86 1 2754
spec 85 5 7169
spec 7168 2083 7170
* 59 2083
* 69 7160
* 1 7160
= 7173 7174
= 70 1438
spec 66 5 2754
spec 7176 1 7177
refl 7172
law 7179
subst 7175 59 64 7178 7180
= 1 7173
* 163 1
* 127 59
= 7183 7184
all 7185
spec 86 5 2754
spec 7186 1 7187
spec 84 2083 7188
subst 7182 7172 7159 7189 7180
subst 7163 7172 7164 7181 7190
subst 7163 7164 7156 7171 7191
* 127 1438
* 5 7193
* 142 2487
* 17 7195
= 7196 70
= 7195 1
* 5 1955
= 7199 59
= 1006 5713
spec 66 127 2754
spec 7201 17 7202
refl 6755
law 7204
subst 7200 462 2083 7203 7205
* 1150 17
* 5 142
* 7208 1
* 5 1006
= 7209 7210
spec 85 127 7169
spec 7211 17 7212
* 370 17
* 1861 127
= 7215 1150
spec 7201 1 7202
refl 7214
law 7218
subst 7216 370 1150 7217 7219
= 1 7215
* 1861 1
* 142 59
= 7222 7223
* 1829 1
* 285 59
= 7225 7226
all 7227
spec 86 127 2754
spec 7228 1 7229
spec 7224 17 7230
subst 7221 7214 7193 7231 7219
subst 7198 7214 7207 7220 7232
subst 7198 7207 6755 7213 7233
subst 7198 6755 7158 7206 7234
refl 7194
law 7236
subst 7197 7193 7158 7235 7237
* 2078 1
* 17 1006
= 7239 7240
spec 7186 127 7187
spec 7241 1438 7242
subst 7142 7194 7159 7238 7243
subst 7142 7159 7156 7192 7244
subst 7157 7140 7156 7245 7152
* 64 462
* 7165 1955
= 7248 7166
refl 7247
law 7250
subst 7249 462 2083 7203 7251
= 7138 6811
refl 6941
law 7254
subst 7253 59 64 7178 7255
subst 7139 7247 7164 7252 7256
subst 7139 7164 7156 7171 7257
subst 7139 7156 7140 7246 7258
subst 7139 7140 5807 7154 7259
mp 6942 7137 7260
intro 7261
mp 6945 6946 7262
intro 7263
mp 6818 2754 7264
= 2855 142
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
= 3134 285
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
= 3134 1829
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 3139 7280
imp 7275 7281
imp 4620 7282
imp 3264 6387
imp 6306 7284
imp 6278 7285
all 7286
spec 2159 794 2754
spec 7287 127 7288
spec 7283 17 7289
mp 4458 7290 2754
imp 3024 2176
= 5713 794
imp 7293 89
imp 5823 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 3033 7270
imp 2854 7300
imp 7301 89
imp 7299 7302
imp 7303 89
imp 7304 89
imp 7292 7305
imp 7306 89
imp 7307 89
imp 5806 7308
imp 7309 89
imp 3092 2762
imp 3155 2762
imp 4140 3110
all 7313
all 7314
imp 7315 4160
imp 7316 89
imp 7317 89
imp 265 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 3172
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 3181
imp 7332 89
imp 7333 89
imp 7312 7334
imp 7335 89
imp 7336 89
imp 7311 7337
imp 7338 89
imp 7339 3180
imp 3314 3305
all 7341
imp 3701 3692
all 7343
all 7344
spec 1479 794 2754
spec 7345 628 7346
spec 7342 285 7347
spec 7340 127 7348
mp 7310 7349 2754
mp 2854 7350 6857
mp 3033 7351 2754
mp 7270 7291 7352
imp 2762 1534
= 1150 628
imp 7355 89
imp 6076 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 2771 6088
imp 2854 7362
imp 7363 89
imp 7361 7364
imp 7365 89
imp 7366 89
imp 7354 7367
imp 7368 89
imp 7369 89
imp 6061 7370
imp 7371 89
imp 6160 3027
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7377 6191
imp 7378 89
imp 7379 89
imp 7292 7380
imp 7381 89
imp 7382 89
imp 6145 7383
imp 7384 89
imp 7385 6190
imp 3295 3172
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 6326
imp 7392 89
imp 7393 89
imp 3156 7394
imp 7395 89
imp 7396 89
imp 3279 7397
imp 7398 89
imp 7399 6325
all 7400
spec 7345 621 7346
spec 7401 142 7402
spec 7386 17 7403
mp 7372 7404 2754
mp 2854 7405 6857
mp 2771 7406 2754
mp 6088 7353 7407
intro 7408
intro 7409
mp 6825 7265 7410
intro 7411
mp 6828 6914 7412
intro 7413
mp 6831 6864 7414
intro 7415
intro 7416
mp 2216 2754 2754
intro 7418
intro 7419
mp 6779 2754 7420
intro 7421
dne 7422
mp 2216 7417 7423
intro 7424
mp 2930 2754 2754
intro 7426
intro 7427
mp 6779 2754 7428
intro 7429
dne 7430
mp 2930 7425 7431
intro 7432
mp 6780 7433 2754
mp 6834 2754 7434
intro 7435
gen 7436
mp 6782 2754 7437
intro 7438
dne 7439
intro 7440
mp 6785 2754 2754
intro 7442
intro 7443
mp 6787 2754 7444
intro 7445
dne 7446
mp 6785 7441 7447
intro 7448
mp 6783 2754 2754
intro 7450
intro 7451
mp 6787 2754 7452
intro 7453
dne 7454
mp 6783 7449 7455
intro 7456
mp 6788 2754 2754
intro 7458
intro 7459
mp 6790 2754 7460
intro 7461
dne 7462
mp 6788 7457 7463
intro 7464
mp 2184 2754 2754
intro 7466
intro 7467
mp 6790 2754 7468
intro 7469
dne 7470
mp 2184 7465 7471
intro 7472
mp 6791 2754 2754
intro 7474
intro 7475
mp 6793 2754 7476
intro 7477
dne 7478
mp 6791 7473 7479
intro 7480
mp 2916 2754 2754
intro 7482
intro 7483
mp 6793 2754 7484
intro 7485
dne 7486
mp 2916 7481 7487
intro 7488
mp 6794 7489 2754
intro 7490
mp 2218 2754 7420
intro 7492
dne 7493
mp 2216 7491 7494
intro 7495
mp 2215 2754 2754
intro 7497
intro 7498
mp 2218 2754 7499
intro 7500
dne 7501
mp 2215 7496 7502
intro 7503
mp 2219 7504 2754
mp 6778 2754 7505
intro 7506
gen 7507
mp 2221 2754 7508
intro 7509
dne 7510
intro 7511
mp 2230 2754 2754
intro 7513
intro 7514
mp 2232 2754 7515
intro 7516
dne 7517
mp 2230 7512 7518
intro 7519
mp 2222 2754 2754
intro 7521
intro 7522
mp 2232 2754 7523
intro 7524
dne 7525
mp 2222 7520 7526
intro 7527
mp 2233 2754 2754
intro 7529
intro 7530
mp 2235 2754 7531
intro 7532
dne 7533
mp 2233 7528 7534
intro 7535
mp 2235 2754 7468
intro 7537
dne 7538
mp 2184 7536 7539
intro 7540
mp 2236 2754 2754
intro 7542
intro 7543
mp 2238 2754 7544
intro 7545
dne 7546
mp 2236 7541 7547
intro 7548
mp 2183 2754 2754
intro 7550
intro 7551
mp 2238 2754 7552
intro 7553
dne 7554
mp 2183 7549 7555
intro 7556
mp 2239 7557 2754
intro 7558
intro 7559
intro 7560
intro 7561
intro 7562
gen 7563
gen 7564
gen 7565
gen 7566
gen 7567
gen 7568
gen 7569
mp 2357 6738 7570
intro 7571
imp 378 1043
imp 1043 378
imp 7574 89
imp 7573 7575
imp 606 2118
all 7577
imp 481 1092
imp 397 7579
all 7580
= 59 161
imp 7582 89
all 7583
imp 7584 89
imp 7585 397
imp 397 7585
imp 7587 89
imp 7586 7588
imp 7589 89
imp 7581 7590
all 7591
spec 2144 5 2754
spec 7592 1 7593
spec 2142 17 7594
imp 2146 5030
imp 481 7596
all 7597
imp 7598 89
imp 1004 7599
mp 7598 2754 2754
intro 7601
intro 7602
mp 7600 2754 7603
intro 7604
dne 7605
spec 7597 1 7606
mp 606 7607 2754
mp 2146 7608 2754
subst 606 1 127 7609 2754
mp 1887 2754 7610
intro 7611
dne 7612
intro 7613
intro 7614
gen 7615
mp 7578 7595 7616
mp 7573 2754 2754
intro 7618
intro 7619
mp 7576 7617 7620
intro 7621
dne 7622
mp 378 7623 2754
mp 1043 2754 7624
intro 7625
intro 7626
intro 7627
intro 7628
gen 7629
gen 7630
gen 7631
mp 2160 7572 7632
intro 7633
imp 2087 397
imp 397 2087
imp 7636 89
imp 7635 7637
= 59 7160
imp 7639 89
all 7640
imp 7641 89
imp 7642 525
imp 525 7642
imp 7644 89
imp 7643 7645
imp 7646 89
imp 7581 7647
imp 7585 606
imp 606 7585
imp 7650 89
imp 7649 7651
imp 7652 89
imp 2120 7653
all 7654
spec 2132 5 2754
spec 7655 17 7656
spec 7648 1 7657
mp 2136 7658 2754
mp 7635 2754 2754
intro 7660
intro 7661
mp 7638 7659 7662
intro 7663
dne 7664
= 370 1150
spec 66 17 2754
spec 7666 5 7667
subst 1039 69 7165 7668 2754
mp 2087 7665 7669
intro 7670
mp 2137 2754 7671
= 1 462
refl 69
law 7674
subst 7673 69 7165 7668 7675
= 70 127
imp 7677 89
all 7678
imp 7679 89
= 70 163
imp 7681 89
all 7682
imp 7683 89
imp 7680 7684
spec 381 1 2754
spec 380 5 7686
spec 7685 17 7687
mp 397 7688 2754
subst 1039 7165 69 7676 7689
intro 7690
mp 2138 7672 7691
intro 7692
intro 7693
gen 7694
gen 7695
gen 7696
mp 2145 7634 7697
intro 7698
* 17 51
spec 53 17 2754
= 59 163
imp 7702 89
all 7703
imp 7704 89
imp 525 1667
imp 397 7706
all 7707
imp 7708 89
imp 2105 7709
imp 7710 89
imp 7711 89
imp 97 7712
imp 7713 89
= 55 127
imp 7715 89
all 7716
imp 7717 89
imp 606 1667
imp 525 7719
all 7720
imp 7721 89
imp 7718 7722
imp 7723 89
imp 7724 89
imp 2105 7725
imp 7726 89
= 59 1955
imp 7728 89
all 7729
imp 7730 89
* 142 51
= 59 7732
imp 7733 89
all 7734
imp 7735 89
imp 7731 7736
imp 7585 7737
imp 7727 7738
= 55 142
imp 7740 89
all 7741
imp 7742 89
imp 481 1667
imp 606 7744
all 7745
imp 7746 89
imp 7743 7747
imp 7748 89
imp 7749 89
imp 7718 7750
imp 7751 89
= 59 7700
imp 7753 89
all 7754
imp 7755 89
imp 2082 7756
imp 2087 7757
imp 7752 7758
all 7759
imp 2063 606
imp 481 7761
all 7762
imp 7763 89
imp 2055 7764
imp 7765 89
imp 7766 89
imp 2059 7767
imp 7768 89
imp 2077 2087
imp 2082 7770
imp 7769 7771
all 7772
all 7773
spec 2094 1 2754
spec 2093 5 7775
spec 7774 51 7776
spec 7760 17 7777
spec 7739 1 7778
spec 2116 1 2754
spec 2115 5 7780
mp 2120 7781 2754
mp 7714 7779 7782
= 1438 70
spec 7703 17 2754
= 1 163
spec 7666 1 7667
refl 70
law 7788
subst 7786 70 1438 7787 7789
mp 7784 7785 7790
intro 7791
mp 7705 7783 7792
mp 2124 7793 2754
subst 1039 7700 17 7701 7794
intro 7795
mp 2125 2754 7796
= 70 142
imp 7798 89
all 7799
imp 7800 89
= 70 1861
imp 7802 89
all 7803
imp 7804 89
imp 7801 7805
spec 380 17 7686
spec 7806 5 7807
mp 525 7808 2754
intro 7809
mp 2126 7797 7810
intro 7811
intro 7812
gen 7813
gen 7814
gen 7815
mp 2133 7699 7816
intro 7817
spec 97 5 2754
mp 2105 2754 7819
spec 97 1 2754
mp 97 2754 7821
spec 2097 1 2754
spec 2096 51 7823
spec 7577 1 2754
mp 525 7825 2754
mp 397 7826 2754
mp 1092 7824 7827
intro 7828
intro 7829
gen 7830
mp 2108 7822 7831
intro 7832
mp 2111 7820 7833
intro 7834
intro 7835
gen 7836
gen 7837
mp 2117 7818 7838
intro 7839
gen 3558
gen 7841
mp 2098 7840 7842
intro 7843
* 127 621
= 59 7845
imp 7846 89
all 7847
imp 7848 89
= 59 901
imp 7850 89
all 7851
imp 7852 89
* 142 628
= 59 7854
imp 7855 89
all 7856
imp 7857 89
= 59 5453
imp 7859 89
all 7860
imp 7861 89
imp 7862 397
imp 7858 7863
all 7864
imp 7865 89
imp 7853 7866
imp 7867 89
imp 7868 89
imp 7849 7869
imp 7870 89
imp 7871 89
all 7872
* 285 794
= 59 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 1781
all 7879
imp 7880 89
imp 397 7881
imp 7882 89
imp 7883 89
imp 7858 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
spec 2046 7208 2754
spec 7889 2487 7890
= 70 7160
imp 7892 89
all 7893
imp 7894 89
= 370 901
imp 7896 89
all 7897
imp 7898 89
= 370 7845
imp 7900 89
all 7901
imp 7902 89
mp 7868 2754 2754
intro 7904
intro 7905
mp 7870 2754 7906
intro 7907
dne 7908
mp 7865 2754 2754
intro 7910
intro 7911
mp 7867 7909 7912
intro 7913
dne 7914
spec 7864 17 7915
= 2073 2073
spec 7901 285 2754
refl 2073
law 7919
mp 7917 7918 7920
intro 7921
mp 7903 7916 7922
= 2078 2078
spec 7897 142 2754
refl 2078
law 7926
mp 7924 7925 7927
intro 7928
mp 7899 7923 7929
= 370 3952
imp 7931 89
all 7932
imp 7933 89
= 70 3952
imp 7935 89
all 7936
imp 7937 89
imp 1043 1010
imp 1887 7939
imp 1039 1346
imp 1450 7941
all 7942
spec 1047 17 2754
spec 7943 5 7944
spec 7940 7160 7945
= 370 5453
imp 7947 89
all 7948
imp 7949 89
= 370 7854
imp 7951 89
all 7952
imp 7953 89
* 285 628
= 59 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 525
imp 7878 7960
= 70 5453
imp 7962 89
all 7963
imp 7964 89
all 7961
imp 7966 89
imp 7965 7967
= 70 7854
imp 7969 89
all 7970
imp 7971 89
imp 7968 89
imp 7973 89
imp 7972 7974
mp 7973 2754 2754
intro 7976
intro 7977
mp 7975 2754 7978
intro 7979
dne 7980
mp 7966 2754 2754
intro 7982
intro 7983
mp 7968 7981 7984
intro 7985
dne 7986
spec 7961 17 7987
mp 7954 7988 2754
mp 7950 7989 2754
mp 374 7946 7990
= 59 3970
imp 7992 89
all 7993
imp 7994 89
* 3610 1
= 7996 1829
imp 7997 89
all 7998
imp 7999 89
imp 1039 8000
* 621 17
* 8002 1
* 621 5
= 8003 8004
imp 8005 89
all 8006
imp 8007 89
imp 1039 8008
all 8009
spec 2050 127 2754
spec 8010 1 8011
spec 8001 142 8012
imp 2799 2063
imp 2168 8014
= 1342 621
imp 8016 89
all 8017
imp 8018 89
all 8015
imp 8020 89
imp 8019 8021
= 1342 628
imp 8023 89
all 8024
imp 8025 89
imp 8022 89
imp 8027 89
imp 8026 8028
mp 8027 2754 2754
intro 8030
intro 8031
mp 8029 2754 8032
intro 8033
dne 8034
mp 8020 2754 2754
intro 8036
intro 8037
mp 8022 8035 8038
intro 8039
dne 8040
spec 8015 1 8041
= 7222 7854
imp 8043 89
all 8044
imp 8045 89
imp 8000 1039
imp 1578 8047
imp 8008 1039
imp 2177 8049
all 8050
spec 1303 127 2754
spec 8051 1 8052
spec 8048 621 8053
mp 1446 8054 2754
subst 3583 370 5 2754 2888
mp 7972 2754 2754
intro 8057
intro 8058
mp 7975 2754 8059
intro 8060
dne 8061
subst 7878 5 370 8056 8062
mp 8046 8055 8063
mp 2799 8042 8064
= 7222 5453
imp 8066 89
all 8067
imp 8068 89
spec 8048 285 8053
mp 1446 8070 2754
mp 7965 2754 2754
intro 8072
intro 8073
mp 7968 7981 8074
intro 8075
dne 8076
subst 7959 5 370 8056 8077
mp 8069 8071 8078
mp 2063 8065 8079
mp 481 8013 8080
subst 7995 370 5 2754 8081
mp 7938 7991 8082
mp 7934 2754 8083
intro 8084
gen 8085
mp 1042 7930 8086
intro 8087
dne 8088
mp 7895 2754 8089
intro 8090
gen 8091
mp 7873 7891 8092
intro 8093
dne 8094
mp 2087 2754 8095
intro 8096
= 1150 0
subst 8098 0 5 4831 3824
refl 7165
law 8100
subst 2564 7165 0 8099 8101
spec 102 1 2754
subst 1039 0 7165 8102 8103
mp 2087 2754 8104
intro 8105
mp 2358 8097 8106
intro 8107
dne 8108
intro 8109
intro 8110
intro 8111
gen 8112
gen 8113
gen 8114
gen 8115
gen 8116
mp 2095 7844 8117
intro 8118
* 1955 1
= 8120 161
imp 8121 89
all 8122
imp 8123 89
spec 8122 1 2754
* 1955 5
= 8126 1
* 127 70
* 142 163
= 8129 1006
refl 8128
law 8131
subst 8130 70 5 2754 8132
= 1 8129
= 8129 1
subst 8130 70 1438 7787 8132
subst 8135 7193 7158 7235 8136
subst 8134 8128 7158 8137 8132
* 2083 1
* 7160 5
= 8140 1
* 17 1150
* 127 7208
= 8143 1
* 1438 127
* 2487 1
* 5 370
= 8146 8147
spec 85 17 7169
spec 8148 127 8149
* 70 127
* 163 142
= 8152 5713
refl 8151
law 8154
subst 8153 70 1438 7787 8155
= 1 8152
all 7224
spec 86 17 2754
spec 8158 1 8159
spec 7185 127 8160
subst 8157 8151 8142 8161 8155
subst 8144 8151 8145 8156 8162
subst 8144 8145 7158 8150 8163
* 17 370
* 127 1861
= 8166 370
refl 8165
law 8168
subst 8167 370 1150 7217 8169
* 7160 1
* 127 1006
= 8171 8172
spec 8158 127 8159
spec 8173 1 8174
subst 8141 8165 8142 8170 8175
subst 8141 8142 7158 8164 8176
= 8126 64
refl 1295
law 8179
subst 8178 462 2083 7203 8180
subst 8127 8139 7158 8177 8181
subst 8127 7158 8128 8138 8182
subst 8127 8128 163 8133 8183
mp 1296 8125 8184
intro 8185
mp 8124 2754 8186
intro 8187
gen 8188
mp 1038 2754 8189
intro 8190
dne 8191
intro 8192
gen 8193
gen 8194
gen 8195
mp 2051 8119 8196
intro 8197
= 25 17
imp 8199 89
all 8200
imp 8201 89
= 128 127
imp 8203 89
all 8204
imp 8205 89
imp 481 1781
all 8207
imp 8208 89
imp 397 8209
imp 8210 89
imp 8211 89
imp 606 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 8206 8217
= 25 142
imp 8219 89
all 8220
imp 8221 89
imp 8222 2041
all 8223
spec 2044 5 2754
spec 8224 5 8225
spec 8218 1 8226
spec 107 5 2754
mp 8202 8227 8228
gen 8229
gen 8230
mp 2047 8198 8231
intro 8232
= 25 412
imp 8234 89
all 8235
imp 8236 89
imp 8237 2041
all 8238
all 8239
imp 2044 8240
all 8241
= 25 0
imp 8243 89
all 8244
imp 8245 89
imp 8246 2041
all 8247
all 8248
ind 2044
imp 525 1720
all 8251
imp 8252 89
imp 92 8253
imp 8254 89
imp 8255 89
imp 397 8256
imp 8257 89
spec 2039 1 2754
= 70 17
imp 8260 89
all 8261
imp 8262 89
imp 525 525
imp 397 8264
all 8265
imp 8266 89
imp 8263 8267
imp 8268 89
imp 8269 89
imp 1039 8270
imp 8271 89
spec 1718 5 2754
mp 8246 8273 2754
subst 1707 5 0 8274 3549
spec 1728 1 2754
subst 8272 0 5 8275 8276
mp 8258 8259 8277
intro 8278
intro 8279
gen 8280
gen 8281
mp 8249 8250 8282
imp 942 2663
= 1746 17
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
imp 532 8289
imp 8290 89
imp 602 8291
imp 8292 89
imp 8284 8293
imp 8294 89
imp 8295 89
all 8296
spec 1779 1 2754
spec 1778 5 8298
imp 2032 89
all 8300
imp 8301 89
imp 1913 89
all 8303
= 25 285
imp 8305 89
all 8306
imp 8307 89
imp 8308 2041
= 25 621
imp 8310 89
all 8311
imp 8312 89
imp 8313 2041
all 8314
spec 8315 1 2754
spec 8309 17 8316
= 7 322
imp 8318 89
all 8319
imp 8320 89
spec 247 1 2754
spec 246 127 8322
= 128 322
imp 8324 89
all 8325
imp 8326 89
imp 739 201
imp 2012 8328
= 769 17
imp 8330 89
all 8331
imp 8332 89
= 769 5
imp 8334 89
all 8335
imp 8336 89
imp 123 8337
imp 8333 8338
all 8339
spec 140 208 2754
spec 8340 17 8341
spec 8329 412 8342
mp 8292 2754 2754
intro 8344
intro 8345
mp 8294 2754 8346
intro 8347
dne 8348
= 0 17
imp 8350 89
= 2 127
imp 8352 89
all 8353
imp 8354 89
spec 4815 17 4816
spec 112 17 2754
mp 8355 8356 8357
subst 206 0 17 2754 4821
mp 942 2754 8359
intro 8360
mp 8351 8358 8361
mp 602 8349 8362
mp 532 2754 2754
intro 8364
intro 8365
mp 8290 8363 8366
intro 8367
dne 8368
mp 532 8343 8369
mp 8327 8370 2754
mp 8321 8323 8371
mp 477 8317 8372
imp 2063 1897
all 8374
imp 8375 89
imp 606 8376
imp 8377 89
imp 8378 89
imp 481 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
spec 8382 1 2754
= 17 127
imp 1534 8386
= 328 285
imp 8388 89
all 8389
imp 8390 89
+ 1342 127
= 8392 142
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 1954 8397
imp 8398 89
imp 8391 8399
imp 8400 89
imp 8387 8401
imp 8402 89
imp 2063 397
imp 606 8404
all 8405
imp 8406 89
imp 481 8407
imp 8408 89
imp 8409 89
imp 525 8410
imp 8411 89
imp 8412 8381
imp 8403 8413
= 5 142
imp 2176 8415
= 328 621
imp 8417 89
all 8418
imp 8419 89
+ 1579 17
= 8421 285
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
imp 787 8426
imp 8427 89
imp 8420 8428
imp 8429 89
imp 8416 8430
imp 8431 89
imp 2799 397
imp 525 8433
all 8434
imp 8435 89
imp 2063 8436
imp 8437 89
imp 8438 89
imp 397 8439
imp 8440 89
imp 2799 8404
all 8442
imp 8443 89
imp 481 8444
imp 8445 89
imp 8446 89
imp 2063 8447
imp 8448 89
imp 8441 8449
imp 8432 8450
all 8451
imp 2762 2007
+ 2223 17
= 8454 127
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 947 8459
imp 8460 89
imp 4806 8461
imp 8462 89
imp 8453 8463
imp 8464 89
imp 2168 397
imp 525 8466
all 8467
imp 8468 89
imp 2799 8469
imp 8470 89
imp 8471 89
imp 397 8472
imp 8473 89
imp 2168 1790
all 8475
imp 8476 89
imp 525 8477
imp 8478 89
imp 8479 89
imp 2799 8480
imp 8481 89
imp 8474 8482
imp 8465 8483
all 8484
all 8485
spec 2037 127 2754
spec 8486 17 8487
spec 8452 5 8488
spec 8414 1 8489
mp 2024 8490 2754
mp 1913 8491 2754
mp 2032 8385 8492
intro 8493
mp 8384 2754 8494
intro 8495
gen 8496
mp 8304 8373 8497
intro 8498
dne 8499
mp 8302 2754 8500
intro 8501
gen 8502
mp 8297 8299 8503
intro 8504
dne 8505
mp 2041 2754 8506
intro 8507
subst 8272 0 5 4831 8276
mp 8258 8259 8509
intro 8510
mp 2041 2754 8511
intro 8512
mp 2358 8508 8513
intro 8514
dne 8515
intro 8516
gen 8517
gen 8518
intro 8519
gen 8520
mp 8242 8283 8521
mp 2045 8233 8522
intro 8523
imp 481 8404
all 8525
imp 8526 89
imp 481 8527
imp 8528 89
imp 8529 89
imp 606 8530
imp 8531 89
imp 8532 8381
imp 2063 1781
all 8534
imp 8535 89
imp 397 8536
imp 8537 89
imp 8538 89
imp 481 8539
imp 8540 89
imp 525 8404
all 8542
imp 8543 89
imp 481 8544
imp 8545 89
imp 8546 89
imp 397 8547
imp 8548 89
imp 8541 8549
all 8550
spec 1801 17 2754
spec 8551 127 8552
spec 8533 1 8553
+ 142 1342
= 1839 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
+ 142 8004
+ 285 1579
= 8563 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8412 8532
imp 8571 8572
* 628 5
+ 285 8574
+ 127 2223
= 8575 8576
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 481 8433
all 8584
imp 8585 89
imp 2063 8586
imp 8587 89
imp 8588 89
imp 606 8589
imp 8590 89
imp 8591 8441
imp 8583 8592
all 8593
* 794 5
+ 142 8595
+ 127 2731
= 8596 8597
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 606 8466
all 8605
imp 8606 89
imp 2799 8607
imp 8608 89
imp 8609 89
imp 525 8610
imp 8611 89
imp 8612 8474
imp 8604 8613
all 8614
all 8615
spec 1918 127 2754
spec 8616 5 8617
spec 8594 17 8618
spec 8573 1 8619
imp 1534 1744
+ 1342 5
= 8622 142
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 1964 8627
imp 8628 89
imp 8391 8629
imp 8630 89
imp 8621 8631
imp 8632 89
+ 17 8004
= 8634 8564
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8633 8641
imp 940 5030
= 1764 285
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 349 8648
imp 8649 89
imp 332 8650
imp 8651 89
imp 8643 8652
imp 8653 89
+ 621 370
= 1817 8655
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 8654 8662
all 8663
spec 2005 17 2754
spec 8664 127 8665
spec 8642 5 8666
mp 2024 8667 2754
mp 8562 8620 8668
mp 1913 8669 2754
mp 1905 8554 8670
intro 8671
intro 8672
gen 8673
gen 8674
gen 8675
gen 8676
mp 2038 8524 8677
intro 8678
imp 942 206
+ 163 1
= 8681 142
imp 8682 89
imp 1923 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 602 8688
imp 8689 89
imp 8680 8690
imp 8691 89
imp 8692 89
all 8693
= 1730 285
imp 8695 89
imp 532 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 332 8701
imp 8702 89
imp 1941 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
spec 1949 17 2754
spec 8708 5 8709
+ 285 1006
= 1862 8711
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
spec 8716 1 2754
+ 5 70
* 17 0
+ 127 8721
= 8720 8722
spec 1997 0 2754
= 1817 1
+ 163 17
= 8726 1
+ 142 2758
= 1 8728
= 8728 1
add0 127
law 8731
= 8728 143
mul0 17
law 8734
refl 8722
law 8736
subst 8733 8721 0 8735 8737
subst 8730 5133 127 8732 8738
subst 8729 8722 127 8739 8737
= 5 127
imp 942 8741
+ 370 17
= 8743 142
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 844 8748
imp 8749 89
imp 602 8750
imp 8751 89
imp 8742 8752
imp 8753 89
= 162 285
imp 8755 89
imp 1964 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 473 8761
imp 8762 89
imp 4075 8763
imp 8764 89
imp 1409 5030
+ 1006 5
= 8767 285
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 1923 8772
imp 8773 89
imp 473 8774
imp 8775 89
imp 8766 8776
imp 8777 89
imp 8778 8682
imp 8765 8779
= 7 621
imp 8781 89
all 8782
imp 8783 89
+ 3610 1
= 8785 621
imp 8786 89
imp 8784 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8391 8792
imp 8793 89
imp 1597 8794
imp 8795 89
imp 1534 2789
= 8622 621
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 1964 8802
imp 8803 89
imp 8391 8804
imp 8805 89
imp 8797 8806
imp 8807 89
imp 8808 1966
imp 8796 8809
all 8810
= 1924 628
imp 8812 89
imp 1923 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 602 8818
imp 8819 89
imp 943 8820
imp 8821 89
imp 942 2800
= 1746 628
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
imp 532 8828
imp 8829 89
imp 602 8830
imp 8831 89
imp 8823 8832
imp 8833 89
= 1730 621
imp 8834 8835
imp 8822 8836
all 8837
all 8838
spec 1993 127 2754
spec 8839 17 8840
spec 8811 1 8841
spec 8780 5 8842
mp 8692 8843 2754
mp 8754 8844 2754
subst 8727 127 8722 8740 8845
+ 1438 5
= 1 8726
= 8726 42
refl 1764
law 8850
subst 8849 70 1438 7787 8851
subst 8848 1764 8847 8852 8851
+ 5 1438
= 25 42
spec 15 5 2754
spec 8855 1438 8856
= 1817 25
refl 8720
law 8859
subst 8858 70 1438 7787 8860
subst 8725 8854 8847 8857 8861
subst 8725 8847 1764 8853 8862
subst 8725 1764 8722 8846 8863
mp 8723 8724 8864
intro 8865
mp 1999 8719 8866
intro 8867
mp 8718 2754 8868
intro 8869
gen 8870
mp 8694 8710 8871
intro 8872
dne 8873
intro 8874
gen 8875
gen 8876
gen 8877
mp 2006 8679 8878
intro 8879
+ 1955 1
= 8881 285
imp 8882 89
imp 1964 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 473 8888
imp 8889 89
imp 1410 8890
imp 8891 89
imp 8778 1928
imp 8892 8893
imp 473 8894
imp 8808 1969
imp 8796 8896
imp 8391 8897
all 8898
imp 8835 89
imp 532 8900
imp 8901 89
imp 8834 8902
imp 8822 8903
imp 602 8904
all 8905
all 8906
spec 1987 127 2754
spec 8907 17 8908
spec 8899 5 8909
spec 8895 1 8910
mp 602 8911 8362
mp 1935 8912 2754
mp 1757 8913 2754
mp 1731 2754 2754
intro 8915
intro 8916
mp 1733 8914 8917
intro 8918
dne 8919
mp 1731 2754 8920
intro 8921
= 554 1
mp 1745 2754 2754
intro 8924
intro 8925
mp 1756 2754 8926
intro 8927
dne 8928
mp 942 8929 2754
spec 3 1 2754
= 554 13
= 462 1
* 0 5
spec 49 5 2754
= 462 1438
subst 8936 17 0 2754 7675
subst 8933 8934 0 8935 8937
refl 1730
law 8939
subst 8932 69 0 8938 8940
subst 8923 2 1 8931 8941
subst 8923 1 127 8930 8942
mp 1731 2754 8943
intro 8944
mp 1005 8922 8945
intro 8946
dne 8947
intro 8948
intro 8949
gen 8950
gen 8951
gen 8952
gen 8953
mp 1994 8880 8954
intro 8955
mp 1932 2754 2754
intro 8957
intro 8958
mp 1934 2754 8959
intro 8960
dne 8961
mp 602 8962 2754
= 554 142
imp 8964 89
imp 2012 8965
imp 8966 89
= 2013 285
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 2012 8972
imp 8973 89
imp 1954 8969
imp 8975 89
+ 2280 1
= 8977 621
imp 8978 89
imp 8784 8979
imp 8980 89
imp 2007 89
imp 3948 8982
+ 1955 5
= 8984 285
imp 8985 89
imp 620 8986
imp 8987 89
= 769 621
imp 8989 89
all 8990
imp 8991 89
+ 2280 17
= 8993 621
imp 8994 89
imp 8992 8995
imp 8996 89
+ 1829 1
= 8998 621
imp 8999 89
imp 8784 9000
imp 9001 89
= 142 5
imp 9003 1971
imp 9004 89
imp 9002 9005
imp 8997 9006
= 323 628
imp 9008 89
all 9009
imp 9010 89
+ 2321 127
= 9012 628
imp 9013 89
imp 9011 9014
imp 9015 89
= 7 628
imp 9017 89
all 9018
imp 9019 89
+ 8004 1
= 9021 628
imp 9022 89
imp 9020 9023
imp 9024 89
= 285 5
imp 3948 89
imp 9026 9027
imp 9028 89
imp 9025 9029
imp 9016 9030
all 9031
= 769 794
imp 9033 89
all 9034
imp 9035 89
+ 5807 17
= 9037 794
imp 9038 89
imp 9036 9039
imp 9040 89
= 7 794
imp 9042 89
all 9043
imp 9044 89
+ 8574 1
= 9046 794
imp 9047 89
imp 9045 9048
imp 9049 89
= 621 5
imp 9051 1971
imp 9052 89
imp 9050 9053
imp 9041 9054
all 9055
all 9056
= 769 827
imp 9058 89
all 9059
imp 9060 89
* 794 127
+ 9062 17
= 9063 827
imp 9064 89
imp 9061 9065
imp 9066 89
= 7 827
imp 9068 89
all 9069
imp 9070 89
+ 8595 1
= 9072 827
imp 9073 89
imp 9071 9074
imp 9075 89
imp 9076 1973
imp 9067 9077
all 9078
all 9079
all 9080
= 1956 1309
imp 9082 89
imp 1954 9083
imp 9084 89
= 1965 1309
imp 9086 89
imp 1964 9087
imp 9088 89
imp 9089 1973
imp 9085 9090
all 9091
all 9092
all 9093
all 9094
spec 1980 285 2754
spec 9095 142 9096
spec 9081 127 9097
spec 9057 5 9098
spec 9032 1 9099
spec 9007 17 9100
mp 8988 9101 2754
mp 8976 9102 2754
mp 2007 2754 2754
intro 9104
intro 9105
mp 8983 9103 9106
intro 9107
dne 9108
subst 8981 5 17 9109 2754
intro 9110
mp 1954 2754 2754
mp 8968 9112 2754
intro 9113
mp 8976 9111 9114
mp 1960 2754 9115
intro 9116
gen 9117
mp 8970 2754 9118
intro 9119
dne 9120
intro 9121
mp 8971 2754 2754
intro 9123
intro 9124
mp 8973 2754 9125
intro 9126
dne 9127
mp 8971 9122 9128
intro 9129
mp 2012 2754 2754
intro 9131
intro 9132
mp 8973 2754 9133
intro 9134
dne 9135
mp 2012 9130 9136
intro 9137
imp 1409 8415
imp 473 8974
imp 9140 89
imp 9139 9141
mp 9140 2754 2754
intro 9143
intro 9144
mp 9142 2754 9145
intro 9146
dne 9147
mp 473 9148 2754
mp 8974 9138 9149
intro 9150
mp 1925 2754 2754
intro 9152
intro 9153
mp 1927 2754 9154
intro 9155
dne 9156
mp 1925 9151 9157
intro 9158
mp 1923 2754 2754
intro 9160
intro 9161
mp 1927 2754 9162
intro 9163
dne 9164
mp 1923 9159 9165
intro 9166
mp 1928 9167 2754
mp 8967 2754 9168
intro 9169
gen 9170
mp 1930 8963 9171
intro 9172
dne 9173
intro 9174
intro 9175
intro 9176
gen 9177
gen 9178
gen 9179
gen 9180
mp 1988 8956 9181
intro 9182
= 285 208
imp 9184 89
all 9185
spec 451 142 2754
= 328 412
imp 9188 89
all 9189
imp 9190 89
= 328 322
imp 9192 89
all 9193
imp 9194 89
= 323 5
imp 9196 89
all 9197
imp 9198 89
imp 9199 361
imp 9195 9200
imp 123 361
imp 332 9202
all 9203
spec 140 51 2754
spec 9204 183 9205
spec 9201 142 9206
imp 112 356
spec 190 0 2754
spec 9208 17 9209
mp 8355 9210 8357
mp 9191 9207 9211
intro 9112
intro 9213
mp 1959 2754 9214
intro 9215
dne 9216
mp 1954 9212 9217
mp 8391 9187 9218
= 142 17
imp 1635 89
imp 9220 9221
imp 9222 89
= 323 6
imp 9224 89
all 9225
imp 9226 89
* 208 142
+ 9228 127
= 9229 621
imp 9230 89
imp 9227 9231
imp 9232 89
* 208 17
+ 9234 5
= 9235 621
imp 9236 89
imp 188 9237
imp 9238 89
= 128 285
imp 9240 89
all 9241
imp 9242 89
= 1403 127
imp 9244 89
all 9245
imp 9246 89
= 1528 5
imp 9248 89
all 9249
imp 9250 89
= 8 621
imp 9252 89
all 9253
imp 9254 89
= 285 1
imp 9255 9256
imp 9251 9257
spec 229 142 2754
spec 9258 17 9259
= 769 183
imp 9261 89
all 9262
imp 9263 89
* 6 127
+ 9265 17
= 9266 628
+ 58 142
= 9268 628
imp 9269 477
imp 9267 9270
imp 9264 9271
= 323 412
imp 9273 89
all 9274
imp 9275 89
* 183 5
+ 9277 127
= 9278 794
* 183 1
+ 9280 285
= 9281 794
imp 9282 219
imp 9279 9283
imp 9276 9284
all 9285
= 2575 322
imp 9287 89
all 9288
imp 9289 89
* 412 5
+ 9291 142
= 9292 827
= 691 827
imp 9294 219
imp 9293 9295
imp 9290 9296
all 9297
all 9298
= 673 1309
= 676 1309
imp 9301 219
imp 9300 9302
imp 671 9303
all 9304
all 9305
all 9306
= 673 1536
= 676 1536
imp 9309 219
imp 9308 9310
imp 671 9311
all 9312
all 9313
all 9314
all 9315
spec 685 621 2754
spec 9316 1 9317
spec 9307 5 9318
spec 9299 127 9319
spec 9286 17 9320
spec 9272 142 9321
mp 188 9322 2754
mp 9236 9323 2754
mp 9230 9324 2754
mp 9247 9260 9325
= 2575 183
imp 9327 89
all 9328
imp 9329 89
* 6 285
+ 9331 142
= 9332 628
+ 58 17
= 9334 628
imp 9335 9255
imp 9333 9336
imp 9330 9337
= 2891 412
imp 9339 89
all 9340
imp 9341 89
+ 9277 285
= 9343 794
+ 9280 127
= 9345 794
imp 9346 219
imp 9344 9347
imp 9342 9348
all 9349
= 2961 322
imp 9351 89
all 9352
imp 9353 89
+ 9291 621
= 9355 827
imp 9356 9295
imp 9354 9357
all 9358
all 9359
spec 9307 127 9318
spec 9360 5 9361
spec 9350 142 9362
spec 9338 17 9363
mp 9227 9364 2754
mp 9230 9365 2754
mp 9236 9366 2754
mp 9243 9326 9367
mp 9220 2754 9368
+ 9228 5
= 9229 9370
+ 1 142
= 9372 42
imp 9373 9220
= 3949 13
imp 9375 9026
all 9376
spec 46 127 2754
spec 9377 5 9378
spec 9374 9228 9379
= 9332 1
= 628 1
= 9266 9334
refl 142
law 9384
subst 2789 142 17 9368 9385
refl 9235
law 9387
subst 9383 17 142 9386 9388
= 1 9266
subst 9390 9235 621 2754 9388
subst 9382 9235 9370 9389 9391
subst 9381 621 9370 9392 2754
mp 9371 9380 9393
mp 1635 9369 9394
intro 9395
intro 9396
mp 9236 2754 2754
intro 9398
intro 9399
mp 9238 2754 9400
intro 9401
dne 9402
mp 9236 9397 9403
intro 9404
mp 188 2754 2754
intro 9406
intro 9407
mp 9238 2754 9408
intro 9409
dne 9410
mp 188 9405 9411
intro 9412
+ 1150 17
= 9414 628
imp 9415 89
imp 8337 9416
imp 9417 89
subst 9418 285 208 2754 2754
mp 9239 9413 9419
intro 9420
mp 9230 2754 2754
intro 9422
intro 9423
mp 9232 2754 9424
intro 9425
dne 9426
mp 9230 9421 9427
intro 9428
mp 9227 2754 2754
intro 9430
intro 9431
mp 9232 2754 9432
intro 9433
dne 9434
mp 9227 9429 9435
intro 9436
= 2575 5
imp 9438 89
all 9439
imp 9440 89
+ 5736 142
= 9442 628
imp 9443 89
imp 9441 9444
imp 9445 89
subst 9446 285 208 2754 2754
mp 9233 9437 9447
mp 9223 2754 9448
intro 9449
gen 9450
mp 9186 9219 9451
intro 9452
dne 9453
intro 9454
intro 9455
gen 9456
gen 9457
gen 9458
gen 9459
gen 9460
gen 9461
mp 1981 9183 9462
intro 9463
= 1730 142
imp 9465 89
imp 532 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 361 9474
spec 1742 5 2754
spec 9475 1 9476
spec 4815 1 4816
spec 112 1 2754
mp 112 9478 9479
subst 206 0 1 2754 4821
mp 206 2754 9481
intro 9482
mp 4771 9480 9483
mp 361 9477 9484
imp 8694 89
imp 1409 206
imp 1969 89
all 9488
imp 9489 89
imp 473 9490
imp 9491 89
imp 9487 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
spec 9495 5 2754
imp 1928 8892
imp 1969 8796
all 9500
imp 8902 8822
all 9502
all 9503
spec 1939 127 2754
spec 9504 17 9505
spec 9501 5 9506
spec 9499 1 9507
mp 1734 9508 2754
mp 1935 9498 9509
intro 9510
mp 9497 2754 9511
intro 9512
gen 9513
mp 1736 2754 9514
intro 9515
dne 9516
mp 9486 2754 9517
intro 9518
gen 9519
mp 1739 9485 9520
intro 9521
dne 9522
mp 1948 2754 9523
intro 9524
imp 206 1493
+ 2501 1
= 9527 17
imp 9528 89
imp 349 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
imp 361 9534
imp 9535 89
imp 9526 9536
imp 9537 89
spec 1946 0 2754
intro 4821
mp 9526 2754 9540
spec 4772 1 4773
mp 361 9542 2754
subst 2663 1 0 2754 5706
mp 4770 9543 9544
intro 9545
dne 9546
intro 9547
mp 9535 9541 9548
intro 9549
mp 9538 9539 9550
intro 9551
mp 1948 2754 9552
intro 9553
mp 207 9525 9554
intro 9555
dne 9556
gen 9557
gen 9558
mp 1950 9464 9559
intro 9560
spec 4772 17 4773
= 328 183
imp 9563 89
all 9564
imp 9565 89
imp 201 361
imp 9566 9567
spec 9204 208 9205
spec 9568 17 9569
spec 9208 1 9209
mp 112 9571 9479
mp 356 9570 9572
mp 1733 2754 8366
intro 9574
dne 9575
mp 532 9573 9576
mp 602 9562 9577
refl 17
law 9579
subst 1744 17 0 2754 9580
mp 8350 9578 9581
intro 9582
dne 9583
intro 9584
mp 943 2754 9585
spec 1929 1 2754
mp 1734 9587 2754
intro 9588
intro 9589
mp 1932 9586 9590
intro 9591
intro 9592
gen 9593
gen 9594
gen 9595
gen 9596
mp 1940 9561 9597
intro 9598
+ 127 69
+ 0 70
= 9600 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
spec 1827 1 2754
spec 1826 5 9609
+ 142 69
= 9611 9601
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
+ 142 70
= 9600 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
+ 142 163
+ 285 370
= 9627 9628
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
+ 285 163
+ 17 370
= 9636 9637
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
= 9627 9637
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9644 9651
imp 9635 9652
+ 285 1861
= 9654 1872
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
= 9654 1863
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 1870 9668
imp 9661 9669
all 9670
spec 1859 1 2754
spec 1858 5 9672
spec 9671 17 9673
spec 9653 0 9674
+ 127 70
= 9611 9676
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
= 1817 9628
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9644 9690
spec 1882 1 2754
spec 1881 17 9692
spec 9691 5 9693
= 70 285
imp 9695 89
all 9696
imp 9697 89
+ 285 8004
+ 17 1579
= 9699 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9707 9644
imp 9698 9708
= 370 621
imp 9710 89
all 9711
imp 9712 89
+ 127 8574
+ 17 2223
= 9714 9715
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 1870
imp 9713 9723
all 9724
spec 1892 1 2754
spec 1891 127 9726
spec 9725 17 9727
spec 9709 5 9728
mp 1902 2754 2754
intro 9730
intro 9731
mp 1904 2754 9732
intro 9733
dne 9734
mp 606 2754 2754
intro 9736
intro 9737
mp 1901 9735 9738
intro 9739
dne 9740
mp 606 9729 9741
mp 1838 9742 2754
mp 9683 9694 9743
mp 9626 9675 9744
spec 1895 1 2754
spec 1894 17 9746
mp 525 2754 2754
intro 9748
intro 9749
mp 1904 2754 9750
intro 9751
dne 9752
mp 525 9747 9753
mp 9618 9745 9754
mp 9608 9610 9755
mp 397 2754 9756
mp 606 2754 9741
imp 2063 525
imp 481 9759
all 9760
imp 9761 89
imp 9698 9762
imp 9763 89
imp 9764 89
imp 7801 9765
mp 9764 2754 2754
intro 9767
intro 9768
mp 9766 2754 9769
intro 9770
dne 9771
mp 9761 2754 2754
intro 9773
intro 9774
mp 9763 9772 9775
intro 9776
dne 9777
spec 9760 1 9778
+ 285 69
= 9780 9601
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
spec 1826 127 9609
= 9780 9619
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
+ 621 163
= 9796 9628
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
= 9796 9637
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9644 9810
imp 9803 9811
+ 628 1861
= 9813 1872
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
= 9813 1863
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 1870 9827
imp 9820 9828
all 9829
spec 1858 127 9672
spec 9830 17 9831
spec 9812 0 9832
+ 285 70
= 9611 9834
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
spec 9691 127 9693
= 70 621
imp 9843 89
all 9844
imp 9845 89
= 8575 9715
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 9644
imp 9846 9854
= 370 628
imp 9856 89
all 9857
imp 9858 89
+ 127 8595
+ 17 2731
= 9860 9861
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 1870
imp 9859 9869
all 9870
spec 1891 142 9726
spec 9871 17 9872
spec 9855 127 9873
mp 481 9874 2754
+ 142 1579
= 9699 9876
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
+ 621 8574
= 9884 9715
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
+ 17 8574
+ 621 2223
= 9892 9893
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9891 9900
+ 17 8595
= 9902 8597
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9868 9909
all 9910
spec 1882 142 2754
spec 9911 127 9912
spec 9901 17 9913
mp 9883 9914 2754
mp 8571 9875 9915
mp 9841 9842 9916
mp 9795 9833 9917
mp 525 9747 2754
mp 9618 9918 9919
mp 9787 9788 9920
mp 606 9779 9921
mp 481 9922 2754
intro 9923
intro 9924
gen 9925
mp 1907 9758 9926
intro 9927
mp 1910 9757 9928
intro 9929
intro 9930
intro 9931
gen 9932
gen 9933
gen 9934
gen 9935
mp 1919 9599 9936
intro 9937
+ 0 1006
= 1862 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
+ 17 2758
= 9947 1818
imp 9948 89
all 9949
imp 9950 89
spec 9944 0 2754
+ 5 8721
= 9953 9601
spec 9949 1 2754
= 9947 1
= 163 1
+ 0 163
= 1 9958
= 9958 1
+ 0 1438
spec 3 1438 2754
= 9958 2
refl 9601
law 9964
subst 9963 70 1438 7787 9965
subst 9960 9961 1438 9962 9966
subst 9959 9601 1438 9967 9965
subst 9957 1438 9601 9968 7787
subst 7786 70 5 2754 7789
subst 1970 70 9601 9969 9970
+ 5 0
add0 5
law 9973
= 9947 25
refl 9953
law 9976
subst 9975 8721 0 8735 9977
subst 9956 9972 5 9974 9978
subst 9956 5 9601 9971 9979
mp 9954 9955 9980
intro 9981
mp 9951 9952 9982
intro 9983
mp 9946 2754 9984
intro 9985
gen 9986
mp 1038 2754 9987
intro 9988
dne 9989
intro 9990
gen 9991
gen 9992
mp 1896 9938 9993
intro 9994
+ 127 1579
= 8563 9996
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
+ 142 2223
= 8575 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
+ 621 8595
+ 285 2731
= 10012 10013
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
* 628 462
+ 285 10021
= 10022 10004
imp 10023 89
all 10024
imp 10025 89
spec 10018 69 2754
* 621 69
+ 142 10028
* 621 70
+ 127 10030
= 10029 10031
spec 10024 70 2754
= 10022 1
* 8002 5
+ 142 10035
* 628 127
* 10037 17
+ 285 10038
= 10039 1
+ 285 8002
= 10041 1
= 8563 1
+ 127 8003
* 10037 5
+ 142 10045
= 10046 1
* 17 621
* 1 10048
+ 10049 127
* 628 163
+ 142 10051
= 1 10052
= 10052 1
+ 127 10049
= 143 9372
spec 15 127 2754
spec 10056 10049 10057
= 10052 143
= 10051 1
* 621 1438
* 628 2487
= 10062 1
* 1 8002
* 5 10037
= 10065 59
* 1 628
= 2223 10067
spec 66 621 2754
spec 10068 17 10069
refl 10064
law 10071
subst 10066 8002 10048 10070 10072
* 3991 17
* 862 1
* 5 2223
= 10075 10076
spec 85 621 7169
spec 10077 17 10078
* 1579 17
* 8574 127
= 10081 1150
spec 10068 1 10069
refl 10080
law 10084
subst 10082 1579 3991 10083 10085
= 1 10081
* 8574 1
* 628 59
= 10088 10089
* 8595 1
* 794 59
= 10091 10092
all 10093
spec 86 621 2754
spec 10094 1 10095
spec 10090 17 10096
subst 10087 10080 10061 10097 10085
subst 10063 10080 10074 10086 10098
subst 10063 10074 10064 10079 10099
subst 10063 10064 10049 10073 10100
= 10051 2223
refl 10030
law 10103
subst 10102 70 1438 7787 10104
subst 10060 10061 10049 10101 10105
refl 10031
law 10107
subst 10059 10030 10049 10106 10108
subst 10054 10055 10050 10058 10109
subst 10053 10031 10050 10110 10108
= 10046 143
= 10045 1
* 10048 1
* 5594 5
= 10115 1
* 17 3991
* 127 862
= 10118 1
* 1438 621
spec 8148 621 8149
* 70 621
* 163 628
= 10123 10067
refl 10122
law 10125
subst 10124 70 1438 7787 10126
= 1 10123
spec 7185 621 8160
subst 10128 10122 10117 10129 10126
subst 10119 10122 10120 10127 10130
subst 10119 10120 10049 10121 10131
* 17 1579
* 127 8574
= 10134 370
refl 10133
law 10136
subst 10135 1579 3991 10083 10137
* 5594 1
* 127 2223
= 10139 10140
spec 8158 621 8159
spec 10141 1 10142
subst 10116 10133 10117 10138 10143
subst 10116 10117 10049 10132 10144
= 10045 64
refl 8003
law 10147
subst 10146 8002 10048 10070 10148
subst 10113 10114 10049 10145 10149
refl 10044
law 10151
subst 10112 8003 10049 10150 10152
subst 10047 10055 10050 10058 10153
subst 10047 10050 10031 10111 10154
+ 142 64
= 8563 10156
= 1 10037
refl 8002
law 10159
subst 10158 8002 285 2754 10160
refl 1831
law 10162
subst 10157 285 8002 10161 10163
subst 10043 10044 10031 10155 10164
subst 10042 1831 10031 10165 2754
+ 285 1438
= 10039 10167
refl 10036
law 10169
subst 10168 8002 285 2754 10170
subst 10040 1830 10031 10166 10171
* 5 10048
+ 10173 142
= 1 10039
+ 142 10173
spec 3995 10173 3996
= 10039 1403
= 10038 1
* 10048 5
* 5594 17
= 10181 1
* 17 1049
* 127 4189
= 10184 1
* 7165 621
= 8139 8165
spec 7186 17 7187
spec 10187 621 10188
* 69 621
* 462 628
= 10191 10067
refl 10190
law 10193
subst 10192 69 7165 7668 10194
= 1 10191
= 1295 8128
spec 8158 5 8159
spec 10197 621 10198
subst 10196 10190 10183 10199 10194
subst 10185 10190 10186 10195 10200
subst 10185 10186 10173 10189 10201
* 17 8004
* 628 17
* 127 10204
= 10205 370
spec 10068 5 10069
refl 10203
law 10208
subst 10206 8004 1049 10207 10209
spec 10141 5 10142
subst 10182 10203 10183 10210 10211
subst 10182 10183 10173 10202 10212
= 10038 1438
refl 10035
law 10215
subst 10214 8002 10048 10070 10216
subst 10179 10180 10173 10213 10217
subst 10178 10035 10173 10218 10170
subst 10040 10176 10174 10177 10219
subst 10175 10036 10174 10220 10170
= 10022 1403
= 10021 1
* 621 7165
* 628 2083
= 10225 1
* 5 8002
* 17 10037
= 10228 70
refl 10227
law 10230
subst 10229 8002 10048 10070 10231
* 1049 17
* 4189 1
* 17 2223
= 10234 10235
spec 7186 621 7187
spec 10236 17 10237
* 8004 17
* 10204 127
= 10240 1150
refl 10239
law 10242
subst 10241 8004 1049 10207 10243
= 1 10240
* 10204 1
* 628 70
= 10246 10247
spec 10094 5 10095
spec 10248 17 10249
subst 10245 10239 10224 10250 10243
subst 10226 10239 10233 10244 10251
subst 10226 10233 10227 10238 10252
subst 10226 10227 10173 10232 10253
= 10021 2223
refl 10028
law 10256
subst 10255 69 7165 7668 10257
subst 10223 10224 10173 10254 10258
refl 10029
law 10260
subst 10222 10028 10173 10259 10261
subst 10034 10176 10174 10177 10262
subst 10034 10174 10036 10221 10263
subst 10034 10036 10031 10172 10264
mp 10032 10033 10265
intro 10266
mp 10026 10027 10267
intro 10268
mp 10020 2754 10269
intro 10270
gen 10271
mp 1834 2754 10272
intro 10273
dne 10274
mp 10011 2754 10275
intro 10276
gen 10277
mp 1837 2754 10278
intro 10279
dne 10280
mp 10003 2754 10281
intro 10282
gen 10283
mp 1886 2754 10284
intro 10285
dne 10286
intro 10287
intro 10288
gen 10289
gen 10290
gen 10291
gen 10292
mp 1893 9995 10293
intro 10294
spec 8569 1 2754
= 1863 1862
spec 8557 5 2754
+ 142 3610
= 1 10299
refl 1862
law 10301
subst 10300 1862 1863 2754 10302
mp 10297 10298 10303
intro 10304
mp 8559 10296 10305
intro 10306
mp 8571 2754 10307
intro 10308
gen 10309
mp 1866 2754 10310
intro 10311
dne 10312
mp 8562 2754 10313
intro 10314
gen 10315
mp 1869 2754 10316
intro 10317
dne 10318
intro 10319
gen 10320
gen 10321
gen 10322
mp 1883 10295 10323
intro 10324
= 9699 9996
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
= 9884 10004
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
+ 628 8595
= 10340 10013
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
+ 794 6879
+ 621 2855
= 10348 10349
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
* 794 148
+ 628 10357
= 10358 10013
imp 10359 89
all 10360
imp 10361 89
spec 10354 150 2754
* 628 150
+ 621 10364
* 628 25
+ 142 10366
= 10365 10367
spec 10360 25 2754
= 10358 1
+ 621 10037
+ 10371 8574
* 794 142
+ 628 10373
* 794 17
+ 10374 10375
= 10376 1
+ 285 10204
+ 10378 8574
+ 621 9062
+ 10380 10375
= 10381 1
+ 8575 10204
+ 621 10375
+ 10384 9062
= 10385 1
+ 10004 10204
+ 285 8595
+ 10388 9062
= 10389 1
+ 4189 142
+ 10067 10391
* 794 150
+ 285 10393
= 1 10394
= 10394 1
+ 10067 4189
+ 142 10397
+ 1120 4206
+ 285 10399
= 10400 1
+ 142 4189
+ 10067 10402
+ 285 4206
+ 1120 10404
+ 1120 1
= 10405 10406
spec 3995 4189 3996
refl 10403
law 10409
subst 10407 10402 10391 10408 10410
+ 285 10406
+ 1120 1403
= 10412 10413
+ 621 8
+ 5 1528
= 10415 10416
all 10417
spec 34 142 2754
spec 10418 10067 10419
spec 10414 4189 10420
subst 10401 10403 10392 10411 10421
= 10394 1403
= 10393 1
* 628 42
+ 5 127
* 794 10426
= 10427 1
+ 2223 10204
+ 8595 9062
= 10430 1
+ 10067 10204
+ 1120 9062
= 10433 10406
* 1 794
= 2731 10435
spec 66 628 2754
spec 10436 17 10437
refl 10432
law 10439
subst 10434 10204 4189 10438 10440
+ 1 9062
= 10430 10442
spec 10436 1 10437
refl 10429
law 10445
subst 10443 2223 10067 10444 10446
subst 10431 10432 10397 10441 10447
* 794 8
+ 8595 2731
= 10449 10450
* 827 8
+ 6879 2855
= 10452 10453
all 10454
spec 74 628 2754
spec 10455 1 10456
spec 10451 17 10457
subst 10428 10429 10397 10448 10458
= 10393 2731
spec 5125 1 5126
refl 10366
law 10462
subst 10460 25 42 10461 10463
subst 10424 10425 10397 10459 10464
refl 10367
law 10466
subst 10423 10366 10397 10465 10467
subst 10396 10398 10392 10422 10468
subst 10395 10367 10392 10469 10467
+ 10067 142
+ 10471 4189
+ 1120 285
+ 10473 4206
= 10474 1
+ 10473 1
= 10476 10413
* 17 827
+ 10478 5
+ 10479 1
+ 10478 8
= 10480 10481
all 10482
spec 23 10067 2754
spec 10483 142 10484
spec 10477 4189 10485
subst 10475 10403 10392 10411 10486
+ 10471 10204
+ 10473 9062
= 10489 10476
refl 10488
law 10491
subst 10490 10204 4189 10438 10492
= 10389 10442
= 10388 1
+ 142 10067
spec 3995 10067 3996
= 10388 1403
refl 10004
law 10499
subst 10498 2223 10067 10444 10500
subst 10495 10496 10471 10497 10501
refl 10387
law 10503
subst 10494 10004 10471 10502 10504
subst 10390 10488 10472 10493 10505
subst 10390 10472 10392 10487 10506
subst 10390 10392 10367 10470 10507
= 10385 10442
refl 10383
law 10510
subst 10509 8575 10004 2754 10511
subst 10386 10387 10367 10508 10512
+ 4189 285
+ 862 10514
= 1 10385
+ 862 285
+ 10517 4189
* 17 794
+ 10519 621
+ 10520 4206
= 10521 1
+ 285 4189
+ 862 10523
+ 621 4206
+ 10519 10525
+ 10519 1
= 10526 10527
spec 3964 4189 3965
refl 10524
law 10530
subst 10528 10523 10514 10529 10531
+ 10520 1
+ 10519 1528
= 10533 10534
* 127 827
+ 10536 5
+ 10537 1
+ 10536 8
= 10538 10539
all 10540
spec 23 862 2754
spec 10541 285 10542
spec 10535 4189 10543
subst 10522 10524 10515 10532 10544
+ 10517 10204
+ 10520 9062
= 10547 10533
refl 10546
law 10549
subst 10548 10204 4189 10438 10550
= 10384 1
+ 285 862
spec 3964 862 3965
= 10384 1528
spec 10436 5 10437
refl 8575
law 10557
subst 10555 8574 862 10556 10558
subst 10552 10553 10517 10554 10559
subst 10509 8575 10517 10560 10511
subst 10386 10546 10518 10551 10561
subst 10386 10518 10515 10545 10562
subst 10516 10383 10515 10563 10511
+ 10514 862
+ 4206 621
+ 10566 10519
= 10567 1
+ 4189 10517
+ 4206 10527
+ 4206 1
+ 10519 10571
= 10570 10572
+ 4259 8
+ 4259 1
+ 5 10575
= 10574 10576
all 10577
spec 34 4189 2754
spec 10578 862 10579
spec 10573 285 10580
+ 4189 10553
+ 621 10519
+ 4206 10583
= 10584 10571
refl 10582
law 10586
subst 10585 10553 10517 10554 10587
+ 10566 1
+ 4206 1528
= 10589 10590
+ 4259 5
+ 10592 1
= 10593 10574
all 10594
spec 23 4189 2754
spec 10595 285 10596
spec 10591 862 10597
subst 10568 10582 10569 10588 10598
subst 10568 10569 10515 10581 10599
+ 10514 8574
+ 10566 10375
= 10602 10589
refl 10601
law 10604
subst 10603 8574 862 10556 10605
+ 1 10375
= 10381 10607
= 10380 1
= 10380 1528
refl 10378
law 10611
subst 10610 10204 4189 10438 10612
subst 10609 10523 10514 10529 10613
refl 10379
law 10615
subst 10608 10378 10514 10614 10616
subst 10382 10601 10565 10606 10617
subst 10382 10565 10515 10600 10618
subst 10382 10515 10383 10564 10619
subst 10382 10383 10367 10513 10620
= 10376 10607
refl 10372
law 10623
subst 10622 10371 10378 2754 10624
subst 10377 10379 10367 10621 10625
+ 5594 621
+ 862 10627
= 1 10376
+ 10627 862
* 142 794
+ 10631 628
+ 10632 10519
= 10633 1
+ 862 621
+ 5594 10635
+ 10631 10527
+ 10631 1
+ 10519 10638
= 10637 10639
* 285 827
+ 10641 8
+ 10641 1
+ 5 10643
= 10642 10644
all 10645
spec 34 5594 2754
spec 10646 862 10647
spec 10640 621 10648
+ 621 862
+ 5594 10650
+ 628 10519
+ 10631 10652
= 10653 10638
+ 1 628
= 2178 10655
spec 15 621 2754
spec 10656 862 10657
refl 10651
law 10659
subst 10654 10650 10635 10658 10660
+ 10632 1
+ 10631 2178
= 10662 10663
+ 10641 5
+ 10665 1
= 10666 10642
all 10667
spec 23 5594 2754
spec 10668 621 10669
spec 10664 862 10670
subst 10634 10651 10636 10661 10671
subst 10634 10636 10628 10649 10672
+ 10627 8574
+ 10632 10375
= 10675 10662
refl 10674
law 10677
subst 10676 8574 862 10556 10678
= 10374 1
+ 621 5594
spec 10656 5594 10657
= 10374 2178
spec 10436 127 10437
refl 10371
law 10685
subst 10683 10037 5594 10684 10686
subst 10680 10681 10627 10682 10687
subst 10622 10371 10627 10688 10624
subst 10377 10674 10630 10679 10689
subst 10377 10630 10628 10673 10690
subst 10629 10372 10628 10691 10624
+ 862 5594
+ 621 10693
+ 10519 10631
+ 628 10695
= 10696 1
+ 862 10681
+ 628 10631
+ 10519 10699
= 10700 10527
refl 10698
law 10702
subst 10701 10681 10627 10682 10703
+ 628 10527
+ 10519 2178
= 10705 10706
+ 794 8
+ 5 2685
= 10708 10709
all 10710
spec 34 621 2754
spec 10711 862 10712
spec 10707 5594 10713
subst 10697 10698 10628 10704 10714
= 10358 2178
= 10357 1
* 628 10426
+ 17 142
* 794 10719
= 10720 1
+ 8574 10037
+ 10375 10373
= 10723 1
+ 862 10037
+ 10519 10373
= 10726 10527
refl 10725
law 10728
subst 10727 10037 5594 10684 10729
+ 1 10373
= 10723 10731
refl 10722
law 10733
subst 10732 8574 862 10556 10734
subst 10724 10725 10693 10730 10735
* 794 25
+ 10375 2731
= 10737 10738
spec 10455 5 10456
spec 10739 127 10740
subst 10721 10722 10693 10736 10741
= 10357 2731
spec 10056 5 10057
refl 10364
law 10745
subst 10743 150 10426 10744 10746
subst 10717 10718 10693 10742 10747
refl 10365
law 10749
subst 10716 10364 10693 10748 10750
subst 10370 10694 10628 10715 10751
subst 10370 10628 10372 10692 10752
subst 10370 10372 10367 10626 10753
mp 10368 10369 10754
intro 10755
mp 10362 10363 10756
intro 10757
mp 10356 2754 10758
intro 10759
gen 10760
mp 10007 2754 10761
intro 10762
dne 10763
mp 10347 2754 10764
intro 10765
gen 10766
mp 10010 2754 10767
intro 10768
dne 10769
mp 10339 2754 10770
intro 10771
gen 10772
mp 1834 2754 10773
intro 10774
dne 10775
mp 10332 2754 10776
intro 10777
gen 10778
mp 1837 2754 10779
intro 10780
dne 10781
intro 10782
intro 10783
gen 10784
gen 10785
gen 10786
gen 10787
mp 1860 10325 10788
intro 10789
+ 127 161
= 1006 10791
imp 10792 89
all 10793
imp 10794 89
= 1006 161
imp 10796 89
all 10797
imp 10798 89
+ 142 5
= 1342 10800
imp 10801 89
all 10802
imp 10803 89
= 1342 142
imp 10805 89
all 10806
imp 10807 89
imp 10804 10808
imp 1346 10809
= 1579 18
imp 10811 89
all 10812
imp 10813 89
= 1579 17
imp 10815 89
all 10816
imp 10817 89
imp 10814 10818
imp 1622 10819
all 10820
spec 1815 127 2754
spec 10821 17 10822
spec 10810 163 10823
= 163 163
spec 10797 5 2754
refl 163
law 10827
mp 10825 10826 10828
intro 10829
mp 10799 10824 10830
= 370 1817
spec 10793 1 2754
= 1 10791
refl 1817
law 10835
subst 10834 1817 1818 2754 10836
+ 0 1861
= 1 10838
= 10838 1
+ 0 1150
spec 3 1150 2754
= 10838 2
refl 1818
law 10844
subst 10843 370 1150 7217 10845
subst 10840 10841 1150 10842 10846
subst 10839 1818 1150 10847 10845
subst 2757 1150 1818 10848 7217
subst 2757 1818 1817 10837 10849
mp 10832 10833 10850
intro 10851
mp 10795 10831 10852
mp 1887 2754 10853
intro 10854
gen 10855
mp 1821 2754 10856
intro 10857
dne 10858
mp 374 2754 10859
intro 10860
gen 10861
mp 1824 2754 10862
intro 10863
dne 10864
intro 10865
gen 10866
gen 10867
mp 1828 10790 10868
intro 10869
+ 5 17
= 370 10871
imp 10872 89
all 10873
imp 10874 89
= 1006 17
imp 10876 89
all 10877
imp 10878 89
= 1006 18
imp 10880 89
all 10881
imp 10882 89
imp 10883 1010
imp 10879 10884
= 1342 18
imp 10886 89
all 10887
imp 10888 89
imp 10889 1346
imp 1450 10890
all 10891
spec 1810 17 2754
spec 10892 1 10893
spec 10885 5 10894
mp 1043 10895 2754
spec 8855 1 8856
subst 1010 8 13 10897 2754
mp 10875 10896 10898
intro 10899
intro 10900
gen 10901
gen 10902
gen 10903
mp 1816 10870 10904
intro 10905
= 1006 2277
imp 10907 89
all 10908
= 1342 127
imp 10910 89
all 10911
imp 10912 89
+ 5872 1
= 10914 142
imp 10915 89
all 10916
imp 10917 89
spec 102 142 2754
subst 1622 0 17 9581 10919
intro 10920
= 128 0
imp 10922 89
all 10923
imp 10924 89
spec 1718 17 2754
+ 127 142
+ 10927 1
+ 0 142
= 10928 10929
imp 10930 89
all 10931
imp 10932 89
+ 10800 1
+ 0 5
= 10934 10935
imp 10936 89
all 10937
imp 10938 89
= 143 0
imp 10940 89
all 10941
imp 10942 89
imp 10939 10943
+ 584 1
= 10945 18
imp 10946 89
all 10947
imp 10948 89
= 1403 17
imp 10950 89
all 10951
imp 10952 89
imp 10949 10953
all 10954
spec 181 17 2754
spec 10955 0 10956
spec 10944 127 10957
= 10914 10929
imp 10959 89
all 10960
imp 10961 89
= 10928 5872
imp 10963 89
all 10964
imp 10965 89
+ 142 285
+ 10967 1
= 10968 5994
imp 10969 89
all 10970
imp 10971 89
+ 5994 1
= 10973 5
imp 10974 89
all 10975
imp 10976 89
= 10968 5
imp 10978 89
all 10979
imp 10980 89
imp 10977 10981
imp 10972 10982
+ 0 127
+ 285 621
+ 10985 1
= 10986 17
imp 10987 89
all 10988
imp 10989 89
= 10986 5
imp 10991 89
all 10992
imp 10993 89
imp 123 10994
imp 10990 10995
all 10996
+ 17 127
spec 140 10998 2754
spec 10997 2277 10999
spec 10983 10984 11000
= 10998 2277
= 10927 1
imp 11003 10981
spec 125 10998 2754
spec 11004 2277 11005
spec 10056 17 10057
refl 2277
law 11008
subst 5873 2277 10998 11007 11009
mp 11002 11006 11010
mp 10966 11001 11011
= 143 10929
imp 11013 89
all 11014
imp 11015 89
= 10973 285
imp 11017 89
all 11018
imp 11019 89
= 1403 5
imp 11021 89
all 11022
imp 11023 89
imp 11024 10977
imp 11020 11025
+ 621 285
+ 11027 1
= 11028 17
imp 11029 89
all 11030
imp 11031 89
= 11028 5
imp 11033 89
all 11034
imp 11035 89
imp 123 11036
imp 11032 11037
all 11038
spec 140 2277 2754
spec 11039 127 11040
spec 11026 10984 11041
mp 10918 11042 2754
= 127 10984
= 142 1
imp 11045 11024
spec 125 127 2754
spec 11046 10984 11047
= 1 10929
spec 3 127 2754
refl 10984
law 11051
subst 11049 10984 127 11050 11052
mp 11044 11048 11053
mp 11016 11043 11054
mp 10962 11012 11055
mp 10933 10958 11056
mp 10925 10926 11057
mp 942 10921 11058
intro 11059
= 8998 142
imp 11061 89
all 11062
imp 11063 89
= 10914 1829
imp 11065 89
all 11066
imp 11067 89
= 10973 8002
imp 11069 89
all 11070
imp 11071 89
+ 8002 1
= 11073 5
imp 11074 89
all 11075
imp 11076 89
imp 11077 10977
imp 11072 11078
spec 11039 1006 11040
spec 11079 127 11080
= 2277 1006
= 5872 1
imp 11083 10977
spec 125 2277 2754
spec 11084 1006 11085
= 1 1829
refl 1006
law 11088
subst 11087 1006 2277 2754 11089
mp 11082 11086 11090
mp 11068 11081 11091
= 8785 142
imp 11093 89
all 11094
imp 11095 89
= 8998 3610
imp 11097 89
all 11098
imp 11099 89
= 11073 6994
imp 11101 89
all 11102
imp 11103 89
+ 6994 1
= 11105 5
imp 11106 89
all 11107
imp 11108 89
imp 11109 11077
imp 11104 11110
+ 10037 1
= 11112 17
imp 11113 89
all 11114
imp 11115 89
= 11112 5
imp 11117 89
all 11118
imp 11119 89
imp 123 11120
imp 11116 11121
all 11122
spec 140 1006 2754
spec 11123 1861 11124
spec 11111 127 11125
= 1403 285
imp 11127 89
all 11128
imp 11129 89
= 1528 621
imp 11131 89
all 11132
imp 11133 89
= 11073 8004
imp 11135 89
all 11136
imp 11137 89
imp 123 11138
imp 11134 11139
= 2178 628
imp 11141 89
all 11142
imp 11143 89
+ 10204 1
= 11145 8574
imp 11146 89
all 11147
imp 11148 89
imp 123 11149
imp 11144 11150
all 11151
= 2685 127
imp 11153 89
all 11154
imp 11155 89
+ 10375 1
= 11157 163
imp 11158 89
all 11159
imp 11160 89
imp 123 11161
imp 11156 11162
all 11163
all 11164
spec 172 142 2754
spec 11165 142 11166
spec 11152 1 11167
spec 11140 5 11168
spec 107 142 2754
mp 11130 11169 11170
imp 401 393
spec 221 5 2754
spec 11172 1 11173
mp 215 11174 2754
mp 219 11171 11175
mp 11100 11126 11176
= 1861 127
= 3610 1
imp 11179 11109
spec 125 1861 2754
spec 11180 127 11181
mp 11178 11182 2754
mp 11096 11177 11183
mp 11064 11092 11184
mp 10918 11060 11185
mp 10913 2754 11186
intro 11187
= 1579 142
imp 11189 89
all 11190
imp 11191 89
spec 11190 1 2754
= 8555 5872
+ 1 8004
= 11195 9372
= 8004 142
imp 11196 11197
+ 1 10204
= 11199 13
= 10204 5
imp 11200 11201
all 11202
spec 46 1342 2754
spec 11203 127 11204
spec 11198 142 11205
= 9699 1
+ 3610 1342
+ 6994 8004
= 11209 1
* 285 25
* 621 150
= 11212 1
= 11212 1579
refl 11211
law 11215
subst 11214 25 5 2754 11216
subst 11213 1829 5872 2754 11217
= 1 11212
* 621 128
+ 6994 1579
= 11220 11221
* 628 8
+ 8574 2223
= 11223 11224
all 11225
spec 74 285 2754
spec 11226 17 11227
spec 11222 1 11228
subst 11219 11211 11208 11229 11216
subst 11210 11211 5872 11218 11230
= 9699 11195
= 1 6994
refl 3610
law 11234
subst 11233 3610 142 2754 11235
refl 8555
law 11237
subst 11232 142 3610 11236 11238
subst 11207 11208 5872 11231 11239
mp 11194 11206 11240
mp 10910 11193 11241
intro 11242
mp 11192 2754 11243
intro 11244
gen 11245
mp 122 2754 11246
intro 11247
dne 11248
mp 10913 2754 11249
intro 11250
mp 215 11188 11251
intro 11252
dne 11253
mp 10913 2754 11254
intro 11255
gen 11256
mp 10909 2754 11257
intro 11258
dne 11259
mp 10879 2754 11260
intro 11261
gen 11262
mp 373 2754 11263
intro 11264
dne 11265
intro 11266
intro 11267
gen 11268
gen 11269
gen 11270
mp 1811 10906 11271
intro 11272
mp 1786 2754 2754
intro 11274
intro 11275
mp 1788 2754 11276
intro 11277
dne 11278
mp 397 2754 2754
intro 11280
intro 11281
mp 1785 11279 11282
intro 11283
dne 11284
mp 397 2754 11285
mp 1788 2754 9750
intro 11287
dne 11288
mp 525 2754 11289
imp 606 525
imp 481 11291
all 11292
imp 11293 89
imp 7680 11294
imp 11295 89
imp 11296 89
imp 7801 11297
mp 11296 2754 2754
intro 11299
intro 11300
mp 11298 2754 11301
intro 11302
dne 11303
mp 11293 2754 2754
intro 11305
intro 11306
mp 11295 11304 11307
intro 11308
dne 11309
spec 11292 1 11310
mp 606 11311 2754
mp 525 11312 2754
intro 11313
intro 11314
gen 11315
mp 1792 11290 11316
intro 11317
mp 1795 11286 11318
intro 11319
intro 11320
gen 11321
gen 11322
gen 11323
mp 1802 11273 11324
intro 11325
imp 1757 89
all 11327
imp 11328 89
imp 8778 89
all 11330
imp 11331 89
spec 11330 1 2754
imp 1928 8778
imp 1969 8808
all 11335
imp 8902 8834
all 11337
all 11338
spec 1761 127 2754
spec 11339 17 11340
spec 11336 5 11341
spec 11334 1 11342
mp 1734 11343 2754
mp 1757 11333 11344
intro 11345
mp 11332 2754 11346
intro 11347
gen 11348
mp 1736 2754 11349
intro 11350
dne 11351
mp 11329 2754 11352
intro 11353
gen 11354
mp 1739 9485 11355
intro 11356
dne 11357
mp 1778 2754 11358
intro 11359
= 5 5
imp 206 11361
+ 59 17
= 11363 17
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
imp 201 11368
imp 11369 89
imp 361 11370
imp 11371 89
imp 11362 11372
imp 11373 89
spec 1776 5 2754
intro 3549
mp 11362 2754 11376
mp 11371 11377 9548
intro 11378
mp 11374 11375 11379
intro 11380
mp 1778 2754 11381
intro 11382
mp 207 11360 11383
intro 11384
dne 11385
gen 11386
gen 11387
mp 1780 11326 11388
intro 11389
mp 1745 2754 9585
mp 532 2754 9576
spec 1748 5 2754
mp 1733 2754 8917
intro 11394
dne 11395
mp 1731 11393 11396
intro 11397
mp 1750 11392 11398
intro 11399
intro 11400
mp 1754 11391 11401
intro 11402
intro 11403
gen 11404
gen 11405
gen 11406
gen 11407
mp 1762 11390 11408
intro 11409
spec 451 1 2754
mp 361 11411 2754
imp 8688 89
all 11413
imp 11414 89
imp 8701 89
all 11416
imp 11417 89
subst 1707 5 208 2754 3549
= 7 183
imp 11420 89
all 11421
imp 11422 89
+ 9280 5
= 11424 142
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
imp 11423 11429
imp 11430 89
imp 11431 89
all 11432
spec 429 1 2754
spec 428 17 11434
+ 9291 1
= 11436 285
imp 11437 89
imp 8321 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
= 7 667
imp 11447 89
all 11448
imp 11449 89
+ 672 1
= 11451 621
imp 11452 89
imp 11450 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
spec 11459 1 2754
imp 690 11426
imp 11463 89
spec 11441 5 2754
mp 690 2754 2754
mp 11425 11466 2754
intro 11467
mp 11464 11465 11468
intro 11469
mp 11443 11462 11470
intro 11471
mp 11461 2754 11472
intro 11473
gen 11474
mp 11427 2754 11475
intro 11476
dne 11477
intro 11478
mp 11428 2754 2754
intro 11480
intro 11481
mp 11430 2754 11482
intro 11483
dne 11484
mp 11428 11479 11485
intro 11486
mp 11423 2754 2754
intro 11488
intro 11489
mp 11430 2754 11490
intro 11491
dne 11492
mp 11423 11487 11493
intro 11494
mp 11431 11495 2754
mp 11446 2754 11496
intro 11497
gen 11498
mp 11433 11435 11499
intro 11500
dne 11501
subst 11418 208 5 11419 11502
mp 11415 2754 11503
intro 11504
gen 11505
mp 211 11412 11506
intro 11507
dne 11508
intro 11509
gen 11510
gen 11511
mp 1743 11410 11512
intro 11513
mp 102 2754 8103
spec 92 1 2754
mp 92 2754 11516
intro 2754
intro 11518
gen 11519
mp 1722 11517 11520
intro 11521
mp 1725 11515 11522
intro 11523
gen 11524
mp 1729 11514 11525
intro 11526
spec 229 1 2754
spec 228 0 11528
mp 1717 11529 2754
mp 112 11530 9479
intro 11531
gen 11532
mp 1719 11527 11533
intro 11534
imp 2255 2217
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11540 2231
imp 11541 89
imp 11542 89
imp 2381 11543
imp 11544 89
imp 11545 89
imp 2240 11546
imp 11547 89
imp 2176 1534
imp 4785 2383
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 11554 2391
imp 11555 89
imp 11556 89
imp 11549 11557
imp 11558 89
imp 11559 89
imp 5031 11560
imp 11561 89
= 17 142
imp 11562 11563
imp 11548 11564
imp 2930 7356
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
= 2731 127
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
imp 2771 11575
imp 2730 11576
imp 11577 89
imp 11570 11578
imp 11579 89
imp 11580 89
imp 6037 11581
imp 11582 89
imp 11583 89
imp 2916 11584
imp 11585 89
imp 2782 1635
imp 11586 11587
all 11588
imp 3044 9003
imp 6099 11590
all 11591
all 11592
imp 3092 1409
imp 3155 1409
imp 1351 3110
all 11596
all 11597
imp 11598 1371
imp 11599 89
imp 11600 89
imp 265 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
= 1150 827
imp 11610 89
imp 11609 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
= 3134 127
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
imp 3178 11621
imp 3133 11622
imp 11623 89
imp 11616 11624
imp 11625 89
imp 11626 89
imp 11595 11627
imp 11628 89
imp 11629 89
imp 11594 11630
imp 11631 89
imp 3189 1635
imp 11632 11633
all 11634
all 11635
all 11636
imp 3217 1409
imp 1351 3235
all 11639
all 11640
imp 11641 1371
imp 11642 89
imp 11643 89
imp 265 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 1568
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
= 3259 127
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
imp 1578 11662
imp 3258 11663
imp 11664 89
imp 11657 11665
imp 11666 89
imp 11667 89
imp 1535 11668
imp 11669 89
imp 11670 89
imp 11638 11671
imp 11672 89
imp 3295 1613
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
imp 11678 4346
imp 11679 89
imp 11680 89
imp 1597 11681
imp 11682 89
imp 11683 89
imp 3279 11684
imp 11685 89
imp 11686 1635
imp 11673 11687
all 11688
all 11689
all 11690
all 11691
spec 1642 285 2754
spec 11692 142 11693
spec 11637 5 11694
spec 11593 1 11695
spec 11589 127 11696
spec 11565 17 11697
mp 1634 11698 2754
mp 1595 11699 2754
mp 8741 2754 11700
intro 11701
gen 11702
mp 1705 2754 11703
intro 11704
dne 11705
intro 11706
gen 11707
intro 11708
gen 11709
gen 11710
gen 11711
gen 11712
mp 1714 11535 11713
intro 11714
= 8 51
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
imp 1667 89
spec 1648 1 2754
spec 1647 51 11722
spec 125 1 2754
spec 124 51 11724
spec 1668 1 2754
mp 1667 11726 2754
mp 1092 11725 11727
mp 11719 2754 11728
intro 11729
mp 11721 11723 11730
mp 1702 2754 11731
intro 11732
spec 1675 1 2754
spec 1674 51 11734
mp 11719 11735 2754
mp 1702 2754 11736
intro 11737
mp 11720 11733 11738
intro 11739
dne 11740
gen 11741
mp 1703 11715 11742
intro 11743
imp 1437 2601
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 1446 1347
imp 1308 11750
imp 11751 89
imp 11749 11752
imp 11753 89
imp 11754 89
imp 1410 11755
imp 11756 89
imp 11757 89
imp 1408 11758
imp 11759 89
imp 11760 1408
imp 1634 1596
all 11762
imp 2560 2403
all 11764
all 11765
spec 1526 127 2754
spec 11766 17 11767
spec 11763 5 11768
spec 11761 1 11769
mp 1022 11770 2754
mp 939 11771 2754
mp 940 2754 11772
intro 11773
gen 11774
mp 1024 2754 11775
intro 11776
dne 11777
intro 11778
gen 11779
intro 11780
gen 11781
gen 11782
mp 1676 11744 11783
intro 11784
spec 1662 1 2754
spec 1661 51 11786
mp 1667 11787 2754
mp 97 11788 7821
intro 11789
gen 11790
mp 1669 11785 11791
intro 11792
imp 393 1970
imp 136 11794
spec 229 5 2754
spec 11795 1 11796
imp 207 136
imp 1043 11798
spec 1652 5 2754
spec 11799 1 11800
mp 1039 11801 2754
mp 207 11802 2754
mp 123 11797 11803
spec 1652 1 2754
spec 1651 5 11805
mp 397 11806 2754
mp 2358 11807 2754
mp 219 11804 11808
mp 119 2754 11809
intro 11810
subst 119 0 5 4831 2754
intro 11812
= 48 17
imp 11814 89
all 11815
imp 11816 89
spec 1658 5 2754
subst 525 1 0 2754 2754
mp 11817 11818 11819
mp 940 11813 11820
subst 2663 1 5 11821 5706
mp 119 2754 11822
intro 11823
mp 207 11811 11824
intro 11825
dne 11826
mp 119 2754 11827
intro 11828
subst 1970 0 1 9544 2754
intro 11830
spec 1658 1 2754
subst 397 5 0 2754 2754
mp 1657 11832 11833
mp 206 11831 11834
mp 119 2754 11835
intro 11836
mp 2358 11829 11837
intro 11838
dne 11839
intro 11840
intro 11841
gen 11842
gen 11843
mp 1663 11793 11844
intro 11845
spec 49 1 2754
= 1 8934
refl 48
law 11849
subst 11848 48 5 2754 11850
subst 1970 48 0 11847 11851
mp 940 2754 11852
intro 11853
gen 11854
mp 1656 2754 11855
intro 11856
dne 11857
intro 11858
gen 11859
mp 1659 11846 11860
intro 11861
= 8681 17
imp 11863 89
all 11864
imp 11865 89
= 128 163
imp 11867 89
all 11868
imp 11869 89
= 143 161
imp 11871 89
all 11872
imp 11873 89
= 162 5
imp 11875 89
all 11876
imp 11877 89
imp 11878 739
imp 11874 11879
imp 123 11024
imp 10953 11881
all 11882
spec 140 17 2754
spec 11883 70 11884
spec 11880 5 11885
= 143 1861
imp 11887 89
all 11888
imp 11889 89
imp 361 11890
spec 388 17 2754
spec 11891 1 11892
mp 361 11893 9484
mp 11870 11886 11894
imp 9957 11878
spec 125 70 2754
spec 11896 5 11897
mp 1036 11898 2754
mp 11866 11895 11899
intro 11900
= 163 370
subst 11902 1 0 2754 7789
subst 9957 8721 0 8735 11903
subst 1970 70 0 11904 9970
mp 940 2754 11905
intro 11906
mp 207 11901 11907
mp 132 2754 11908
intro 11909
gen 11910
mp 1038 2754 11911
intro 11912
dne 11913
intro 11914
intro 11915
gen 11916
gen 11917
mp 1653 11862 11918
intro 11919
imp 939 1493
imp 942 1493
= 1150 127
imp 11923 89
imp 3904 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 1887 89
imp 1005 11930
imp 1004 11931
imp 11932 89
imp 11929 11933
imp 11934 89
imp 11935 89
imp 11922 11936
imp 11937 89
imp 11938 89
imp 11921 11939
imp 11940 89
imp 1407 1493
imp 1409 1493
imp 269 1325
all 11944
all 11945
imp 11946 1080
imp 11947 89
imp 11948 89
imp 265 11949
imp 11950 89
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 11957 2601
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 11962 11752
imp 11963 89
imp 11964 89
imp 11943 11965
imp 11966 89
imp 11967 89
imp 11942 11968
imp 11969 89
imp 11970 942
imp 1462 11971
= 1150 621
imp 11973 89
imp 4785 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
= 2223 127
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
imp 2177 11984
imp 2164 11985
imp 11986 89
imp 11979 11987
imp 11988 89
imp 11989 89
imp 11549 11990
imp 11991 89
imp 11992 89
imp 5031 11993
imp 11994 89
imp 2634 9003
imp 11995 11996
all 11997
all 11998
all 11589
all 12000
imp 4205 1568
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 1578 6088
imp 2854 12007
imp 12008 89
imp 12006 12009
imp 12010 89
imp 12011 89
imp 1535 12012
imp 12013 89
imp 12014 89
imp 4188 12015
imp 12016 89
imp 2845 1613
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 1578 2860
imp 2854 12023
imp 12024 89
imp 12022 12025
imp 12026 89
imp 12027 89
imp 1597 12028
imp 12029 89
imp 12030 89
imp 2814 12031
imp 12032 89
imp 12033 1635
imp 12017 12034
all 12035
all 12036
all 12037
all 12038
spec 1642 127 2754
spec 12039 17 12040
spec 12001 5 12041
spec 11999 1 12042
spec 1638 0 12043
spec 11972 17 12044
mp 1022 12045 2754
mp 11921 2754 9540
mp 11922 2754 9540
imp 3771 309
imp 12049 89
imp 12050 89
imp 265 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
* 51 17
= 12060 17
imp 12061 89
imp 12059 12062
imp 12063 89
spec 11927 51 2754
spec 320 127 2754
mp 12059 2754 12066
spec 56 17 2754
mp 12061 12067 12068
intro 12069
mp 12064 12065 12070
intro 12071
mp 11929 2754 12072
mp 11932 12073 11519
intro 12074
mp 11935 12048 12075
intro 12076
mp 11938 12047 12077
intro 12078
mp 11941 12046 12079
mp 940 2754 12080
intro 12081
gen 12082
mp 1024 2754 12083
intro 12084
dne 12085
intro 12086
gen 12087
intro 12088
gen 12089
gen 12090
mp 1649 11920 12091
intro 12092
imp 1532 89
= 8 285
imp 12095 89
all 12096
imp 12097 89
imp 12098 11045
imp 11024 12099
spec 229 127 2754
spec 12100 5 12101
imp 1566 2063
all 12103
imp 12104 1388
imp 1388 12104
imp 12106 89
imp 12105 12107
imp 1611 1612
all 12109
imp 2255 2382
all 12111
imp 4785 2799
all 12113
imp 12114 9247
imp 9247 12114
imp 12116 89
imp 12115 12117
imp 12118 89
imp 2265 12119
imp 12112 12120
imp 2177 12121
imp 2164 12122
imp 2721 2764
all 12124
imp 5086 2168
all 12126
= 1528 17
imp 12128 89
all 12129
imp 12130 89
imp 12127 12131
imp 12131 12127
imp 12133 89
imp 12132 12134
imp 12135 89
imp 2736 12136
imp 12125 12137
imp 2771 12138
imp 2730 12139
all 12140
imp 2845 994
all 12142
imp 4171 606
all 12144
= 2178 17
imp 12146 89
all 12147
imp 12148 89
imp 12145 12149
imp 12149 12145
imp 12151 89
imp 12150 12152
imp 12153 89
imp 2860 12154
imp 12143 12155
imp 1005 12156
imp 2854 12157
all 12158
all 12159
imp 3170 994
all 12161
imp 11609 606
all 12163
imp 12164 1388
imp 1388 12164
imp 12166 89
imp 12165 12167
imp 12168 89
imp 3139 12169
imp 12162 12170
imp 1005 12171
imp 3133 12172
all 12173
all 12174
all 12175
spec 1401 285 2754
spec 12176 127 12177
spec 12160 142 12178
spec 12141 5 12179
spec 12123 1 12180
= 2178 5
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 12186 9020
spec 351 285 2754
spec 12187 51 12188
mp 12094 12189 2754
mp 1577 12181 12190
mp 1578 12191 2754
imp 2399 12112
imp 2782 12125
all 12194
imp 2871 12143
all 12196
all 12197
spec 1474 285 2754
spec 12198 142 12199
spec 12195 5 12200
spec 12193 1 12201
mp 1634 12202 2754
mp 12110 12192 12203
imp 2399 2390
imp 2782 2773
all 12206
imp 2871 2862
all 12208
all 12209
spec 1479 285 2754
spec 12210 142 12211
spec 12207 5 12212
spec 12205 1 12213
mp 1634 12214 2754
mp 1577 12215 12190
mp 1578 12216 2754
mp 1623 12204 12217
mp 12105 2754 2754
intro 12219
intro 12220
mp 12108 12218 12221
intro 12222
dne 12223
imp 11562 12114
imp 2721 2168
all 12226
imp 2782 12227
all 12228
imp 2845 606
all 12230
imp 2871 12231
all 12232
all 12233
spec 1486 285 2754
spec 12234 142 12235
spec 12229 127 12236
spec 12225 17 12237
mp 1595 12238 2754
mp 12104 12224 12239
mp 1388 12102 12240
imp 1611 2063
all 12242
imp 12243 8222
imp 8222 12243
imp 12245 89
imp 12244 12246
imp 1566 1567
all 12248
imp 4785 2382
all 12250
imp 2255 2799
all 12252
imp 12253 9243
imp 9243 12253
imp 12255 89
imp 12254 12256
imp 12257 89
imp 2265 12258
imp 12251 12259
imp 2177 12260
imp 2164 12261
imp 2930 2168
all 12263
imp 12264 1388
imp 1388 12264
imp 12266 89
imp 12265 12267
imp 12268 89
imp 2736 12269
imp 12125 12270
imp 2771 12271
imp 2730 12272
all 12273
imp 6076 606
all 12275
imp 12276 10953
imp 10953 12276
imp 12278 89
imp 12277 12279
imp 12280 89
imp 2860 12281
imp 12143 12282
imp 1005 12283
imp 2854 12284
all 12285
all 12286
spec 12176 5 12177
spec 12287 142 12288
spec 12274 127 12289
spec 12262 17 12290
mp 1577 12291 12190
mp 1578 12292 2754
imp 11562 12251
spec 12195 127 12200
spec 12294 17 12295
mp 1595 12296 2754
mp 12249 12293 12297
imp 11562 2390
spec 12207 127 12212
spec 12299 17 12300
mp 1595 12301 2754
mp 1577 12302 12190
mp 1578 12303 2754
mp 1584 12298 12304
mp 12244 2754 2754
intro 12306
intro 12307
mp 12247 12305 12308
intro 12309
dne 12310
imp 2399 12253
spec 12229 5 12236
spec 12312 1 12313
mp 1634 12314 2754
mp 12243 12311 12315
mp 8222 12241 12316
mp 1635 2754 12317
intro 12318
imp 1611 1496
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
imp 1506 1623
imp 1577 12325
imp 12326 89
imp 12324 12327
imp 12328 89
imp 12329 89
imp 1494 12330
imp 12331 89
imp 12332 89
imp 1596 12333
imp 12334 89
imp 2255 1496
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 12340 5040
imp 12341 89
imp 12342 89
imp 5391 12343
imp 12344 89
imp 12345 89
imp 2240 12346
imp 12347 89
imp 12348 942
imp 5067 940
all 12350
spec 1521 285 2754
spec 12351 5 12352
spec 12349 1 12353
imp 206 942
= 1438 5
imp 12356 89
imp 2255 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 207 2228
imp 2164 12363
imp 12364 89
imp 12362 12365
imp 12366 89
imp 12367 89
imp 12355 12368
imp 12369 89
imp 12370 89
imp 2240 12371
imp 12372 89
subst 12373 142 0 2754 2754
mp 12335 12354 12374
subst 1707 5 0 12375 3549
imp 1493 1409
imp 8098 89
imp 1566 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 1506 1584
imp 1577 12384
imp 12385 89
imp 12383 12386
imp 12387 89
imp 12388 89
imp 12377 12389
imp 12390 89
imp 12391 89
imp 1533 12392
imp 12393 89
imp 5048 1534
spec 12351 127 12352
spec 12395 17 12396
imp 206 1534
= 5713 5
imp 12399 89
imp 4785 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
= 2223 142
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
imp 207 12410
imp 2164 12411
imp 12412 89
imp 12405 12413
imp 12414 89
imp 12415 89
imp 12398 12416
imp 12417 89
imp 12418 89
imp 5031 12419
imp 12420 89
subst 12421 142 0 2754 2754
mp 12394 12397 12422
subst 11045 0 5 12376 12423
mp 1635 2754 12424
intro 12425
mp 1578 12319 12426
intro 12427
dne 12428
mp 1635 2754 12429
intro 12430
imp 2399 2240
imp 2782 2690
all 12433
imp 2871 2814
all 12435
all 12436
spec 1526 285 2754
spec 12437 142 12438
spec 12434 5 12439
spec 12432 1 12440
mp 1634 12441 2754
mp 1532 12442 2754
subst 1707 5 0 12443 3549
imp 11562 5031
spec 12434 127 12439
spec 12445 17 12446
mp 1595 12447 2754
mp 1532 12448 2754
subst 11045 0 5 12444 12449
mp 1635 2754 12450
intro 12451
mp 12094 12431 12452
intro 12453
dne 12454
intro 12455
intro 12456
gen 12457
gen 12458
gen 12459
gen 12460
gen 12461
gen 12462
mp 1643 12093 12463
intro 12464
mp 939 2754 2754
intro 12466
mp 1013 2754 2754
intro 12468
intro 12469
mp 1015 2754 12470
intro 12471
dne 12472
mp 1013 12467 12473
intro 12474
mp 1000 2754 2754
intro 12476
intro 12477
mp 1015 2754 12478
intro 12479
dne 12480
mp 1000 12475 12481
intro 12482
mp 1016 2754 2754
intro 12484
intro 12485
mp 1018 2754 12486
intro 12487
dne 12488
mp 1016 12483 12489
intro 12490
mp 943 2754 2754
intro 12492
intro 12493
mp 1018 2754 12494
intro 12495
dne 12496
mp 943 12491 12497
intro 12498
mp 1019 2754 2754
intro 12500
intro 12501
mp 1021 2754 12502
intro 12503
dne 12504
mp 1019 12499 12505
intro 12506
mp 941 2754 2754
intro 12508
intro 12509
mp 1021 2754 12510
intro 12511
dne 12512
mp 941 12507 12513
intro 12514
mp 1022 12515 2754
intro 12516
intro 12517
gen 12518
gen 12519
gen 12520
gen 12521
mp 1527 12465 12522
intro 12523
mp 1493 2754 4821
intro 12525
mp 1509 2754 2754
intro 12527
intro 12528
mp 1511 2754 12529
intro 12530
dne 12531
mp 1509 12526 12532
intro 12533
mp 1501 2754 2754
intro 12535
intro 12536
mp 1511 2754 12537
intro 12538
dne 12539
mp 1501 12534 12540
intro 12541
mp 1512 2754 2754
intro 12543
intro 12544
mp 1514 2754 12545
intro 12546
dne 12547
mp 1512 12542 12548
intro 12549
mp 1494 2754 2754
intro 12551
intro 12552
mp 1514 2754 12553
intro 12554
dne 12555
mp 1494 12550 12556
intro 12557
mp 1515 2754 2754
intro 12559
intro 12560
mp 1517 2754 12561
intro 12562
dne 12563
mp 1515 12558 12564
intro 12565
mp 1492 2754 2754
intro 12567
intro 12568
mp 1517 2754 12569
intro 12570
dne 12571
mp 1492 12566 12572
intro 12573
mp 1518 12574 2754
intro 12575
gen 12576
gen 12577
gen 12578
mp 1522 12524 12579
intro 12580
spec 604 5 2754
imp 1437 1439
imp 1595 12583
imp 4785 2217
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12589 2231
imp 12590 89
imp 12591 89
imp 11549 12592
imp 12593 89
imp 12594 89
imp 5031 12595
imp 12596 89
imp 1566 1612
imp 12597 12598
all 12599
imp 5180 6039
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12605 6052
imp 12606 89
imp 12607 89
imp 4533 12608
imp 12609 89
imp 12610 89
imp 5169 12611
imp 12612 89
imp 2417 2382
imp 12613 12614
all 12615
all 12616
imp 3004 1440
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
= 2855 17
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 1446 12627
imp 2854 12628
imp 12629 89
imp 12622 12630
imp 12631 89
imp 12632 89
imp 1410 12633
imp 12634 89
imp 12635 89
imp 2990 12636
imp 12637 89
imp 2721 994
imp 12638 12639
all 12640
all 12641
all 12642
spec 1468 142 2754
spec 12643 127 12644
spec 12617 17 12645
spec 12600 5 12646
spec 12584 1 12647
mp 1462 12648 2754
mp 993 12649 2754
mp 994 12582 12650
intro 12651
intro 12652
gen 12653
intro 12654
gen 12655
gen 12656
gen 12657
gen 12658
mp 1487 12581 12659
intro 12660
mp 1004 2754 2754
mp 1005 12662 2754
intro 12663
mp 1013 12664 12473
intro 12665
mp 1000 12666 12481
intro 12667
mp 1016 12668 12489
intro 12669
mp 943 12670 12497
intro 12671
mp 1019 12672 12505
intro 12673
mp 941 12674 12513
intro 12675
mp 1022 12676 2754
intro 12677
intro 12678
intro 12679
gen 12680
gen 12681
gen 12682
gen 12683
mp 1480 12661 12684
intro 12685
intro 12650
gen 12687
intro 12688
gen 12689
gen 12690
gen 12691
gen 12692
mp 1475 12686 12693
intro 12694
= 7165 142
imp 1413 1275
imp 12697 89
imp 12698 89
imp 265 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 1566 119
imp 4047 12708
imp 4050 3598
imp 12710 89
imp 12711 89
imp 265 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
all 12718
imp 12719 89
imp 4785 119
imp 12720 12721
all 12722
imp 2721 119
imp 3659 12724
all 12725
all 12726
spec 1190 285 2754
spec 12727 127 12728
spec 12723 1 12729
spec 12709 5 12730
mp 1437 12731 2754
mp 12707 12732 2754
subst 1567 1 5 12733 2754
intro 12734
mp 1439 2754 2754
intro 12736
intro 12737
mp 1441 2754 12738
intro 12739
dne 12740
mp 1439 12735 12741
intro 12742
mp 1437 2754 2754
intro 12744
intro 12745
mp 1441 2754 12746
intro 12747
dne 12748
mp 1437 12743 12749
intro 12750
mp 1442 12751 2754
mp 12696 2754 12752
intro 12753
gen 12754
mp 1444 2754 12755
intro 12756
dne 12757
intro 12758
mp 1453 2754 2754
intro 12760
intro 12761
mp 1455 2754 12762
intro 12763
dne 12764
mp 1453 12759 12765
intro 12766
mp 1445 2754 2754
intro 12768
intro 12769
mp 1455 2754 12770
intro 12771
dne 12772
mp 1445 12767 12773
intro 12774
mp 1456 2754 2754
intro 12776
intro 12777
mp 1458 2754 12778
intro 12779
dne 12780
mp 1456 12775 12781
intro 12782
mp 1410 2754 2754
intro 12784
intro 12785
mp 1458 2754 12786
intro 12787
dne 12788
mp 1410 12783 12789
intro 12790
mp 1459 2754 2754
intro 12792
intro 12793
mp 1461 2754 12794
intro 12795
dne 12796
mp 1459 12791 12797
intro 12798
mp 1408 2754 2754
intro 12800
intro 12801
mp 1461 2754 12802
intro 12803
dne 12804
mp 1408 12799 12805
intro 12806
mp 1462 12807 2754
intro 12808
intro 12809
gen 12810
gen 12811
gen 12812
gen 12813
gen 12814
mp 1469 12695 12815
intro 12816
imp 1339 89
all 12818
spec 3935 5 3936
imp 2960 4247
imp 12821 89
imp 12822 89
imp 265 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
all 12832
imp 787 2201
all 12834
all 12835
imp 12836 881
imp 12837 89
imp 12838 89
imp 265 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
spec 1034 285 2754
spec 12850 142 12851
= 10234 285
imp 12853 89
all 12854
imp 12855 89
= 10234 2083
imp 12857 89
all 12858
imp 12859 89
* 4206 1
= 12861 163
imp 12862 89
all 12863
imp 12864 89
imp 12865 2735
imp 1005 12866
* 161 1
= 12868 1861
imp 12869 89
all 12870
imp 12871 89
imp 12872 1039
imp 1446 12873
all 12874
spec 1303 5 2754
spec 12875 621 12876
spec 12867 17 12877
subst 2564 7165 142 2754 8101
subst 9256 7165 0 8099 12879
mp 1534 2754 12880
intro 12881
mp 2358 12878 12882
= 12861 5
imp 12884 89
all 12885
imp 12886 89
subst 12887 142 7165 12879 2754
mp 12860 12883 12888
mp 11983 2754 12889
intro 12890
= 10234 5
imp 12892 89
all 12893
imp 12894 89
= 12861 17
imp 12896 89
all 12897
imp 12898 89
imp 1039 12887
imp 12899 12900
* 4259 1
= 12902 17
imp 12903 89
all 12904
imp 12905 89
= 12902 5
imp 12907 89
all 12908
imp 12909 89
imp 1039 12910
imp 12906 12911
all 12912
spec 1047 1049 2754
spec 12913 1 12914
spec 12901 142 12915
imp 5214 1552
all 12917
all 12918
s 4259
+ 12920 1
= 12921 5220
imp 12922 89
all 12923
imp 12924 89
+ 5225 4259
= 17 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12925 12931
imp 12932 89
imp 12933 89
imp 12919 12934
imp 12935 89
imp 12936 89
imp 265 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
= 323 621
imp 12946 89
all 12947
imp 12948 89
= 2575 628
imp 12950 89
all 12951
imp 12952 89
imp 4862 2201
all 12954
all 12955
s 4316
+ 12957 1
= 12958 4868
imp 12959 89
all 12960
imp 12961 89
+ 4873 4316
= 17 12963
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
imp 12962 12968
imp 12969 89
imp 12970 89
imp 12956 12971
imp 12972 89
imp 12973 89
imp 265 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
imp 3059 4304
imp 12983 89
imp 12984 89
imp 265 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
imp 12993 12887
imp 12982 12994
imp 12953 12995
= 2891 794
imp 12997 89
all 12998
imp 12999 89
imp 4897 2707
all 13001
all 13002
= 323 4903
imp 13004 89
all 13005
imp 13006 89
+ 4908 142
= 17 13008
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
imp 13007 13013
imp 13014 89
imp 13015 89
imp 13003 13016
imp 13017 89
imp 13018 89
imp 265 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
all 13025
imp 13026 89
imp 4140 2707
all 13028
all 13029
imp 13030 4160
imp 13031 89
imp 13032 89
imp 265 13033
imp 13034 89
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 13041 1039
imp 13027 13042
imp 13000 13043
all 13044
= 2961 127
imp 13046 89
all 13047
imp 13048 89
imp 4936 2831
all 13050
all 13051
= 323 4942
imp 13053 89
all 13054
imp 13055 89
+ 4947 142
= 17 13057
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 13056 13062
imp 13063 89
imp 13064 89
imp 13052 13065
imp 13066 89
imp 13067 89
imp 265 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 2845 1039
imp 13076 13077
imp 13049 13078
all 13079
all 13080
imp 3113 1275
imp 13082 89
imp 13083 89
imp 265 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
imp 3170 1039
imp 13092 13093
imp 147 13094
all 13095
all 13096
all 13097
spec 1293 621 2754
spec 13098 412 13099
spec 13081 285 13100
spec 13045 1049 13101
spec 12996 1 13102
= 1528 142
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
spec 12187 127 12188
mp 13108 13109 2754
mp 12949 13103 13110
imp 1256 1552
all 13112
all 13113
imp 13114 1275
imp 13115 89
imp 13116 89
imp 265 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
* 127 1309
s 13126
+ 13127 1
= 13128 4868
imp 13129 89
all 13130
imp 13131 89
+ 4873 13126
= 17 13133
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
imp 13132 13138
imp 13139 89
imp 13140 89
imp 12956 13141
imp 13142 89
imp 13143 89
imp 265 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 2215 13152
imp 897 2707
all 13154
all 13155
* 127 1536
s 13157
+ 13158 1
= 13159 906
imp 13160 89
all 13161
imp 13162 89
+ 911 13157
= 17 13164
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 13163 13169
imp 13170 89
imp 13171 89
imp 13156 13172
imp 13173 89
imp 13174 89
imp 265 13175
imp 13176 89
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
imp 4800 13183
all 13184
spec 934 621 2754
spec 13185 127 13186
spec 13153 5 13187
mp 13125 13188 2754
mp 12945 13111 13189
mp 12831 13190 2754
mp 12895 12916 13191
imp 12993 2063
spec 13193 1 2754
mp 12831 13194 2754
mp 481 13192 13195
mp 12856 12891 13196
intro 13197
imp 2215 1567
spec 13199 5 2754
mp 13125 13200 2754
mp 12696 13198 13201
mp 89 2754 13202
intro 13203
gen 13204
mp 12833 12852 13205
intro 13206
dne 13207
mp 89 2754 13208
intro 13209
gen 13210
mp 12819 12820 13211
intro 13212
dne 13213
intro 13214
dne 13215
intro 13216
mp 1389 2754 13217
imp 13114 1426
imp 13219 89
imp 13220 89
imp 265 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
all 13230
spec 12850 17 12851
imp 1039 1010
imp 10879 13233
all 13234
spec 1047 5 2754
spec 13235 1 13236
spec 1045 142 13237
= 2178 285
imp 13239 89
all 13240
imp 13241 89
imp 2215 1043
imp 3087 13243
imp 13242 13244
= 2685 621
imp 13246 89
all 13247
imp 13248 89
= 323 4146
imp 13250 89
all 13251
imp 13252 89
+ 4151 142
= 17 13254
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 13253 13259
imp 13260 89
imp 13261 89
imp 13030 13262
imp 13263 89
imp 13264 89
imp 265 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 7030 4247
imp 13274 89
imp 13275 89
imp 265 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
all 13282
imp 13283 89
imp 13284 1039
imp 13273 13285
imp 13249 13286
all 13287
= 2809 127
imp 13289 89
all 13290
imp 13291 89
= 184 2691
imp 13293 89
all 13294
imp 13295 89
imp 13296 2831
all 13297
all 13298
* 4932 5
s 13300
= 323 13301
imp 13302 89
all 13303
imp 13304 89
* 1 13301
+ 13306 142
= 17 13307
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
imp 13305 13312
imp 13313 89
imp 13314 89
imp 13299 13315
imp 13316 89
imp 13317 89
imp 265 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
imp 13326 13077
imp 13292 13327
all 13328
all 13329
spec 13098 285 13099
spec 13330 127 13331
spec 13288 5 13332
spec 13245 1 13333
mp 13107 13334 2754
mp 3609 13335 2754
mp 13229 13336 2754
mp 1039 13238 13337
spec 479 17 2754
spec 13199 1 2754
mp 13229 13340 2754
mp 1439 13339 13341
intro 13342
mp 481 13338 13343
mp 9698 2754 13344
intro 13345
gen 13346
mp 13231 13232 13347
intro 13348
dne 13349
intro 13350
gen 13351
intro 13352
mp 1390 13218 13353
intro 13354
intro 13355
intro 13356
intro 13357
intro 13358
gen 13359
gen 13360
gen 13361
gen 13362
gen 13363
mp 1402 12817 13364
intro 13365
spec 372 1 2754
= 142 208
imp 13368 89
all 13369
spec 213 127 2754
mp 1446 13371 2754
= 163 17
* 163 208
= 13374 235
* 161 208
* 127 208
= 13376 13377
= 161 127
imp 13378 13379
* 1214 208
= 13381 236
= 1214 5
imp 13382 13383
all 13384
spec 244 163 2754
spec 13385 17 13386
spec 13380 1 13387
= 12868 370
* 161 285
= 13390 1
* 2280 17
= 13392 1
= 1342 5736
spec 66 142 2754
spec 13394 17 13395
subst 13393 161 2078 13396 2754
= 1 13392
* 3952 17
= 13399 1
* 142 2073
= 13401 1
* 2487 142
spec 7241 142 7242
= 13390 5736
spec 7201 5 7202
refl 8152
law 13407
subst 13405 163 2487 13406 13408
= 1 13390
* 142 70
= 12868 13411
spec 7228 5 7229
spec 13412 142 13413
subst 13410 8152 8143 13414 13408
subst 13402 8152 13403 13409 13415
subst 13402 13403 7161 13404 13416
* 142 3610
= 13418 1006
spec 13394 5 13395
refl 8166
law 13421
subst 13419 1861 7208 13420 13422
* 3952 1
* 142 1342
= 13424 13425
spec 7228 142 7229
spec 13426 5 13427
subst 13400 8166 8143 13423 13428
subst 13400 8143 7161 13417 13429
= 13392 1438
spec 13394 127 13395
refl 8126
law 13433
subst 13431 1955 7160 13432 13434
subst 13393 8140 7161 13430 13435
subst 13398 8126 7161 13436 13434
subst 13391 13403 7161 13404 13409
subst 13391 7161 8126 13437 13438
subst 13391 8126 2078 13397 13439
subst 13389 142 208 2754 13440
mp 13375 13388 13441
mp 13373 2754 13442
intro 13443
gen 13444
mp 13370 13372 13445
intro 13446
dne 13447
mp 1036 13367 13448
intro 13449
mp 374 2754 13450
intro 13451
gen 13452
mp 1298 2754 13453
intro 13454
dne 13455
intro 13456
intro 13457
gen 13458
gen 13459
gen 13460
mp 1304 13366 13461
intro 13462
spec 12850 1 12851
= 2575 1357
imp 13465 89
all 13466
imp 13467 89
+ 1362 285
= 17 13469
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 13468 13474
imp 13475 89
imp 13476 89
imp 1555 13477
imp 13478 89
imp 13479 89
imp 265 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
= 6996 1357
imp 13489 89
all 13490
imp 13491 89
+ 1362 6994
= 17 13493
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 13492 13498
imp 13499 89
imp 13500 89
imp 1555 13501
imp 13502 89
imp 13503 89
imp 265 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
* 628 142
s 13513
+ 13514 1
= 13515 2964
imp 13516 89
all 13517
imp 13518 89
+ 2969 13513
= 17 13520
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
imp 13519 13525
imp 13526 89
imp 13527 89
imp 4050 13528
imp 13529 89
imp 13530 89
imp 265 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
imp 4785 2757
imp 13539 13540
imp 5086 119
imp 4121 13542
all 13543
imp 2845 119
imp 4982 13545
all 13546
all 13547
spec 1190 621 2754
spec 13548 142 13549
spec 13544 370 13550
spec 13541 17 13551
imp 620 2201
all 13553
all 13554
s 9291
= 13515 13556
imp 13557 89
all 13558
imp 13559 89
* 1 13556
+ 13561 13513
= 17 13562
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
imp 13560 13567
imp 13568 89
imp 13569 89
imp 13555 13570
imp 13571 89
imp 13572 89
imp 265 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
+ 1536 628
= 184 13582
imp 13583 89
all 13584
imp 13585 89
imp 13586 2201
all 13587
all 13588
s 10037
+ 13590 1
+ 827 285
s 13592
* 13593 5
s 13594
= 13591 13595
imp 13596 89
all 13597
imp 13598 89
* 1 13595
+ 13600 10037
= 17 13601
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
imp 13599 13606
imp 13607 89
imp 13608 89
imp 13589 13609
imp 13610 89
imp 13611 89
imp 265 13612
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 2417 13620
imp 6990 2707
all 13622
all 13623
s 9062
+ 13625 1
= 13626 7000
imp 13627 89
all 13628
imp 13629 89
+ 7005 9062
= 17 13631
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
imp 13630 13636
imp 13637 89
imp 13638 89
imp 13624 13639
imp 13640 89
imp 13641 89
imp 265 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 4800 13650
all 13651
= 2891 2964
imp 13653 89
all 13654
imp 13655 89
+ 2969 621
= 17 13657
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 13656 13662
imp 13663 89
imp 13664 89
imp 2960 13665
imp 13666 89
imp 13667 89
imp 265 13668
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
imp 787 2831
all 13677
all 13678
imp 13679 881
imp 13680 89
imp 13681 89
imp 265 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
all 13688
imp 13689 89
imp 7060 2831
all 13691
all 13692
imp 13693 7081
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
imp 13690 13704
all 13705
all 13706
imp 12993 13707
imp 1210 3110
all 13709
all 13710
imp 13711 1234
imp 13712 89
imp 13713 89
imp 265 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 6985 13722
all 13723
all 13724
imp 4800 13725
all 13726
spec 1251 621 2754
spec 13727 285 13728
spec 13708 127 13729
mp 13676 13730 2754
spec 13652 5 13731
spec 13621 1 13732
mp 3932 13733 2754
subst 13581 584 142 2754 13734
mp 13512 13552 13735
mp 13488 13736 2754
= 370 370
= 1006 1861
imp 13739 89
spec 13740 1 2754
mp 13738 13741 2888
intro 13742
subst 1346 370 17 13737 13743
mp 1887 2754 13744
intro 13745
gen 13746
mp 3934 13464 13747
intro 13748
dne 13749
mp 374 2754 13750
intro 13751
gen 13752
mp 146 2754 13753
intro 13754
dne 13755
intro 13756
intro 13757
intro 13758
gen 13759
gen 13760
gen 13761
gen 13762
gen 13763
mp 1294 13463 13764
intro 13765
+ 794 893
= 184 13767
imp 13768 89
all 13769
imp 13770 89
imp 13771 963
all 13772
all 13773
+ 621 322
s 13775
* 13776 5
s 13777
= 1216 13778
imp 13779 89
all 13780
imp 13781 89
* 1 13778
+ 13783 1214
= 17 13784
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 13782 13789
imp 13790 89
imp 13791 89
imp 13774 13792
imp 13793 89
imp 13794 89
imp 265 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 5735 13803
all 13804
imp 1247 13805
all 13806
imp 3771 1080
imp 13808 89
imp 13809 89
imp 265 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
+ 628 0
= 184 13819
imp 13820 89
all 13821
imp 13822 89
imp 13823 1135
all 13824
all 13825
* 4004 5
s 13827
= 6916 13828
imp 13829 89
all 13830
imp 13831 89
* 1 13828
+ 13833 1955
= 17 13834
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
imp 13832 13839
imp 13840 89
imp 13841 89
imp 13826 13842
imp 13843 89
imp 13844 89
imp 265 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13818 13853
all 13854
ind 1247
+ 794 0
= 184 13857
imp 13858 89
all 13859
imp 13860 89
imp 13861 963
all 13862
all 13863
+ 621 0
s 13865
* 13866 5
s 13867
= 769 13868
imp 13869 89
all 13870
imp 13871 89
* 1 13868
+ 13873 127
= 17 13874
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
imp 13872 13879
imp 13880 89
imp 13881 89
imp 13864 13882
imp 13883 89
imp 13884 89
imp 265 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
= 1 69
spec 3905 1 3906
mp 13818 13895 2754
subst 2663 1 51 13896 5706
spec 53 5 2754
subst 8260 51 1 13897 13898
refl 59
law 13900
subst 13894 59 5 13899 13901
imp 620 963
all 13903
all 13904
= 2575 13556
imp 13906 89
all 13907
imp 13908 89
+ 13561 285
= 17 13910
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13909 13915
imp 13916 89
imp 13917 89
imp 13905 13918
imp 13919 89
imp 13920 89
imp 265 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
= 1 5133
refl 5131
law 13931
subst 13930 5131 17 5137 13932
subst 13929 17 5131 13933 2754
subst 13893 5 59 13902 13934
intro 13935
gen 13936
mp 13855 13856 13937
imp 2455 1325
all 13939
all 13940
imp 13941 2475
imp 13942 89
imp 13943 89
imp 265 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
= 5 3991
imp 13953 89
imp 13229 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13952 13959
imp 897 1552
all 13961
all 13962
imp 13963 1108
imp 13964 89
imp 13965 89
imp 265 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
= 5 10067
imp 13975 89
imp 2417 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
imp 13974 13981
all 13982
spec 1160 142 2754
spec 13983 5 13984
spec 13960 1 13985
mp 5735 13986 2754
+ 827 1355
= 184 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 1325
all 13993
all 13994
s 4465
+ 13996 1
+ 628 667
s 13998
* 13999 5
s 14000
= 13997 14001
imp 14002 89
all 14003
imp 14004 89
* 1 14001
+ 14006 4465
= 17 14007
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 14005 14012
imp 14013 89
imp 14014 89
imp 13995 14015
imp 14016 89
imp 14017 89
imp 265 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
+ 1309 2962
= 184 14027
imp 14028 89
all 14029
imp 14030 89
imp 14031 1552
all 14032
all 14033
s 13767
* 14035 5
s 14036
= 769 14037
imp 14038 89
all 14039
imp 14040 89
* 1 14037
+ 14042 127
= 17 14043
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
imp 14041 14048
imp 14049 89
imp 14050 89
imp 14034 14051
imp 14052 89
imp 14053 89
imp 265 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
* 370 285
* 1861 621
= 14064 1
* 127 5736
* 142 1049
= 14067 1006
subst 1707 5 5736 2754 3549
refl 14066
law 14070
subst 14068 5736 5 14069 14071
* 1 901
= 1 14067
= 14067 1
* 1150 285
spec 7211 285 7212
= 14064 3991
refl 14063
law 14079
subst 14078 370 1150 7217 14080
= 1 14064
spec 7224 285 7230
subst 14082 14063 14066 14083 14080
subst 14075 14063 14076 14081 14084
subst 14075 14076 14073 14077 14085
subst 14074 14066 14073 14086 14071
subst 14065 14076 14073 14077 14081
subst 14065 14073 14066 14087 14088
subst 14065 14066 163 14072 14089
imp 620 1552
all 14091
all 14092
* 13513 827
s 14094
+ 14095 1
= 14096 13556
imp 14097 89
all 14098
imp 14099 89
+ 13561 14094
= 17 14101
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 14100 14106
imp 14107 89
imp 14108 89
imp 14093 14109
imp 14110 89
imp 14111 89
imp 265 14112
imp 14113 89
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
s 148
+ 142 183
+ 285 127
s 14123
= 14124 1
+ 51 10719
+ 285 412
= 1 14127
= 14127 1
+ 142 5116
+ 51 127
+ 285 14131
= 14132 1
+ 51 148
+ 51 14123
= 14135 328
spec 3995 17 3996
refl 14134
law 14138
subst 14136 148 10719 14137 14139
+ 285 328
+ 51 1403
= 14141 14142
spec 10418 51 10419
spec 14143 17 14144
subst 14133 14134 14126 14140 14145
= 14127 1403
refl 14122
law 14148
subst 14147 183 5116 5147 14149
subst 14129 14130 14126 14146 14150
subst 14128 14122 14126 14151 14149
+ 10719 51
+ 127 285
+ 14154 51
= 14155 1
+ 17 3957
+ 127 328
+ 51 128
= 14158 14159
+ 142 8
+ 5 143
= 14161 14162
all 14163
spec 34 17 2754
spec 14164 51 14165
spec 14160 142 14166
+ 17 3994
+ 127 3998
= 14169 128
refl 14168
law 14171
subst 14170 3994 3957 3997 14172
+ 14154 1
+ 127 1403
= 14174 14175
= 10934 14161
all 14177
spec 23 17 2754
spec 14178 142 14179
spec 14176 51 14180
subst 14156 14168 14157 14173 14181
subst 14156 14157 14126 14167 14182
s 10719
= 1 14155
+ 10719 0
s 14186
+ 14154 0
s 14188
= 14189 208
add0 10719
law 14191
refl 14187
law 14193
subst 14190 14186 10719 14192 14194
addS 10719 0
law 14196
subst 14156 14187 14184 14195 14197
refl 14153
law 14199
subst 14185 14153 14184 14198 14200
= 14124 208
refl 14121
law 14203
subst 14202 148 10719 14137 14204
subst 14125 14184 14153 14201 14205
subst 14125 14153 14126 14183 14206
subst 14125 14126 14122 14152 14207
+ 827 628
= 184 14209
imp 14210 89
all 14211
imp 14212 89
imp 14213 1325
all 14214
all 14215
+ 628 285
s 14217
* 14218 5
s 14219
= 6996 14220
imp 14221 89
all 14222
imp 14223 89
* 1 14220
+ 14225 6994
= 17 14226
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
imp 14224 14231
imp 14232 89
imp 14233 89
imp 14216 14234
imp 14235 89
imp 14236 89
imp 265 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
+ 1309 794
= 184 14246
imp 14247 89
all 14248
imp 14249 89
imp 14250 1552
all 14251
all 14252
s 1206
* 14254 5
s 14255
= 769 14256
imp 14257 89
all 14258
imp 14259 89
* 1 14256
+ 14261 127
= 17 14262
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
imp 14260 14267
imp 14268 89
imp 14269 89
imp 14253 14270
imp 14271 89
imp 14272 89
imp 265 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
s 14246
= 184 14282
imp 14283 89
all 14284
imp 14285 89
imp 14286 1552
all 14287
all 14288
s 10536
+ 14290 1
s 14254
* 14292 5
s 14293
= 14291 14294
imp 14295 89
all 14296
imp 14297 89
* 1 14294
+ 14299 10536
= 17 14300
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
imp 14298 14305
imp 14306 89
imp 14307 89
imp 14289 14308
imp 14309 89
imp 14310 89
imp 265 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 14281 14319
imp 897 2201
all 14321
all 14322
= 13128 906
imp 14324 89
all 14325
imp 14326 89
+ 911 13126
= 17 14328
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
imp 14327 14333
imp 14334 89
imp 14335 89
imp 14323 14336
imp 14337 89
imp 14338 89
imp 265 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
imp 12847 14347
all 14348
spec 934 285 2754
spec 14349 148 14350
spec 14320 370 14351
= 13591 14256
imp 14353 89
all 14354
imp 14355 89
+ 14261 10037
= 17 14357
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
imp 14356 14362
imp 14363 89
imp 14364 89
imp 14253 14365
imp 14366 89
imp 14367 89
imp 265 14368
imp 14369 89
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 13229 14376
spec 14377 1 2754
mp 1339 14378 2754
mp 14245 14352 14379
subst 14120 14121 14122 14208 14380
subst 14062 14063 163 14090 14381
intro 14382
mp 5737 2754 2754
intro 14384
intro 14385
mp 5739 2754 14386
intro 14387
dne 14388
mp 5737 14383 14389
intro 14390
mp 1339 2754 2754
intro 14392
intro 14393
mp 5739 2754 14394
intro 14395
dne 14396
mp 1339 14391 14397
intro 14398
mp 5740 14399 2754
mp 14026 2754 14400
intro 14401
gen 14402
mp 5742 13987 14403
intro 14404
dne 14405
intro 14406
gen 14407
intro 14408
gen 14409
mp 13807 13938 14410
intro 14411
gen 14412
gen 14413
gen 14414
mp 1252 13766 14415
intro 14416
imp 2458 3750
imp 14418 89
imp 14419 89
imp 265 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 2486 119
imp 14428 14429
all 14430
all 14431
imp 1189 14432
all 14433
imp 5689 3784
imp 14435 89
imp 14436 89
imp 265 14437
imp 14438 89
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
imp 5700 119
imp 14445 14446
all 14447
all 14448
ind 1189
imp 13818 1092
spec 1094 17 2754
spec 14451 1 14452
mp 5700 14453 2754
subst 2663 1 51 14454 5706
spec 14451 5 14452
mp 14445 14456 2754
subst 1970 51 1 14455 14457
intro 14458
intro 14459
gen 14460
gen 14461
mp 14449 14450 14462
= 17 5713
imp 14464 89
imp 5402 14465
imp 14466 89
imp 14467 89
all 14468
imp 1382 5738
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
imp 5517 14474
imp 5638 1108
imp 14476 89
imp 14477 89
imp 265 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 1611 13954
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
imp 14486 14491
all 14492
spec 1160 127 2754
spec 14493 17 14494
spec 14475 5 14495
mp 14428 14496 2754
= 17 5736
imp 14498 89
imp 1382 14499
imp 14500 89
imp 14501 89
all 14502
imp 12831 13954
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
imp 5570 14508
spec 13983 127 13984
spec 14509 5 14510
mp 5506 14511 2754
= 127 17
= 10048 1
mp 14498 2754 2754
intro 14515
intro 14516
mp 14500 2754 14517
intro 14518
dne 14519
subst 1744 17 5736 14520 9580
= 10048 3991
imp 1354 4036
imp 14523 89
imp 14524 89
imp 265 14525
imp 14526 89
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
imp 2960 4063
imp 14534 89
imp 14535 89
imp 265 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
imp 12831 1970
imp 14544 14545
imp 3059 4110
imp 14547 89
imp 14548 89
imp 265 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 12993 119
imp 14557 14558
all 14559
spec 14560 5 2754
spec 14546 1 14561
= 127 286
imp 14563 89
imp 14533 14564
mp 14533 2754 2754
intro 14566
intro 14567
mp 14565 2754 14568
intro 14569
dne 14570
mp 14533 14562 14571
mp 1382 2754 2754
intro 14573
intro 14574
mp 14500 2754 14575
intro 14576
dne 14577
mp 1382 14572 14578
refl 286
law 14580
subst 14522 5 1 14579 14581
subst 14514 5736 17 14521 14582
mp 14563 2754 2754
intro 14584
intro 14585
mp 14565 2754 14586
intro 14587
dne 14588
subst 11045 286 17 14583 14589
mp 14513 2754 14590
intro 14591
gen 14592
mp 14503 14512 14593
intro 14594
dne 14595
mp 37 2754 14596
intro 14597
gen 14598
mp 14469 14497 14599
intro 14600
dne 14601
intro 14602
intro 14603
gen 14604
gen 14605
intro 14606
gen 14607
mp 14434 14463 14608
gen 14609
mp 1191 14417 14610
intro 14611
imp 14469 89
= 127 5736
imp 14614 89
imp 1382 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
* 667 17
s 14621
= 7 14622
imp 14623 89
all 14624
imp 14625 89
* 1 14622
+ 14627 5
= 127 14628
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
imp 14626 14633
imp 14634 89
imp 14635 89
all 14636
= 285 277
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 275 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
all 14647
spec 449 5 2754
spec 14648 1 14649
spec 447 127 14650
= 142 3991
imp 14652 89
imp 12831 14653
imp 14654 89
imp 14655 89
all 14656
imp 14657 89
spec 14656 1 2754
= 142 258
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 256 14664
imp 14665 89
= 621 277
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
imp 275 14671
imp 14672 89
= 621 955
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
imp 954 14678
imp 14679 89
imp 14673 14680
imp 1256 14681
all 14682
all 14683
= 184 1261
imp 14685 89
all 14686
imp 14687 89
+ 1266 17
= 142 14689
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
imp 14688 14694
imp 14695 89
imp 14696 89
imp 14684 14697
imp 14698 89
imp 14699 89
imp 14666 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
spec 1380 17 2754
s 12060
= 250 14707
imp 14708 89
all 14709
imp 14710 89
* 1 14707
+ 14712 51
= 127 14713
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
imp 14711 14718
imp 14719 89
* 289 142
s 14721
= 1122 14722
imp 14723 89
all 14724
imp 14725 89
* 1 14722
+ 14727 1120
= 285 14728
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
imp 14726 14733
imp 14734 89
imp 851 14735
imp 947 14736
all 14737
all 14738
imp 14739 14636
imp 14740 89
imp 14741 89
imp 14720 14742
imp 14743 89
spec 14703 5 2754
mp 14720 2754 2754
= 769 2962
imp 14747 89
all 14748
imp 14749 89
= 7 493
imp 14751 89
all 14752
imp 14753 89
* 1 493
+ 14755 5
= 621 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 14754 14761
imp 14762 89
s 412
* 14764 285
s 14765
= 950 14766
imp 14767 89
all 14768
imp 14769 89
* 1 14766
+ 14771 948
= 621 14772
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
imp 14770 14777
imp 14778 89
imp 14763 14779
imp 14750 14780
* 289 621
s 14782
= 1312 14783
imp 14784 89
all 14785
imp 14786 89
* 1 14783
+ 14788 1310
= 628 14789
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 14787 14794
imp 14795 89
imp 637 14796
imp 4862 14797
all 14798
spec 14799 5 2754
spec 14781 1 14800
= 2178 1355
imp 14802 89
all 14803
imp 14804 89
= 2685 5
imp 14806 89
all 14807
imp 14808 89
imp 14809 8337
imp 9036 14810
= 323 17
imp 14812 89
all 14813
imp 14814 89
imp 123 9199
imp 14815 14816
all 14817
spec 140 6 2754
spec 14818 621 14819
spec 14811 893 14820
mp 947 14821 2754
spec 117 621 2754
mp 14805 14822 14823
mp 2455 14801 14824
mp 851 14825 2754
intro 14826
intro 14827
gen 14828
gen 14829
mp 14739 2754 14830
mp 14635 14831 2754
intro 14832
mp 14741 14746 14833
intro 14834
mp 14744 14745 14835
intro 14836
mp 14705 14706 14837
intro 14838
mp 1382 2754 14839
* 2459 17
s 14841
= 1051 14842
imp 14843 89
all 14844
imp 14845 89
* 1 14842
+ 14847 1049
= 127 14848
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
imp 14846 14853
imp 14854 89
= 323 14842
imp 14856 89
all 14857
imp 14858 89
+ 14847 142
= 127 14860
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 14859 14865
imp 14866 89
* 5218 127
s 14868
= 2575 14869
imp 14870 89
all 14871
imp 14872 89
* 1 14869
+ 14874 285
= 142 14875
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
imp 14873 14880
imp 14881 89
= 7 14869
imp 14883 89
all 14884
imp 14885 89
+ 14874 5
= 142 14887
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
imp 14886 14892
imp 14893 89
imp 14894 11045
imp 14882 14895
* 4866 142
s 14897
= 184 14898
imp 14899 89
all 14900
imp 14901 89
* 1 14898
+ 14903 17
= 285 14904
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
imp 14902 14909
imp 14910 89
= 7 14898
imp 14912 89
all 14913
imp 14914 89
+ 14903 5
= 285 14916
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
imp 14915 14921
imp 14922 89
imp 14923 119
imp 14911 14924
all 14925
= 184 493
imp 14927 89
all 14928
imp 14929 89
+ 14755 17
= 621 14931
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
imp 14930 14936
imp 14937 89
imp 14763 119
imp 14938 14939
all 14940
all 14941
= 628 571
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
imp 569 14947
imp 14948 89
= 628 721
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
imp 720 14954
imp 14955 89
imp 14956 119
imp 14949 14957
all 14958
all 14959
all 14960
spec 734 17 2754
spec 14961 5 14962
spec 14942 322 14963
spec 14926 127 14964
spec 14896 5736 14965
mp 14867 14966 2754
= 2575 667
imp 14968 89
all 14969
imp 14970 89
= 2891 893
imp 14972 89
all 14973
imp 14974 89
* 893 127
s 14976
= 7 14977
imp 14978 89
all 14979
imp 14980 89
* 1 14977
+ 14982 5
= 142 14983
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
imp 14981 14988
imp 14989 89
= 864 14869
imp 14991 89
all 14992
imp 14993 89
+ 14874 862
= 142 14995
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 14994 15000
imp 15001 89
imp 14990 15002
imp 14975 15003
imp 2455 14736
all 15005
spec 15006 142 2754
spec 15004 1 15007
spec 107 322 2754
mp 14971 15008 15009
mp 14635 15010 2754
mp 14855 14967 15011
mp 14614 14840 15012
intro 15013
mp 14617 14659 15014
intro 15015
mp 14658 2754 15016
intro 15017
gen 15018
mp 14637 14651 15019
intro 15020
dne 15021
intro 15022
mp 1107 2754 2754
intro 15024
intro 15025
mp 1109 2754 15026
intro 15027
dne 15028
mp 1107 15023 15029
intro 15030
mp 900 2754 2754
intro 15032
intro 15033
mp 1109 2754 15034
intro 15035
dne 15036
mp 900 15031 15037
intro 15038
mp 1110 2754 2754
intro 15040
intro 15041
mp 1112 2754 15042
intro 15043
dne 15044
mp 1110 15039 15045
intro 15046
mp 265 2754 2754
intro 15048
intro 15049
mp 1112 2754 15050
intro 15051
dne 15052
mp 265 15047 15053
intro 15054
mp 1113 15055 2754
mp 14620 2754 15056
intro 15057
gen 15058
mp 1115 2754 15059
intro 15060
dne 15061
mp 14613 2754 15062
intro 15063
gen 15064
mp 1118 2754 15065
intro 15066
dne 15067
intro 15068
gen 15069
gen 15070
gen 15071
mp 1161 14612 15072
intro 15073
= 17 51
= 323 14707
imp 15076 89
all 15077
imp 15078 89
+ 14712 142
= 127 15080
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
imp 15079 15085
imp 15086 89
= 7 14707
imp 15088 89
all 15089
imp 15090 89
+ 14712 5
= 127 15092
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 15091 15097
imp 15098 89
imp 15099 3948
imp 15087 15100
* 51 127
s 15102
= 184 15103
imp 15104 89
all 15105
imp 15106 89
* 1 15103
+ 15108 17
= 142 15109
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
imp 15107 15114
imp 15115 89
= 7 15103
imp 15117 89
all 15118
imp 15119 89
+ 15108 5
= 142 15121
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 15120 15126
imp 15127 89
imp 15128 119
imp 15116 15129
all 15130
= 621 571
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
imp 569 15136
imp 15137 89
= 621 721
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
imp 720 15143
imp 15144 89
imp 15145 119
imp 15138 15146
all 15147
all 15148
all 15149
spec 734 5 2754
spec 15150 1 15151
spec 732 0 15152
spec 15131 17 15153
spec 15101 51 15154
mp 1079 15155 2754
mp 265 15156 2754
intro 15157
mp 1079 2754 2754
intro 15159
intro 15160
mp 1081 2754 15161
intro 15162
dne 15163
mp 1079 15158 15164
intro 15165
mp 1067 2754 2754
intro 15167
intro 15168
mp 1081 2754 15169
intro 15170
dne 15171
mp 1067 15166 15172
intro 15173
mp 1082 2754 2754
intro 15175
intro 15176
mp 1084 2754 15177
intro 15178
dne 15179
mp 1082 15174 15180
intro 15181
mp 1084 2754 15050
intro 15183
dne 15184
mp 265 15182 15185
intro 15186
mp 1085 15187 2754
mp 15075 2754 15188
intro 15189
gen 15190
mp 1087 2754 15191
intro 15192
dne 15193
mp 3525 2754 15194
intro 15195
gen 15196
mp 1090 2754 15197
intro 15198
dne 15199
intro 15200
gen 15201
gen 15202
mp 1095 15074 15203
intro 15204
= 7223 17
spec 10911 59 2754
* 285 69
= 15208 1
* 3610 5
= 15210 1
= 15210 64
refl 7222
law 15213
subst 15212 1861 127 2754 15214
subst 15211 370 17 2754 15215
= 1 15210
* 285 70
= 7996 15218
* 8004 1
* 621 59
= 15220 15221
all 15222
spec 86 142 2754
spec 15223 5 15224
spec 15219 1 15225
subst 15217 7222 7223 15226 15214
subst 15209 7222 17 15216 15227
mp 15206 15207 15228
intro 15229
mp 10913 2754 15230
intro 15231
gen 15232
mp 373 2754 15233
intro 15234
dne 15235
mp 10879 2754 15236
intro 15237
gen 15238
mp 373 2754 15239
intro 15240
dne 15241
intro 15242
intro 15243
gen 15244
gen 15245
gen 15246
mp 1048 15205 15247
intro 15248
imp 1119 89
all 15250
imp 15251 89
imp 1033 15252
all 15253
imp 1091 89
all 15255
imp 15256 89
ind 1033
spec 15255 51 2754
spec 320 1 2754
mp 320 15259 15260
intro 15261
mp 15257 15258 15262
imp 2486 89
all 15264
imp 15265 89
spec 15264 1438 2754
s 7845
+ 15268 1
= 15269 2461
imp 15270 89
all 15271
imp 15272 89
+ 2466 7845
= 17 15274
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
imp 15273 15279
imp 15280 89
imp 15281 89
imp 2458 15282
imp 15283 89
imp 15284 89
imp 265 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
imp 1149 15293
= 5596 906
imp 15295 89
all 15296
imp 15297 89
+ 911 5594
= 17 15299
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
imp 15298 15304
imp 15305 89
imp 15306 89
imp 5724 15307
imp 15308 89
imp 15309 89
imp 265 15310
imp 15311 89
imp 15312 89
all 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
imp 1205 15318
all 15319
spec 934 17 2754
spec 15320 5 15321
spec 15294 1 15322
mp 892 15323 2754
mp 931 15267 15324
intro 15325
mp 15266 2754 15326
intro 15327
gen 15328
mp 1032 2754 15329
intro 15330
dne 15331
intro 15332
gen 15333
mp 15254 15263 15334
gen 15335
mp 1035 15249 15336
intro 15337
imp 3491 89
all 15339
imp 15340 89
spec 1029 5 2754
spec 15341 1 15342
imp 1339 2601
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15348 11752
imp 15349 89
imp 15350 89
imp 4075 15351
imp 15352 89
imp 15353 89
imp 3472 15354
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
imp 1706 89
all 15363
imp 15364 89
imp 11760 89
all 15366
imp 15367 89
spec 15363 5 2754
spec 15366 1 2754
mp 1022 15370 2754
intro 15371
mp 15368 15369 15372
intro 15373
mp 15365 2754 15374
intro 15375
gen 15376
mp 1024 2754 15377
intro 15378
dne 15379
mp 15362 2754 15380
intro 15381
gen 15382
mp 1027 15343 15383
intro 15384
dne 15385
gen 15386
gen 15387
mp 1030 15338 15388
intro 15389
imp 349 15341
all 15391
all 15392
= 7 6
imp 15394 89
all 15395
imp 15396 89
imp 11423 15341
imp 3814 89
all 15399
imp 15400 89
imp 349 15401
all 15402
spec 15403 208 2754
spec 15398 1 15404
spec 107 208 2754
mp 15397 15405 15406
gen 15407
intro 15408
all 15398
imp 15392 15410
all 15411
= 7 0
imp 15413 89
all 15414
imp 15415 89
imp 15416 1028
all 15417
ind 15392
spec 196 1 2754
imp 112 201
imp 269 15421
spec 8340 0 8341
spec 15422 1 15423
mp 15416 15424 2754
mp 112 15425 9479
mp 195 15420 15426
intro 15427
dne 15428
intro 15429
gen 15430
mp 15418 15419 15431
imp 1491 89
imp 940 1493
imp 3904 3871
imp 15435 89
imp 15436 89
all 15437
imp 15438 89
imp 2358 1011
imp 1004 15440
imp 15441 89
imp 15439 15442
imp 15443 89
imp 15444 89
imp 15434 15445
imp 15446 89
imp 15447 89
imp 11921 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
spec 15339 0 2754
imp 1491 1493
= 64 5
imp 15456 89
imp 13818 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 207 1507
imp 1505 15463
imp 15464 89
imp 15462 15465
imp 15466 89
imp 15467 89
imp 9526 15468
imp 15469 89
imp 15470 89
imp 15455 15471
imp 15472 89
spec 15451 1 2754
mp 15455 2754 9540
imp 5689 309
imp 15476 89
imp 15477 89
imp 265 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
all 15484
imp 15485 89
imp 56 89
imp 15486 15487
imp 15488 89
spec 15460 51 2754
spec 320 17 2754
mp 15486 2754 15491
spec 56 1 2754
mp 56 15492 15493
intro 15494
mp 15489 15490 15495
intro 15496
mp 15462 2754 15497
mp 15464 15498 11519
intro 15499
mp 15467 9541 15500
intro 15501
mp 15470 15475 15502
intro 15503
mp 15473 15474 15504
intro 15505
mp 15453 15454 15506
intro 15507
mp 15341 2754 15508
intro 15509
imp 1611 2601
imp 15511 89
imp 15512 89
all 15513
imp 15514 89
imp 1446 1623
imp 1577 15516
imp 15517 89
imp 15515 15518
imp 15519 89
imp 15520 89
imp 4075 15521
imp 15522 89
imp 15523 89
imp 1596 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
all 15530
imp 15531 89
imp 2563 89
all 15533
imp 15534 89
imp 532 15535
spec 15536 1 2754
+ 252 1
= 15538 17
imp 15539 89
all 15540
imp 15541 89
= 7 252
imp 15543 89
all 15544
imp 15545 89
= 184 14707
imp 15547 89
all 15548
imp 15549 89
+ 14707 1
= 15551 5
imp 15552 89
all 15553
imp 15554 89
imp 15555 201
imp 15550 15556
s 55
spec 8340 15558 8341
spec 15557 5 15559
= 208 15558
= 6 1
imp 15562 201
spec 125 208 2754
spec 15563 15558 15564
= 1 252
= 252 1
+ 1 51
spec 15 1 2754
spec 14 51 15569
+ 5 51
= 1 15571
= 15571 1
+ 1 0
s 15574
s 9972
= 15576 208
add0 1
law 15578
refl 15575
law 15580
subst 15577 15574 1 15579 15581
addS 1 0
law 15583
subst 15573 15575 208 15582 15584
refl 15568
law 15586
subst 15572 15568 208 15585 15587
= 252 208
refl 15558
law 15590
subst 15589 55 1 15493 15591
subst 15567 208 15568 15588 15592
subst 15567 15568 328 15570 15593
subst 15566 15558 328 15594 15591
subst 15562 15568 328 15570 15588
subst 15562 328 15558 15595 15596
mp 15561 15565 15597
mp 15546 15560 15598
= 1965 17
imp 15600 89
all 15601
imp 15602 89
= 15538 1861
imp 15604 89
all 15605
imp 15606 89
= 15551 3610
imp 15608 89
all 15609
imp 15610 89
= 8785 5
imp 15612 89
all 15613
imp 15614 89
imp 15615 15555
imp 15611 15616
+ 15103 1
= 15618 17
imp 15619 89
all 15620
imp 15621 89
= 15618 5
imp 15623 89
all 15624
imp 15625 89
imp 123 15626
imp 15622 15627
all 15628
spec 140 15558 2754
spec 15629 370 15630
spec 15617 5 15631
= 15551 1829
imp 15633 89
all 15634
imp 15635 89
imp 123 15636
imp 332 15637
imp 1308 15638
= 15551 8004
imp 15640 89
all 15641
imp 15642 89
imp 123 15643
imp 332 15644
imp 1577 15645
all 15646
= 15551 163
imp 15648 89
all 15649
imp 15650 89
imp 123 15651
imp 332 15652
imp 1505 15653
all 15654
all 15655
spec 344 51 2754
spec 15656 127 15657
spec 15647 1 15658
spec 15639 1 15659
imp 939 89
imp 11024 89
imp 15662 1964
spec 351 127 2754
spec 15663 51 15664
mp 15661 15665 2754
mp 1004 15660 15666
= 1006 0
subst 15668 0 1 9544 2760
subst 1970 370 0 15669 8056
mp 940 2754 15670
intro 15671
mp 206 15672 9481
intro 15673
mp 4771 9480 15674
mp 361 15667 15675
spec 107 1 2754
mp 107 15676 15677
mp 15607 15632 15678
imp 2757 15615
spec 125 370 2754
spec 15680 5 15681
mp 1040 15682 2754
mp 15603 15679 15683
mp 15542 15599 15684
mp 349 15537 15685
imp 2433 89
all 15687
imp 15688 89
imp 2721 2383
imp 15690 89
imp 15691 89
all 15692
imp 15693 89
imp 15694 5794
imp 15695 89
imp 15696 89
imp 2621 15697
imp 15698 89
imp 15699 89
imp 2690 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
all 15706
imp 15707 89
imp 2845 2765
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 15713 6107
imp 15714 89
imp 15715 89
imp 2763 15716
imp 15717 89
imp 15718 89
imp 2814 15719
imp 15720 89
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
all 15725
imp 15726 89
= 412 0
imp 2689 15728
imp 2176 15728
imp 4862 2707
all 15731
all 15732
imp 15733 5559
imp 15734 89
imp 15735 89
imp 265 15736
imp 15737 89
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
imp 15744 2383
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
imp 15749 5794
imp 15750 89
imp 15751 89
imp 15730 15752
imp 15753 89
imp 15754 89
imp 15729 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
spec 15725 183 2754
= 183 0
imp 2182 15762
imp 1534 15762
imp 5214 2201
all 15765
all 15766
imp 15767 5234
imp 15768 89
imp 15769 89
imp 265 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
= 1438 285
imp 15779 89
imp 15778 15780
imp 15781 89
imp 15782 89
all 15783
imp 15784 89
imp 1578 2228
imp 2164 15786
imp 15787 89
imp 15785 15788
imp 15789 89
imp 15790 89
imp 15764 15791
imp 15792 89
imp 15793 89
imp 15763 15794
imp 15795 89
spec 15758 5 2754
mp 2182 2754 2754
intro 15798
dne 15799
intro 15800
mp 15763 2754 15801
mp 1534 2754 2754
intro 15803
dne 15804
intro 15805
mp 15764 2754 15806
imp 2455 1552
all 15808
all 15809
= 14291 2461
imp 15811 89
all 15812
imp 15813 89
+ 2466 10536
= 17 15815
imp 15816 89
all 15817
imp 15818 89
imp 15819 89
imp 15814 15820
imp 15821 89
imp 15822 89
imp 15810 15823
imp 15824 89
imp 15825 89
imp 265 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
* 3991 5
= 15835 142
imp 15836 89
imp 15834 15837
imp 15838 89
spec 15783 3991 2754
= 13128 5220
imp 15841 89
all 15842
imp 15843 89
+ 5225 13126
= 17 15845
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
imp 15844 15850
imp 15851 89
imp 15852 89
imp 15767 15853
imp 15854 89
imp 15855 89
imp 265 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
all 15862
imp 15863 89
imp 2255 15864
spec 13185 17 13186
spec 15865 1 15866
mp 1611 15867 2754
mp 15834 2754 15868
* 862 17
= 15870 1
* 621 64
* 628 7165
= 15873 1
= 15873 2223
refl 15872
law 15876
subst 15875 64 127 2754 15877
subst 15874 6994 142 2754 15878
* 1 1049
= 1 15873
* 1 8004
* 5 10204
= 15883 59
refl 15882
law 15885
subst 15884 8004 1049 10207 15886
spec 10077 5 10078
* 1579 5
* 8574 17
= 15890 1438
refl 15889
law 15892
subst 15891 1579 3991 10083 15893
= 1 15890
spec 10090 5 10096
subst 15895 15889 15872 15896 15893
subst 15874 15889 15835 15894 15897
subst 15874 15835 15882 15888 15898
subst 15874 15882 15880 15887 15899
subst 15881 15872 15880 15900 15877
subst 15871 15882 15880 15887 15888
subst 15871 15880 15872 15901 15902
subst 15871 15872 142 15879 15903
mp 15836 15869 15904
intro 15905
mp 15839 15840 15906
intro 15907
mp 15785 2754 15908
mp 2164 2754 2754
= 2223 0
subst 5030 127 0 2754 5109
mul0 621
law 15913
subst 15911 0 127 15912 15914
= 1 13513
refl 6994
law 15917
subst 15916 6994 142 2754 15918
subst 9256 6994 0 15915 15919
mp 1534 2754 15920
intro 15921
mp 1446 15910 15922
intro 15923
intro 15924
mp 15787 15909 15925
intro 15926
mp 15790 15807 15927
intro 15928
mp 15793 15802 15929
intro 15930
mp 15796 15797 15931
intro 15932
mp 15760 15761 15933
intro 15934
intro 15935
mp 994 2754 2754
intro 15937
intro 15938
mp 3796 2754 15939
intro 15940
dne 15941
mp 994 15936 15942
intro 15943
mp 1611 2754 2754
intro 15945
intro 15946
mp 3796 2754 15947
intro 15948
dne 15949
mp 1611 15944 15950
intro 15951
mp 3797 15952 2754
mp 15727 2754 15953
intro 15954
gen 15955
mp 3799 2754 15956
intro 15957
dne 15958
intro 15959
mp 3802 2754 2754
intro 15961
intro 15962
mp 3804 2754 15963
intro 15964
dne 15965
mp 3802 15960 15966
intro 15967
mp 3800 2754 2754
intro 15969
intro 15970
mp 3804 2754 15971
intro 15972
dne 15973
mp 3800 15968 15974
intro 15975
mp 3805 2754 2754
intro 15977
intro 15978
mp 3807 2754 15979
intro 15980
dne 15981
mp 3805 15976 15982
intro 15983
mp 3807 2754 12494
intro 15985
dne 15986
mp 943 15984 15987
intro 15988
mp 3808 2754 2754
intro 15990
intro 15991
mp 3810 2754 15992
intro 15993
dne 15994
mp 3808 15989 15995
intro 15996
mp 1596 2754 2754
intro 15998
intro 15999
mp 3810 2754 16000
intro 16001
dne 16002
mp 1596 15997 16003
intro 16004
mp 3811 16005 2754
mp 15708 2754 16006
intro 16007
gen 16008
mp 3813 2754 16009
intro 16010
dne 16011
mp 15689 2754 16012
intro 16013
gen 16014
mp 15400 15686 16015
intro 16016
dne 16017
mp 15532 2754 16018
intro 16019
gen 16020
mp 1042 2754 16021
intro 16022
dne 16023
mp 15341 2754 16024
intro 16025
mp 1507 15510 16026
intro 16027
dne 16028
mp 15341 2754 16029
intro 16030
mp 206 2754 2754
intro 16032
dne 16033
intro 16034
intro 16035
mp 15464 15498 16036
intro 16037
mp 15467 9541 16038
intro 16039
mp 15470 15475 16040
intro 16041
mp 15473 15474 16042
intro 16043
mp 15453 15454 16044
intro 16045
mp 15341 2754 16046
intro 16047
mp 207 16031 16048
intro 16049
dne 16050
mp 15341 2754 16051
intro 16052
imp 739 2662
imp 1004 16054
spec 6848 17 6849
spec 16055 51 16056
mp 1505 16057 2754
mp 1491 16058 2754
mp 6838 6839 16059
intro 16060
dne 16061
intro 16062
intro 16063
mp 15464 15498 16064
intro 16065
mp 15467 9541 16066
intro 16067
mp 15470 15475 16068
intro 16069
mp 15473 15474 16070
intro 16071
mp 15453 15454 16072
intro 16073
mp 15341 2754 16074
intro 16075
mp 15433 16053 16076
intro 16077
dne 16078
intro 16079
imp 1923 15535
spec 16081 1 2754
imp 136 201
imp 844 16083
spec 8340 5 8341
spec 16084 17 16085
mp 349 16086 2754
= 769 6
imp 16088 89
all 16089
imp 16090 89
imp 16091 136
spec 247 5 2754
spec 16092 17 16093
mp 690 16094 2754
mp 488 16087 16095
mp 532 16082 16096
intro 16097
gen 16098
mp 15403 16080 16099
intro 16100
gen 16101
intro 16102
gen 16103
mp 15412 15432 16104
mp 15393 15409 16105
gen 16106
mp 1030 15390 16107
intro 16108
s 7955
+ 16110 1
= 16111 5220
imp 16112 89
all 16113
imp 16114 89
+ 5225 7955
= 17 16116
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
imp 16115 16121
imp 16122 89
imp 16123 89
imp 5482 16124
imp 16125 89
imp 16126 89
imp 265 16127
imp 16128 89
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
all 16133
imp 16134 89
= 7 490
imp 16136 89
all 16137
imp 16138 89
* 1 490
+ 16140 5
= 621 16141
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 16139 16146
imp 16147 89
imp 16148 284
imp 5214 16149
all 16150
all 16151
imp 16152 89
imp 16123 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
all 16159
imp 637 284
imp 4862 16161
all 16162
all 16163
imp 16164 89
imp 5558 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
= 827 796
imp 16174 89
all 16175
imp 16176 89
imp 16177 89
imp 793 16178
imp 16179 89
imp 16180 284
imp 787 16181
all 16182
all 16183
imp 16184 89
imp 783 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
all 16193
all 16194
spec 819 5 2754
spec 16195 1 16196
spec 817 412 16197
spec 16173 2078 16198
* 621 794
s 16200
+ 16201 1
= 16202 4868
imp 16203 89
all 16204
imp 16205 89
+ 4873 16200
= 17 16207
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
imp 16206 16212
imp 16213 89
imp 16214 89
imp 5522 16215
imp 16216 89
imp 16217 89
imp 265 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 4897 1552
all 16227
all 16228
* 628 827
s 16230
+ 16231 1
= 16232 4903
imp 16233 89
all 16234
imp 16235 89
+ 4908 16230
= 17 16237
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
imp 16236 16242
imp 16243 89
imp 16244 89
imp 16229 16245
imp 16246 89
imp 16247 89
imp 265 16248
imp 16249 89
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
all 16254
imp 16255 89
= 127 258
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
imp 256 16261
imp 16262 89
= 285 1317
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
imp 1316 16268
imp 16269 89
imp 14644 16270
imp 4862 16271
all 16272
all 16273
= 127 16207
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
imp 16206 16279
imp 16280 89
imp 16281 89
imp 16274 16282
imp 16283 89
imp 16284 89
imp 16263 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
spec 16254 5 2754
spec 16288 1 2754
= 250 15103
imp 16293 89
all 16294
imp 16295 89
+ 15108 51
= 142 16297
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
imp 16296 16302
imp 16303 89
= 328 893
imp 16305 89
all 16306
imp 16307 89
= 328 1355
imp 16309 89
all 16310
imp 16311 89
* 51 142
s 16313
= 7 16314
imp 16315 89
all 16316
imp 16317 89
* 1 16314
+ 16319 5
= 285 16320
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
imp 16318 16325
imp 16326 89
imp 16327 15099
imp 16312 16328
spec 16151 0 2754
spec 16329 51 16330
spec 356 285 2754
mp 16308 16331 16332
mp 16304 16333 2754
mp 265 2754 16334
= 5 628
imp 16336 89
* 289 285
s 16338
= 950 16339
imp 16340 89
all 16341
imp 16342 89
* 1 16339
+ 16344 948
= 621 16345
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
imp 16343 16350
imp 16351 89
+ 289 1
= 16353 2962
imp 16354 89
all 16355
imp 16356 89
+ 14764 1
= 16358 3060
imp 16359 89
all 16360
imp 16361 89
* 14764 621
s 16363
= 7 16364
imp 16365 89
all 16366
imp 16367 89
* 1 16364
+ 16369 5
= 628 16370
imp 16371 89
all 16372
imp 16373 89
imp 16374 89
imp 16368 16375
imp 16376 89
* 14764 142
s 16378
= 7 16379
imp 16380 89
all 16381
imp 16382 89
* 1 16379
+ 16384 5
= 285 16385
imp 16386 89
all 16387
imp 16388 89
imp 16389 89
imp 16383 16390
imp 16391 89
imp 16377 16392
imp 16362 16393
imp 803 16148
imp 4897 16395
all 16396
spec 16397 6 2754
spec 16394 10435 16398
= 16358 6
imp 16400 89
all 16401
imp 16402 89
imp 8337 16403
spec 190 6 2754
spec 16404 628 16405
mp 1256 16406 2754
mp 16357 16399 16407
* 412 621
s 16409
= 7 16410
imp 16411 89
all 16412
imp 16413 89
* 1 16410
+ 16415 5
= 628 16416
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
imp 16414 16421
imp 16422 89
= 1312 16364
imp 16424 89
all 16425
imp 16426 89
+ 16369 1310
= 628 16428
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
imp 16427 16433
imp 16434 89
imp 16423 16435
imp 9061 16436
* 289 628
s 16438
= 1539 16439
imp 16440 89
all 16441
imp 16442 89
* 1 16439
+ 16444 1537
= 794 16445
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
imp 16443 16450
imp 16451 89
imp 803 16452
imp 2957 16453
all 16454
spec 16455 5 2754
spec 16437 1 16456
mp 1256 16457 2754
all 16397
imp 4936 837
all 16460
all 16461
= 769 3060
imp 16463 89
all 16464
imp 16465 89
imp 728 16423
imp 16466 16467
imp 16462 16468
s 2185
= 184 16470
imp 16471 89
all 16472
imp 16473 89
* 183 827
s 16475
= 7 16476
imp 16477 89
all 16478
imp 16479 89
* 1 16476
+ 16481 5
= 1309 16482
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
imp 16480 16487
imp 16488 89
imp 16489 803
imp 16474 16490
all 16491
all 16492
imp 16148 803
imp 4897 16494
imp 16493 16495
all 16496
* 183 1309
s 16498
= 7 16499
imp 16500 89
all 16501
imp 16502 89
* 1 16499
+ 16504 5
= 1536 16505
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
imp 16503 16510
imp 16511 89
imp 16512 836
imp 620 16513
all 16514
all 16515
imp 637 836
imp 844 16517
imp 16516 16518
all 16519
all 16520
* 183 1536
s 16522
= 7 16523
imp 16524 89
all 16525
imp 16526 89
* 1 16523
+ 16528 5
= 2185 16529
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 16527 16534
imp 16535 89
= 1309 630
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 627 16541
imp 16542 89
imp 16536 16543
imp 620 16544
all 16545
all 16546
= 794 747
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
imp 745 16552
imp 16553 89
imp 16554 16489
imp 844 16555
imp 16547 16556
all 16557
all 16558
all 16559
* 183 2185
s 16561
= 7 16562
imp 16563 89
all 16564
imp 16565 89
* 1 16562
+ 16567 5
= 2691 16568
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 16566 16573
imp 16574 89
imp 16575 637
imp 620 16576
all 16577
all 16578
imp 851 16512
imp 844 16580
imp 16579 16581
all 16582
all 16583
all 16584
all 16585
= 2815 829
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
imp 826 16591
imp 16592 89
imp 16593 637
imp 620 16594
all 16595
all 16596
= 2185 630
imp 16598 89
all 16599
imp 16600 89
imp 16601 89
imp 627 16602
imp 16603 89
imp 851 16604
imp 844 16605
imp 16597 16606
all 16607
all 16608
all 16609
all 16610
all 16611
spec 860 285 2754
spec 16612 142 16613
spec 16586 127 16614
spec 16560 17 16615
spec 16521 1355 16616
spec 16497 5 16617
spec 16469 1 16618
mp 16459 16619 2754
mp 5214 16620 2754
mp 284 16621 2754
mp 16148 16458 16622
mp 16352 16408 16623
intro 16624
= 25 794
imp 16626 89
all 16627
imp 16628 89
imp 1971 8337
imp 136 16630
spec 225 5 2754
spec 16631 628 16632
spec 16092 628 16093
mp 5214 16634 2754
mp 16629 16633 16635
mp 16337 16636 2754
mp 1256 16625 16637
mp 962 2754 16638
intro 16639
* 17 1309
s 16641
+ 16642 1
s 6
* 16644 142
s 16645
= 16643 16646
imp 16647 89
all 16648
imp 16649 89
* 1 16646
+ 16651 16641
= 285 16652
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
imp 16650 16657
imp 16658 89
subst 1707 5 628 2754 3549
* 4940 142
s 16661
= 1312 16662
imp 16663 89
all 16664
imp 16665 89
* 1 16662
+ 16667 1310
= 285 16668
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
imp 16666 16673
imp 16674 89
* 2962 127
s 16676
= 7 16677
imp 16678 89
all 16679
imp 16680 89
* 1 16677
+ 16682 5
= 142 16683
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
imp 16681 16688
imp 16689 89
= 2961 16677
imp 16691 89
all 16692
imp 16693 89
+ 16682 628
= 142 16695
imp 16696 89
all 16697
imp 16698 89
imp 16699 89
imp 16694 16700
imp 16701 89
+ 2962 1
* 3060 142
s 16704
= 16703 16705
imp 16706 89
all 16707
imp 16708 89
* 1 16705
+ 16710 794
= 285 16711
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
imp 16709 16716
imp 16717 89
= 7 16705
imp 16719 89
all 16720
imp 16721 89
+ 16710 5
= 285 16723
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
imp 16722 16728
imp 16729 89
imp 16730 9382
imp 16718 16731
* 4144 285
s 16733
= 184 16734
imp 16735 89
all 16736
imp 16737 89
* 1 16734
+ 16739 17
= 621 16740
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
imp 16738 16745
imp 16746 89
= 7 16734
imp 16748 89
all 16749
imp 16750 89
+ 16739 5
= 621 16752
imp 16753 89
all 16754
imp 16755 89
imp 16756 89
imp 16751 16757
imp 16758 89
imp 16759 119
imp 16747 16760
all 16761
= 184 16410
imp 16763 89
all 16764
imp 16765 89
+ 16415 17
= 628 16767
imp 16768 89
all 16769
imp 16770 89
imp 16771 89
imp 16766 16772
imp 16773 89
imp 16423 119
imp 16774 16775
all 16776
all 16777
= 794 571
imp 16779 89
all 16780
imp 16781 89
imp 16782 89
imp 569 16783
imp 16784 89
= 794 721
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
imp 720 16790
imp 16791 89
imp 16792 119
imp 16785 16793
all 16794
all 16795
all 16796
spec 734 127 2754
spec 16797 17 16798
spec 16778 628 16799
spec 16762 621 16800
spec 16732 1 16801
* 2962 285
s 16803
= 2961 16804
imp 16805 89
all 16806
imp 16807 89
* 1 16804
+ 16809 628
= 621 16810
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
imp 16808 16815
imp 16816 89
= 16703 2962
imp 16818 89
all 16819
imp 16820 89
+ 3060 1
= 16822 3060
imp 16823 89
all 16824
imp 16825 89
* 3060 621
s 16827
= 7 16828
imp 16829 89
all 16830
imp 16831 89
* 1 16828
+ 16833 5
= 628 16834
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
imp 16832 16839
imp 16840 89
imp 16841 16730
imp 16826 16842
spec 16397 628 2754
spec 16843 621 16844
spec 107 1355 2754
mp 16821 16845 16846
mp 16817 16847 2754
mp 16702 16802 16848
= 184 534
imp 16850 89
all 16851
imp 16852 89
* 1 534
+ 16854 17
= 285 16855
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
imp 16853 16860
imp 16861 89
subst 16862 5 628 2754 2754
mp 16690 16849 16863
subst 16675 621 1 16864 2754
subst 16659 628 5 16660 16865
mp 962 2754 16866
intro 16867
mp 16337 16640 16868
intro 16869
dne 16870
intro 16871
intro 16872
gen 16873
gen 16874
mp 5482 2754 16875
mp 16123 16876 2754
intro 16877
mp 16126 16335 16878
intro 16879
mp 16129 16292 16880
intro 16881
mp 16290 16291 16882
intro 16883
intro 16884
mp 16152 2754 2754
intro 16886
intro 16887
mp 16154 2754 16888
intro 16889
dne 16890
mp 16152 16885 16891
intro 16892
mp 16123 2754 2754
intro 16894
intro 16895
mp 16154 2754 16896
intro 16897
dne 16898
mp 16123 16893 16899
intro 16900
mp 16155 16901 2754
mp 16256 2754 16902
intro 16903
gen 16904
mp 16157 2754 16905
intro 16906
dne 16907
mp 16226 2754 16908
intro 16909
gen 16910
mp 16160 16199 16911
intro 16912
dne 16913
intro 16914
mp 783 2754 2754
intro 16916
intro 16917
mp 882 2754 16918
intro 16919
dne 16920
mp 783 16915 16921
intro 16922
mp 880 2754 2754
intro 16924
intro 16925
mp 882 2754 16926
intro 16927
dne 16928
mp 880 16923 16929
intro 16930
mp 883 2754 2754
intro 16932
intro 16933
mp 885 2754 16934
intro 16935
dne 16936
mp 883 16931 16937
intro 16938
mp 885 2754 15050
intro 16940
dne 16941
mp 265 16939 16942
intro 16943
mp 886 16944 2754
mp 16135 2754 16945
intro 16946
gen 16947
mp 888 2754 16948
intro 16949
dne 16950
mp 5479 2754 16951
intro 16952
gen 16953
mp 891 2754 16954
intro 16955
dne 16956
intro 16957
gen 16958
gen 16959
gen 16960
mp 935 16109 16961
intro 16962
* 412 628
s 16964
= 7 16965
imp 16966 89
all 16967
imp 16968 89
* 1 16965
+ 16970 5
= 794 16971
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
imp 16969 16976
imp 16977 89
imp 16978 89
all 16979
imp 836 89
all 16981
imp 16982 89
= 1309 277
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
imp 275 16988
imp 16989 89
imp 16990 89
all 16991
imp 16992 89
all 16993
spec 449 621 2754
spec 16994 285 16995
spec 16983 5 16996
= 184 16965
imp 16998 89
all 16999
imp 17000 89
+ 16970 17
= 794 17002
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
imp 17001 17007
imp 17008 89
* 322 794
s 17010
= 7 17011
imp 17012 89
all 17013
imp 17014 89
* 1 17011
+ 17016 5
= 827 17017
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
imp 17015 17022
imp 17023 89
* 322 621
s 17025
= 184 17026
imp 17027 89
all 17028
imp 17029 89
* 1 17026
+ 17031 17
= 628 17032
imp 17033 89
all 17034
imp 17035 89
imp 17036 89
imp 17030 17037
imp 17038 89
= 7 17026
imp 17040 89
all 17041
imp 17042 89
+ 17031 5
= 628 17044
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
imp 17043 17049
imp 17050 89
imp 17051 119
imp 17039 17052
* 667 628
s 17054
= 184 17055
imp 17056 89
all 17057
imp 17058 89
* 1 17055
+ 17060 17
= 794 17061
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
imp 17059 17066
imp 17067 89
= 7 17055
imp 17069 89
all 17070
imp 17071 89
+ 17060 5
= 794 17073
imp 17074 89
all 17075
imp 17076 89
imp 17077 89
imp 17072 17078
imp 17079 89
imp 17080 119
imp 17068 17081
all 17082
* 412 794
s 17084
= 184 17085
imp 17086 89
all 17087
imp 17088 89
* 1 17085
+ 17090 17
= 827 17091
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
imp 17089 17096
imp 17097 89
= 7 17085
imp 17099 89
all 17100
imp 17101 89
+ 17090 5
= 827 17103
imp 17104 89
all 17105
imp 17106 89
imp 17107 89
imp 17102 17108
imp 17109 89
imp 17110 119
imp 17098 17111
all 17112
all 17113
= 1309 571
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
imp 569 17119
imp 17120 89
= 1309 721
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
imp 720 17126
imp 17127 89
imp 17128 119
imp 17121 17129
all 17130
all 17131
all 17132
spec 734 285 2754
spec 17133 142 17134
spec 17114 17 17135
spec 17083 1 17136
spec 17053 5 17137
= 769 142
imp 17139 89
all 17140
imp 17141 89
= 323 285
imp 17143 89
all 17144
imp 17145 89
imp 17024 17051
imp 17146 17147
imp 787 16490
all 17149
spec 17150 17 2754
spec 17148 1 17151
mp 17142 17152 2754
mp 16978 17153 2754
mp 14763 17138 17154
mp 14938 17155 2754
subst 17024 1 5 17156 2754
mp 17009 2754 17157
intro 17158
gen 17159
mp 16980 16997 17160
intro 17161
dne 17162
intro 17163
intro 17164
intro 17165
gen 17166
gen 17167
gen 17168
gen 17169
gen 17170
gen 17171
gen 17172
mp 861 16963 17173
intro 17174
imp 477 397
imp 361 17176
all 17177
+ 285 17
+ 17179 1
= 17180 5
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
imp 17178 17185
imp 17186 89
imp 17187 89
imp 361 17188
imp 17189 89
imp 17190 89
all 17191
+ 621 127
+ 17193 1
= 17194 5
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
imp 400 17199
imp 17200 89
imp 17201 89
imp 361 17202
imp 17203 89
imp 17204 89
all 17205
imp 17206 89
spec 410 128 2754
spec 17207 5 17208
imp 836 284
imp 947 17210
all 17211
all 17212
imp 17213 89
imp 1173 17214
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 803 754
imp 787 17223
all 17224
all 17225
imp 17226 89
all 17227
imp 12098 397
imp 361 17229
all 17230
imp 836 754
imp 947 17232
all 17233
all 17234
imp 17235 89
all 17236
imp 17237 89
imp 9251 17238
imp 17231 17239
imp 361 17240
imp 16489 754
imp 620 17242
all 17243
all 17244
imp 17245 89
all 17246
imp 17247 89
imp 12185 17248
imp 400 17249
imp 361 17250
all 17251
= 1536 630
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
imp 627 17257
imp 17258 89
imp 17259 754
imp 620 17260
all 17261
all 17262
imp 17263 89
all 17264
imp 17265 89
imp 14809 17266
imp 400 17267
imp 361 17268
all 17269
all 17270
spec 767 142 2754
spec 17271 127 17272
spec 17252 17 17273
spec 17241 1 17274
mp 361 17275 2754
mp 17178 17276 2754
= 1403 17179
imp 17278 89
all 17279
imp 17280 89
= 1528 17193
imp 17282 89
all 17283
imp 17284 89
imp 17198 9251
imp 17285 17286
imp 123 12185
imp 12149 17288
all 17289
spec 140 142 2754
spec 17290 10800 17291
spec 17287 1 17292
= 10800 10800
spec 17279 5 2754
refl 10800
law 17296
mp 17294 17295 17297
intro 17298
mp 17281 17293 17299
mp 17184 17300 2754
mp 11024 17277 17301
imp 16489 284
imp 1256 17303
all 17304
all 17305
imp 17306 89
imp 2587 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
imp 17312 89
all 17313
imp 17314 89
* 667 127
s 17316
= 323 17317
imp 17318 89
all 17319
imp 17320 89
* 1 17317
+ 17322 142
= 5 17323
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
imp 17321 17328
imp 17329 89
= 142 16141
imp 17331 89
all 17332
imp 17333 89
imp 17334 89
imp 16139 17335
imp 17336 89
= 127 16141
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
imp 16139 17342
imp 17343 89
imp 17337 17344
imp 947 17345
all 17346
all 17347
imp 17348 89
imp 17330 17349
imp 17350 89
imp 17351 89
all 17352
imp 12098 525
imp 361 17354
all 17355
imp 9255 606
imp 361 17357
all 17358
* 893 142
s 17360
= 184 17361
imp 17362 89
all 17363
imp 17364 89
* 1 17361
+ 17366 17
= 5 17367
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
imp 17365 17372
imp 17373 89
= 285 630
imp 17375 89
all 17376
imp 17377 89
imp 17378 89
imp 627 17379
imp 17380 89
imp 17381 644
imp 1256 17382
all 17383
all 17384
imp 17385 89
imp 17374 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
imp 393 17391
imp 17359 17392
imp 602 17393
imp 393 481
imp 361 17395
all 17396
= 5 14931
imp 17398 89
all 17399
imp 17400 89
imp 17401 89
imp 14930 17402
imp 17403 89
= 621 796
imp 17405 89
all 17406
imp 17407 89
imp 17408 89
imp 793 17409
imp 17410 89
= 127 796
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
imp 793 17416
imp 17417 89
imp 17411 17418
imp 620 17419
all 17420
all 17421
imp 17422 89
imp 17404 17423
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
imp 477 17428
imp 17397 17429
imp 473 17430
all 17431
spec 660 1 2754
spec 659 5 17433
spec 17432 127 17434
spec 17394 17 17435
mp 332 17436 2754
mp 17356 17437 2754
= 17194 17
imp 17439 89
all 17440
imp 17441 89
= 128 17193
imp 17443 89
all 17444
imp 17445 89
+ 628 142
= 143 17447
imp 17448 89
all 17449
imp 17450 89
+ 17447 1
= 17452 5
imp 17453 89
all 17454
imp 17455 89
imp 17456 739
imp 17451 17457
spec 11883 17179 11884
spec 17458 5 17459
+ 17 285
= 17461 17179
spec 17444 285 2754
spec 5125 285 5126
mp 17462 17463 17464
intro 17465
mp 17446 17460 17466
mp 17442 17467 2754
mp 132 17438 17468
imp 16512 284
imp 1351 17470
all 17471
all 17472
imp 17473 89
imp 2903 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
all 17480
imp 17481 89
spec 17480 1 2754
imp 836 17344
imp 947 17484
all 17485
all 17486
imp 17487 89
imp 17330 17488
imp 17489 89
spec 17310 17 2754
mp 17330 2754 2754
= 285 16416
imp 17493 89
all 17494
imp 17495 89
imp 17496 89
imp 16414 17497
imp 17498 89
= 142 16416
imp 17500 89
all 17501
imp 17502 89
imp 17503 89
imp 16414 17504
imp 17505 89
imp 17499 17506
imp 9036 17507
= 285 796
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
imp 793 17513
imp 17514 89
imp 17411 17515
imp 1351 17516
all 17517
spec 17518 5 2754
spec 17508 1 17519
mp 947 17520 2754
* 412 827
s 17522
= 7 17523
imp 17524 89
all 17525
imp 17526 89
* 1 17523
+ 17528 5
= 1309 17529
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
imp 17527 17534
imp 17535 89
imp 17536 17499
imp 9036 17537
imp 16512 17411
imp 1351 17539
all 17540
spec 17541 5 2754
spec 17538 1 17542
mp 947 17543 2754
mp 836 17544 2754
mp 17337 17521 17545
intro 17546
intro 17547
gen 17548
gen 17549
mp 17487 17492 17550
intro 17551
mp 17490 17491 17552
intro 17553
mp 17312 17483 17554
intro 17555
intro 17556
mp 17348 2754 2754
intro 17558
intro 17559
mp 17350 2754 17560
intro 17561
dne 17562
mp 17348 17557 17563
intro 17564
intro 17492
intro 17566
mp 17350 2754 17567
intro 17568
dne 17569
mp 17330 17565 17570
intro 17571
mp 17351 17572 2754
mp 17482 2754 17573
intro 17574
gen 17575
mp 17353 17469 17576
intro 17577
dne 17578
mp 17315 2754 17579
intro 17580
gen 17581
mp 17228 17302 17582
intro 17583
dne 17584
intro 17585
mp 17184 2754 2754
intro 17587
intro 17588
mp 17186 2754 17589
intro 17590
dne 17591
mp 17184 17586 17592
intro 17593
mp 17178 2754 2754
intro 17595
intro 17596
mp 17186 2754 17597
intro 17598
dne 17599
mp 17178 17594 17600
intro 17601
mp 17187 2754 2754
intro 17603
intro 17604
mp 17189 2754 17605
intro 17606
dne 17607
mp 17187 17602 17608
intro 17609
mp 361 2754 2754
intro 17611
intro 17612
mp 17189 2754 17613
intro 17614
dne 17615
mp 361 17610 17616
intro 17617
mp 17190 17618 2754
mp 17222 2754 17619
intro 17620
gen 17621
mp 17192 17209 17622
intro 17623
dne 17624
gen 17625
gen 17626
gen 17627
gen 17628
mp 820 17175 17629
intro 17630
imp 803 17344
imp 2012 17632
all 17633
all 17634
imp 17635 89
all 17636
imp 17637 89
imp 393 17638
all 17639
spec 17639 5 2754
mp 8202 17641 8228
intro 17642
= 184 322
imp 17644 89
all 17645
imp 17646 89
imp 17647 17632
all 17648
all 17649
imp 17650 89
all 17651
imp 17652 89
imp 532 17653
imp 17639 17654
all 17655
= 2 17
imp 17657 89
all 17658
imp 17659 89
imp 269 755
all 17661
all 17662
imp 17663 89
all 17664
imp 17665 89
imp 17660 17666
ind 17639
= 0 277
imp 17669 89
all 17670
imp 17671 89
imp 17672 89
imp 275 17673
imp 17674 89
imp 16148 17675
imp 269 17676
all 17677
all 17678
spec 17664 0 2754
= 184 17
imp 17681 89
all 17682
imp 17683 89
spec 196 5 2754
= 769 0
imp 17686 89
all 17687
imp 17688 89
imp 112 8337
imp 17689 17690
spec 14818 0 14819
spec 17691 5 17692
mp 269 17693 2754
spec 112 5 2754
mp 17660 17694 17695
mp 17684 17685 17696
intro 17697
dne 17698
intro 17699
intro 17700
gen 17701
gen 17702
mp 17679 17680 17703
intro 17704
intro 17705
mp 17667 17668 17706
mp 393 2754 2754
= 184 667
imp 17709 89
all 17710
imp 17711 89
imp 836 644
imp 17712 17713
all 17714
all 17715
imp 17716 89
all 17717
imp 17718 89
imp 16423 89
all 17720
imp 803 89
all 17722
imp 17723 89
= 827 277
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
imp 275 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
all 17734
spec 449 285 2754
spec 17735 142 17736
spec 17724 5 17737
imp 16489 17418
imp 897 17739
all 17740
all 17741
imp 17742 89
all 17743
imp 17744 89
s 3946
= 184 17746
imp 17747 89
all 17748
imp 17749 89
* 1 17746
+ 17751 17
= 5 17752
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
imp 17750 17757
imp 17758 89
imp 17515 17418
imp 787 17760
all 17761
all 17762
imp 17763 89
imp 17759 17764
imp 17765 89
imp 17766 89
all 17767
imp 12098 2063
imp 361 17769
all 17770
s 3954
= 184 17772
imp 17773 89
all 17774
imp 17775 89
* 1 17772
+ 17777 17
= 5 17778
imp 17779 89
all 17780
imp 17781 89
imp 17782 89
imp 17776 17783
imp 17784 89
= 621 829
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
imp 826 17790
imp 17791 89
= 127 829
imp 17793 89
all 17794
imp 17795 89
imp 17796 89
imp 826 17797
imp 17798 89
imp 17792 17799
imp 947 17800
all 17801
all 17802
imp 17803 89
imp 17785 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
imp 12098 17809
imp 17771 17810
imp 8391 17811
imp 393 2799
imp 361 17813
all 17814
= 5 17002
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
imp 17001 17820
imp 17821 89
= 628 16482
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
imp 16480 17827
imp 17828 89
= 127 16482
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
imp 16480 17834
imp 17835 89
imp 17829 17836
imp 620 17837
all 17838
all 17839
imp 17840 89
imp 17822 17841
imp 17842 89
imp 17843 89
all 17844
imp 17845 89
imp 9255 17846
imp 17815 17847
imp 8420 17848
all 17849
= 794 630
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
imp 627 17855
imp 17856 89
imp 17857 644
imp 620 17858
all 17859
all 17860
imp 17861 89
imp 616 17862
imp 17863 89
imp 17864 89
all 17865
imp 17866 89
imp 393 17867
imp 609 17868
imp 602 17869
all 17870
all 17871
spec 660 5 2754
spec 17872 127 17873
spec 17850 17 17874
spec 17812 1 17875
mp 473 17876 2754
= 8 628
imp 17878 89
all 17879
imp 17880 89
imp 17881 2063
imp 361 17882
spec 17883 1 2754
mp 361 17884 2754
= 143 621
imp 17886 89
all 17887
imp 17888 89
imp 11024 123
imp 8308 17890
spec 140 1 2754
spec 139 127 17892
spec 17891 285 17893
mp 477 17894 2754
mp 17889 17895 2754
mp 9255 17885 17896
intro 17897
intro 17898
gen 17899
mp 484 17877 17900
= 2178 142
imp 17902 89
all 17903
imp 17904 89
imp 14809 123
imp 16629 17906
spec 139 621 17892
spec 17907 127 17908
* 322 628
s 17910
= 7 17911
imp 17912 89
all 17913
imp 17914 89
* 1 17911
+ 17916 5
= 794 17917
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
imp 17915 17922
imp 17923 89
= 8 794
imp 17925 89
all 17926
imp 17927 89
imp 17924 17928
= 8 827
imp 17930 89
all 17931
imp 17932 89
imp 836 17933
all 17934
= 8 1309
imp 17936 89
all 17937
imp 17938 89
imp 16990 17939
all 17940
all 17941
spec 665 621 2754
spec 17942 285 17943
spec 17935 17 17944
spec 17929 1 17945
mp 16423 17946 2754
mp 17881 17909 17947
mp 17905 17948 2754
mp 477 17901 17949
imp 16512 17799
imp 2455 17951
all 17952
all 17953
imp 17954 89
all 17955
imp 17956 89
spec 17955 1 2754
= 5 285
imp 17959 89
= 769 628
imp 17961 89
all 17962
imp 17963 89
= 621 17103
imp 17965 89
all 17966
imp 17967 89
imp 17968 89
imp 17102 17969
imp 17970 89
= 142 17103
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
imp 17102 17976
imp 17977 89
imp 17971 17978
imp 17964 17979
= 285 16482
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
imp 16480 17985
imp 17986 89
imp 17829 17987
imp 1256 17988
all 17989
spec 17990 5 2754
spec 17980 1 17991
mp 787 17992 2754
* 412 1309
s 17994
= 7 17995
imp 17996 89
all 17997
imp 17998 89
* 1 17995
+ 18000 5
= 1536 18001
imp 18002 89
all 18003
imp 18004 89
imp 18005 89
imp 17999 18006
imp 18007 89
imp 18008 17971
imp 17964 18009
imp 16536 17829
imp 1256 18011
all 18012
spec 18013 5 2754
spec 18010 1 18014
mp 787 18015 2754
mp 16489 18016 2754
mp 17515 17993 18017
intro 18018
spec 16631 285 16632
spec 16092 285 16093
mp 897 18021 2754
mp 8313 18020 18022
mp 17960 18023 2754
mp 787 18019 18024
mp 17418 2754 18025
intro 18026
* 6 794
s 18028
= 184 18029
imp 18030 89
all 18031
imp 18032 89
* 1 18029
+ 18034 17
= 142 18035
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
imp 18033 18040
imp 18041 89
subst 1707 5 285 2754 3549
* 893 827
s 18044
= 7 18045
imp 18046 89
all 18047
imp 18048 89
* 1 18045
+ 18050 5
= 1309 18051
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
imp 18049 18056
imp 18057 89
* 1355 794
s 18059
= 7 18060
imp 18061 89
all 18062
imp 18063 89
* 1 18060
+ 18065 5
= 142 18066
imp 18067 89
all 18068
imp 18069 89
imp 18070 89
imp 18064 18071
imp 18072 89
= 323 18045
imp 18074 89
all 18075
imp 18076 89
+ 18050 142
= 1309 18078
imp 18079 89
all 18080
imp 18081 89
imp 18082 89
imp 18077 18083
imp 18084 89
* 1355 1309
s 18086
= 2575 18087
imp 18088 89
all 18089
imp 18090 89
* 1 18087
+ 18092 285
= 1536 18093
imp 18094 89
all 18095
imp 18096 89
imp 18097 89
imp 18091 18098
imp 18099 89
= 7 18087
imp 18101 89
all 18102
imp 18103 89
+ 18092 5
= 1536 18105
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
imp 18104 18110
imp 18111 89
imp 18112 11045
imp 18100 18113
* 2962 1536
s 18115
= 184 18116
imp 18117 89
all 18118
imp 18119 89
* 1 18116
+ 18121 17
= 2185 18122
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
imp 18120 18127
imp 18128 89
= 7 18116
imp 18130 89
all 18131
imp 18132 89
+ 18121 5
= 2185 18134
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
imp 18133 18139
imp 18140 89
imp 18141 119
imp 18129 18142
all 18143
* 412 2185
s 18145
= 184 18146
imp 18147 89
all 18148
imp 18149 89
* 1 18146
+ 18151 17
= 2691 18152
imp 18153 89
all 18154
imp 18155 89
imp 18156 89
imp 18150 18157
imp 18158 89
= 7 18146
imp 18160 89
all 18161
imp 18162 89
+ 18151 5
= 2691 18164
imp 18165 89
all 18166
imp 18167 89
imp 18168 89
imp 18163 18169
imp 18170 89
imp 18171 119
imp 18159 18172
all 18173
all 18174
= 2815 571
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
imp 569 18180
imp 18181 89
= 2815 721
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
imp 720 18187
imp 18188 89
imp 18189 119
imp 18182 18190
all 18191
all 18192
all 18193
spec 734 827 2754
spec 18194 794 18195
spec 18175 285 18196
spec 18144 127 18197
spec 18114 1 18198
mp 18085 18199 2754
mp 18058 18200 2754
subst 18073 127 1 18201 2754
intro 18202
* 6 1309
s 18204
= 184 18205
imp 18206 89
all 18207
imp 18208 89
* 1 18205
+ 18210 17
= 1536 18211
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
imp 18209 18216
imp 18217 89
refl 285
law 18219
subst 2800 285 5 18043 18220
subst 18218 5 285 18221 2754
mp 18058 18203 18222
subst 18042 285 5 18043 18223
mp 17418 2754 18224
intro 18225
mp 17960 18027 18226
intro 18227
dne 18228
intro 18229
intro 18230
gen 18231
gen 18232
mp 17742 17958 18233
intro 18234
intro 18235
mp 17763 2754 2754
intro 18237
intro 18238
mp 17765 2754 18239
intro 18240
dne 18241
mp 17763 18236 18242
intro 18243
mp 17759 2754 2754
intro 18245
intro 18246
mp 17765 2754 18247
intro 18248
dne 18249
mp 17759 18244 18250
intro 18251
mp 17766 18252 2754
mp 17957 2754 18253
intro 18254
gen 18255
mp 17768 17950 18256
intro 18257
dne 18258
mp 17745 2754 18259
intro 18260
gen 18261
mp 17721 17738 18262
intro 18263
dne 18264
mp 17719 2754 18265
intro 18266
gen 18267
mp 17637 17708 18268
intro 18269
dne 18270
intro 18271
= 25 183
imp 18273 89
all 18274
imp 18275 89
imp 201 123
imp 18276 18277
spec 139 208 17892
spec 18278 17 18279
spec 117 1 2754
mp 117 18280 18281
mp 532 18282 2754
mp 393 18272 18283
intro 18284
intro 18285
gen 18286
mp 17656 17707 18287
mp 17640 17643 18288
intro 18289
intro 18290
intro 18291
gen 18292
gen 18293
gen 18294
gen 18295
mp 768 17631 18296
intro 18297
+ 579 5
= 18299 285
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
imp 720 18304
imp 18305 89
+ 579 17
= 18307 285
imp 18308 89
all 18309
imp 18310 89
imp 18311 89
imp 569 18312
imp 18313 89
= 769 17746
imp 18315 89
all 18316
imp 18317 89
* 17746 1
+ 18319 127
= 18320 621
imp 18321 89
all 18322
imp 18323 89
imp 18324 89
imp 18318 18325
imp 18326 89
= 7 17746
imp 18328 89
all 18329
imp 18330 89
+ 18319 5
= 18332 621
imp 18333 89
all 18334
imp 18335 89
imp 18336 89
imp 18331 18337
imp 18338 89
imp 18339 1970
imp 18327 18340
* 17772 1
+ 18342 17
= 18343 628
imp 18344 89
all 18345
imp 18346 89
imp 18347 89
imp 17776 18348
imp 18349 89
= 7 17772
imp 18351 89
all 18352
imp 18353 89
+ 18342 5
= 18355 628
imp 18356 89
all 18357
imp 18358 89
imp 18359 89
imp 18354 18360
imp 18361 89
imp 18362 119
imp 18350 18363
all 18364
= 691 794
imp 18366 89
all 18367
imp 18368 89
imp 18369 89
imp 690 18370
imp 18371 89
= 418 794
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
imp 416 18377
imp 18378 89
imp 18379 119
imp 18372 18380
all 18381
all 18382
spec 710 142 2754
spec 18383 270 18384
spec 18365 5 18385
spec 18341 1 18386
+ 17751 5
= 621 18388
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
imp 18331 18393
imp 18394 89
imp 18395 18339
* 623 1
+ 18397 5
= 18398 628
imp 18399 89
all 18400
imp 18401 89
imp 18402 89
imp 627 18403
imp 18404 89
imp 637 18405
all 18406
= 794 277
imp 18408 89
all 18409
imp 18410 89
imp 18411 89
imp 275 18412
imp 18413 89
= 432 794
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
imp 275 18419
imp 18420 89
imp 18414 18421
all 18422
all 18423
spec 715 142 2754
spec 18424 127 18425
spec 18407 17 18426
spec 18396 5 18427
mp 578 18428 2754
mp 18314 18387 18429
spec 18396 1 18427
mp 728 18431 2754
mp 18306 18430 18432
intro 18433
intro 18434
gen 18435
gen 18436
gen 18437
gen 18438
gen 18439
mp 735 18298 18440
intro 18441
mp 275 2754 2754
intro 18443
intro 18444
mp 283 2754 18445
intro 18446
dne 18447
mp 275 2754 18448
mp 281 2754 2754
intro 18450
intro 18451
mp 283 2754 18452
intro 18453
dne 18454
spec 18309 1 2754
* 537 5
+ 18457 17
= 18458 1
subst 2789 142 277 2754 9385
= 18458 42
= 579 570
spec 66 271 2754
spec 18462 1 18463
refl 432
law 18465
subst 18461 431 276 18464 18466
subst 18459 277 142 18460 18467
mp 433 18456 18468
intro 18469
mp 18311 2754 18470
intro 18471
gen 18472
mp 280 18455 18473
intro 18474
dne 18475
mp 436 18449 18476
intro 18477
intro 18478
gen 18479
gen 18480
gen 18481
gen 18482
mp 716 18442 18483
intro 18484
imp 677 89
all 18486
+ 672 17
= 673 18488
= 9372 5124
= 142 127
imp 18490 18491
spec 9377 17 9378
spec 18492 672 18493
+ 14621 142
= 18495 1
* 667 1
+ 18497 127
+ 14621 127
= 18498 18499
= 769 667
imp 18501 89
all 18502
imp 18503 89
= 323 893
imp 18505 89
all 18506
imp 18507 89
+ 967 127
= 18509 621
+ 18497 142
= 18511 621
imp 18512 219
imp 18510 18513
imp 18508 18514
= 2575 1355
imp 18516 89
all 18517
imp 18518 89
+ 1260 142
= 18520 628
* 893 1
+ 18522 285
= 18523 628
imp 18524 219
imp 18521 18525
imp 18519 18526
all 18527
= 2891 2962
imp 18529 89
all 18530
imp 18531 89
+ 1356 285
= 18533 794
* 1355 1
+ 18535 17
= 18536 794
imp 18537 219
imp 18534 18538
imp 18532 18539
all 18540
all 18541
= 323 3060
imp 18543 89
all 18544
imp 18545 89
+ 2963 127
= 18547 827
* 2962 1
+ 18549 17
= 18550 827
imp 18551 219
imp 18548 18552
imp 18546 18553
all 18554
all 18555
all 18556
all 9307
spec 685 285 2754
spec 18558 142 18559
spec 18557 17 18560
spec 18542 127 18561
spec 18528 1 18562
spec 18515 5 18563
mp 18504 18564 2754
mp 677 18565 2754
mp 674 18566 2754
mp 123 11797 18567
= 2575 893
imp 18569 89
all 18570
imp 18571 89
= 18495 621
= 18498 621
imp 18574 393
imp 18573 18575
imp 18572 18576
= 2891 1355
imp 18578 89
all 18579
imp 18580 89
+ 1260 285
= 18582 628
+ 18522 142
= 18584 628
imp 18585 219
imp 18583 18586
imp 18581 18587
all 18588
= 2961 2962
imp 18590 89
all 18591
imp 18592 89
+ 1356 621
= 18594 794
imp 18595 18538
imp 18593 18596
all 18597
all 18598
spec 18557 127 18560
spec 18599 17 18600
spec 18589 5 18601
spec 18577 1 18602
mp 671 18603 2754
mp 674 18604 2754
mp 677 18605 2754
mp 219 18568 18606
subst 1707 5 1 18607 3549
subst 2663 1 5 18608 5706
refl 18488
law 18610
subst 18500 5 1 18609 18611
= 1 18509
refl 676
law 18614
subst 18613 676 285 2754 18615
subst 2807 676 18488 18612 18616
subst 18496 285 18488 18617 2754
mp 18489 18494 18618
mp 14513 2754 18619
intro 18620
gen 18621
mp 18487 2754 18622
intro 18623
dne 18624
mp 37 2754 18625
intro 18626
gen 18627
mp 694 2754 18628
intro 18629
dne 18630
intro 18631
mp 702 2754 2754
intro 18633
intro 18634
mp 704 2754 18635
intro 18636
dne 18637
mp 702 18632 18638
intro 18639
mp 416 2754 2754
intro 18641
intro 18642
mp 704 2754 18643
intro 18644
dne 18645
mp 416 18640 18646
intro 18647
mp 705 18648 2754
intro 18649
mp 695 2754 2754
intro 18651
intro 18652
mp 697 2754 18653
intro 18654
dne 18655
mp 695 18650 18656
intro 18657
intro 11466
intro 18659
mp 697 2754 18660
intro 18661
dne 18662
mp 690 18658 18663
intro 18664
mp 698 18665 2754
intro 18666
intro 18667
gen 18668
gen 18669
gen 18670
gen 18671
mp 711 18485 18672
intro 18673
s 18495
+ 18675 1
= 18676 18495
imp 18677 89
all 18678
imp 18679 89
spec 196 673 2754
+ 18509 1
= 18682 18495
imp 18683 89
all 18684
imp 18685 89
= 18676 18509
imp 18687 89
all 18688
imp 18689 89
+ 14976 285
s 18691
+ 18692 1
* 893 17
+ 18694 142
= 18693 18695
imp 18696 89
all 18697
imp 18698 89
+ 18695 1
= 18700 5
imp 18701 89
all 18702
imp 18703 89
= 18693 5
imp 18705 89
all 18706
imp 18707 89
imp 18704 18708
imp 18699 18709
* 1355 142
+ 18711 621
s 18712
+ 18713 1
= 18714 17
imp 18715 89
all 18716
imp 18717 89
= 18714 5
imp 18719 89
all 18720
imp 18721 89
imp 123 18722
imp 18718 18723
all 18724
s 673
spec 140 18726 2754
spec 18725 676 18727
spec 18710 673 18728
+ 14621 667
+ 18730 1
= 18731 18509
imp 18732 89
all 18733
imp 18734 89
= 18676 18730
imp 18736 89
all 18737
imp 18738 89
+ 14976 893
= 18693 18740
imp 18741 89
all 18742
imp 18743 89
+ 18740 1
= 18745 5
imp 18746 89
all 18747
imp 18748 89
imp 18749 18708
imp 18744 18750
+ 672 322
spec 18725 18752 18727
spec 18751 676 18753
+ 14621 322
+ 18755 1
= 18756 18730
imp 18757 89
all 18758
imp 18759 89
= 18676 18755
imp 18761 89
all 18762
imp 18763 89
+ 14976 667
= 18693 18765
imp 18766 89
all 18767
imp 18768 89
+ 18765 1
= 18770 5
imp 18771 89
all 18772
imp 18773 89
imp 18774 18708
imp 18769 18775
+ 672 412
spec 18725 18777 18727
spec 18776 18752 18778
= 18726 18777
= 18675 1
imp 18781 18708
spec 125 18726 2754
spec 18782 18777 18783
= 1 18755
addS 672 127
law 18786
refl 18777
law 18788
subst 18785 18777 18726 18787 18789
mp 18780 18784 18790
mp 18764 18779 18791
+ 14621 1
= 18793 14621
imp 18794 89
all 18795
imp 18796 89
+ 14976 1
= 18798 14976
imp 18799 89
all 18800
imp 18801 89
+ 14976 5
= 18770 18803
imp 18804 89
all 18805
imp 18806 89
imp 9441 18807
imp 18802 18808
+ 18711 1
= 18810 18711
imp 18811 89
all 18812
imp 18813 89
+ 18711 17
+ 18815 1
+ 18711 5
= 18816 18817
imp 18818 89
all 18819
imp 18820 89
imp 123 18821
imp 18814 18822
all 18823
+ 16803 1
= 18825 127
imp 18826 89
all 18827
imp 18828 89
+ 16803 17
+ 18830 1
= 18831 150
imp 18832 89
all 18833
imp 18834 89
imp 123 18835
imp 18829 18836
all 18837
all 18838
spec 159 672 2754
spec 18839 672 18840
spec 18824 412 18841
spec 18809 322 18842
spec 107 672 2754
mp 18797 18843 18844
mp 671 18845 2754
mp 18760 18792 18846
mp 18739 18754 18847
+ 967 1
= 18849 18509
imp 18850 89
all 18851
imp 18852 89
= 18731 967
imp 18854 89
all 18855
imp 18856 89
= 18745 18694
imp 18858 89
all 18859
imp 18860 89
+ 18694 1
= 18862 5
imp 18863 89
all 18864
imp 18865 89
imp 18866 18749
imp 18861 18867
+ 18711 1355
+ 18869 1
= 18870 17
imp 18871 89
all 18872
imp 18873 89
= 18870 5
imp 18875 89
all 18876
imp 18877 89
imp 123 18878
imp 18874 18879
all 18880
spec 140 18752 2754
spec 18881 675 18882
spec 18868 676 18883
* 667 183
+ 18885 1
= 18886 967
imp 18887 89
all 18888
imp 18889 89
= 18731 18885
imp 18891 89
all 18892
imp 18893 89
* 893 412
= 18745 18895
imp 18896 89
all 18897
imp 18898 89
+ 18895 1
= 18900 5
imp 18901 89
all 18902
imp 18903 89
imp 18904 18749
imp 18899 18905
* 322 6
spec 18881 18907 18882
spec 18906 675 18908
= 18752 18907
= 18730 1
imp 18911 18749
spec 125 18752 2754
spec 18912 18907 18913
= 1 18885
mulS 322 5
law 18916
refl 18907
law 18918
subst 18915 18907 18752 18917 18919
mp 18910 18914 18920
mp 18894 18909 18921
= 18900 1260
imp 18923 89
all 18924
imp 18925 89
imp 8337 18926
imp 14975 18927
= 2961 1355
imp 18929 89
all 18930
imp 18931 89
* 1355 17
+ 18933 1
= 18934 1356
imp 18935 89
all 18936
imp 18937 89
imp 123 18938
imp 18932 18939
all 18940
= 16703 127
imp 18942 89
all 18943
imp 18944 89
* 2962 17
+ 18946 1
= 18947 163
imp 18948 89
all 18949
imp 18950 89
imp 123 18951
imp 18945 18952
all 18953
all 18954
spec 172 322 2754
spec 18955 322 18956
spec 18941 6 18957
spec 18928 1 18958
mp 14971 18959 15009
mp 201 18960 2754
mp 18890 18922 18961
mp 18857 18884 18962
= 676 676
spec 18851 17 2754
mp 18964 18965 18615
intro 18966
mp 18853 18963 18967
mp 18735 18848 18968
mp 18690 18729 18969
= 676 673
= 18509 1
imp 18972 18704
spec 125 676 2754
spec 18973 673 18974
= 1 18495
refl 673
law 18977
subst 18976 673 285 2754 18978
subst 18972 285 673 18979 2754
mp 18971 18975 18980
mp 18686 18970 18981
mp 18680 18681 18982
intro 18983
imp 219 89
spec 351 1 2754
spec 350 5 18986
mp 18985 18987 2754
mp 201 18984 18988
intro 18989
dne 18990
intro 18991
intro 18992
intro 18993
gen 18994
gen 18995
gen 18996
gen 18997
gen 18998
gen 18999
mp 686 18674 19000
intro 19001
+ 5 276
= 19003 142
spec 8306 276 2754
* 5 537
+ 17 19006
= 19007 1
spec 8855 276 8856
subst 19008 277 142 18460 19009
mp 19004 19005 19010
intro 19011
mp 8308 2754 19012
intro 19013
gen 19014
mp 280 18455 19015
intro 19016
dne 19017
intro 19018
gen 19019
gen 19020
gen 19021
gen 19022
mp 666 19002 19023
intro 19024
s 9331
* 19026 1
* 17746 17
s 19028
= 19027 19029
imp 19030 89
all 19031
imp 19032 89
imp 1923 19033
all 19034
imp 19035 89
all 19036
imp 219 481
imp 361 19038
all 19039
* 6 621
s 19041
* 19042 1
* 16410 17
s 19044
= 19043 19045
imp 19046 89
all 19047
imp 19048 89
imp 532 19049
all 19050
imp 19051 89
all 19052
imp 19053 89
imp 19040 19054
imp 473 19055
spec 551 17 2754
spec 19056 5 19057
mp 602 19058 2754
mp 609 19059 2754
+ 17751 127
= 5 19061
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
imp 18318 19066
imp 19067 89
imp 803 17418
imp 787 19069
all 19070
all 19071
imp 19072 89
imp 19068 19073
imp 19074 89
imp 19075 89
all 19076
imp 19077 89
s 18457
* 536 285
+ 19080 17
* 19079 19081
+ 285 19082
= 19083 571
imp 19084 89
all 19085
imp 19086 89
imp 19087 89
imp 569 19088
imp 19089 89
* 17772 127
s 19091
* 3954 628
+ 19093 142
* 19092 19094
+ 628 19095
= 19096 630
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
imp 627 19101
imp 19102 89
imp 637 19103
imp 620 19104
all 19105
all 19106
imp 19107 89
imp 19090 19108
imp 19109 89
s 431
* 270 142
+ 19112 5
* 19111 19113
+ 142 19114
spec 19076 19115 2754
= 25 536
imp 19117 89
all 19118
imp 19119 89
imp 136 16091
spec 190 5 2754
spec 19121 270 19122
= 143 536
imp 19124 89
all 19125
imp 19126 89
imp 11024 136
imp 9243 19128
imp 123 739
imp 1388 19130
all 19131
spec 140 5 2754
spec 19132 127 19133
spec 19129 270 19134
mp 8222 19135 2754
+ 16313 1
= 19137 536
imp 19138 89
all 19139
imp 19140 89
= 143 16313
imp 19142 89
all 19143
imp 19144 89
= 1403 3967
imp 19146 89
all 19147
imp 19148 89
+ 3967 1
= 19150 5
imp 19151 89
all 19152
imp 19153 89
imp 19154 11024
imp 19149 19155
imp 123 9251
imp 12131 19157
all 19158
spec 140 127 2754
spec 19159 15102 19160
spec 19156 270 19161
= 127 15102
spec 11046 15102 11047
= 1 16313
spec 56 127 2754
refl 15102
law 19167
subst 19165 15102 127 19166 19168
mp 19163 19164 19169
mp 19145 19162 19170
= 143 142
imp 19172 89
all 19173
imp 19174 89
= 19150 672
imp 19176 89
all 19177
imp 19178 89
imp 11024 19179
imp 9195 19180
= 328 667
imp 19182 89
all 19183
imp 19184 89
+ 12060 1
= 19186 967
imp 19187 89
all 19188
imp 19189 89
imp 123 19190
imp 19185 19191
all 19192
= 19186 163
imp 19194 89
all 19195
imp 19196 89
imp 123 19197
imp 602 19198
all 19199
all 19200
spec 172 51 2754
spec 19201 183 19202
spec 19193 127 19203
spec 19181 127 19204
spec 356 17 2754
mp 9191 19205 19206
spec 107 127 2754
mp 19175 19207 19208
mp 19141 19171 19209
mp 19127 19136 19210
mp 19120 19123 19211
mp 569 2754 19212
* 1 19113
+ 19214 142
* 19215 271
+ 19216 5
= 19115 19217
spec 19085 19215 2754
s 579
* 19220 19081
+ 285 19221
* 1 19081
+ 19223 285
* 19224 537
+ 19225 17
= 19222 19226
s 18319
* 3946 621
+ 19229 5
* 19228 19230
+ 621 19231
* 1 19230
+ 19233 621
* 19234 17746
+ 19235 5
= 19232 19236
all 19237
s 18342
* 3954 17
+ 19240 5
* 19239 19241
+ 17 19242
* 1 19241
+ 19244 17
* 19245 17772
+ 19246 5
= 19243 19247
all 19248
all 19249
spec 564 270 2754
spec 19250 142 19251
spec 19238 5 19252
spec 19227 1 19253
mp 19218 19219 19254
intro 19255
mp 19087 19213 19256
intro 19257
mp 19090 2754 19258
= 18397 19095
imp 19260 89
all 19261
imp 19262 89
* 16965 1
= 19264 5
imp 19265 89
all 19266
imp 19267 89
+ 794 5
= 19269 17002
imp 19270 89
all 19271
imp 19272 89
imp 19273 89
imp 17001 19274
imp 19275 89
imp 19268 19276
imp 17009 19277
+ 19229 127
* 19029 19279
= 184 17011
imp 19281 89
all 19282
imp 19283 89
+ 17016 17
= 827 19285
imp 19286 89
all 19287
imp 19288 89
imp 19289 89
imp 19284 19290
imp 19291 89
* 17011 1
= 19293 5
imp 19294 89
all 19295
imp 19296 89
+ 827 5
= 19298 19285
imp 19299 89
all 19300
imp 19301 89
imp 19302 89
imp 19284 19303
imp 19304 89
imp 19297 19305
imp 19292 19306
all 19307
= 184 17523
imp 19309 89
all 19310
imp 19311 89
+ 17528 17
= 1309 19313
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
imp 19312 19318
imp 19319 89
* 17523 1
= 19321 5
imp 19322 89
all 19323
imp 19324 89
+ 1309 5
= 19326 19313
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
imp 19312 19331
imp 19332 89
imp 19325 19333
imp 19320 19334
all 19335
all 19336
= 1536 571
imp 19338 89
all 19339
imp 19340 89
imp 19341 89
imp 569 19342
imp 19343 89
+ 1536 5
= 19345 571
imp 19346 89
all 19347
imp 19348 89
imp 19349 89
imp 569 19350
imp 19351 89
imp 583 19352
imp 19344 19353
all 19354
all 19355
all 19356
spec 597 621 2754
spec 19357 285 19358
spec 19337 5 19359
spec 19308 1 19360
spec 19278 19280 19361
mp 637 19362 2754
= 18397 19092
imp 19364 89
all 19365
imp 19366 89
* 893 628
s 19368
* 19369 142
s 19370
= 19264 19371
imp 19372 89
all 19373
imp 19374 89
* 19371 5
= 19264 19376
imp 19377 89
all 19378
imp 19379 89
imp 19375 19380
= 19293 17
imp 19382 89
all 19383
imp 19384 89
= 19293 69
imp 19386 89
all 19387
imp 19388 89
imp 19385 19389
all 19390
spec 381 19026 2754
spec 19391 19029 19392
spec 19381 19279 19393
* 6 628
s 19395
* 19396 1
= 19397 19371
imp 19398 89
all 19399
imp 19400 89
imp 8784 19401
spec 19402 5 2754
mp 620 19403 2754
mp 19367 19394 19404
mp 19263 19363 19405
intro 19406
intro 19407
gen 19408
gen 19409
mp 19107 19259 19410
intro 19411
mp 19110 19116 19412
intro 19413
mp 19078 2754 19414
intro 19415
gen 19416
mp 19037 19060 19417
intro 19418
dne 19419
intro 19420
intro 19421
intro 19422
gen 19423
gen 19424
gen 19425
gen 19426
mp 661 19025 19427
intro 19428
mp 569 2754 2754
intro 19430
intro 19431
mp 577 2754 19432
intro 19433
dne 19434
mp 569 2754 19435
mp 575 2754 2754
intro 19437
intro 19438
mp 577 2754 19439
intro 19440
dne 19441
= 6335 19061
imp 19443 89
all 19444
imp 19445 89
= 18319 17
imp 19447 89
all 19448
+ 628 127
+ 17777 142
= 19450 19451
imp 19452 89
all 19453
imp 19454 89
* 8 17746
+ 19456 127
= 6335 19457
spec 19453 8 2754
* 18 17772
+ 19460 142
= 5124 19461
* 5 17746
+ 19463 127
refl 621
law 19465
subst 2169 621 19464 2754 19466
* 17 17772
+ 19468 142
+ 19469 1
= 19470 19461
* 17772 5
= 1 19472
refl 18319
law 19474
subst 19473 18319 17 2754 19475
subst 1744 17 18319 19476 9580
+ 19469 19472
= 19478 1
* 1 3952
* 5 3952
+ 286 127
+ 19481 19482
+ 5 19483
+ 5736 19484
+ 19480 19485
+ 1 19486
= 1 19461
= 19461 1
+ 19481 286
+ 5 19490
+ 5736 19491
+ 19480 19492
+ 1 19493
+ 19494 127
* 5 3970
* 17 3970
+ 19497 10048
+ 17 19498
+ 1049 19499
+ 19496 19500
+ 5 19501
+ 19502 142
= 19503 1
+ 19493 127
+ 1 19505
+ 19501 142
+ 5 19507
= 19508 8
= 19507 1
+ 19492 127
+ 19480 19511
+ 19500 142
+ 19496 19513
+ 19496 1
= 19514 19515
= 19513 1
+ 19491 127
+ 5736 19518
+ 19499 142
+ 1049 19520
+ 1049 1
= 19521 19522
= 19520 1
+ 19490 127
+ 5 19525
+ 19498 142
+ 17 19527
= 19528 25
+ 19498 1
+ 10048 1
+ 19497 19531
= 19530 19532
* 127 4122
+ 19534 5
+ 19535 1
+ 19534 8
= 19536 19537
all 19538
spec 23 19481 2754
spec 19539 286 19540
spec 19533 127 19541
refl 19526
law 19543
subst 19529 19525 19483 19542 19544
+ 19499 1
+ 17 19530
= 19546 19547
+ 127 8
= 174 19549
all 19550
spec 23 5 2754
spec 19551 19490 19552
spec 19548 127 19553
subst 19524 19526 19484 19545 19554
refl 19519
law 19556
subst 19523 19518 19484 19555 19557
+ 19500 1
+ 1049 19546
= 19559 19560
+ 4189 5
+ 19562 1
+ 4189 8
= 19563 19564
all 19565
spec 23 5736 2754
spec 19566 19491 19567
spec 19561 127 19568
subst 19517 19519 19485 19558 19569
refl 19512
law 19571
subst 19516 19511 19485 19570 19572
+ 19501 1
+ 19496 19559
= 19574 19575
* 17 4122
+ 19577 5
+ 19578 1
+ 19577 8
= 19579 19580
all 19581
spec 23 19480 2754
spec 19582 19492 19583
spec 19576 127 19584
subst 19510 19512 19486 19573 19585
refl 19506
law 19587
subst 19509 19505 19486 19586 19588
+ 19502 1
+ 5 19574
= 19590 19591
spec 23 1 2754
spec 22 19493 19593
spec 19592 127 19594
subst 19504 19506 19487 19589 19595
= 19461 9372
= 19460 1
+ 51 3953
* 13 19599
+ 3970 621
+ 51 19601
* 10871 19602
= 19603 1
+ 19480 5736
+ 1 19605
+ 19606 19491
+ 19496 1049
+ 5 19608
+ 19609 19499
= 19610 1
+ 19605 19491
+ 1 19612
+ 19608 19499
+ 5 19614
= 19615 8
+ 19608 1
+ 19496 19522
= 19617 19618
spec 19582 5736 19583
spec 19619 19491 19620
refl 19613
law 19622
subst 19616 19612 19493 19621 19623
+ 19609 1
+ 5 19617
= 19625 19626
spec 22 19605 19593
spec 19627 19491 19628
subst 19611 19613 19494 19624 19629
* 1 19599
* 5 19599
+ 19631 19632
* 5 19602
* 17 19602
+ 19634 19635
= 19636 1
+ 19606 19632
+ 19609 19635
= 19639 19625
= 19635 1
* 5 51
* 5 3953
+ 19642 19643
* 17 19601
+ 7700 19645
= 19646 1
+ 5 19643
+ 17 19645
= 19649 25
+ 3970 1
* 17 19651
+ 19497 70
= 19652 19653
* 127 8
+ 163 370
= 19655 19656
all 19657
spec 74 5 2754
spec 19658 3952 19659
spec 19654 285 19660
refl 19648
law 19662
subst 19650 19643 19490 19661 19663
+ 1 19645
= 19646 19665
refl 19644
law 19667
subst 19666 19642 5 13898 19668
subst 19647 19648 19491 19664 19669
* 17 328
+ 7700 70
= 19671 19672
spec 19658 51 19659
spec 19673 3953 19674
subst 19641 19644 19491 19670 19675
refl 19638
law 19677
subst 19640 19632 19491 19676 19678
+ 1 19635
= 19636 19680
= 19634 1
* 1 3953
+ 52 19683
* 5 19601
+ 19642 19685
= 19686 1
+ 1 19683
+ 5 19685
= 19689 8
* 5 19651
+ 19496 59
= 19691 19692
spec 74 1 2754
spec 73 3952 19694
spec 19693 285 19695
refl 19688
law 19697
subst 19690 19683 19605 19696 19698
+ 1 19685
= 19686 19700
spec 53 1 2754
refl 19684
law 19703
subst 19701 52 1 19702 19704
subst 19687 19688 19606 19699 19705
* 5 328
+ 19642 59
= 19707 19708
spec 73 51 19694
spec 19709 3953 19710
subst 19682 19684 19606 19706 19711
refl 19633
law 19713
subst 19681 19631 19606 19712 19714
subst 19637 19638 19607 19679 19715
* 10871 1
+ 59 70
= 19717 19718
spec 80 1 2754
spec 79 5 19720
spec 19719 19599 19721
subst 19604 19633 19607 19716 19722
subst 19604 19607 19494 19630 19723
* 13 17746
* 10871 17772
= 19726 19717
= 17772 1
+ 3953 51
+ 19601 51
= 19730 1
+ 3952 3959
+ 3970 328
+ 51 19651
= 19733 19734
+ 4122 8
+ 4122 1
+ 5 19737
= 19736 19738
all 19739
spec 34 3952 2754
spec 19740 51 19741
spec 19735 285 19742
+ 3952 3998
+ 621 51
+ 3970 19745
= 19746 19651
spec 3964 51 3965
refl 19744
law 19749
subst 19747 3998 3959 19748 19750
+ 19601 1
+ 3970 1528
= 19752 19753
+ 4122 5
+ 19755 1
= 19756 19736
all 19757
spec 23 3952 2754
spec 19758 285 19759
spec 19754 51 19760
subst 19731 19744 19732 19751 19761
subst 19731 19732 19599 19743 19762
s 3953
= 1 19730
+ 3953 0
s 19766
+ 19601 0
s 19768
= 19769 208
add0 3953
law 19771
refl 19767
law 19773
subst 19770 19766 3953 19772 19774
addS 3953 0
law 19776
subst 19731 19767 19764 19775 19777
refl 19729
law 19779
subst 19765 19729 19764 19778 19780
= 17772 208
refl 17746
law 19783
subst 19782 3946 3953 4021 19784
subst 19728 19764 19729 19781 19785
subst 19728 19729 19599 19763 19786
refl 19725
law 19788
subst 19727 17746 19599 19787 19789
= 19460 17777
refl 19456
law 19792
subst 19791 8 13 10897 19793
subst 19598 19725 19600 19790 19794
subst 19598 19600 19494 19724 19795
refl 19457
law 19797
subst 19597 19456 19494 19796 19798
subst 19489 19495 19487 19596 19799
subst 19488 19457 19487 19800 19798
+ 19484 19606
+ 10048 142
+ 19497 19803
+ 17 19804
+ 19805 19609
= 19806 1
+ 5736 19483
+ 19480 19808
+ 1 19809
+ 5 19810
+ 1049 19804
+ 19496 19812
+ 5 19813
+ 17 19814
= 19815 1
+ 5 19809
+ 1 19817
+ 17 19813
+ 5 19819
= 19820 8
= 19819 1
+ 5 19808
+ 19480 19823
+ 17 19812
+ 19496 19825
= 19826 19515
+ 17 19522
+ 1049 25
= 19828 19829
+ 5 128
= 19549 19831
all 19832
spec 34 5 2754
spec 19833 5736 19834
spec 19830 19483 19835
refl 19824
law 19837
subst 19827 19823 19485 19836 19838
+ 17 19515
+ 19496 25
= 19840 19841
spec 19833 19480 19834
spec 19842 19808 19843
subst 19822 19824 19486 19839 19844
refl 19818
law 19846
subst 19821 19817 19486 19845 19847
spec 19833 1 19834
spec 32 19809 19849
subst 19816 19818 19487 19848 19850
+ 19483 19606
+ 5 19852
+ 19804 19609
+ 17 19854
= 19855 25
= 19854 1
+ 5736 19482
+ 19480 19858
+ 1 19859
+ 19481 19860
+ 1049 19803
+ 19496 19862
+ 5 19863
+ 19497 19864
= 19865 1
+ 19481 19859
+ 1 19867
+ 19497 19863
+ 5 19869
= 19870 8
= 19869 1
+ 19481 19858
+ 19480 19873
+ 19497 19862
+ 19496 19875
= 19876 19515
+ 19497 19522
+ 19497 1
+ 1049 19879
= 19878 19880
+ 19534 1
+ 5 19882
= 19537 19883
all 19884
spec 34 19481 2754
spec 19885 5736 19886
spec 19881 19482 19887
refl 19874
law 19889
subst 19877 19873 19808 19888 19890
+ 19497 19515
+ 19496 19879
= 19892 19893
spec 19885 19480 19886
spec 19894 19858 19895
subst 19872 19874 19809 19891 19896
refl 19868
law 19898
subst 19871 19867 19809 19897 19899
+ 19497 8
+ 5 19879
= 19901 19902
spec 19885 1 19886
spec 19903 19859 19904
subst 19866 19868 19810 19900 19905
+ 19482 19606
+ 19481 19907
+ 19803 19609
+ 19497 19909
= 19910 19879
= 19909 1
+ 5736 127
+ 19480 19913
+ 1 19914
+ 286 19915
+ 1049 142
+ 19496 19917
+ 5 19918
+ 10048 19919
= 19920 1
+ 286 19914
+ 1 19922
+ 10048 19918
+ 5 19924
= 19925 8
= 19924 1
+ 286 19913
+ 19480 19928
+ 10048 19917
+ 19496 19930
= 19931 19515
+ 10048 19522
+ 1049 19531
= 19933 19934
+ 5594 8
+ 5594 1
+ 5 19937
= 19936 19938
all 19939
spec 34 286 2754
spec 19940 5736 19941
spec 19935 127 19942
refl 19929
law 19944
subst 19932 19928 19858 19943 19945
+ 10048 19515
+ 19496 19531
= 19947 19948
spec 19940 19480 19941
spec 19949 19913 19950
subst 19927 19929 19859 19946 19951
refl 19923
law 19953
subst 19926 19922 19859 19952 19954
+ 10048 8
+ 5 19531
= 19956 19957
spec 19940 1 19941
spec 19958 19914 19959
subst 19921 19923 19860 19955 19960
+ 127 19606
+ 286 19962
+ 142 19609
+ 10048 19964
= 19965 19531
= 19964 1
+ 127 19605
+ 1 19968
+ 142 19608
+ 5 19970
= 19971 8
= 19970 1
+ 127 5736
+ 19480 19974
+ 142 1049
+ 19496 19976
= 19977 19515
spec 10056 5736 10057
refl 19975
law 19980
subst 19978 19974 19913 19979 19981
+ 142 19515
+ 19496 143
= 19983 19984
+ 285 8
+ 5 1403
= 19986 19987
all 19988
spec 34 127 2754
spec 19989 19480 19990
spec 19985 5736 19991
subst 19973 19975 19914 19982 19992
refl 19969
law 19994
subst 19972 19968 19914 19993 19995
spec 19989 1 19990
spec 14163 19605 19997
subst 19967 19969 19915 19996 19998
refl 19963
law 20000
subst 19966 19962 19915 19999 20001
+ 19803 1
+ 10048 143
= 20003 20004
+ 5594 5
+ 20006 1
= 20007 19936
all 20008
spec 23 286 2754
spec 20009 127 20010
spec 20005 19606 20011
subst 19912 19963 19916 20002 20012
subst 19912 19916 19860 19961 20013
refl 19908
law 20015
subst 19911 19907 19860 20014 20016
+ 19804 1
+ 19497 20003
= 20018 20019
spec 19539 19482 19540
spec 20020 19606 20021
subst 19857 19908 19861 20017 20022
subst 19857 19861 19810 19906 20023
refl 19853
law 20025
subst 19856 19852 19810 20024 20026
+ 19805 1
+ 17 20018
= 20028 20029
spec 19551 19483 19552
spec 20030 19606 20031
subst 19807 19853 19811 20027 20032
subst 19807 19811 19487 19851 20033
+ 19484 18319
+ 19805 19472
= 20036 20028
= 19472 1
* 19599 1
* 19602 5
= 20040 1
* 3953 1
+ 55 20042
* 19601 5
+ 251 20044
= 20045 1
+ 1 20042
+ 5 20044
= 20048 8
= 20044 1
+ 13424 1342
* 3970 5
+ 20052 8004
= 20053 1
+ 19480 1342
+ 19496 8004
= 20056 19515
= 1579 3991
spec 66 285 2754
spec 20058 1 20059
refl 20055
law 20061
subst 20057 1342 5736 20060 20062
= 20053 11195
= 20052 1
* 142 5736
* 285 1049
= 20067 1
* 5713 285
* 286 1
* 5 1342
= 20070 20071
spec 85 142 7169
spec 20072 285 20073
* 1006 285
* 1829 621
= 20076 3991
spec 13394 1 13395
refl 20075
law 20079
subst 20077 1006 5713 20078 20080
= 1 20076
spec 15223 1 15224
spec 7227 285 20083
subst 20082 20075 20066 20084 20080
subst 20068 20075 20069 20081 20085
subst 20068 20069 19480 20074 20086
* 285 8004
= 20088 1342
refl 13425
law 20090
subst 20089 1342 5736 20060 20091
* 3970 1
* 285 1579
= 20093 20094
spec 15223 285 15224
spec 20095 1 20096
subst 20065 13425 20066 20092 20097
subst 20065 20066 19480 20087 20098
refl 20051
law 20100
subst 20064 13424 19480 20099 20101
subst 20054 20055 19605 20063 20102
* 19601 1
+ 20093 1579
= 20104 20105
* 19755 1
* 4122 1
+ 20108 59
= 20107 20109
all 20110
spec 80 3952 2754
spec 20111 285 20112
spec 20106 1 20113
subst 20050 20051 19605 20103 20114
refl 20047
law 20116
subst 20049 20042 19605 20115 20117
+ 1 20044
= 20045 20119
refl 20043
law 20121
subst 20120 55 1 15493 20122
subst 20046 20047 19606 20118 20123
* 19602 1
+ 55 20104
= 20125 20126
spec 3985 3953 3986
spec 20127 1 20128
subst 20041 20043 19606 20124 20129
= 19472 64
subst 20131 17746 19599 19787 19475
subst 20038 20039 19606 20130 20132
refl 20035
law 20134
subst 20037 18319 19606 20133 20135
+ 1 19472
= 19478 20137
= 19469 1
= 19469 9372
= 19468 1
= 19468 70
refl 19463
law 20143
subst 20142 17746 19599 19787 20144
subst 20141 19632 19491 19676 20145
refl 19464
law 20147
subst 20140 19463 19491 20146 20148
subst 20139 19518 19484 19555 20149
+ 19464 18319
refl 20151
law 20152
subst 20138 19464 19484 20150 20153
subst 19479 20035 19802 20136 20154
subst 19479 19802 19487 20034 20155
subst 19479 19487 19457 19801 20156
subst 19471 18319 17 19477 20157
subst 19462 19464 621 19467 20158
mp 19458 19459 20159
intro 20160
mp 19455 2754 20161
intro 20162
gen 20163
mp 19449 2754 20164
intro 20165
dne 20166
mp 19446 2754 20167
intro 20168
gen 20169
mp 574 19442 20170
intro 20171
dne 20172
mp 588 19436 20173
intro 20174
intro 20175
intro 20176
gen 20177
gen 20178
gen 20179
gen 20180
gen 20181
mp 598 19429 20182
intro 20183
* 770 1956
+ 127 20185
= 20186 1
* 127 127
* 17 20188
* 1 20189
+ 17 2083
+ 5 20191
+ 20190 20192
+ 7158 20193
+ 7149 20194
+ 64 20195
* 5 1956
+ 20197 127
* 20198 322
+ 20199 17
= 1 20200
= 20200 1
+ 20190 20191
+ 7158 20203
+ 7149 20204
+ 64 20205
+ 20206 5
* 5 2078
* 142 142
* 127 20209
* 5 20210
+ 127 7160
+ 20211 20212
+ 7161 20213
+ 20208 20214
+ 7165 20215
+ 20216 17
= 20217 1
+ 20205 5
+ 64 20219
+ 20215 17
+ 7165 20221
+ 7165 1
= 20222 20223
= 20221 1
+ 20204 5
+ 7149 20226
+ 20214 17
+ 20208 20228
+ 20208 1
= 20229 20230
= 20228 1
+ 20203 5
+ 7158 20233
+ 20213 17
+ 7161 20235
+ 7161 1
= 20236 20237
= 20235 1
+ 20191 5
+ 20190 20240
+ 20212 17
+ 20211 20242
+ 20211 1
= 20243 20244
= 20242 1
+ 5 2083
+ 17 20247
+ 127 25
+ 17 128
= 20249 20250
spec 14164 5 14165
spec 20251 2083 20252
+ 2083 5
+ 17 20254
+ 7160 17
+ 127 20256
= 20257 128
+ 7160 1
+ 1 7160
= 20259 20260
spec 15 2083 2754
spec 20261 5 20262
refl 20255
law 20264
subst 20258 20254 20247 20263 20265
+ 20212 1
+ 127 20259
= 20267 20268
spec 14178 2083 14179
spec 20269 5 20270
subst 20246 20255 20248 20266 20271
subst 20246 20248 20192 20253 20272
refl 20241
law 20274
subst 20245 20240 20192 20273 20275
+ 20213 1
+ 20211 20267
= 20277 20278
* 285 285
* 142 20280
* 17 20281
+ 20282 5
+ 20283 1
+ 20282 8
= 20284 20285
all 20286
spec 23 20190 2754
spec 20287 20191 20288
spec 20279 5 20289
subst 20239 20241 20193 20276 20290
refl 20234
law 20292
subst 20238 20233 20193 20291 20293
+ 20214 1
+ 7161 20277
= 20295 20296
* 17 3952
+ 20298 5
+ 20299 1
+ 20298 8
= 20300 20301
all 20302
spec 23 7158 2754
spec 20303 20203 20304
spec 20297 5 20305
subst 20232 20234 20194 20294 20306
refl 20227
law 20308
subst 20231 20226 20194 20307 20309
+ 20215 1
+ 20208 20295
= 20311 20312
* 17 901
+ 20314 5
+ 20315 1
+ 20314 8
= 20316 20317
all 20318
spec 23 7149 2754
spec 20319 20204 20320
spec 20313 5 20321
subst 20225 20227 20195 20310 20322
refl 20220
law 20324
subst 20224 20219 20195 20323 20325
+ 20216 1
+ 7165 20311
= 20327 20328
+ 20254 1
+ 2083 8
= 20330 20331
all 20332
spec 23 64 2754
spec 20333 20205 20334
spec 20329 5 20335
subst 20218 20220 20196 20326 20336
= 20200 42
= 20199 1
+ 7158 17
+ 64 20340
* 20341 14131
+ 7161 127
+ 7165 20343
* 20344 3957
= 20345 1
+ 64 7149
+ 20347 20204
+ 7165 20208
+ 20349 1
+ 7165 20230
= 20350 20351
spec 20333 7149 20334
spec 20352 20204 20353
* 64 14131
* 20340 14131
+ 20355 20356
* 7165 3957
* 20343 3957
+ 20358 20359
= 20360 1
+ 20347 20356
+ 20349 20359
= 20363 20350
= 20359 1
+ 7158 20190
+ 20366 20191
+ 7161 20211
+ 20368 1
+ 7161 20244
= 20369 20370
spec 20303 20190 20304
spec 20371 20191 20372
* 7158 14131
* 17 14131
+ 20374 20375
* 7161 3957
* 127 3957
+ 20377 20378
= 20379 1
+ 20366 20375
+ 20368 20378
= 20382 20369
= 20378 1
+ 7700 2083
* 127 51
+ 20386 7160
= 20387 20260
refl 20385
law 20389
subst 20388 7700 17 7701 20390
* 127 328
+ 20386 370
= 20392 20393
* 142 8
+ 1861 1006
= 20395 20396
all 20397
spec 74 17 2754
spec 20398 51 20399
spec 20394 127 20400
subst 20384 20385 20191 20391 20401
refl 20381
law 20403
subst 20383 20375 20191 20402 20404
+ 1 20378
= 20379 20406
= 20377 1
* 7158 51
* 7158 127
+ 20409 20410
* 7161 51
* 7161 142
+ 20412 20413
= 20414 1
+ 7158 20410
+ 7161 20413
= 20417 20237
= 20413 1
* 2083 127
* 1 20420
* 7160 142
* 5 20422
= 20423 59
spec 8173 127 8174
refl 20421
law 20426
subst 20424 20420 20189 20425 20427
* 7161 1
* 5 8171
= 20429 20430
spec 85 2083 7169
spec 20431 127 20432
subst 20419 20421 20190 20428 20433
refl 20416
law 20435
subst 20418 20410 20190 20434 20436
+ 1 20413
= 20414 20438
spec 53 7158 2754
refl 20411
law 20441
subst 20439 20409 7158 20440 20442
subst 20415 20416 20366 20437 20443
* 7161 328
+ 20412 20429
= 20445 20446
* 20298 8
* 20298 5
* 20298 1
+ 20449 20450
= 20448 20451
all 20452
spec 74 7158 2754
spec 20453 51 20454
spec 20447 127 20455
subst 20408 20411 20366 20444 20456
refl 20376
law 20458
subst 20407 20374 20366 20457 20459
subst 20380 20381 20367 20405 20460
* 20343 1
+ 20429 370
= 20462 20463
* 20299 1
+ 20450 59
= 20465 20466
all 20467
spec 80 7158 2754
spec 20468 17 20469
spec 20464 14131 20470
subst 20365 20376 20367 20461 20471
subst 20365 20367 20204 20373 20472
refl 20362
law 20474
subst 20364 20356 20204 20473 20475
+ 1 20359
= 20360 20477
= 20358 1
* 64 51
* 64 127
+ 20480 20481
* 7165 51
* 7165 142
+ 20483 20484
= 20485 1
+ 64 20481
+ 7165 20484
= 20488 20223
spec 7168 127 7170
refl 20487
law 20491
subst 20489 20481 7149 20490 20492
+ 1 20484
= 20485 20494
spec 53 64 2754
refl 20482
law 20497
subst 20495 20480 64 20496 20498
subst 20486 20487 20347 20493 20499
* 7165 328
+ 20483 7166
= 20501 20502
* 2083 8
* 2083 5
+ 20505 8139
= 20504 20506
all 20507
spec 74 64 2754
spec 20508 51 20509
spec 20503 127 20510
subst 20479 20482 20347 20500 20511
refl 20357
law 20513
subst 20478 20355 20347 20512 20514
subst 20361 20362 20348 20476 20515
* 20344 1
+ 7166 20462
= 20517 20518
* 20254 1
+ 8139 59
= 20520 20521
all 20522
spec 80 64 2754
spec 20523 20340 20524
spec 20519 14131 20525
subst 20346 20357 20348 20516 20526
subst 20346 20348 20206 20354 20527
* 20341 412
* 20344 322
= 20530 20517
= 322 1
spec 10056 51 10057
= 1 3994
= 3994 1
= 4002 208
refl 5134
law 20537
subst 20536 5133 127 8732 20538
addS 127 0
law 20540
subst 20535 5134 412 20539 20541
refl 5128
law 20543
subst 20534 5128 412 20542 20544
subst 20532 5128 14131 20533 20545
refl 20529
law 20547
subst 20531 412 14131 20546 20548
* 1 322
= 20199 20550
= 20198 1
+ 64 7158
+ 20553 17
+ 7165 7161
+ 20555 1
+ 7165 20237
= 20556 20557
spec 20333 7158 20334
spec 20558 17 20559
= 20198 5124
= 20197 1
* 1 20247
* 5 25
+ 7165 59
= 20564 20565
spec 73 5 19694
spec 20566 2083 20567
= 20197 59
= 1956 1
= 1956 42
refl 554
law 20572
subst 20571 462 2083 7203 20573
subst 20570 20254 20247 20263 20574
refl 557
law 20576
subst 20569 554 20247 20575 20577
subst 20562 20563 20553 20568 20578
refl 558
law 20580
subst 20561 557 20553 20579 20581
subst 20552 20554 20341 20560 20582
refl 559
law 20584
subst 20551 558 20341 20583 20585
subst 20339 20529 20342 20549 20586
subst 20339 20342 20206 20528 20587
refl 560
law 20589
subst 20338 559 20206 20588 20590
subst 20202 20207 20196 20337 20591
subst 20201 560 20196 20592 20590
+ 20190 20247
+ 7158 20594
+ 7149 20595
+ 64 20596
+ 17 20597
+ 17 7160
+ 20211 20599
+ 7161 20600
+ 20208 20601
+ 7165 20602
+ 127 20603
= 20604 1
+ 17 20596
+ 64 20606
+ 127 20602
+ 7165 20608
= 20609 20223
= 20608 1
+ 17 20595
+ 7149 20612
+ 127 20601
+ 20208 20614
= 20615 20230
= 20614 1
+ 17 20594
+ 7158 20618
+ 127 20600
+ 7161 20620
= 20621 20237
= 20620 1
+ 20190 20248
+ 127 20599
+ 20211 20625
= 20626 20244
refl 20624
law 20628
subst 20627 20248 20192 20253 20629
+ 127 20244
+ 20211 128
= 20631 20632
spec 14164 20190 14165
spec 20633 20247 20634
subst 20623 20624 20193 20630 20635
refl 20619
law 20637
subst 20622 20618 20193 20636 20638
+ 127 20237
+ 7161 128
= 20640 20641
spec 14164 7158 14165
spec 20642 20594 20643
subst 20617 20619 20194 20639 20644
refl 20613
law 20646
subst 20616 20612 20194 20645 20647
+ 127 20230
+ 20208 128
= 20649 20650
spec 14164 7149 14165
spec 20651 20595 20652
subst 20611 20613 20195 20648 20653
refl 20607
law 20655
subst 20610 20606 20195 20654 20656
+ 127 20223
+ 7165 128
= 20658 20659
spec 14164 64 14165
spec 20660 20596 20661
subst 20605 20607 20196 20657 20662
= 20186 128
= 20185 1
+ 1 1150
+ 51 20666
* 20667 20247
+ 5 7208
+ 51 20669
* 20670 20599
= 20671 1
+ 7149 20366
+ 64 20673
+ 20247 20674
+ 20208 20368
+ 7165 20676
+ 20599 20677
= 20678 1
+ 20190 2083
+ 7158 20680
+ 7149 20681
+ 64 20682
+ 5 20683
+ 20211 7160
+ 7161 20685
+ 20208 20686
+ 7165 20687
+ 17 20688
= 20689 1
+ 5 20682
+ 64 20691
+ 17 20687
+ 7165 20693
= 20694 20223
= 20693 1
+ 5 20681
+ 7149 20697
+ 17 20686
+ 20208 20699
= 20700 20230
= 20699 1
+ 5 20680
+ 7158 20703
+ 17 20685
+ 7161 20705
= 20706 20237
+ 17 20244
+ 20211 25
= 20708 20709
spec 19833 20190 19834
spec 20710 2083 20711
refl 20704
law 20713
subst 20707 20703 20594 20712 20714
+ 17 20237
+ 7161 25
= 20716 20717
spec 19833 7158 19834
spec 20718 20680 20719
subst 20702 20704 20595 20715 20720
refl 20698
law 20722
subst 20701 20697 20595 20721 20723
+ 17 20230
+ 20208 25
= 20725 20726
spec 19833 7149 19834
spec 20727 20681 20728
subst 20696 20698 20596 20724 20729
refl 20692
law 20731
subst 20695 20691 20596 20730 20732
+ 17 20223
+ 7165 25
= 20734 20735
spec 19833 64 19834
spec 20736 20682 20737
subst 20690 20692 20597 20733 20738
+ 2083 20674
+ 5 20740
+ 7160 20677
+ 17 20742
= 20743 25
= 20742 1
+ 2083 20673
+ 64 20746
+ 7160 20676
+ 7165 20748
= 20749 20223
= 20748 1
+ 2083 20366
+ 7149 20752
+ 7160 20368
+ 20208 20754
= 20755 20230
= 20754 1
+ 2083 20190
+ 7158 20758
+ 7160 20211
+ 7161 20760
= 20761 20237
spec 20261 20190 20262
refl 20759
law 20764
subst 20762 20758 20680 20763 20765
+ 7160 20237
+ 7161 20259
= 20767 20768
+ 3952 8
+ 3952 1
+ 5 20771
= 20770 20772
all 20773
spec 34 2083 2754
spec 20774 7158 20775
spec 20769 20190 20776
subst 20757 20759 20681 20766 20777
refl 20753
law 20779
subst 20756 20752 20681 20778 20780
+ 7160 20230
+ 20208 20259
= 20782 20783
spec 20774 7149 20775
spec 20784 20366 20785
subst 20751 20753 20682 20781 20786
refl 20747
law 20788
subst 20750 20746 20682 20787 20789
+ 7160 20223
+ 7165 20259
= 20791 20792
spec 20774 64 20775
spec 20793 20673 20794
subst 20745 20747 20683 20790 20795
refl 20741
law 20797
subst 20744 20740 20683 20796 20798
+ 20599 1
+ 17 20259
= 20800 20801
spec 19551 2083 19552
spec 20802 20674 20803
subst 20679 20741 20684 20799 20804
subst 20679 20684 20597 20739 20805
* 51 20247
* 20666 20247
+ 20807 20808
* 51 20599
* 20669 20599
+ 20810 20811
= 20812 1
+ 20247 20808
+ 20599 20811
= 20815 20800
= 20811 1
+ 7149 20190
+ 20553 20818
+ 20208 20211
+ 20555 20820
= 20821 1
+ 7158 20818
+ 64 20823
+ 7161 20820
+ 7165 20825
= 20826 20223
+ 7161 20230
+ 20208 20237
= 20828 20829
+ 20298 1
+ 5 20831
= 20301 20832
all 20833
spec 34 7158 2754
spec 20834 7149 20835
spec 20830 20190 20836
refl 20824
law 20838
subst 20827 20823 20673 20837 20839
spec 20558 20818 20559
subst 20822 20824 20674 20840 20841
* 1150 20247
+ 20563 20843
* 5 20599
* 7208 20599
+ 20845 20846
= 20847 1
+ 20553 20843
+ 20555 20846
= 20850 20556
= 20846 1
* 1150 5
* 1150 2083
+ 20853 20854
* 7208 17
* 7208 7160
+ 20856 20857
= 20858 1
+ 7149 20854
+ 20208 20857
= 20861 20230
= 20857 1
* 127 2083
* 1 20864
* 142 7160
* 5 20866
= 20867 59
= 20866 1
* 462 127
* 1955 142
= 20871 5713
refl 20870
law 20873
subst 20872 462 2083 7203 20874
= 1 20871
* 142 370
= 8120 20877
spec 7228 17 7229
spec 20878 127 20879
subst 20876 20870 20864 20880 20874
subst 20869 20870 20420 20875 20881
subst 20869 20420 20189 20425 20882
refl 20865
law 20884
subst 20868 20864 20189 20883 20885
spec 7211 2083 7212
subst 20863 20865 20190 20886 20887
refl 20860
law 20889
subst 20862 20854 20190 20888 20890
+ 1 20857
= 20858 20892
= 20856 1
* 5 161
= 20895 59
refl 6116
law 20897
subst 20896 163 2487 13406 20898
spec 7211 5 7212
subst 20894 6116 7149 20899 20900
refl 20855
law 20902
subst 20893 20853 7149 20901 20903
subst 20859 20860 20818 20891 20904
* 7208 25
+ 20856 7209
= 20906 20907
* 2073 8
* 2073 5
* 2073 1
+ 20910 20911
= 20909 20912
all 20913
spec 74 1150 2754
spec 20914 5 20915
spec 20908 2083 20916
subst 20852 20855 20818 20905 20917
refl 20849
law 20919
subst 20851 20843 20818 20918 20920
+ 1 20846
= 20847 20922
refl 20844
law 20924
subst 20923 20563 20553 20568 20925
subst 20848 20849 20819 20921 20926
* 20669 1
+ 59 7209
= 20928 20929
spec 79 1150 19720
spec 20930 20247 20931
subst 20817 20844 20819 20927 20932
subst 20817 20819 20674 20842 20933
refl 20814
law 20935
subst 20816 20808 20674 20934 20936
+ 1 20811
= 20812 20938
= 20810 1
* 51 2083
+ 251 20941
* 51 7160
+ 12060 20943
= 20944 1
+ 5 20941
+ 17 20943
= 20947 25
spec 56 2083 2754
refl 20946
law 20950
subst 20948 20941 2083 20949 20951
+ 1 20943
= 20944 20953
spec 56 5 2754
refl 20942
law 20956
subst 20954 251 5 20955 20957
subst 20945 20946 20247 20952 20958
* 51 25
+ 12060 55
= 20960 20961
* 51 8
+ 251 55
= 20963 20964
all 20965
spec 74 51 2754
spec 20966 5 20967
spec 20962 2083 20968
subst 20940 20942 20247 20959 20969
refl 20809
law 20971
subst 20939 20807 20247 20970 20972
subst 20813 20814 20675 20937 20973
* 20670 1
+ 55 20928
= 20975 20976
spec 3985 20666 3986
spec 20977 20247 20978
subst 20672 20809 20675 20974 20979
subst 20672 20675 20597 20806 20980
* 20667 554
* 20670 1956
= 20983 20975
refl 20982
law 20985
subst 20984 554 20247 20575 20986
* 1 1956
= 20185 20988
= 770 1
+ 20666 51
+ 20669 51
= 20992 1
+ 51 1150
+ 1 20994
+ 5 328
+ 51 8
= 20996 20997
spec 34 1 2754
spec 33 51 20999
spec 20998 1150 21000
+ 1150 51
+ 1 21002
+ 7208 51
+ 5 21004
= 21005 8
+ 7208 1
+ 1 7208
= 21007 21008
spec 15 1150 2754
spec 21009 51 21010
refl 21003
law 21012
subst 21006 21002 20994 21011 21013
+ 20669 1
+ 5 21007
= 21015 21016
spec 22 1150 19593
spec 21017 51 21018
subst 20993 21003 20995 21014 21019
subst 20993 20995 20667 21001 21020
s 20666
= 1 20992
+ 20666 0
s 21024
+ 20669 0
s 21026
= 21027 208
add0 20666
law 21029
refl 21025
law 21031
subst 21028 21024 20666 21030 21032
addS 20666 0
law 21034
subst 20993 21025 21022 21033 21035
refl 20991
law 21037
subst 21023 20991 21022 21036 21038
= 770 208
= 672 1
* 14131 1
* 3957 5
= 21043 1
+ 55 370
+ 251 1861
= 21046 1
+ 1 370
+ 5 1861
= 21049 8
refl 21048
law 21051
subst 21050 370 1150 7217 21052
+ 1 1861
= 21046 21054
refl 21045
law 21056
subst 21055 55 1 15493 21057
subst 21047 21048 20666 21053 21058
* 3957 1
+ 55 1006
= 21060 21061
spec 3985 127 3986
spec 21062 1 21063
subst 21044 21045 20666 21059 21064
= 672 64
refl 417
law 21067
subst 21066 412 14131 20546 21068
subst 21041 21042 20666 21065 21069
refl 553
law 21071
subst 21040 417 20666 21070 21072
subst 20990 21022 20991 21039 21073
subst 20990 20991 20667 21021 21074
refl 555
law 21076
subst 20989 553 20667 21075 21077
subst 20665 20982 20668 20987 21078
subst 20665 20668 20597 20981 21079
refl 556
law 21081
subst 20664 555 20597 21080 21082
subst 20187 20598 20196 20663 21083
subst 20187 20196 560 20593 21084
gen 21085
gen 21086
gen 21087
gen 21088
mp 565 20184 21089
intro 21090
imp 532 19033
all 21092
imp 21093 89
all 21094
imp 21095 89
imp 219 21096
all 21097
spec 21097 1 2754
mp 107 21099 15677
intro 21100
imp 416 19033
all 21102
imp 21103 89
all 21104
imp 21105 89
imp 349 21106
imp 21097 21107
all 21108
imp 15416 543
all 21110
imp 21111 89
all 21112
imp 21113 89
imp 112 21114
ind 21097
s 9265
* 21117 1
* 271 0
s 21119
= 21118 21120
imp 21121 89
all 21122
imp 21123 89
imp 15416 21124
all 21125
spec 21112 0 2754
mp 21126 21127 15431
intro 21128
intro 21129
mp 21115 21116 21130
spec 18278 5 18279
mp 117 21132 18281
mp 349 21133 2754
mp 219 2754 21134
* 17772 17
s 21136
= 19043 21137
imp 21138 89
all 21139
imp 21140 89
imp 8321 21141
all 21142
imp 21143 89
all 21144
imp 21145 89
* 493 5
= 21147 19228
imp 21148 89
all 21149
imp 21150 89
imp 21151 89
all 21152
* 623 5
= 21154 19239
imp 21155 89
all 21156
imp 21157 89
imp 21158 89
all 21159
imp 21160 89
imp 1923 21161
imp 19175 21162
imp 17771 21163
imp 8391 21164
imp 9255 2799
imp 361 21166
all 21167
* 789 5
s 19264
= 21169 21170
imp 21171 89
all 21172
imp 21173 89
imp 21174 89
all 21175
imp 21176 89
imp 349 21177
imp 8308 21178
imp 21168 21179
imp 8420 21180
all 21181
imp 477 2168
imp 361 21183
all 21184
* 822 5
* 17085 1
s 21187
= 21186 21188
imp 21189 89
all 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
imp 349 21195
imp 488 21196
imp 21185 21197
imp 4806 21198
all 21199
all 21200
spec 509 127 2754
spec 21201 17 21202
spec 21182 17 21203
spec 21165 5 21204
mp 473 21205 2754
mp 484 21206 2754
spec 107 17 2754
mp 8206 21207 21208
mp 844 21209 2754
* 19369 17
s 21211
= 19397 21212
imp 21213 89
all 21214
imp 21215 89
imp 11450 21216
all 21217
imp 21218 89
all 21219
imp 21220 89
= 7 893
imp 21222 89
all 21223
imp 21224 89
* 18029 1
* 18060 17
s 21227
= 21226 21228
imp 21229 89
all 21230
imp 21231 89
imp 21225 21232
all 21233
imp 21234 89
all 21235
imp 21236 89
* 142 21212
+ 21238 17
* 19369 21239
s 21240
= 19397 21241
imp 21242 89
all 21243
imp 21244 89
imp 11450 21245
all 21246
* 17 19228
+ 21248 1
spec 21235 21249 2754
* 822 1
= 21251 5
imp 21252 89
all 21253
imp 21254 89
s 19472
* 19092 21256
* 127 21256
+ 21258 5
* 17772 21259
s 21260
= 1 21241
* 19369 1
s 21263
* 142 21264
+ 21265 1
* 19369 21266
s 21267
* 19371 21264
= 21268 21269
* 18060 1
s 21271
* 5 21272
+ 21273 1
* 18060 21274
s 21275
* 18060 5
s 21277
* 21278 21272
= 21276 21279
all 21280
spec 520 17772 2754
spec 21281 127 21282
spec 21270 5 21283
refl 21261
law 21285
subst 21262 21261 21257 21284 21286
imp 5030 89
* 19371 21212
= 19397 21289
imp 21290 89
all 21291
imp 21292 89
* 18060 285
s 21294
= 21251 21295
imp 21296 89
all 21297
imp 21298 89
* 21295 5
= 21251 21300
imp 21301 89
all 21302
imp 21303 89
imp 21299 21304
= 19321 17
imp 21306 89
all 21307
imp 21308 89
= 19321 69
imp 21310 89
all 21311
imp 21312 89
imp 21309 21313
all 21314
* 208 621
s 21316
spec 381 21317 2754
spec 21315 19092 21318
spec 21305 21256 21319
= 21226 21295
imp 21321 89
all 21322
imp 21323 89
imp 8784 21324
spec 21325 1 2754
spec 225 1 2754
spec 224 142 21327
spec 246 142 8322
mp 11450 21329 2754
mp 12098 21328 21330
mp 21288 21331 2754
mp 1964 21326 21332
mp 19401 21320 21333
mp 21293 2754 21334
intro 21335
* 18060 127
s 21337
* 21295 21338
= 21226 21339
imp 21340 89
all 21341
imp 21342 89
subst 2663 1 142 2754 5706
* 893 794
s 21345
* 21346 1
= 21347 5
imp 21348 89
all 21349
imp 21350 89
* 21256 19092
= 1 21289
* 19371 1
* 1 19371
= 21354 21355
spec 66 19092 2754
spec 21356 21256 21357
refl 21257
law 21359
subst 21353 21257 21352 21358 21360
* 17055 1
= 21362 21212
imp 21363 89
all 21364
imp 21365 89
= 21347 21338
imp 21367 89
all 21368
imp 21369 89
* 21338 5
= 21347 21371
imp 21372 89
all 21373
imp 21374 89
imp 21370 21375
* 1355 827
s 21377
* 21378 1
= 21379 17
imp 21380 89
all 21381
imp 21382 89
= 21379 69
imp 21384 89
all 21385
imp 21386 89
imp 21383 21387
all 21388
spec 381 17026 2754
spec 21389 21256 21390
spec 21376 19092 21391
* 17026 17
= 21393 21256
spec 21364 17 2754
mp 21394 21395 2754
intro 21396
mp 21366 21392 21397
subst 21351 21352 21257 21361 21398
subst 21343 142 1 21344 21399
mp 21293 2754 21400
intro 21401
mp 21288 21336 21402
intro 21403
dne 21404
subst 21255 21257 21261 21287 21405
intro 21406
gen 21407
mp 21247 21250 21408
intro 21409
mp 21237 2754 21410
intro 21411
gen 21412
mp 21150 2754 21413
intro 21414
dne 21415
mp 21221 2754 21416
intro 21417
gen 21418
mp 21153 21210 21419
intro 21420
dne 21421
mp 21146 2754 21422
intro 21423
gen 21424
mp 21095 21135 21425
intro 21426
dne 21427
intro 21428
intro 21429
gen 21430
mp 21109 21131 21431
mp 21098 21101 21432
intro 21433
intro 21434
gen 21435
gen 21436
mp 552 21091 21437
intro 21438
s 163
* 17 21440
+ 21441 5
* 127 21442
s 21443
= 21444 1
* 17 17
* 5 21446
* 1 21447
+ 1438 7165
+ 21448 21449
+ 51 21450
s 462
* 21452 21440
= 1 21453
= 21453 1
+ 51 7165
+ 51 1438
* 21456 21457
+ 51 2083
+ 51 2487
* 21459 21460
= 21461 1
+ 21448 7165
+ 21457 21463
* 5 20189
+ 21465 2083
+ 21460 21466
= 21467 1
+ 1438 21463
+ 51 21469
+ 2487 21466
+ 51 21471
= 21472 328
+ 21465 1
+ 2487 21474
+ 2487 1
+ 21465 21476
= 21475 21477
+ 2078 8
+ 2078 1
+ 5 21480
= 21479 21481
all 21482
spec 34 1438 2754
spec 21483 21448 21484
spec 21478 7165 21485
refl 21470
law 21487
subst 21473 21469 21450 21486 21488
+ 21460 1
+ 51 21476
= 21490 21491
+ 3981 1
= 21493 20997
all 21494
spec 23 51 2754
spec 21495 1438 21496
spec 21492 21463 21497
subst 21468 21470 21451 21489 21498
* 51 21457
* 7165 21457
+ 21500 21501
* 51 21460
* 2083 21460
+ 21503 21504
= 21505 1
+ 21457 21501
+ 21460 21504
= 21508 21490
= 21504 1
+ 7165 21448
+ 2083 1
+ 1 2083
= 21512 21513
spec 15 7165 2754
spec 21514 21448 21515
* 7165 1438
+ 20483 21517
* 2083 51
* 2083 2487
+ 21519 21520
= 21521 1
+ 7165 21517
+ 2083 21520
= 21524 21512
= 21520 1
* 1 21446
* 5 21527
* 5 20188
* 17 21529
= 21530 1
* 64 21446
spec 7168 21446 7170
* 59 21446
* 69 20188
* 1 20188
= 21535 21536
refl 21534
law 21538
subst 21537 59 64 7178 21539
= 1 21535
spec 84 21446 7188
subst 21541 21534 21528 21542 21539
subst 21531 21534 21532 21540 21543
subst 21531 21532 21448 21533 21544
* 17 1438
* 5 21546
* 127 2487
* 17 21548
= 21549 70
= 21548 1
* 1438 17
spec 8148 17 8149
* 70 17
* 163 127
= 21555 1150
refl 21554
law 21557
subst 21556 70 1438 7787 21558
= 1 21555
spec 7185 17 8160
subst 21560 21554 21546 21561 21558
subst 21551 21554 21552 21559 21562
subst 21551 21552 21527 21553 21563
refl 21547
law 21565
subst 21550 21546 21527 21564 21566
spec 10187 1438 10188
subst 21526 21547 21528 21567 21568
subst 21526 21528 21448 21545 21569
refl 21523
law 21571
subst 21525 21517 21448 21570 21572
+ 1 21520
= 21521 21574
spec 53 7165 2754
refl 21518
law 21577
subst 21575 20483 7165 21576 21578
subst 21522 21523 21511 21573 21579
* 2083 328
+ 21519 8139
= 21581 21582
* 7160 8
+ 8140 8171
= 21584 21585
all 21586
spec 74 7165 2754
spec 21587 51 21588
spec 21583 1438 21589
subst 21510 21518 21511 21580 21590
subst 21510 21511 21463 21516 21591
refl 21507
law 21593
subst 21509 21501 21463 21592 21594
+ 1 21504
= 21505 21596
= 21503 1
* 51 51
* 51 1438
+ 21599 21600
* 51 2487
+ 21599 21602
= 21603 1
+ 51 21600
+ 51 21602
= 21606 328
spec 56 1438 2754
refl 21605
law 21609
subst 21607 21600 1438 21608 21610
+ 1 21602
= 21603 21612
spec 56 51 2754
refl 21601
law 21615
subst 21613 21599 51 21614 21616
subst 21604 21605 21457 21611 21617
* 51 328
+ 21599 55
= 21619 21620
spec 20966 51 20967
spec 21621 1438 21622
subst 21598 21601 21457 21618 21623
refl 21502
law 21625
subst 21597 21500 21457 21624 21626
subst 21506 21507 21464 21595 21627
* 21459 1
+ 55 8139
= 21629 21630
spec 3985 7165 3986
spec 21631 21457 21632
subst 21462 21502 21464 21628 21633
subst 21462 21464 21451 21499 21634
* 21456 511
* 21459 21440
= 21637 21629
= 21440 1
+ 1438 51
+ 1 2487
= 21476 21641
spec 15 1438 2754
spec 21642 51 21643
s 1438
+ 2487 51
= 1 21646
= 21646 1
+ 1438 0
s 21649
+ 2487 0
s 21651
= 21652 208
add0 1438
law 21654
refl 21650
law 21656
subst 21653 21649 1438 21655 21657
addS 1438 0
law 21659
subst 21648 21650 21645 21658 21660
refl 21640
law 21662
subst 21647 21640 21645 21661 21663
= 21440 208
refl 511
law 21666
subst 21665 70 1438 7787 21667
subst 21639 21645 21640 21664 21668
subst 21639 21640 21457 21644 21669
refl 21636
law 21671
subst 21638 511 21457 21670 21672
* 1 21440
= 21453 21674
= 21452 1
+ 7165 51
spec 21514 51 21515
s 7165
+ 2083 51
= 1 21680
= 21680 1
+ 7165 0
s 21683
+ 2083 0
s 21685
= 21686 208
add0 7165
law 21688
refl 21684
law 21690
subst 21687 21683 7165 21689 21691
addS 7165 0
law 21693
subst 21682 21684 21679 21692 21694
refl 21677
law 21696
subst 21681 21677 21679 21695 21697
= 21452 208
refl 516
law 21700
subst 21699 69 7165 7668 21701
subst 21676 21679 21677 21698 21702
subst 21676 21677 21456 21678 21703
refl 517
law 21705
subst 21675 516 21456 21704 21706
subst 21455 21636 21458 21673 21707
subst 21455 21458 21451 21635 21708
subst 21454 517 21451 21709 21706
+ 21450 51
+ 2487 2083
+ 21465 21712
+ 21713 51
= 21714 1
+ 51 21449
+ 21448 21716
+ 21465 328
+ 51 21474
= 21718 21719
* 17 20210
+ 21721 8
+ 21721 1
+ 5 21723
= 21722 21724
all 21725
spec 34 21448 2754
spec 21726 51 21727
spec 21720 21449 21728
+ 21449 51
+ 21448 21730
+ 21712 51
+ 21465 21732
= 21733 21474
= 21732 1
+ 1438 21456
+ 2487 328
= 21737 21491
spec 21483 51 21484
spec 21738 7165 21739
+ 1438 21677
+ 2487 21680
= 21742 21476
refl 21741
law 21744
subst 21743 21677 21456 21678 21745
+ 21712 1
+ 2487 21512
= 21747 21748
+ 2078 5
+ 21750 1
= 21751 21479
all 21752
spec 23 1438 2754
spec 21753 7165 21754
spec 21749 51 21755
subst 21735 21741 21736 21746 21756
subst 21735 21736 21716 21740 21757
refl 21731
law 21759
subst 21734 21730 21716 21758 21760
+ 21713 1
+ 21465 21747
= 21762 21763
+ 21721 5
+ 21765 1
= 21766 21722
all 21767
spec 23 21448 2754
spec 21768 21449 21769
spec 21764 51 21770
subst 21715 21731 21717 21761 21771
subst 21715 21717 21451 21729 21772
s 21450
= 1 21714
+ 21450 0
s 21776
+ 21713 0
s 21778
= 21779 208
add0 21450
law 21781
refl 21777
law 21783
subst 21780 21776 21450 21782 21784
addS 21450 0
law 21786
subst 21715 21777 21774 21785 21787
refl 21711
law 21789
subst 21775 21711 21774 21788 21790
= 21444 208
= 21443 1
* 1 7165
+ 21794 5
+ 1 21795
* 17 21796
+ 7155 17
+ 5 21798
* 127 21799
= 21800 1
* 17 21795
+ 70 21802
* 127 21798
+ 163 21804
= 21805 1
+ 1438 21802
+ 2487 21804
= 21808 21476
= 21804 1
* 17 21794
+ 21811 69
* 127 7155
+ 21813 462
= 21814 1
+ 21448 69
+ 21465 462
= 21817 21474
refl 21816
law 21819
subst 21818 69 7165 7668 21820
+ 1 462
= 21814 21822
= 21813 1
* 17 7165
* 1 21825
* 5 20864
= 21827 59
= 20864 1
* 7165 17
spec 10187 17 10188
* 69 17
= 20870 1150
refl 21832
law 21834
subst 21833 69 7165 7668 21835
= 1 20870
spec 10197 17 10198
subst 21837 21832 21825 21838 21835
subst 21829 21832 21830 21836 21839
subst 21829 21830 21447 21831 21840
refl 21826
law 21842
subst 21828 21825 21447 21841 21843
* 1438 7165
spec 8148 7165 8149
* 70 7165
* 163 2083
= 21848 7158
refl 21847
law 21850
subst 21849 70 1438 7787 21851
= 1 21848
spec 7185 7165 8160
subst 21853 21847 21811 21854 21851
subst 21824 21847 21845 21852 21855
subst 21824 21845 21826 21846 21856
subst 21824 21826 21448 21844 21857
refl 21812
law 21859
subst 21823 21811 21448 21858 21860
subst 21815 21816 21463 21821 21861
+ 7155 1
* 127 21863
+ 21813 370
= 21864 21865
spec 20398 21794 20399
spec 21866 5 21867
subst 21810 21812 21463 21862 21868
refl 21807
law 21870
subst 21809 21802 21463 21869 21871
+ 1 21804
= 21805 21873
refl 21803
law 21875
subst 21874 70 1438 7787 21876
subst 21806 21807 21469 21872 21877
spec 20398 1 20399
spec 19657 21795 21879
subst 21801 21803 21469 21878 21880
subst 21801 21469 21450 21486 21881
= 21443 370
= 21442 1
+ 21795 1
+ 21798 5
= 21886 1
+ 21794 13
+ 7155 8
+ 5 21863
= 21889 21890
* 17 7160
+ 21892 8
+ 21892 1
+ 5 21894
= 21893 21895
all 21896
spec 34 21794 2754
spec 21897 1 21898
spec 21891 5 21899
+ 21794 8
+ 7155 18
= 21902 21863
refl 21901
law 21904
subst 21903 8 13 10897 21905
+ 21798 1
+ 7155 25
= 21907 21908
+ 21892 5
+ 21910 1
= 21911 21893
all 21912
spec 23 21794 2754
spec 21913 5 21914
spec 21909 1 21915
subst 21887 21901 21888 21906 21916
subst 21887 21888 21796 21900 21917
= 21442 13
= 21441 1
* 5 21457
* 17 21460
= 21922 1
+ 5 21794
spec 8855 21794 8856
* 5 1438
+ 19642 21926
* 17 2487
+ 7700 21928
= 21929 1
+ 5 21926
+ 17 21928
= 21932 25
= 21928 1
* 64 17
spec 7168 17 7170
* 59 17
* 69 127
= 21938 1150
refl 21937
law 21940
subst 21939 59 64 7178 21941
= 1 21938
spec 84 17 7188
subst 21943 21937 21926 21944 21941
subst 21934 21937 21935 21942 21945
subst 21934 21935 21794 21936 21946
refl 21931
law 21948
subst 21933 21926 21794 21947 21949
+ 1 21928
= 21929 21951
refl 21927
law 21953
subst 21952 19642 5 13898 21954
subst 21930 21931 21924 21950 21955
spec 19673 1438 19674
subst 21923 21927 21924 21956 21957
subst 21923 21924 21795 21925 21958
= 21441 70
refl 512
law 21961
subst 21960 511 21457 21670 21962
subst 21920 21921 21795 21959 21963
refl 513
law 21965
subst 21919 512 21795 21964 21966
subst 21884 21885 21796 21918 21967
refl 514
law 21969
subst 21883 513 21796 21968 21970
subst 21793 21797 21450 21882 21971
refl 515
law 21973
subst 21792 514 21450 21972 21974
subst 21445 21774 21711 21791 21975
subst 21445 21711 21451 21773 21976
subst 21445 21451 517 21710 21977
gen 21978
gen 21979
gen 21980
mp 521 21439 21981
intro 21982
* 16410 5
* 17026 1
s 21985
= 21984 21986
imp 21987 89
all 21988
imp 21989 89
imp 21990 89
all 21991
imp 21992 89
= 58 285
imp 21994 89
all 21995
spec 17770 208 2754
spec 356 1 2754
mp 356 21997 21998
= 128 142
imp 22000 89
all 22001
imp 22002 89
spec 8329 127 8342
+ 208 5
= 22005 17
spec 530 5 2754
+ 6 17
= 22008 1
+ 51 13
+ 183 5
= 1 22011
= 22011 1
+ 5116 5
= 22014 1
+ 51 18
= 22016 328
refl 20997
law 22018
subst 22017 8 13 10897 22019
+ 5116 1
+ 51 25
= 22021 22022
spec 21495 5 21496
spec 22023 1 22024
subst 22015 20997 22010 22020 22025
= 22011 13
= 183 1
spec 8855 51 8856
= 1 5123
= 5123 1
= 5132 208
refl 15576
law 22033
subst 22032 9972 5 9974 22034
addS 5 0
law 22036
subst 22031 15576 6 22035 22037
refl 15571
law 22039
subst 22030 15571 6 22038 22040
subst 22028 15571 3981 22029 22041
refl 7
law 22043
subst 22027 6 3981 22042 22044
subst 22013 21493 22010 22026 22045
subst 22012 7 22010 22046 22044
+ 328 5
spec 21495 1 21496
spec 21494 5 22049
= 22008 42
refl 22005
law 22052
subst 22051 208 328 15596 22053
subst 22009 22048 22010 22050 22054
subst 22009 22010 7 22047 22055
subst 22009 7 17 2754 22056
mp 22006 22007 22057
intro 22058
mp 532 22004 22059
mp 22003 22060 2754
mp 1923 21999 22061
* 17911 5
s 21362
= 22063 22064
imp 22065 89
all 22066
imp 22067 89
imp 22068 89
all 22069
imp 22070 89
* 16410 1
* 16409 16409
* 16409 22073
s 22074
= 22072 22075
imp 22076 89
all 22077
= 328 16409
imp 22079 89
all 22080
imp 22081 89
spec 460 489 2754
= 328 672
imp 22084 89
all 22085
imp 22086 89
imp 361 22087
imp 9195 22088
spec 368 183 2754
spec 22089 285 22090
mp 9191 22091 19206
mp 8420 22092 2754
mp 22082 22083 22093
* 667 794
s 22095
* 22096 5
s 21347
= 22097 22098
imp 22099 89
all 22100
imp 22101 89
imp 22102 89
all 22103
imp 22104 89
* 322 17
* 322 17910
* 22106 22107
+ 22108 5
* 17911 22109
= 22110 22064
imp 22111 89
all 22112
imp 22113 89
* 412 16409
* 9291 22115
+ 22116 1
spec 22103 22117 2754
* 16410 22117
* 17026 22116
s 22120
= 22119 22121
spec 22112 22116 2754
= 22110 1
* 16410 22116
+ 22125 22072
* 17911 22108
+ 22127 22063
= 22128 1
+ 22125 22075
* 17910 17910
* 17910 22131
s 22132
+ 22127 22133
= 22134 1
* 622 22116
s 22136
+ 22125 22137
* 16964 22108
s 22139
+ 22127 22140
= 22141 1
+ 16410 622
* 22143 22116
s 22144
+ 17911 16964
* 22146 22108
s 22147
* 1 22108
s 22149
= 22148 22150
= 1 17055
= 17055 1
+ 412 183
* 22154 621
s 22155
+ 322 412
* 22157 628
s 22158
= 22159 1
+ 16409 622
s 22161
= 1 22146
+ 17911 1
+ 17910 1
s 22165
= 22164 22166
spec 11 16409 2754
spec 22167 622 22168
refl 22143
law 22170
subst 22163 22143 22162 22169 22171
= 22159 208
* 22157 1
+ 675 417
= 22174 22175
+ 667 5
* 22177 1
+ 18497 59
= 22178 22179
all 22180
spec 80 412 2754
spec 22181 183 22182
spec 22176 621 22183
refl 22156
law 22185
subst 22173 22155 22161 22184 22186
subst 22160 22162 22143 22172 22187
s 10067
= 17055 22189
+ 412 17
s 22191
= 1 22157
addS 412 17
law 22194
refl 22154
law 22196
subst 22193 22154 22192 22195 22197
= 667 208
+ 322 127
= 1 22200
refl 22191
law 22202
subst 22201 22191 142 2754 22203
refl 322
law 22205
subst 22199 142 22191 22204 22206
subst 3993 22192 22154 22198 22207
refl 17026
law 22209
subst 22190 322 22154 22208 22210
subst 22153 22156 22143 22188 22211
subst 22152 17026 22143 22212 22210
refl 22145
law 22214
subst 22151 22143 17026 22213 22215
+ 22125 22136
s 22217
+ 22127 22139
s 22219
= 22220 208
= 1 22147
* 22146 1
* 17911 1
* 16964 1
+ 22224 22225
= 22223 22226
+ 22096 5
* 22228 1
* 22096 1
+ 22230 59
= 22229 22231
all 22232
spec 80 16410 2754
spec 22233 622 22234
spec 22227 22116 22235
refl 22144
law 22237
subst 22222 22144 22217 22236 22238
refl 22218
law 22240
subst 22221 22217 22144 22239 22241
addS 22125 22136
law 22243
subst 22142 22218 22145 22242 22244
subst 22142 22145 22121 22216 22245
+ 22127 208
= 22134 22247
= 1 22139
= 22139 1
* 183 9291
* 621 22115
* 22251 22252
* 628 22107
* 1 22254
= 22255 22132
* 412 22106
= 1 22257
= 22257 1
* 412 9277
* 412 17
* 322 22261
= 22262 675
refl 22260
law 22264
subst 22263 9277 621 2754 22265
+ 7155 2487
+ 7165 22267
+ 5 22268
= 1 22262
= 22262 1
+ 5 7165
* 14131 22272
* 3957 20191
= 22274 1
+ 22272 22267
+ 20191 1
+ 17 21512
= 22277 22278
spec 19551 7165 19552
spec 22279 22267 22280
* 51 22272
* 127 22272
+ 22282 22283
* 51 20191
* 142 20191
+ 22285 22286
= 22287 1
+ 22272 22283
+ 20191 22286
= 22290 22277
= 22286 1
+ 2487 7155
+ 1 2078
= 21480 22294
spec 15 2487 2754
spec 22295 7155 22296
* 127 7165
+ 163 22298
* 142 2083
+ 161 22300
= 22301 1
+ 2487 22298
+ 2078 22300
= 22304 21480
= 22300 1
* 5 462
* 17 1955
= 22308 70
refl 22307
law 22310
subst 22309 462 2083 7203 22311
* 2487 17
spec 7241 17 7242
* 163 17
* 161 127
= 22316 1150
refl 22315
law 22318
subst 22317 163 2487 13406 22319
= 1 22316
spec 13412 17 13413
subst 22321 22315 22298 22322 22319
subst 22306 22315 22313 22320 22323
subst 22306 22313 22307 22314 22324
subst 22306 22307 7155 22312 22325
refl 22303
law 22327
subst 22305 22298 7155 22326 22328
+ 1 22300
= 22301 22330
refl 22299
law 22332
subst 22331 163 2487 13406 22333
subst 22302 22303 22293 22329 22334
* 142 25
+ 161 1006
= 22336 22337
* 285 8
+ 1829 1342
= 22339 22340
all 22341
spec 74 127 2754
spec 22342 5 22343
spec 22338 7165 22344
subst 22292 22299 22293 22335 22345
subst 22292 22293 22267 22297 22346
refl 22289
law 22348
subst 22291 22283 22267 22347 22349
+ 1 22286
= 22287 22351
= 22285 1
* 51 7165
+ 251 22354
+ 12060 20941
= 22356 1
+ 5 22354
+ 17 20941
= 22359 25
spec 56 7165 2754
refl 22358
law 22362
subst 22360 22354 7165 22361 22363
+ 1 20941
= 22356 22365
refl 22355
law 22367
subst 22366 251 5 20955 22368
subst 22357 22358 22272 22364 22369
spec 20962 7165 20968
subst 22353 22355 22272 22370 22371
refl 22284
law 22373
subst 22352 22282 22272 22372 22374
subst 22288 22289 22276 22350 22375
spec 21062 22272 21063
subst 22275 22284 22276 22376 22377
subst 22275 22276 22269 22281 22378
* 14131 9277
* 3957 22261
= 22381 21060
= 22261 1
* 5116 5
* 14131 17
= 22385 1
+ 251 69
+ 12060 462
= 22388 1
+ 5 69
+ 17 462
= 22391 25
refl 22390
law 22393
subst 22392 69 7165 7668 22394
= 22388 21822
refl 22387
law 22397
subst 22396 251 5 20955 22398
subst 22389 22390 22272 22395 22399
= 21042 21045
spec 3985 17 3986
spec 22401 5 22402
subst 22386 22387 22272 22400 22403
= 22261 1438
refl 9277
law 22406
subst 22405 183 5116 5147 22407
subst 22383 22384 22272 22404 22408
refl 22380
law 22410
subst 22382 9277 22272 22409 22411
* 1 22261
= 22262 22413
subst 22414 412 14131 20546 22265
subst 22271 22380 22273 22412 22415
subst 22271 22273 22269 22379 22416
subst 22270 22260 22269 22417 22265
+ 5 2487
* 5116 22419
+ 17 2078
* 14131 22421
= 22422 1
+ 7165 7155
+ 22419 22424
+ 2083 21892
+ 22421 22426
= 22427 1
+ 2487 22424
+ 5 22429
+ 2078 22426
+ 17 22431
= 22432 25
= 22431 1
+ 7165 22293
+ 2078 21892
+ 2083 22436
= 22437 21512
refl 22435
law 22439
subst 22438 22293 22267 22297 22440
+ 2078 21512
+ 2083 21480
= 22442 22443
+ 901 8
+ 901 1
+ 5 22446
= 22445 22447
all 22448
spec 34 2487 2754
spec 22449 7165 22450
spec 22444 7155 22451
subst 22434 22435 22268 22441 22452
refl 22430
law 22454
subst 22433 22429 22268 22453 22455
+ 22421 1
+ 17 21480
= 22457 22458
spec 19551 2487 19552
spec 22459 22424 22460
subst 22428 22430 22269 22456 22461
* 51 22419
* 17 22419
+ 22463 22464
* 51 22421
* 127 22421
+ 22466 22467
= 22468 1
+ 22419 22464
+ 22421 22467
= 22471 22457
= 22467 1
+ 69 21928
* 127 2078
+ 462 22475
= 22476 1
+ 7165 21928
+ 2083 22475
= 22479 21512
= 22475 1
* 7165 127
spec 10187 127 10188
* 462 142
= 22484 5713
refl 21938
law 22486
subst 22485 69 7165 7668 22487
= 1 22484
spec 10197 127 10198
subst 22489 21938 21928 22490 22487
subst 22481 21938 22482 22488 22491
subst 22481 22482 7155 22483 22492
refl 22478
law 22494
subst 22480 21928 7155 22493 22495
+ 1 22475
= 22476 22497
refl 22474
law 22499
subst 22498 69 7165 7668 22500
subst 22477 22478 22424 22496 22501
* 127 25
+ 462 370
= 22503 22504
spec 20398 5 20399
spec 22505 2487 22506
subst 22473 22474 22424 22502 22507
refl 22470
law 22509
subst 22472 22464 22424 22508 22510
+ 1 22467
= 22468 22512
= 22466 1
+ 251 21602
* 51 2078
+ 12060 22516
= 22517 1
+ 5 21602
+ 17 22516
= 22520 25
spec 56 2487 2754
refl 22519
law 22523
subst 22521 21602 2487 22522 22524
+ 1 22516
= 22517 22526
refl 22515
law 22528
subst 22527 251 5 20955 22529
subst 22518 22519 22419 22525 22530
spec 20962 2487 20968
subst 22514 22515 22419 22531 22532
refl 22465
law 22534
subst 22513 22463 22419 22533 22535
subst 22469 22470 22425 22511 22536
spec 22401 22419 22402
subst 22423 22465 22425 22537 22538
subst 22423 22425 22269 22462 22539
* 5116 9291
* 14131 22106
= 22542 21042
= 22106 1
* 14131 5
* 3957 17
= 22546 1
+ 251 163
+ 12060 161
= 22549 1
+ 5 163
+ 17 161
= 22552 25
refl 22551
law 22554
subst 22553 163 2487 13406 22555
+ 1 161
= 22549 22557
refl 22548
law 22559
subst 22558 251 5 20955 22560
subst 22550 22551 22419 22556 22561
spec 21062 5 21063
subst 22547 22548 22419 22562 22563
= 22106 1438
refl 9291
law 22566
subst 22565 412 14131 20546 22567
subst 22544 22545 22419 22564 22568
refl 22541
law 22570
subst 22543 9291 22419 22569 22571
* 1 22106
= 22257 22573
refl 22251
law 22575
subst 22574 183 5116 5147 22576
subst 22259 22541 22420 22572 22577
subst 22259 22420 22269 22540 22578
subst 22259 22269 22260 22418 22579
subst 22259 22260 16409 22266 22580
subst 22258 22251 16409 22581 22576
* 17910 1
= 22583 22132
= 1 22254
= 22254 1
* 621 412
* 22587 16409
* 628 322
* 22589 17910
* 1 17910
= 22590 22591
spec 10068 412 10069
refl 22588
law 22594
subst 22592 22587 16409 22593 22595
= 1 22590
* 22589 1
* 628 675
= 22598 22599
spec 10094 412 10095
spec 22600 16409 22601
subst 22597 22588 22252 22602 22595
subst 22586 22588 22073 22596 22603
refl 22252
law 22605
subst 22585 22252 22073 22604 22606
refl 22074
law 22608
subst 22584 22073 22252 22607 22609
subst 22256 16409 22251 22582 22610
* 22106 1
* 16964 22612
* 22257 2223
= 22613 22614
* 17010 59
* 672 2731
= 22616 22617
all 22618
* 14621 59
* 967 70
= 22620 22621
all 22622
all 22623
spec 468 183 2754
spec 22624 621 22625
spec 22619 9291 22626
spec 22615 22115 22627
subst 22250 22253 22074 22611 22628
refl 22136
law 22630
subst 22249 22136 22074 22629 22631
refl 22130
law 22633
subst 22248 22074 22136 22632 22634
subst 22135 22138 22121 22246 22635
+ 22127 1
= 22128 22637
refl 22126
law 22639
subst 22638 22072 22075 2754 22640
subst 22129 22130 22121 22636 22641
+ 22108 1
* 17911 22643
+ 22127 22224
= 22644 22645
* 22096 8
+ 22097 22230
= 22647 22648
all 22649
spec 74 16410 2754
spec 22650 22116 22651
spec 22646 1 22652
subst 22124 22126 22121 22642 22653
mp 22122 22123 22654
intro 22655
mp 22114 22118 22656
intro 22657
mp 22105 2754 22658
intro 22659
gen 22660
mp 22078 22094 22661
intro 22662
dne 22663
mp 22071 2754 22664
intro 22665
gen 22666
mp 21996 22062 22667
intro 22668
dne 22669
mp 21993 2754 22670
intro 22671
gen 22672
mp 348 2754 22673
intro 22674
dne 22675
intro 22676
intro 22677
intro 22678
intro 22679
gen 22680
gen 22681
gen 22682
gen 22683
mp 510 21983 22684
intro 22685
* 1955 69
= 22687 1
* 127 83
* 127 69
* 142 22690
= 22691 1
* 127 7167
* 161 163
= 1 22694
spec 13412 70 13413
refl 464
law 22697
subst 22695 464 22693 22696 22698
= 22691 1006
= 22690 1
* 17 163
= 1 22702
= 22702 1
= 22702 70
refl 7167
law 22706
subst 22705 70 1438 7787 22707
subst 22704 21926 21794 21947 22708
subst 22703 7167 21794 22709 22707
* 17 64
= 22298 1
= 22307 59
refl 2320
law 22714
subst 22713 69 7165 7668 22715
* 1438 5
spec 8148 5 8149
* 70 5
= 22315 1438
refl 22719
law 22721
subst 22720 70 1438 7787 22722
= 1 22315
spec 7185 5 8160
subst 22724 22719 22711 22725 22722
subst 22712 22719 22717 22723 22726
subst 22712 22717 2320 22718 22727
subst 22712 2320 21794 22716 22728
= 22690 370
refl 83
law 22731
subst 22730 59 64 7178 22732
subst 22701 22711 21794 22729 22733
subst 22701 21794 7167 22710 22734
refl 22689
law 22736
subst 22700 83 7167 22735 22737
subst 22692 22693 464 22699 22738
spec 20878 59 20879
subst 22688 22689 464 22739 22740
gen 22741
gen 22742
gen 22743
gen 22744
mp 469 22686 22745
intro 22746
* 17 21446
s 22748
= 9280 22749
imp 22750 89
all 22751
imp 22752 89
s 59
* 6 22754
= 22755 455
spec 22751 22754 2754
s 64
* 208 22758
* 1 1
* 1 22760
s 22761
= 22759 22762
* 6 5
s 22764
* 16644 22765
= 22766 1
+ 22760 22761
+ 22760 22768
+ 22760 22769
+ 1 22770
+ 1 22771
+ 1 22772
+ 51 22773
+ 51 22774
* 208 208
* 208 22776
s 22777
* 6 6
* 6 22779
s 22780
= 1 22781
= 22781 1
+ 22774 51
+ 453 454
+ 453 22785
+ 453 22786
+ 5 22787
+ 5 22788
+ 5 22789
+ 51 22790
+ 22791 51
= 22792 1
+ 22773 51
+ 51 22794
+ 22790 51
+ 51 22796
= 22797 328
= 22796 1
+ 51 22772
+ 1 22800
spec 20998 22772 21000
+ 22772 51
+ 1 22803
+ 22789 51
+ 5 22805
= 22806 8
= 22805 1
+ 51 22771
+ 1 22809
spec 20998 22771 21000
+ 22771 51
+ 1 22812
+ 22788 51
+ 5 22814
= 22815 8
= 22814 1
+ 51 22770
+ 1 22818
spec 20998 22770 21000
+ 22770 51
+ 1 22821
+ 22787 51
+ 5 22823
= 22824 8
= 22823 1
+ 51 22769
+ 22760 22827
+ 453 328
+ 453 1
+ 51 22830
= 22829 22831
+ 21446 8
+ 21446 1
+ 5 22834
= 22833 22835
all 22836
spec 34 22760 2754
spec 22837 51 22838
spec 22832 22769 22839
+ 22769 51
+ 22760 22841
+ 22786 51
+ 453 22843
= 22844 22830
= 22843 1
+ 51 22768
+ 22760 22847
spec 22832 22768 22839
+ 22768 51
+ 22760 22850
+ 22785 51
+ 453 22852
= 22853 22830
= 22852 1
+ 51 22761
+ 22760 22856
spec 22832 22761 22839
+ 22761 51
+ 22760 22859
+ 454 51
+ 453 22861
= 22862 22830
+ 454 1
+ 1 454
= 22864 22865
spec 15 22761 2754
spec 22866 51 22867
refl 22860
law 22869
subst 22863 22859 22856 22868 22870
+ 22785 1
+ 453 22864
= 22872 22873
+ 21446 5
+ 22875 1
= 22876 22833
all 22877
spec 23 22760 2754
spec 22878 22761 22879
spec 22874 51 22880
subst 22855 22860 22857 22871 22881
subst 22855 22857 22847 22858 22882
refl 22851
law 22884
subst 22854 22850 22847 22883 22885
+ 22786 1
+ 453 22872
= 22887 22888
spec 22878 22768 22879
spec 22889 51 22890
subst 22846 22851 22848 22886 22891
subst 22846 22848 22827 22849 22892
refl 22842
law 22894
subst 22845 22841 22827 22893 22895
+ 22787 1
+ 453 22887
= 22897 22898
spec 22878 22769 22879
spec 22899 51 22900
subst 22826 22842 22828 22896 22901
subst 22826 22828 22818 22840 22902
refl 22822
law 22904
subst 22825 22821 22818 22903 22905
+ 22788 1
+ 5 22897
= 22907 22908
spec 22 22770 19593
spec 22909 51 22910
subst 22817 22822 22819 22906 22911
subst 22817 22819 22809 22820 22912
refl 22813
law 22914
subst 22816 22812 22809 22913 22915
+ 22789 1
+ 5 22907
= 22917 22918
spec 22 22771 19593
spec 22919 51 22920
subst 22808 22813 22810 22916 22921
subst 22808 22810 22800 22811 22922
refl 22804
law 22924
subst 22807 22803 22800 22923 22925
+ 22790 1
+ 5 22917
= 22927 22928
spec 22 22772 19593
spec 22929 51 22930
subst 22799 22804 22801 22926 22931
subst 22799 22801 22774 22802 22932
refl 22795
law 22934
subst 22798 22794 22774 22933 22935
+ 22791 1
+ 51 22927
= 22937 22938
spec 21495 22773 21496
spec 22939 51 22940
subst 22793 22795 22775 22936 22941
s 22774
= 1 22792
+ 22774 0
s 22945
+ 22791 0
s 22947
= 22948 208
add0 22774
law 22950
refl 22946
law 22952
subst 22949 22945 22774 22951 22953
addS 22774 0
law 22955
subst 22793 22946 22943 22954 22956
refl 22784
law 22958
subst 22944 22784 22943 22957 22959
= 22781 208
= 22780 1
+ 1 22760
+ 1 22963
+ 51 22964
* 328 22965
+ 5 453
+ 5 22967
+ 51 22968
* 3981 22969
= 22970 1
+ 1 22769
+ 22965 22972
+ 5 22786
+ 22969 22974
= 22975 1
+ 22964 22972
+ 51 22977
+ 22968 22974
+ 51 22979
= 22980 328
= 22979 1
+ 22963 22972
+ 1 22983
+ 22967 22974
+ 5 22985
= 22986 8
= 22985 1
+ 22760 22972
+ 1 22989
+ 453 22974
+ 5 22991
= 22992 8
+ 453 8
+ 5 22830
= 22994 22995
spec 22837 1 22838
spec 22996 22769 22997
refl 22990
law 22999
subst 22993 22989 22771 22998 23000
+ 22967 1
= 23002 22995
spec 22 22760 19593
spec 23003 22972 23004
subst 22988 22990 22772 23001 23005
refl 22984
law 23007
subst 22987 22983 22772 23006 23008
+ 22968 1
+ 5 23002
= 23010 23011
spec 22 22963 19593
spec 23012 22972 23013
subst 22982 22984 22773 23009 23014
refl 22978
law 23016
subst 22981 22977 22773 23015 23017
+ 22969 1
+ 51 23010
= 23019 23020
spec 21495 22964 21496
spec 23021 22972 23022
subst 22976 22978 22774 23018 23023
* 51 22965
* 1 22965
+ 23025 23026
* 51 22969
* 5 22969
+ 23028 23029
= 23030 1
+ 22965 23026
+ 22969 23029
= 23033 23019
= 23029 1
* 1 22964
+ 52 23036
* 5 22968
+ 19642 23038
= 23039 1
+ 1 23036
+ 5 23038
= 23042 8
= 23038 1
* 1 22963
+ 22760 23045
* 5 22967
+ 453 23047
= 23048 22830
* 5 8
+ 453 59
= 23050 23051
spec 73 1 19694
spec 23052 22760 23053
refl 23046
law 23055
subst 23049 23045 22768 23054 23056
spec 23052 22963 23053
subst 23044 23046 22769 23057 23058
refl 23041
law 23060
subst 23043 23036 22769 23059 23061
+ 1 23038
= 23039 23063
refl 23037
law 23065
subst 23064 52 1 19702 23066
subst 23040 23041 22972 23062 23067
spec 19709 22964 19710
subst 23035 23037 22972 23068 23069
refl 23032
law 23071
subst 23034 23026 22972 23070 23072
+ 1 23029
= 23030 23074
= 23028 1
* 51 22964
+ 21599 23077
* 51 22968
+ 21599 23079
= 23080 1
+ 51 23077
+ 51 23079
= 23083 328
= 23079 1
* 51 22963
+ 55 23086
* 51 22967
+ 251 23088
= 23089 1
+ 1 23086
+ 5 23088
= 23092 8
= 23088 1
* 51 22760
+ 55 23095
* 51 453
+ 251 23097
= 23098 1
+ 1 23095
+ 5 23097
= 23101 8
spec 56 22760 2754
refl 23100
law 23104
subst 23102 23095 22760 23103 23105
+ 1 23097
= 23098 23107
refl 23096
law 23109
subst 23108 55 1 15493 23110
subst 23099 23100 22963 23106 23111
spec 20966 1 20967
spec 20965 22760 23113
subst 23094 23096 22963 23112 23114
refl 23091
law 23116
subst 23093 23086 22963 23115 23117
+ 1 23088
= 23089 23119
refl 23087
law 23121
subst 23120 55 1 15493 23122
subst 23090 23091 22964 23118 23123
spec 20965 22963 23113
subst 23085 23087 22964 23124 23125
refl 23082
law 23127
subst 23084 23077 22964 23126 23128
+ 1 23079
= 23080 23130
refl 23078
law 23132
subst 23131 21599 51 21614 23133
subst 23081 23082 22965 23129 23134
spec 21621 22964 21622
subst 23076 23078 22965 23135 23136
refl 23027
law 23138
subst 23075 23025 22965 23137 23139
subst 23031 23032 22973 23073 23140
spec 3985 1 3986
spec 3984 22965 23142
subst 22971 23027 22973 23141 23143
subst 22971 22973 22774 23024 23144
* 328 22776
* 3981 22779
= 23147 3982
= 22779 1
* 328 328
* 3981 3981
= 23151 1
+ 328 22963
spec 21494 22963 22049
* 1 328
+ 21619 23155
* 51 3981
* 5 3981
+ 23157 23158
= 23159 1
+ 328 23155
+ 3981 23158
= 23162 21493
= 23158 1
+ 52 22760
+ 19642 453
+ 1 453
= 23166 23167
refl 23165
law 23169
subst 23168 52 1 19702 23170
spec 19709 1 19710
subst 23164 23165 22963 23171 23172
refl 23161
law 23174
subst 23163 23155 22963 23173 23175
+ 1 23158
= 23159 23177
= 23157 1
+ 21599 251
= 23180 1
+ 51 55
+ 51 251
= 23183 328
refl 23182
law 23185
subst 23184 55 1 15493 23186
+ 1 251
= 23180 23188
refl 21620
law 23190
subst 23189 21599 51 21614 23191
subst 23181 23182 328 23187 23192
spec 21621 1 21622
subst 23179 21620 328 23193 23194
refl 23156
law 23196
subst 23178 21619 328 23195 23197
subst 23160 23161 23153 23176 23198
spec 3984 328 23142
subst 23152 23156 23153 23199 23200
subst 23152 23153 22965 23154 23201
* 328 208
* 3981 6
= 23204 3982
refl 23203
law 23206
subst 23205 208 328 15596 23207
* 1 6
= 22779 23209
refl 22776
law 23211
subst 23210 208 328 15596 23212
subst 23149 23203 23150 23208 23213
subst 23149 23150 22965 23202 23214
refl 23146
law 23216
subst 23148 22776 22965 23215 23217
* 1 22779
= 22780 23219
refl 22777
law 23221
subst 23220 208 328 15596 23222
subst 22962 23146 22966 23218 23223
subst 22962 22966 22774 23145 23224
refl 22778
law 23226
subst 22961 22777 22774 23225 23227
subst 22783 22943 22784 22960 23228
subst 22783 22784 22775 22942 23229
subst 22782 22778 22775 23230 23227
+ 51 328
+ 51 22963
* 23232 23233
+ 51 3981
+ 51 22967
* 23235 23236
= 23237 1
+ 1 22972
+ 51 23239
+ 23233 23240
+ 5 22974
+ 51 23242
+ 23236 23243
= 23244 1
+ 22963 23240
+ 51 23246
+ 22967 23243
+ 51 23248
= 23249 328
= 23248 1
+ 22760 23240
+ 1 23252
+ 453 23243
+ 5 23254
= 23255 8
= 23254 1
+ 22760 23239
+ 51 23258
+ 453 23242
+ 51 23260
= 23261 328
= 23260 1
spec 22996 22972 22997
subst 23263 22990 22772 23001 23264
refl 23259
law 23266
subst 23262 23258 22772 23265 23267
spec 22832 23239 22839
subst 23257 23259 22800 23268 23269
refl 23253
law 23271
subst 23256 23252 22800 23270 23272
spec 23003 23240 23004
subst 23251 23253 22801 23273 23274
subst 23251 22801 22774 22802 23275
refl 23247
law 23277
subst 23250 23246 22774 23276 23278
+ 23236 1
+ 51 23002
= 23280 23281
spec 21495 22963 21496
spec 23282 23240 23283
subst 23245 23247 22775 23279 23284
* 51 23233
* 328 23233
+ 23286 23287
* 51 23236
* 3981 23236
+ 23289 23290
= 23291 1
+ 23233 23287
+ 23236 23290
= 23294 23280
= 23290 1
+ 1 22768
+ 23233 23297
+ 5 22785
+ 23236 23299
= 23300 1
+ 22963 23297
+ 51 23302
+ 22967 23299
+ 51 23304
= 23305 328
= 23304 1
+ 22760 23297
+ 1 23308
+ 453 23299
+ 5 23310
= 23311 8
spec 22996 22768 22997
refl 23309
law 23314
subst 23312 23308 22972 23313 23315
spec 23003 23297 23004
subst 23307 23309 23239 23316 23317
refl 23303
law 23319
subst 23306 23302 23239 23318 23320
spec 23282 23297 23283
subst 23301 23303 23240 23321 23322
* 1 23233
+ 23286 23324
* 5 23236
+ 23289 23326
= 23327 1
+ 23233 23324
+ 23236 23326
= 23330 23280
= 23326 1
+ 52 23045
+ 19642 23047
= 23334 1
+ 1 23045
+ 5 23047
= 23337 8
refl 23336
law 23339
subst 23338 23045 22768 23054 23340
+ 1 23047
= 23334 23342
refl 23333
law 23344
subst 23343 52 1 19702 23345
subst 23335 23336 23297 23341 23346
spec 19709 22963 19710
subst 23332 23333 23297 23347 23348
refl 23329
law 23350
subst 23331 23324 23297 23349 23351
+ 1 23326
= 23327 23353
= 23289 1
+ 21599 23086
+ 21599 23088
= 23357 1
+ 51 23086
+ 51 23088
= 23360 328
refl 23359
law 23362
subst 23361 23086 22963 23115 23363
= 23357 23119
refl 23356
law 23366
subst 23365 21599 51 21614 23367
subst 23358 23359 23233 23364 23368
spec 21621 22963 21622
subst 23355 23356 23233 23369 23370
refl 23325
law 23372
subst 23354 23286 23233 23371 23373
subst 23328 23329 23298 23352 23374
spec 3984 23233 23142
subst 23296 23325 23298 23375 23376
subst 23296 23298 23240 23323 23377
refl 23293
law 23379
subst 23295 23287 23240 23378 23380
+ 1 23290
= 23291 23382
refl 23288
law 23384
subst 23383 23286 23233 23371 23385
subst 23292 23293 23241 23381 23386
* 23235 1
+ 55 3982
= 23388 23389
spec 3985 328 3986
spec 23390 23233 23391
subst 23238 23288 23241 23387 23392
subst 23238 23241 22775 23285 23393
* 208 1
s 23395
* 23232 23396
* 23235 22765
= 23398 23388
= 22765 1
+ 22963 51
+ 22967 51
= 23402 1
+ 51 22760
+ 1 23404
spec 20998 22760 21000
+ 22760 51
+ 1 23407
+ 453 51
+ 5 23409
= 23410 8
= 22830 23167
spec 15 22760 2754
spec 23412 51 23413
refl 23408
law 23415
subst 23411 23407 23404 23414 23416
spec 23003 51 23004
subst 23403 23408 23405 23417 23418
subst 23403 23405 23233 23406 23419
s 22963
= 1 23402
+ 22963 0
s 23423
+ 22967 0
s 23425
= 23426 208
add0 22963
law 23428
refl 23424
law 23430
subst 23427 23423 22963 23429 23431
addS 22963 0
law 23433
subst 23403 23424 23421 23432 23434
refl 23401
law 23436
subst 23422 23401 23421 23435 23437
= 22765 208
= 22764 1
* 328 1
* 3981 5
= 23442 1
+ 55 22760
+ 251 453
= 23445 23167
refl 23444
law 23447
subst 23446 55 1 15493 23448
spec 3984 1 23142
subst 23443 23444 22963 23449 23450
= 22764 64
refl 23395
law 23453
subst 23452 208 328 15596 23454
subst 23440 23441 22963 23451 23455
refl 23396
law 23457
subst 23439 23395 22963 23456 23458
subst 23400 23421 23401 23438 23459
subst 23400 23401 23233 23420 23460
refl 23397
law 23462
subst 23399 23396 23233 23461 23463
* 1 22765
= 22766 23465
s 208
= 16644 1
+ 328 51
+ 3981 51
= 23470 1
+ 51 15568
+ 51 15571
= 23473 328
refl 23472
law 23475
subst 23474 15568 328 15570 23476
spec 21494 51 22049
subst 23471 23472 23232 23477 23478
s 328
= 1 23470
+ 328 0
s 23482
+ 3981 0
s 23484
= 23485 208
add0 328
law 23487
refl 23483
law 23489
subst 23486 23482 328 23488 23490
addS 328 0
law 23492
subst 23471 23483 23480 23491 23493
refl 23469
law 23495
subst 23481 23469 23480 23494 23496
= 16644 208
refl 23467
law 23499
subst 23498 208 328 15596 23500
subst 23468 23480 23469 23497 23501
subst 23468 23469 23232 23479 23502
* 23467 23396
refl 23504
law 23505
subst 23466 23467 23232 23503 23506
subst 22767 23397 23234 23464 23507
subst 22767 23234 22775 23394 23508
subst 22767 22775 22778 23231 23509
subst 22763 208 5 11419 23510
mp 22756 22757 23511
intro 23512
mp 22753 2754 23513
intro 23514
gen 23515
mp 211 11412 23516
intro 23517
dne 23518
intro 23519
gen 23520
mp 461 22747 23521
intro 23522
spec 213 1 2754
mp 207 23524 9546
intro 23525
gen 23526
mp 452 23523 23527
intro 23528
imp 439 89
all 23530
= 18299 17
imp 23532 89
all 23533
imp 23534 89
imp 23535 89
imp 720 23536
imp 23537 89
imp 23538 89
all 23539
imp 23540 89
* 208 5
spec 429 23542 2754
spec 23541 17 23543
imp 728 89
all 23545
imp 23546 89
spec 23545 1 2754
imp 18306 728
* 490 1
+ 23550 5
= 23551 621
imp 23552 89
all 23553
imp 23554 89
imp 23555 89
imp 16139 23556
imp 23557 89
imp 23558 16148
all 23559
= 432 628
imp 23561 89
all 23562
imp 23563 89
imp 23564 89
imp 275 23565
imp 23566 89
= 628 277
imp 23568 89
all 23569
imp 23570 89
imp 23571 89
imp 275 23572
imp 23573 89
imp 23567 23574
all 23575
all 23576
spec 443 127 2754
spec 23577 17 23578
spec 23560 5 23579
spec 23549 1 23580
mp 439 23581 2754
mp 284 23548 23582
intro 23583
mp 23547 2754 23584
intro 23585
gen 23586
mp 23531 23544 23587
intro 23588
dne 23589
gen 23590
gen 23591
gen 23592
mp 450 23529 23593
intro 23594
mp 438 2754 18445
intro 23596
dne 23597
mp 275 2754 23598
mp 436 2754 2754
intro 23600
intro 23601
mp 438 2754 23602
intro 23603
dne 23604
spec 573 1 2754
= 1 18458
subst 23607 432 142 2754 18466
subst 9256 432 277 18467 23608
mp 278 23606 23609
intro 23610
mp 575 2754 23611
intro 23612
gen 23613
mp 435 23605 23614
intro 23615
dne 23616
mp 281 23599 23617
intro 23618
intro 23619
gen 23620
gen 23621
gen 23622
gen 23623
mp 444 23595 23624
intro 23625
= 418 183
imp 23627 89
all 23628
imp 23629 89
imp 23630 89
imp 416 23631
imp 23632 89
imp 23633 89
all 23634
imp 23635 89
imp 428 23636
all 23637
= 11424 0
imp 23639 89
all 23640
imp 23641 89
imp 23642 89
imp 11423 23643
imp 23644 89
imp 23645 89
all 23646
imp 23647 89
ind 428
+ 58 0
= 23650 0
imp 23651 89
all 23652
imp 23653 89
imp 23654 89
imp 356 23655
imp 23656 89
spec 23646 0 2754
mp 356 2754 21998
* 208 0
+ 23660 0
= 23661 0
spec 23652 0 2754
* 6 0
+ 23664 0
= 23665 1
mul0 208
law 23667
add0 23660
law 23669
subst 23666 23660 0 23668 23670
mp 23662 23663 23671
intro 23672
mp 23654 23659 23673
intro 23674
mp 23657 23658 23675
intro 23676
mp 23648 23649 23677
+ 675 5
= 23679 412
imp 23680 89
all 23681
imp 23682 89
imp 23683 89
imp 8321 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
mp 422 2754 2754
intro 23690
intro 23691
mp 424 2754 23692
intro 23693
dne 23694
+ 18497 5
= 23696 322
imp 23697 89
all 23698
imp 23699 89
imp 23700 89
imp 11450 23701
imp 23702 89
imp 23703 89
all 23704
imp 23705 89
= 6 412
imp 23707 89
= 16353 322
imp 23709 89
all 23710
imp 23711 89
+ 675 183
= 23713 412
imp 23714 89
all 23715
imp 23716 89
imp 23717 89
imp 23712 23718
imp 23719 89
spec 23704 6 2754
imp 22028 89
= 16358 5
imp 23723 89
all 23724
imp 23725 89
imp 23722 23726
imp 8337 23727
spec 225 6 2754
spec 23728 412 23729
mp 17647 23730 2754
mp 23708 23731 2754
mp 23712 2754 23732
+ 417 6
= 23734 183
spec 23715 1 2754
+ 672 183
= 23737 1
s 418
s 18488
= 23740 208
refl 23739
law 23742
subst 23741 418 17 2754 23743
addS 417 5
law 23745
subst 23738 23739 183 23744 23746
mp 23735 23736 23747
intro 23748
mp 23717 23733 23749
intro 23750
mp 23720 23721 23751
intro 23752
mp 23706 2754 23753
intro 23754
+ 675 0
= 23756 412
imp 23757 89
all 23758
imp 23759 89
imp 23760 89
imp 9195 23761
imp 23762 89
spec 23704 0 2754
spec 356 127 2754
mp 9195 2754 23765
* 412 208
+ 23767 0
= 23768 183
spec 23758 208 2754
+ 18907 0
= 23771 1
+ 417 412
= 18752 1
+ 64 1
+ 64 183
= 23775 23776
= 1 322
= 1 183
refl 6
law 23780
subst 23779 6 412 2754 23781
refl 412
law 23783
subst 23778 412 6 23782 23784
+ 58 6
refl 23786
law 23787
subst 23777 6 412 23785 23788
subst 23774 23734 183 23747 23789
mulS 412 1
law 23791
add0 23767
law 23793
subst 23772 23767 23773 23792 23794
subst 23772 23773 183 23790 23795
mp 23769 23770 23796
intro 23797
mp 23760 23766 23798
intro 23799
mp 23763 23764 23800
intro 23801
mp 23706 2754 23802
intro 23803
mp 23708 23755 23804
intro 23805
dne 23806
mp 23706 2754 23807
intro 23808
gen 23809
mp 421 23695 23810
intro 23811
dne 23812
intro 23813
mp 424 2754 18643
intro 23815
dne 23816
mp 416 23814 23817
mp 23689 2754 23818
intro 23819
gen 23820
mp 427 2754 23821
intro 23822
dne 23823
intro 23824
gen 23825
mp 23638 23678 23826
gen 23827
mp 430 23626 23828
intro 23829
= 8 412
imp 23831 89
all 23832
imp 23833 89
imp 23834 397
imp 361 23835
all 23836
imp 23837 401
imp 23838 89
imp 23839 89
imp 361 23840
imp 23841 89
imp 23842 89
all 23843
imp 23844 89
imp 409 23845
all 23846
imp 1717 397
imp 361 23848
all 23849
imp 23850 215
imp 23851 89
imp 23852 89
imp 361 23853
imp 23854 89
imp 23855 89
all 23856
imp 23857 89
ind 409
= 59 183
imp 23860 89
all 23861
imp 23862 89
imp 1717 23863
imp 361 23864
all 23865
imp 117 89
imp 23866 23867
imp 23868 89
imp 23869 89
imp 356 23870
imp 23871 89
spec 23856 208 2754
= 328 0
imp 23874 89
all 23875
imp 23876 89
spec 196 0 2754
spec 9204 1 9205
spec 9203 0 23879
mp 361 23880 2754
mp 1717 23881 2754
mp 23877 23878 23882
intro 23883
dne 23884
intro 23885
intro 23886
gen 23887
mp 23866 2754 23888
mp 117 23889 18281
intro 23890
mp 23869 23659 23891
intro 23892
mp 23872 23873 23893
intro 23894
mp 23858 23859 23895
= 8 322
imp 23897 89
all 23898
imp 23899 89
imp 23900 397
imp 361 23901
all 23902
imp 739 89
imp 23903 23904
imp 23905 89
imp 23906 89
imp 361 23907
imp 23908 89
imp 23909 89
all 23910
imp 23911 89
* 5 183
= 328 23913
imp 23914 89
all 23915
imp 23916 89
* 17 412
= 59 23918
imp 23919 89
all 23920
imp 23921 89
imp 23834 23922
imp 361 23923
all 23924
= 128 23913
imp 23926 89
all 23927
imp 23928 89
imp 23929 89
imp 23925 23930
imp 23931 89
imp 23932 89
imp 23917 23933
imp 23934 89
spec 23910 23209 2754
spec 367 6 5757
mp 361 23937 2754
spec 356 5 2754
mp 9566 23938 23939
mp 23917 2754 23940
imp 23779 89
spec 7685 183 7687
imp 477 525
imp 361 23944
spec 23945 1 2754
mp 361 23946 2754
spec 246 17 8322
spec 224 183 21327
mp 23834 23949 2754
mp 23942 23950 2754
mp 416 23948 23951
mp 393 23947 23952
mp 397 23943 23953
mp 23922 2754 23954
intro 23955
= 64 23913
spec 23920 5 2754
= 1438 23918
subst 2663 1 183 2754 5706
* 1 412
= 417 23961
spec 66 183 2754
spec 23962 5 23963
subst 23959 183 1 23960 23964
mp 23957 23958 23965
intro 23966
mp 23922 2754 23967
intro 23968
mp 23942 23956 23969
intro 23970
dne 23971
intro 23972
intro 23973
gen 23974
mp 23925 2754 23975
= 8 23913
imp 23977 89
all 23978
imp 23979 89
spec 11883 1 11884
spec 19131 23209 23981
mp 136 23982 2754
spec 388 1 2754
spec 387 6 23984
mp 9566 23985 23939
mp 23980 23983 23986
mp 23929 23976 23987
intro 23988
mp 23932 23941 23989
intro 23990
mp 23935 23936 23991
intro 23992
intro 23993
mp 136 2754 2754
intro 23995
intro 23996
mp 402 2754 23997
intro 23998
dne 23999
mp 136 23994 24000
intro 24001
mp 400 2754 2754
intro 24003
intro 24004
mp 402 2754 24005
intro 24006
dne 24007
mp 400 24002 24008
intro 24009
mp 403 2754 2754
intro 24011
intro 24012
mp 405 2754 24013
intro 24014
dne 24015
mp 403 24010 24016
intro 24017
mp 405 2754 17613
intro 24019
dne 24020
mp 361 24018 24021
intro 24022
mp 406 24023 2754
mp 23912 2754 24024
intro 24025
gen 24026
mp 408 2754 24027
intro 24028
dne 24029
intro 24030
gen 24031
mp 23847 23896 24032
gen 24033
mp 411 23830 24034
intro 24035
+ 7700 1
= 24037 69
imp 24038 89
all 24039
imp 24040 89
= 25 7700
imp 24042 89
all 24043
imp 24044 89
= 128 20386
imp 24046 89
all 24047
imp 24048 89
+ 20386 1
= 24050 5
imp 24051 89
all 24052
imp 24053 89
imp 24054 136
imp 24049 24055
spec 19132 19642 19133
spec 24056 59 24057
= 5 19642
imp 1970 136
spec 125 5 2754
spec 24060 19642 24061
= 1 7700
refl 19642
law 24064
subst 24063 19642 5 13898 24065
mp 24059 24062 24066
mp 24045 24058 24067
= 24050 163
imp 24069 89
all 24070
imp 24071 89
imp 361 24072
imp 8206 24073
= 162 1861
imp 24075 89
all 24076
imp 24077 89
imp 123 24078
imp 19175 24079
all 24080
= 8785 163
imp 24082 89
all 24083
imp 24084 89
imp 123 24085
imp 9247 24086
all 24087
all 24088
spec 172 5 2754
spec 24089 5 24090
spec 24081 51 24091
spec 24074 1 24092
mp 8202 24093 8228
mp 361 24094 2754
mp 24041 24068 24095
intro 24096
gen 24097
gen 24098
mp 389 24036 24099
intro 24100
= 1006 462
imp 24102 89
all 24103
imp 24104 89
* 127 64
= 24106 69
spec 24103 64 2754
* 142 7165
= 24109 1
* 370 5
* 1861 17
= 24112 1438
refl 24111
law 24114
subst 24113 370 17 2754 24115
= 1 24112
spec 7224 5 7230
subst 24117 24111 24106 24118 24115
subst 24110 24111 69 24116 24119
mp 24107 24108 24120
intro 24121
mp 24105 2754 24122
intro 24123
gen 24124
mp 373 2754 24125
intro 24126
dne 24127
intro 24128
gen 24129
gen 24130
gen 24131
mp 382 24101 24132
intro 24133
+ 21599 1
= 24135 69
imp 24136 89
all 24137
imp 24138 89
= 328 21599
imp 24140 89
all 24141
imp 24142 89
= 24135 5
imp 24144 89
all 24145
imp 24146 89
imp 24147 361
imp 24143 24148
spec 9204 21599 9205
spec 24149 59 24150
= 51 21599
imp 3536 361
spec 125 51 2754
spec 24153 21599 24154
= 1 21599
refl 21599
law 24157
subst 24156 21599 51 21614 24158
mp 24152 24155 24159
mp 24143 24151 24160
= 24135 163
imp 24162 89
all 24163
imp 24164 89
imp 361 24165
imp 602 24166
= 19186 1861
imp 24168 89
all 24169
imp 24170 89
imp 123 24171
imp 473 24172
all 24173
spec 19201 5 19202
spec 24174 51 24175
spec 24167 1 24176
mp 332 24177 2754
mp 361 24178 2754
mp 24139 24161 24179
intro 24180
intro 24181
gen 24182
gen 24183
mp 369 24134 24184
intro 24185
gen 9572
mp 357 24186 24187
intro 24188
imp 2663 89
spec 224 5 21327
mp 219 24191 11175
spec 24060 1 24061
subst 2663 1 5 2754 5706
mp 119 24193 24194
mp 123 2754 24195
intro 24196
mp 24190 24192 24197
intro 24198
gen 24199
gen 24200
mp 352 24189 24201
intro 24202
+ 22106 1
= 24204 163
imp 24205 89
all 24206
imp 24207 89
= 334 22106
imp 24209 89
all 24210
imp 24211 89
= 1216 17316
imp 24213 89
all 24214
imp 24215 89
+ 17316 1
= 24217 5
imp 24218 89
all 24219
imp 24220 89
= 1216 5
imp 24222 89
all 24223
imp 24224 89
imp 24221 24225
imp 24216 24226
= 13997 17
imp 24228 89
all 24229
imp 24230 89
= 13997 5
imp 24232 89
all 24233
imp 24234 89
imp 123 24235
imp 24231 24236
all 24237
spec 140 21440 2754
spec 24238 9291 24239
spec 24227 70 24240
+ 161 51
+ 24242 1
= 24243 22106
imp 24244 89
all 24245
imp 24246 89
= 334 24242
imp 24248 89
all 24249
imp 24250 89
+ 1214 51
= 1216 24252
imp 24253 89
all 24254
imp 24255 89
+ 24252 1
= 24257 5
imp 24258 89
all 24259
imp 24260 89
imp 24261 24225
imp 24256 24262
+ 163 51
spec 24238 24264 24239
spec 24263 9291 24265
= 21440 24264
= 333 1
imp 24268 24225
spec 125 21440 2754
spec 24269 24264 24270
= 1 24242
= 24242 1
spec 22295 51 22296
= 24242 15568
refl 24264
law 24276
subst 24275 163 2487 13406 24277
subst 24273 21646 21460 24274 24278
subst 24272 24264 21460 24279 24277
s 2487
+ 2078 51
= 1 24282
= 24282 1
+ 2078 0
s 24285
= 24286 208
add0 2487
law 24288
refl 21652
law 24290
subst 24287 21651 2487 24289 24291
addS 2487 0
law 24293
subst 24284 21652 24281 24292 24294
refl 21646
law 24296
subst 24283 21646 24281 24295 24297
= 333 208
refl 21440
law 24300
subst 24299 163 2487 13406 24301
subst 24268 24281 21646 24298 24302
subst 24268 21646 21460 24274 24303
subst 24268 21460 24264 24280 24304
mp 24267 24271 24305
mp 24251 24266 24306
+ 161 17
+ 24308 1
= 24309 22106
imp 24310 89
all 24311
imp 24312 89
= 24243 24308
imp 24314 89
all 24315
imp 24316 89
+ 1214 127
= 24257 24318
imp 24319 89
all 24320
imp 24321 89
+ 24318 1
= 24323 5
imp 24324 89
all 24325
imp 24326 89
imp 24327 24261
imp 24322 24328
+ 4465 51
+ 24330 1
= 24331 17
imp 24332 89
all 24333
imp 24334 89
= 24331 5
imp 24336 89
all 24337
imp 24338 89
imp 123 24339
imp 24335 24340
all 24341
+ 163 5
spec 140 24264 2754
spec 24342 24343 24344
spec 24329 9291 24345
= 162 161
imp 24347 89
all 24348
imp 24349 89
+ 1214 1
= 24351 1214
imp 24352 89
all 24353
imp 24354 89
+ 1214 5
= 24257 24356
imp 24357 89
all 24358
imp 24359 89
imp 361 24360
imp 24355 24361
+ 4465 1
= 24363 4465
imp 24364 89
all 24365
imp 24366 89
+ 4465 17
+ 24368 1
+ 4465 5
= 24369 24370
imp 24371 89
all 24372
imp 24373 89
imp 123 24374
imp 24367 24375
all 24376
+ 4499 1
= 24378 127
imp 24379 89
all 24380
imp 24381 89
+ 4499 17
+ 24383 1
= 24384 150
imp 24385 89
all 24386
imp 24387 89
imp 123 24388
imp 24382 24389
all 24390
all 24391
spec 159 163 2754
spec 24392 163 24393
spec 24377 51 24394
spec 24362 5 24395
spec 107 163 2754
mp 24350 24396 24397
mp 332 24398 2754
mp 24317 24346 24399
= 24343 9291
= 24308 1
imp 24402 24327
spec 125 24343 2754
spec 24403 9291 24404
= 1 22106
subst 24406 9291 22419 22569 22567
+ 2487 5
spec 22295 5 22296
= 24308 42
refl 24343
law 24411
subst 24410 163 2487 13406 24412
subst 24402 24408 22419 24409 24413
subst 24402 22419 9291 24407 24414
mp 24401 24405 24415
mp 24313 24400 24416
mp 24247 24307 24417
mp 24212 24241 24418
= 2575 142
imp 24420 89
all 24421
imp 24422 89
= 24217 1861
imp 24424 89
all 24425
imp 24426 89
imp 136 24427
imp 24423 24428
= 2891 285
imp 24430 89
all 24431
imp 24432 89
= 18862 1829
imp 24434 89
all 24435
imp 24436 89
imp 123 24437
imp 24433 24438
all 24439
= 18934 163
imp 24441 89
all 24442
imp 24443 89
imp 123 24444
imp 13049 24445
all 24446
all 24447
spec 172 412 2754
spec 24448 17 24449
spec 24440 5 24450
spec 24429 1 24451
mp 327 24452 2754
mp 123 24453 2754
mp 24208 24419 24454
intro 24455
intro 24456
intro 24457
gen 24458
gen 24459
gen 24460
gen 24461
mp 345 24203 24462
intro 24463
= 51 258
imp 24465 89
all 24466
imp 24467 89
imp 24468 89
imp 256 24469
imp 24470 89
= 51 277
imp 24472 89
all 24473
imp 24474 89
imp 24475 89
imp 275 24476
imp 24477 89
s 7208
+ 24479 1
= 24480 291
imp 24481 89
all 24482
imp 24483 89
+ 296 7208
= 51 24485
imp 24486 89
all 24487
imp 24488 89
imp 24489 89
imp 24484 24490
imp 24491 89
imp 24478 24492
imp 269 24493
all 24494
all 24495
imp 24471 89
imp 24496 24497
imp 24498 89
imp 24499 89
imp 24471 24500
imp 24501 89
imp 24502 89
all 24503
imp 24504 89
spec 318 51 2754
s 21599
= 250 24507
imp 24508 89
all 24509
imp 24510 89
* 1 24507
+ 24512 51
= 51 24513
imp 24514 89
all 24515
imp 24516 89
imp 24517 89
imp 24511 24518
imp 24519 89
* 183 51
s 24521
= 7 24522
imp 24523 89
all 24524
imp 24525 89
* 1 24522
+ 24527 5
= 51 24528
imp 24529 89
all 24530
imp 24531 89
imp 24532 89
imp 24526 24533
imp 24534 89
+ 24281 1
* 289 51
s 24537
= 24536 24538
imp 24539 89
all 24540
imp 24541 89
* 1 24538
+ 24543 2487
= 51 24544
imp 24545 89
all 24546
imp 24547 89
imp 24548 89
imp 24542 24549
imp 24550 89
imp 24535 24551
imp 269 24552
all 24553
all 24554
imp 24520 89
imp 24555 24556
imp 24557 89
imp 24558 89
imp 24520 24559
imp 24560 89
spec 24503 51 2754
+ 249 0
= 24563 24507
spec 24509 0 2754
= 24563 1
+ 51 51
= 1 24507
= 24507 1
= 1 24567
= 24567 1
+ 51 0
s 24572
= 24573 208
add0 51
law 24575
refl 24573
law 24577
subst 24574 24572 51 24576 24578
addS 51 0
law 24580
subst 24571 24573 249 24579 24581
refl 24567
law 24583
subst 24570 24567 249 24582 24584
= 24507 208
refl 24507
law 24587
subst 24586 21599 51 21614 24588
subst 24569 249 24567 24585 24589
subst 24568 24507 24567 24590 24588
+ 24567 0
add0 24567
law 24593
= 24563 15574
refl 24563
law 24596
subst 24595 249 24567 24585 24597
subst 24566 24592 24567 24594 24598
subst 24566 24567 24507 24591 24599
mp 24564 24565 24600
intro 24601
mp 24511 2754 24602
* 0 24507
+ 24604 51
= 51 24605
spec 24515 0 2754
= 1 24605
= 24605 1
+ 0 51
spec 3 51 2754
= 24605 15568
= 24604 1
* 0 24567
spec 49 24567 2754
= 24604 48
refl 24604
law 24617
subst 24616 24507 24567 24590 24618
subst 24613 24614 0 24615 24619
refl 24605
law 24621
subst 24612 24604 0 24620 24622
subst 24609 24610 51 24611 24623
subst 24608 24605 51 24624 24622
mp 24606 24607 24625
intro 24626
mp 24517 24603 24627
intro 24628
mp 24520 2754 24629
mp 24555 2754 17703
mp 24520 24631 24629
intro 24632
mp 24558 24630 24633
intro 24634
mp 24561 24562 24635
intro 24636
mp 24505 24506 24637
intro 24638
gen 24639
mp 321 24464 24640
intro 24641
+ 5123 1
= 24643 15571
imp 24644 89
all 24645
imp 24646 89
= 10934 18
imp 24648 89
all 24649
imp 24650 89
imp 24651 1388
all 24652
spec 181 5 2754
spec 24653 1 24654
spec 179 51 24655
= 184 15571
imp 24657 89
all 24658
imp 24659 89
= 24643 183
imp 24661 89
all 24662
imp 24663 89
+ 5128 1
= 24665 412
imp 24666 89
all 24667
imp 24668 89
= 24665 5
imp 24670 89
all 24671
imp 24672 89
imp 8337 24673
imp 24669 24674
+ 3994 1
= 24676 17
imp 24677 89
all 24678
imp 24679 89
= 24676 5
imp 24681 89
all 24682
imp 24683 89
imp 123 24684
imp 24680 24685
all 24686
spec 140 15571 2754
spec 24687 6 24688
spec 24675 15568 24689
= 15571 6
imp 22031 24673
spec 125 15571 2754
spec 24692 6 24693
subst 23779 6 3981 22042 23781
subst 22031 3981 6 24695 22029
mp 24691 24694 24696
mp 24664 24690 24697
= 7 15571
imp 24699 89
all 24700
imp 24701 89
imp 201 8337
imp 9264 24703
spec 14818 208 14819
spec 24704 15568 24705
mp 188 24706 2754
= 208 15568
spec 15563 15568 15564
subst 15572 15568 328 15570 15587
subst 15562 328 15568 24710 15596
mp 24708 24709 24711
mp 24702 24707 24712
mp 24660 24698 24713
mp 24647 24656 24714
intro 24715
gen 24716
gen 24717
mp 248 24642 24718
intro 24719
imp 132 89
= 236 235
= 235 13377
imp 24723 8386
imp 22003 24724
= 13377 236
imp 24726 1635
imp 1388 24727
all 24728
spec 241 5 2754
spec 24729 17 24730
spec 24725 1 24731
imp 23904 477
spec 221 17 2754
spec 24733 5 24734
mp 24721 24735 2754
mp 488 24732 24736
* 127 6
= 1 24738
refl 235
law 24740
subst 24739 235 236 2754 24741
mp 24722 24737 24742
subst 1707 5 17 24743 3549
mp 37 2754 24744
intro 24745
= 13377 235
imp 24747 14513
imp 147 24748
* 142 208
= 24750 236
imp 24751 9003
imp 10953 24752
all 24753
spec 241 17 2754
spec 24754 5 24755
spec 24749 1 24756
mp 132 24757 2754
mp 237 24758 2754
mp 37 2754 24759
intro 24760
mp 24721 24746 24761
intro 24762
dne 24763
intro 24764
gen 24765
gen 24766
gen 24767
mp 245 24720 24768
intro 24769
= 23209 0
= 142 143
= 1 4001
refl 5133
law 24774
subst 24773 5133 127 8732 24775
subst 24772 0 1 9544 24776
subst 11045 128 17 2754 24777
intro 24778
= 23775 0
= 20223 0
imp 24781 206
spec 233 64 2754
spec 24782 1 24783
+ 7165 5
= 24785 1
= 1 23913
mulS 1 5
law 24788
refl 23209
law 24790
subst 24787 23209 23775 24789 24791
subst 24786 23209 0 2754 24792
mp 24780 24784 24793
mp 206 24779 24794
intro 24795
+ 24738 23209
+ 24738 0
= 24797 24798
+ 1 23913
= 24800 15574
= 23913 0
imp 24801 24802
+ 1 23918
= 24804 13
= 23918 5
imp 24805 24806
all 24807
spec 46 23209 2754
spec 24808 0 24809
spec 24803 24738 24810
* 142 183
+ 24812 23913
= 24813 1
* 128 6
* 10800 183
= 24816 1
* 17 6
* 127 183
= 24819 1
+ 24812 0
= 1 24821
add0 24738
law 24823
refl 24798
law 24825
subst 24822 24798 24738 24824 24826
= 1 24812
refl 24738
law 24829
subst 24828 24738 24818 2754 24830
subst 24820 24738 24798 24827 24831
* 1 183
= 24816 24833
refl 24815
law 24835
subst 24834 128 17 2754 24836
subst 24817 24818 24798 24832 24837
+ 2487 127
+ 64 24839
+ 1 24840
= 1 24816
* 5124 3981
+ 5 142
* 24844 5116
= 24845 1
+ 1 64
+ 24847 24839
+ 22272 1
+ 5 20223
= 24849 24850
spec 22 64 19593
spec 24851 24839 24852
* 1 3981
* 127 3981
+ 24854 24855
* 5 5116
* 142 5116
+ 24857 24858
= 24859 1
+ 24847 24855
+ 22272 24858
= 24862 24849
= 24858 1
+ 127 2487
spec 10056 2487 10057
+ 20386 163
+ 7732 161
= 24868 1
+ 127 163
+ 142 161
= 24871 143
refl 24870
law 24873
subst 24872 163 2487 13406 24874
= 24868 22557
spec 53 127 2754
refl 24867
law 24878
subst 24876 20386 127 24877 24879
subst 24869 24870 24865 24875 24880
* 142 328
+ 7732 1006
= 24882 24883
spec 22342 51 22343
spec 24884 5 24885
subst 24864 24867 24865 24881 24886
subst 24864 24865 24839 24866 24887
refl 24861
law 24889
subst 24863 24855 24839 24888 24890
+ 1 24858
= 24859 24892
= 24857 1
+ 52 64
+ 19642 7165
+ 1 7165
= 24896 24897
refl 24895
law 24899
subst 24898 52 1 19702 24900
spec 19709 5 19710
subst 24894 24895 24847 24901 24902
refl 24856
law 24904
subst 24893 24854 24847 24903 24905
subst 24860 24861 24848 24891 24906
* 24844 1
+ 59 1006
= 24908 24909
spec 79 127 19720
spec 24910 3981 24911
subst 24846 24856 24848 24907 24912
subst 24846 24848 24841 24853 24913
* 5124 6
* 24844 183
= 24916 24908
refl 24915
law 24918
subst 24917 6 3981 22042 24919
spec 10056 1 10057
subst 24834 128 5124 24921 24836
subst 24817 24915 24843 24920 24922
subst 24817 24843 24841 24914 24923
subst 24842 24815 24841 24924 24836
+ 24839 24847
+ 2078 142
+ 24927 22272
= 24928 1
+ 64 127
+ 1 24930
+ 2487 24931
+ 7165 142
+ 5 24933
+ 2078 24934
= 24935 1
+ 2487 24930
+ 1 24937
+ 2078 24933
+ 5 24939
= 24940 8
+ 2078 20223
+ 7165 21480
= 24942 24943
spec 22449 64 22450
spec 24944 127 24945
refl 24938
law 24947
subst 24941 24937 24840 24946 24948
spec 22449 1 22450
spec 21482 24930 24950
subst 24936 24938 24841 24949 24951
+ 127 24847
+ 2487 24953
+ 142 22272
+ 2078 24955
= 24956 21480
= 24955 1
+ 127 64
+ 1 24959
+ 142 7165
+ 5 24961
= 24962 8
spec 10056 64 10057
refl 24960
law 24965
subst 24963 24959 24930 24964 24966
spec 14163 64 19997
subst 24958 24960 24931 24967 24968
refl 24954
law 24970
subst 24957 24953 24931 24969 24971
+ 24927 1
+ 2078 143
= 24973 24974
+ 901 5
+ 24976 1
= 24977 22445
all 24978
spec 23 2487 2754
spec 24979 127 24980
spec 24975 24847 24981
subst 24929 24954 24932 24972 24982
subst 24929 24932 24841 24952 24983
+ 24839 23209
+ 24927 23913
= 24986 24973
= 23913 1
= 23913 59
subst 24989 6 3981 22042 24791
subst 24988 24854 24847 24903 24990
refl 24985
law 24992
subst 24987 23209 24847 24991 24993
= 24813 24800
= 24812 1
= 24812 1006
subst 24997 6 3981 22042 24830
subst 24996 24855 24839 24888 24998
refl 24797
law 25000
subst 24995 24738 24839 24999 25001
subst 24814 24985 24926 24994 25002
subst 24814 24926 24841 24984 25003
subst 24814 24841 24815 24925 25004
subst 24814 24815 24798 24838 25005
mp 24799 24811 25006
mp 24771 24796 25007
mp 14513 2754 25008
intro 25009
gen 25010
mp 131 2754 25011
intro 25012
dne 25013
intro 25014
intro 25015
gen 25016
gen 25017
gen 25018
mp 242 24770 25019
intro 25020
+ 5 208
= 25022 0
= 208 0
imp 25023 25024
imp 232 25025
all 25026
= 15574 0
imp 25028 1493
ind 232
mp 25029 25030 9540
= 9 0
nz 8
law 25033
s 18
= 25035 1
+ 17 6
= 1 25037
addS 5 1
law 25039
refl 25022
law 25041
subst 25038 25022 9 25040 25042
subst 25036 25022 0 2754 25043
mp 25032 25034 25044
intro 25045
dne 25046
intro 25047
intro 25048
gen 25049
mp 25027 25031 25050
gen 25051
mp 234 25021 25052
intro 25053
spec 14818 1 14819
spec 8339 5 25055
spec 16631 1 16632
mp 123 25057 2754
mp 202 25058 2754
mp 201 25056 25059
mp 219 25060 2754
mp 17684 17685 25061
intro 25062
dne 25063
intro 25064
intro 25065
gen 25066
gen 25067
mp 230 25054 25068
intro 25069
mp 207 23524 2754
spec 325 1 2754
+ 322 5
= 25073 1
= 1 148
refl 150
law 25076
subst 25075 150 17 2754 25077
subst 1744 17 150 25078 9580
= 25073 143
+ 51 5124
+ 127 208
+ 142 6
= 1 25083
= 25083 1
+ 142 3981
= 25086 1
+ 51 10800
= 25088 328
refl 14159
law 25090
subst 25089 128 5124 24921 25091
+ 142 328
+ 51 143
= 25093 25094
spec 19989 51 19990
spec 25095 1 25096
subst 25087 14159 25081 25092 25097
= 25083 143
refl 25082
law 25100
subst 25099 208 328 15596 25101
subst 25085 14158 25081 25098 25102
subst 25084 25082 25081 25103 25101
+ 14131 1
+ 3957 5
= 25106 1
+ 3957 1
= 25108 25094
spec 21495 127 21496
spec 25109 1 25110
subst 25107 14159 25081 25092 25111
= 25073 13
refl 769
law 25114
subst 25113 412 14131 20546 25115
subst 25074 25105 25081 25112 25116
subst 25074 25081 25082 25104 25117
subst 25080 208 5 11419 25118
subst 25074 150 17 25079 25119
mp 8330 25072 25120
intro 25121
mp 327 2754 25122
intro 25123
gen 25124
mp 211 25071 25125
intro 25126
dne 25127
mp 8333 2754 25128
intro 25129
= 127 128
subst 25131 0 1 9544 13933
subst 3948 25 5 2754 25132
mp 37 2754 25133
intro 25134
dne 25135
mp 8333 2754 25136
intro 25137
mp 207 25130 25138
intro 25139
dne 25140
mp 8333 2754 25141
intro 25142
gen 25143
mp 122 2754 25144
intro 25145
dne 25146
intro 25147
intro 25148
gen 25149
gen 25150
mp 226 25070 25151
intro 25152
imp 201 89
= 8 183
imp 25155 89
all 25156
imp 25157 89
imp 25154 25158
all 25159
imp 221 25160
all 25161
imp 112 89
imp 25163 1717
all 25164
ind 221
mp 112 2754 9479
intro 25167
dne 25168
intro 25169
gen 25170
mp 25165 25166 25171
spec 190 1 2754
spec 189 17 25173
spec 24733 1 2754
imp 739 9227
spec 190 17 2754
spec 25176 1 25177
mp 136 25178 2754
subst 9199 208 5 11419 25179
mp 8333 2754 25180
intro 25181
mp 401 25175 25182
mp 393 25174 25183
subst 23900 208 5 11419 25184
mp 8237 2754 25185
intro 25186
gen 25187
mp 211 25071 25188
intro 25189
dne 25190
mp 25158 2754 25191
intro 25192
spec 112 6 2754
subst 23834 0 1 9544 25194
mp 25158 2754 25195
intro 25196
mp 207 25193 25197
intro 25198
dne 25199
intro 25200
gen 25201
intro 25202
gen 25203
mp 25162 25172 25204
mp 222 25153 25205
intro 25206
imp 25024 89
= 6 208
imp 25209 89
all 25210
imp 25211 89
imp 25208 25212
imp 213 25213
all 25214
= 0 208
imp 25216 89
all 25217
imp 25218 89
imp 1506 25219
ind 213
dne 12526
intro 25222
mp 25220 25221 25223
= 208 208
spec 25210 1 2754
refl 208
law 25227
mp 25225 25226 25228
intro 25229
intro 25230
intro 25231
gen 25232
mp 25215 25224 25233
mp 214 25207 25234
intro 25235
mp 201 25056 2754
spec 124 5 11724
subst 1707 5 1 2754 3549
mp 2663 25238 25239
mp 219 25237 25240
mp 17684 17685 25241
intro 25242
intro 25243
gen 25244
gen 25245
mp 205 25236 25246
intro 25247
nz 1
law 25249
= 25022 9972
+ 1 6
= 25252 15574
= 6 0
imp 25253 25254
+ 1 183
= 25256 13
= 183 5
imp 25257 25258
all 25259
spec 46 208 2754
spec 25260 0 25261
spec 25255 5 25262
= 25037 1
= 1 5131
refl 9972
law 25266
subst 25265 9972 5 9974 25267
subst 22013 5 9972 25268 2754
+ 17 3981
= 25270 1
+ 17 328
= 25272 22022
spec 19833 51 19834
spec 25273 1 25274
subst 25271 20997 22010 22020 25275
= 25037 25
subst 25277 208 328 15596 25042
subst 25264 20996 22010 25276 25278
subst 25264 22010 7 22047 25279
subst 25264 7 9972 25269 25280
mp 25251 25263 25281
mp 25024 25250 25282
mp 89 2754 25283
intro 25284
gen 25285
mp 194 2754 25286
intro 25287
dne 25288
intro 25289
gen 25290
mp 197 25248 25291
intro 25292
spec 9262 1 2754
+ 412 5
= 25295 208
= 1 150
refl 25
law 25298
subst 25297 25 5 2754 25299
subst 1707 5 25 25300 3549
= 25295 1
+ 51 42
s 25
s 150
= 1 25305
= 25305 1
+ 42 51
+ 10426 51
= 25309 1
+ 1 5116
spec 20998 17 21000
+ 1 5123
+ 5 5128
= 25314 8
refl 25313
law 25316
subst 25315 5123 5116 5127 25317
+ 10426 1
= 25319 19831
spec 22 17 19593
spec 25320 51 25321
subst 25310 25313 25311 25318 25322
subst 25310 25311 25303 25312 25323
s 42
= 1 25309
+ 42 0
s 25327
+ 10426 0
s 25329
= 25330 208
add0 42
law 25332
refl 25328
law 25334
subst 25331 25327 42 25333 25335
addS 42 0
law 25337
subst 25310 25328 25325 25336 25338
refl 25308
law 25340
subst 25326 25308 25325 25339 25341
= 25305 208
refl 25304
law 25344
subst 25343 25 42 10461 25345
subst 25307 25325 25308 25342 25346
subst 25307 25308 25303 25324 25347
subst 25306 25304 25303 25348 25345
+ 14131 5
= 25350 1
+ 51 150
= 25352 328
refl 22022
law 25354
subst 25353 25 42 10461 25355
= 25105 14159
spec 21495 17 21496
spec 25357 1 25358
subst 25351 22022 25303 25356 25359
= 25295 13
refl 184
law 25362
subst 25361 183 5116 5147 25363
subst 25302 22021 25303 25360 25364
subst 25302 25303 25304 25349 25365
subst 25296 25 5 25301 25366
mp 185 25294 25367
intro 25368
mp 9264 2754 25369
intro 25370
gen 25371
mp 122 2754 25372
intro 25373
dne 25374
intro 25375
gen 25376
gen 25377
mp 191 25293 25378
intro 25379
spec 145 1 2754
+ 128 5
= 25382 18
= 10934 128
= 10800 127
imp 25384 25385
= 17180 8
= 17179 5
imp 25387 25388
all 25389
spec 40 128 2754
spec 25390 17 25391
spec 25386 5 25392
+ 10800 17
= 25394 1
+ 1 10426
+ 148 5
= 1 25397
= 25397 1
+ 10719 5
= 25400 1
+ 5 5124
spec 32 127 19849
+ 17 10800
= 25404 25
refl 19831
law 25406
subst 25405 128 5124 24921 25407
+ 10719 1
+ 17 143
= 25409 25410
spec 19551 127 19552
spec 25411 1 25412
subst 25401 19831 25402 25408 25413
subst 25401 25402 25396 25403 25414
= 25397 13
refl 174
law 25417
subst 25416 150 10426 10744 25418
subst 25399 25319 25396 25415 25419
subst 25398 174 25396 25420 25418
+ 5124 5
+ 24844 17
= 25423 1
+ 1 150
+ 5 148
= 25426 8
refl 25425
law 25428
subst 25427 150 10426 10744 25429
+ 24844 1
= 25431 14162
spec 22 127 19593
spec 25432 5 25433
subst 25424 25425 25396 25430 25434
= 25394 42
refl 25382
law 25437
subst 25436 128 5124 24921 25438
subst 25395 25422 25396 25435 25439
subst 25395 25396 174 25421 25440
subst 25395 174 18 2754 25441
mp 25383 25393 25442
mp 129 25381 25443
intro 25444
mp 147 2754 25445
intro 25446
gen 25447
mp 177 2754 25448
intro 25449
dne 25450
intro 25451
gen 25452
gen 25453
gen 25454
mp 182 25380 25455
intro 25456
= 24351 161
imp 25458 89
all 25459
imp 25460 89
= 24363 1214
imp 25462 89
all 25463
imp 25464 89
+ 2487 1006
+ 1214 25466
= 25467 161
spec 25463 25466 2754
+ 2078 64
+ 4465 25470
= 25471 1150
= 1 6335
refl 584
law 25474
subst 25473 584 142 2754 25475
subst 2789 142 584 25476 9385
* 6335 5
+ 2078 25478
+ 4465 25479
* 6335 1
= 25480 25481
= 1 10800
refl 128
law 25484
subst 25483 128 17 2754 25485
subst 1744 17 128 25486 9580
= 25480 1
+ 2487 901
+ 5736 25489
+ 64 25490
* 584 128
* 6335 10800
= 1 25493
= 25493 1
+ 5 285
* 25496 5124
+ 17 621
* 25498 24844
= 25499 1
+ 64 2487
+ 5736 901
+ 25501 25502
+ 7165 2078
+ 1049 5453
+ 25504 25505
= 25506 1
+ 2487 25502
+ 64 25508
+ 2078 25505
+ 7165 25510
= 25511 20223
+ 2078 19522
+ 1049 21480
= 25513 25514
spec 22449 5736 22450
spec 25515 901 25516
refl 25509
law 25518
subst 25512 25508 25490 25517 25519
+ 25504 1
= 25521 24943
spec 20333 2487 20334
spec 25522 25502 25523
subst 25507 25509 25491 25520 25524
* 5 5124
* 285 5124
+ 25526 25527
* 17 24844
* 621 24844
+ 25529 25530
= 25531 1
+ 25501 25527
+ 25504 25530
= 25534 25521
= 25530 1
+ 1342 1214
+ 8004 4465
= 25538 1
+ 5736 1214
+ 1049 4465
= 25541 19522
spec 20058 127 20059
refl 25540
law 25544
subst 25542 1214 901 25543 25545
+ 1 4465
= 25538 25547
refl 25537
law 25549
subst 25548 1342 5736 20060 25550
subst 25539 25540 25502 25546 25551
* 621 8
+ 8004 1579
= 25553 25554
spec 11226 1 11227
spec 25555 127 25556
subst 25536 25537 25502 25552 25557
refl 25533
law 25559
subst 25535 25527 25502 25558 25560
+ 1 25530
= 25531 25562
= 25529 1
+ 59 2487
+ 69 2078
= 25566 22294
refl 25565
law 25568
subst 25567 59 64 7178 25569
spec 19658 1 19659
spec 72 127 25571
subst 25564 25565 25501 25570 25572
refl 25528
law 25574
subst 25563 25526 25501 25573 25575
subst 25532 25533 25503 25561 25576
* 25498 1
+ 70 1579
= 25578 25579
* 150 1
+ 370 59
= 25581 25582
all 25583
spec 80 5 2754
spec 25584 285 25585
spec 25580 5124 25586
subst 25500 25528 25503 25577 25587
subst 25500 25503 25491 25525 25588
* 25496 128
* 25498 10800
= 25591 25578
refl 25590
law 25593
subst 25592 128 5124 24921 25594
* 1 10800
= 25493 25596
spec 3964 5 3965
refl 25492
law 25599
subst 25597 584 25496 25598 25600
subst 25495 25590 25497 25595 25601
subst 25495 25497 25491 25589 25602
subst 25494 25492 25491 25603 25600
+ 5736 2487
+ 64 25605
+ 901 25606
+ 1049 2078
+ 7165 25608
+ 5453 25609
= 25610 1
+ 901 25605
+ 64 25612
+ 5453 25608
+ 7165 25614
= 25615 20223
= 25614 1
+ 901 2487
+ 5736 25618
+ 5453 2078
+ 1049 25620
= 25621 19522
+ 5453 1
+ 1 5453
= 25623 25624
spec 15 901 2754
spec 25625 2487 25626
refl 25619
law 25628
subst 25622 25618 25489 25627 25629
+ 5453 19522
+ 1049 25623
= 25631 25632
+ 7955 8
+ 7955 1
+ 5 25635
= 25634 25636
all 25637
spec 34 901 2754
spec 25638 5736 25639
spec 25633 2487 25640
subst 25617 25619 25490 25630 25641
refl 25613
law 25643
subst 25616 25612 25490 25642 25644
+ 5453 20223
+ 7165 25623
= 25646 25647
spec 25638 64 25639
spec 25648 25605 25649
subst 25611 25613 25491 25645 25650
* 584 1
+ 2487 25652
+ 901 25653
+ 5453 25479
= 25655 25623
= 25479 1
+ 64 5736
+ 2487 25658
+ 7165 1049
+ 2078 25660
= 25661 1
+ 2487 5736
+ 64 25663
+ 2078 1049
+ 7165 25665
= 25666 20223
spec 22295 5736 22296
refl 25664
law 25669
subst 25667 25663 25605 25668 25670
spec 24944 5736 24945
subst 25662 25664 25606 25671 25672
= 25479 21480
= 25478 1
* 25496 1
* 25498 5
= 25677 1
+ 59 1342
+ 69 8004
= 25680 1
+ 64 1342
+ 7165 8004
= 25683 20223
refl 25682
law 25685
subst 25684 1342 5736 20060 25686
= 25680 11195
refl 25679
law 25689
subst 25688 59 64 7178 25690
subst 25681 25682 25658 25687 25691
spec 25580 1 25586
subst 25678 25679 25658 25692 25693
= 25478 64
refl 25652
law 25696
subst 25695 584 25496 25598 25697
subst 25675 25676 25658 25694 25698
refl 25653
law 25700
subst 25674 25652 25658 25699 25701
subst 25657 25659 25606 25673 25702
refl 25654
law 25704
subst 25656 25653 25606 25703 25705
+ 1 25479
= 25480 25707
+ 1214 25653
refl 25709
law 25710
subst 25708 1214 901 25543 25711
subst 25488 25654 25607 25706 25712
subst 25488 25607 25491 25651 25713
subst 25488 25491 25492 25604 25714
subst 25482 128 17 25487 25715
subst 25472 584 142 25477 25716
mp 25468 25469 25717
intro 25718
mp 25465 2754 25719
intro 25720
gen 25721
mp 131 2754 25722
intro 25723
dne 25724
mp 25461 2754 25725
intro 25726
gen 25727
mp 146 2754 25728
intro 25729
dne 25730
intro 25731
intro 25732
gen 25733
gen 25734
gen 25735
gen 25736
mp 173 25457 25737
intro 25738
+ 14123 1
= 25740 148
imp 25741 89
all 25742
imp 25743 89
+ 1217 1
= 25745 14123
imp 25746 89
all 25747
imp 25748 89
+ 14123 8
= 25750 148
spec 25747 8 2754
+ 1217 18
= 25753 5124
+ 6335 1
= 25753 25755
= 25753 1
+ 5 14154
+ 1 25758
+ 584 128
+ 6335 10800
= 1 25761
= 25761 1
+ 25496 5124
+ 25498 24844
= 25765 1
+ 1 14154
+ 5 25767
spec 32 14154 19849
+ 285 5124
+ 5 25770
+ 621 24844
+ 17 25772
= 25773 25
= 25772 1
+ 1 14123
+ 5 1217
= 25777 8
spec 3964 127 3965
refl 25776
law 25780
subst 25778 14123 14154 25779 25781
+ 628 8
+ 5 2178
= 25783 25784
all 25785
spec 34 285 2754
spec 25786 1 25787
spec 10417 127 25788
subst 25775 25776 25767 25782 25789
refl 25771
law 25791
subst 25774 25770 25767 25790 25792
+ 25498 1
+ 17 1528
= 25794 25795
spec 19551 285 19552
spec 25796 5124 25797
subst 25766 25771 25768 25793 25798
subst 25766 25768 25759 25769 25799
+ 25496 128
+ 25498 10800
= 25802 25794
refl 25801
law 25804
subst 25803 128 5124 24921 25805
+ 1 10800
= 25761 25807
refl 25760
law 25809
subst 25808 584 25496 25598 25810
subst 25763 25801 25764 25806 25811
subst 25763 25764 25759 25800 25812
subst 25762 25760 25759 25813 25810
+ 14154 13
+ 142 621
+ 25816 10871
= 25817 1
+ 1 25496
+ 127 25819
+ 5 25498
+ 142 25821
= 25822 1
+ 127 25496
+ 1 25824
+ 142 25498
+ 5 25826
= 25827 8
+ 142 25
= 25829 25410
spec 19989 5 19990
spec 25830 285 25831
refl 25825
law 25833
subst 25828 25824 25758 25832 25834
spec 14163 25496 19997
subst 25823 25825 25759 25835 25836
+ 285 13
+ 127 25838
+ 621 10871
+ 142 25840
= 25841 143
= 25840 1
+ 1 584
+ 5 6335
= 25845 8
refl 25844
law 25847
subst 25846 584 25496 25598 25848
spec 10417 5 25788
subst 25843 25844 25819 25849 25850
refl 25839
law 25852
subst 25842 25838 25819 25851 25853
+ 25816 1
+ 142 1528
= 25855 25856
= 10945 19986
all 25858
spec 23 127 2754
spec 25859 285 25860
spec 25857 13 25861
subst 25818 25839 25820 25854 25862
subst 25818 25820 25759 25837 25863
+ 14154 8
+ 25816 18
= 25866 25855
refl 25865
law 25868
subst 25867 8 13 10897 25869
+ 1 18
= 25753 25871
refl 25750
law 25873
subst 25872 14123 14154 25779 25874
subst 25757 25865 25815 25870 25875
subst 25757 25815 25759 25864 25876
subst 25757 25759 25760 25814 25877
subst 25756 128 17 25487 25878
subst 25754 584 142 25477 25879
mp 25751 25752 25880
intro 25881
mp 25749 2754 25882
intro 25883
gen 25884
mp 131 2754 25885
intro 25886
dne 25887
mp 25744 2754 25888
intro 25889
gen 25890
mp 146 2754 25891
intro 25892
dne 25893
intro 25894
intro 25895
gen 25896
gen 25897
gen 25898
gen 25899
mp 160 25739 25900
intro 25901
= 14161 17
spec 9245 8 2754
+ 285 18
= 25905 1
= 25905 13
= 1 17179
subst 25908 10800 127 2754 17297
subst 5030 127 10800 25909 5109
+ 1 24844
+ 17179 5
= 1 25912
= 25912 1
+ 17461 5
= 25915 1
+ 5 9372
spec 32 142 19849
+ 17 584
= 25919 25
spec 3995 1 3996
refl 14162
law 25922
subst 25920 143 9372 25921 25923
+ 17461 1
+ 17 1403
= 25925 25926
spec 19551 142 19552
spec 25927 1 25928
subst 25916 14162 25917 25924 25929
subst 25916 25917 25911 25918 25930
= 25912 13
spec 3995 5 3996
refl 10934
law 25934
subst 25932 10800 24844 25933 25935
subst 25914 25431 25911 25931 25936
subst 25913 10934 25911 25937 25935
+ 142 13
+ 285 10871
= 25940 1
+ 5 17179
= 25942 8
refl 25807
law 25944
subst 25943 10800 24844 25933 25945
spec 10418 1 10419
spec 19988 5 25947
subst 25941 25807 25911 25946 25948
= 25905 1403
refl 14161
law 25951
subst 25950 8 13 10897 25952
subst 25906 25939 25911 25949 25953
subst 25906 25911 10934 25938 25954
subst 25907 10800 127 25910 25955
subst 25906 128 17 25487 25956
mp 25903 25904 25957
intro 25958
mp 9247 2754 25959
intro 25960
gen 25961
mp 131 2754 25962
intro 25963
dne 25964
mp 1388 2754 25965
intro 25966
gen 25967
mp 131 2754 25968
intro 25969
dne 25970
intro 25971
intro 25972
gen 25973
gen 25974
gen 25975
mp 141 25902 25976
intro 25977
= 9972 1
spec 121 0 2754
= 5131 1
subst 25981 5 1 2754 9974
mp 25979 25980 25982
intro 25983
intro 25984
gen 25985
gen 25986
mp 126 25978 25987
intro 25988
= 15568 208
spec 115 51 2754
= 1 6
subst 25992 208 328 15596 25228
subst 15573 328 208 25993 15570
mp 25990 25991 25994
intro 25995
gen 25996
mp 118 25989 25997
intro 25998
spec 110 1 2754
mp 3 26000 8931
intro 26001
gen 26002
mp 113 25999 26003
intro 26004
= 15574 1
spec 105 0 2754
mp 26006 26007 15579
intro 26008
gen 26009
mp 108 26005 26010
intro 26011
= 5120 0
spec 100 0 2754
mp 26013 26014 5359
intro 26015
gen 26016
mp 103 26012 26017
intro 26018
spec 95 1 2754
mp 56 26020 15493
intro 26021
gen 26022
mp 98 26019 26023
intro 26024
spec 90 51 2754
mp 53 26026 19702
intro 26027
gen 26028
mp 93 26025 26029
intro 26030
* 69 208
* 17 236
= 26032 26033
imp 84 26034
all 26035
* 59 0
* 5 5120
= 26037 26038
ind 84
* 69 0
= 26041 1
= 8721 70
= 1 2501
refl 5120
law 26045
subst 26044 5120 0 5359 26046
refl 2501
law 26048
subst 26043 0 5120 26047 26049
= 1 8721
mul0 5
law 26052
subst 26051 2501 0 26053 26049
subst 4770 2501 26038 26050 26054
mul0 59
law 26056
subst 26042 0 26038 26055 26057
mp 26039 26040 26058
* 462 6
= 26060 1
+ 82 69
* 462 5
+ 26063 462
= 26064 1
+ 83 69
+ 22690 462
= 26067 1
+ 59 5
* 17 26069
+ 69 17
* 127 26071
= 26072 370
= 1 24818
mulS 5 1
law 26075
refl 236
law 26077
subst 26074 236 26069 26076 26078
refl 26070
law 26080
subst 26073 26069 236 26079 26081
= 1 26072
* 127 1730
+ 22690 370
= 26084 26085
spec 20398 59 20399
spec 26086 5 26087
subst 26083 26070 26066 26088 26081
subst 26068 26070 26033 26082 26089
= 26064 21822
refl 26062
law 26092
subst 26091 82 83 2754 26093
subst 26065 26066 26033 26090 26094
mulS 69 1
law 26096
subst 26061 26062 26033 26095 26097
intro 26098
gen 26099
mp 26036 26059 26100
gen 26101
gen 26102
mp 87 26031 26103
intro 26104
* 2277 5
= 26106 1
* 1 18
* 5 2277
= 26109 1
+ 1438 64
+ 2487 7165
= 26112 1
+ 70 64
+ 163 7165
= 26115 8681
spec 66 1 2754
spec 65 5 26117
refl 26114
law 26119
subst 26116 64 59 26118 26120
= 26112 24897
spec 65 17 26117
refl 26111
law 26124
subst 26122 1438 70 26123 26125
subst 26113 26114 77 26121 26126
* 5 128
+ 2487 59
= 26128 26129
spec 73 17 19694
spec 26130 5 26131
subst 26110 26111 77 26127 26132
* 2277 1
* 1 2277
= 26134 26135
spec 66 18 2754
spec 26136 1 26137
subst 26107 26108 77 26133 26138
gen 26139
gen 26140
gen 26141
mp 81 26105 26142
intro 26143
* 17 25022
+ 69 235
= 26145 26146
imp 72 26147
all 26148
* 5 15574
+ 59 2501
= 26150 26151
ind 72
* 17 9972
= 26154 1
= 69 1
+ 59 0
+ 69 0
= 26158 1730
refl 26157
law 26160
subst 26159 0 2501 26054 26161
= 1 26158
add0 59
law 26164
subst 26163 26157 59 26165 26161
subst 26156 26157 26151 26162 26166
= 26154 70
refl 26150
law 26169
subst 26168 15574 1 15579 26170
subst 26155 59 26151 26167 26171
mp 26152 26153 26172
* 127 25037
= 26174 1
* 17 9
* 127 25035
= 26177 1
+ 68 17
* 127 18
+ 26180 127
= 26181 1
+ 71 17
+ 462 163
+ 26184 127
= 26185 1
+ 70 17
+ 69 26187
+ 163 127
+ 462 26189
= 26190 1924
mulS 17 1
law 26192
subst 24739 235 26187 26193 24741
refl 26188
law 26195
subst 26191 26187 235 26194 26196
+ 26184 1
+ 462 8681
= 26198 26199
+ 8984 1
+ 1955 8
= 26201 26202
all 26203
spec 23 69 2754
spec 26204 70 26205
spec 26200 17 26206
subst 26186 26188 26146 26197 26207
= 26181 5124
refl 26179
law 26210
subst 26209 68 71 2754 26211
subst 26182 26183 26146 26208 26212
mulS 17 8
law 26214
subst 26178 26179 26146 26213 26215
= 26174 370
refl 26145
law 26218
subst 26217 25022 9 25040 26219
subst 26175 26176 26146 26216 26220
intro 26221
gen 26222
mp 26149 26173 26223
gen 26224
gen 26225
mp 75 26144 26226
intro 26227
= 236 23542
imp 65 26229
all 26230
= 5120 48
ind 65
= 2501 1
subst 11848 48 0 11847 11850
subst 26234 0 48 26235 5359
mp 26232 26233 26236
= 24818 1
= 26071 1
+ 64 5
* 6 17
= 1 26241
spec 62 1 2754
spec 61 5 26243
refl 23542
law 26245
subst 26242 23542 26240 26244 26246
= 26071 42
refl 26069
law 26249
subst 26248 59 64 2754 26250
subst 26239 26240 23542 26247 26251
subst 26238 26069 23542 26252 26076
intro 26253
gen 26254
mp 26231 26237 26255
gen 26256
mp 67 26228 26257
intro 26258
* 6 208
+ 236 208
= 26260 26261
imp 61 26262
all 26263
+ 5120 0
= 23660 26265
ind 61
= 23664 1
+ 2501 0
= 1 26269
add0 5120
law 26271
refl 26265
law 26273
subst 26270 26265 5120 26272 26274
subst 4770 5120 26265 26275 26047
subst 26268 0 26265 26276 23668
mp 26266 26267 26277
* 183 6
= 26279 1
+ 9277 183
= 26281 1
+ 60 6
+ 69 5
+ 26284 183
= 26285 1
+ 60 5
s 26287
+ 26284 17
s 26289
= 26290 1
+ 26069 1
s 26292
+ 26071 5
s 26294
= 26295 1
+ 26069 208
+ 26071 6
= 26298 25252
refl 26297
law 26300
subst 26299 26069 236 26079 26301
= 1 26298
addS 26069 1
law 26304
subst 26303 26297 26293 26305 26301
subst 26296 26297 26261 26302 26306
= 26290 208
+ 26284 1
+ 1730 5
= 26309 26310
+ 554 1
+ 1924 5
= 26312 26313
all 26314
spec 29 59 2754
spec 26315 1 26316
spec 26311 5 26317
refl 26288
law 26319
subst 26308 26287 26292 26318 26320
subst 26291 26293 26261 26307 26321
addS 60 5
law 26323
subst 26286 26288 26261 26322 26324
= 26281 25256
subst 26326 58 60 2754 23788
subst 26282 26283 26261 26325 26327
mulS 6 1
law 26329
subst 26280 23786 26261 26328 26330
intro 26331
gen 26332
mp 26264 26278 26333
gen 26334
mp 63 26259 26335
intro 26336
* 51 208
= 26338 208
imp 56 26339
all 26340
* 51 0
= 26342 0
ind 56
mul0 51
law 26345
mp 26343 26344 26346
* 51 6
= 26348 1
+ 55 51
+ 251 51
= 26351 1
+ 55 0
s 26353
+ 251 0
s 26355
= 26356 1
subst 15589 55 1 2754 15591
= 26356 208
add0 55
law 26360
refl 26354
law 26362
subst 26359 26353 55 26361 26363
subst 26357 15558 208 26358 26364
addS 55 0
law 26366
subst 26352 26354 208 26365 26367
mulS 51 1
law 26369
subst 26349 26350 208 26368 26370
intro 26371
gen 26372
mp 26341 26347 26373
mp 57 26337 26374
intro 26375
= 19642 1
+ 5120 1
+ 2501 5
= 26379 1
= 26379 13
refl 26378
law 26382
subst 26381 5120 0 5359 26383
subst 26380 2 1 8931 26384
mulS 1 0
law 26386
subst 26377 26378 1 26385 26387
gen 26388
mp 54 26376 26389
intro 26390
* 0 208
= 26392 0
imp 49 26393
all 26394
* 0 0
= 26396 0
ind 49
mul0 0
law 26399
mp 26397 26398 26400
* 0 6
= 26402 1
+ 48 0
+ 8934 0
= 26405 1
add0 48
law 26407
subst 26406 48 0 2754 26408
mulS 0 1
law 26410
subst 26403 26404 0 26409 26411
intro 26412
gen 26413
mp 26395 26401 26414
mp 50 26391 26415
intro 26416
= 128 25
imp 26418 14513
= 143 8
imp 26420 9003
all 26421
spec 40 17 2754
spec 26422 5 26423
spec 26419 1 26424
= 150 1
= 10426 1
spec 14 5 15569
subst 26427 13 8 26428 2754
subst 26426 42 8 26429 10461
mp 36 26425 26430
intro 26431
gen 26432
gen 26433
gen 26434
mp 47 26417 26435
intro 26436
+ 17 208
= 26438 25022
imp 26439 37
imp 38 26440
all 26441
= 9972 15574
imp 26443 119
ind 38
subst 25981 15574 1 15579 2754
subst 1970 9972 1 26446 25268
intro 26447
mp 26444 26445 26448
= 25304 9
inj 25 8
law 26451
+ 127 6
= 26453 1
subst 26454 25022 9 25040 2754
= 1 26453
addS 17 1
law 26457
refl 26438
law 26459
subst 26456 26438 25304 26458 26460
subst 25307 26438 9 26455 26461
mp 26450 26452 26462
mp 36 2754 26463
intro 26464
intro 26465
gen 26466
mp 26442 26449 26467
gen 26468
gen 26469
mp 41 26437 26470
intro 26471
+ 127 18
= 26473 1
+ 2277 5
= 26475 1
+ 10871 1
+ 10998 1
= 26478 20250
spec 19551 17 19552
spec 26479 1 26480
= 26475 13
spec 5125 5 5126
refl 19
law 26484
subst 26482 18 10871 26483 26485
subst 26476 26477 31 26481 26486
= 1 26475
+ 2277 1
= 26489 20249
spec 14178 5 14179
spec 26490 1 26491
subst 26488 19 20 26492 26485
subst 26474 19 31 26487 26493
gen 26494
gen 26495
gen 26496
mp 35 26472 26497
intro 26498
+ 17 13
+ 150 17
= 1 26501
spec 14178 1 14179
spec 19550 5 26503
refl 26
law 26505
subst 26502 26 26500 26504 26506
= 26473 128
refl 20
law 26509
subst 26508 8 13 10897 26510
subst 26474 26500 26 26507 26511
subst 26476 20 26 26512 26492
gen 26513
gen 26514
gen 26515
mp 30 26499 26516
intro 26517
+ 18 208
+ 17 25022
= 26519 26520
imp 21 26521
all 26522
+ 8 0
+ 5 15574
= 26524 26525
ind 21
+ 18 0
= 26528 1
= 18 25
= 1 9972
refl 15574
law 26532
subst 26531 15574 1 15579 26533
refl 8
law 26535
subst 26530 1 15574 26534 26536
add0 8
law 26538
subst 26529 8 26525 26537 26539
mp 26526 26527 26540
+ 2277 6
= 26542 1
s 19
s 26475
= 26545 1
s 20
s 26473
= 26548 1
+ 17 9
+ 127 25035
= 26551 128
refl 26550
law 26553
subst 26552 9 25022 25043 26554
= 1 26551
addS 17 8
law 26557
subst 26556 26550 26547 26558 26554
subst 26549 26550 26520 26555 26559
= 26545 208
refl 26544
law 26562
subst 26561 19 20 2754 26563
subst 26546 26547 26520 26560 26564
addS 18 1
law 26566
subst 26543 26544 26520 26565 26567
intro 26568
gen 26569
mp 26523 26541 26570
gen 26571
gen 26572
mp 24 26518 26573
intro 26574
= 25022 22005
imp 14 26576
all 26577
= 15574 2
ind 14
= 1 10935
refl 2
law 26582
subst 26581 2 1 8931 26583
subst 25979 1 2 26584 15579
mp 26579 26580 26585
s 13
= 1 22008
spec 11 1 2754
spec 10 5 26589
subst 26588 22005 26587 26590 22053
= 25035 208
refl 9
law 26593
subst 26592 8 13 2754 26594
subst 25036 26587 22005 26591 26595
subst 25264 9 22005 26596 25040
intro 26597
gen 26598
mp 26578 26586 26599
gen 26600
mp 16 26575 26601
intro 26602
+ 6 208
s 25022
= 26604 26605
imp 10 26606
all 26607
+ 208 0
= 26609 15575
ind 10
+ 6 0
= 26612 1
subst 25209 1 15574 26534 25228
add0 208
law 26615
subst 26613 208 15575 26614 26616
mp 26610 26611 26617
+ 183 6
= 26619 1
s 7
s 22011
= 26622 1
s 9
s 25035
= 26625 208
refl 26624
law 26627
subst 26626 9 25022 25043 26628
= 26622 208
refl 26621
law 26631
subst 26630 7 9 2754 26632
subst 26623 26624 26605 26629 26633
addS 6 1
law 26635
subst 26620 26621 26605 26634 26636
intro 26637
gen 26638
mp 26608 26618 26639
gen 26640
mp 12 26603 26641
intro 26642
+ 0 208
= 26644 208
imp 3 26645
all 26646
+ 0 0
= 26648 0
ind 3
add0 0
law 26651
mp 26649 26650 26652
+ 0 6
= 26654 1
s 2
s 10935
= 26657 208
refl 26656
law 26659
subst 26658 2 1 2754 26660
addS 0 1
law 26662
subst 26655 26656 208 26661 26663
intro 26664
gen 26665
mp 26647 26653 26666
mp 4 26643 26667"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 16
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 9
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
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 16 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 9 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((n0 = n1) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n3) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = 0))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (((n0 = n1) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n3))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n3 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False))))))) → (n4 = 0))))))))))) :=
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
