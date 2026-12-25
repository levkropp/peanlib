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
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
s 1
s 5
v n0
+ 6 7
= 8 0
imp 9 3
all 10
imp 11 3
* 0 7
v n2
= 13 14
imp 15 3
all 16
imp 17 3
= 7 5
imp 19 3
= 7 0
imp 20 21
imp 18 22
all 23
imp 24 3
imp 12 25
imp 26 3
v n3
= 8 28
imp 29 3
all 30
imp 31 3
v n4
= 13 33
imp 34 3
all 35
imp 36 3
= 7 28
imp 20 38
imp 37 39
all 40
imp 41 3
imp 32 42
imp 43 3
+ 33 7
= 45 5
imp 46 3
all 47
imp 48 3
= 14 1
imp 49 50
= 33 1
imp 52 50
* 5 0
s 54
= 8 55
imp 56 3
all 57
imp 58 3
* 7 55
+ 60 5
= 14 61
imp 62 3
all 63
imp 64 3
imp 65 3
imp 59 66
imp 67 3
s 14
+ 69 7
v n8
= 70 71
imp 72 3
all 73
imp 74 3
s 0
+ 76 7
* 69 28
s 78
= 77 79
imp 80 3
all 81
imp 82 3
* 7 79
+ 84 0
= 33 85
imp 86 3
all 87
imp 88 3
imp 89 3
imp 83 90
imp 91 3
v n9
* 0 93
s 94
+ 95 7
s 69
* 97 28
s 98
= 96 99
imp 100 3
all 101
imp 102 3
* 7 99
+ 104 94
= 33 105
imp 106 3
all 107
imp 108 3
imp 109 3
imp 103 110
imp 111 3
imp 92 112
imp 75 113
all 114
all 115
s 28
+ 117 7
v n6
s 119
* 120 0
s 121
= 118 122
imp 123 3
all 124
imp 125 3
* 7 122
+ 127 28
= 14 128
imp 129 3
all 130
imp 131 3
imp 132 3
imp 126 133
imp 134 3
imp 135 3
imp 116 136
imp 137 3
imp 138 3
imp 68 139
imp 140 3
imp 141 3
all 142
imp 143 3
imp 144 3
all 145
imp 146 3
* 7 0
v n5
= 148 149
imp 150 3
imp 147 151
imp 152 3
imp 153 3
all 154
imp 155 3
= 8 33
imp 157 3
all 158
imp 159 3
imp 52 3
* 33 7
= 162 0
imp 163 3
all 164
imp 165 3
imp 166 3
imp 161 167
imp 160 168
imp 169 3
imp 156 170
imp 171 3
imp 172 3
imp 53 173
imp 174 3
imp 175 3
imp 51 176
imp 177 3
imp 178 3
all 179
imp 180 3
imp 44 181
imp 44 3
imp 183 2
imp 184 3
imp 182 185
imp 186 3
= 70 119
imp 188 3
all 189
imp 190 3
v n7
* 0 192
s 193
+ 194 7
= 195 99
imp 196 3
all 197
imp 198 3
+ 104 193
= 33 200
imp 201 3
all 202
imp 203 3
imp 204 3
imp 199 205
imp 206 3
imp 92 207
imp 191 208
all 209
all 210
s 33
* 212 0
s 213
= 118 214
imp 215 3
all 216
imp 217 3
* 7 214
+ 219 28
= 14 220
imp 221 3
all 222
imp 223 3
imp 224 3
imp 218 225
imp 226 3
imp 227 3
imp 211 228
imp 229 3
imp 230 3
imp 68 231
imp 232 3
imp 233 3
all 234
imp 235 3
imp 236 3
all 237
imp 238 3
* 28 7
= 240 0
imp 241 3
all 242
imp 243 3
imp 239 244
imp 187 245
all 246
all 247
imp 18 248
imp 27 249
imp 4 250
all 251
all 252"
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
* 5 584
s 909
+ 910 1
= 911 273
imp 912 89
all 913
imp 914 89
+ 278 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 266 923
imp 251 924
all 925
all 926
= 737 234
imp 928 89
all 929
imp 930 89
+ 239 112
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
imp 939 89
imp 927 940
imp 941 89
imp 942 89
imp 247 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
= 1 51
imp 951 952
all 953
all 954
= 737 874
imp 956 89
all 957
imp 958 89
+ 879 112
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 868 968
imp 969 89
imp 970 89
imp 247 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 169 591
imp 980 89
all 981
imp 982 89
* 5 762
s 984
+ 985 1
= 986 273
imp 987 89
all 988
imp 989 89
+ 278 984
= 127 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 997 89
imp 266 998
imp 983 999
all 1000
all 1001
* 635 5
s 1003
= 737 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 112
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 1002 1018
imp 1019 89
imp 1020 89
imp 247 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
* 1 112
= 5 1030
imp 1031 89
imp 1029 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 979 1037
all 1038
all 1039
all 1040
= 634 1004
imp 1042 89
all 1043
imp 1044 89
+ 1009 127
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1045 1051
imp 1052 89
imp 1053 89
imp 1002 1054
imp 1055 89
imp 1056 89
imp 247 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1029 104
imp 1065 1066
all 1067
all 1068
all 1069
all 1070
* 5 795
s 1072
+ 1073 1
= 1074 273
imp 1075 89
all 1076
imp 1077 89
+ 278 1072
= 127 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1078 1084
imp 1085 89
imp 266 1086
imp 755 1087
all 1088
all 1089
imp 1090 849
imp 1091 89
imp 1092 89
imp 247 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
+ 762 584
= 169 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 1087
all 1107
all 1108
* 267 112
s 1110
+ 1111 1
+ 584 127
s 1113
* 1114 5
s 1115
= 1112 1116
imp 1117 89
all 1118
imp 1119 89
* 1 1116
+ 1121 1110
= 17 1122
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
imp 1120 1127
imp 1128 89
imp 1129 89
imp 1109 1130
imp 1131 89
imp 1132 89
imp 247 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1101 1141
all 1142
all 1143
imp 860 1144
all 1145
all 1146
all 1147
= 169 762
imp 1149 89
all 1150
imp 1151 89
imp 1152 1087
all 1153
all 1154
* 861 5
s 1156
= 634 1157
imp 1158 89
all 1159
imp 1160 89
* 1 1157
+ 1162 127
= 17 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1161 1168
imp 1169 89
imp 1170 89
imp 1155 1171
imp 1172 89
imp 1173 89
imp 247 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 983 1087
all 1183
all 1184
imp 1185 1018
imp 1186 89
imp 1187 89
imp 247 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
= 70 5
imp 1197 89
all 1198
imp 1199 89
imp 1196 1200
imp 1182 1201
imp 132 1202
all 1203
all 1204
all 1205
all 1206
all 1207
= 326 5
imp 1209 89
all 1210
imp 1211 89
imp 1200 1212
imp 330 1213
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
imp 1224 1200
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
imp 983 1250
all 1251
all 1252
imp 1253 1018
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
imp 1152 1250
all 1337
all 1338
= 737 1157
imp 1340 89
all 1341
imp 1342 89
+ 1162 112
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
imp 1196 1265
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
imp 1196 1403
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
imp 1029 356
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
imp 952 89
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
imp 1029 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1212 89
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
imp 1196 569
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
imp 1029 1565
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
= 1030 267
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
imp 983 1616
all 1662
all 1663
imp 1664 1018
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
imp 1200 1823
imp 1823 1200
imp 1825 89
imp 1824 1826
imp 1827 89
imp 192 1828
imp 1515 1829
all 1830
all 1831
imp 1784 845
all 1833
all 1834
+ 635 1
= 1836 1789
imp 1837 89
all 1838
imp 1839 89
+ 1794 267
= 17 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1840 1846
imp 1847 89
imp 1848 89
imp 1835 1849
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
imp 1784 999
all 1861
all 1862
+ 861 1
= 1864 1789
imp 1865 89
all 1866
imp 1867 89
+ 1794 584
= 17 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1868 1874
imp 1875 89
imp 1876 89
imp 1863 1877
imp 1878 89
imp 1879 89
imp 247 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1029 1417
imp 1888 1889
imp 565 1890
imp 1784 1087
all 1892
all 1893
= 634 1789
imp 1895 89
all 1896
imp 1897 89
+ 1794 127
= 17 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1898 1904
imp 1905 89
imp 1906 89
imp 1894 1907
imp 1908 89
imp 1909 89
imp 247 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1155 1352
imp 1919 89
imp 1920 89
imp 247 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 1200
imp 1918 1930
imp 432 1931
all 1932
imp 1784 1250
all 1934
all 1935
imp 1936 1907
imp 1937 89
imp 1938 89
imp 247 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1264 1200
imp 1947 1948
imp 565 1949
all 1950
all 1951
imp 1152 1616
all 1953
all 1954
imp 1955 1171
imp 1956 89
imp 1957 89
imp 247 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1675 1200
imp 1966 1967
imp 132 1968
all 1969
all 1970
all 1971
hyp
spec 1207 17 1973
spec 1972 51 1974
spec 1952 5 1975
spec 1933 17 1976
spec 1891 1 1977
imp 1399 1218
imp 1598 1218
imp 1929 1677
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1642 1418
imp 1412 1986
imp 1987 89
imp 1985 1988
imp 1989 89
imp 1990 89
imp 1980 1991
imp 1992 89
imp 1993 89
imp 1979 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1755 1999
imp 1817 1400
imp 2001 89
imp 2000 2002
imp 2003 89
= 267 0
imp 2005 1400
= 64 584
imp 2007 89
imp 1264 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2005 89
imp 2014 1273
imp 1233 2015
imp 2016 89
imp 2013 2017
imp 2018 89
imp 2019 89
imp 2006 2020
imp 2021 89
imp 2022 89
imp 1472 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 1762 2028
imp 2029 1766
imp 2030 89
imp 2031 317
= 326 127
imp 2033 89
all 2034
imp 2035 89
all 2032
imp 2036 2037
imp 2037 2036
imp 2039 89
imp 2038 2040
= 59 584
imp 2042 89
all 2043
imp 2044 89
= 1 267
imp 1508 2046
imp 2045 2047
all 2048
imp 2049 89
imp 1233 2050
imp 2051 89
imp 1675 1403
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 1219 1687
imp 1641 2058
imp 2059 89
imp 2057 2060
imp 2061 89
imp 2062 89
imp 1402 2063
imp 2064 89
imp 2065 89
imp 1660 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2052 2071
imp 2052 89
imp 2073 191
imp 2074 89
imp 2072 2075
imp 2076 89
imp 2077 317
all 2078
imp 1417 2079
imp 2079 1417
imp 2081 89
imp 2080 2082
imp 2083 89
imp 192 2084
imp 1762 2085
spec 1831 17 1973
spec 2086 112 2087
mp 1755 2088 1973
mp 1372 2089 1973
mp 2038 1973 1973
intro 2091
intro 2092
mp 2041 2090 2093
intro 2094
dne 2095
mp 2036 2096 1973
spec 2032 5 2097
mp 2004 2098 1973
mp 313 1978 2099
spec 1814 17 1973
mp 1860 2100 2101
mp 860 2102 1973
intro 2103
intro 2104
gen 2105
gen 2106
intro 2107
intro 2108
intro 2109
gen 2110
gen 2111
intro 2112
imp 1835 1803
imp 2114 89
imp 2115 89
imp 247 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 356
all 2125
imp 2126 1823
imp 1823 2126
imp 2128 89
imp 2127 2129
imp 1863 1803
imp 2131 89
imp 2132 89
imp 247 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 356
all 2142
imp 1768 317
all 2144
imp 2143 2145
imp 2145 2143
imp 2147 89
imp 2146 2148
imp 2149 89
imp 192 2150
imp 1755 2151
imp 1196 356
all 2153
imp 2077 121
all 2155
imp 2154 2156
imp 2156 2154
imp 2158 89
imp 2157 2159
imp 2160 89
imp 192 2161
imp 1762 2162
all 2163
spec 1779 5 1973
spec 2164 51 2165
spec 2152 1 2166
mp 1515 2167 1973
mp 192 2168 1973
mp 2127 1973 1973
intro 2170
intro 2171
mp 2130 2169 2172
intro 2173
dne 2174
= 1 5
imp 1863 1907
imp 2177 89
imp 2178 89
imp 247 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2141 104
imp 2187 2188
imp 1894 1803
imp 2190 89
imp 2191 89
imp 247 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 104
imp 1918 2201
all 2202
imp 1253 1054
imp 2204 89
imp 2205 89
imp 247 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 1264 104
imp 2214 2215
all 2216
all 2217
spec 1070 17 1973
spec 2218 51 2219
spec 2203 1 2220
spec 2189 17 2221
mp 2124 2222 1973
mp 1860 2223 2101
refl 1
law 2225
subst 2176 1 17 2224 2226
subst 488 17 1 2227 1973
intro 2228
gen 2229
mp 2126 2175 2230
intro 2231
mp 1824 1973 2232
imp 1784 924
all 2234
all 2235
imp 2236 1907
imp 2237 89
imp 2238 89
imp 247 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
mp 2128 1973 1973
intro 2248
intro 2249
mp 2130 2169 2250
intro 2251
dne 2252
mp 1823 2253 1973
spec 2125 5 2254
spec 1814 5 1973
mp 2247 2255 2256
intro 2257
mp 1825 2233 2258
intro 2259
intro 2260
intro 2261
gen 2262
gen 2263
mp 1832 2113 2264
intro 2265
imp 2236 1803
imp 2267 89
imp 2268 89
imp 247 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
spec 56 1 1973
* 112 127
s 2279
+ 2280 1
= 2281 1789
imp 2282 89
all 2283
imp 2284 89
+ 1794 2279
= 17 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2285 2291
imp 2292 89
imp 2293 89
imp 2236 2294
imp 2295 89
imp 2296 89
imp 247 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 951 2305
spec 902 1 1973
spec 901 0 2307
spec 2306 51 2308
spec 302 1 1973
mp 302 2309 2310
subst 2277 55 1 2278 2311
gen 2312
mp 1815 2266 2313
intro 2314
imp 1675 1523
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 1372 1687
imp 1641 2321
imp 2322 89
imp 2320 2323
imp 2324 89
imp 2325 89
imp 1521 2326
imp 2327 89
imp 2328 89
imp 1660 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 707
spec 2335 1 1973
mp 1763 1973 1973
intro 2337
intro 2338
mp 1767 1973 2339
intro 2340
dne 2341
mp 1762 2342 1973
mp 1491 2336 2343
intro 2344
gen 2345
intro 2346
imp 1929 356
all 2348
imp 2071 707
all 2350
imp 2349 2351
imp 2351 2349
imp 2353 89
imp 2352 2354
imp 2355 89
imp 192 2356
imp 1412 2357
imp 1264 356
all 2359
+ 591 1
= 2361 51
imp 2362 89
all 2363
imp 2364 89
imp 2365 1400
v n12
* 5 2367
s 2368
+ 2369 1
= 2370 273
imp 2371 89
all 2372
imp 2373 89
+ 278 2368
= 127 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2374 2380
imp 2381 89
imp 266 2382
imp 983 2383
all 2384
all 2385
imp 2386 1018
imp 2387 89
imp 2388 89
imp 247 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 1403
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
= 232 591
imp 2403 89
all 2404
imp 2405 89
* 591 1
= 2407 5
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 1219 2412
imp 2406 2413
imp 2414 89
imp 2402 2415
imp 2416 89
imp 2417 89
imp 1402 2418
imp 2419 89
imp 2420 89
imp 2366 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 121
all 2427
imp 2360 2428
imp 2428 2360
imp 2430 89
imp 2429 2431
imp 2432 89
imp 192 2433
imp 1233 2434
all 2435
spec 1502 17 1973
spec 2436 5 2437
spec 2358 1 2438
mp 1469 1973 1973
intro 2440
intro 2441
mp 1754 1973 2442
intro 2443
dne 2444
mp 1469 2439 2445
mp 192 2446 1973
mp 1494 1973 1973
intro 2448
intro 2449
mp 1497 2447 2450
intro 2451
dne 2452
mp 1471 2453 1973
mp 1493 2347 2454
intro 2455
mp 1771 1973 2456
mp 1495 1973 1973
intro 2458
intro 2459
mp 1497 2447 2460
intro 2461
dne 2462
imp 2052 2334
imp 2464 2075
imp 2465 89
imp 2466 89
all 2467
imp 1029 1677
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 1642 1529
imp 1469 2474
imp 2475 89
imp 2473 2476
imp 2477 89
imp 2478 89
imp 1661 2479
imp 2480 89
imp 2481 89
imp 1520 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 1515 2487
imp 2488 1547
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
spec 1553 5 1973
spec 2493 112 2494
= 1329 5
imp 2496 89
all 2497
imp 2498 89
imp 1596 1218
imp 1955 1352
imp 2501 89
imp 2502 89
imp 247 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 1523
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 2323
imp 2517 89
imp 2518 89
imp 1336 2519
imp 2520 89
imp 2521 89
imp 2500 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2365 1218
imp 1152 2383
all 2529
all 2530
imp 2531 1352
imp 2532 89
imp 2533 89
imp 247 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 1677
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 1642 2412
imp 2406 2548
imp 2549 89
imp 2547 2550
imp 2551 89
imp 2552 89
imp 1980 2553
imp 2554 89
imp 2555 89
imp 2528 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2397 1677
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 2550
imp 2567 89
imp 2568 89
imp 1661 2569
imp 2570 89
imp 2571 89
imp 2366 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 104
imp 2561 2578
+ 762 1
= 2580 51
imp 2581 89
all 2582
imp 2583 89
imp 2584 1218
imp 2005 1218
v n13
* 5 2587
s 2588
+ 2589 1
= 2590 273
imp 2591 89
all 2592
imp 2593 89
+ 278 2588
= 127 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2594 2600
imp 2601 89
imp 266 2602
imp 1152 2603
all 2604
all 2605
imp 2606 1352
imp 2607 89
imp 2608 89
imp 247 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 2008
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
= 232 762
imp 2623 89
all 2624
imp 2625 89
* 762 1
= 2627 5
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2014 2632
imp 2626 2633
imp 2634 89
imp 2622 2635
imp 2636 89
imp 2637 89
imp 2586 2638
imp 2639 89
imp 2640 89
imp 2585 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2584 1400
imp 983 2603
all 2648
all 2649
imp 2650 1018
imp 2651 89
imp 2652 89
imp 247 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 2008
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 2635
imp 2667 89
imp 2668 89
imp 2006 2669
imp 2670 89
imp 2671 89
imp 2647 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 104
imp 2646 2678
all 2679
+ 795 1
= 2681 51
imp 2682 89
all 2683
imp 2684 89
imp 2685 1218
v n14
* 5 2687
s 2688
+ 2689 1
= 2690 273
imp 2691 89
all 2692
imp 2693 89
+ 278 2688
= 127 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2694 2700
imp 2701 89
imp 266 2702
imp 1152 2703
all 2704
all 2705
imp 2706 1352
imp 2707 89
imp 2708 89
imp 247 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 1523
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
= 232 795
imp 2723 89
all 2724
imp 2725 89
* 795 1
= 2727 5
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 1372 2732
imp 2726 2733
imp 2734 89
imp 2722 2735
imp 2736 89
imp 2737 89
imp 1336 2738
imp 2739 89
imp 2740 89
imp 2686 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2685 1400
imp 983 2703
all 2748
all 2749
imp 2750 1018
imp 2751 89
imp 2752 89
imp 247 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 1523
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 2735
imp 2767 89
imp 2768 89
imp 1521 2769
imp 2770 89
imp 2771 89
imp 2747 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 104
imp 2746 2778
all 2779
all 2780
spec 1747 127 1973
spec 2781 17 2782
spec 2680 1 2783
spec 2579 5 2784
mp 2464 1973 1973
intro 2786
intro 2787
mp 2465 1973 2788
intro 2789
dne 2790
mp 2052 2791 1973
mp 2334 2785 2792
mp 2527 2793 1973
= 59 591
imp 2795 89
all 2796
imp 2797 89
= 1 584
imp 1508 2799
imp 2798 2800
all 2801
imp 2802 89
imp 1641 2803
imp 2804 89
imp 2805 2577
imp 2805 89
imp 2807 191
imp 2808 89
imp 2806 2809
imp 2810 89
imp 2811 2499
spec 2812 1 1973
mp 2466 2813 1973
subst 2499 1 5 2794 2814
mp 1314 1973 2815
intro 2816
gen 2817
mp 2468 2495 2818
intro 2819
dne 2820
intro 2821
gen 2822
mp 1493 2463 2823
intro 2824
mp 1772 2457 2825
intro 2826
intro 2827
intro 2828
gen 2829
gen 2830
gen 2831
mp 1780 2315 2832
intro 2833
imp 2511 1677
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 1690
imp 2840 89
imp 2841 89
imp 1980 2842
imp 2843 89
imp 2844 89
imp 2500 2845
imp 2846 89
imp 2847 89
all 2848
= 112 17
= 1364 267
imp 2851 89
imp 1630 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
= 1643 17
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 1642 2862
imp 1641 2863
imp 2864 89
imp 2857 2865
imp 2866 89
imp 2867 89
imp 1599 2868
imp 2869 89
imp 2870 89
imp 1597 2871
imp 2872 89
imp 2365 1598
imp 2005 1598
= 169 1234
imp 2876 89
all 2877
imp 2878 89
imp 2879 2383
all 2880
all 2881
s 762
* 2883 5
s 2884
= 737 2885
imp 2886 89
all 2887
imp 2888 89
* 1 2885
+ 2890 112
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
imp 247 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
= 1030 584
imp 2911 89
imp 2910 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
= 2407 112
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2014 2922
imp 2406 2923
imp 2924 89
imp 2917 2925
imp 2926 89
imp 2927 89
imp 2875 2928
imp 2929 89
imp 2930 89
imp 2874 2931
imp 2932 89
imp 2365 1335
imp 2005 1335
imp 1277 2383
all 2936
all 2937
imp 2938 1297
imp 2939 89
imp 2940 89
imp 247 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 2008
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2014 2412
imp 2406 2955
imp 2956 89
imp 2954 2957
imp 2958 89
imp 2959 89
imp 2935 2960
imp 2961 89
imp 2962 89
imp 2934 2963
imp 2964 89
= 127 112
imp 2965 2966
imp 2933 2967
imp 2584 2005
= 584 0
imp 2970 2005
= 169 1600
imp 2972 89
all 2973
imp 2974 89
imp 2975 2603
all 2976
all 2977
s 795
* 2979 5
s 2980
= 737 2981
imp 2982 89
all 2983
imp 2984 89
* 1 2981
+ 2986 112
= 17 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2985 2992
imp 2993 89
imp 2994 89
imp 2978 2995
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
* 1 127
= 3007 591
imp 3008 89
imp 3006 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 2970 89
= 2627 127
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3015 3020
imp 2626 3021
imp 3022 89
imp 3014 3023
imp 3024 89
imp 3025 89
imp 2971 3026
imp 3027 89
imp 3028 89
imp 2969 3029
imp 3030 89
imp 2970 1400
= 64 591
imp 3033 89
imp 2661 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3015 2632
imp 2626 3040
imp 3041 89
imp 3039 3042
imp 3043 89
imp 3044 89
imp 3032 3045
imp 3046 89
imp 3047 89
imp 2647 3048
imp 3049 89
= 267 5
imp 3050 3051
imp 3031 3052
all 3053
imp 2685 2970
= 591 0
imp 3056 2970
= 169 2367
imp 3058 89
all 3059
imp 3060 89
imp 3061 2703
all 3062
all 3063
s 1234
* 3065 5
s 3066
= 737 3067
imp 3068 89
all 3069
imp 3070 89
* 1 3067
+ 3072 112
= 17 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3071 3078
imp 3079 89
imp 3080 89
imp 3064 3081
imp 3082 89
imp 3083 89
imp 247 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
= 1030 762
imp 3093 89
imp 3092 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3056 89
= 2727 112
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3100 3105
imp 2726 3106
imp 3107 89
imp 3099 3108
imp 3109 89
imp 3110 89
imp 3057 3111
imp 3112 89
imp 3113 89
imp 3055 3114
imp 3115 89
imp 3056 1400
= 64 762
imp 3118 89
imp 2761 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3100 2732
imp 2726 3125
imp 3126 89
imp 3124 3127
imp 3128 89
imp 3129 89
imp 3117 3130
imp 3131 89
imp 3132 89
imp 2747 3133
imp 3134 89
= 584 5
imp 3135 3136
imp 3116 3137
all 3138
all 3139
+ 1234 1
= 3141 51
imp 3142 89
all 3143
imp 3144 89
imp 3145 1335
= 762 0
imp 3147 1335
v n15
* 5 3149
s 3150
+ 3151 1
= 3152 273
imp 3153 89
all 3154
imp 3155 89
+ 278 3150
= 127 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3156 3162
imp 3163 89
imp 266 3164
imp 1277 3165
all 3166
all 3167
imp 3168 1297
imp 3169 89
imp 3170 89
imp 247 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
= 1030 795
imp 3180 89
imp 3179 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
= 232 1234
imp 3187 89
all 3188
imp 3189 89
imp 3147 89
* 1234 1
= 3192 112
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 3191 3197
imp 3190 3198
imp 3199 89
imp 3186 3200
imp 3201 89
imp 3202 89
imp 3148 3203
imp 3204 89
imp 3205 89
imp 3146 3206
imp 3207 89
imp 3145 1400
imp 3147 1400
imp 983 3165
all 3211
all 3212
imp 3213 1018
imp 3214 89
imp 3215 89
imp 247 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
= 64 795
imp 3225 89
imp 3224 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
= 3192 5
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3191 3236
imp 3190 3237
imp 3238 89
imp 3231 3239
imp 3240 89
imp 3241 89
imp 3210 3242
imp 3243 89
imp 3244 89
imp 3209 3245
imp 3246 89
imp 3247 1699
imp 3208 3248
all 3249
all 3250
all 3251
+ 1600 1
= 3253 51
imp 3254 89
all 3255
imp 3256 89
imp 3257 1335
v n16
* 5 3259
s 3260
+ 3261 1
= 3262 273
imp 3263 89
all 3264
imp 3265 89
+ 278 3260
= 127 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3266 3272
imp 3273 89
imp 266 3274
imp 1277 3275
all 3276
all 3277
imp 3278 1297
imp 3279 89
imp 3280 89
imp 247 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 1632
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
= 232 1600
imp 3295 89
all 3296
imp 3297 89
* 1600 1
= 3299 112
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 1642 3304
imp 3298 3305
imp 3306 89
imp 3294 3307
imp 3308 89
imp 3309 89
imp 1599 3310
imp 3311 89
imp 3312 89
imp 3258 3313
imp 3314 89
imp 3257 1400
imp 983 3275
all 3317
all 3318
imp 3319 1018
imp 3320 89
imp 3321 89
imp 247 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 1677
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
= 3299 5
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 1642 3340
imp 3298 3341
imp 3342 89
imp 3335 3343
imp 3344 89
imp 3345 89
imp 1661 3346
imp 3347 89
imp 3348 89
imp 3316 3349
imp 3350 89
imp 3351 1699
imp 3315 3352
all 3353
all 3354
all 3355
all 3356
spec 1706 267 1973
spec 3357 127 3358
spec 3252 112 3359
spec 3140 5 3360
spec 3054 17 3361
spec 2968 1 3362
mp 2873 3363 1973
mp 2847 3364 1973
mp 2850 1973 3365
intro 3366
gen 3367
mp 2849 1973 3368
intro 3369
dne 3370
mp 37 1973 3371
intro 3372
gen 3373
mp 1725 1973 3374
intro 3375
dne 3376
intro 3377
intro 3378
gen 3379
gen 3380
gen 3381
gen 3382
mp 1748 2834 3383
intro 3384
imp 1596 89
= 25 127
imp 3387 89
all 3388
imp 3389 89
= 8 267
imp 3391 89
all 3392
imp 3393 89
= 127 1
imp 3394 3395
imp 2499 3396
spec 214 112 1973
spec 3397 5 3398
imp 1630 2045
all 3400
imp 3401 1314
imp 1314 3401
imp 3403 89
imp 3402 3404
imp 1675 1676
all 3406
imp 2542 2007
all 3408
imp 2910 2798
all 3410
= 1329 112
imp 3412 89
all 3413
imp 3414 89
imp 3411 3415
imp 3415 3411
imp 3417 89
imp 3416 3418
imp 3419 89
imp 2412 3420
imp 3409 3421
imp 2014 3422
imp 2406 3423
imp 2661 3033
all 3425
= 59 762
imp 3427 89
all 3428
imp 3429 89
imp 3006 3430
all 3431
= 1592 17
imp 3433 89
all 3434
imp 3435 89
imp 3432 3436
imp 3436 3432
imp 3438 89
imp 3437 3439
imp 3440 89
imp 2632 3441
imp 3426 3442
imp 3015 3443
imp 2626 3444
all 3445
imp 2761 1265
all 3447
imp 3092 569
all 3449
= 2361 17
imp 3451 89
all 3452
imp 3453 89
imp 3450 3454
imp 3454 3450
imp 3456 89
imp 3455 3457
imp 3458 89
imp 2732 3459
imp 3448 3460
imp 1219 3461
imp 2726 3462
all 3463
all 3464
imp 3224 1265
all 3466
imp 3179 569
all 3468
imp 3469 1314
imp 1314 3469
imp 3471 89
imp 3470 3472
imp 3473 89
imp 3236 3474
imp 3467 3475
imp 1219 3476
imp 3190 3477
all 3478
all 3479
all 3480
spec 1327 267 1973
spec 3481 112 3482
spec 3465 127 3483
spec 3446 5 3484
spec 3424 1 3485
= 2361 5
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
= 7 591
imp 3492 89
all 3493
imp 3494 89
imp 3491 3495
spec 631 267 1973
spec 3496 51 3497
mp 3386 3498 1973
mp 1641 3486 3499
mp 1642 3500 1973
imp 2542 2008
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 2957
imp 3507 89
imp 3508 89
imp 2586 3509
imp 3510 89
imp 3511 89
imp 2528 3512
imp 3513 89
imp 3514 3409
imp 3050 3426
all 3516
imp 2761 1403
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 1219 2732
imp 2726 3523
imp 3524 89
imp 3522 3525
imp 3526 89
imp 3527 89
imp 1402 3528
imp 3529 89
imp 3530 89
imp 2747 3531
imp 3532 89
imp 3533 3448
all 3534
all 3535
spec 1434 267 1973
spec 3536 127 3537
spec 3517 5 3538
spec 3515 1 3539
mp 1698 3540 1973
mp 3407 3501 3541
imp 3514 2956
imp 3050 3041
all 3544
imp 3533 3524
all 3546
all 3547
spec 1439 267 1973
spec 3548 127 3549
spec 3545 5 3550
spec 3543 1 3551
mp 1698 3552 1973
mp 1641 3553 3499
mp 1642 3554 1973
mp 1687 3542 3555
mp 3402 1973 1973
intro 3557
intro 3558
mp 3405 3556 3559
intro 3560
dne 3561
imp 2910 2008
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 2957
imp 3568 89
imp 3569 89
imp 2875 3570
imp 3571 89
imp 3572 89
imp 2874 3573
imp 3574 89
imp 3575 3411
imp 2661 3430
all 3577
imp 3050 3578
all 3579
imp 2761 569
all 3581
imp 3533 3582
all 3583
all 3584
spec 1560 267 1973
spec 3585 127 3586
spec 3580 112 3587
spec 3576 17 3588
mp 1659 3589 1973
mp 3401 3562 3590
mp 1314 3399 3591
imp 1675 2045
all 3593
imp 3594 3390
imp 3390 3594
imp 3596 89
imp 3595 3597
imp 1630 1631
all 3599
imp 2910 2007
all 3601
imp 2542 2798
all 3603
= 113 267
imp 3605 89
all 3606
imp 3607 89
imp 3604 3608
imp 3608 3604
imp 3610 89
imp 3609 3611
imp 3612 89
imp 2412 3613
imp 3602 3614
imp 2014 3615
imp 2406 3616
imp 1277 2603
all 3618
all 3619
imp 3620 1297
imp 3621 89
imp 3622 89
imp 247 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 3430
all 3632
imp 3633 1314
imp 1314 3633
imp 3635 89
imp 3634 3636
imp 3637 89
imp 2632 3638
imp 3426 3639
imp 3015 3640
imp 2626 3641
all 3642
imp 2879 2703
all 3644
all 3645
imp 3646 2899
imp 3647 89
imp 3648 89
imp 247 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 569
all 3658
= 1329 17
imp 3660 89
all 3661
imp 3662 89
imp 3659 3663
imp 3663 3659
imp 3665 89
imp 3664 3666
imp 3667 89
imp 2732 3668
imp 3448 3669
imp 1219 3670
imp 2726 3671
all 3672
all 3673
spec 3481 5 3482
spec 3674 127 3675
spec 3643 112 3676
spec 3617 17 3677
mp 1641 3678 3499
mp 1642 3679 1973
imp 3575 3602
spec 3517 112 3538
spec 3681 17 3682
mp 1659 3683 1973
mp 3600 3680 3684
imp 3575 2956
spec 3545 112 3550
spec 3686 17 3687
mp 1659 3688 1973
mp 1641 3689 3499
mp 1642 3690 1973
mp 1648 3685 3691
mp 3595 1973 1973
intro 3693
intro 3694
mp 3598 3692 3695
intro 3696
dne 3697
imp 3514 3604
spec 3580 5 3587
spec 3699 1 3700
mp 1698 3701 1973
mp 3594 3698 3702
mp 3390 3592 3703
mp 1699 1973 3704
intro 3705
imp 1675 1565
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 1571 1687
imp 1641 3712
imp 3713 89
imp 3711 3714
imp 3715 89
imp 3716 89
imp 1563 3717
imp 3718 89
imp 3719 89
imp 1660 3720
imp 3721 89
imp 1562 1218
imp 2542 1565
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 1571 2412
imp 2406 3729
imp 3730 89
imp 3728 3731
imp 3732 89
imp 3733 89
imp 3723 3734
imp 3735 89
imp 3736 89
imp 2528 3737
imp 3738 89
imp 3739 1218
imp 2661 1565
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 1571 2632
imp 2626 3746
imp 3747 89
imp 3745 3748
imp 3749 89
imp 3750 89
imp 1563 3751
imp 3752 89
imp 3753 89
imp 2647 3754
imp 3755 89
imp 3756 1400
all 3757
spec 1585 267 1973
spec 3758 5 3759
spec 3740 1 3760
imp 191 1218
= 1364 5
imp 3763 89
imp 2542 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
= 2407 17
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 192 3774
imp 2406 3775
imp 3776 89
imp 3769 3777
imp 3778 89
imp 3779 89
imp 3762 3780
imp 3781 89
imp 3782 89
imp 2528 3783
imp 3784 89
subst 3785 127 0 1973 1973
mp 3722 3761 3786
refl 5
law 3788
subst 1509 5 0 3787 3789
imp 1562 1335
= 1030 0
imp 3792 89
imp 1630 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 1571 1648
imp 1641 3799
imp 3800 89
imp 3798 3801
imp 3802 89
imp 3803 89
imp 3791 3804
imp 3805 89
imp 3806 89
imp 1597 3807
imp 3808 89
imp 1562 1598
imp 2910 1565
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 3731
imp 3816 89
imp 3817 89
imp 3810 3818
imp 3819 89
imp 3820 89
imp 2874 3821
imp 3822 89
imp 3823 1598
spec 3758 112 3759
spec 3824 17 3825
imp 191 1598
= 3007 5
imp 3828 89
imp 2910 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
= 2407 127
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 192 3839
imp 2406 3840
imp 3841 89
imp 3834 3842
imp 3843 89
imp 3844 89
imp 3827 3845
imp 3846 89
imp 3847 89
imp 2874 3848
imp 3849 89
subst 3850 127 0 1973 1973
mp 3809 3826 3851
subst 3395 0 5 3790 3852
mp 1699 1973 3853
intro 3854
mp 1642 3706 3855
intro 3856
dne 3857
mp 1699 1973 3858
intro 3859
imp 3514 2528
imp 3050 2647
all 3862
imp 3533 2747
all 3864
all 3865
spec 1590 267 1973
spec 3866 127 3867
spec 3863 5 3868
spec 3861 1 3869
mp 1698 3870 1973
mp 1596 3871 1973
subst 1509 5 0 3872 3789
imp 3575 2874
spec 3863 112 3868
spec 3874 17 3875
mp 1659 3876 1973
mp 1596 3877 1973
subst 3395 0 5 3873 3878
mp 1699 1973 3879
intro 3880
mp 3386 3860 3881
intro 3882
dne 3883
intro 3884
intro 3885
gen 3886
gen 3887
gen 3888
gen 3889
gen 3890
gen 3891
mp 1707 3385 3892
intro 3893
mp 1399 1973 1973
intro 3895
mp 1420 1973 1973
intro 3897
intro 3898
mp 1422 1973 3899
intro 3900
dne 3901
mp 1420 3896 3902
intro 3903
mp 1408 1973 1973
intro 3905
intro 3906
mp 1422 1973 3907
intro 3908
dne 3909
mp 1408 3904 3910
intro 3911
mp 1423 1973 1973
intro 3913
intro 3914
mp 1425 1973 3915
intro 3916
dne 3917
mp 1423 3912 3918
intro 3919
mp 1402 1973 1973
intro 3921
intro 3922
mp 1425 1973 3923
intro 3924
dne 3925
mp 1402 3920 3926
intro 3927
mp 1426 1973 1973
intro 3929
intro 3930
mp 1428 1973 3931
intro 3932
dne 3933
mp 1426 3928 3934
intro 3935
mp 1401 1973 1973
intro 3937
intro 3938
mp 1428 1973 3939
intro 3940
dne 3941
mp 1401 3936 3942
intro 3943
mp 1429 3944 1973
intro 3945
intro 3946
gen 3947
gen 3948
gen 3949
gen 3950
mp 1591 3894 3951
intro 3952
refl 0
law 3954
mp 1562 1973 3955
intro 3956
mp 1573 1973 1973
intro 3958
intro 3959
mp 1575 1973 3960
intro 3961
dne 3962
mp 1573 3957 3963
intro 3964
mp 1570 1973 1973
intro 3966
intro 3967
mp 1575 1973 3968
intro 3969
dne 3970
mp 1570 3965 3971
intro 3972
mp 1576 1973 1973
intro 3974
intro 3975
mp 1578 1973 3976
intro 3977
dne 3978
mp 1576 3973 3979
intro 3980
mp 1563 1973 1973
intro 3982
intro 3983
mp 1578 1973 3984
intro 3985
dne 3986
mp 1563 3981 3987
intro 3988
mp 1579 1973 1973
intro 3990
intro 3991
mp 1581 1973 3992
intro 3993
dne 3994
mp 1579 3989 3995
intro 3996
mp 1520 1973 1973
intro 3998
intro 3999
mp 1581 1973 4000
intro 4001
dne 4002
mp 1520 3997 4003
intro 4004
mp 1582 4005 1973
intro 4006
gen 4007
gen 4008
gen 4009
mp 1586 3953 4010
intro 4011
spec 567 5 1973
imp 1363 1365
imp 1659 4014
= 1364 584
imp 4016 89
imp 2910 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 2014 3774
imp 2406 4023
imp 4024 89
imp 4022 4025
imp 4026 89
imp 4027 89
imp 2875 4028
imp 4029 89
imp 4030 89
imp 2874 4031
imp 4032 89
imp 1630 1676
imp 4033 4034
all 4035
imp 2970 1218
= 1364 591
imp 4038 89
imp 2617 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
= 2627 17
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 3015 4049
imp 2626 4050
imp 4051 89
imp 4044 4052
imp 4053 89
imp 4054 89
imp 4037 4055
imp 4056 89
imp 4057 89
imp 2585 4058
imp 4059 89
imp 2397 2007
imp 4060 4061
all 4062
all 4063
imp 2717 1366
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
= 2727 17
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 1372 4074
imp 2726 4075
imp 4076 89
imp 4069 4077
imp 4078 89
imp 4079 89
imp 1336 4080
imp 4081 89
imp 4082 89
imp 2686 4083
imp 4084 89
imp 2661 1265
imp 4085 4086
all 4087
all 4088
all 4089
spec 1394 127 1973
spec 4090 112 4091
spec 4064 17 4092
spec 4036 5 4093
spec 4015 1 4094
mp 1388 4095 1973
mp 1196 4096 1973
mp 1265 4013 4097
intro 4098
intro 4099
gen 4100
intro 4101
gen 4102
gen 4103
gen 4104
gen 4105
mp 1561 4012 4106
intro 4107
= 232 5
imp 4109 89
all 4110
imp 4111 89
imp 1508 2176
imp 356 4113
all 4114
imp 4115 89
imp 4112 4116
imp 4117 89
imp 4118 89
= 25 51
imp 4120 89
all 4121
imp 4122 89
imp 4123 1562
imp 1218 1562
imp 251 845
all 4126
all 4127
imp 4128 940
imp 4129 89
imp 4130 89
imp 247 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 1403
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 1200 89
imp 1219 4145
imp 1507 4146
imp 4147 89
imp 4144 4148
imp 4149 89
imp 4150 89
imp 4125 4151
imp 4152 89
imp 4153 89
imp 4124 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4118 4159
imp 4119 1562
imp 4161 89
imp 4160 4162
imp 4163 89
spec 1550 0 1973
mp 4118 1973 1973
intro 4166
dne 4167
intro 4168
mp 4160 1973 4169
intro 3955
mp 4161 4170 4171
intro 4172
mp 4164 4165 4173
intro 4174
mp 1552 1973 4175
intro 4176
imp 1543 89
all 4178
spec 1464 1 1973
spec 1463 5 4180
imp 1196 1677
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 1988
imp 4187 89
imp 4188 89
imp 1661 4189
imp 4190 89
imp 4191 89
imp 1401 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 1755 4197
imp 4198 1819
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
spec 4201 1 1973
intro 1973
mp 1544 1973 4205
mp 1515 1973 1973
intro 4207
dne 4208
intro 4209
mp 1546 4206 4210
intro 4211
mp 1549 4204 4212
intro 4213
mp 4203 1973 4214
intro 4215
gen 4216
mp 4179 4181 4217
intro 4218
dne 4219
mp 1552 1973 4220
intro 4221
mp 4119 4177 4222
intro 4223
dne 4224
gen 4225
gen 4226
mp 1554 4108 4227
intro 4228
imp 1491 89
all 4230
imp 4231 89
spec 1464 5 1973
spec 4232 1 4233
imp 1742 89
all 4235
imp 4236 89
imp 1698 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
spec 4241 5 1973
spec 1724 1 1973
mp 1429 4245 1973
intro 4246
mp 1726 4244 4247
intro 4248
mp 4243 1973 4249
intro 4250
gen 4251
mp 1459 1973 4252
intro 4253
dne 4254
mp 4237 1973 4255
intro 4256
gen 4257
mp 1462 4234 4258
intro 4259
dne 4260
gen 4261
gen 4262
mp 1465 4229 4263
intro 4264
imp 2511 1522
all 4266
imp 2879 1616
all 4268
all 4269
imp 4270 2899
imp 4271 89
imp 4272 89
imp 247 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 440
all 4282
imp 4283 3415
imp 3415 4283
imp 4285 89
imp 4284 4286
imp 4287 89
imp 1687 4288
imp 4267 4289
imp 1372 4290
imp 1641 4291
imp 2397 1676
all 4293
imp 2975 2383
all 4295
all 4296
imp 4297 2995
imp 4298 89
imp 4299 89
imp 247 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 2045
all 4309
imp 4310 3436
imp 3436 4310
imp 4312 89
imp 4311 4313
imp 4314 89
imp 2412 4315
imp 4294 4316
imp 1642 4317
imp 2406 4318
all 4319
all 4086
imp 3061 2603
all 4322
all 4323
imp 4324 3081
imp 4325 89
imp 4326 89
imp 247 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 569
all 4336
imp 4337 3454
imp 3454 4337
imp 4339 89
imp 4338 4340
imp 4341 89
imp 2632 4342
imp 4321 4343
imp 1219 4344
imp 2626 4345
all 4346
all 4347
imp 1277 2703
all 4349
all 4350
imp 4351 1297
imp 4352 89
imp 4353 89
imp 247 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 569
all 4363
imp 4364 1314
imp 1314 4364
imp 4366 89
imp 4365 4367
imp 4368 89
imp 2732 4369
imp 3448 4370
imp 1219 4371
imp 2726 4372
all 4373
all 4374
all 4375
spec 1327 127 1973
spec 4376 112 4377
spec 4348 17 4378
spec 4320 5 4379
spec 4292 1 4380
mp 1233 4381 1973
mp 1219 4382 1973
imp 2524 4267
imp 2574 4294
all 4385
imp 2661 1403
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 1219 2632
imp 2626 4392
imp 4393 89
imp 4391 4394
imp 4395 89
imp 4396 89
imp 1402 4397
imp 4398 89
imp 4399 89
imp 2647 4400
imp 4401 89
imp 4402 4321
all 4403
all 4404
spec 1434 127 1973
spec 4405 17 4406
spec 4386 5 4407
spec 4384 1 4408
mp 1488 4409 1973
mp 1267 4383 4410
imp 2524 2322
imp 2574 2549
all 4413
imp 4402 4393
all 4415
all 4416
spec 1439 127 1973
spec 4417 17 4418
spec 4414 5 4419
spec 4412 1 4420
mp 1488 4421 1973
mp 1233 4422 1973
mp 1219 4423 1973
mp 1273 4411 4424
mp 1315 1973 1973
intro 4426
intro 4427
mp 1318 4425 4428
intro 4429
dne 4430
mp 1310 4431 1973
mp 1314 1973 4432
intro 4433
gen 4434
mp 1490 1973 4435
intro 4436
dne 4437
intro 4438
gen 4439
intro 4440
mp 1494 1973 4441
imp 2071 89
all 4443
imp 4444 89
spec 1464 17 1973
spec 4445 1 4446
imp 1929 488
all 4448
mp 1316 1973 1973
intro 4450
intro 4451
mp 1318 4425 4452
intro 4453
dne 4454
imp 2577 2499
spec 4456 5 1973
spec 2525 1 1973
mp 1488 4458 1973
intro 4459
mp 2527 4457 4460
mp 1314 4455 4461
mp 1310 1973 4462
intro 4463
gen 4464
mp 1490 1973 4465
intro 4466
dne 4467
mp 4449 1973 4468
intro 4469
gen 4470
mp 4231 4447 4471
intro 4472
dne 4473
intro 4474
mp 1495 4442 4475
intro 4476
intro 4477
intro 4478
gen 4479
gen 4480
gen 4481
mp 1503 4265 4482
intro 4483
imp 451 4232
all 4485
all 4486
= 7 6
imp 4488 89
all 4489
imp 4490 89
= 7 168
imp 4492 89
all 4493
imp 4494 89
imp 4495 4232
imp 451 4445
all 4497
spec 4498 193 1973
spec 4496 1 4499
spec 92 193 1973
mp 4491 4500 4501
gen 4502
intro 4503
all 4496
imp 4486 4505
all 4506
= 7 0
imp 4508 89
all 4509
imp 4510 89
imp 4511 1463
all 4512
ind 4486
spec 181 1 1973
imp 97 186
imp 251 4516
= 737 17
imp 4518 89
all 4519
imp 4520 89
= 737 5
imp 4522 89
all 4523
imp 4524 89
imp 108 4525
imp 4521 4526
all 4527
spec 125 193 1973
spec 4528 0 4529
spec 4517 1 4530
mp 4511 4531 1973
spec 97 1 1973
mp 97 4532 4533
mp 180 4515 4534
intro 4535
dne 4536
intro 4537
gen 4538
mp 4513 4514 4539
imp 1519 89
imp 1399 1562
imp 1400 1562
imp 251 1087
all 4544
all 4545
imp 4546 940
imp 4547 89
imp 4548 89
imp 247 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
= 64 17
imp 4558 89
imp 4557 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 1400 89
imp 4565 1418
imp 1412 4566
imp 4567 89
imp 4564 4568
imp 4569 89
imp 4570 89
imp 4543 4571
imp 4572 89
imp 4573 89
imp 4542 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
spec 4230 0 1973
imp 1519 1562
imp 191 1562
imp 251 999
all 4583
all 4584
imp 4585 940
imp 4586 89
imp 4587 89
imp 247 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
= 64 5
imp 4597 89
imp 4596 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 192 1529
imp 1469 4604
imp 4605 89
imp 4603 4606
imp 4607 89
imp 4608 89
imp 4582 4609
imp 4610 89
imp 4611 89
imp 4581 4612
imp 4613 89
spec 4577 1 1973
mp 4581 1973 4171
mp 4582 1973 4171
imp 4128 291
imp 4618 89
imp 4619 89
imp 247 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 56 89
imp 4628 4629
imp 4630 89
spec 4601 51 1973
spec 302 17 1973
mp 4628 1973 4633
mp 56 4634 2278
intro 4635
mp 4631 4632 4636
intro 4637
mp 4603 1973 4638
intro 4205
mp 4605 4639 4640
intro 4641
mp 4608 4617 4642
intro 4643
mp 4611 4616 4644
intro 4645
mp 4614 4615 4646
intro 4647
mp 4579 4580 4648
intro 4649
mp 4232 1973 4650
intro 4651
imp 2334 89
all 4653
imp 4654 89
imp 2426 89
all 4656
imp 4657 89
imp 495 4658
spec 4659 1 1973
+ 234 1
= 4661 17
imp 4662 89
all 4663
imp 4664 89
= 7 234
imp 4666 89
all 4667
imp 4668 89
* 51 17
s 4670
= 169 4671
imp 4672 89
all 4673
imp 4674 89
+ 4671 1
= 4676 5
imp 4677 89
all 4678
imp 4679 89
imp 4680 186
imp 4675 4681
s 55
spec 4528 4683 4529
spec 4682 5 4684
= 193 4683
= 6 1
imp 4687 186
spec 110 193 1973
spec 4688 4683 4689
= 1 234
= 234 1
+ 1 51
spec 15 1 1973
spec 14 51 4694
+ 5 51
= 1 4696
= 4696 1
+ 1 0
s 4699
+ 5 0
s 4701
= 4702 193
add0 1
law 4704
refl 4700
law 4706
subst 4703 4699 1 4705 4707
addS 1 0
law 4709
subst 4698 4700 193 4708 4710
refl 4693
law 4712
subst 4697 4693 193 4711 4713
= 234 193
refl 4683
law 4716
subst 4715 55 1 2278 4717
subst 4692 193 4693 4714 4718
subst 4692 4693 304 4695 4719
subst 4691 4683 304 4720 4717
subst 4687 4693 304 4695 4714
subst 4687 304 4683 4721 4722
mp 4686 4690 4723
mp 4669 4685 4724
* 127 5
+ 4726 1
= 4727 17
imp 4728 89
all 4729
imp 4730 89
= 4661 4726
imp 4732 89
all 4733
imp 4734 89
* 267 17
= 4676 4736
imp 4737 89
all 4738
imp 4739 89
+ 4736 1
= 4741 5
imp 4742 89
all 4743
imp 4744 89
imp 4745 4680
imp 4740 4746
* 51 112
s 4748
+ 4749 1
= 4750 17
imp 4751 89
all 4752
imp 4753 89
= 4750 5
imp 4755 89
all 4756
imp 4757 89
imp 108 4758
imp 4754 4759
all 4760
spec 125 4683 1973
spec 4761 326 4762
spec 4747 5 4763
* 267 5
= 4676 4765
imp 4766 89
all 4767
imp 4768 89
imp 108 4769
imp 313 4770
imp 1233 4771
* 584 5
= 4676 4773
imp 4774 89
all 4775
imp 4776 89
imp 108 4777
imp 313 4778
imp 1641 4779
all 4780
= 4676 148
imp 4782 89
all 4783
imp 4784 89
imp 108 4785
imp 313 4786
imp 1469 4787
all 4788
all 4789
spec 1456 51 1973
spec 4790 112 4791
spec 4781 1 4792
spec 4772 1 4793
imp 1399 89
imp 2499 89
= 7 267
imp 4797 89
all 4798
imp 4799 89
imp 4796 4800
spec 631 112 1973
spec 4801 51 4802
mp 4795 4803 1973
mp 1412 4794 4804
= 0 1
imp 4806 89
imp 4807 317
imp 97 4808
spec 210 0 1973
spec 4809 1 4810
mp 97 4811 4533
= 17 1
= 1413 0
subst 2176 1 0 1973 2226
mul0 112
law 4816
subst 4814 0 1 4815 4817
= 1 4726
refl 326
law 4820
subst 4819 326 5 1973 4821
subst 4813 326 0 4818 4822
mp 1400 1973 4823
intro 4824
subst 191 0 1 1973 3955
mp 191 4825 4826
intro 4827
mp 4807 4812 4828
mp 317 4805 4829
spec 92 1 1973
mp 92 4830 4831
mp 4735 4764 4832
= 4726 1
imp 4834 4745
spec 110 326 1973
spec 4835 5 4836
mp 1209 4837 1973
mp 4731 4833 4838
mp 4665 4725 4839
mp 451 4660 4840
imp 2577 89
all 4842
imp 4843 89
imp 2677 89
all 4845
imp 4846 89
imp 2761 3034
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 3015 2732
imp 2726 4853
imp 4854 89
imp 4852 4855
imp 4856 89
imp 4857 89
imp 3032 4858
imp 4859 89
imp 4860 89
imp 2747 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
= 371 0
imp 2584 4870
imp 2005 4870
= 169 2979
imp 4873 89
all 4874
imp 4875 89
imp 4876 2603
all 4877
all 4878
s 1281
* 4880 5
s 4881
= 737 4882
imp 4883 89
all 4884
imp 4885 89
* 1 4882
+ 4887 112
= 17 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4886 4893
imp 4894 89
imp 4895 89
imp 4879 4896
imp 4897 89
imp 4898 89
imp 247 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 2008
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 2635
imp 4913 89
imp 4914 89
imp 4872 4915
imp 4916 89
imp 4917 89
imp 4871 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
spec 4867 168 1973
= 168 0
imp 2365 4925
imp 1598 4925
= 169 2883
imp 4928 89
all 4929
imp 4930 89
imp 4931 2383
all 4932
all 4933
s 861
* 4935 5
s 4936
= 737 4937
imp 4938 89
all 4939
imp 4940 89
* 1 4937
+ 4942 112
= 17 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4941 4948
imp 4949 89
imp 4950 89
imp 4934 4951
imp 4952 89
imp 4953 89
imp 247 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 2852
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 1642 3774
imp 2406 4968
imp 4969 89
imp 4967 4970
imp 4971 89
imp 4972 89
imp 4927 4973
imp 4974 89
imp 4975 89
imp 4926 4976
imp 4977 89
spec 4921 5 1973
mp 2365 1973 1973
intro 4980
dne 4981
intro 4982
mp 4926 1973 4983
mp 1598 1973 1973
intro 4985
dne 4986
intro 4987
mp 4927 1973 4988
= 169 1281
imp 4990 89
all 4991
imp 4992 89
imp 4993 1616
all 4994
all 4995
* 112 795
s 4997
+ 4998 1
s 635
* 5000 5
s 5001
= 4999 5002
imp 5003 89
all 5004
imp 5005 89
* 1 5002
+ 5007 4997
= 17 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5006 5013
imp 5014 89
imp 5015 89
imp 4996 5016
imp 5017 89
imp 5018 89
imp 247 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
* 1 584
* 5028 5
= 5029 127
imp 5030 89
imp 5027 5031
imp 5032 89
spec 4965 5028 1973
* 112 1234
s 5035
+ 5036 1
= 5037 4937
imp 5038 89
all 5039
imp 5040 89
+ 4942 5035
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 89
imp 4934 5050
imp 5051 89
imp 5052 89
imp 247 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 2542 5061
imp 755 2603
all 5063
all 5064
imp 5065 849
imp 5066 89
imp 5067 89
imp 247 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 865 2603
all 5077
all 5078
* 112 1600
s 5080
+ 5081 1
= 5082 874
imp 5083 89
all 5084
imp 5085 89
+ 879 5080
= 17 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5086 5092
imp 5093 89
imp 5094 89
imp 5079 5095
imp 5096 89
imp 5097 89
imp 247 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5076 5106
all 5107
spec 902 584 1973
spec 5108 17 5109
spec 5062 1 5110
mp 1675 5111 1973
mp 5027 1973 5112
* 830 17
= 5114 1
* 584 64
* 5 17
* 591 5117
= 5118 1
* 584 112
= 5118 2407
refl 5116
law 5122
subst 5121 64 112 1973 5123
subst 5119 5120 127 1973 5124
* 1 909
= 1 5118
* 1 4773
* 591 17
* 5 5129
= 5130 59
* 1 591
= 2407 5132
spec 66 584 1973
spec 5133 5 5134
refl 5128
law 5136
subst 5131 4773 909 5135 5137
* 830 1
* 5 2407
= 5139 5140
spec 86 1 1973
spec 85 584 5142
spec 5141 5 5143
* 1643 5
* 591 5
* 5146 17
= 5147 1364
spec 5133 1 5134
refl 5145
law 5150
subst 5148 1643 5028 5149 5151
= 1 5147
* 5146 1
* 591 59
= 5154 5155
* 762 5
* 5157 1
* 762 59
= 5158 5159
all 5160
spec 86 584 1973
spec 5161 1 5162
spec 5156 5 5163
subst 5153 5145 5116 5164 5151
subst 5119 5145 5029 5152 5165
subst 5119 5029 5128 5144 5166
subst 5119 5128 5126 5138 5167
subst 5127 5116 5126 5168 5123
subst 5115 5128 5126 5138 5144
subst 5115 5126 5116 5169 5170
subst 5115 5116 127 5125 5171
mp 5030 5113 5172
intro 5173
mp 5033 5034 5174
intro 5175
mp 4967 1973 5176
mp 2406 1973 1973
= 267 1
= 2407 0
refl 112
law 5181
subst 1756 112 0 1973 5182
mul0 584
law 5184
subst 5180 0 112 5183 5185
* 591 127
= 1 5187
refl 5120
law 5189
subst 5188 5120 127 1973 5190
subst 5179 5120 0 5186 5191
mp 1598 1973 5192
intro 5193
mp 1372 5178 5194
intro 5195
intro 5196
mp 4969 5177 5197
intro 5198
mp 4972 4989 5199
intro 5200
mp 4975 4984 5201
intro 5202
mp 4978 4979 5203
intro 5204
mp 4923 4924 5205
intro 5206
intro 5207
mp 1265 1973 1973
intro 5209
intro 5210
mp 2053 1973 5211
intro 5212
dne 5213
mp 1265 5208 5214
intro 5215
mp 1675 1973 1973
intro 5217
intro 5218
mp 2053 1973 5219
intro 5220
dne 5221
mp 1675 5216 5222
intro 5223
mp 2054 5224 1973
mp 4869 1973 5225
intro 5226
gen 5227
mp 2056 1973 5228
intro 5229
dne 5230
intro 5231
mp 2059 1973 1973
intro 5233
intro 5234
mp 2061 1973 5235
intro 5236
dne 5237
mp 2059 5232 5238
intro 5239
mp 2057 1973 1973
intro 5241
intro 5242
mp 2061 1973 5243
intro 5244
dne 5245
mp 2057 5240 5246
intro 5247
mp 2062 1973 1973
intro 5249
intro 5250
mp 2064 1973 5251
intro 5252
dne 5253
mp 2062 5248 5254
intro 5255
mp 2064 1973 3923
intro 5257
dne 5258
mp 1402 5256 5259
intro 5260
mp 2065 1973 1973
intro 5262
intro 5263
mp 2067 1973 5264
intro 5265
dne 5266
mp 2065 5261 5267
intro 5268
mp 1660 1973 1973
intro 5270
intro 5271
mp 2067 1973 5272
intro 5273
dne 5274
mp 1660 5269 5275
intro 5276
mp 2068 5277 1973
mp 4847 1973 5278
intro 5279
gen 5280
mp 2070 1973 5281
intro 5282
dne 5283
mp 4844 1973 5284
intro 5285
gen 5286
mp 4444 4841 5287
intro 5288
dne 5289
mp 4655 1973 5290
intro 5291
gen 5292
mp 1211 1973 5293
intro 5294
dne 5295
mp 4232 1973 5296
intro 5297
mp 1529 4652 5298
intro 5299
dne 5300
mp 4232 1973 5301
intro 5302
mp 191 1973 1973
intro 5304
dne 5305
intro 5306
intro 5307
mp 4605 4639 5308
intro 5309
mp 4608 4617 5310
intro 5311
mp 4611 4616 5312
intro 5313
mp 4614 4615 5314
intro 5315
mp 4579 4580 5316
intro 5317
mp 4232 1973 5318
intro 5319
mp 192 5303 5320
intro 5321
dne 5322
mp 4232 1973 5323
intro 5324
= 232 51
imp 5326 89
all 5327
imp 5328 89
spec 181 51 1973
imp 707 4112
imp 1412 5331
imp 108 4112
imp 1507 5333
all 5334
spec 125 231 1973
spec 5335 17 5336
spec 5332 51 5337
mp 1469 5338 1973
mp 1519 5339 1973
mp 5329 5330 5340
intro 5341
dne 5342
intro 5343
intro 5344
mp 4605 4639 5345
intro 5346
mp 4608 4617 5347
intro 5348
mp 4611 4616 5349
intro 5350
mp 4614 4615 5351
intro 5352
mp 4579 4580 5353
intro 5354
mp 4232 1973 5355
intro 5356
mp 4541 5325 5357
intro 5358
dne 5359
intro 5360
= 7 127
imp 5362 89
all 5363
imp 5364 89
imp 5365 4658
spec 5366 1 1973
imp 121 186
imp 812 5368
spec 4528 5 4529
spec 5369 17 5370
mp 451 5371 1973
= 737 6
imp 5373 89
all 5374
imp 5375 89
imp 5376 121
spec 340 5 1973
spec 5377 17 5378
mp 658 5379 1973
mp 447 5372 5380
mp 495 5367 5381
intro 5382
gen 5383
mp 4498 5361 5384
intro 5385
gen 5386
intro 5387
gen 5388
mp 4507 4540 5389
mp 4487 4504 5390
gen 5391
mp 1465 4484 5392
intro 5393
* 633 17
+ 5395 1
= 5396 148
imp 5397 89
all 5398
imp 5399 89
= 1446 5395
imp 5401 89
all 5402
imp 5403 89
* 635 112
= 1112 5405
imp 5406 89
all 5407
imp 5408 89
+ 5405 1
= 5410 5
imp 5411 89
all 5412
imp 5413 89
= 1112 5
imp 5415 89
all 5416
imp 5417 89
imp 5414 5418
imp 5409 5419
* 584 127
s 5421
+ 5422 1
= 5423 17
imp 5424 89
all 5425
imp 5426 89
= 5423 5
imp 5428 89
all 5429
imp 5430 89
imp 108 5431
imp 5427 5432
all 5433
* 371 5
s 148
spec 125 5436 1973
spec 5434 5435 5437
spec 5420 70 5438
+ 146 51
+ 5440 1
= 5441 5395
imp 5442 89
all 5443
imp 5444 89
= 1446 5440
imp 5446 89
all 5447
imp 5448 89
+ 1110 51
= 1112 5450
imp 5451 89
all 5452
imp 5453 89
+ 5450 1
= 5455 5
imp 5456 89
all 5457
imp 5458 89
imp 5459 5418
imp 5454 5460
+ 148 51
spec 5434 5462 5437
spec 5461 5435 5463
= 5436 5462
= 1445 1
imp 5466 5418
spec 110 5436 1973
spec 5467 5462 5468
* 5 112
+ 51 5470
= 1 5440
= 5440 1
+ 5470 51
* 17 127
+ 5475 1
+ 1 5475
= 5476 5477
spec 15 5470 1973
spec 5478 51 5479
= 5440 4693
= 1413 3007
spec 66 112 1973
spec 5482 5 5483
refl 5462
law 5485
subst 5481 148 5470 5484 5486
subst 5473 5474 5471 5480 5487
subst 5472 5462 5471 5488 5486
s 5470
+ 5475 51
= 1 5491
= 5491 1
+ 5470 0
s 5494
+ 5475 0
s 5496
= 5497 193
add0 5470
law 5499
refl 5495
law 5501
subst 5498 5494 5470 5500 5502
addS 5470 0
law 5504
subst 5493 5495 5490 5503 5505
refl 5474
law 5507
subst 5492 5474 5490 5506 5508
= 1445 193
refl 5436
law 5511
subst 5510 148 5470 5484 5512
subst 5466 5490 5474 5509 5513
subst 5466 5474 5471 5480 5514
subst 5466 5471 5462 5489 5515
mp 5465 5469 5516
mp 5449 5464 5517
+ 146 17
+ 5519 1
= 5520 5395
imp 5521 89
all 5522
imp 5523 89
= 5441 5519
imp 5525 89
all 5526
imp 5527 89
+ 1110 112
= 5455 5529
imp 5530 89
all 5531
imp 5532 89
+ 5529 1
= 5534 5
imp 5535 89
all 5536
imp 5537 89
imp 5538 5459
imp 5533 5539
+ 5421 51
+ 5541 1
= 5542 17
imp 5543 89
all 5544
imp 5545 89
= 5542 5
imp 5547 89
all 5548
imp 5549 89
imp 108 5550
imp 5546 5551
all 5552
+ 148 5
spec 125 5462 1973
spec 5553 5554 5555
spec 5540 5435 5556
= 147 146
imp 5558 89
all 5559
imp 5560 89
+ 1110 1
= 5562 1110
imp 5563 89
all 5564
imp 5565 89
+ 1110 5
= 5455 5567
imp 5568 89
all 5569
imp 5570 89
imp 317 5571
imp 5566 5572
+ 5421 1
= 5574 5421
imp 5575 89
all 5576
imp 5577 89
+ 5421 17
+ 5579 1
+ 5421 5
= 5580 5581
imp 5582 89
all 5583
imp 5584 89
imp 108 5585
imp 5578 5586
all 5587
* 591 267
+ 5589 1
= 5590 112
imp 5591 89
all 5592
imp 5593 89
+ 5589 17
+ 5595 1
= 5596 135
imp 5597 89
all 5598
imp 5599 89
imp 108 5600
imp 5594 5601
all 5602
all 5603
spec 144 148 1973
spec 5604 148 5605
spec 5588 51 5606
spec 5573 5 5607
spec 92 148 1973
mp 5561 5608 5609
mp 313 5610 1973
mp 5528 5557 5611
= 5554 5435
= 5519 1
imp 5614 5538
spec 110 5554 1973
spec 5615 5435 5616
+ 5 5470
= 1 5395
= 5395 1
+ 51 112
* 5621 5
+ 51 127
* 5623 17
= 5624 1
+ 233 148
+ 4670 146
= 5627 1
+ 5 148
+ 17 146
= 5630 25
refl 5629
law 5632
subst 5631 148 5470 5484 5633
+ 1 146
= 5627 5635
spec 56 5 1973
refl 5626
law 5638
subst 5636 233 5 5637 5639
subst 5628 5629 5618 5634 5640
* 5623 1
+ 55 1413
= 5642 5643
+ 51 5
* 5645 1
+ 55 59
= 5646 5647
all 5648
spec 80 51 1973
spec 5649 112 5650
spec 5644 5 5651
subst 5625 5626 5618 5641 5652
= 5395 1364
= 633 1
+ 112 51
+ 1 127
= 128 5657
spec 15 112 1973
spec 5658 51 5659
+ 127 51
= 1 5661
= 5661 1
+ 112 0
s 5664
+ 127 0
s 5666
= 5667 193
add0 112
law 5669
refl 5665
law 5671
subst 5668 5664 112 5670 5672
addS 112 0
law 5674
subst 5663 5665 371 5673 5675
refl 5656
law 5677
subst 5662 5656 371 5676 5678
subst 5655 5656 5621 5660 5679
refl 5435
law 5681
subst 5654 371 5621 5680 5682
subst 5620 5622 5618 5653 5683
subst 5619 5435 5618 5684 5682
+ 5470 5
spec 5478 5 5479
= 5519 42
refl 5554
law 5689
subst 5688 148 5470 5484 5690
subst 5614 5686 5618 5687 5691
subst 5614 5618 5435 5685 5692
mp 5613 5617 5693
mp 5524 5612 5694
mp 5445 5518 5695
mp 5404 5439 5696
= 1836 127
imp 5698 89
all 5699
imp 5700 89
= 5410 4726
imp 5702 89
all 5703
imp 5704 89
imp 121 5705
imp 5701 5706
= 1864 267
imp 5708 89
all 5709
imp 5710 89
* 861 17
+ 5712 1
= 5713 4765
imp 5714 89
all 5715
imp 5716 89
imp 108 5717
imp 5711 5718
all 5719
+ 1281 1
= 5721 112
imp 5722 89
all 5723
imp 5724 89
* 1281 17
+ 5726 1
= 5727 148
imp 5728 89
all 5729
imp 5730 89
imp 108 5731
imp 5725 5732
all 5733
all 5734
spec 157 371 1973
spec 5735 17 5736
spec 5720 5 5737
spec 5707 1 5738
mp 1444 5739 1973
mp 108 5740 1973
mp 5400 5697 5741
intro 5742
intro 5743
intro 5744
gen 5745
gen 5746
gen 5747
gen 5748
mp 1457 5394 5749
intro 5750
mp 1412 1973 1973
mp 1219 5752 1973
intro 5753
mp 1420 5754 3902
intro 5755
mp 1408 5756 3910
intro 5757
mp 1423 5758 3918
intro 5759
mp 1402 5760 3926
intro 5761
mp 1426 5762 3934
intro 5763
mp 1401 5764 3942
intro 5765
mp 1429 5766 1973
intro 5767
intro 5768
intro 5769
gen 5770
gen 5771
gen 5772
gen 5773
mp 1440 5751 5774
intro 5775
intro 4097
gen 5777
intro 5778
gen 5779
gen 5780
gen 5781
gen 5782
mp 1435 5776 5783
intro 5784
= 5117 127
imp 1339 1171
imp 5787 89
imp 5788 89
imp 247 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
= 634 1283
imp 5798 89
all 5799
imp 5800 89
+ 1288 127
= 17 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5801 5807
imp 5808 89
imp 5809 89
imp 1619 5810
imp 5811 89
imp 5812 89
imp 247 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 1630 104
imp 5821 5822
= 634 2885
imp 5824 89
all 5825
imp 5826 89
+ 2890 127
= 17 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5827 5833
imp 5834 89
imp 5835 89
imp 2882 5836
imp 5837 89
imp 5838 89
imp 247 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 2910 104
imp 5847 5848
all 5849
imp 2650 1054
imp 5851 89
imp 5852 89
imp 247 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 2661 104
imp 5861 5862
all 5863
all 5864
spec 1070 267 1973
spec 5865 112 5866
spec 5850 1 5867
spec 5823 5 5868
mp 1363 5869 1973
mp 5797 5870 1973
subst 1631 1 5 5871 1973
intro 5872
mp 1365 1973 1973
intro 5874
intro 5875
mp 1367 1973 5876
intro 5877
dne 5878
mp 1365 5873 5879
intro 5880
mp 1363 1973 1973
intro 5882
intro 5883
mp 1367 1973 5884
intro 5885
dne 5886
mp 1363 5881 5887
intro 5888
mp 1368 5889 1973
mp 5786 1973 5890
intro 5891
gen 5892
mp 1370 1973 5893
intro 5894
dne 5895
intro 5896
mp 1379 1973 1973
intro 5898
intro 5899
mp 1381 1973 5900
intro 5901
dne 5902
mp 1379 5897 5903
intro 5904
mp 1371 1973 1973
intro 5906
intro 5907
mp 1381 1973 5908
intro 5909
dne 5910
mp 1371 5905 5911
intro 5912
mp 1382 1973 1973
intro 5914
intro 5915
mp 1384 1973 5916
intro 5917
dne 5918
mp 1382 5913 5919
intro 5920
mp 1336 1973 1973
intro 5922
intro 5923
mp 1384 1973 5924
intro 5925
dne 5926
mp 1336 5921 5927
intro 5928
mp 1385 1973 1973
intro 5930
intro 5931
mp 1387 1973 5932
intro 5933
dne 5934
mp 1385 5929 5935
intro 5936
mp 1334 1973 1973
intro 5938
intro 5939
mp 1387 1973 5940
intro 5941
dne 5942
mp 1334 5937 5943
intro 5944
mp 1388 5945 1973
intro 5946
intro 5947
gen 5948
gen 5949
gen 5950
gen 5951
gen 5952
mp 1395 5785 5953
intro 5954
imp 1264 89
all 5956
imp 755 1616
all 5958
all 5959
imp 5960 849
imp 5961 89
imp 5962 89
imp 247 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
spec 907 127 1973
spec 5974 5 5975
imp 4281 89
all 5977
imp 755 2383
all 5979
all 5980
imp 5981 849
imp 5982 89
imp 5983 89
imp 247 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
spec 907 267 1973
spec 5995 127 5996
* 17 591
* 5998 1
= 5999 267
imp 6000 89
all 6001
imp 6002 89
* 17 112
= 5999 6004
imp 6005 89
all 6006
imp 6007 89
* 112 762
* 6009 1
= 6010 148
imp 6011 89
all 6012
imp 6013 89
imp 6014 2631
imp 1219 6015
* 146 1
= 6017 4726
imp 6018 89
all 6019
imp 6020 89
imp 6021 1200
imp 1372 6022
all 6023
spec 1228 5 1973
spec 6024 584 6025
spec 6016 17 6026
subst 1509 5 0 1973 3789
spec 49 17 1973
subst 3792 0 5 6028 6029
= 1 6004
refl 5117
law 6032
subst 6031 5117 127 1973 6033
subst 5179 5117 0 6030 6034
mp 1598 1973 6035
intro 6036
mp 4565 6027 6037
= 6010 5
imp 6039 89
all 6040
imp 6041 89
subst 6042 127 5117 6034 1973
mp 6008 6038 6043
mp 2921 1973 6044
intro 6045
= 5999 5
imp 6047 89
all 6048
imp 6049 89
= 6010 17
imp 6051 89
all 6052
imp 6053 89
imp 1200 6042
imp 6054 6055
* 127 795
* 6057 1
= 6058 17
imp 6059 89
all 6060
imp 6061 89
= 6058 5
imp 6063 89
all 6064
imp 6065 89
imp 1200 6066
imp 6062 6067
all 6068
spec 1216 909 1973
spec 6069 1 6070
spec 6056 127 6071
imp 4931 1616
all 6073
all 6074
s 6057
+ 6076 1
= 6077 4937
imp 6078 89
all 6079
imp 6080 89
+ 4942 6057
= 17 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6081 6087
imp 6088 89
imp 6089 89
imp 6075 6090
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
= 634 584
imp 6102 89
all 6103
imp 6104 89
= 1836 591
imp 6106 89
all 6107
imp 6108 89
imp 4876 2383
all 6110
all 6111
* 267 1234
s 6113
+ 6114 1
= 6115 4882
imp 6116 89
all 6117
imp 6118 89
+ 4887 6113
= 17 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
imp 6127 89
imp 6112 6128
imp 6129 89
imp 6130 89
imp 247 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 4308 6042
imp 6139 6140
imp 6109 6141
= 1864 762
imp 6143 89
all 6144
imp 6145 89
= 169 3065
imp 6147 89
all 6148
imp 6149 89
imp 6150 2603
all 6151
all 6152
s 2883
* 6154 5
s 6155
= 634 6156
imp 6157 89
all 6158
imp 6159 89
* 1 6156
+ 6161 127
= 17 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 6160 6167
imp 6168 89
imp 6169 89
imp 6153 6170
imp 6171 89
imp 6172 89
imp 247 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 4335 1200
imp 6181 6182
imp 6146 6183
all 6184
s 1600
= 169 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 2703
all 6191
all 6192
s 2979
* 6194 5
s 6195
= 634 6196
imp 6197 89
all 6198
imp 6199 89
* 1 6196
+ 6201 127
= 17 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 6200 6207
imp 6208 89
imp 6209 89
imp 6193 6210
imp 6211 89
imp 6212 89
imp 247 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 2761 1200
imp 6221 6222
imp 5725 6223
all 6224
all 6225
imp 1152 3165
all 6227
all 6228
imp 6229 1171
imp 6230 89
imp 6231 89
imp 247 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 3224 1200
imp 6240 6241
imp 132 6242
all 6243
all 6244
all 6245
spec 1207 584 1973
spec 6246 371 6247
spec 6226 267 6248
spec 6185 909 6249
spec 6142 1 6250
= 1592 127
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
spec 3496 112 3497
mp 6256 6257 1973
mp 6105 6251 6258
= 5037 4882
imp 6260 89
all 6261
imp 6262 89
+ 4887 5035
= 17 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6263 6269
imp 6270 89
imp 6271 89
imp 6112 6272
imp 6273 89
imp 6274 89
imp 247 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 2949 6283
spec 5108 112 5109
spec 6284 5 6285
mp 1966 6286 1973
mp 6101 6259 6287
mp 4281 6288 1973
mp 6050 6072 6289
spec 4309 1 1973
mp 4281 6291 1973
mp 440 6290 6292
mp 6003 6046 6293
intro 6294
imp 2949 1631
spec 6296 5 1973
mp 1966 6297 1973
mp 5786 6295 6298
mp 89 1973 6299
intro 6300
gen 6301
mp 5978 5997 6302
intro 6303
dne 6304
mp 89 1973 6305
intro 6306
gen 6307
mp 5957 5976 6308
intro 6309
dne 6310
intro 6311
dne 6312
intro 6313
mp 1315 1973 6314
imp 2511 89
all 6316
spec 5995 17 5996
= 70 267
imp 6319 89
all 6320
imp 6321 89
= 1413 17
imp 6323 89
all 6324
imp 6325 89
imp 1200 1417
imp 6326 6327
all 6328
spec 1216 5 1973
spec 6329 1 6330
spec 1214 127 6331
imp 4270 5836
imp 6333 89
imp 6334 89
imp 247 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
= 2361 267
imp 6344 89
all 6345
imp 6346 89
= 1836 2981
imp 6348 89
all 6349
imp 6350 89
+ 2986 267
= 17 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6351 6357
imp 6358 89
imp 6359 89
imp 4297 6360
imp 6361 89
imp 6362 89
imp 247 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 2949 1212
imp 6371 6372
imp 6347 6373
= 2580 584
imp 6375 89
all 6376
imp 6377 89
= 634 3067
imp 6379 89
all 6380
imp 6381 89
+ 3072 127
= 17 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6382 6388
imp 6389 89
imp 6390 89
imp 4324 6391
imp 6392 89
imp 6393 89
imp 247 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 2879 2603
all 6403
all 6404
imp 6405 2899
imp 6406 89
imp 6407 89
imp 247 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 1200
imp 6402 6417
imp 6378 6418
all 6419
= 2681 112
imp 6421 89
all 6422
imp 6423 89
= 169 2587
imp 6425 89
all 6426
imp 6427 89
imp 6428 2703
all 6429
all 6430
* 6186 5
s 6432
= 634 6433
imp 6434 89
all 6435
imp 6436 89
* 1 6433
+ 6438 127
= 17 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6437 6444
imp 6445 89
imp 6446 89
imp 6431 6447
imp 6448 89
imp 6449 89
imp 247 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 6222
imp 6424 6459
all 6460
all 6461
spec 6246 267 6247
spec 6462 112 6463
spec 6420 5 6464
spec 6374 1 6465
mp 6255 6466 1973
mp 6343 6467 1973
mp 2511 6468 1973
mp 1200 6332 6469
spec 438 17 1973
spec 6296 1 1973
mp 2511 6472 1973
mp 1365 6471 6473
intro 6474
mp 440 6470 6475
mp 6322 1973 6476
intro 6477
gen 6478
mp 6317 6318 6479
intro 6480
dne 6481
intro 6482
gen 6483
intro 6484
mp 1316 6315 6485
intro 6486
intro 6487
intro 6488
intro 6489
intro 6490
gen 6491
gen 6492
gen 6493
gen 6494
gen 6495
mp 1328 5955 6496
intro 6497
spec 328 1 1973
= 127 193
imp 6500 89
all 6501
spec 198 112 1973
mp 1372 6503 1973
= 148 17
* 148 193
= 6506 220
* 146 193
* 112 193
= 6508 6509
= 146 112
imp 6510 6511
* 1110 193
= 6513 221
= 1110 5
imp 6514 6515
all 6516
spec 229 148 1973
spec 6517 17 6518
spec 6512 1 6519
= 6017 326
* 146 267
= 6522 1
* 127 112
* 6524 5
* 267 127
* 6526 17
= 6527 1
* 1 267
= 1268 6529
spec 66 127 1973
spec 6530 17 6531
subst 6528 146 5475 6532 1973
* 5 2279
= 1 6527
* 2279 5
* 127 267
* 6537 17
= 6538 1
* 5 127
* 112 6540
* 17 267
* 127 6542
= 6543 1
* 5470 127
* 5475 1
* 17 1413
= 6546 6547
* 148 1
* 112 59
= 6549 6550
all 6551
spec 86 5 1973
spec 6552 112 6553
spec 6548 127 6554
* 148 127
= 6522 6529
refl 6556
law 6558
subst 6557 148 5470 5484 6559
= 1 6522
* 127 70
= 6017 6562
* 4765 1
* 267 59
= 6564 6565
all 6566
spec 86 112 1973
spec 6567 5 6568
spec 6563 127 6569
subst 6561 6556 6541 6570 6559
subst 6544 6556 6545 6560 6571
subst 6544 6545 6534 6555 6572
* 112 4726
* 127 4736
= 6575 1413
spec 6530 5 6531
refl 6574
law 6578
subst 6576 4726 6540 6577 6579
* 6537 1
* 127 1268
= 6581 6582
spec 6567 127 6568
spec 6583 5 6584
subst 6539 6574 6541 6580 6585
subst 6539 6541 6534 6573 6586
= 6527 1364
spec 6530 112 6531
refl 6525
law 6590
subst 6588 6524 2279 6589 6591
subst 6528 6536 6534 6587 6592
subst 6535 6525 6534 6593 6591
subst 6523 6545 6534 6555 6560
subst 6523 6534 6525 6594 6595
subst 6523 6525 5475 6533 6596
subst 6521 127 193 1973 6597
mp 6507 6520 6598
mp 6505 1973 6599
intro 6600
gen 6601
mp 6502 6504 6602
intro 6603
dne 6604
mp 1197 6499 6605
intro 6606
mp 330 1973 6607
intro 6608
gen 6609
mp 1223 1973 6610
intro 6611
dne 6612
intro 6613
intro 6614
gen 6615
gen 6616
gen 6617
mp 1229 6498 6618
intro 6619
= 1268 112
imp 6621 89
all 6622
imp 6623 89
* 127 59
= 6625 17
spec 6622 59 1973
* 267 69
= 6628 1
* 4726 1
* 4736 5
= 6631 1
= 6631 64
refl 6630
law 6634
subst 6633 4726 112 1973 6635
subst 6632 326 17 1973 6636
= 1 6631
* 4736 1
* 267 70
= 6639 6640
* 4773 1
* 584 59
= 6642 6643
all 6644
spec 86 127 1973
spec 6645 5 6646
spec 6641 1 6647
subst 6638 6630 6625 6648 6635
subst 6629 6630 17 6637 6649
mp 6626 6627 6650
intro 6651
mp 6624 1973 6652
intro 6653
gen 6654
mp 329 1973 6655
intro 6656
dne 6657
mp 6326 1973 6658
intro 6659
gen 6660
mp 329 1973 6661
intro 6662
dne 6663
intro 6664
intro 6665
gen 6666
gen 6667
gen 6668
mp 1217 6620 6669
intro 6670
spec 5995 1 5996
= 1413 112
imp 6673 89
all 6674
imp 6675 89
= 1836 1283
imp 6677 89
all 6678
imp 6679 89
+ 1288 267
= 17 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6680 6686
imp 6687 89
imp 6688 89
imp 1619 6689
imp 6690 89
imp 6691 89
imp 247 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
s 5120
+ 6701 1
= 6702 1283
imp 6703 89
all 6704
imp 6705 89
+ 1288 5120
= 17 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6706 6712
imp 6713 89
imp 6714 89
imp 1619 6715
imp 6716 89
imp 6717 89
imp 247 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
s 5187
+ 6727 1
= 6728 2885
imp 6729 89
all 6730
imp 6731 89
+ 2890 5187
= 17 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6732 6738
imp 6739 89
imp 6740 89
imp 2882 6741
imp 6742 89
imp 6743 89
imp 247 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 2910 4834
imp 6752 6753
= 634 2981
imp 6755 89
all 6756
imp 6757 89
+ 2986 127
= 17 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6758 6764
imp 6765 89
imp 6766 89
imp 2978 6767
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
imp 3006 104
imp 6778 6779
all 6780
imp 2750 1054
imp 6782 89
imp 6783 89
imp 247 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 2761 104
imp 6792 6793
all 6794
all 6795
spec 1070 584 1973
spec 6796 127 6797
spec 6781 326 6798
spec 6754 17 6799
imp 583 2383
all 6801
all 6802
s 5435
= 6728 6804
imp 6805 89
all 6806
imp 6807 89
* 1 6804
+ 6809 5187
= 17 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6808 6815
imp 6816 89
imp 6817 89
imp 6803 6818
imp 6819 89
imp 6820 89
imp 247 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
+ 1600 591
= 169 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 2383
all 6835
all 6836
* 591 112
s 6838
+ 6839 1
+ 795 267
s 6841
* 6842 5
s 6843
= 6840 6844
imp 6845 89
all 6846
imp 6847 89
* 1 6844
+ 6849 6838
= 17 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
imp 6857 89
imp 6837 6858
imp 6859 89
imp 6860 89
imp 247 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 2397 6869
+ 2367 584
= 169 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 2603
all 6876
all 6877
* 762 112
s 6879
+ 6880 1
+ 1234 127
s 6882
* 6883 5
s 6884
= 6881 6885
imp 6886 89
all 6887
imp 6888 89
* 1 6885
+ 6890 6879
= 17 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6889 6896
imp 6897 89
imp 6898 89
imp 6878 6899
imp 6900 89
imp 6901 89
imp 247 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 5076 6910
all 6911
= 1864 2885
imp 6913 89
all 6914
imp 6915 89
+ 2890 584
= 17 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6916 6922
imp 6923 89
imp 6924 89
imp 4270 6925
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
imp 755 2703
all 6937
all 6938
imp 6939 849
imp 6940 89
imp 6941 89
imp 247 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
+ 2587 584
= 169 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 2703
all 6956
all 6957
+ 1600 127
s 6959
* 6960 5
s 6961
= 1112 6962
imp 6963 89
all 6964
imp 6965 89
* 1 6962
+ 6967 1110
= 17 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6966 6973
imp 6974 89
imp 6975 89
imp 6958 6976
imp 6977 89
imp 6978 89
imp 247 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6950 6987
all 6988
all 6989
imp 4308 6990
imp 755 3165
all 6992
all 6993
imp 6994 849
imp 6995 89
imp 6996 89
imp 247 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 1106 3165
all 7006
all 7007
imp 7008 1130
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
imp 7005 7019
all 7020
all 7021
imp 5076 7022
all 7023
spec 1147 584 1973
spec 7024 267 7025
spec 6991 112 7026
mp 6936 7027 1973
spec 6912 5 7028
spec 6870 1 7029
mp 5971 7030 1973
subst 6829 547 127 1973 7031
mp 6726 6800 7032
mp 6700 7033 1973
= 326 326
= 1413 4726
imp 7036 89
spec 7037 1 1973
mp 7035 7038 4821
intro 7039
subst 1272 326 17 7034 7040
mp 6676 1973 7041
intro 7042
gen 7043
mp 5973 6672 7044
intro 7045
dne 7046
mp 330 1973 7047
intro 7048
gen 7049
mp 131 1973 7050
intro 7051
dne 7052
intro 7053
intro 7054
intro 7055
gen 7056
gen 7057
gen 7058
gen 7059
gen 7060
mp 1208 6671 7061
intro 7062
imp 865 1087
all 7064
all 7065
imp 7066 968
imp 7067 89
imp 7068 89
imp 247 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
+ 762 861
= 169 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 1087
all 7083
all 7084
+ 584 633
s 7086
* 7087 5
s 7088
= 1112 7089
imp 7090 89
all 7091
imp 7092 89
* 1 7089
+ 7094 1110
= 17 7095
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 7093 7100
imp 7101 89
imp 7102 89
imp 7085 7103
imp 7104 89
imp 7105 89
imp 247 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7077 7114
all 7115
imp 1143 7116
all 7117
+ 591 0
= 169 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 999
all 7124
all 7125
s 6524
+ 7127 1
+ 267 0
s 7129
* 7130 5
s 7131
= 7128 7132
imp 7133 89
all 7134
imp 7135 89
* 1 7132
+ 7137 6524
= 17 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7136 7143
imp 7144 89
imp 7145 89
imp 7126 7146
imp 7147 89
imp 7148 89
imp 247 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 4596 7157
all 7158
ind 1143
+ 762 0
= 169 7161
imp 7162 89
all 7163
imp 7164 89
imp 7165 1087
all 7166
all 7167
+ 584 0
s 7169
* 7170 5
s 7171
= 737 7172
imp 7173 89
all 7174
imp 7175 89
* 1 7172
+ 7177 112
= 17 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7176 7183
imp 7184 89
imp 7185 89
imp 7168 7186
imp 7187 89
imp 7188 89
imp 247 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
= 1 69
= 70 17
imp 4557 952
spec 954 112 1973
spec 7200 1 7201
mp 4596 7202 1973
subst 2176 1 51 7203 2226
spec 53 5 1973
subst 7199 51 1 7204 7205
refl 59
law 7207
subst 7198 59 5 7206 7208
imp 583 1087
all 7210
all 7211
= 1836 6804
imp 7213 89
all 7214
imp 7215 89
+ 6809 267
= 17 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7216 7222
imp 7223 89
imp 7224 89
imp 7212 7225
imp 7226 89
imp 7227 89
imp 247 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
+ 17 0
= 1 5664
add0 17
law 7239
refl 7237
law 7241
subst 7238 7237 17 7240 7242
subst 7236 17 7237 7243 1973
subst 7197 5 59 7209 7244
intro 7245
gen 7246
mp 7159 7160 7247
= 5 6529
imp 7249 89
imp 1264 7250
imp 7251 89
imp 7252 89
all 7253
imp 4993 1250
all 7255
all 7256
= 737 5002
imp 7258 89
all 7259
imp 7260 89
+ 5007 112
= 17 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 7261 7267
imp 7268 89
imp 7269 89
imp 7257 7270
imp 7271 89
imp 7272 89
imp 247 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
= 5 5028
imp 7282 89
imp 2511 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7281 7288
imp 865 1616
all 7290
all 7291
imp 7292 968
imp 7293 89
imp 7294 89
imp 247 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
= 5 5132
imp 7304 89
imp 2397 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7303 7310
all 7311
spec 1040 127 1973
spec 7312 5 7313
spec 7289 1 7314
mp 7077 7315 1973
+ 795 1281
= 169 7317
imp 7318 89
all 7319
imp 7320 89
imp 7321 1250
all 7322
all 7323
+ 591 635
s 7325
* 7326 5
s 7327
= 5423 7328
imp 7329 89
all 7330
imp 7331 89
* 1 7328
+ 7333 5421
= 17 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7332 7339
imp 7340 89
imp 7341 89
imp 7324 7342
imp 7343 89
imp 7344 89
imp 247 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
+ 1234 2883
= 169 7354
imp 7355 89
all 7356
imp 7357 89
imp 7358 1616
all 7359
all 7360
s 7078
* 7362 5
s 7363
= 737 7364
imp 7365 89
all 7366
imp 7367 89
* 1 7364
+ 7369 112
= 17 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 7368 7375
imp 7376 89
imp 7377 89
imp 7361 7378
imp 7379 89
imp 7380 89
imp 247 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
* 326 267
* 4726 584
= 7391 1
* 112 6529
* 127 909
= 7394 1413
subst 1509 5 6529 1973 3789
refl 7393
law 7397
subst 7395 6529 5 7396 7398
* 1 869
= 1 7394
= 7394 1
* 1030 267
* 6540 1
* 5 1413
= 7404 7405
spec 85 112 5142
spec 7406 267 7407
= 7391 5028
spec 5482 1 5483
refl 7390
law 7411
subst 7409 326 1030 7410 7412
= 1 7391
= 6630 6625
spec 6567 1 6568
spec 7415 267 7416
subst 7414 7390 7393 7417 7412
subst 7402 7390 7403 7413 7418
subst 7402 7403 7400 7408 7419
subst 7401 7393 7400 7420 7398
subst 7392 7403 7400 7408 7413
subst 7392 7400 7393 7421 7422
subst 7392 7393 148 7399 7423
imp 583 1616
all 7425
all 7426
* 5187 795
s 7428
+ 7429 1
= 7430 6804
imp 7431 89
all 7432
imp 7433 89
+ 6809 7428
= 17 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7434 7440
imp 7441 89
imp 7442 89
imp 7427 7443
imp 7444 89
imp 7445 89
imp 247 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
s 133
+ 127 168
+ 267 112
s 7457
= 7458 1
+ 17 127
+ 51 7460
+ 267 371
= 1 7462
= 7462 1
+ 51 17
+ 127 7465
+ 267 5621
= 7467 1
+ 51 133
+ 51 7457
= 7470 304
+ 1 267
= 1329 7472
spec 15 127 1973
spec 7473 17 7474
refl 7469
law 7476
subst 7471 133 7460 7475 7477
+ 267 304
+ 51 1329
= 7479 7480
+ 584 8
+ 5 1592
= 7482 7483
all 7484
spec 34 127 1973
spec 7485 51 7486
spec 7481 17 7487
subst 7468 7469 7461 7478 7488
= 7462 1329
= 371 1
+ 17 51
+ 1 112
= 113 7493
spec 15 17 1973
spec 7494 51 7495
= 1 5656
= 5656 1
s 7237
= 5665 193
refl 7499
law 7501
subst 7500 7237 17 7240 7502
addS 17 0
law 7504
subst 7498 7499 168 7503 7505
refl 7492
law 7507
subst 7497 7492 168 7506 7508
subst 7491 7492 7465 7496 7509
refl 7456
law 7511
subst 7490 168 7465 7510 7512
subst 7464 7466 7461 7489 7513
subst 7463 7456 7461 7514 7512
+ 7460 51
+ 112 267
+ 7517 51
= 7518 1
+ 17 5623
+ 112 304
+ 51 113
= 7521 7522
+ 127 8
+ 5 128
= 7524 7525
all 7526
spec 34 17 1973
spec 7527 51 7528
spec 7523 127 7529
+ 17 5661
+ 267 51
+ 112 7532
= 7533 113
spec 7473 51 7474
refl 7531
law 7536
subst 7534 5661 5623 7535 7537
+ 7517 1
+ 112 1329
= 7539 7540
+ 127 5
+ 7542 1
= 7543 7524
all 7544
spec 23 17 1973
spec 7545 127 7546
spec 7541 51 7547
subst 7519 7531 7520 7538 7548
subst 7519 7520 7461 7530 7549
s 7460
= 1 7518
+ 7460 0
s 7553
+ 7517 0
s 7555
= 7556 193
add0 7460
law 7558
refl 7554
law 7560
subst 7557 7553 7460 7559 7561
addS 7460 0
law 7563
subst 7519 7554 7551 7562 7564
refl 7516
law 7566
subst 7552 7516 7551 7565 7567
= 7458 193
refl 7455
law 7570
subst 7569 133 7460 7475 7571
subst 7459 7551 7516 7568 7572
subst 7459 7516 7461 7550 7573
subst 7459 7461 7456 7515 7574
+ 795 591
= 169 7576
imp 7577 89
all 7578
imp 7579 89
imp 7580 1250
all 7581
all 7582
+ 591 267
s 7584
* 7585 5
s 7586
= 6702 7587
imp 7588 89
all 7589
imp 7590 89
* 1 7587
+ 7592 5120
= 17 7593
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 7591 7598
imp 7599 89
imp 7600 89
imp 7583 7601
imp 7602 89
imp 7603 89
imp 247 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
+ 1234 762
= 169 7613
imp 7614 89
all 7615
imp 7616 89
imp 7617 1616
all 7618
all 7619
s 1102
* 7621 5
s 7622
= 737 7623
imp 7624 89
all 7625
imp 7626 89
* 1 7623
+ 7628 112
= 17 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 7627 7634
imp 7635 89
imp 7636 89
imp 7620 7637
imp 7638 89
imp 7639 89
imp 247 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
s 7613
= 169 7649
imp 7650 89
all 7651
imp 7652 89
imp 7653 1616
all 7654
all 7655
s 7621
* 7657 5
s 7658
= 4999 7659
imp 7660 89
all 7661
imp 7662 89
* 1 7659
+ 7664 4997
= 17 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7663 7670
imp 7671 89
imp 7672 89
imp 7656 7673
imp 7674 89
imp 7675 89
imp 247 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7648 7684
imp 865 2383
all 7686
all 7687
= 5037 874
imp 7689 89
all 7690
imp 7691 89
+ 879 5035
= 17 7693
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
imp 7692 7698
imp 7699 89
imp 7700 89
imp 7688 7701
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
imp 5992 7712
all 7713
spec 902 267 1973
spec 7714 133 7715
spec 7685 326 7716
= 6840 7623
imp 7718 89
all 7719
imp 7720 89
+ 7628 6838
= 17 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7721 7727
imp 7728 89
imp 7729 89
imp 7620 7730
imp 7731 89
imp 7732 89
imp 247 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 2511 7741
spec 7742 1 1973
mp 1264 7743 1973
mp 7612 7717 7744
subst 7454 7455 7456 7575 7745
subst 7389 7390 148 7424 7746
intro 7747
mp 7249 1973 1973
intro 7749
intro 7750
mp 7251 1973 7751
intro 7752
dne 7753
mp 7249 7748 7754
intro 7755
mp 1264 1973 1973
intro 7757
intro 7758
mp 7251 1973 7759
intro 7760
dne 7761
mp 1264 7756 7762
intro 7763
mp 7252 7764 1973
mp 7353 1973 7765
intro 7766
gen 7767
mp 7254 7316 7768
intro 7769
dne 7770
intro 7771
gen 7772
intro 7773
gen 7774
mp 7118 7248 7775
intro 7776
gen 7777
gen 7778
gen 7779
mp 1148 7063 7780
intro 7781
imp 4993 999
all 7783
all 7784
= 634 5002
imp 7786 89
all 7787
imp 7788 89
+ 5007 127
= 17 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7789 7795
imp 7796 89
imp 7797 89
imp 7785 7798
imp 7799 89
imp 7800 89
imp 247 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7785 7270
imp 7810 89
imp 7811 89
imp 247 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 104
imp 7809 7821
all 7822
all 7823
imp 1069 7824
all 7825
= 634 234
imp 7827 89
all 7828
imp 7829 89
+ 239 127
= 17 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7830 7836
imp 7837 89
imp 7838 89
imp 4128 7839
imp 7840 89
imp 7841 89
imp 247 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 4139 104
imp 7850 7851
all 7852
all 7853
ind 1069
imp 4596 952
spec 954 17 1973
spec 7856 1 7857
mp 4139 7858 1973
subst 2176 1 51 7859 2226
spec 7856 5 7857
mp 7850 7861 1973
subst 4813 51 1 7860 7862
intro 7863
intro 7864
gen 7865
gen 7866
mp 7854 7855 7867
= 17 3007
imp 7869 89
imp 1929 7870
imp 7871 89
imp 7872 89
all 7873
imp 4931 1087
all 7875
all 7876
imp 7877 4951
imp 7878 89
imp 7879 89
imp 247 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 1308 7250
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7888 7893
imp 865 1250
all 7895
all 7896
imp 7897 968
imp 7898 89
imp 7899 89
imp 247 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 1675 7283
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7908 7913
all 7914
spec 1040 112 1973
spec 7915 17 7916
spec 7894 5 7917
mp 7809 7918 1973
= 17 6529
imp 7920 89
imp 1308 7921
imp 7922 89
imp 7923 89
all 7924
= 634 4937
imp 7926 89
all 7927
imp 7928 89
+ 4942 127
= 17 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7929 7935
imp 7936 89
imp 7937 89
imp 7877 7938
imp 7939 89
imp 7940 89
imp 247 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 4876 1250
all 7950
all 7951
imp 7952 4896
imp 7953 89
imp 7954 89
imp 247 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 4281 7283
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7963 7968
spec 7312 112 7313
spec 7969 5 7970
mp 7949 7971 1973
* 17 584
= 7973 1
mp 7920 1973 1973
intro 7975
intro 7976
mp 7922 1973 7977
intro 7978
dne 7979
refl 17
law 7981
subst 1749 17 6529 7980 7982
= 7973 5028
imp 1280 5810
imp 7985 89
imp 7986 89
imp 247 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
= 1836 2885
imp 7996 89
all 7997
imp 7998 89
+ 2890 267
= 17 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7999 8005
imp 8006 89
imp 8007 89
imp 4270 8008
imp 8009 89
imp 8010 89
imp 247 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 4281 4813
imp 8019 8020
imp 4297 6767
imp 8022 89
imp 8023 89
imp 247 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 4308 104
imp 8032 8033
all 8034
spec 8035 5 1973
spec 8021 1 8036
= 112 268
imp 8038 89
imp 7995 8039
mp 7995 1973 1973
intro 8041
intro 8042
mp 8040 1973 8043
intro 8044
dne 8045
mp 7995 8037 8046
mp 1308 1973 1973
intro 8048
intro 8049
mp 7922 1973 8050
intro 8051
dne 8052
mp 1308 8047 8053
refl 268
law 8055
subst 7984 5 1 8054 8056
subst 7974 6529 17 7983 8057
mp 8038 1973 1973
intro 8059
intro 8060
mp 8040 1973 8061
intro 8062
dne 8063
subst 3395 268 17 8058 8064
mp 2850 1973 8065
intro 8066
gen 8067
mp 7925 7972 8068
intro 8069
dne 8070
mp 37 1973 8071
intro 8072
gen 8073
mp 7874 7919 8074
intro 8075
dne 8076
intro 8077
intro 8078
gen 8079
gen 8080
intro 8081
gen 8082
mp 7826 7868 8083
gen 8084
mp 1071 7782 8085
intro 8086
imp 7874 89
= 112 6529
imp 8089 89
imp 1308 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
* 635 17
s 8096
= 7 8097
imp 8098 89
all 8099
imp 8100 89
* 1 8097
+ 8102 5
= 112 8103
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
imp 8101 8108
imp 8109 89
imp 8110 89
all 8111
= 267 259
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 257 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
all 8122
spec 408 5 1973
spec 8123 1 8124
spec 406 112 8125
= 127 5028
imp 8127 89
imp 4281 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
spec 8131 1 1973
= 127 240
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 238 8139
imp 8140 89
= 584 259
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 257 8146
imp 8147 89
= 584 1079
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 1078 8153
imp 8154 89
imp 8148 8155
imp 1152 8156
all 8157
all 8158
= 169 1157
imp 8160 89
all 8161
imp 8162 89
+ 1162 17
= 127 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 8163 8169
imp 8170 89
imp 8171 89
imp 8159 8172
imp 8173 89
imp 8174 89
imp 8141 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
spec 1306 17 1973
= 232 4671
imp 8182 89
all 8183
imp 8184 89
* 1 4671
+ 8186 51
= 112 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 8185 8192
imp 8193 89
* 271 127
s 8195
= 986 8196
imp 8197 89
all 8198
imp 8199 89
* 1 8196
+ 8201 984
= 267 8202
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
imp 8200 8207
imp 8208 89
imp 819 8209
imp 983 8210
all 8211
all 8212
imp 8213 8111
imp 8214 89
imp 8215 89
imp 8194 8216
imp 8217 89
spec 8178 5 1973
mp 8194 1973 1973
= 737 2883
imp 8221 89
all 8222
imp 8223 89
= 7 456
imp 8225 89
all 8226
imp 8227 89
* 1 456
+ 8229 5
= 584 8230
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
imp 8228 8235
imp 8236 89
s 371
* 8238 267
s 8239
= 1074 8240
imp 8241 89
all 8242
imp 8243 89
* 1 8240
+ 8245 1072
= 584 8246
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 8244 8251
imp 8252 89
imp 8237 8253
imp 8224 8254
* 271 584
s 8256
= 1237 8257
imp 8258 89
all 8259
imp 8260 89
* 1 8257
+ 8262 1235
= 591 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 8261 8268
imp 8269 89
imp 600 8270
imp 4876 8271
all 8272
spec 8273 5 1973
spec 8255 1 8274
= 2361 1281
imp 8276 89
all 8277
imp 8278 89
= 737 762
imp 8280 89
all 8281
imp 8282 89
= 2580 5
imp 8284 89
all 8285
imp 8286 89
imp 8287 4525
imp 8283 8288
= 634 17
imp 8290 89
all 8291
imp 8292 89
= 634 5
imp 8294 89
all 8295
imp 8296 89
imp 108 8297
imp 8293 8298
all 8299
spec 125 6 1973
spec 8300 584 8301
spec 8289 861 8302
mp 983 8303 1973
spec 102 584 1973
mp 8279 8304 8305
mp 4993 8275 8306
mp 819 8307 1973
intro 8308
intro 8309
gen 8310
gen 8311
mp 8213 1973 8312
mp 8110 8313 1973
intro 8314
mp 8215 8220 8315
intro 8316
mp 8218 8219 8317
intro 8318
mp 8180 8181 8319
intro 8320
mp 1308 1973 8321
* 5000 17
s 8323
= 911 8324
imp 8325 89
all 8326
imp 8327 89
* 1 8324
+ 8329 909
= 112 8330
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 8328 8335
imp 8336 89
= 634 8324
imp 8338 89
all 8339
imp 8340 89
+ 8329 127
= 112 8342
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 8341 8347
imp 8348 89
* 4935 112
s 8350
= 1836 8351
imp 8352 89
all 8353
imp 8354 89
* 1 8351
+ 8356 267
= 127 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8355 8362
imp 8363 89
= 7 8351
imp 8365 89
all 8366
imp 8367 89
+ 8356 5
= 127 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 8368 8374
imp 8375 89
imp 8376 3395
imp 8364 8377
* 4880 127
s 8379
= 169 8380
imp 8381 89
all 8382
imp 8383 89
* 1 8380
+ 8385 17
= 267 8386
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 8384 8391
imp 8392 89
= 7 8380
imp 8394 89
all 8395
imp 8396 89
+ 8385 5
= 267 8398
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 8397 8403
imp 8404 89
imp 8405 104
imp 8393 8406
all 8407
= 169 456
imp 8409 89
all 8410
imp 8411 89
+ 8229 17
= 584 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8412 8418
imp 8419 89
imp 8237 104
imp 8420 8421
all 8422
all 8423
= 591 534
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 532 8429
imp 8430 89
= 591 689
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
imp 688 8436
imp 8437 89
imp 8438 104
imp 8431 8439
all 8440
all 8441
all 8442
spec 702 17 1973
spec 8443 5 8444
spec 8424 633 8445
spec 8408 112 8446
spec 8378 6529 8447
mp 8349 8448 1973
= 1836 635
imp 8450 89
all 8451
imp 8452 89
= 1864 861
imp 8454 89
all 8455
imp 8456 89
* 861 112
s 8458
= 7 8459
imp 8460 89
all 8461
imp 8462 89
* 1 8459
+ 8464 5
= 127 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
= 832 8351
imp 8473 89
all 8474
imp 8475 89
+ 8356 830
= 127 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8476 8482
imp 8483 89
imp 8472 8484
imp 8457 8485
imp 4993 8210
all 8487
spec 8488 127 1973
spec 8486 1 8489
spec 92 633 1973
mp 8453 8490 8491
mp 8110 8492 1973
mp 8337 8449 8493
mp 8089 8322 8494
intro 8495
mp 8092 8134 8496
intro 8497
mp 8133 1973 8498
intro 8499
gen 8500
mp 8112 8126 8501
intro 8502
dne 8503
intro 8504
mp 967 1973 1973
intro 8506
intro 8507
mp 969 1973 8508
intro 8509
dne 8510
mp 967 8505 8511
intro 8512
mp 868 1973 1973
intro 8514
intro 8515
mp 969 1973 8516
intro 8517
dne 8518
mp 868 8513 8519
intro 8520
mp 970 1973 1973
intro 8522
intro 8523
mp 972 1973 8524
intro 8525
dne 8526
mp 970 8521 8527
intro 8528
mp 247 1973 1973
intro 8530
intro 8531
mp 972 1973 8532
intro 8533
dne 8534
mp 247 8529 8535
intro 8536
mp 973 8537 1973
mp 8095 1973 8538
intro 8539
gen 8540
mp 975 1973 8541
intro 8542
dne 8543
mp 8088 1973 8544
intro 8545
gen 8546
mp 978 1973 8547
intro 8548
dne 8549
intro 8550
gen 8551
gen 8552
gen 8553
mp 1041 8087 8554
intro 8555
= 5 51
= 17 51
= 634 4671
imp 8559 89
all 8560
imp 8561 89
+ 8186 127
= 112 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8562 8568
imp 8569 89
= 7 4671
imp 8571 89
all 8572
imp 8573 89
+ 8186 5
= 112 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8574 8580
imp 8581 89
= 112 1
imp 8582 8583
imp 8570 8584
= 169 4749
imp 8586 89
all 8587
imp 8588 89
* 1 4749
+ 8590 17
= 127 8591
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 8589 8596
imp 8597 89
= 7 4749
imp 8599 89
all 8600
imp 8601 89
+ 8590 5
= 127 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
imp 8602 8608
imp 8609 89
imp 8610 104
imp 8598 8611
all 8612
= 584 534
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 532 8618
imp 8619 89
= 584 689
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
imp 688 8625
imp 8626 89
imp 8627 104
imp 8620 8628
all 8629
all 8630
all 8631
spec 702 5 1973
spec 8632 1 8633
spec 700 0 8634
spec 8613 17 8635
spec 8585 51 8636
mp 939 8637 1973
mp 247 8638 1973
intro 8639
mp 939 1973 1973
intro 8641
intro 8642
mp 941 1973 8643
intro 8644
dne 8645
mp 939 8640 8646
intro 8647
mp 927 1973 1973
intro 8649
intro 8650
mp 941 1973 8651
intro 8652
dne 8653
mp 927 8648 8654
intro 8655
mp 942 1973 1973
intro 8657
intro 8658
mp 944 1973 8659
intro 8660
dne 8661
mp 942 8656 8662
intro 8663
mp 944 1973 8532
intro 8665
dne 8666
mp 247 8664 8667
intro 8668
mp 945 8669 1973
mp 8558 1973 8670
intro 8671
gen 8672
mp 947 1973 8673
intro 8674
dne 8675
mp 8557 1973 8676
intro 8677
gen 8678
mp 950 1973 8679
intro 8680
dne 8681
intro 8682
gen 8683
gen 8684
mp 955 8556 8685
intro 8686
imp 979 89
all 8688
imp 8689 89
imp 906 8690
all 8691
imp 951 89
all 8693
imp 8694 89
ind 906
spec 8693 51 1973
mp 302 8697 2310
intro 8698
mp 8695 8696 8699
imp 7820 89
all 8701
imp 8702 89
spec 8701 1364 1973
* 112 584
s 8705
+ 8706 1
= 8707 5002
imp 8708 89
all 8709
imp 8710 89
+ 5007 8705
= 17 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8711 8717
imp 8718 89
imp 8719 89
imp 7785 8720
imp 8721 89
imp 8722 89
imp 247 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 1029 8731
* 112 591
s 8733
+ 8734 1
= 8735 874
imp 8736 89
all 8737
imp 8738 89
+ 879 8733
= 17 8740
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 8739 8745
imp 8746 89
imp 8747 89
imp 7066 8748
imp 8749 89
imp 8750 89
imp 247 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 1101 8759
all 8760
spec 902 17 1973
spec 8761 5 8762
spec 8732 1 8763
mp 860 8764 1973
mp 899 8704 8765
intro 8766
mp 8703 1973 8767
intro 8768
gen 8769
mp 905 1973 8770
intro 8771
dne 8772
intro 8773
gen 8774
mp 8692 8700 8775
gen 8776
mp 908 8687 8777
intro 8778
* 127 584
s 8780
+ 8781 1
= 8782 5002
imp 8783 89
all 8784
imp 8785 89
+ 5007 8780
= 17 8787
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
imp 8786 8792
imp 8793 89
imp 8794 89
imp 7785 8795
imp 8796 89
imp 8797 89
imp 247 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
* 267 591
s 8807
+ 8808 1
= 8809 4937
imp 8810 89
all 8811
imp 8812 89
+ 4942 8807
= 17 8814
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 8813 8819
imp 8820 89
imp 8821 89
imp 7877 8822
imp 8823 89
imp 8824 89
imp 247 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
= 7 453
imp 8834 89
all 8835
imp 8836 89
* 1 453
+ 8838 5
= 584 8839
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
imp 8837 8844
imp 8845 89
imp 8846 266
imp 4931 8847
all 8848
all 8849
imp 8850 89
imp 8821 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 600 266
imp 4876 8859
all 8860
all 8861
imp 8862 89
imp 4895 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
= 795 764
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 761 8876
imp 8877 89
imp 8878 266
imp 755 8879
all 8880
all 8881
imp 8882 89
imp 751 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
all 8891
all 8892
spec 787 5 1973
spec 8893 1 8894
spec 785 371 8895
spec 8871 5475 8896
* 584 762
s 8898
+ 8899 1
= 8900 4882
imp 8901 89
all 8902
imp 8903 89
+ 4887 8898
= 17 8905
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
imp 8904 8910
imp 8911 89
imp 8912 89
imp 7952 8913
imp 8914 89
imp 8915 89
imp 247 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 6150 1616
all 8925
all 8926
* 591 795
s 8928
+ 8929 1
= 8930 6156
imp 8931 89
all 8932
imp 8933 89
+ 6161 8928
= 17 8935
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
imp 8934 8940
imp 8941 89
imp 8942 89
imp 8927 8943
imp 8944 89
imp 8945 89
imp 247 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
= 112 240
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 238 8959
imp 8960 89
= 267 1242
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 1241 8966
imp 8967 89
imp 8119 8968
imp 4876 8969
all 8970
all 8971
= 112 8905
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 8904 8977
imp 8978 89
imp 8979 89
imp 8972 8980
imp 8981 89
imp 8982 89
imp 8961 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
spec 8952 5 1973
spec 8986 1 1973
= 232 4749
imp 8991 89
all 8992
imp 8993 89
+ 8590 51
= 127 8995
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 8994 9000
imp 9001 89
= 304 861
imp 9003 89
all 9004
imp 9005 89
= 304 1281
imp 9007 89
all 9008
imp 9009 89
* 51 127
s 9011
= 7 9012
imp 9013 89
all 9014
imp 9015 89
* 1 9012
+ 9017 5
= 267 9018
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
imp 9016 9023
imp 9024 89
imp 9025 8582
imp 9010 9026
spec 8849 0 1973
spec 9027 51 9028
spec 308 267 1973
mp 9006 9029 9030
mp 9002 9031 1973
mp 247 1973 9032
= 5 591
imp 9034 89
* 271 267
s 9036
= 1074 9037
imp 9038 89
all 9039
imp 9040 89
* 1 9037
+ 9042 1072
= 584 9043
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
imp 9041 9048
imp 9049 89
+ 271 1
= 9051 2883
imp 9052 89
all 9053
imp 9054 89
+ 8238 1
= 9056 2979
imp 9057 89
all 9058
imp 9059 89
* 8238 584
s 9061
= 7 9062
imp 9063 89
all 9064
imp 9065 89
* 1 9062
+ 9067 5
= 591 9068
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 9066 9073
imp 9074 89
* 8238 127
s 9076
= 7 9077
imp 9078 89
all 9079
imp 9080 89
* 1 9077
+ 9082 5
= 267 9083
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 9081 9088
imp 9089 89
imp 9075 9090
imp 9060 9091
* 1 762
imp 771 8846
imp 6150 9094
all 9095
spec 9096 6 1973
spec 9092 9093 9097
= 9056 6
imp 9099 89
all 9100
imp 9101 89
imp 4525 9102
spec 175 6 1973
spec 9103 591 9104
mp 1152 9105 1973
mp 9055 9098 9106
= 737 795
imp 9108 89
all 9109
imp 9110 89
* 371 584
s 9112
= 7 9113
imp 9114 89
all 9115
imp 9116 89
* 1 9113
+ 9118 5
= 591 9119
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
imp 9117 9124
imp 9125 89
= 1237 9062
imp 9127 89
all 9128
imp 9129 89
+ 9067 1235
= 591 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 9130 9136
imp 9137 89
imp 9126 9138
imp 9111 9139
* 271 591
s 9141
= 1603 9142
imp 9143 89
all 9144
imp 9145 89
* 1 9142
+ 9147 1601
= 762 9148
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 9146 9153
imp 9154 89
imp 771 9155
imp 2879 9156
all 9157
spec 9158 5 1973
spec 9140 1 9159
mp 1152 9160 1973
all 9096
imp 6190 805
all 9163
all 9164
= 737 2979
imp 9166 89
all 9167
imp 9168 89
imp 696 9126
imp 9169 9170
imp 9165 9171
s 2367
= 169 9173
imp 9174 89
all 9175
imp 9176 89
* 168 795
s 9178
= 7 9179
imp 9180 89
all 9181
imp 9182 89
* 1 9179
+ 9184 5
= 1234 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 9183 9190
imp 9191 89
imp 9192 771
imp 9177 9193
all 9194
all 9195
imp 8846 771
imp 6150 9197
imp 9196 9198
all 9199
* 168 1234
s 9201
= 7 9202
imp 9203 89
all 9204
imp 9205 89
* 1 9202
+ 9207 5
= 1600 9208
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 9206 9213
imp 9214 89
imp 9215 804
imp 583 9216
all 9217
all 9218
imp 600 804
imp 812 9220
imp 9219 9221
all 9222
all 9223
* 168 1600
s 9225
= 7 9226
imp 9227 89
all 9228
imp 9229 89
* 1 9226
+ 9231 5
= 2367 9232
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
imp 9230 9237
imp 9238 89
= 1234 593
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
imp 590 9244
imp 9245 89
imp 9239 9246
imp 583 9247
all 9248
all 9249
= 762 715
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 713 9255
imp 9256 89
imp 9257 9192
imp 812 9258
imp 9250 9259
all 9260
all 9261
all 9262
* 168 2367
s 9264
= 7 9265
imp 9266 89
all 9267
imp 9268 89
* 1 9265
+ 9270 5
= 2587 9271
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9269 9276
imp 9277 89
imp 9278 600
imp 583 9279
all 9280
all 9281
imp 819 9215
imp 812 9283
imp 9282 9284
all 9285
all 9286
all 9287
all 9288
= 2687 797
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
imp 794 9294
imp 9295 89
imp 9296 600
imp 583 9297
all 9298
all 9299
= 2367 593
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
imp 590 9305
imp 9306 89
imp 819 9307
imp 812 9308
imp 9300 9309
all 9310
all 9311
all 9312
all 9313
all 9314
spec 828 267 1973
spec 9315 127 9316
spec 9289 112 9317
spec 9263 17 9318
spec 9224 1281 9319
spec 9200 5 9320
spec 9172 1 9321
mp 9162 9322 1973
mp 4931 9323 1973
mp 266 9324 1973
mp 8846 9161 9325
mp 9050 9107 9326
intro 9327
= 25 762
imp 9329 89
all 9330
imp 9331 89
imp 4813 89
imp 9333 4525
imp 121 9334
spec 210 5 1973
spec 9335 591 9336
spec 5377 591 5378
mp 4931 9338 1973
mp 9332 9337 9339
mp 9035 9340 1973
mp 1152 9328 9341
mp 1086 1973 9342
intro 9343
* 17 1234
s 9345
+ 9346 1
s 6
* 9348 127
s 9349
= 9347 9350
imp 9351 89
all 9352
imp 9353 89
* 1 9350
+ 9355 9345
= 267 9356
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 9354 9361
imp 9362 89
subst 1509 5 591 1973 3789
* 6194 127
s 9365
= 1237 9366
imp 9367 89
all 9368
imp 9369 89
* 1 9366
+ 9371 1235
= 267 9372
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 9370 9377
imp 9378 89
* 2883 112
s 9380
= 7 9381
imp 9382 89
all 9383
imp 9384 89
* 1 9381
+ 9386 5
= 127 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9385 9392
imp 9393 89
= 5721 9381
imp 9395 89
all 9396
imp 9397 89
+ 9386 591
= 127 9399
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
imp 9398 9404
imp 9405 89
+ 2883 1
* 2979 127
s 9408
= 9407 9409
imp 9410 89
all 9411
imp 9412 89
* 1 9409
+ 9414 762
= 267 9415
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 9413 9420
imp 9421 89
= 7 9409
imp 9423 89
all 9424
imp 9425 89
+ 9414 5
= 267 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 9426 9432
imp 9433 89
= 591 1
imp 9434 9435
imp 9422 9436
* 3065 267
s 9438
= 169 9439
imp 9440 89
all 9441
imp 9442 89
* 1 9439
+ 9444 17
= 584 9445
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 9443 9450
imp 9451 89
= 7 9439
imp 9453 89
all 9454
imp 9455 89
+ 9444 5
= 584 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 9456 9462
imp 9463 89
imp 9464 104
imp 9452 9465
all 9466
= 169 9113
imp 9468 89
all 9469
imp 9470 89
+ 9118 17
= 591 9472
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
imp 9471 9477
imp 9478 89
imp 9126 104
imp 9479 9480
all 9481
all 9482
= 762 534
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 532 9488
imp 9489 89
= 762 689
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 688 9495
imp 9496 89
imp 9497 104
imp 9490 9498
all 9499
all 9500
all 9501
spec 702 112 1973
spec 9502 17 9503
spec 9483 591 9504
spec 9467 584 9505
spec 9437 1 9506
* 2883 267
s 9508
= 5721 9509
imp 9510 89
all 9511
imp 9512 89
* 1 9509
+ 9514 591
= 584 9515
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
imp 9513 9520
imp 9521 89
= 9407 2883
imp 9523 89
all 9524
imp 9525 89
+ 2979 1
= 9527 2979
imp 9528 89
all 9529
imp 9530 89
* 2979 584
s 9532
= 7 9533
imp 9534 89
all 9535
imp 9536 89
* 1 9533
+ 9538 5
= 591 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9537 9544
imp 9545 89
imp 9546 9434
imp 9531 9547
spec 9096 591 1973
spec 9548 584 9549
spec 92 1281 1973
mp 9526 9550 9551
mp 9522 9552 1973
mp 9406 9507 9553
= 169 497
imp 9555 89
all 9556
imp 9557 89
* 1 497
+ 9559 17
= 267 9560
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 9558 9565
imp 9566 89
subst 9567 5 591 1973 1973
mp 9394 9554 9568
subst 9379 584 1 9569 1973
subst 9363 591 5 9364 9570
mp 1086 1973 9571
intro 9572
mp 9035 9344 9573
intro 9574
dne 9575
intro 9576
intro 9577
gen 9578
gen 9579
mp 7877 1973 9580
mp 8821 9581 1973
intro 9582
mp 8824 9033 9583
intro 9584
mp 8827 8990 9585
intro 9586
mp 8988 8989 9587
intro 9588
intro 9589
mp 8850 1973 1973
intro 9591
intro 9592
mp 8852 1973 9593
intro 9594
dne 9595
mp 8850 9590 9596
intro 9597
mp 8821 1973 1973
intro 9599
intro 9600
mp 8852 1973 9601
intro 9602
dne 9603
mp 8821 9598 9604
intro 9605
mp 8853 9606 1973
mp 8954 1973 9607
intro 9608
gen 9609
mp 8855 1973 9610
intro 9611
dne 9612
mp 8924 1973 9613
intro 9614
gen 9615
mp 8858 8897 9616
intro 9617
dne 9618
intro 9619
mp 751 1973 1973
intro 9621
intro 9622
mp 850 1973 9623
intro 9624
dne 9625
mp 751 9620 9626
intro 9627
mp 848 1973 1973
intro 9629
intro 9630
mp 850 1973 9631
intro 9632
dne 9633
mp 848 9628 9634
intro 9635
mp 851 1973 1973
intro 9637
intro 9638
mp 853 1973 9639
intro 9640
dne 9641
mp 851 9636 9642
intro 9643
mp 853 1973 8532
intro 9645
dne 9646
mp 247 9644 9647
intro 9648
mp 854 9649 1973
mp 8833 1973 9650
intro 9651
gen 9652
mp 856 1973 9653
intro 9654
dne 9655
mp 8806 1973 9656
intro 9657
gen 9658
mp 859 1973 9659
intro 9660
dne 9661
intro 9662
gen 9663
gen 9664
gen 9665
mp 903 8779 9666
intro 9667
* 371 591
s 9669
= 7 9670
imp 9671 89
all 9672
imp 9673 89
* 1 9670
+ 9675 5
= 762 9676
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
imp 9674 9681
imp 9682 89
imp 9683 89
all 9684
imp 804 89
all 9686
imp 9687 89
= 1234 259
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 257 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
all 9698
spec 408 584 1973
spec 9699 267 9700
spec 9688 5 9701
= 169 9670
imp 9703 89
all 9704
imp 9705 89
+ 9675 17
= 762 9707
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
imp 9706 9712
imp 9713 89
* 633 762
s 9715
= 7 9716
imp 9717 89
all 9718
imp 9719 89
* 1 9716
+ 9721 5
= 795 9722
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 9720 9727
imp 9728 89
* 633 584
s 9730
= 169 9731
imp 9732 89
all 9733
imp 9734 89
* 1 9731
+ 9736 17
= 591 9737
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 9735 9742
imp 9743 89
= 7 9731
imp 9745 89
all 9746
imp 9747 89
+ 9736 5
= 591 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 9748 9754
imp 9755 89
imp 9756 104
imp 9744 9757
* 635 591
s 9759
= 169 9760
imp 9761 89
all 9762
imp 9763 89
* 1 9760
+ 9765 17
= 762 9766
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 9764 9771
imp 9772 89
= 7 9760
imp 9774 89
all 9775
imp 9776 89
+ 9765 5
= 762 9778
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
imp 9777 9783
imp 9784 89
imp 9785 104
imp 9773 9786
all 9787
* 371 762
s 9789
= 169 9790
imp 9791 89
all 9792
imp 9793 89
* 1 9790
+ 9795 17
= 795 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9794 9801
imp 9802 89
= 7 9790
imp 9804 89
all 9805
imp 9806 89
+ 9795 5
= 795 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 9807 9813
imp 9814 89
imp 9815 104
imp 9803 9816
all 9817
all 9818
= 1234 534
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 532 9824
imp 9825 89
= 1234 689
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
imp 688 9831
imp 9832 89
imp 9833 104
imp 9826 9834
all 9835
all 9836
all 9837
spec 702 267 1973
spec 9838 127 9839
spec 9819 17 9840
spec 9788 1 9841
spec 9758 5 9842
= 737 127
imp 9844 89
all 9845
imp 9846 89
= 634 267
imp 9848 89
all 9849
imp 9850 89
imp 9729 9756
imp 9851 9852
imp 755 9193
all 9854
spec 9855 17 1973
spec 9853 1 9856
mp 9847 9857 1973
mp 9683 9858 1973
mp 8237 9843 9859
mp 8420 9860 1973
subst 9729 1 5 9861 1973
mp 9714 1973 9862
intro 9863
gen 9864
mp 9685 9702 9865
intro 9866
dne 9867
intro 9868
intro 9869
intro 9870
gen 9871
gen 9872
gen 9873
gen 9874
gen 9875
gen 9876
gen 9877
mp 829 9668 9878
intro 9879
imp 436 356
imp 317 9881
all 9882
+ 267 17
+ 9884 1
= 9885 5
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
imp 9883 9890
imp 9891 89
imp 9892 89
imp 317 9893
imp 9894 89
imp 9895 89
all 9896
+ 584 112
+ 9898 1
= 9899 5
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
imp 359 9904
imp 9905 89
imp 9906 89
imp 317 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
spec 369 113 1973
spec 9912 5 9913
imp 804 266
imp 983 9915
all 9916
all 9917
imp 9918 89
imp 1053 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 771 722
imp 755 9928
all 9929
all 9930
imp 9931 89
all 9932
imp 3394 356
imp 317 9934
all 9935
= 1592 5
imp 9937 89
all 9938
imp 9939 89
imp 804 722
imp 983 9941
all 9942
all 9943
imp 9944 89
all 9945
imp 9946 89
imp 9940 9947
imp 9936 9948
imp 317 9949
imp 9192 722
imp 583 9951
all 9952
all 9953
imp 9954 89
all 9955
imp 9956 89
imp 3490 9957
imp 359 9958
imp 317 9959
all 9960
= 1600 593
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
imp 590 9966
imp 9967 89
imp 9968 722
imp 583 9969
all 9970
all 9971
imp 9972 89
all 9973
imp 9974 89
imp 8287 9975
imp 359 9976
imp 317 9977
all 9978
all 9979
spec 735 127 1973
spec 9980 112 9981
spec 9961 17 9982
spec 9950 1 9983
mp 317 9984 1973
mp 9883 9985 1973
= 1329 9884
imp 9987 89
all 9988
imp 9989 89
= 1592 9898
imp 9991 89
all 9992
imp 9993 89
imp 9903 9940
imp 9994 9995
imp 108 3490
imp 3454 9997
all 9998
spec 125 127 1973
spec 9999 7542 10000
spec 9996 1 10001
= 7542 7542
spec 9988 5 1973
refl 7542
law 10005
mp 10003 10004 10006
intro 10007
mp 9990 10002 10008
mp 9889 10009 1973
mp 2499 9986 10010
= 1836 1157
imp 10012 89
all 10013
imp 10014 89
+ 1162 267
= 17 10016
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
imp 10015 10021
imp 10022 89
imp 9192 266
imp 1152 10024
all 10025
all 10026
imp 10027 89
imp 10023 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
s 5405
= 634 10037
imp 10038 89
all 10039
imp 10040 89
* 1 10037
+ 10042 127
= 5 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 10041 10048
imp 10049 89
= 127 8839
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
imp 8837 10055
imp 10056 89
= 112 8839
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 8837 10062
imp 10063 89
imp 10057 10064
imp 983 10065
all 10066
all 10067
imp 10068 89
imp 10050 10069
imp 10070 89
imp 10071 89
all 10072
imp 3394 488
imp 317 10074
all 10075
= 8 584
imp 10077 89
all 10078
imp 10079 89
imp 10080 569
imp 317 10081
all 10082
* 861 127
s 10084
= 169 10085
imp 10086 89
all 10087
imp 10088 89
* 1 10085
+ 10090 17
= 5 10091
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
imp 10089 10096
imp 10097 89
= 267 593
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
imp 590 10103
imp 10104 89
imp 10105 607
imp 1152 10106
all 10107
all 10108
imp 10109 89
imp 10098 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 352 10115
imp 10083 10116
imp 565 10117
imp 352 440
imp 317 10119
all 10120
= 5 8413
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
imp 8412 10126
imp 10127 89
= 584 764
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 761 10133
imp 10134 89
= 112 764
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
imp 761 10140
imp 10141 89
imp 10135 10142
imp 583 10143
all 10144
all 10145
imp 10146 89
imp 10128 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 436 10152
imp 10121 10153
imp 432 10154
all 10155
spec 623 1 1973
spec 622 5 10157
spec 10156 112 10158
spec 10118 17 10159
mp 313 10160 1973
mp 10076 10161 1973
= 9899 17
imp 10163 89
all 10164
imp 10165 89
= 113 9898
imp 10167 89
all 10168
imp 10169 89
+ 591 127
= 128 10171
imp 10172 89
all 10173
imp 10174 89
+ 10171 1
= 10176 5
imp 10177 89
all 10178
imp 10179 89
imp 10180 707
imp 10175 10181
imp 108 2499
imp 3663 10183
all 10184
spec 125 17 1973
spec 10185 9884 10186
spec 10182 5 10187
+ 17 267
= 10189 9884
spec 10168 267 1973
spec 7494 267 7495
mp 10190 10191 10192
intro 10193
mp 10170 10188 10194
mp 10166 10195 1973
mp 117 10162 10196
= 1864 1283
imp 10198 89
all 10199
imp 10200 89
+ 1288 584
= 17 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 10201 10207
imp 10208 89
imp 9215 266
imp 1277 10210
all 10211
all 10212
imp 10213 89
imp 10209 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
spec 10220 1 1973
imp 804 10064
imp 983 10224
all 10225
all 10226
imp 10227 89
imp 10050 10228
imp 10229 89
spec 10031 17 1973
mp 10050 1973 1973
= 267 9119
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
imp 9117 10237
imp 10238 89
= 127 9119
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 9117 10244
imp 10245 89
imp 10239 10246
imp 8283 10247
= 267 764
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
imp 761 10253
imp 10254 89
imp 10135 10255
imp 1277 10256
all 10257
spec 10258 5 1973
spec 10248 1 10259
mp 983 10260 1973
* 371 795
s 10262
= 7 10263
imp 10264 89
all 10265
imp 10266 89
* 1 10263
+ 10268 5
= 1234 10269
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 10267 10274
imp 10275 89
imp 10276 10239
imp 8283 10277
imp 9215 10135
imp 1277 10279
all 10280
spec 10281 5 1973
spec 10278 1 10282
mp 983 10283 1973
mp 804 10284 1973
mp 10057 10261 10285
intro 10286
intro 10287
gen 10288
gen 10289
mp 10227 10232 10290
intro 10291
mp 10230 10231 10292
intro 10293
mp 10033 10223 10294
intro 10295
intro 10296
mp 10068 1973 1973
intro 10298
intro 10299
mp 10070 1973 10300
intro 10301
dne 10302
mp 10068 10297 10303
intro 10304
intro 10232
intro 10306
mp 10070 1973 10307
intro 10308
dne 10309
mp 10050 10305 10310
intro 10311
mp 10071 10312 1973
mp 10222 1973 10313
intro 10314
gen 10315
mp 10073 10197 10316
intro 10317
dne 10318
mp 10036 1973 10319
intro 10320
gen 10321
mp 9933 10011 10322
intro 10323
dne 10324
intro 10325
mp 9889 1973 1973
intro 10327
intro 10328
mp 9891 1973 10329
intro 10330
dne 10331
mp 9889 10326 10332
intro 10333
mp 9883 1973 1973
intro 10335
intro 10336
mp 9891 1973 10337
intro 10338
dne 10339
mp 9883 10334 10340
intro 10341
mp 9892 1973 1973
intro 10343
intro 10344
mp 9894 1973 10345
intro 10346
dne 10347
mp 9892 10342 10348
intro 10349
mp 317 1973 1973
intro 10351
intro 10352
mp 9894 1973 10353
intro 10354
dne 10355
mp 317 10350 10356
intro 10357
mp 9895 10358 1973
mp 9927 1973 10359
intro 10360
gen 10361
mp 9897 9914 10362
intro 10363
dne 10364
gen 10365
gen 10366
gen 10367
gen 10368
mp 788 9880 10369
intro 10370
= 169 127
imp 10372 89
all 10373
imp 10374 89
imp 771 10064
imp 10375 10376
all 10377
all 10378
imp 10379 89
all 10380
imp 10381 89
imp 352 10382
all 10383
= 25 17
imp 10385 89
all 10386
imp 10387 89
spec 10383 5 1973
spec 92 5 1973
mp 10388 10389 10390
intro 10391
= 169 633
imp 10393 89
all 10394
imp 10395 89
imp 10396 10376
all 10397
all 10398
imp 10399 89
all 10400
imp 10401 89
imp 495 10402
imp 10383 10403
all 10404
= 2 17
imp 10406 89
all 10407
imp 10408 89
imp 251 723
all 10410
all 10411
imp 10412 89
all 10413
imp 10414 89
imp 10409 10415
ind 10383
= 0 259
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 257 10422
imp 10423 89
imp 8846 10424
imp 251 10425
all 10426
all 10427
spec 10413 0 1973
= 169 17
imp 10430 89
all 10431
imp 10432 89
spec 181 5 1973
= 737 0
imp 10435 89
all 10436
imp 10437 89
imp 97 4525
imp 10438 10439
spec 8300 0 8301
spec 10440 5 10441
mp 251 10442 1973
spec 97 5 1973
mp 10409 10443 10444
mp 10433 10434 10445
intro 10446
dne 10447
intro 10448
intro 10449
gen 10450
gen 10451
mp 10428 10429 10452
intro 10453
intro 10454
mp 10416 10417 10455
mp 352 1973 1973
= 169 635
imp 10458 89
all 10459
imp 10460 89
imp 804 607
imp 10461 10462
all 10463
all 10464
imp 10465 89
all 10466
imp 10467 89
imp 9126 89
all 10469
imp 771 89
all 10471
imp 10472 89
= 795 259
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
imp 257 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
all 10483
spec 408 267 1973
spec 10484 127 10485
spec 10473 5 10486
imp 9192 10142
imp 865 10488
all 10489
all 10490
imp 10491 89
all 10492
imp 10493 89
* 633 267
s 10495
= 169 10496
imp 10497 89
all 10498
imp 10499 89
* 1 10496
+ 10501 17
= 5 10502
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
imp 10500 10507
imp 10508 89
imp 10255 10142
imp 755 10510
all 10511
all 10512
imp 10513 89
imp 10509 10514
imp 10515 89
imp 10516 89
all 10517
= 304 267
imp 10519 89
all 10520
imp 10521 89
imp 3394 2045
imp 317 10523
all 10524
* 635 584
s 10526
= 169 10527
imp 10528 89
all 10529
imp 10530 89
* 1 10527
+ 10532 17
= 5 10533
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
imp 10531 10538
imp 10539 89
= 584 797
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
imp 794 10545
imp 10546 89
= 112 797
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 794 10552
imp 10553 89
imp 10547 10554
imp 983 10555
all 10556
all 10557
imp 10558 89
imp 10540 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 3394 10564
imp 10525 10565
imp 10522 10566
= 304 584
imp 10568 89
all 10569
imp 10570 89
imp 352 2798
imp 317 10572
all 10573
= 5 9707
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 9706 10579
imp 10580 89
= 591 9185
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
imp 9183 10586
imp 10587 89
= 112 9185
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 9183 10593
imp 10594 89
imp 10588 10595
imp 583 10596
all 10597
all 10598
imp 10599 89
imp 10581 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10080 10605
imp 10574 10606
imp 10571 10607
all 10608
= 762 593
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 590 10614
imp 10615 89
imp 10616 607
imp 583 10617
all 10618
all 10619
imp 10620 89
imp 579 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 352 10626
imp 572 10627
imp 565 10628
all 10629
all 10630
spec 623 5 1973
spec 10631 112 10632
spec 10609 17 10633
spec 10567 1 10634
mp 432 10635 1973
= 8 591
imp 10637 89
all 10638
imp 10639 89
imp 10640 2045
imp 317 10641
spec 10642 1 1973
mp 317 10643 1973
= 128 584
imp 10645 89
all 10646
imp 10647 89
= 25 267
imp 10649 89
all 10650
imp 10651 89
imp 2499 108
imp 10652 10653
spec 125 1 1973
spec 124 112 10655
spec 10654 267 10656
mp 436 10657 1973
mp 10648 10658 1973
mp 10080 10644 10659
intro 10660
intro 10661
gen 10662
mp 443 10636 10663
= 2361 127
imp 10665 89
all 10666
imp 10667 89
imp 8287 108
imp 9332 10669
spec 124 584 10655
spec 10670 112 10671
* 633 591
s 10673
= 7 10674
imp 10675 89
all 10676
imp 10677 89
* 1 10674
+ 10679 5
= 762 10680
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 10678 10685
imp 10686 89
= 8 762
imp 10688 89
all 10689
imp 10690 89
imp 10687 10691
= 8 795
imp 10693 89
all 10694
imp 10695 89
imp 804 10696
all 10697
= 8 1234
imp 10699 89
all 10700
imp 10701 89
imp 9695 10702
all 10703
all 10704
spec 628 584 1973
spec 10705 267 10706
spec 10698 17 10707
spec 10692 1 10708
mp 9126 10709 1973
mp 10640 10672 10710
mp 10668 10711 1973
mp 436 10664 10712
imp 9215 10554
imp 4993 10714
all 10715
all 10716
imp 10717 89
all 10718
imp 10719 89
spec 10718 1 1973
= 5 267
imp 10722 89
= 737 591
imp 10724 89
all 10725
imp 10726 89
= 584 9808
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 9807 10732
imp 10733 89
= 127 9808
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 9807 10739
imp 10740 89
imp 10734 10741
imp 10727 10742
= 267 9185
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
imp 9183 10748
imp 10749 89
imp 10588 10750
imp 1152 10751
all 10752
spec 10753 5 1973
spec 10743 1 10754
mp 755 10755 1973
* 371 1234
s 10757
= 7 10758
imp 10759 89
all 10760
imp 10761 89
* 1 10758
+ 10763 5
= 1600 10764
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 10762 10769
imp 10770 89
imp 10771 10734
imp 10727 10772
imp 9239 10588
imp 1152 10774
all 10775
spec 10776 5 1973
spec 10773 1 10777
mp 755 10778 1973
mp 9192 10779 1973
mp 10255 10756 10780
intro 10781
= 25 584
imp 10783 89
all 10784
imp 10785 89
spec 9335 267 9336
spec 5377 267 5378
mp 865 10788 1973
mp 10786 10787 10789
mp 10723 10790 1973
mp 755 10782 10791
mp 10142 1973 10792
intro 10793
* 6 762
s 10795
= 169 10796
imp 10797 89
all 10798
imp 10799 89
* 1 10796
+ 10801 17
= 127 10802
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
imp 10800 10807
imp 10808 89
subst 1509 5 267 1973 3789
* 861 795
s 10811
= 7 10812
imp 10813 89
all 10814
imp 10815 89
* 1 10812
+ 10817 5
= 1234 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10816 10823
imp 10824 89
* 1281 762
s 10826
= 7 10827
imp 10828 89
all 10829
imp 10830 89
* 1 10827
+ 10832 5
= 127 10833
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 10831 10838
imp 10839 89
= 634 10812
imp 10841 89
all 10842
imp 10843 89
+ 10817 127
= 1234 10845
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
imp 10844 10850
imp 10851 89
* 1281 1234
s 10853
= 1836 10854
imp 10855 89
all 10856
imp 10857 89
* 1 10854
+ 10859 267
= 1600 10860
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
imp 10858 10865
imp 10866 89
= 7 10854
imp 10868 89
all 10869
imp 10870 89
+ 10859 5
= 1600 10872
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 10871 10877
imp 10878 89
imp 10879 3395
imp 10867 10880
* 2883 1600
s 10882
= 169 10883
imp 10884 89
all 10885
imp 10886 89
* 1 10883
+ 10888 17
= 2367 10889
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 10887 10894
imp 10895 89
= 7 10883
imp 10897 89
all 10898
imp 10899 89
+ 10888 5
= 2367 10901
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
imp 10900 10906
imp 10907 89
imp 10908 104
imp 10896 10909
all 10910
* 371 2367
s 10912
= 169 10913
imp 10914 89
all 10915
imp 10916 89
* 1 10913
+ 10918 17
= 2587 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 10917 10924
imp 10925 89
= 7 10913
imp 10927 89
all 10928
imp 10929 89
+ 10918 5
= 2587 10931
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 10930 10936
imp 10937 89
imp 10938 104
imp 10926 10939
all 10940
all 10941
= 2687 534
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 532 10947
imp 10948 89
= 2687 689
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 688 10954
imp 10955 89
imp 10956 104
imp 10949 10957
all 10958
all 10959
all 10960
spec 702 795 1973
spec 10961 762 10962
spec 10942 267 10963
spec 10911 112 10964
spec 10881 1 10965
mp 10852 10966 1973
mp 10825 10967 1973
subst 10840 112 1 10968 1973
intro 10969
* 6 1234
s 10971
= 169 10972
imp 10973 89
all 10974
imp 10975 89
* 1 10972
+ 10977 17
= 1600 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10976 10983
imp 10984 89
refl 267
law 10986
subst 2799 267 5 10810 10987
subst 10985 5 267 10988 1973
mp 10825 10970 10989
subst 10809 267 5 10810 10990
mp 10142 1973 10991
intro 10992
mp 10723 10794 10993
intro 10994
dne 10995
intro 10996
intro 10997
gen 10998
gen 10999
mp 10491 10721 11000
intro 11001
intro 11002
mp 10513 1973 1973
intro 11004
intro 11005
mp 10515 1973 11006
intro 11007
dne 11008
mp 10513 11003 11009
intro 11010
mp 10509 1973 1973
intro 11012
intro 11013
mp 10515 1973 11014
intro 11015
dne 11016
mp 10509 11011 11017
intro 11018
mp 10516 11019 1973
mp 10720 1973 11020
intro 11021
gen 11022
mp 10518 10713 11023
intro 11024
dne 11025
mp 10494 1973 11026
intro 11027
gen 11028
mp 10470 10487 11029
intro 11030
dne 11031
mp 10468 1973 11032
intro 11033
gen 11034
mp 10381 10457 11035
intro 11036
dne 11037
intro 11038
= 25 168
imp 11040 89
all 11041
imp 11042 89
imp 186 108
imp 11043 11044
spec 124 193 10655
spec 11045 17 11046
spec 102 1 1973
mp 102 11047 11048
mp 495 11049 1973
mp 352 11039 11050
intro 11051
intro 11052
gen 11053
mp 10405 10456 11054
mp 10384 10392 11055
intro 11056
intro 11057
intro 11058
gen 11059
gen 11060
gen 11061
gen 11062
mp 736 10371 11063
intro 11064
+ 542 5
= 11066 267
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 688 11071
imp 11072 89
+ 542 17
= 11074 267
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
imp 532 11079
imp 11080 89
= 737 10496
imp 11082 89
all 11083
imp 11084 89
* 10496 1
+ 11086 112
= 11087 584
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11085 11092
imp 11093 89
= 7 10496
imp 11095 89
all 11096
imp 11097 89
+ 11086 5
= 11099 584
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
imp 11098 11104
imp 11105 89
imp 11106 4813
imp 11094 11107
* 10527 1
+ 11109 17
= 11110 591
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 10531 11115
imp 11116 89
= 7 10527
imp 11118 89
all 11119
imp 11120 89
+ 11109 5
= 11122 591
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 11121 11127
imp 11128 89
imp 11129 104
imp 11117 11130
all 11131
= 659 762
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
imp 658 11137
imp 11138 89
= 377 762
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 375 11144
imp 11145 89
imp 11146 104
imp 11139 11147
all 11148
all 11149
spec 678 127 1973
spec 11150 252 11151
spec 11132 5 11152
spec 11108 1 11153
+ 10501 5
= 584 11155
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 11098 11160
imp 11161 89
imp 11162 11106
* 586 1
+ 11164 5
= 11165 591
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
imp 590 11170
imp 11171 89
imp 600 11172
all 11173
= 762 259
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
imp 257 11179
imp 11180 89
= 391 762
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
imp 257 11186
imp 11187 89
imp 11181 11188
all 11189
all 11190
spec 683 127 1973
spec 11191 112 11192
spec 11174 17 11193
spec 11163 5 11194
mp 541 11195 1973
mp 11081 11154 11196
spec 11163 1 11194
mp 696 11198 1973
mp 11073 11197 11199
intro 11200
intro 11201
gen 11202
gen 11203
gen 11204
gen 11205
gen 11206
mp 703 11065 11207
intro 11208
mp 257 1973 1973
intro 11210
intro 11211
mp 265 1973 11212
intro 11213
dne 11214
mp 257 1973 11215
mp 263 1973 1973
intro 11217
intro 11218
mp 265 1973 11219
intro 11220
dne 11221
spec 11076 1 1973
* 500 5
+ 11224 17
= 11225 1
refl 127
law 11227
subst 2046 127 259 1973 11228
= 11225 42
= 542 533
spec 66 253 1973
spec 11231 1 11232
refl 391
law 11234
subst 11230 390 258 11233 11235
subst 11226 259 127 11229 11236
mp 392 11223 11237
intro 11238
mp 11078 1973 11239
intro 11240
gen 11241
mp 262 11222 11242
intro 11243
dne 11244
mp 395 11216 11245
intro 11246
intro 11247
gen 11248
gen 11249
gen 11250
gen 11251
mp 684 11209 11252
intro 11253
imp 645 89
all 11255
+ 640 17
= 641 11257
= 5657 7493
imp 11259 2966
= 7472 13
imp 11261 3051
all 11262
spec 46 112 1973
spec 11263 17 11264
spec 11260 640 11265
+ 8096 127
= 11267 1
= 584 1
* 635 1
+ 11270 112
+ 8096 112
= 11271 11272
imp 352 4813
imp 121 11274
spec 214 5 1973
spec 11275 1 11276
= 737 635
imp 11278 89
all 11279
imp 11280 89
= 634 861
imp 11282 89
all 11283
imp 11284 89
+ 1003 112
= 11286 584
+ 11270 127
= 11288 584
imp 11289 204
imp 11287 11290
imp 11285 11291
= 1836 1281
imp 11293 89
all 11294
imp 11295 89
+ 1156 127
= 11297 591
* 861 1
+ 11299 267
= 11300 591
imp 11301 204
imp 11298 11302
imp 11296 11303
all 11304
= 1864 2883
imp 11306 89
all 11307
imp 11308 89
+ 1282 267
= 11310 762
* 1281 1
+ 11312 17
= 11313 762
imp 11314 204
imp 11311 11315
imp 11309 11316
all 11317
all 11318
= 634 2979
imp 11320 89
all 11321
imp 11322 89
+ 2884 112
= 11324 795
* 2883 1
+ 11326 17
= 11327 795
imp 11328 204
imp 11325 11329
imp 11323 11330
all 11331
all 11332
all 11333
= 641 1234
= 644 1234
imp 11336 204
imp 11335 11337
imp 639 11338
all 11339
all 11340
all 11341
all 11342
spec 653 267 1973
spec 11343 127 11344
spec 11334 17 11345
spec 11319 112 11346
spec 11305 1 11347
spec 11292 5 11348
mp 11281 11349 1973
mp 645 11350 1973
mp 642 11351 1973
mp 108 11277 11352
= 1836 861
imp 11354 89
all 11355
imp 11356 89
= 11267 584
= 11271 584
imp 11359 352
imp 11358 11360
imp 11357 11361
= 1864 1281
imp 11363 89
all 11364
imp 11365 89
+ 1156 267
= 11367 591
+ 11299 127
= 11369 591
imp 11370 204
imp 11368 11371
imp 11366 11372
all 11373
= 5721 2883
imp 11375 89
all 11376
imp 11377 89
+ 1282 584
= 11379 762
imp 11380 11315
imp 11378 11381
all 11382
all 11383
spec 11334 112 11345
spec 11384 17 11385
spec 11374 5 11386
spec 11362 1 11387
mp 639 11388 1973
mp 642 11389 1973
mp 645 11390 1973
mp 204 11353 11391
subst 1509 5 1 11392 3789
subst 2176 1 5 11393 2226
refl 11257
law 11395
subst 11273 5 1 11394 11396
= 1 11286
refl 644
law 11399
subst 11398 644 267 1973 11400
subst 11269 644 11257 11397 11401
subst 11268 267 11257 11402 1973
mp 11258 11266 11403
mp 2850 1973 11404
intro 11405
gen 11406
mp 11256 1973 11407
intro 11408
dne 11409
mp 37 1973 11410
intro 11411
gen 11412
mp 662 1973 11413
intro 11414
dne 11415
intro 11416
mp 670 1973 1973
intro 11418
intro 11419
mp 672 1973 11420
intro 11421
dne 11422
mp 670 11417 11423
intro 11424
mp 375 1973 1973
intro 11426
intro 11427
mp 672 1973 11428
intro 11429
dne 11430
mp 375 11425 11431
intro 11432
mp 673 11433 1973
intro 11434
mp 663 1973 1973
intro 11436
intro 11437
mp 665 1973 11438
intro 11439
dne 11440
mp 663 11435 11441
intro 11442
mp 658 1973 1973
intro 11444
intro 11445
mp 665 1973 11446
intro 11447
dne 11448
mp 658 11443 11449
intro 11450
mp 666 11451 1973
intro 11452
intro 11453
gen 11454
gen 11455
gen 11456
gen 11457
mp 679 11254 11458
intro 11459
s 11267
+ 11461 1
= 11462 11267
imp 11463 89
all 11464
imp 11465 89
spec 181 641 1973
+ 11286 1
= 11468 11267
imp 11469 89
all 11470
imp 11471 89
= 11462 11286
imp 11473 89
all 11474
imp 11475 89
+ 8458 267
s 11477
+ 11478 1
+ 5712 127
= 11479 11480
imp 11481 89
all 11482
imp 11483 89
+ 11480 1
= 11485 5
imp 11486 89
all 11487
imp 11488 89
= 11479 5
imp 11490 89
all 11491
imp 11492 89
imp 11489 11493
imp 11484 11494
* 1281 127
+ 11496 584
s 11497
+ 11498 1
= 11499 17
imp 11500 89
all 11501
imp 11502 89
= 11499 5
imp 11504 89
all 11505
imp 11506 89
imp 108 11507
imp 11503 11508
all 11509
s 641
spec 125 11511 1973
spec 11510 644 11512
spec 11495 641 11513
+ 8096 635
+ 11515 1
= 11516 11286
imp 11517 89
all 11518
imp 11519 89
= 11462 11515
imp 11521 89
all 11522
imp 11523 89
+ 8458 861
= 11479 11525
imp 11526 89
all 11527
imp 11528 89
+ 11525 1
= 11530 5
imp 11531 89
all 11532
imp 11533 89
imp 11534 11493
imp 11529 11535
+ 640 633
spec 11510 11537 11512
spec 11536 644 11538
+ 8096 633
+ 11540 1
= 11541 11515
imp 11542 89
all 11543
imp 11544 89
= 11462 11540
imp 11546 89
all 11547
imp 11548 89
+ 8458 635
= 11479 11550
imp 11551 89
all 11552
imp 11553 89
+ 11550 1
= 11555 5
imp 11556 89
all 11557
imp 11558 89
imp 11559 11493
imp 11554 11560
+ 640 371
spec 11510 11562 11512
spec 11561 11537 11563
= 11511 11562
= 11461 1
imp 11566 11493
spec 110 11511 1973
spec 11567 11562 11568
= 1 11540
addS 640 112
law 11571
refl 11562
law 11573
subst 11570 11562 11511 11572 11574
mp 11565 11569 11575
mp 11549 11564 11576
+ 8096 1
= 11578 8096
imp 11579 89
all 11580
imp 11581 89
+ 8458 1
= 11583 8458
imp 11584 89
all 11585
imp 11586 89
= 1836 5
imp 11588 89
all 11589
imp 11590 89
+ 8458 5
= 11555 11592
imp 11593 89
all 11594
imp 11595 89
imp 11591 11596
imp 11587 11597
+ 11496 1
= 11599 11496
imp 11600 89
all 11601
imp 11602 89
+ 11496 17
+ 11604 1
+ 11496 5
= 11605 11606
imp 11607 89
all 11608
imp 11609 89
imp 108 11610
imp 11603 11611
all 11612
+ 9508 1
= 11614 112
imp 11615 89
all 11616
imp 11617 89
+ 9508 17
+ 11619 1
= 11620 135
imp 11621 89
all 11622
imp 11623 89
imp 108 11624
imp 11618 11625
all 11626
all 11627
spec 144 640 1973
spec 11628 640 11629
spec 11613 371 11630
spec 11598 633 11631
spec 92 640 1973
mp 11582 11632 11633
mp 639 11634 1973
mp 11545 11577 11635
mp 11524 11539 11636
+ 1003 1
= 11638 11286
imp 11639 89
all 11640
imp 11641 89
= 11516 1003
imp 11643 89
all 11644
imp 11645 89
= 11530 5712
imp 11647 89
all 11648
imp 11649 89
= 5713 5
imp 11651 89
all 11652
imp 11653 89
imp 11654 11534
imp 11650 11655
+ 11496 1281
+ 11657 1
= 11658 17
imp 11659 89
all 11660
imp 11661 89
= 11658 5
imp 11663 89
all 11664
imp 11665 89
imp 108 11666
imp 11662 11667
all 11668
spec 125 11537 1973
spec 11669 643 11670
spec 11656 644 11671
* 635 168
+ 11673 1
= 11674 1003
imp 11675 89
all 11676
imp 11677 89
= 11516 11673
imp 11679 89
all 11680
imp 11681 89
* 861 371
= 11530 11683
imp 11684 89
all 11685
imp 11686 89
+ 11683 1
= 11688 5
imp 11689 89
all 11690
imp 11691 89
imp 11692 11534
imp 11687 11693
* 633 6
spec 11669 11695 11670
spec 11694 643 11696
= 11537 11695
= 11515 1
imp 11699 11534
spec 110 11537 1973
spec 11700 11695 11701
= 1 11673
mulS 633 5
law 11704
refl 11695
law 11706
subst 11703 11695 11537 11705 11707
mp 11698 11702 11708
mp 11682 11697 11709
= 11688 1156
imp 11711 89
all 11712
imp 11713 89
imp 4525 11714
imp 8457 11715
= 5721 1281
imp 11717 89
all 11718
imp 11719 89
= 5727 1282
imp 11721 89
all 11722
imp 11723 89
imp 108 11724
imp 11720 11725
all 11726
= 9407 112
imp 11728 89
all 11729
imp 11730 89
* 2883 17
+ 11732 1
= 11733 148
imp 11734 89
all 11735
imp 11736 89
imp 108 11737
imp 11731 11738
all 11739
all 11740
spec 157 633 1973
spec 11741 633 11742
spec 11727 6 11743
spec 11716 1 11744
mp 8453 11745 8491
mp 186 11746 1973
mp 11678 11710 11747
mp 11646 11672 11748
= 644 644
spec 11640 17 1973
mp 11750 11751 11400
intro 11752
mp 11642 11749 11753
mp 11520 11637 11754
mp 11476 11514 11755
= 644 641
= 11286 1
imp 11758 11489
spec 110 644 1973
spec 11759 641 11760
= 1 11267
refl 641
law 11763
subst 11762 641 267 1973 11764
subst 11758 267 641 11765 1973
mp 11757 11761 11766
mp 11472 11756 11767
mp 11466 11467 11768
intro 11769
imp 204 89
spec 631 1 1973
spec 630 5 11772
mp 11771 11773 1973
mp 186 11770 11774
intro 11775
dne 11776
intro 11777
intro 11778
intro 11779
gen 11780
gen 11781
gen 11782
gen 11783
gen 11784
gen 11785
mp 654 11460 11786
intro 11787
imp 2176 89
spec 210 1 1973
spec 209 5 11790
imp 360 352
spec 206 5 1973
spec 11792 1 11793
mp 200 11794 1973
mp 204 11791 11795
imp 4813 121
spec 110 5 1973
spec 11797 1 11798
subst 2176 1 5 1973 2226
mp 104 11799 11800
mp 108 1973 11801
intro 11802
mp 11789 11796 11803
intro 11804
gen 11805
gen 11806
mp 632 11788 11807
intro 11808
+ 5 258
= 11810 127
spec 10650 258 1973
* 5 500
+ 17 11813
= 11814 1
= 25 42
spec 15 5 1973
spec 11816 258 11817
subst 11815 259 127 11229 11818
mp 11811 11812 11819
intro 11820
mp 10652 1973 11821
intro 11822
gen 11823
mp 262 11222 11824
intro 11825
dne 11826
intro 11827
gen 11828
gen 11829
gen 11830
gen 11831
mp 629 11809 11832
intro 11833
* 6 267
s 11835
* 11836 1
* 10496 17
s 11838
= 11837 11839
imp 11840 89
all 11841
imp 11842 89
imp 5365 11843
all 11844
imp 11845 89
all 11846
imp 204 440
imp 317 11848
all 11849
* 6 584
s 11851
* 11852 1
* 9113 17
s 11854
= 11853 11855
imp 11856 89
all 11857
imp 11858 89
imp 495 11859
all 11860
imp 11861 89
all 11862
imp 11863 89
imp 11850 11864
imp 432 11865
spec 514 17 1973
spec 11866 5 11867
mp 565 11868 1973
mp 572 11869 1973
+ 10501 112
= 5 11871
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
imp 11085 11876
imp 11877 89
imp 771 10142
imp 755 11879
all 11880
all 11881
imp 11882 89
imp 11878 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
s 11224
* 499 267
+ 11890 17
* 11889 11891
+ 267 11892
= 11893 534
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
imp 532 11898
imp 11899 89
* 10527 112
s 11901
* 10526 591
+ 11903 127
* 11902 11904
+ 591 11905
= 11906 593
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
imp 590 11911
imp 11912 89
imp 600 11913
imp 583 11914
all 11915
all 11916
imp 11917 89
imp 11900 11918
imp 11919 89
s 390
* 252 127
+ 11922 5
* 11921 11923
+ 127 11924
spec 11886 11925 1973
= 25 499
imp 11927 89
all 11928
imp 11929 89
imp 121 5376
spec 175 5 1973
spec 11931 252 11932
= 128 499
imp 11934 89
all 11935
imp 11936 89
imp 2499 121
imp 3608 11938
imp 108 707
imp 1314 11940
all 11941
spec 125 5 1973
spec 11942 112 11943
spec 11939 252 11944
mp 3390 11945 1973
+ 9011 1
= 11947 499
imp 11948 89
all 11949
imp 11950 89
= 128 9011
imp 11952 89
all 11953
imp 11954 89
* 51 267
= 1329 11956
imp 11957 89
all 11958
imp 11959 89
+ 11956 1
= 11961 5
imp 11962 89
all 11963
imp 11964 89
imp 11965 2499
imp 11960 11966
imp 108 9940
imp 3436 11968
all 11969
spec 125 112 1973
spec 11970 4748 11971
spec 11967 252 11972
= 112 4748
imp 3395 2499
spec 110 112 1973
spec 11975 4748 11976
= 1 9011
spec 56 112 1973
refl 4748
law 11980
subst 11978 4748 112 11979 11981
mp 11974 11977 11982
mp 11955 11973 11983
= 128 127
imp 11985 89
all 11986
imp 11987 89
= 304 371
imp 11989 89
all 11990
imp 11991 89
= 304 633
imp 11993 89
all 11994
imp 11995 89
= 11961 640
imp 11997 89
all 11998
imp 11999 89
imp 2499 12000
imp 11996 12001
= 304 635
imp 12003 89
all 12004
imp 12005 89
+ 4670 1
= 12007 1003
imp 12008 89
all 12009
imp 12010 89
imp 108 12011
imp 12006 12012
all 12013
= 12007 148
imp 12015 89
all 12016
imp 12017 89
imp 108 12018
imp 565 12019
all 12020
all 12021
spec 157 51 1973
spec 12022 168 12023
spec 12014 112 12024
spec 12002 112 12025
spec 308 17 1973
mp 11992 12026 12027
spec 92 112 1973
mp 11988 12028 12029
mp 11951 11984 12030
mp 11937 11946 12031
mp 11930 11933 12032
mp 532 1973 12033
* 1 11923
+ 12035 127
* 12036 253
+ 12037 5
= 11925 12038
spec 11895 12036 1973
s 542
* 12041 11891
+ 267 12042
* 1 11891
+ 12044 267
* 12045 500
+ 12046 17
= 12043 12047
s 11086
* 10495 584
+ 12050 5
* 12049 12051
+ 584 12052
* 1 12051
+ 12054 584
* 12055 10496
+ 12056 5
= 12053 12057
all 12058
s 11109
* 10526 17
+ 12061 5
* 12060 12062
+ 17 12063
* 1 12062
+ 12065 17
* 12066 10527
+ 12067 5
= 12064 12068
all 12069
all 12070
spec 527 252 1973
spec 12071 127 12072
spec 12059 5 12073
spec 12048 1 12074
mp 12039 12040 12075
intro 12076
mp 11897 12034 12077
intro 12078
mp 11900 1973 12079
= 11164 11905
imp 12081 89
all 12082
imp 12083 89
* 9670 1
= 12085 5
imp 12086 89
all 12087
imp 12088 89
+ 762 5
= 12090 9707
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
imp 9706 12095
imp 12096 89
imp 12089 12097
imp 9714 12098
+ 12050 112
* 11839 12100
= 169 9716
imp 12102 89
all 12103
imp 12104 89
+ 9721 17
= 795 12106
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
imp 12105 12111
imp 12112 89
* 9716 1
= 12114 5
imp 12115 89
all 12116
imp 12117 89
+ 795 5
= 12119 12106
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
imp 12105 12124
imp 12125 89
imp 12118 12126
imp 12113 12127
all 12128
= 169 10263
imp 12130 89
all 12131
imp 12132 89
+ 10268 17
= 1234 12134
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 12133 12139
imp 12140 89
* 10263 1
= 12142 5
imp 12143 89
all 12144
imp 12145 89
+ 1234 5
= 12147 12134
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 12133 12152
imp 12153 89
imp 12146 12154
imp 12141 12155
all 12156
all 12157
= 1600 534
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
imp 532 12163
imp 12164 89
+ 1600 5
= 12166 534
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
imp 532 12171
imp 12172 89
imp 546 12173
imp 12165 12174
all 12175
all 12176
all 12177
spec 560 584 1973
spec 12178 267 12179
spec 12158 5 12180
spec 12129 1 12181
spec 12099 12101 12182
mp 600 12183 1973
= 11164 11902
imp 12185 89
all 12186
imp 12187 89
* 861 591
s 12189
* 12190 127
s 12191
= 12085 12192
imp 12193 89
all 12194
imp 12195 89
* 12192 5
= 12085 12197
imp 12198 89
all 12199
imp 12200 89
imp 12196 12201
= 12114 17
imp 12203 89
all 12204
imp 12205 89
= 12114 69
imp 12207 89
all 12208
imp 12209 89
imp 12206 12210
all 12211
spec 337 11836 1973
spec 12212 11839 12213
spec 12202 12100 12214
= 7 584
imp 12216 89
all 12217
imp 12218 89
* 6 591
s 12220
* 12221 1
= 12222 12192
imp 12223 89
all 12224
imp 12225 89
imp 12219 12226
spec 12227 5 1973
mp 583 12228 1973
mp 12188 12215 12229
mp 12084 12184 12230
intro 12231
intro 12232
gen 12233
gen 12234
mp 11917 12080 12235
intro 12236
mp 11920 11926 12237
intro 12238
mp 11888 1973 12239
intro 12240
gen 12241
mp 11847 11870 12242
intro 12243
dne 12244
intro 12245
intro 12246
intro 12247
gen 12248
gen 12249
gen 12250
gen 12251
mp 624 11834 12252
intro 12253
mp 532 1973 1973
intro 12255
intro 12256
mp 540 1973 12257
intro 12258
dne 12259
mp 532 1973 12260
mp 538 1973 1973
intro 12262
intro 12263
mp 540 1973 12264
intro 12265
dne 12266
+ 584 17
= 12268 11871
imp 12269 89
all 12270
imp 12271 89
= 11086 17
imp 12273 89
all 12274
+ 591 112
+ 10532 127
= 12276 12277
imp 12278 89
all 12279
imp 12280 89
* 8 10496
+ 12282 112
= 12268 12283
spec 12279 8 1973
* 18 10527
+ 12286 127
= 7493 12287
* 5 10496
+ 12289 112
= 1 591
refl 584
law 12292
subst 12291 584 12290 1973 12293
* 17 10527
+ 12295 127
+ 12296 1
= 12297 12287
* 10527 5
= 1 12299
refl 11086
law 12301
subst 12300 11086 17 1973 12302
subst 1749 17 11086 12303 7982
+ 12296 12299
= 12305 1
* 1 6537
* 5 6537
+ 268 112
+ 12308 12309
+ 5 12310
+ 6529 12311
+ 12307 12312
+ 1 12313
= 1 12287
= 12287 1
+ 12308 268
+ 5 12317
+ 6529 12318
+ 12307 12319
+ 1 12320
+ 12321 112
* 267 584
* 5 12323
* 17 12323
+ 12325 7973
+ 17 12326
+ 909 12327
+ 12324 12328
+ 5 12329
+ 12330 127
= 12331 1
+ 12320 112
+ 1 12333
+ 12329 127
+ 5 12335
= 12336 8
= 12335 1
+ 12319 112
+ 12307 12339
+ 12328 127
+ 12324 12341
+ 12324 1
= 12342 12343
= 12341 1
+ 12318 112
+ 6529 12346
+ 12327 127
+ 909 12348
+ 909 1
= 12349 12350
= 12348 1
+ 12317 112
+ 5 12353
+ 12326 127
+ 17 12355
= 12356 25
+ 12326 1
+ 7973 1
+ 12325 12359
= 12358 12360
* 584 591
* 112 12362
+ 12363 5
+ 12364 1
+ 12363 8
= 12365 12366
all 12367
spec 23 12308 1973
spec 12368 268 12369
spec 12361 112 12370
refl 12354
law 12372
subst 12357 12353 12310 12371 12373
+ 12327 1
+ 17 12358
= 12375 12376
+ 112 8
= 159 12378
all 12379
spec 23 5 1973
spec 12380 12317 12381
spec 12377 112 12382
subst 12352 12354 12311 12374 12383
refl 12347
law 12385
subst 12351 12346 12311 12384 12386
+ 12328 1
+ 909 12375
= 12388 12389
+ 5998 5
+ 12391 1
+ 5998 8
= 12392 12393
all 12394
spec 23 6529 1973
spec 12395 12318 12396
spec 12390 112 12397
subst 12345 12347 12312 12387 12398
refl 12340
law 12400
subst 12344 12339 12312 12399 12401
+ 12329 1
+ 12324 12388
= 12403 12404
* 17 12362
+ 12406 5
+ 12407 1
+ 12406 8
= 12408 12409
all 12410
spec 23 12307 1973
spec 12411 12319 12412
spec 12405 112 12413
subst 12338 12340 12313 12402 12414
refl 12334
law 12416
subst 12337 12333 12313 12415 12417
+ 12330 1
+ 5 12403
= 12419 12420
spec 23 1 1973
spec 22 12320 12422
spec 12421 112 12423
subst 12332 12334 12314 12418 12424
= 12287 5657
= 12286 1
+ 6537 267
+ 51 12428
* 13 12429
+ 5 17
+ 12323 584
+ 51 12432
* 12431 12433
= 12434 1
+ 12307 6529
+ 1 12436
+ 12437 12318
+ 12324 909
+ 5 12439
+ 12440 12327
= 12441 1
+ 12436 12318
+ 1 12443
+ 12439 12327
+ 5 12445
= 12446 8
+ 12439 1
+ 12324 12350
= 12448 12449
spec 12411 6529 12412
spec 12450 12318 12451
refl 12444
law 12453
subst 12447 12443 12320 12452 12454
+ 12440 1
+ 5 12448
= 12456 12457
spec 22 12436 12422
spec 12458 12318 12459
subst 12442 12444 12321 12455 12460
* 1 12429
* 5 12429
+ 12462 12463
* 5 12433
* 17 12433
+ 12465 12466
= 12467 1
+ 12437 12463
+ 12440 12466
= 12470 12456
= 12466 1
* 5 51
* 5 12428
+ 12473 12474
* 17 51
* 17 12432
+ 12476 12477
= 12478 1
+ 5 12474
+ 17 12477
= 12481 25
+ 12323 1
* 17 12483
+ 12325 70
= 12484 12485
* 112 8
+ 148 326
= 12487 12488
all 12489
spec 74 5 1973
spec 12490 6537 12491
spec 12486 267 12492
refl 12480
law 12494
subst 12482 12474 12317 12493 12495
+ 1 12477
= 12478 12497
refl 12475
law 12499
subst 12498 12473 5 7205 12500
subst 12479 12480 12318 12496 12501
* 17 304
+ 12476 70
= 12503 12504
spec 12490 51 12491
spec 12505 12428 12506
subst 12472 12475 12318 12502 12507
refl 12469
law 12509
subst 12471 12463 12318 12508 12510
+ 1 12466
= 12467 12512
= 12465 1
* 1 12428
+ 52 12515
* 5 12432
+ 12473 12517
= 12518 1
+ 1 12515
+ 5 12517
= 12521 8
* 5 12483
+ 12324 59
= 12523 12524
spec 74 1 1973
spec 73 6537 12526
spec 12525 267 12527
refl 12520
law 12529
subst 12522 12515 12436 12528 12530
+ 1 12517
= 12518 12532
spec 53 1 1973
refl 12516
law 12535
subst 12533 52 1 12534 12536
subst 12519 12520 12437 12531 12537
* 5 304
+ 12473 59
= 12539 12540
spec 73 51 12526
spec 12541 12428 12542
subst 12514 12516 12437 12538 12543
refl 12464
law 12545
subst 12513 12462 12437 12544 12546
subst 12468 12469 12438 12511 12547
* 12431 1
+ 59 70
= 12549 12550
spec 80 1 1973
spec 79 5 12552
spec 12551 12429 12553
subst 12435 12464 12438 12548 12554
subst 12435 12438 12321 12461 12555
* 13 10496
* 12431 10527
= 12558 12549
= 10527 1
+ 12428 51
+ 12432 51
= 12562 1
+ 51 267
+ 6537 12564
+ 12323 304
+ 51 12483
= 12566 12567
+ 12362 8
+ 12362 1
+ 5 12570
= 12569 12571
all 12572
spec 34 6537 1973
spec 12573 51 12574
spec 12568 267 12575
+ 6537 7532
+ 584 51
+ 12323 12578
= 12579 12483
+ 1 584
= 1592 12581
spec 15 267 1973
spec 12582 51 12583
refl 12577
law 12585
subst 12580 7532 12564 12584 12586
+ 12432 1
+ 12323 1592
= 12588 12589
+ 12362 5
+ 12591 1
= 12592 12569
all 12593
spec 23 6537 1973
spec 12594 267 12595
spec 12590 51 12596
subst 12563 12577 12565 12587 12597
subst 12563 12565 12429 12576 12598
s 12428
= 1 12562
+ 12428 0
s 12602
+ 12432 0
s 12604
= 12605 193
add0 12428
law 12607
refl 12603
law 12609
subst 12606 12602 12428 12608 12610
addS 12428 0
law 12612
subst 12563 12603 12600 12611 12613
refl 12561
law 12615
subst 12601 12561 12600 12614 12616
= 10527 193
= 10526 1
* 5623 267
* 12564 584
= 12621 1
+ 267 6537
spec 12582 6537 12583
+ 11956 6537
* 51 584
+ 12626 12323
+ 1 12323
= 12627 12628
spec 56 267 1973
refl 12625
law 12631
subst 12629 11956 267 12630 12632
* 12564 1
+ 55 1268
= 12634 12635
spec 5649 127 5650
spec 12636 267 12637
subst 12622 12625 12623 12633 12638
subst 12622 12623 12428 12624 12639
= 10526 5028
= 635 1
= 1 7532
= 7532 1
= 7130 193
add0 127
law 12646
refl 5667
law 12648
subst 12645 5666 127 12647 12649
addS 127 0
law 12651
subst 12644 5667 633 12650 12652
refl 5661
law 12654
subst 12643 5661 633 12653 12655
subst 12642 5661 5623 7535 12656
refl 10495
law 12658
subst 12641 633 5623 12657 12659
subst 12619 12620 12428 12640 12660
refl 10496
law 12662
subst 12618 10495 12428 12661 12663
subst 12560 12600 12561 12617 12664
subst 12560 12561 12429 12599 12665
refl 12557
law 12667
subst 12559 10496 12429 12666 12668
= 12286 10532
spec 11816 1 11817
refl 12282
law 12672
subst 12670 8 13 12671 12673
subst 12427 12557 12430 12669 12674
subst 12427 12430 12321 12556 12675
refl 12283
law 12677
subst 12426 12282 12321 12676 12678
subst 12316 12322 12314 12425 12679
subst 12315 12283 12314 12680 12678
+ 12311 12437
+ 7973 127
+ 12325 12683
+ 17 12684
+ 12685 12440
= 12686 1
+ 6529 12310
+ 12307 12688
+ 1 12689
+ 5 12690
+ 909 12684
+ 12324 12692
+ 5 12693
+ 17 12694
= 12695 1
+ 5 12689
+ 1 12697
+ 17 12693
+ 5 12699
= 12700 8
= 12699 1
+ 5 12688
+ 12307 12703
+ 17 12692
+ 12324 12705
= 12706 12343
+ 17 12350
+ 909 25
= 12708 12709
+ 5 113
= 12378 12711
all 12712
spec 34 5 1973
spec 12713 6529 12714
spec 12710 12310 12715
refl 12704
law 12717
subst 12707 12703 12312 12716 12718
+ 17 12343
+ 12324 25
= 12720 12721
spec 12713 12307 12714
spec 12722 12688 12723
subst 12702 12704 12313 12719 12724
refl 12698
law 12726
subst 12701 12697 12313 12725 12727
spec 12713 1 12714
spec 32 12689 12729
subst 12696 12698 12314 12728 12730
+ 12310 12437
+ 5 12732
+ 12684 12440
+ 17 12734
= 12735 25
= 12734 1
+ 6529 12309
+ 12307 12738
+ 1 12739
+ 12308 12740
+ 909 12683
+ 12324 12742
+ 5 12743
+ 12325 12744
= 12745 1
+ 12308 12739
+ 1 12747
+ 12325 12743
+ 5 12749
= 12750 8
= 12749 1
+ 12308 12738
+ 12307 12753
+ 12325 12742
+ 12324 12755
= 12756 12343
+ 12325 12350
+ 12325 1
+ 909 12759
= 12758 12760
+ 12363 1
+ 5 12762
= 12366 12763
all 12764
spec 34 12308 1973
spec 12765 6529 12766
spec 12761 12309 12767
refl 12754
law 12769
subst 12757 12753 12688 12768 12770
+ 12325 12343
+ 12324 12759
= 12772 12773
spec 12765 12307 12766
spec 12774 12738 12775
subst 12752 12754 12689 12771 12776
refl 12748
law 12778
subst 12751 12747 12689 12777 12779
+ 12325 8
+ 5 12759
= 12781 12782
spec 12765 1 12766
spec 12783 12739 12784
subst 12746 12748 12690 12780 12785
+ 12309 12437
+ 12308 12787
+ 12683 12440
+ 12325 12789
= 12790 12759
= 12789 1
+ 6529 112
+ 12307 12793
+ 1 12794
+ 268 12795
+ 909 127
+ 12324 12797
+ 5 12798
+ 7973 12799
= 12800 1
+ 268 12794
+ 1 12802
+ 7973 12798
+ 5 12804
= 12805 8
= 12804 1
+ 268 12793
+ 12307 12808
+ 7973 12797
+ 12324 12810
= 12811 12343
+ 7973 12350
+ 909 12359
= 12813 12814
+ 8733 8
+ 8733 1
+ 5 12817
= 12816 12818
all 12819
spec 34 268 1973
spec 12820 6529 12821
spec 12815 112 12822
refl 12809
law 12824
subst 12812 12808 12738 12823 12825
+ 7973 12343
+ 12324 12359
= 12827 12828
spec 12820 12307 12821
spec 12829 12793 12830
subst 12807 12809 12739 12826 12831
refl 12803
law 12833
subst 12806 12802 12739 12832 12834
+ 7973 8
+ 5 12359
= 12836 12837
spec 12820 1 12821
spec 12838 12794 12839
subst 12801 12803 12740 12835 12840
+ 112 12437
+ 268 12842
+ 127 12440
+ 7973 12844
= 12845 12359
= 12844 1
+ 112 12436
+ 1 12848
+ 127 12439
+ 5 12850
= 12851 8
= 12850 1
+ 112 6529
+ 12307 12854
+ 127 909
+ 12324 12856
= 12857 12343
spec 5658 6529 5659
refl 12855
law 12860
subst 12858 12854 12793 12859 12861
+ 127 12343
+ 12324 128
= 12863 12864
+ 267 8
+ 5 1329
= 12866 12867
all 12868
spec 34 112 1973
spec 12869 12307 12870
spec 12865 6529 12871
subst 12853 12855 12794 12862 12872
refl 12849
law 12874
subst 12852 12848 12794 12873 12875
spec 12869 1 12870
spec 7526 12436 12877
subst 12847 12849 12795 12876 12878
refl 12843
law 12880
subst 12846 12842 12795 12879 12881
+ 12683 1
+ 7973 128
= 12883 12884
+ 8733 5
+ 12886 1
= 12887 12816
all 12888
spec 23 268 1973
spec 12889 112 12890
spec 12885 12437 12891
subst 12792 12843 12796 12882 12892
subst 12792 12796 12740 12841 12893
refl 12788
law 12895
subst 12791 12787 12740 12894 12896
+ 12684 1
+ 12325 12883
= 12898 12899
spec 12368 12309 12369
spec 12900 12437 12901
subst 12737 12788 12741 12897 12902
subst 12737 12741 12690 12786 12903
refl 12733
law 12905
subst 12736 12732 12690 12904 12906
+ 12685 1
+ 17 12898
= 12908 12909
spec 12380 12310 12381
spec 12910 12437 12911
subst 12687 12733 12691 12907 12912
subst 12687 12691 12314 12731 12913
+ 12311 11086
+ 12685 12299
= 12916 12908
= 12299 1
* 12429 1
* 12433 5
= 12920 1
* 12428 1
+ 55 12922
* 12432 5
+ 233 12924
= 12925 1
+ 1 12922
+ 5 12924
= 12928 8
= 12924 1
+ 6581 1268
* 12323 5
+ 12932 4773
= 12933 1
+ 12307 1268
+ 12324 4773
= 12936 12343
= 1643 5028
spec 66 267 1973
spec 12938 1 12939
refl 12935
law 12941
subst 12937 1268 6529 12940 12942
+ 1 4773
= 12933 12944
= 12932 1
* 127 6529
* 267 909
= 12948 1
* 3007 267
* 268 1
* 5 1268
= 12951 12952
spec 85 127 5142
spec 12953 267 12954
* 1413 267
* 4765 584
= 12957 5028
spec 6530 1 6531
refl 12956
law 12960
subst 12958 1413 3007 12959 12961
= 1 12957
spec 6645 1 6646
spec 6566 267 12964
subst 12963 12956 12947 12965 12961
subst 12949 12956 12950 12962 12966
subst 12949 12950 12307 12955 12967
* 267 4773
= 12969 1268
refl 6582
law 12971
subst 12970 1268 6529 12940 12972
* 12323 1
* 267 1643
= 12974 12975
spec 6645 267 6646
spec 12976 1 12977
subst 12946 6582 12947 12973 12978
subst 12946 12947 12307 12968 12979
refl 12931
law 12981
subst 12945 6581 12307 12980 12982
subst 12934 12935 12436 12943 12983
* 12432 1
+ 12974 1643
= 12985 12986
* 12591 1
* 12362 1
+ 12989 59
= 12988 12990
all 12991
spec 80 6537 1973
spec 12992 267 12993
spec 12987 1 12994
subst 12930 12931 12436 12984 12995
refl 12927
law 12997
subst 12929 12922 12436 12996 12998
+ 1 12924
= 12925 13000
refl 12923
law 13002
subst 13001 55 1 2278 13003
subst 12926 12927 12437 12999 13004
* 12433 1
+ 55 12985
= 13006 13007
spec 5649 12428 5650
spec 13008 1 13009
subst 12921 12923 12437 13005 13010
= 12299 64
subst 13012 10496 12429 12666 12302
subst 12918 12919 12437 13011 13013
refl 12915
law 13015
subst 12917 11086 12437 13014 13016
+ 1 12299
= 12305 13018
= 12296 1
= 12296 5657
= 12295 1
= 12295 70
refl 12289
law 13024
subst 13023 10496 12429 12666 13025
subst 13022 12463 12318 12508 13026
refl 12290
law 13028
subst 13021 12289 12318 13027 13029
subst 13020 12346 12311 12384 13030
+ 12290 11086
refl 13032
law 13033
subst 13019 12290 12311 13031 13034
subst 12306 12915 12682 13017 13035
subst 12306 12682 12314 12914 13036
subst 12306 12314 12283 12681 13037
subst 12298 11086 17 12304 13038
subst 12288 12290 584 12294 13039
mp 12284 12285 13040
intro 13041
mp 12281 1973 13042
intro 13043
gen 13044
mp 12275 1973 13045
intro 13046
dne 13047
mp 12272 1973 13048
intro 13049
gen 13050
mp 537 12267 13051
intro 13052
dne 13053
mp 551 12261 13054
intro 13055
intro 13056
intro 13057
gen 13058
gen 13059
gen 13060
gen 13061
gen 13062
mp 561 12254 13063
intro 13064
+ 6524 17
* 738 13066
+ 112 13067
= 13068 1
* 1 5470
* 1 6004
* 112 112
* 17 13072
* 1 13073
+ 17 6004
+ 5 13075
+ 13074 13076
+ 13071 13077
+ 13070 13078
+ 64 13079
* 5 13066
+ 13081 112
* 13082 633
+ 13083 17
= 1 13084
= 13084 1
+ 13074 13075
+ 13071 13087
+ 13070 13088
+ 64 13089
+ 13090 5
* 5 5475
* 127 127
* 112 13093
* 5 13094
+ 112 2279
+ 13095 13096
+ 6534 13097
+ 13092 13098
+ 5117 13099
+ 13100 17
= 13101 1
+ 13089 5
+ 64 13103
+ 13099 17
+ 5117 13105
+ 5117 1
= 13106 13107
= 13105 1
+ 13088 5
+ 13070 13110
+ 13098 17
+ 13092 13112
+ 13092 1
= 13113 13114
= 13112 1
+ 13087 5
+ 13071 13117
+ 13097 17
+ 6534 13119
+ 6534 1
= 13120 13121
= 13119 1
+ 13075 5
+ 13074 13124
+ 13096 17
+ 13095 13126
+ 13095 1
= 13127 13128
= 13126 1
+ 5 6004
+ 17 13131
+ 112 25
+ 17 113
= 13133 13134
spec 7527 5 7528
spec 13135 6004 13136
+ 6004 5
+ 17 13138
+ 2279 17
+ 112 13140
= 13141 113
+ 2279 1
+ 1 2279
= 13143 13144
spec 15 6004 1973
spec 13145 5 13146
refl 13139
law 13148
subst 13142 13138 13131 13147 13149
+ 13096 1
+ 112 13143
= 13151 13152
spec 7545 6004 7546
spec 13153 5 13154
subst 13130 13139 13132 13150 13155
subst 13130 13132 13076 13137 13156
refl 13125
law 13158
subst 13129 13124 13076 13157 13159
+ 13097 1
+ 13095 13151
= 13161 13162
* 267 267
* 127 13164
* 17 13165
+ 13166 5
+ 13167 1
+ 13166 8
= 13168 13169
all 13170
spec 23 13074 1973
spec 13171 13075 13172
spec 13163 5 13173
subst 13123 13125 13077 13160 13174
refl 13118
law 13176
subst 13122 13117 13077 13175 13177
+ 13098 1
+ 6534 13161
= 13179 13180
* 17 6537
+ 13182 5
+ 13183 1
+ 13182 8
= 13184 13185
all 13186
spec 23 13071 1973
spec 13187 13087 13188
spec 13181 5 13189
subst 13116 13118 13078 13178 13190
refl 13111
law 13192
subst 13115 13110 13078 13191 13193
+ 13099 1
+ 13092 13179
= 13195 13196
* 17 869
+ 13198 5
+ 13199 1
+ 13198 8
= 13200 13201
all 13202
spec 23 13070 1973
spec 13203 13088 13204
spec 13197 5 13205
subst 13109 13111 13079 13194 13206
refl 13104
law 13208
subst 13108 13103 13079 13207 13209
+ 13100 1
+ 5117 13195
= 13211 13212
+ 13138 1
+ 6004 8
= 13214 13215
all 13216
spec 23 64 1973
spec 13217 13089 13218
spec 13213 5 13219
subst 13102 13104 13080 13210 13220
= 13084 42
= 13083 1
+ 13071 17
+ 64 13224
* 13225 5621
+ 6534 112
+ 5117 13227
* 13228 5623
= 13229 1
+ 64 13070
+ 13231 13088
+ 5117 13092
+ 13233 1
+ 5117 13114
= 13234 13235
spec 13217 13070 13218
spec 13236 13088 13237
* 64 5621
* 13224 5621
+ 13239 13240
* 5117 5623
* 13227 5623
+ 13242 13243
= 13244 1
+ 13231 13240
+ 13233 13243
= 13247 13234
= 13243 1
+ 13071 13074
+ 13250 13075
+ 6534 13095
+ 13252 1
+ 6534 13128
= 13253 13254
spec 13187 13074 13188
spec 13255 13075 13256
* 13071 5621
* 17 5621
+ 13258 13259
* 6534 5623
* 112 5623
+ 13261 13262
= 13263 1
+ 13250 13259
+ 13252 13262
= 13266 13253
= 13262 1
+ 12476 6004
* 112 51
+ 13270 2279
= 13271 13144
spec 53 17 1973
refl 13269
law 13274
subst 13272 12476 17 13273 13275
* 112 304
+ 13270 326
= 13277 13278
* 127 8
+ 4726 1413
= 13280 13281
all 13282
spec 74 17 1973
spec 13283 51 13284
spec 13279 112 13285
subst 13268 13269 13075 13276 13286
refl 13265
law 13288
subst 13267 13259 13075 13287 13289
+ 1 13262
= 13263 13291
= 13261 1
* 13071 51
* 13071 112
+ 13294 13295
* 6534 51
* 6534 127
+ 13297 13298
= 13299 1
+ 13071 13295
+ 6534 13298
= 13302 13121
= 13298 1
* 6004 112
* 1 13305
* 2279 127
* 5 13307
= 13308 59
* 2279 1
* 112 1413
= 13310 13311
all 7415
spec 86 17 1973
spec 13313 112 13314
spec 13312 112 13315
refl 13306
law 13317
subst 13309 13305 13073 13316 13318
* 6534 1
* 5 13310
= 13320 13321
spec 85 6004 5142
spec 13322 112 13323
subst 13304 13306 13074 13319 13324
refl 13301
law 13326
subst 13303 13295 13074 13325 13327
+ 1 13298
= 13299 13329
spec 53 13071 1973
refl 13296
law 13332
subst 13330 13294 13071 13331 13333
subst 13300 13301 13250 13328 13334
* 6534 304
+ 13297 13320
= 13336 13337
* 13182 8
* 13182 5
* 13182 1
+ 13340 13341
= 13339 13342
all 13343
spec 74 13071 1973
spec 13344 51 13345
spec 13338 112 13346
subst 13293 13296 13250 13335 13347
refl 13260
law 13349
subst 13292 13258 13250 13348 13350
subst 13264 13265 13251 13290 13351
* 13227 1
+ 13320 326
= 13353 13354
* 13183 1
+ 13341 59
= 13356 13357
all 13358
spec 80 13071 1973
spec 13359 17 13360
spec 13355 5621 13361
subst 13249 13260 13251 13352 13362
subst 13249 13251 13088 13257 13363
refl 13246
law 13365
subst 13248 13240 13088 13364 13366
+ 1 13243
= 13244 13368
= 13242 1
* 64 51
* 64 112
+ 13371 13372
* 5117 51
* 5117 127
+ 13374 13375
= 13376 1
+ 64 13372
+ 5117 13375
= 13379 13107
* 5117 1
* 5 70
= 13381 13382
spec 85 5 5142
spec 13383 112 13384
refl 13378
law 13386
subst 13380 13372 13070 13385 13387
+ 1 13375
= 13376 13389
spec 53 64 1973
refl 13373
law 13392
subst 13390 13371 64 13391 13393
subst 13377 13378 13231 13388 13394
* 5117 304
+ 13374 13381
= 13396 13397
* 6004 8
* 6004 5
* 6004 1
+ 13400 13401
= 13399 13402
all 13403
spec 74 64 1973
spec 13404 51 13405
spec 13398 112 13406
subst 13370 13373 13231 13395 13407
refl 13241
law 13409
subst 13369 13239 13231 13408 13410
subst 13245 13246 13232 13367 13411
* 13228 1
+ 13381 13353
= 13413 13414
* 13138 1
+ 13401 59
= 13416 13417
all 13418
spec 80 64 1973
spec 13419 13224 13420
spec 13415 5621 13421
subst 13230 13241 13232 13412 13422
subst 13230 13232 13090 13238 13423
* 13225 371
* 13228 633
= 13426 13413
refl 13425
law 13428
subst 13427 371 5621 5680 13429
* 1 633
= 13083 13431
= 13082 1
+ 64 13071
+ 13434 17
+ 5117 6534
+ 13436 1
+ 5117 13121
= 13437 13438
spec 13217 13071 13218
spec 13439 17 13440
= 13082 7493
= 13081 1
* 1 13131
* 5 25
+ 5117 59
= 13445 13446
spec 73 5 12526
spec 13447 6004 13448
= 13081 59
= 13066 1
= 13066 42
spec 5482 17 5483
refl 517
law 13454
subst 13452 421 6004 13453 13455
subst 13451 13138 13131 13147 13456
refl 520
law 13458
subst 13450 517 13131 13457 13459
subst 13443 13444 13434 13449 13460
refl 521
law 13462
subst 13442 520 13434 13461 13463
subst 13433 13435 13225 13441 13464
refl 522
law 13466
subst 13432 521 13225 13465 13467
subst 13223 13425 13226 13430 13468
subst 13223 13226 13090 13424 13469
refl 523
law 13471
subst 13222 522 13090 13470 13472
subst 13086 13091 13080 13221 13473
subst 13085 523 13080 13474 13472
+ 13074 13131
+ 13071 13476
+ 13070 13477
+ 64 13478
+ 17 13479
+ 17 2279
+ 13095 13481
+ 6534 13482
+ 13092 13483
+ 5117 13484
+ 112 13485
= 13486 1
+ 17 13478
+ 64 13488
+ 112 13484
+ 5117 13490
= 13491 13107
= 13490 1
+ 17 13477
+ 13070 13494
+ 112 13483
+ 13092 13496
= 13497 13114
= 13496 1
+ 17 13476
+ 13071 13500
+ 112 13482
+ 6534 13502
= 13503 13121
= 13502 1
+ 13074 13132
+ 112 13481
+ 13095 13507
= 13508 13128
refl 13506
law 13510
subst 13509 13132 13076 13137 13511
+ 112 13128
+ 13095 113
= 13513 13514
spec 7527 13074 7528
spec 13515 13131 13516
subst 13505 13506 13077 13512 13517
refl 13501
law 13519
subst 13504 13500 13077 13518 13520
+ 112 13121
+ 6534 113
= 13522 13523
spec 7527 13071 7528
spec 13524 13476 13525
subst 13499 13501 13078 13521 13526
refl 13495
law 13528
subst 13498 13494 13078 13527 13529
+ 112 13114
+ 13092 113
= 13531 13532
spec 7527 13070 7528
spec 13533 13477 13534
subst 13493 13495 13079 13530 13535
refl 13489
law 13537
subst 13492 13488 13079 13536 13538
+ 112 13107
+ 5117 113
= 13540 13541
spec 7527 64 7528
spec 13542 13478 13543
subst 13487 13489 13080 13539 13544
= 13068 113
= 13067 1
+ 1 1030
+ 51 13548
* 13549 13131
+ 5 6540
+ 51 13551
* 13552 13481
= 13553 1
+ 13070 13250
+ 64 13555
+ 13131 13556
+ 13092 13252
+ 5117 13558
+ 13481 13559
= 13560 1
+ 13074 6004
+ 13071 13562
+ 13070 13563
+ 64 13564
+ 5 13565
+ 13095 2279
+ 6534 13567
+ 13092 13568
+ 5117 13569
+ 17 13570
= 13571 1
+ 5 13564
+ 64 13573
+ 17 13569
+ 5117 13575
= 13576 13107
= 13575 1
+ 5 13563
+ 13070 13579
+ 17 13568
+ 13092 13581
= 13582 13114
= 13581 1
+ 5 13562
+ 13071 13585
+ 17 13567
+ 6534 13587
= 13588 13121
+ 17 13128
+ 13095 25
= 13590 13591
spec 12713 13074 12714
spec 13592 6004 13593
refl 13586
law 13595
subst 13589 13585 13476 13594 13596
+ 17 13121
+ 6534 25
= 13598 13599
spec 12713 13071 12714
spec 13600 13562 13601
subst 13584 13586 13477 13597 13602
refl 13580
law 13604
subst 13583 13579 13477 13603 13605
+ 17 13114
+ 13092 25
= 13607 13608
spec 12713 13070 12714
spec 13609 13563 13610
subst 13578 13580 13478 13606 13611
refl 13574
law 13613
subst 13577 13573 13478 13612 13614
+ 17 13107
+ 5117 25
= 13616 13617
spec 12713 64 12714
spec 13618 13564 13619
subst 13572 13574 13479 13615 13620
+ 6004 13556
+ 5 13622
+ 2279 13559
+ 17 13624
= 13625 25
= 13624 1
+ 6004 13555
+ 64 13628
+ 2279 13558
+ 5117 13630
= 13631 13107
= 13630 1
+ 6004 13250
+ 13070 13634
+ 2279 13252
+ 13092 13636
= 13637 13114
= 13636 1
+ 6004 13074
+ 13071 13640
+ 2279 13095
+ 6534 13642
= 13643 13121
spec 13145 13074 13146
refl 13641
law 13646
subst 13644 13640 13562 13645 13647
+ 2279 13121
+ 6534 13143
= 13649 13650
+ 6537 8
+ 6537 1
+ 5 13653
= 13652 13654
all 13655
spec 34 6004 1973
spec 13656 13071 13657
spec 13651 13074 13658
subst 13639 13641 13563 13648 13659
refl 13635
law 13661
subst 13638 13634 13563 13660 13662
+ 2279 13114
+ 13092 13143
= 13664 13665
spec 13656 13070 13657
spec 13666 13250 13667
subst 13633 13635 13564 13663 13668
refl 13629
law 13670
subst 13632 13628 13564 13669 13671
+ 2279 13107
+ 5117 13143
= 13673 13674
spec 13656 64 13657
spec 13675 13555 13676
subst 13627 13629 13565 13672 13677
refl 13623
law 13679
subst 13626 13622 13565 13678 13680
+ 13481 1
+ 17 13143
= 13682 13683
spec 12380 6004 12381
spec 13684 13556 13685
subst 13561 13623 13566 13681 13686
subst 13561 13566 13479 13621 13687
* 51 13131
* 13548 13131
+ 13689 13690
* 51 13481
* 13551 13481
+ 13692 13693
= 13694 1
+ 13131 13690
+ 13481 13693
= 13697 13682
= 13693 1
+ 13070 13074
+ 13434 13700
+ 13092 13095
+ 13436 13702
= 13703 1
+ 13071 13700
+ 64 13705
+ 6534 13702
+ 5117 13707
= 13708 13107
+ 6534 13114
+ 13092 13121
= 13710 13711
+ 13182 1
+ 5 13713
= 13185 13714
all 13715
spec 34 13071 1973
spec 13716 13070 13717
spec 13712 13074 13718
refl 13706
law 13720
subst 13709 13705 13555 13719 13721
spec 13439 13700 13440
subst 13704 13706 13556 13722 13723
* 1030 13131
+ 13444 13725
* 5 13481
* 6540 13481
+ 13727 13728
= 13729 1
+ 13434 13725
+ 13436 13728
= 13732 13437
= 13728 1
* 1030 5
* 1030 6004
+ 13735 13736
* 6540 17
* 6540 2279
+ 13738 13739
= 13740 1
+ 13070 13736
+ 13092 13739
= 13743 13114
= 13739 1
* 112 6004
* 1 13746
* 127 2279
* 5 13748
= 13749 59
= 13748 1
* 421 112
* 6524 127
= 13753 3007
refl 13752
law 13755
subst 13754 421 6004 13453 13756
= 1 13753
* 6524 1
* 127 326
= 13759 13760
spec 6567 17 6568
spec 13761 112 13762
subst 13758 13752 13746 13763 13756
subst 13751 13752 13305 13757 13764
subst 13751 13305 13073 13316 13765
refl 13747
law 13767
subst 13750 13746 13073 13766 13768
spec 7406 6004 7407
subst 13745 13747 13074 13769 13770
refl 13742
law 13772
subst 13744 13736 13074 13771 13773
+ 1 13739
= 13740 13775
= 13738 1
* 1 148
* 5 146
= 13779 59
refl 13778
law 13781
subst 13780 148 5470 5484 13782
spec 7406 5 7407
subst 13777 13778 13070 13783 13784
refl 13737
law 13786
subst 13776 13735 13070 13785 13787
subst 13741 13742 13700 13774 13788
* 6540 25
+ 13738 7404
= 13790 13791
* 6542 8
* 6542 5
* 6542 1
+ 13794 13795
= 13793 13796
all 13797
spec 74 1030 1973
spec 13798 5 13799
spec 13792 6004 13800
subst 13734 13737 13700 13789 13801
refl 13731
law 13803
subst 13733 13725 13700 13802 13804
+ 1 13728
= 13729 13806
refl 13726
law 13808
subst 13807 13444 13434 13449 13809
subst 13730 13731 13701 13805 13810
* 13551 1
+ 59 7404
= 13812 13813
spec 79 1030 12552
spec 13814 13131 13815
subst 13699 13726 13701 13811 13816
subst 13699 13701 13556 13724 13817
refl 13696
law 13819
subst 13698 13690 13556 13818 13820
+ 1 13693
= 13694 13822
= 13692 1
* 51 6004
+ 233 13825
* 51 2279
+ 4670 13827
= 13828 1
+ 5 13825
+ 17 13827
= 13831 25
spec 56 6004 1973
refl 13830
law 13834
subst 13832 13825 6004 13833 13835
+ 1 13827
= 13828 13837
refl 13826
law 13839
subst 13838 233 5 5637 13840
subst 13829 13830 13131 13836 13841
* 51 25
+ 4670 55
= 13843 13844
* 51 8
+ 233 55
= 13846 13847
all 13848
spec 74 51 1973
spec 13849 5 13850
spec 13845 6004 13851
subst 13824 13826 13131 13842 13852
refl 13691
law 13854
subst 13823 13689 13131 13853 13855
subst 13695 13696 13557 13821 13856
* 13552 1
+ 55 13812
= 13858 13859
spec 5649 13548 5650
spec 13860 13131 13861
subst 13554 13691 13557 13857 13862
subst 13554 13557 13479 13688 13863
* 13549 517
* 13552 13066
= 13866 13858
refl 13865
law 13868
subst 13867 517 13131 13457 13869
* 1 13066
= 13067 13871
= 738 1
+ 13548 51
+ 13551 51
= 13875 1
+ 51 1030
+ 1 13877
+ 5 304
+ 51 8
= 13879 13880
spec 34 1 1973
spec 33 51 13882
spec 13881 1030 13883
+ 1030 51
+ 1 13885
+ 6540 51
+ 5 13887
= 13888 8
+ 6540 1
+ 1 6540
= 13890 13891
spec 15 1030 1973
spec 13892 51 13893
refl 13886
law 13895
subst 13889 13885 13877 13894 13896
+ 13551 1
+ 5 13890
= 13898 13899
spec 22 1030 12422
spec 13900 51 13901
subst 13876 13886 13878 13897 13902
subst 13876 13878 13549 13884 13903
s 13548
= 1 13875
+ 13548 0
s 13907
+ 13551 0
s 13909
= 13910 193
add0 13548
law 13912
refl 13908
law 13914
subst 13911 13907 13548 13913 13915
addS 13548 0
law 13917
subst 13876 13908 13905 13916 13918
refl 13874
law 13920
subst 13906 13874 13905 13919 13921
= 738 193
= 640 1
* 5621 1
* 5623 5
= 13926 1
+ 55 326
+ 233 4726
= 13929 1
+ 1 326
+ 5 4726
= 13932 8
refl 13931
law 13934
subst 13933 326 1030 7410 13935
+ 1 4726
= 13929 13937
refl 13928
law 13939
subst 13938 55 1 2278 13940
subst 13930 13931 13548 13936 13941
spec 5644 1 5651
subst 13927 13928 13548 13942 13943
= 640 64
refl 376
law 13946
subst 13945 371 5621 5680 13947
subst 13924 13925 13548 13944 13948
refl 516
law 13950
subst 13923 376 13548 13949 13951
subst 13873 13905 13874 13922 13952
subst 13873 13874 13549 13904 13953
refl 518
law 13955
subst 13872 516 13549 13954 13956
subst 13547 13865 13550 13870 13957
subst 13547 13550 13479 13864 13958
refl 519
law 13960
subst 13546 518 13479 13959 13961
subst 13069 13480 13080 13545 13962
subst 13069 13080 523 13475 13963
gen 13964
gen 13965
gen 13966
gen 13967
mp 528 13065 13968
intro 13969
imp 495 11843
all 13971
imp 13972 89
all 13973
imp 13974 89
imp 204 13975
all 13976
spec 13976 1 1973
mp 92 13978 4831
intro 13979
imp 375 11843
all 13981
imp 13982 89
all 13983
imp 13984 89
imp 451 13985
imp 13976 13986
all 13987
imp 4511 506
all 13989
imp 13990 89
all 13991
imp 13992 89
imp 97 13993
ind 13976
* 6 112
s 13996
* 13997 1
* 253 0
s 13999
= 13998 14000
imp 14001 89
all 14002
imp 14003 89
imp 4511 14004
all 14005
spec 13991 0 1973
mp 14006 14007 4539
intro 14008
intro 14009
mp 13994 13995 14010
spec 11045 5 11046
mp 102 14012 11048
mp 451 14013 1973
mp 204 1973 14014
= 7 633
imp 14016 89
all 14017
imp 14018 89
* 10527 17
s 14020
= 11853 14021
imp 14022 89
all 14023
imp 14024 89
imp 14019 14025
all 14026
imp 14027 89
all 14028
imp 14029 89
* 456 5
= 14031 12049
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
all 14036
= 113 112
imp 14038 89
all 14039
imp 14040 89
* 586 5
= 14042 12060
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 5365 14049
imp 11988 14050
imp 10525 14051
imp 10522 14052
imp 10080 2798
imp 317 14054
all 14055
* 757 5
s 12085
= 14057 14058
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
all 14063
imp 14064 89
imp 451 14065
imp 10652 14066
imp 14056 14067
imp 10571 14068
all 14069
= 304 591
imp 14071 89
all 14072
imp 14073 89
imp 436 3430
imp 317 14075
all 14076
* 790 5
* 9790 1
s 14079
= 14078 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 451 14087
imp 447 14088
imp 14077 14089
imp 14074 14090
all 14091
all 14092
spec 472 112 1973
spec 14093 17 14094
spec 14070 17 14095
spec 14053 5 14096
mp 432 14097 1973
mp 443 14098 1973
spec 92 17 1973
mp 14041 14099 14100
mp 812 14101 1973
= 7 635
imp 14103 89
all 14104
imp 14105 89
* 12190 17
s 14107
= 12222 14108
imp 14109 89
all 14110
imp 14111 89
imp 14106 14112
all 14113
imp 14114 89
all 14115
imp 14116 89
= 7 861
imp 14118 89
all 14119
imp 14120 89
* 10796 1
* 10827 17
s 14123
= 14122 14124
imp 14125 89
all 14126
imp 14127 89
imp 14121 14128
all 14129
imp 14130 89
all 14131
imp 14132 89
* 127 14108
+ 14134 17
* 12190 14135
s 14136
= 12222 14137
imp 14138 89
all 14139
imp 14140 89
imp 14106 14141
all 14142
* 17 12049
+ 14144 1
spec 14131 14145 1973
* 790 1
= 14147 5
imp 14148 89
all 14149
imp 14150 89
s 12299
* 11902 14152
* 112 14152
+ 14154 5
* 10527 14155
s 14156
= 1 14137
* 12190 1
s 14159
* 127 14160
+ 14161 1
* 12190 14162
s 14163
* 12192 14160
= 14164 14165
* 10827 1
s 14167
* 5 14168
+ 14169 1
* 10827 14170
s 14171
* 10827 5
s 14173
* 14174 14168
= 14172 14175
all 14176
spec 483 10527 1973
spec 14177 112 14178
spec 14166 5 14179
refl 14157
law 14181
subst 14158 14157 14153 14180 14182
imp 1756 89
* 12192 14108
= 12222 14185
imp 14186 89
all 14187
imp 14188 89
* 10827 267
s 14190
= 14147 14191
imp 14192 89
all 14193
imp 14194 89
* 14191 5
= 14147 14196
imp 14197 89
all 14198
imp 14199 89
imp 14195 14200
= 12142 17
imp 14202 89
all 14203
imp 14204 89
= 12142 69
imp 14206 89
all 14207
imp 14208 89
imp 14205 14209
all 14210
* 193 584
s 14212
spec 337 14213 1973
spec 14211 11902 14214
spec 14201 14152 14215
= 14122 14191
imp 14217 89
all 14218
imp 14219 89
imp 12219 14220
spec 14221 1 1973
spec 209 127 11790
spec 340 1 1973
spec 339 127 14224
mp 14106 14225 1973
mp 3394 14223 14226
mp 14184 14227 1973
mp 4800 14222 14228
mp 12226 14216 14229
mp 14189 1973 14230
intro 14231
* 10827 112
s 14233
* 14191 14234
= 14122 14235
imp 14236 89
all 14237
imp 14238 89
subst 2176 1 127 1973 2226
* 861 762
s 14241
* 14242 1
= 14243 5
imp 14244 89
all 14245
imp 14246 89
* 14152 11902
= 1 14185
* 12192 1
* 1 12192
= 14250 14251
spec 66 11902 1973
spec 14252 14152 14253
refl 14153
law 14255
subst 14249 14153 14248 14254 14256
* 9760 1
= 14258 14108
imp 14259 89
all 14260
imp 14261 89
= 14243 14234
imp 14263 89
all 14264
imp 14265 89
* 14234 5
= 14243 14267
imp 14268 89
all 14269
imp 14270 89
imp 14266 14271
* 1281 795
s 14273
* 14274 1
= 14275 17
imp 14276 89
all 14277
imp 14278 89
= 14275 69
imp 14280 89
all 14281
imp 14282 89
imp 14279 14283
all 14284
spec 337 9731 1973
spec 14285 14152 14286
spec 14272 11902 14287
* 9731 17
= 14289 14152
spec 14260 17 1973
mp 14290 14291 1973
intro 14292
mp 14262 14288 14293
subst 14247 14248 14153 14257 14294
subst 14239 127 1 14240 14295
mp 14189 1973 14296
intro 14297
mp 14184 14232 14298
intro 14299
dne 14300
subst 14151 14153 14157 14183 14301
intro 14302
gen 14303
mp 14143 14146 14304
intro 14305
mp 14133 1973 14306
intro 14307
gen 14308
mp 14034 1973 14309
intro 14310
dne 14311
mp 14117 1973 14312
intro 14313
gen 14314
mp 14037 14102 14315
intro 14316
dne 14317
mp 14030 1973 14318
intro 14319
gen 14320
mp 13974 14015 14321
intro 14322
dne 14323
intro 14324
intro 14325
gen 14326
mp 13988 14011 14327
mp 13977 13980 14328
intro 14329
intro 14330
gen 14331
gen 14332
mp 515 13970 14333
intro 14334
* 17 5436
+ 14336 5
* 112 14337
s 14338
= 14339 1
* 17 17
* 5 14341
* 1 14342
+ 1364 5117
+ 14343 14344
+ 51 14345
s 421
* 14347 5436
= 1 14348
= 14348 1
+ 51 5117
+ 51 1364
* 14351 14352
+ 51 6004
* 14354 5471
= 14355 1
+ 14343 5117
+ 14352 14357
* 5 13073
+ 14359 6004
+ 5471 14360
= 14361 1
+ 1364 14357
+ 51 14363
+ 5470 14360
+ 51 14365
= 14366 304
+ 14359 1
+ 5470 14368
+ 5470 1
+ 14359 14370
= 14369 14371
+ 5475 8
+ 5 5476
= 14373 14374
all 14375
spec 34 1364 1973
spec 14376 14343 14377
spec 14372 5117 14378
refl 14364
law 14380
subst 14367 14363 14345 14379 14381
+ 5471 1
+ 51 14370
= 14383 14384
+ 5645 1
= 14386 13880
all 14387
spec 23 51 1973
spec 14388 1364 14389
spec 14385 14357 14390
subst 14362 14364 14346 14382 14391
* 51 14352
* 5117 14352
+ 14393 14394
* 51 5471
* 6004 5471
+ 14396 14397
= 14398 1
+ 14352 14394
+ 5471 14397
= 14401 14383
= 14397 1
+ 5117 14343
+ 6004 1
+ 1 6004
= 14405 14406
spec 15 5117 1973
spec 14407 14343 14408
* 5117 1364
+ 13374 14410
* 6004 51
* 6004 5470
+ 14412 14413
= 14414 1
+ 5117 14410
+ 6004 14413
= 14417 14405
= 14413 1
* 1 14341
* 5 14420
* 5 13072
* 17 14422
= 14423 1
* 64 14341
spec 13383 14341 13384
* 59 14341
* 69 13072
* 1 13072
= 14428 14429
= 70 1364
spec 66 5 1973
spec 14431 1 14432
refl 14427
law 14434
subst 14430 59 64 14433 14435
= 1 14428
spec 6552 1 6553
spec 84 14341 14438
subst 14437 14427 14421 14439 14435
subst 14424 14427 14425 14436 14440
subst 14424 14425 14343 14426 14441
* 17 1364
* 5 14443
* 112 5470
* 17 14445
= 14446 70
= 14445 1
* 1364 17
* 5470 1
* 5 326
= 14450 14451
spec 85 17 5142
spec 14452 17 14453
* 70 17
* 148 112
= 14456 1030
= 326 1030
spec 66 17 1973
spec 14458 1 14459
refl 14455
law 14461
subst 14457 70 1364 14460 14462
= 1 14456
spec 13313 1 13314
spec 6551 17 14465
subst 14464 14455 14443 14466 14462
subst 14448 14455 14449 14463 14467
subst 14448 14449 14420 14454 14468
refl 14444
law 14470
subst 14447 14443 14420 14469 14471
* 17 326
= 13401 14473
spec 6552 17 6553
spec 14474 1364 14475
subst 14419 14444 14421 14472 14476
subst 14419 14421 14343 14442 14477
refl 14416
law 14479
subst 14418 14410 14343 14478 14480
+ 1 14413
= 14414 14482
spec 53 5117 1973
refl 14411
law 14485
subst 14483 13374 5117 14484 14486
subst 14415 14416 14404 14481 14487
* 6004 304
+ 14412 13401
= 14489 14490
* 2279 8
+ 6536 13310
= 14492 14493
all 14494
spec 74 5117 1973
spec 14495 51 14496
spec 14491 1364 14497
subst 14403 14411 14404 14488 14498
subst 14403 14404 14357 14409 14499
refl 14400
law 14501
subst 14402 14394 14357 14500 14502
+ 1 14397
= 14398 14504
= 14396 1
* 51 51
* 51 1364
+ 14507 14508
* 51 5470
+ 14507 14510
= 14511 1
+ 51 14508
+ 51 14510
= 14514 304
spec 56 1364 1973
refl 14513
law 14517
subst 14515 14508 1364 14516 14518
+ 1 14510
= 14511 14520
spec 56 51 1973
refl 14509
law 14523
subst 14521 14507 51 14522 14524
subst 14512 14513 14352 14519 14525
* 51 304
+ 14507 55
= 14527 14528
spec 13849 51 13850
spec 14529 1364 14530
subst 14506 14509 14352 14526 14531
refl 14395
law 14533
subst 14505 14393 14352 14532 14534
subst 14399 14400 14358 14503 14535
* 14354 1
+ 55 13401
= 14537 14538
spec 5649 5117 5650
spec 14539 14352 14540
subst 14356 14395 14358 14536 14541
subst 14356 14358 14346 14392 14542
* 14351 474
* 14354 5436
= 14545 14537
= 5436 1
+ 1364 51
+ 1 5470
= 14370 14549
spec 15 1364 1973
spec 14550 51 14551
s 1364
= 1 5474
= 5474 1
+ 1364 0
s 14556
= 5495 193
add0 1364
law 14559
refl 14557
law 14561
subst 14558 14556 1364 14560 14562
addS 1364 0
law 14564
subst 14555 14557 14553 14563 14565
refl 14548
law 14567
subst 14554 14548 14553 14566 14568
= 5436 193
refl 474
law 14571
subst 14570 70 1364 14460 14572
subst 14547 14553 14548 14569 14573
subst 14547 14548 14352 14552 14574
refl 14544
law 14576
subst 14546 474 14352 14575 14577
* 1 5436
= 14348 14579
= 14347 1
+ 5117 51
spec 14407 51 14408
s 5117
+ 6004 51
= 1 14585
= 14585 1
+ 5117 0
s 14588
+ 6004 0
s 14590
= 14591 193
add0 5117
law 14593
refl 14589
law 14595
subst 14592 14588 5117 14594 14596
addS 5117 0
law 14598
subst 14587 14589 14584 14597 14599
refl 14582
law 14601
subst 14586 14582 14584 14600 14602
= 14347 193
spec 14458 5 14459
refl 479
law 14606
subst 14604 69 5117 14605 14607
subst 14581 14584 14582 14603 14608
subst 14581 14582 14351 14583 14609
refl 480
law 14611
subst 14580 479 14351 14610 14612
subst 14350 14544 14353 14578 14613
subst 14350 14353 14346 14543 14614
subst 14349 480 14346 14615 14612
+ 14345 51
+ 5470 6004
+ 14359 14618
+ 14619 51
= 14620 1
+ 51 14344
+ 14343 14622
+ 14359 304
+ 51 14368
= 14624 14625
* 17 13094
+ 14627 8
+ 14627 1
+ 5 14629
= 14628 14630
all 14631
spec 34 14343 1973
spec 14632 51 14633
spec 14626 14344 14634
+ 14344 51
+ 14343 14636
+ 14618 51
+ 14359 14638
= 14639 14368
= 14638 1
+ 1364 14351
+ 5470 304
= 14643 14384
spec 14376 51 14377
spec 14644 5117 14645
+ 1364 14582
+ 5470 14585
= 14648 14370
refl 14647
law 14650
subst 14649 14582 14351 14583 14651
+ 14618 1
+ 5470 14405
= 14653 14654
+ 5475 5
+ 14656 1
= 14657 14373
all 14658
spec 23 1364 1973
spec 14659 5117 14660
spec 14655 51 14661
subst 14641 14647 14642 14652 14662
subst 14641 14642 14622 14646 14663
refl 14637
law 14665
subst 14640 14636 14622 14664 14666
+ 14619 1
+ 14359 14653
= 14668 14669
+ 14627 5
+ 14671 1
= 14672 14628
all 14673
spec 23 14343 1973
spec 14674 14344 14675
spec 14670 51 14676
subst 14621 14637 14623 14667 14677
subst 14621 14623 14346 14635 14678
s 14345
= 1 14620
+ 14345 0
s 14682
+ 14619 0
s 14684
= 14685 193
add0 14345
law 14687
refl 14683
law 14689
subst 14686 14682 14345 14688 14690
addS 14345 0
law 14692
subst 14621 14683 14680 14691 14693
refl 14617
law 14695
subst 14681 14617 14680 14694 14696
= 14339 193
= 14338 1
* 1 5117
+ 14700 5
+ 1 14701
* 17 14702
* 5 6004
+ 14704 17
+ 5 14705
* 112 14706
= 14707 1
* 17 14701
+ 70 14709
* 112 14705
+ 148 14711
= 14712 1
+ 1364 14709
+ 5470 14711
= 14715 14370
= 14711 1
* 17 14700
+ 14718 69
* 112 14704
+ 14720 421
= 14721 1
+ 14343 69
+ 14359 421
= 14724 14368
refl 14723
law 14726
subst 14725 69 5117 14605 14727
+ 1 421
= 14721 14729
= 14720 1
* 17 5117
* 1 14732
* 5 13746
= 14734 59
= 13746 1
* 5117 17
spec 14474 17 14475
* 69 17
= 13752 1030
refl 14739
law 14741
subst 14740 69 5117 14605 14742
= 1 13752
* 112 70
= 1220 14745
spec 13313 5 13314
spec 14746 17 14747
subst 14744 14739 14732 14748 14742
subst 14736 14739 14737 14743 14749
subst 14736 14737 14342 14738 14750
refl 14733
law 14752
subst 14735 14732 14342 14751 14753
* 1364 5117
spec 14452 5117 14453
* 70 5117
* 148 6004
= 14758 13071
refl 14757
law 14760
subst 14759 70 1364 14460 14761
= 1 14758
spec 6551 5117 14465
subst 14763 14757 14718 14764 14761
subst 14731 14757 14755 14762 14765
subst 14731 14755 14733 14756 14766
subst 14731 14733 14343 14754 14767
refl 14719
law 14769
subst 14730 14718 14343 14768 14770
subst 14722 14723 14357 14728 14771
+ 14704 1
* 112 14773
+ 14720 326
= 14774 14775
spec 13283 14700 13284
spec 14776 5 14777
subst 14717 14719 14357 14772 14778
refl 14714
law 14780
subst 14716 14709 14357 14779 14781
+ 1 14711
= 14712 14783
refl 14710
law 14785
subst 14784 70 1364 14460 14786
subst 14713 14714 14363 14782 14787
spec 13283 1 13284
spec 12489 14701 14789
subst 14708 14710 14363 14788 14790
subst 14708 14363 14345 14379 14791
= 14338 326
= 14337 1
+ 14701 1
+ 14705 5
= 14796 1
+ 14700 13
+ 14704 8
+ 5 14773
= 14799 14800
* 17 2279
+ 14802 8
+ 14802 1
+ 5 14804
= 14803 14805
all 14806
spec 34 14700 1973
spec 14807 1 14808
spec 14801 5 14809
+ 14700 8
+ 14704 18
= 14812 14773
refl 14811
law 14814
subst 14813 8 13 12671 14815
+ 14705 1
+ 14704 25
= 14817 14818
+ 14802 5
+ 14820 1
= 14821 14803
all 14822
spec 23 14700 1973
spec 14823 5 14824
spec 14819 1 14825
subst 14797 14811 14798 14816 14826
subst 14797 14798 14702 14810 14827
= 14337 13
= 14336 1
* 5 14352
* 17 5471
= 14832 1
+ 5 14700
spec 11816 14700 11817
* 5 1364
+ 12473 14836
* 17 5470
+ 12476 14838
= 14839 1
+ 5 14836
+ 17 14838
= 14842 25
= 14838 1
* 64 17
spec 13383 17 13384
* 59 17
* 69 112
= 14848 1030
refl 14847
law 14850
subst 14849 59 64 14433 14851
= 1 14848
spec 84 17 14438
subst 14853 14847 14836 14854 14851
subst 14844 14847 14845 14852 14855
subst 14844 14845 14700 14846 14856
refl 14841
law 14858
subst 14843 14836 14700 14857 14859
+ 1 14838
= 14839 14861
refl 14837
law 14863
subst 14862 12473 5 7205 14864
subst 14840 14841 14834 14860 14865
spec 12505 1364 12506
subst 14833 14837 14834 14866 14867
subst 14833 14834 14701 14835 14868
= 14336 70
refl 475
law 14871
subst 14870 474 14352 14575 14872
subst 14830 14831 14701 14869 14873
refl 476
law 14875
subst 14829 475 14701 14874 14876
subst 14794 14795 14702 14828 14877
refl 477
law 14879
subst 14793 476 14702 14878 14880
subst 14699 14703 14345 14792 14881
refl 478
law 14883
subst 14698 477 14345 14882 14884
subst 14340 14680 14617 14697 14885
subst 14340 14617 14346 14679 14886
subst 14340 14346 480 14616 14887
gen 14888
gen 14889
gen 14890
mp 484 14335 14891
intro 14892
* 9113 5
* 9731 1
s 14895
= 14894 14896
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
= 58 267
imp 14904 89
all 14905
spec 10524 193 1973
spec 308 1 1973
mp 308 14907 14908
= 113 127
imp 14910 89
all 14911
imp 14912 89
imp 707 186
imp 10375 14914
spec 4528 17 4529
spec 14915 112 14916
+ 193 5
= 14918 17
spec 493 5 1973
+ 6 17
= 14921 1
+ 51 13
+ 168 5
= 1 14924
= 14924 1
+ 7465 5
= 14927 1
+ 51 18
= 14929 304
refl 13880
law 14931
subst 14930 8 13 12671 14932
+ 7465 1
+ 51 25
= 14934 14935
spec 14388 5 14389
spec 14936 1 14937
subst 14928 13880 14923 14933 14938
= 14924 13
= 168 1
spec 11816 51 11817
= 1 7492
= 7492 1
= 7499 193
add0 5
law 14946
refl 4702
law 14948
subst 14945 4701 5 14947 14949
addS 5 0
law 14951
subst 14944 4702 6 14950 14952
refl 4696
law 14954
subst 14943 4696 6 14953 14955
subst 14941 4696 5645 14942 14956
refl 7
law 14958
subst 14940 6 5645 14957 14959
subst 14926 14386 14923 14939 14960
subst 14925 7 14923 14961 14959
+ 304 5
spec 14388 1 14389
spec 14387 5 14964
= 14921 42
refl 14918
law 14967
subst 14966 193 304 4722 14968
subst 14922 14963 14923 14965 14969
subst 14922 14923 7 14962 14970
subst 14922 7 17 1973 14971
mp 14919 14920 14972
intro 14973
mp 495 14917 14974
mp 14913 14975 1973
mp 5365 14909 14976
* 10674 5
s 14258
= 14978 14979
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
* 9113 1
* 9112 9112
* 9112 14988
s 14989
= 14987 14990
imp 14991 89
all 14992
= 304 9112
imp 14994 89
all 14995
imp 14996 89
spec 419 452 1973
= 304 640
imp 14999 89
all 15000
imp 15001 89
imp 317 15002
imp 11996 15003
spec 324 168 1973
spec 15004 267 15005
mp 11992 15006 12027
mp 10571 15007 1973
mp 14997 14998 15008
* 635 762
s 15010
* 15011 5
s 14243
= 15012 15013
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
* 633 10673
* 5395 15021
+ 15022 5
* 10674 15023
= 15024 14979
imp 15025 89
all 15026
imp 15027 89
* 371 9112
* 5435 15029
+ 15030 1
spec 15018 15031 1973
* 9113 15031
* 9731 15030
s 15034
= 15033 15035
spec 15026 15030 1973
= 15024 1
* 9113 15030
+ 15039 14987
* 10674 15022
+ 15041 14978
= 15042 1
+ 15039 14990
* 10673 10673
* 10673 15045
s 15046
+ 15041 15047
= 15048 1
* 585 15030
s 15050
+ 15039 15051
* 9669 15022
s 15053
+ 15041 15054
= 15055 1
+ 9113 585
* 15057 15030
s 15058
+ 10674 9669
* 15060 15022
s 15061
* 1 15022
s 15063
= 15062 15064
= 1 9760
= 9760 1
+ 371 168
* 15068 584
s 15069
+ 633 371
* 15071 591
s 15072
= 15073 1
+ 9112 585
s 15075
= 1 15060
+ 10674 1
+ 10673 1
s 15079
= 15078 15080
spec 11 9112 1973
spec 15081 585 15082
refl 15057
law 15084
subst 15077 15057 15076 15083 15085
= 15073 193
* 15071 1
+ 643 376
= 15088 15089
+ 635 5
* 15091 1
+ 11270 59
= 15092 15093
all 15094
spec 80 371 1973
spec 15095 168 15096
spec 15090 584 15097
refl 15070
law 15099
subst 15087 15069 15075 15098 15100
subst 15074 15076 15057 15086 15101
s 5132
= 9760 15103
+ 371 17
s 15105
= 1 15071
addS 371 17
law 15108
refl 15068
law 15110
subst 15107 15068 15106 15109 15111
= 635 193
+ 633 112
= 1 15114
refl 15105
law 15116
subst 15115 15105 127 1973 15117
refl 633
law 15119
subst 15113 127 15105 15118 15120
subst 12642 15106 15068 15112 15121
refl 9731
law 15123
subst 15104 633 15068 15122 15124
subst 15067 15070 15057 15102 15125
subst 15066 9731 15057 15126 15124
refl 15059
law 15128
subst 15065 15057 9731 15127 15129
+ 15039 15050
s 15131
+ 15041 15053
s 15133
= 15134 193
= 1 15061
* 15060 1
* 10674 1
* 9669 1
+ 15138 15139
= 15137 15140
+ 15011 5
* 15142 1
* 15011 1
+ 15144 59
= 15143 15145
all 15146
spec 80 9113 1973
spec 15147 585 15148
spec 15141 15030 15149
refl 15058
law 15151
subst 15136 15058 15131 15150 15152
refl 15132
law 15154
subst 15135 15131 15058 15153 15155
addS 15039 15050
law 15157
subst 15056 15132 15059 15156 15158
subst 15056 15059 15035 15130 15159
+ 15041 193
= 15048 15161
= 1 15053
= 15053 1
* 168 5435
* 584 15029
* 15165 15166
* 591 15021
* 1 15168
= 15169 15046
* 371 5395
= 1 15171
= 15171 1
* 168 5
* 371 15174
* 371 17
* 633 15176
= 15177 643
refl 15175
law 15179
subst 15178 15174 584 1973 15180
+ 14704 5470
+ 5117 15182
+ 5 15183
= 1 15177
= 15177 1
+ 5 5117
* 5621 15187
* 5623 13075
= 15189 1
+ 15187 15182
+ 13075 1
+ 17 14405
= 15192 15193
spec 12380 5117 12381
spec 15194 15182 15195
* 51 15187
* 112 15187
+ 15197 15198
* 51 13075
* 127 13075
+ 15200 15201
= 15202 1
+ 15187 15198
+ 13075 15201
= 15205 15192
= 15201 1
+ 5470 14704
spec 5478 14704 5479
* 112 5117
+ 148 15210
* 127 6004
+ 146 15212
= 15213 1
+ 5470 15210
+ 5475 15212
= 15216 5476
= 15212 1
* 5 421
* 17 6524
= 15220 70
refl 15219
law 15222
subst 15221 421 6004 13453 15223
* 5470 17
spec 6548 17 6554
* 148 17
* 146 112
= 15228 1030
refl 15227
law 15230
subst 15229 148 5470 5484 15231
= 1 15228
spec 6563 17 6569
subst 15233 15227 15210 15234 15231
subst 15218 15227 15225 15232 15235
subst 15218 15225 15219 15226 15236
subst 15218 15219 14704 15224 15237
refl 15215
law 15239
subst 15217 15210 14704 15238 15240
+ 1 15212
= 15213 15242
refl 15211
law 15244
subst 15243 148 5470 5484 15245
subst 15214 15215 15208 15241 15246
* 127 25
+ 146 1413
= 15248 15249
* 267 8
+ 4765 1268
= 15251 15252
all 15253
spec 74 112 1973
spec 15254 5 15255
spec 15250 5117 15256
subst 15207 15211 15208 15247 15257
subst 15207 15208 15182 15209 15258
refl 15204
law 15260
subst 15206 15198 15182 15259 15261
+ 1 15201
= 15202 15263
= 15200 1
* 51 5117
+ 233 15266
+ 4670 13825
= 15268 1
+ 5 15266
+ 17 13825
= 15271 25
spec 56 5117 1973
refl 15270
law 15274
subst 15272 15266 5117 15273 15275
+ 1 13825
= 15268 15277
refl 15267
law 15279
subst 15278 233 5 5637 15280
subst 15269 15270 15187 15276 15281
spec 13845 5117 13851
subst 15265 15267 15187 15282 15283
refl 15199
law 15285
subst 15264 15197 15187 15284 15286
subst 15203 15204 15191 15262 15287
spec 5644 15187 5651
subst 15190 15199 15191 15288 15289
subst 15190 15191 15184 15196 15290
* 5621 15174
* 5623 15176
= 15293 5642
= 15176 1
* 7465 5
* 5621 17
= 15297 1
+ 233 69
+ 4670 421
= 15300 1
+ 5 69
+ 17 421
= 15303 25
refl 15302
law 15305
subst 15304 69 5117 14605 15306
= 15300 14729
refl 15299
law 15309
subst 15308 233 5 5637 15310
subst 15301 15302 15187 15307 15311
= 13925 13928
spec 5649 17 5650
spec 15313 5 15314
subst 15298 15299 15187 15312 15315
= 15176 1364
refl 15174
law 15318
subst 15317 168 7465 7510 15319
subst 15295 15296 15187 15316 15320
refl 15292
law 15322
subst 15294 15174 15187 15321 15323
* 1 15176
= 15177 15325
subst 15326 371 5621 5680 15180
subst 15186 15292 15188 15324 15327
subst 15186 15188 15184 15291 15328
subst 15185 15175 15184 15329 15180
* 7465 5618
+ 17 5475
* 5621 15332
= 15333 1
+ 5117 14704
+ 5618 15335
+ 6004 14802
+ 15332 15337
= 15338 1
+ 5470 15335
+ 5 15340
+ 5475 15337
+ 17 15342
= 15343 25
= 15342 1
+ 5117 15208
+ 5475 14802
+ 6004 15347
= 15348 14405
refl 15346
law 15350
subst 15349 15208 15182 15209 15351
+ 5475 14405
+ 6004 5476
= 15353 15354
+ 869 8
+ 869 1
+ 5 15357
= 15356 15358
all 15359
spec 34 5470 1973
spec 15360 5117 15361
spec 15355 14704 15362
subst 15345 15346 15183 15352 15363
refl 15341
law 15365
subst 15344 15340 15183 15364 15366
+ 15332 1
+ 17 5476
= 15368 15369
spec 12380 5470 12381
spec 15370 15335 15371
subst 15339 15341 15184 15367 15372
* 51 5618
* 17 5618
+ 15374 15375
* 51 15332
* 112 15332
+ 15377 15378
= 15379 1
+ 5618 15375
+ 15332 15378
= 15382 15368
= 15378 1
+ 69 14838
* 112 5475
+ 421 15386
= 15387 1
+ 5117 14838
+ 6004 15386
= 15390 14405
= 15386 1
* 5117 112
spec 14474 112 14475
* 421 127
= 15395 3007
refl 14848
law 15397
subst 15396 69 5117 14605 15398
= 1 15395
spec 14746 112 14747
subst 15400 14848 14838 15401 15398
subst 15392 14848 15393 15399 15402
subst 15392 15393 14704 15394 15403
refl 15389
law 15405
subst 15391 14838 14704 15404 15406
+ 1 15386
= 15387 15408
refl 15385
law 15410
subst 15409 69 5117 14605 15411
subst 15388 15389 15335 15407 15412
* 112 25
+ 421 326
= 15414 15415
spec 13283 5 13284
spec 15416 5470 15417
subst 15384 15385 15335 15413 15418
refl 15381
law 15420
subst 15383 15375 15335 15419 15421
+ 1 15378
= 15379 15423
= 15377 1
+ 233 14510
* 51 5475
+ 4670 15427
= 15428 1
+ 5 14510
+ 17 15427
= 15431 25
spec 56 5470 1973
refl 15430
law 15434
subst 15432 14510 5470 15433 15435
+ 1 15427
= 15428 15437
refl 15426
law 15439
subst 15438 233 5 5637 15440
subst 15429 15430 5618 15436 15441
spec 13845 5470 13851
subst 15425 15426 5618 15442 15443
refl 15376
law 15445
subst 15424 15374 5618 15444 15446
subst 15380 15381 15336 15422 15447
spec 15313 5618 15314
subst 15334 15376 15336 15448 15449
subst 15334 15336 15184 15373 15450
* 7465 5435
* 5621 5395
= 15453 13925
refl 15452
law 15455
subst 15454 5435 5618 5684 15456
* 1 5395
= 15171 15458
refl 15165
law 15460
subst 15459 168 7465 7510 15461
subst 15173 15452 15331 15457 15462
subst 15173 15331 15184 15451 15463
subst 15173 15184 15175 15330 15464
subst 15173 15175 9112 15181 15465
subst 15172 15165 9112 15466 15461
* 10673 1
= 15468 15046
= 1 15168
= 15168 1
* 584 371
* 15472 9112
* 591 633
* 15474 10673
* 1 10673
= 15475 15476
spec 5133 371 5134
refl 15473
law 15479
subst 15477 15472 9112 15478 15480
= 1 15475
* 15474 1
* 591 643
= 15483 15484
spec 5161 371 5162
spec 15485 9112 15486
subst 15482 15473 15166 15487 15480
subst 15471 15473 14988 15481 15488
refl 15166
law 15490
subst 15470 15166 14988 15489 15491
refl 14989
law 15493
subst 15469 14988 15166 15492 15494
subst 15170 9112 15165 15467 15495
* 5395 1
* 9669 15497
* 15171 2407
= 15498 15499
* 9715 59
* 640 2627
= 15501 15502
all 15503
* 8096 59
* 1003 70
= 15505 15506
all 15507
all 15508
spec 427 168 1973
spec 15509 584 15510
spec 15504 5435 15511
spec 15500 15029 15512
subst 15164 15167 14989 15496 15513
refl 15050
law 15515
subst 15163 15050 14989 15514 15516
refl 15044
law 15518
subst 15162 14989 15050 15517 15519
subst 15049 15052 15035 15160 15520
+ 15041 1
= 15042 15522
refl 15040
law 15524
subst 15523 14987 14990 1973 15525
subst 15043 15044 15035 15521 15526
+ 15022 1
* 10674 15528
+ 15041 15138
= 15529 15530
* 15011 8
+ 15012 15144
= 15532 15533
all 15534
spec 74 9113 1973
spec 15535 15030 15536
spec 15531 1 15537
subst 15038 15040 15035 15527 15538
mp 15036 15037 15539
intro 15540
mp 15028 15032 15541
intro 15542
mp 15020 1973 15543
intro 15544
gen 15545
mp 14993 15009 15546
intro 15547
dne 15548
mp 14986 1973 15549
intro 15550
gen 15551
mp 14906 14977 15552
intro 15553
dne 15554
mp 14903 1973 15555
intro 15556
gen 15557
mp 450 1973 15558
intro 15559
dne 15560
intro 15561
intro 15562
intro 15563
intro 15564
gen 15565
gen 15566
gen 15567
gen 15568
mp 473 14893 15569
intro 15570
* 6524 69
= 15572 1
* 112 83
* 112 69
* 127 15575
= 15576 1
* 112 13382
* 146 148
= 1 15579
spec 6563 70 6569
refl 423
law 15582
subst 15580 423 15578 15581 15583
= 15576 1413
= 15575 1
* 17 148
= 1 15587
= 15587 1
= 15587 70
refl 13382
law 15591
subst 15590 70 1364 14460 15592
subst 15589 14836 14700 14857 15593
subst 15588 13382 14700 15594 15592
* 17 64
= 15210 1
* 1 69
= 15219 59
refl 15598
law 15600
subst 15599 69 5117 14605 15601
* 1364 5
spec 14452 5 14453
* 70 5
= 15227 1364
refl 15605
law 15607
subst 15606 70 1364 14460 15608
= 1 15227
spec 6551 5 14465
subst 15610 15605 15596 15611 15608
subst 15597 15605 15603 15609 15612
subst 15597 15603 15598 15604 15613
subst 15597 15598 14700 15602 15614
= 15575 326
refl 83
law 15617
subst 15616 59 64 14433 15618
subst 15586 15596 14700 15615 15619
subst 15586 14700 13382 15595 15620
refl 15574
law 15622
subst 15585 83 13382 15621 15623
subst 15577 15578 423 15584 15624
spec 13761 59 13762
subst 15573 15574 423 15625 15626
gen 15627
gen 15628
gen 15629
gen 15630
mp 428 15571 15631
intro 15632
spec 410 1 1973
mp 317 15634 1973
* 168 1
* 17 14341
s 15637
= 15636 15638
imp 15639 89
all 15640
imp 15641 89
s 59
* 6 15643
= 15644 414
spec 15640 15643 1973
s 64
* 193 15647
* 1 1
* 1 15649
s 15650
= 15648 15651
subst 1509 5 193 1973 3789
* 6 5
s 15654
* 9348 15655
= 15656 1
+ 15649 15650
+ 15649 15658
+ 15649 15659
+ 1 15660
+ 1 15661
+ 1 15662
+ 51 15663
+ 51 15664
* 193 193
* 193 15666
s 15667
* 6 6
* 6 15669
s 15670
= 1 15671
= 15671 1
+ 15664 51
+ 412 413
+ 412 15675
+ 412 15676
+ 5 15677
+ 5 15678
+ 5 15679
+ 51 15680
+ 15681 51
= 15682 1
+ 15663 51
+ 51 15684
+ 15680 51
+ 51 15686
= 15687 304
= 15686 1
+ 51 15662
+ 1 15690
spec 13881 15662 13883
+ 15662 51
+ 1 15693
+ 15679 51
+ 5 15695
= 15696 8
= 15695 1
+ 51 15661
+ 1 15699
spec 13881 15661 13883
+ 15661 51
+ 1 15702
+ 15678 51
+ 5 15704
= 15705 8
= 15704 1
+ 51 15660
+ 1 15708
spec 13881 15660 13883
+ 15660 51
+ 1 15711
+ 15677 51
+ 5 15713
= 15714 8
= 15713 1
+ 51 15659
+ 15649 15717
+ 412 304
+ 412 1
+ 51 15720
= 15719 15721
+ 14341 8
+ 14341 1
+ 5 15724
= 15723 15725
all 15726
spec 34 15649 1973
spec 15727 51 15728
spec 15722 15659 15729
+ 15659 51
+ 15649 15731
+ 15676 51
+ 412 15733
= 15734 15720
= 15733 1
+ 51 15658
+ 15649 15737
spec 15722 15658 15729
+ 15658 51
+ 15649 15740
+ 15675 51
+ 412 15742
= 15743 15720
= 15742 1
+ 51 15650
+ 15649 15746
spec 15722 15650 15729
+ 15650 51
+ 15649 15749
+ 413 51
+ 412 15751
= 15752 15720
+ 413 1
+ 1 413
= 15754 15755
spec 15 15650 1973
spec 15756 51 15757
refl 15750
law 15759
subst 15753 15749 15746 15758 15760
+ 15675 1
+ 412 15754
= 15762 15763
+ 14341 5
+ 15765 1
= 15766 15723
all 15767
spec 23 15649 1973
spec 15768 15650 15769
spec 15764 51 15770
subst 15745 15750 15747 15761 15771
subst 15745 15747 15737 15748 15772
refl 15741
law 15774
subst 15744 15740 15737 15773 15775
+ 15676 1
+ 412 15762
= 15777 15778
spec 15768 15658 15769
spec 15779 51 15780
subst 15736 15741 15738 15776 15781
subst 15736 15738 15717 15739 15782
refl 15732
law 15784
subst 15735 15731 15717 15783 15785
+ 15677 1
+ 412 15777
= 15787 15788
spec 15768 15659 15769
spec 15789 51 15790
subst 15716 15732 15718 15786 15791
subst 15716 15718 15708 15730 15792
refl 15712
law 15794
subst 15715 15711 15708 15793 15795
+ 15678 1
+ 5 15787
= 15797 15798
spec 22 15660 12422
spec 15799 51 15800
subst 15707 15712 15709 15796 15801
subst 15707 15709 15699 15710 15802
refl 15703
law 15804
subst 15706 15702 15699 15803 15805
+ 15679 1
+ 5 15797
= 15807 15808
spec 22 15661 12422
spec 15809 51 15810
subst 15698 15703 15700 15806 15811
subst 15698 15700 15690 15701 15812
refl 15694
law 15814
subst 15697 15693 15690 15813 15815
+ 15680 1
+ 5 15807
= 15817 15818
spec 22 15662 12422
spec 15819 51 15820
subst 15689 15694 15691 15816 15821
subst 15689 15691 15664 15692 15822
refl 15685
law 15824
subst 15688 15684 15664 15823 15825
+ 15681 1
+ 51 15817
= 15827 15828
spec 14388 15663 14389
spec 15829 51 15830
subst 15683 15685 15665 15826 15831
s 15664
= 1 15682
+ 15664 0
s 15835
+ 15681 0
s 15837
= 15838 193
add0 15664
law 15840
refl 15836
law 15842
subst 15839 15835 15664 15841 15843
addS 15664 0
law 15845
subst 15683 15836 15833 15844 15846
refl 15674
law 15848
subst 15834 15674 15833 15847 15849
= 15671 193
= 15670 1
+ 1 15649
+ 1 15853
+ 51 15854
* 304 15855
+ 5 412
+ 5 15857
+ 51 15858
* 5645 15859
= 15860 1
+ 1 15659
+ 15855 15862
+ 5 15676
+ 15859 15864
= 15865 1
+ 15854 15862
+ 51 15867
+ 15858 15864
+ 51 15869
= 15870 304
= 15869 1
+ 15853 15862
+ 1 15873
+ 15857 15864
+ 5 15875
= 15876 8
= 15875 1
+ 15649 15862
+ 1 15879
+ 412 15864
+ 5 15881
= 15882 8
+ 412 8
+ 5 15720
= 15884 15885
spec 15727 1 15728
spec 15886 15659 15887
refl 15880
law 15889
subst 15883 15879 15661 15888 15890
+ 15857 1
= 15892 15885
spec 22 15649 12422
spec 15893 15862 15894
subst 15878 15880 15662 15891 15895
refl 15874
law 15897
subst 15877 15873 15662 15896 15898
+ 15858 1
+ 5 15892
= 15900 15901
spec 22 15853 12422
spec 15902 15862 15903
subst 15872 15874 15663 15899 15904
refl 15868
law 15906
subst 15871 15867 15663 15905 15907
+ 15859 1
+ 51 15900
= 15909 15910
spec 14388 15854 14389
spec 15911 15862 15912
subst 15866 15868 15664 15908 15913
* 51 15855
* 1 15855
+ 15915 15916
* 51 15859
* 5 15859
+ 15918 15919
= 15920 1
+ 15855 15916
+ 15859 15919
= 15923 15909
= 15919 1
* 1 15854
+ 52 15926
* 5 15858
+ 12473 15928
= 15929 1
+ 1 15926
+ 5 15928
= 15932 8
= 15928 1
* 1 15853
+ 15649 15935
* 5 15857
+ 412 15937
= 15938 15720
* 5 8
+ 412 59
= 15940 15941
spec 73 1 12526
spec 15942 15649 15943
refl 15936
law 15945
subst 15939 15935 15658 15944 15946
spec 15942 15853 15943
subst 15934 15936 15659 15947 15948
refl 15931
law 15950
subst 15933 15926 15659 15949 15951
+ 1 15928
= 15929 15953
refl 15927
law 15955
subst 15954 52 1 12534 15956
subst 15930 15931 15862 15952 15957
spec 12541 15854 12542
subst 15925 15927 15862 15958 15959
refl 15922
law 15961
subst 15924 15916 15862 15960 15962
+ 1 15919
= 15920 15964
= 15918 1
* 51 15854
+ 14507 15967
* 51 15858
+ 14507 15969
= 15970 1
+ 51 15967
+ 51 15969
= 15973 304
= 15969 1
* 51 15853
+ 55 15976
* 51 15857
+ 233 15978
= 15979 1
+ 1 15976
+ 5 15978
= 15982 8
= 15978 1
* 51 15649
+ 55 15985
* 51 412
+ 233 15987
= 15988 1
+ 1 15985
+ 5 15987
= 15991 8
spec 56 15649 1973
refl 15990
law 15994
subst 15992 15985 15649 15993 15995
+ 1 15987
= 15988 15997
refl 15986
law 15999
subst 15998 55 1 2278 16000
subst 15989 15990 15853 15996 16001
spec 13849 1 13850
spec 13848 15649 16003
subst 15984 15986 15853 16002 16004
refl 15981
law 16006
subst 15983 15976 15853 16005 16007
+ 1 15978
= 15979 16009
refl 15977
law 16011
subst 16010 55 1 2278 16012
subst 15980 15981 15854 16008 16013
spec 13848 15853 16003
subst 15975 15977 15854 16014 16015
refl 15972
law 16017
subst 15974 15967 15854 16016 16018
+ 1 15969
= 15970 16020
refl 15968
law 16022
subst 16021 14507 51 14522 16023
subst 15971 15972 15855 16019 16024
spec 14529 15854 14530
subst 15966 15968 15855 16025 16026
refl 15917
law 16028
subst 15965 15915 15855 16027 16029
subst 15921 15922 15863 15963 16030
spec 5649 1 5650
spec 5648 15855 16032
subst 15861 15917 15863 16031 16033
subst 15861 15863 15664 15914 16034
* 304 15666
* 5645 15669
= 16037 5646
= 15669 1
* 304 304
* 5645 5645
= 16041 1
+ 304 15853
spec 14387 15853 14964
* 1 304
+ 14527 16045
* 51 5645
* 5 5645
+ 16047 16048
= 16049 1
+ 304 16045
+ 5645 16048
= 16052 14386
= 16048 1
+ 52 15649
+ 12473 412
+ 1 412
= 16056 16057
refl 16055
law 16059
subst 16058 52 1 12534 16060
spec 12541 1 12542
subst 16054 16055 15853 16061 16062
refl 16051
law 16064
subst 16053 16045 15853 16063 16065
+ 1 16048
= 16049 16067
= 16047 1
+ 14507 233
= 16070 1
+ 51 55
+ 51 233
= 16073 304
refl 16072
law 16075
subst 16074 55 1 2278 16076
+ 1 233
= 16070 16078
refl 14528
law 16080
subst 16079 14507 51 14522 16081
subst 16071 16072 304 16077 16082
spec 14529 1 14530
subst 16069 14528 304 16083 16084
refl 16046
law 16086
subst 16068 14527 304 16085 16087
subst 16050 16051 16043 16066 16088
spec 5648 304 16032
subst 16042 16046 16043 16089 16090
subst 16042 16043 15855 16044 16091
* 304 193
* 5645 6
= 16094 5646
refl 16093
law 16096
subst 16095 193 304 4722 16097
* 1 6
= 15669 16099
refl 15666
law 16101
subst 16100 193 304 4722 16102
subst 16039 16093 16040 16098 16103
subst 16039 16040 15855 16092 16104
refl 16036
law 16106
subst 16038 15666 15855 16105 16107
* 1 15669
= 15670 16109
refl 15667
law 16111
subst 16110 193 304 4722 16112
subst 15852 16036 15856 16108 16113
subst 15852 15856 15664 16035 16114
refl 15668
law 16116
subst 15851 15667 15664 16115 16117
subst 15673 15833 15674 15850 16118
subst 15673 15674 15665 15832 16119
subst 15672 15668 15665 16120 16117
+ 51 304
+ 51 15853
* 16122 16123
+ 51 5645
+ 51 15857
* 16125 16126
= 16127 1
+ 1 15862
+ 51 16129
+ 16123 16130
+ 5 15864
+ 51 16132
+ 16126 16133
= 16134 1
+ 15853 16130
+ 51 16136
+ 15857 16133
+ 51 16138
= 16139 304
= 16138 1
+ 15649 16130
+ 1 16142
+ 412 16133
+ 5 16144
= 16145 8
= 16144 1
+ 15649 16129
+ 51 16148
+ 412 16132
+ 51 16150
= 16151 304
= 16150 1
spec 15886 15862 15887
subst 16153 15880 15662 15891 16154
refl 16149
law 16156
subst 16152 16148 15662 16155 16157
spec 15722 16129 15729
subst 16147 16149 15690 16158 16159
refl 16143
law 16161
subst 16146 16142 15690 16160 16162
spec 15893 16130 15894
subst 16141 16143 15691 16163 16164
subst 16141 15691 15664 15692 16165
refl 16137
law 16167
subst 16140 16136 15664 16166 16168
+ 16126 1
+ 51 15892
= 16170 16171
spec 14388 15853 14389
spec 16172 16130 16173
subst 16135 16137 15665 16169 16174
* 51 16123
* 304 16123
+ 16176 16177
* 51 16126
* 5645 16126
+ 16179 16180
= 16181 1
+ 16123 16177
+ 16126 16180
= 16184 16170
= 16180 1
+ 1 15658
+ 16123 16187
+ 5 15675
+ 16126 16189
= 16190 1
+ 15853 16187
+ 51 16192
+ 15857 16189
+ 51 16194
= 16195 304
= 16194 1
+ 15649 16187
+ 1 16198
+ 412 16189
+ 5 16200
= 16201 8
spec 15886 15658 15887
refl 16199
law 16204
subst 16202 16198 15862 16203 16205
spec 15893 16187 15894
subst 16197 16199 16129 16206 16207
refl 16193
law 16209
subst 16196 16192 16129 16208 16210
spec 16172 16187 16173
subst 16191 16193 16130 16211 16212
* 1 16123
+ 16176 16214
* 5 16126
+ 16179 16216
= 16217 1
+ 16123 16214
+ 16126 16216
= 16220 16170
= 16216 1
+ 52 15935
+ 12473 15937
= 16224 1
+ 1 15935
+ 5 15937
= 16227 8
refl 16226
law 16229
subst 16228 15935 15658 15944 16230
+ 1 15937
= 16224 16232
refl 16223
law 16234
subst 16233 52 1 12534 16235
subst 16225 16226 16187 16231 16236
spec 12541 15853 12542
subst 16222 16223 16187 16237 16238
refl 16219
law 16240
subst 16221 16214 16187 16239 16241
+ 1 16216
= 16217 16243
= 16179 1
+ 14507 15976
+ 14507 15978
= 16247 1
+ 51 15976
+ 51 15978
= 16250 304
refl 16249
law 16252
subst 16251 15976 15853 16005 16253
= 16247 16009
refl 16246
law 16256
subst 16255 14507 51 14522 16257
subst 16248 16249 16123 16254 16258
spec 14529 15853 14530
subst 16245 16246 16123 16259 16260
refl 16215
law 16262
subst 16244 16176 16123 16261 16263
subst 16218 16219 16188 16242 16264
spec 5648 16123 16032
subst 16186 16215 16188 16265 16266
subst 16186 16188 16130 16213 16267
refl 16183
law 16269
subst 16185 16177 16130 16268 16270
+ 1 16180
= 16181 16272
refl 16178
law 16274
subst 16273 16176 16123 16261 16275
subst 16182 16183 16131 16271 16276
* 16125 1
+ 55 5646
= 16278 16279
spec 5649 304 5650
spec 16280 16123 16281
subst 16128 16178 16131 16277 16282
subst 16128 16131 15665 16175 16283
* 193 1
s 16285
* 16122 16286
* 16125 15655
= 16288 16278
= 15655 1
+ 15853 51
+ 15857 51
= 16292 1
+ 51 15649
+ 1 16294
spec 13881 15649 13883
+ 15649 51
+ 1 16297
+ 412 51
+ 5 16299
= 16300 8
= 15720 16057
spec 15 15649 1973
spec 16302 51 16303
refl 16298
law 16305
subst 16301 16297 16294 16304 16306
spec 15893 51 15894
subst 16293 16298 16295 16307 16308
subst 16293 16295 16123 16296 16309
s 15853
= 1 16292
+ 15853 0
s 16313
+ 15857 0
s 16315
= 16316 193
add0 15853
law 16318
refl 16314
law 16320
subst 16317 16313 15853 16319 16321
addS 15853 0
law 16323
subst 16293 16314 16311 16322 16324
refl 16291
law 16326
subst 16312 16291 16311 16325 16327
= 15655 193
= 15654 1
* 304 1
* 5645 5
= 16332 1
+ 55 15649
+ 233 412
= 16335 16057
refl 16334
law 16337
subst 16336 55 1 2278 16338
spec 5648 1 16032
subst 16333 16334 15853 16339 16340
= 15654 64
refl 16285
law 16343
subst 16342 193 304 4722 16344
subst 16330 16331 15853 16341 16345
refl 16286
law 16347
subst 16329 16285 15853 16346 16348
subst 16290 16311 16291 16328 16349
subst 16290 16291 16123 16310 16350
refl 16287
law 16352
subst 16289 16286 16123 16351 16353
* 1 15655
= 15656 16355
s 193
= 9348 1
+ 304 51
+ 5645 51
= 16360 1
+ 51 4693
+ 51 4696
= 16363 304
refl 16362
law 16365
subst 16364 4693 304 4695 16366
spec 14387 51 14964
subst 16361 16362 16122 16367 16368
s 304
= 1 16360
+ 304 0
s 16372
+ 5645 0
s 16374
= 16375 193
add0 304
law 16377
refl 16373
law 16379
subst 16376 16372 304 16378 16380
addS 304 0
law 16382
subst 16361 16373 16370 16381 16383
refl 16359
law 16385
subst 16371 16359 16370 16384 16386
= 9348 193
refl 16357
law 16389
subst 16388 193 304 4722 16390
subst 16358 16370 16359 16387 16391
subst 16358 16359 16122 16369 16392
* 16357 16286
refl 16394
law 16395
subst 16356 16357 16122 16393 16396
subst 15657 16287 16124 16354 16397
subst 15657 16124 15665 16284 16398
subst 15657 15665 15668 16121 16399
subst 15652 193 5 15653 16400
mp 15645 15646 16401
intro 16402
mp 15642 1973 16403
intro 16404
gen 16405
mp 196 15635 16406
intro 16407
dne 16408
intro 16409
gen 16410
mp 420 15633 16411
intro 16412
spec 198 1 1973
imp 317 4807
spec 189 0 1973
spec 16415 1 16416
mp 317 16417 1973
mp 4806 16418 4815
intro 16419
mp 192 16414 16420
intro 16421
gen 16422
mp 411 16413 16423
intro 16424
imp 398 89
all 16426
= 11066 17
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
imp 688 16432
imp 16433 89
imp 16434 89
all 16435
imp 16436 89
* 193 5
spec 388 16438 1973
spec 16437 17 16439
imp 696 89
all 16441
imp 16442 89
spec 16441 1 1973
imp 11073 696
* 453 1
+ 16446 5
= 16447 584
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
imp 8837 16452
imp 16453 89
imp 16454 8846
all 16455
= 391 591
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
imp 257 16461
imp 16462 89
= 591 259
imp 16464 89
all 16465
imp 16466 89
imp 16467 89
imp 257 16468
imp 16469 89
imp 16463 16470
all 16471
all 16472
spec 402 112 1973
spec 16473 17 16474
spec 16456 5 16475
spec 16445 1 16476
mp 398 16477 1973
mp 266 16444 16478
intro 16479
mp 16443 1973 16480
intro 16481
gen 16482
mp 16427 16440 16483
intro 16484
dne 16485
gen 16486
gen 16487
gen 16488
mp 409 16425 16489
intro 16490
mp 397 1973 11212
intro 16492
dne 16493
mp 257 1973 16494
mp 395 1973 1973
intro 16496
intro 16497
mp 397 1973 16498
intro 16499
dne 16500
spec 536 1 1973
= 1 11225
subst 16503 391 127 1973 11235
subst 5179 391 259 11236 16504
mp 260 16502 16505
intro 16506
mp 538 1973 16507
intro 16508
gen 16509
mp 394 16501 16510
intro 16511
dne 16512
mp 263 16495 16513
intro 16514
intro 16515
gen 16516
gen 16517
gen 16518
gen 16519
mp 403 16491 16520
intro 16521
= 377 168
imp 16523 89
all 16524
imp 16525 89
imp 16526 89
imp 375 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
imp 387 16532
all 16533
+ 15636 5
= 16535 0
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
imp 4495 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
ind 387
+ 58 0
= 16547 0
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
imp 308 16552
imp 16553 89
spec 16543 0 1973
mp 308 1973 14908
* 193 0
+ 16557 0
= 16558 0
spec 16549 0 1973
* 6 0
+ 16561 0
= 16562 1
mul0 193
law 16564
add0 16557
law 16566
subst 16563 16557 0 16565 16567
mp 16559 16560 16568
intro 16569
mp 16551 16556 16570
intro 16571
mp 16554 16555 16572
intro 16573
mp 16545 16546 16574
+ 643 5
= 16576 371
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
imp 14019 16581
imp 16582 89
imp 16583 89
all 16584
imp 16585 89
mp 381 1973 1973
intro 16587
intro 16588
mp 383 1973 16589
intro 16590
dne 16591
+ 11270 5
= 16593 633
imp 16594 89
all 16595
imp 16596 89
imp 16597 89
imp 14106 16598
imp 16599 89
imp 16600 89
all 16601
imp 16602 89
= 6 371
imp 16604 89
= 9051 633
imp 16606 89
all 16607
imp 16608 89
+ 643 168
= 16610 371
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
imp 16609 16615
imp 16616 89
spec 16601 6 1973
imp 14941 89
= 9056 5
imp 16620 89
all 16621
imp 16622 89
imp 16619 16623
imp 4525 16624
spec 210 6 1973
spec 16625 371 16626
mp 10396 16627 1973
mp 16605 16628 1973
mp 16609 1973 16629
+ 376 6
= 16631 168
spec 16612 1 1973
+ 640 168
= 16634 1
s 377
s 11257
= 16637 193
refl 16636
law 16639
subst 16638 377 17 1973 16640
addS 376 5
law 16642
subst 16635 16636 168 16641 16643
mp 16632 16633 16644
intro 16645
mp 16614 16630 16646
intro 16647
mp 16617 16618 16648
intro 16649
mp 16603 1973 16650
intro 16651
+ 643 0
= 16653 371
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
imp 11996 16658
imp 16659 89
spec 16601 0 1973
spec 308 112 1973
mp 11996 1973 16662
* 371 193
+ 16664 0
= 16665 168
spec 16655 193 1973
+ 11695 0
= 16668 1
+ 376 371
= 11537 1
+ 64 1
+ 64 168
= 16672 16673
= 1 633
= 1 168
refl 6
law 16677
subst 16676 6 371 1973 16678
refl 371
law 16680
subst 16675 371 6 16679 16681
+ 58 6
refl 16683
law 16684
subst 16674 6 371 16682 16685
subst 16671 16631 168 16644 16686
mulS 371 1
law 16688
add0 16664
law 16690
subst 16669 16664 16670 16689 16691
subst 16669 16670 168 16687 16692
mp 16666 16667 16693
intro 16694
mp 16657 16663 16695
intro 16696
mp 16660 16661 16697
intro 16698
mp 16603 1973 16699
intro 16700
mp 16605 16652 16701
intro 16702
dne 16703
mp 16603 1973 16704
intro 16705
gen 16706
mp 380 16592 16707
intro 16708
dne 16709
intro 16710
mp 383 1973 11428
intro 16712
dne 16713
mp 375 16711 16714
mp 16586 1973 16715
intro 16716
gen 16717
mp 386 1973 16718
intro 16719
dne 16720
intro 16721
gen 16722
mp 16534 16575 16723
gen 16724
mp 389 16522 16725
intro 16726
= 8 371
imp 16728 89
all 16729
imp 16730 89
imp 16731 356
imp 317 16732
all 16733
imp 16734 360
imp 16735 89
imp 16736 89
imp 317 16737
imp 16738 89
imp 16739 89
all 16740
imp 16741 89
imp 368 16742
all 16743
imp 216 89
all 16745
imp 16746 89
imp 16747 356
imp 317 16748
all 16749
imp 16750 200
imp 16751 89
imp 16752 89
imp 317 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
ind 368
= 59 168
imp 16760 89
all 16761
imp 16762 89
imp 16747 16763
imp 317 16764
all 16765
imp 102 89
imp 16766 16767
imp 16768 89
imp 16769 89
imp 308 16770
imp 16771 89
spec 16756 193 1973
= 304 0
imp 16774 89
all 16775
imp 16776 89
spec 181 0 1973
imp 108 317
imp 313 16779
all 16780
spec 125 51 1973
spec 16781 1 16782
spec 16780 0 16783
mp 317 16784 1973
mp 16747 16785 1973
mp 16777 16778 16786
intro 16787
dne 16788
intro 16789
intro 16790
gen 16791
mp 16766 1973 16792
mp 102 16793 11048
intro 16794
mp 16769 16556 16795
intro 16796
mp 16772 16773 16797
intro 16798
mp 16758 16759 16799
= 8 633
imp 16801 89
all 16802
imp 16803 89
imp 16804 356
imp 317 16805
all 16806
imp 707 89
imp 16807 16808
imp 16809 89
imp 16810 89
imp 317 16811
imp 16812 89
imp 16813 89
all 16814
imp 16815 89
* 5 168
= 304 16817
imp 16818 89
all 16819
imp 16820 89
* 17 371
= 59 16822
imp 16823 89
all 16824
imp 16825 89
imp 16731 16826
imp 317 16827
all 16828
= 113 16817
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
imp 16829 16834
imp 16835 89
imp 16836 89
imp 16821 16837
imp 16838 89
spec 16814 16099 1973
= 304 168
imp 16841 89
all 16842
imp 16843 89
spec 324 1 1973
spec 323 6 16845
mp 317 16846 1973
spec 308 5 1973
mp 16844 16847 16848
mp 16821 1973 16849
imp 16676 89
= 70 112
imp 16852 89
all 16853
imp 16854 89
= 70 148
imp 16856 89
all 16857
imp 16858 89
imp 16855 16859
spec 337 1 1973
spec 336 5 16861
spec 16860 168 16862
imp 436 488
imp 317 16864
spec 16865 1 1973
mp 317 16866 1973
spec 339 17 14224
spec 209 168 11790
mp 16731 16869 1973
mp 16851 16870 1973
mp 375 16868 16871
mp 352 16867 16872
mp 356 16863 16873
mp 16826 1973 16874
intro 16875
= 64 16817
spec 16824 5 1973
= 1364 16822
subst 2176 1 168 1973 2226
* 1 371
= 376 16881
spec 66 168 1973
spec 16882 5 16883
subst 16879 168 1 16880 16884
mp 16877 16878 16885
intro 16886
mp 16826 1973 16887
intro 16888
mp 16851 16876 16889
intro 16890
dne 16891
intro 16892
intro 16893
gen 16894
mp 16829 1973 16895
= 8 16817
imp 16897 89
all 16898
imp 16899 89
spec 10185 1 10186
spec 11941 16099 16901
mp 121 16902 1973
spec 347 1 1973
spec 346 6 16904
mp 16844 16905 16848
mp 16900 16903 16906
mp 16833 16896 16907
intro 16908
mp 16836 16850 16909
intro 16910
mp 16839 16840 16911
intro 16912
intro 16913
mp 121 1973 1973
intro 16915
intro 16916
mp 361 1973 16917
intro 16918
dne 16919
mp 121 16914 16920
intro 16921
mp 359 1973 1973
intro 16923
intro 16924
mp 361 1973 16925
intro 16926
dne 16927
mp 359 16922 16928
intro 16929
mp 362 1973 1973
intro 16931
intro 16932
mp 364 1973 16933
intro 16934
dne 16935
mp 362 16930 16936
intro 16937
mp 364 1973 10353
intro 16939
dne 16940
mp 317 16938 16941
intro 16942
mp 365 16943 1973
mp 16816 1973 16944
intro 16945
gen 16946
mp 367 1973 16947
intro 16948
dne 16949
intro 16950
gen 16951
mp 16744 16800 16952
gen 16953
mp 370 16727 16954
intro 16955
+ 12476 1
= 16957 69
imp 16958 89
all 16959
imp 16960 89
= 25 12476
imp 16962 89
all 16963
imp 16964 89
= 113 13270
imp 16966 89
all 16967
imp 16968 89
+ 13270 1
= 16970 5
imp 16971 89
all 16972
imp 16973 89
imp 16974 121
imp 16969 16975
spec 11942 12473 11943
spec 16976 59 16977
= 5 12473
spec 11797 12473 11798
= 1 12476
refl 12473
law 16982
subst 16981 12473 5 7205 16983
mp 16979 16980 16984
mp 16965 16978 16985
= 16970 148
imp 16987 89
all 16988
imp 16989 89
imp 317 16990
imp 14041 16991
= 147 4726
imp 16993 89
all 16994
imp 16995 89
imp 108 16996
imp 11988 16997
all 16998
= 4741 148
imp 17000 89
all 17001
imp 17002 89
imp 108 17003
imp 3415 17004
all 17005
all 17006
spec 157 5 1973
spec 17007 5 17008
spec 16999 51 17009
spec 16992 1 17010
mp 10388 17011 10390
mp 317 17012 1973
mp 16961 16986 17013
intro 17014
gen 17015
gen 17016
mp 348 16956 17017
intro 17018
+ 7492 1
= 17020 4696
imp 17021 89
all 17022
imp 17023 89
= 7543 18
imp 17025 89
all 17026
imp 17027 89
imp 17028 1314
all 17029
spec 166 5 1973
spec 17030 1 17031
spec 164 51 17032
= 169 4696
imp 17034 89
all 17035
imp 17036 89
= 17020 168
imp 17038 89
all 17039
imp 17040 89
+ 5656 1
= 17042 371
imp 17043 89
all 17044
imp 17045 89
= 17042 5
imp 17047 89
all 17048
imp 17049 89
imp 4525 17050
imp 17046 17051
+ 5661 1
= 17053 17
imp 17054 89
all 17055
imp 17056 89
= 17053 5
imp 17058 89
all 17059
imp 17060 89
imp 108 17061
imp 17057 17062
all 17063
spec 125 4696 1973
spec 17064 6 17065
spec 17052 4693 17066
= 4696 6
imp 14944 17050
spec 110 4696 1973
spec 17069 6 17070
subst 16676 6 5645 14957 16678
subst 14944 5645 6 17072 14942
mp 17068 17071 17073
mp 17041 17067 17074
= 7 4696
imp 17076 89
all 17077
imp 17078 89
= 737 168
imp 17080 89
all 17081
imp 17082 89
imp 186 4525
imp 17083 17084
spec 8300 193 8301
spec 17085 4693 17086
mp 173 17087 1973
= 193 4693
spec 4688 4693 4689
subst 4697 4693 304 4695 4713
subst 4687 304 4693 17091 4722
mp 17089 17090 17092
mp 17079 17088 17093
mp 17037 17075 17094
mp 17024 17033 17095
intro 17096
gen 17097
gen 17098
mp 341 17019 17099
intro 17100
= 1413 421
imp 17102 89
all 17103
imp 17104 89
* 112 64
= 17106 69
spec 17103 64 1973
* 127 5117
= 17109 1
* 326 5
* 4726 17
= 17112 1364
refl 17111
law 17114
subst 17113 326 17 1973 17115
= 1 17112
spec 7415 5 7416
subst 17117 17111 17106 17118 17115
subst 17110 17111 69 17116 17119
mp 17107 17108 17120
intro 17121
mp 17105 1973 17122
intro 17123
gen 17124
mp 329 1973 17125
intro 17126
dne 17127
intro 17128
gen 17129
gen 17130
gen 17131
mp 338 17101 17132
intro 17133
+ 14507 1
= 17135 69
imp 17136 89
all 17137
imp 17138 89
= 304 14507
imp 17140 89
all 17141
imp 17142 89
= 17135 5
imp 17144 89
all 17145
imp 17146 89
imp 17147 317
imp 17143 17148
spec 16781 14507 16782
spec 17149 59 17150
= 51 14507
= 51 1
imp 17153 317
spec 110 51 1973
spec 17154 14507 17155
= 1 14507
refl 14507
law 17158
subst 17157 14507 51 14522 17159
mp 17152 17156 17160
mp 17143 17151 17161
= 17135 148
imp 17163 89
all 17164
imp 17165 89
imp 317 17166
imp 565 17167
= 12007 4726
imp 17169 89
all 17170
imp 17171 89
imp 108 17172
imp 432 17173
all 17174
spec 12022 5 12023
spec 17175 51 17176
spec 17168 1 17177
mp 313 17178 1973
mp 317 17179 1973
mp 17139 17162 17180
intro 17181
intro 17182
gen 17183
gen 17184
mp 325 17134 17185
intro 17186
imp 97 308
spec 175 0 1973
spec 17188 1 17189
mp 97 17190 4533
gen 17191
mp 309 17187 17192
intro 17193
= 51 240
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
imp 238 17199
imp 17200 89
= 51 259
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
imp 257 17206
imp 17207 89
s 6540
+ 17209 1
= 17210 273
imp 17211 89
all 17212
imp 17213 89
+ 278 6540
= 51 17215
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
imp 17214 17220
imp 17221 89
imp 17208 17222
imp 251 17223
all 17224
all 17225
imp 17201 89
imp 17226 17227
imp 17228 89
imp 17229 89
imp 17201 17230
imp 17231 89
imp 17232 89
all 17233
imp 17234 89
spec 300 51 1973
s 14507
= 232 17237
imp 17238 89
all 17239
imp 17240 89
* 1 17237
+ 17242 51
= 51 17243
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
imp 17241 17248
imp 17249 89
* 168 51
s 17251
= 7 17252
imp 17253 89
all 17254
imp 17255 89
* 1 17252
+ 17257 5
= 51 17258
imp 17259 89
all 17260
imp 17261 89
imp 17262 89
imp 17256 17263
imp 17264 89
+ 5490 1
* 271 51
s 17267
= 17266 17268
imp 17269 89
all 17270
imp 17271 89
* 1 17268
+ 17273 5470
= 51 17274
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
imp 17272 17279
imp 17280 89
imp 17265 17281
imp 251 17282
all 17283
all 17284
imp 17250 89
imp 17285 17286
imp 17287 89
imp 17288 89
imp 17250 17289
imp 17290 89
spec 17233 51 1973
+ 231 0
= 17293 17237
spec 17239 0 1973
= 17293 1
+ 51 51
= 1 17237
= 17237 1
= 1 17297
= 17297 1
+ 51 0
s 17302
= 17303 193
add0 51
law 17305
refl 17303
law 17307
subst 17304 17302 51 17306 17308
addS 51 0
law 17310
subst 17301 17303 231 17309 17311
refl 17297
law 17313
subst 17300 17297 231 17312 17314
= 17237 193
refl 17237
law 17317
subst 17316 14507 51 14522 17318
subst 17299 231 17297 17315 17319
subst 17298 17237 17297 17320 17318
+ 17297 0
add0 17297
law 17323
= 17293 4699
refl 17293
law 17326
subst 17325 231 17297 17315 17327
subst 17296 17322 17297 17324 17328
subst 17296 17297 17237 17321 17329
mp 17294 17295 17330
intro 17331
mp 17241 1973 17332
* 0 17237
+ 17334 51
= 51 17335
spec 17245 0 1973
= 1 17335
= 17335 1
+ 0 51
spec 3 51 1973
= 17335 4693
= 17334 1
* 0 17297
spec 49 17297 1973
= 17334 48
refl 17334
law 17347
subst 17346 17237 17297 17320 17348
subst 17343 17344 0 17345 17349
refl 17335
law 17351
subst 17342 17334 0 17350 17352
subst 17339 17340 51 17341 17353
subst 17338 17335 51 17354 17352
mp 17336 17337 17355
intro 17356
mp 17247 17333 17357
intro 17358
mp 17250 1973 17359
mp 17285 1973 10452
mp 17250 17361 17359
intro 17362
mp 17288 17360 17363
intro 17364
mp 17291 17292 17365
intro 17366
mp 17235 17236 17367
intro 17368
gen 17369
mp 303 17194 17370
intro 17371
imp 117 89
= 221 220
= 220 6509
= 17 112
imp 17375 17376
imp 14913 17377
= 6509 221
imp 17379 1699
imp 1314 17380
all 17381
spec 226 5 1973
spec 17382 17 17383
spec 17378 1 17384
imp 16808 436
spec 206 17 1973
spec 17386 5 17387
mp 17373 17388 1973
mp 447 17385 17389
* 112 6
= 1 17391
refl 220
law 17393
subst 17392 220 221 1973 17394
mp 17374 17390 17395
subst 1509 5 17 17396 3789
mp 37 1973 17397
intro 17398
= 6509 220
imp 17400 2850
imp 132 17401
* 127 193
= 17403 221
= 127 5
imp 17404 17405
imp 3663 17406
all 17407
spec 226 17 1973
spec 17408 5 17409
spec 17402 1 17410
mp 117 17411 1973
mp 222 17412 1973
mp 37 1973 17413
intro 17414
mp 17373 17399 17415
intro 17416
dne 17417
intro 17418
gen 17419
gen 17420
gen 17421
mp 230 17372 17422
intro 17423
= 16099 0
= 127 128
= 1 5666
refl 5664
law 17428
subst 17427 5664 112 5670 17429
subst 17426 0 1 4815 17430
subst 3395 113 17 1973 17431
intro 17432
= 16672 0
= 13107 0
imp 17435 191
spec 218 64 1973
spec 17436 1 17437
+ 5117 5
= 17439 1
= 1 16817
mulS 1 5
law 17442
refl 16099
law 17444
subst 17441 16099 16672 17443 17445
subst 17440 16099 0 1973 17446
mp 17434 17438 17447
mp 191 17433 17448
intro 17449
+ 17391 16099
+ 17391 0
= 17451 17452
+ 1 16817
= 17454 4699
= 16817 0
imp 17455 17456
+ 1 16822
= 17458 13
= 16822 5
imp 17459 17460
all 17461
spec 46 16099 1973
spec 17462 0 17463
spec 17457 17391 17464
* 127 168
+ 17466 16817
= 17467 1
* 113 6
* 7542 168
= 17470 1
* 17 6
* 112 168
= 17473 1
+ 17466 0
= 1 17475
add0 17391
law 17477
refl 17452
law 17479
subst 17476 17452 17391 17478 17480
= 1 17466
refl 17391
law 17483
subst 17482 17391 17472 1973 17484
subst 17474 17391 17452 17481 17485
* 1 168
= 17470 17487
refl 17469
law 17489
subst 17488 113 17 1973 17490
subst 17471 17472 17452 17486 17491
+ 5470 112
+ 64 17493
+ 1 17494
= 1 17470
* 7493 5645
+ 5 127
* 17498 7465
= 17499 1
+ 1 64
+ 17501 17493
+ 15187 1
+ 5 13107
= 17503 17504
spec 22 64 12422
spec 17505 17493 17506
* 1 5645
* 112 5645
+ 17508 17509
* 5 7465
* 127 7465
+ 17511 17512
= 17513 1
+ 17501 17509
+ 15187 17512
= 17516 17503
= 17512 1
+ 112 5470
spec 5658 5470 5659
+ 13270 148
* 127 51
+ 17522 146
= 17523 1
+ 112 148
+ 127 146
= 17526 128
refl 17525
law 17528
subst 17527 148 5470 5484 17529
= 17523 5635
spec 53 112 1973
refl 17521
law 17533
subst 17531 13270 112 17532 17534
subst 17524 17525 17519 17530 17535
* 127 304
+ 17522 1413
= 17537 17538
spec 15254 51 15255
spec 17539 5 17540
subst 17518 17521 17519 17536 17541
subst 17518 17519 17493 17520 17542
refl 17515
law 17544
subst 17517 17509 17493 17543 17545
+ 1 17512
= 17513 17547
= 17511 1
+ 52 64
+ 12473 5117
+ 1 5117
= 17551 17552
refl 17550
law 17554
subst 17553 52 1 12534 17555
spec 12541 5 12542
subst 17549 17550 17501 17556 17557
refl 17510
law 17559
subst 17548 17508 17501 17558 17560
subst 17514 17515 17502 17546 17561
* 17498 1
+ 59 1413
= 17563 17564
spec 79 112 12552
spec 17565 5645 17566
subst 17500 17510 17502 17562 17567
subst 17500 17502 17495 17507 17568
* 7493 6
* 17498 168
= 17571 17563
refl 17570
law 17573
subst 17572 6 5645 14957 17574
spec 5658 1 5659
subst 17488 113 7493 17576 17490
subst 17471 17570 17497 17575 17577
subst 17471 17497 17495 17569 17578
subst 17496 17469 17495 17579 17490
+ 17493 17501
+ 5475 127
+ 17582 15187
= 17583 1
+ 64 112
+ 1 17585
+ 5470 17586
+ 5117 127
+ 5 17588
+ 5475 17589
= 17590 1
+ 5470 17585
+ 1 17592
+ 5475 17588
+ 5 17594
= 17595 8
+ 5475 13107
+ 5117 5476
= 17597 17598
spec 15360 64 15361
spec 17599 112 17600
refl 17593
law 17602
subst 17596 17592 17494 17601 17603
spec 15360 1 15361
spec 14375 17585 17605
subst 17591 17593 17495 17604 17606
+ 112 17501
+ 5470 17608
+ 127 15187
+ 5475 17610
= 17611 5476
= 17610 1
+ 112 64
+ 1 17614
+ 127 5117
+ 5 17616
= 17617 8
spec 5658 64 5659
refl 17615
law 17620
subst 17618 17614 17585 17619 17621
spec 7526 64 12877
subst 17613 17615 17586 17622 17623
refl 17609
law 17625
subst 17612 17608 17586 17624 17626
+ 17582 1
+ 5475 128
= 17628 17629
+ 869 5
+ 17631 1
= 17632 15356
all 17633
spec 23 5470 1973
spec 17634 112 17635
spec 17630 17501 17636
subst 17584 17609 17587 17627 17637
subst 17584 17587 17495 17607 17638
+ 17493 16099
+ 17582 16817
= 17641 17628
= 16817 1
= 16817 59
subst 17644 6 5645 14957 17445
subst 17643 17508 17501 17558 17645
refl 17640
law 17647
subst 17642 16099 17501 17646 17648
= 17467 17454
= 17466 1
= 17466 1413
subst 17652 6 5645 14957 17484
subst 17651 17509 17493 17543 17653
refl 17451
law 17655
subst 17650 17391 17493 17654 17656
subst 17468 17640 17581 17649 17657
subst 17468 17581 17495 17639 17658
subst 17468 17495 17469 17580 17659
subst 17468 17469 17452 17492 17660
mp 17453 17465 17661
mp 17425 17450 17662
mp 2850 1973 17663
intro 17664
gen 17665
mp 116 1973 17666
intro 17667
dne 17668
intro 17669
intro 17670
gen 17671
gen 17672
gen 17673
mp 227 17424 17674
intro 17675
+ 5 193
= 17677 0
= 193 0
imp 17678 17679
imp 217 17680
all 17681
= 4699 0
imp 17683 1562
ind 217
mp 17684 17685 4171
= 9 0
nz 8
law 17688
s 18
= 17690 1
+ 17 6
= 1 17692
addS 5 1
law 17694
refl 17677
law 17696
subst 17693 17677 9 17695 17697
subst 17691 17677 0 1973 17698
mp 17687 17689 17699
intro 17700
dne 17701
intro 17702
intro 17703
gen 17704
mp 17682 17686 17705
gen 17706
mp 219 17676 17707
intro 17708
spec 8300 1 8301
spec 4527 5 17710
spec 9335 1 9336
mp 108 17712 1973
mp 187 17713 1973
mp 186 17711 17714
mp 204 17715 1973
mp 10433 10434 17716
intro 17717
dne 17718
intro 17719
intro 17720
gen 17721
gen 17722
mp 215 17709 17723
intro 17724
mp 192 16414 1973
spec 1442 1 1973
+ 633 5
= 17728 1
= 1 133
refl 135
law 17731
subst 17730 135 17 1973 17732
subst 1749 17 135 17733 7982
= 17728 128
+ 51 7493
+ 112 193
+ 127 6
= 1 17738
= 17738 1
+ 127 5645
= 17741 1
+ 51 7542
= 17743 304
refl 7522
law 17745
subst 17744 113 7493 17576 17746
+ 127 304
+ 51 128
= 17748 17749
spec 12869 51 12870
spec 17750 1 17751
subst 17742 7522 17736 17747 17752
= 17738 128
refl 17737
law 17755
subst 17754 193 304 4722 17756
subst 17740 7521 17736 17753 17757
subst 17739 17737 17736 17758 17756
+ 5621 1
+ 5623 5
= 17761 1
+ 5623 1
= 17763 17749
spec 14388 112 14389
spec 17764 1 17765
subst 17762 7522 17736 17747 17766
= 17728 13
refl 737
law 17769
subst 17768 371 5621 5680 17770
subst 17729 17760 17736 17767 17771
subst 17729 17736 17737 17759 17772
subst 17735 193 5 15653 17773
subst 17729 135 17 17734 17774
mp 4518 17727 17775
intro 17776
mp 1444 1973 17777
intro 17778
gen 17779
mp 196 17726 17780
intro 17781
dne 17782
mp 4521 1973 17783
intro 17784
= 112 113
subst 17786 0 1 4815 7243
subst 8583 25 5 1973 17787
mp 37 1973 17788
intro 17789
dne 17790
mp 4521 1973 17791
intro 17792
mp 192 17785 17793
intro 17794
dne 17795
mp 4521 1973 17796
intro 17797
gen 17798
mp 107 1973 17799
intro 17800
dne 17801
intro 17802
intro 17803
gen 17804
gen 17805
mp 211 17725 17806
intro 17807
imp 186 89
= 8 168
imp 17810 89
all 17811
imp 17812 89
imp 17809 17813
all 17814
imp 206 17815
all 17816
imp 97 89
imp 17818 16747
all 17819
ind 206
mp 97 1973 4533
intro 17822
dne 17823
intro 17824
gen 17825
mp 17820 17821 17826
= 25 371
imp 17828 89
all 17829
imp 17830 89
spec 175 1 1973
spec 174 17 17832
spec 17386 1 1973
= 634 6
imp 17835 89
all 17836
imp 17837 89
imp 707 17838
spec 175 17 1973
spec 17839 1 17840
mp 121 17841 1973
subst 8297 193 5 15653 17842
mp 4521 1973 17843
intro 17844
mp 360 17834 17845
mp 352 17833 17846
subst 16804 193 5 15653 17847
mp 17831 1973 17848
intro 17849
gen 17850
mp 196 17726 17851
intro 17852
dne 17853
mp 17813 1973 17854
intro 17855
spec 97 6 1973
subst 16731 0 1 4815 17857
mp 17813 1973 17858
intro 17859
mp 192 17856 17860
intro 17861
dne 17862
intro 17863
gen 17864
intro 17865
gen 17866
mp 17817 17827 17867
mp 207 17808 17868
intro 17869
imp 17679 89
= 6 193
imp 17872 89
all 17873
imp 17874 89
imp 17871 17875
imp 198 17876
all 17877
= 0 193
imp 17879 89
all 17880
imp 17881 89
imp 1571 17882
ind 198
dne 3957
intro 17885
mp 17883 17884 17886
= 193 193
spec 17873 1 1973
refl 193
law 17890
mp 17888 17889 17891
intro 17892
intro 17893
intro 17894
gen 17895
mp 17878 17887 17896
mp 199 17870 17897
intro 17898
mp 186 17711 1973
spec 110 1 1973
spec 109 5 17901
subst 1509 5 1 1973 3789
mp 2176 17902 17903
mp 204 17900 17904
mp 10433 10434 17905
intro 17906
intro 17907
gen 17908
gen 17909
mp 190 17899 17910
intro 17911
nz 1
law 17913
= 17677 4701
+ 1 6
= 17916 4699
= 6 0
imp 17917 17918
+ 1 168
= 17920 13
= 168 5
imp 17921 17922
all 17923
spec 46 193 1973
spec 17924 0 17925
spec 17919 5 17926
= 17692 1
= 1 7237
refl 4701
law 17930
subst 17929 4701 5 14947 17931
subst 14926 5 4701 17932 1973
+ 17 5645
= 17934 1
+ 17 304
= 17936 14935
spec 12713 51 12714
spec 17937 1 17938
subst 17935 13880 14923 14933 17939
= 17692 25
subst 17941 193 304 4722 17697
subst 17928 13879 14923 17940 17942
subst 17928 14923 7 14962 17943
subst 17928 7 4701 17933 17944
mp 17915 17927 17945
mp 17679 17914 17946
mp 89 1973 17947
intro 17948
gen 17949
mp 179 1973 17950
intro 17951
dne 17952
intro 17953
gen 17954
mp 182 17912 17955
intro 17956
spec 17081 1 1973
+ 371 5
= 17959 193
= 1 135
refl 25
law 17962
subst 17961 25 5 1973 17963
subst 1509 5 25 17964 3789
= 17959 1
+ 51 42
s 25
s 135
= 1 17969
= 17969 1
+ 42 51
+ 5 112
+ 17973 51
= 17974 1
+ 1 7465
spec 13881 17 13883
+ 1 7492
+ 5 5656
= 17979 8
refl 17978
law 17981
subst 17980 7492 7465 7496 17982
+ 17973 1
= 17984 12711
spec 22 17 12422
spec 17985 51 17986
subst 17975 17978 17976 17983 17987
subst 17975 17976 17967 17977 17988
s 42
= 1 17974
+ 42 0
s 17992
+ 17973 0
s 17994
= 17995 193
add0 42
law 17997
refl 17993
law 17999
subst 17996 17992 42 17998 18000
addS 42 0
law 18002
subst 17975 17993 17990 18001 18003
refl 17972
law 18005
subst 17991 17972 17990 18004 18006
= 17969 193
spec 7494 1 7495
refl 17968
law 18010
subst 18008 25 42 18009 18011
subst 17971 17990 17972 18007 18012
subst 17971 17972 17967 17989 18013
subst 17970 17968 17967 18014 18011
+ 5621 5
= 18016 1
+ 51 135
= 18018 304
refl 14935
law 18020
subst 18019 25 42 18009 18021
= 17760 7522
spec 14388 17 14389
spec 18023 1 18024
subst 18017 14935 17967 18022 18025
= 17959 13
refl 169
law 18028
subst 18027 168 7465 7510 18029
subst 17966 14934 17967 18026 18030
subst 17966 17967 17968 18015 18031
subst 17960 25 5 17965 18032
mp 170 17958 18033
intro 18034
mp 17083 1973 18035
intro 18036
gen 18037
mp 107 1973 18038
intro 18039
dne 18040
intro 18041
gen 18042
gen 18043
mp 176 17957 18044
intro 18045
spec 130 1 1973
+ 113 5
= 18048 18
= 7543 113
= 7542 112
imp 18050 18051
= 9885 8
= 9884 5
imp 18053 18054
all 18055
spec 40 113 1973
spec 18056 17 18057
spec 18052 5 18058
+ 7542 17
= 18060 1
+ 1 17973
+ 133 5
= 1 18063
= 18063 1
+ 7460 5
= 18066 1
+ 5 7493
spec 32 112 12729
+ 17 7542
= 18070 25
refl 12711
law 18072
subst 18071 113 7493 17576 18073
+ 7460 1
+ 17 128
= 18075 18076
spec 12380 112 12381
spec 18077 1 18078
subst 18067 12711 18068 18074 18079
subst 18067 18068 18062 18069 18080
= 18063 13
spec 5658 5 5659
refl 159
law 18084
subst 18082 135 17973 18083 18085
subst 18065 17984 18062 18081 18086
subst 18064 159 18062 18087 18085
+ 7493 5
+ 17498 17
= 18090 1
+ 1 135
+ 5 133
= 18093 8
refl 18092
law 18095
subst 18094 135 17973 18083 18096
+ 17498 1
= 18098 7525
spec 22 112 12422
spec 18099 5 18100
subst 18091 18092 18062 18097 18101
= 18060 42
refl 18048
law 18104
subst 18103 113 7493 17576 18105
subst 18061 18089 18062 18102 18106
subst 18061 18062 159 18088 18107
subst 18061 159 18 1973 18108
mp 18049 18059 18109
mp 114 18047 18110
intro 18111
mp 132 1973 18112
intro 18113
gen 18114
mp 162 1973 18115
intro 18116
dne 18117
intro 18118
gen 18119
gen 18120
gen 18121
mp 167 18046 18122
intro 18123
= 5562 146
imp 18125 89
all 18126
imp 18127 89
= 5574 1110
imp 18129 89
all 18130
imp 18131 89
+ 5470 1413
+ 1110 18133
= 18134 146
spec 18130 18133 1973
+ 5475 64
+ 5421 18137
= 18138 1030
= 1 12268
refl 547
law 18141
subst 18140 547 127 1973 18142
subst 2046 127 547 18143 11228
* 12268 5
+ 5475 18145
+ 5421 18146
* 12268 1
= 18147 18148
= 1 7542
refl 113
law 18151
subst 18150 113 17 1973 18152
subst 1749 17 113 18153 7982
= 18147 1
+ 5470 869
+ 6529 18156
+ 64 18157
* 547 113
* 12268 7542
= 1 18160
= 18160 1
+ 5 267
* 18163 7493
+ 17 584
* 18165 17498
= 18166 1
+ 64 5470
+ 6529 869
+ 18168 18169
+ 5117 5475
+ 909 8780
+ 18171 18172
= 18173 1
+ 5470 18169
+ 64 18175
+ 5475 18172
+ 5117 18177
= 18178 13107
+ 5475 12350
+ 909 5476
= 18180 18181
spec 15360 6529 15361
spec 18182 869 18183
refl 18176
law 18185
subst 18179 18175 18157 18184 18186
+ 18171 1
= 18188 17598
spec 13217 5470 13218
spec 18189 18169 18190
subst 18174 18176 18158 18187 18191
* 5 7493
* 267 7493
+ 18193 18194
* 17 17498
* 584 17498
+ 18196 18197
= 18198 1
+ 18168 18194
+ 18171 18197
= 18201 18188
= 18197 1
+ 1268 1110
+ 4773 5421
= 18205 1
+ 6529 1110
+ 909 5421
= 18208 12350
spec 12938 112 12939
refl 18207
law 18211
subst 18209 1110 869 18210 18212
+ 1 5421
= 18205 18214
refl 18204
law 18216
subst 18215 1268 6529 12940 18217
subst 18206 18207 18169 18213 18218
* 584 8
+ 4773 1643
= 18220 18221
* 591 8
+ 5146 2407
= 18223 18224
all 18225
spec 74 267 1973
spec 18226 1 18227
spec 18222 112 18228
subst 18203 18204 18169 18219 18229
refl 18200
law 18231
subst 18202 18194 18169 18230 18232
+ 1 18197
= 18198 18234
= 18196 1
+ 59 5470
+ 69 5475
= 18238 5477
refl 18237
law 18240
subst 18239 59 64 14433 18241
spec 12490 1 12491
spec 72 112 18243
subst 18236 18237 18168 18242 18244
refl 18195
law 18246
subst 18235 18193 18168 18245 18247
subst 18199 18200 18170 18233 18248
* 18165 1
+ 70 1643
= 18250 18251
* 135 1
+ 326 59
= 18253 18254
all 18255
spec 80 5 1973
spec 18256 267 18257
spec 18252 7493 18258
subst 18167 18195 18170 18249 18259
subst 18167 18170 18158 18192 18260
* 18163 113
* 18165 7542
= 18263 18250
refl 18262
law 18265
subst 18264 113 7493 17576 18266
* 1 7542
= 18160 18268
spec 12582 5 12583
refl 18159
law 18271
subst 18269 547 18163 18270 18272
subst 18162 18262 18164 18267 18273
subst 18162 18164 18158 18261 18274
subst 18161 18159 18158 18275 18272
+ 6529 5470
+ 64 18277
+ 869 18278
+ 909 5475
+ 5117 18280
+ 8780 18281
= 18282 1
+ 869 18277
+ 64 18284
+ 8780 18280
+ 5117 18286
= 18287 13107
= 18286 1
+ 869 5470
+ 6529 18290
+ 8780 5475
+ 909 18292
= 18293 12350
+ 8780 1
+ 1 8780
= 18295 18296
spec 15 869 1973
spec 18297 5470 18298
refl 18291
law 18300
subst 18294 18290 18156 18299 18301
+ 8780 12350
+ 909 18295
= 18303 18304
+ 8807 8
+ 8807 1
+ 5 18307
= 18306 18308
all 18309
spec 34 869 1973
spec 18310 6529 18311
spec 18305 5470 18312
subst 18289 18291 18157 18302 18313
refl 18285
law 18315
subst 18288 18284 18157 18314 18316
+ 8780 13107
+ 5117 18295
= 18318 18319
spec 18310 64 18311
spec 18320 18277 18321
subst 18283 18285 18158 18317 18322
* 547 1
+ 5470 18324
+ 869 18325
+ 8780 18146
= 18327 18295
= 18146 1
+ 64 6529
+ 5470 18330
+ 5117 909
+ 5475 18332
= 18333 1
+ 5470 6529
+ 64 18335
+ 5475 909
+ 5117 18337
= 18338 13107
spec 5478 6529 5479
refl 18336
law 18341
subst 18339 18335 18277 18340 18342
spec 17599 6529 17600
subst 18334 18336 18278 18343 18344
= 18146 5476
= 18145 1
* 18163 1
* 18165 5
= 18349 1
+ 59 1268
+ 69 4773
= 18352 1
+ 64 1268
+ 5117 4773
= 18355 13107
refl 18354
law 18357
subst 18356 1268 6529 12940 18358
= 18352 12944
refl 18351
law 18361
subst 18360 59 64 14433 18362
subst 18353 18354 18330 18359 18363
spec 18252 1 18258
subst 18350 18351 18330 18364 18365
= 18145 64
refl 18324
law 18368
subst 18367 547 18163 18270 18369
subst 18347 18348 18330 18366 18370
refl 18325
law 18372
subst 18346 18324 18330 18371 18373
subst 18329 18331 18278 18345 18374
refl 18326
law 18376
subst 18328 18325 18278 18375 18377
+ 1 18146
= 18147 18379
+ 1110 18325
refl 18381
law 18382
subst 18380 1110 869 18210 18383
subst 18155 18326 18279 18378 18384
subst 18155 18279 18158 18323 18385
subst 18155 18158 18159 18276 18386
subst 18149 113 17 18154 18387
subst 18139 547 127 18144 18388
mp 18135 18136 18389
intro 18390
mp 18132 1973 18391
intro 18392
gen 18393
mp 116 1973 18394
intro 18395
dne 18396
mp 18128 1973 18397
intro 18398
gen 18399
mp 131 1973 18400
intro 18401
dne 18402
intro 18403
intro 18404
gen 18405
gen 18406
gen 18407
gen 18408
mp 158 18124 18409
intro 18410
+ 7457 1
= 18412 133
imp 18413 89
all 18414
imp 18415 89
+ 1113 1
= 18417 7457
imp 18418 89
all 18419
imp 18420 89
+ 7457 8
= 18422 133
spec 18419 8 1973
+ 1113 18
= 18425 7493
+ 12268 1
= 18425 18427
= 18425 1
+ 5 7517
+ 1 18430
+ 547 113
+ 12268 7542
= 1 18433
= 18433 1
+ 18163 7493
+ 18165 17498
= 18437 1
+ 1 7517
+ 5 18439
spec 32 7517 12729
+ 267 7493
+ 5 18442
+ 584 17498
+ 17 18444
= 18445 25
= 18444 1
+ 1 7457
+ 5 1113
= 18449 8
spec 12582 112 12583
refl 18448
law 18452
subst 18450 7457 7517 18451 18453
+ 591 8
+ 5 2361
= 18455 18456
all 18457
spec 34 267 1973
spec 18458 1 18459
spec 7484 112 18460
subst 18447 18448 18439 18454 18461
refl 18443
law 18463
subst 18446 18442 18439 18462 18464
+ 18165 1
+ 17 1592
= 18466 18467
spec 12380 267 12381
spec 18468 7493 18469
subst 18438 18443 18440 18465 18470
subst 18438 18440 18431 18441 18471
+ 18163 113
+ 18165 7542
= 18474 18466
refl 18473
law 18476
subst 18475 113 7493 17576 18477
+ 1 7542
= 18433 18479
refl 18432
law 18481
subst 18480 547 18163 18270 18482
subst 18435 18473 18436 18478 18483
subst 18435 18436 18431 18472 18484
subst 18434 18432 18431 18485 18482
+ 7517 13
+ 127 584
+ 18488 12431
= 18489 1
+ 1 18163
+ 112 18491
+ 5 18165
+ 127 18493
= 18494 1
+ 112 18163
+ 1 18496
+ 127 18165
+ 5 18498
= 18499 8
+ 127 25
= 18501 18076
spec 12869 5 12870
spec 18502 267 18503
refl 18497
law 18505
subst 18500 18496 18430 18504 18506
spec 7526 18163 12877
subst 18495 18497 18431 18507 18508
+ 267 13
+ 112 18510
+ 584 12431
+ 127 18512
= 18513 128
= 18512 1
+ 1 547
+ 5 12268
= 18517 8
refl 18516
law 18519
subst 18518 547 18163 18270 18520
spec 7484 5 18460
subst 18515 18516 18491 18521 18522
refl 18511
law 18524
subst 18514 18510 18491 18523 18525
+ 18488 1
+ 127 1592
= 18527 18528
+ 547 1
= 18530 12866
all 18531
spec 23 112 1973
spec 18532 267 18533
spec 18529 13 18534
subst 18490 18511 18492 18526 18535
subst 18490 18492 18431 18509 18536
+ 7517 8
+ 18488 18
= 18539 18527
refl 18538
law 18541
subst 18540 8 13 12671 18542
+ 1 18
= 18425 18544
refl 18422
law 18546
subst 18545 7457 7517 18451 18547
subst 18429 18538 18487 18543 18548
subst 18429 18487 18431 18537 18549
subst 18429 18431 18432 18486 18550
subst 18428 113 17 18154 18551
subst 18426 547 127 18144 18552
mp 18423 18424 18553
intro 18554
mp 18421 1973 18555
intro 18556
gen 18557
mp 116 1973 18558
intro 18559
dne 18560
mp 18416 1973 18561
intro 18562
gen 18563
mp 131 1973 18564
intro 18565
dne 18566
intro 18567
intro 18568
gen 18569
gen 18570
gen 18571
gen 18572
mp 145 18411 18573
intro 18574
= 7524 17
spec 3413 8 1973
+ 267 18
= 18578 1
= 18578 13
= 1 9884
subst 18581 7542 112 1973 10006
subst 1756 112 7542 18582 5182
+ 1 17498
+ 9884 5
= 1 18585
= 18585 1
+ 10189 5
= 18588 1
+ 5 5657
spec 32 127 12729
+ 17 547
= 18592 25
spec 7473 1 7474
refl 7525
law 18595
subst 18593 128 5657 18594 18596
+ 10189 1
+ 17 1329
= 18598 18599
spec 12380 127 12381
spec 18600 1 18601
subst 18589 7525 18590 18597 18602
subst 18589 18590 18584 18591 18603
= 18585 13
spec 7473 5 7474
refl 7543
law 18607
subst 18605 7542 17498 18606 18608
subst 18587 18098 18584 18604 18609
subst 18586 7543 18584 18610 18608
+ 127 13
+ 267 12431
= 18613 1
+ 5 9884
= 18615 8
refl 18479
law 18617
subst 18616 7542 17498 18606 18618
spec 7485 1 7486
spec 12868 5 18620
subst 18614 18479 18584 18619 18621
= 18578 1329
refl 7524
law 18624
subst 18623 8 13 12671 18625
subst 18579 18612 18584 18622 18626
subst 18579 18584 7543 18611 18627
subst 18580 7542 112 18583 18628
subst 18579 113 17 18154 18629
mp 18576 18577 18630
intro 18631
mp 3415 1973 18632
intro 18633
gen 18634
mp 116 1973 18635
intro 18636
dne 18637
mp 1314 1973 18638
intro 18639
gen 18640
mp 116 1973 18641
intro 18642
dne 18643
intro 18644
intro 18645
gen 18646
gen 18647
gen 18648
mp 126 18575 18649
intro 18650
= 4701 1
spec 106 0 1973
= 7237 1
subst 18654 5 1 1973 14947
mp 18652 18653 18655
intro 18656
intro 18657
gen 18658
gen 18659
mp 111 18651 18660
intro 18661
= 4693 193
spec 100 51 1973
= 1 6
subst 18665 193 304 4722 17891
subst 4698 304 193 18666 4695
mp 18663 18664 18667
intro 18668
gen 18669
mp 103 18662 18670
intro 18671
spec 95 1 1973
spec 3 1 1973
mp 3 18673 18674
intro 18675
gen 18676
mp 98 18672 18677
intro 18678
= 4699 1
spec 90 0 1973
mp 18680 18681 4705
intro 18682
gen 18683
mp 93 18679 18684
intro 18685
* 69 193
* 17 221
= 18687 18688
imp 84 18689
all 18690
* 59 0
* 1 0
* 5 18693
= 18692 18694
ind 84
* 69 0
= 18697 1
* 5 0
* 17 0
= 18700 70
= 1 18699
mul0 1
law 18703
refl 18693
law 18705
subst 18702 18693 0 18704 18706
refl 18699
law 18708
subst 18701 0 18693 18707 18709
= 1 18700
mul0 5
law 18712
subst 18711 18699 0 18713 18709
subst 4806 18699 18694 18710 18714
mul0 59
law 18716
subst 18698 0 18694 18715 18717
mp 18695 18696 18718
* 421 6
= 18720 1
+ 82 69
* 421 5
+ 18723 421
= 18724 1
+ 83 69
+ 15575 421
= 18727 1
+ 59 5
* 17 18729
+ 69 17
* 112 18731
= 18732 326
= 1 17472
mulS 5 1
law 18735
refl 221
law 18737
subst 18734 221 18729 18736 18738
refl 18730
law 18740
subst 18733 18729 221 18739 18741
= 1 18732
+ 69 1
* 112 18744
+ 15575 326
= 18745 18746
spec 13283 59 13284
spec 18747 5 18748
subst 18743 18730 18726 18749 18741
subst 18728 18730 18688 18742 18750
= 18724 14729
refl 18722
law 18753
subst 18752 82 83 1973 18754
subst 18725 18726 18688 18751 18755
mulS 69 1
law 18757
subst 18721 18722 18688 18756 18758
intro 18759
gen 18760
mp 18691 18719 18761
gen 18762
gen 18763
mp 87 18686 18764
intro 18765
+ 112 17
* 18767 5
= 18768 1
* 1 18
* 5 18767
= 18771 1
+ 1364 64
+ 5470 5117
= 18774 1
+ 70 64
+ 148 5117
+ 148 1
= 18777 18778
spec 66 1 1973
spec 65 5 18780
refl 18776
law 18782
subst 18779 64 59 18781 18783
= 18774 17552
spec 65 17 18780
refl 18773
law 18787
subst 18785 1364 70 18786 18788
subst 18775 18776 77 18784 18789
* 5 113
+ 5470 59
= 18791 18792
spec 73 17 12526
spec 18793 5 18794
subst 18772 18773 77 18790 18795
* 18767 1
* 1 18767
= 18797 18798
spec 66 18 1973
spec 18799 1 18800
subst 18769 18770 77 18796 18801
gen 18802
gen 18803
gen 18804
mp 81 18766 18805
intro 18806
* 17 17677
+ 69 220
= 18808 18809
imp 72 18810
all 18811
* 5 4699
+ 59 18699
= 18813 18814
ind 72
* 17 4701
= 18817 1
= 69 1
+ 59 0
+ 69 0
= 18821 18744
refl 18820
law 18823
subst 18822 0 18699 18714 18824
= 1 18821
add0 59
law 18827
subst 18826 18820 59 18828 18824
subst 18819 18820 18814 18825 18829
= 18817 70
refl 18813
law 18832
subst 18831 4699 1 4705 18833
subst 18818 59 18814 18830 18834
mp 18815 18816 18835
* 112 17692
= 18837 1
* 17 9
* 112 17690
= 18840 1
+ 68 17
* 112 18
+ 18843 112
= 18844 1
+ 71 17
+ 421 148
+ 18847 112
= 18848 1
+ 70 17
+ 69 18850
+ 148 112
+ 421 18852
+ 421 1
= 18853 18854
mulS 17 1
law 18856
subst 17392 220 18850 18857 17394
refl 18851
law 18859
subst 18855 18850 220 18858 18860
+ 18847 1
+ 421 18778
= 18862 18863
+ 6524 5
+ 18865 1
+ 6524 8
= 18866 18867
all 18868
spec 23 69 1973
spec 18869 70 18870
spec 18864 17 18871
subst 18849 18851 18809 18861 18872
= 18844 7493
refl 18842
law 18875
subst 18874 68 71 1973 18876
subst 18845 18846 18809 18873 18877
mulS 17 8
law 18879
subst 18841 18842 18809 18878 18880
= 18837 326
refl 18808
law 18883
subst 18882 17677 9 17695 18884
subst 18838 18839 18809 18881 18885
intro 18886
gen 18887
mp 18812 18836 18888
gen 18889
gen 18890
mp 75 18807 18891
intro 18892
= 221 16438
imp 65 18894
all 18895
= 18693 48
ind 65
= 18699 1
* 0 5
= 1 18900
spec 49 1 1973
refl 48
law 18903
subst 18901 48 0 18902 18904
subst 18899 0 48 18905 18704
mp 18897 18898 18906
= 17472 1
= 18731 1
+ 64 5
* 6 17
= 1 18911
spec 62 1 1973
spec 61 5 18913
refl 16438
law 18915
subst 18912 16438 18910 18914 18916
= 18731 42
refl 18729
law 18919
subst 18918 59 64 1973 18920
subst 18909 18910 16438 18917 18921
subst 18908 18729 16438 18922 18736
intro 18923
gen 18924
mp 18896 18907 18925
gen 18926
mp 67 18893 18927
intro 18928
* 6 193
+ 221 193
= 18930 18931
imp 61 18932
all 18933
+ 18693 0
= 16557 18935
ind 61
= 16561 1
+ 18699 0
= 1 18939
add0 18693
law 18941
refl 18935
law 18943
subst 18940 18935 18693 18942 18944
subst 4806 18693 18935 18945 18707
subst 18938 0 18935 18946 16565
mp 18936 18937 18947
* 168 6
= 18949 1
+ 15174 168
= 18951 1
+ 60 6
+ 69 5
+ 18954 168
= 18955 1
+ 60 5
s 18957
+ 18954 17
s 18959
= 18960 1
+ 18729 1
s 18962
+ 18731 5
s 18964
= 18965 1
+ 18729 193
+ 18731 6
= 18968 17916
refl 18967
law 18970
subst 18969 18729 221 18739 18971
= 1 18968
addS 18729 1
law 18974
subst 18973 18967 18963 18975 18971
subst 18966 18967 18931 18972 18976
= 18960 193
+ 18954 1
+ 18744 5
= 18979 18980
+ 517 1
+ 18854 5
= 18982 18983
all 18984
spec 29 59 1973
spec 18985 1 18986
spec 18981 5 18987
refl 18958
law 18989
subst 18978 18957 18962 18988 18990
subst 18961 18963 18931 18977 18991
addS 60 5
law 18993
subst 18956 18958 18931 18992 18994
= 18951 17920
subst 18996 58 60 1973 16685
subst 18952 18953 18931 18995 18997
mulS 6 1
law 18999
subst 18950 16683 18931 18998 19000
intro 19001
gen 19002
mp 18934 18948 19003
gen 19004
mp 63 18929 19005
intro 19006
* 51 193
= 19008 193
imp 56 19009
all 19010
* 51 0
= 19012 0
ind 56
mul0 51
law 19015
mp 19013 19014 19016
* 51 6
= 19018 1
+ 55 51
+ 233 51
= 19021 1
+ 55 0
s 19023
+ 233 0
s 19025
= 19026 1
subst 4715 55 1 1973 4717
= 19026 193
add0 55
law 19030
refl 19024
law 19032
subst 19029 19023 55 19031 19033
subst 19027 4683 193 19028 19034
addS 55 0
law 19036
subst 19022 19024 193 19035 19037
mulS 51 1
law 19039
subst 19019 19020 193 19038 19040
intro 19041
gen 19042
mp 19011 19017 19043
mp 57 19007 19044
intro 19045
= 12473 1
+ 18693 1
+ 18699 5
= 19049 1
= 19049 13
refl 19048
law 19052
subst 19051 18693 0 18704 19053
subst 19050 2 1 18674 19054
mulS 1 0
law 19056
subst 19047 19048 1 19055 19057
gen 19058
mp 54 19046 19059
intro 19060
* 0 193
= 19062 0
imp 49 19063
all 19064
* 0 0
= 19066 0
ind 49
mul0 0
law 19069
mp 19067 19068 19070
* 0 6
= 19072 1
+ 48 0
+ 18900 0
= 19075 1
add0 48
law 19077
subst 19076 48 0 1973 19078
mulS 0 1
law 19080
subst 19073 19074 0 19079 19081
intro 19082
gen 19083
mp 19065 19071 19084
mp 50 19061 19085
intro 19086
= 113 25
imp 19088 2850
= 128 8
imp 19090 17405
all 19091
spec 40 17 1973
spec 19092 5 19093
spec 19089 1 19094
= 135 1
= 17973 1
spec 14 5 4694
subst 19097 13 8 19098 1973
subst 19096 42 8 19099 18009
mp 36 19095 19100
intro 19101
gen 19102
gen 19103
gen 19104
mp 47 19087 19105
intro 19106
+ 17 193
= 19108 17677
imp 19109 37
imp 38 19110
all 19111
= 4701 4699
imp 19113 104
ind 38
subst 18654 4699 1 4705 1973
subst 4813 4701 1 19116 17932
intro 19117
mp 19114 19115 19118
= 17968 9
inj 25 8
law 19121
+ 112 6
= 19123 1
subst 19124 17677 9 17695 1973
= 1 19123
addS 17 1
law 19127
refl 19108
law 19129
subst 19126 19108 17968 19128 19130
subst 17971 19108 9 19125 19131
mp 19120 19122 19132
mp 36 1973 19133
intro 19134
intro 19135
gen 19136
mp 19112 19119 19137
gen 19138
gen 19139
mp 41 19107 19140
intro 19141
+ 112 18
= 19143 1
+ 18767 5
= 19145 1
+ 12431 1
+ 17 112
+ 19148 1
= 19149 13134
spec 12380 17 12381
spec 19150 1 19151
= 19145 13
spec 7494 5 7495
refl 19
law 19155
subst 19153 18 12431 19154 19156
subst 19146 19147 31 19152 19157
= 1 19145
+ 18767 1
= 19160 13133
spec 7545 5 7546
spec 19161 1 19162
subst 19159 19 20 19163 19156
subst 19144 19 31 19158 19164
gen 19165
gen 19166
gen 19167
mp 35 19142 19168
intro 19169
+ 17 13
+ 135 17
= 1 19172
spec 7545 1 7546
spec 12379 5 19174
refl 26
law 19176
subst 19173 26 19171 19175 19177
= 19143 113
refl 20
law 19180
subst 19179 8 13 12671 19181
subst 19144 19171 26 19178 19182
subst 19146 20 26 19183 19163
gen 19184
gen 19185
gen 19186
mp 30 19170 19187
intro 19188
+ 18 193
+ 17 17677
= 19190 19191
imp 21 19192
all 19193
+ 8 0
+ 5 4699
= 19195 19196
ind 21
+ 18 0
= 19199 1
= 18 25
= 1 4701
refl 4699
law 19203
subst 19202 4699 1 4705 19204
refl 8
law 19206
subst 19201 1 4699 19205 19207
add0 8
law 19209
subst 19200 8 19196 19208 19210
mp 19197 19198 19211
+ 18767 6
= 19213 1
s 19
s 19145
= 19216 1
s 20
s 19143
= 19219 1
+ 17 9
+ 112 17690
= 19222 113
refl 19221
law 19224
subst 19223 9 17677 17698 19225
= 1 19222
addS 17 8
law 19228
subst 19227 19221 19218 19229 19225
subst 19220 19221 19191 19226 19230
= 19216 193
refl 19215
law 19233
subst 19232 19 20 1973 19234
subst 19217 19218 19191 19231 19235
addS 18 1
law 19237
subst 19214 19215 19191 19236 19238
intro 19239
gen 19240
mp 19194 19212 19241
gen 19242
gen 19243
mp 24 19189 19244
intro 19245
= 17677 14918
imp 14 19247
all 19248
= 4699 2
ind 14
+ 0 5
= 1 19252
refl 2
law 19254
subst 19253 2 1 18674 19255
subst 18652 1 2 19256 4705
mp 19250 19251 19257
s 13
= 1 14921
spec 11 1 1973
spec 10 5 19261
subst 19260 14918 19259 19262 14968
= 17690 193
refl 9
law 19265
subst 19264 8 13 1973 19266
subst 17691 19259 14918 19263 19267
subst 17928 9 14918 19268 17695
intro 19269
gen 19270
mp 19249 19258 19271
gen 19272
mp 16 19246 19273
intro 19274
+ 6 193
s 17677
= 19276 19277
imp 10 19278
all 19279
+ 193 0
= 19281 4700
ind 10
+ 6 0
= 19284 1
subst 17872 1 4699 19205 17891
add0 193
law 19287
subst 19285 193 4700 19286 19288
mp 19282 19283 19289
+ 168 6
= 19291 1
s 7
s 14924
= 19294 1
s 9
s 17690
= 19297 193
refl 19296
law 19299
subst 19298 9 17677 17698 19300
= 19294 193
refl 19293
law 19303
subst 19302 7 9 1973 19304
subst 19295 19296 19277 19301 19305
addS 6 1
law 19307
subst 19292 19293 19277 19306 19308
intro 19309
gen 19310
mp 19280 19290 19311
gen 19312
mp 12 19275 19313
intro 19314
+ 0 193
= 19316 193
imp 3 19317
all 19318
+ 0 0
= 19320 0
ind 3
add0 0
law 19323
mp 19321 19322 19324
+ 0 6
= 19326 1
s 2
s 19252
= 19329 193
refl 19328
law 19331
subst 19330 2 1 1973 19332
addS 0 1
law 19334
subst 19327 19328 193 19333 19335
intro 19336
gen 19337
mp 19319 19325 19338
mp 4 19315 19339"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n0) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n4) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((n0 = 0) → False) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → False) → (n2 = 0))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n1 * n4) = n3))))))))))) :=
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
