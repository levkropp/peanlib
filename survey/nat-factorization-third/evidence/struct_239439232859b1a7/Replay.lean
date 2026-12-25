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
  peanis_table% "v n3
v n0
* 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
imp 8 5
z
s 10
s 11
+ 12 1
v n4
= 13 14
imp 15 5
all 16
imp 17 5
v n1
* 19 1
v n5
= 20 21
imp 22 5
all 23
imp 24 5
= 1 11
imp 26 5
= 1 14
imp 27 28
imp 25 29
all 30
imp 31 5
imp 18 32
imp 33 5
+ 21 1
= 35 11
imp 36 5
all 37
imp 38 5
= 19 10
imp 39 40
* 14 3
+ 42 0
= 43 10
imp 44 40
* 11 19
s 46
= 13 47
imp 48 5
all 49
imp 50 5
* 1 47
+ 52 11
= 3 53
imp 54 5
all 55
imp 56 5
imp 57 5
imp 51 58
imp 59 5
s 3
+ 61 1
v n7
= 62 63
imp 64 5
all 65
imp 66 5
s 19
+ 68 1
* 61 0
s 70
= 69 71
imp 72 5
all 73
imp 74 5
* 1 71
+ 76 19
= 14 77
imp 78 5
all 79
imp 80 5
imp 81 5
imp 75 82
imp 83 5
v n10
* 19 85
s 86
+ 87 1
s 61
* 89 0
s 90
= 88 91
imp 92 5
all 93
imp 94 5
* 1 91
+ 96 86
= 14 97
imp 98 5
all 99
imp 100 5
imp 101 5
imp 95 102
imp 103 5
imp 84 104
imp 67 105
all 106
all 107
s 0
+ 109 1
s 21
* 111 19
s 112
= 110 113
imp 114 5
all 115
imp 116 5
* 1 113
+ 118 0
= 3 119
imp 120 5
all 121
imp 122 5
imp 123 5
imp 117 124
imp 125 5
imp 126 5
imp 108 127
imp 128 5
imp 129 5
imp 60 130
imp 131 5
imp 132 5
all 133
imp 134 5
imp 135 5
all 136
imp 137 5
* 1 19
* 21 0
+ 140 14
= 139 141
imp 142 5
imp 138 143
imp 144 5
imp 145 5
all 146
imp 147 5
= 13 21
imp 149 5
all 150
imp 151 5
imp 44 5
* 21 1
= 154 19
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
imp 45 165
imp 166 5
imp 167 5
imp 41 168
imp 169 5
imp 170 5
all 171
imp 172 5
imp 34 173
imp 34 5
= 1 10
imp 175 176
imp 177 5
imp 174 178
imp 179 5
imp 180 176
all 181
imp 9 182
all 183
all 184
all 185"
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
= 59 0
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
imp 917 89
imp 1434 89
all 1610
imp 1611 89
imp 1612 196
all 1613
imp 1609 1614
all 1615
all 1616
imp 361 89
= 237 17
imp 1619 89
all 1620
imp 1621 89
imp 970 89
= 1 17
imp 1623 1624
imp 493 1625
all 1626
imp 1627 89
imp 1622 1628
imp 1629 89
imp 1340 1405
= 64 132
imp 1632 89
imp 1047 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1377 1472
imp 1470 1639
imp 1640 89
imp 1638 1641
imp 1642 89
imp 1643 89
imp 1631 1644
imp 1645 89
imp 1646 89
imp 1457 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1630 1652
imp 1630 89
imp 1654 196
imp 1655 89
imp 1653 1656
imp 1657 89
imp 1658 196
all 1659
imp 1618 1660
all 1661
all 1662
imp 221 89
all 1664
imp 1665 89
imp 1666 196
all 1667
= 331 18
imp 1669 89
all 1670
imp 1671 89
imp 1672 921
imp 335 1673
all 1674
all 1675
all 1676
+ 153 17
= 331 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
+ 151 117
= 59 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
+ 1128 132
= 1690 0
imp 1691 1405
* 589 132
+ 1693 272
= 64 1694
imp 1695 89
imp 1047 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1691 89
imp 1702 1472
imp 1470 1703
imp 1704 89
imp 1701 1705
imp 1706 89
imp 1707 89
imp 1692 1708
imp 1709 89
imp 1710 89
imp 1457 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1630 1716
imp 1717 1656
imp 1718 89
imp 1719 196
all 1720
imp 1689 1721
+ 70 5
hyp
spec 1662 1723 1724
spec 1722 17 1725
= 331 153
imp 1727 89
all 1728
imp 1729 89
= 1418 151
imp 1731 89
all 1732
imp 1733 89
+ 151 5
= 1418 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 1422
imp 1734 1740
= 1273 18
imp 1742 89
all 1743
imp 1744 89
imp 1745 1277
imp 1381 1746
all 1747
spec 1676 17 1724
spec 1748 70 1749
spec 1741 5 1750
= 70 70
spec 1728 1 1724
refl 70
law 1754
mp 1752 1753 1755
intro 1756
mp 1730 1751 1757
mp 1682 1758 1724
mp 335 1724 1759
intro 1760
mp 1683 1726 1761
intro 1762
gen 1763
gen 1764
gen 1765
intro 1766
= 1418 17
imp 1768 89
all 1769
imp 1770 89
+ 117 17
= 1418 1772
imp 1773 89
all 1774
= 1273 117
imp 1776 89
all 1777
imp 1778 89
+ 132 117
+ 1780 1
= 1781 132
imp 1782 89
all 1783
imp 1784 89
= 1 117
refl 17
law 1787
subst 1786 17 0 1724 1788
spec 92 132 1724
subst 1587 0 17 1789 1790
intro 1791
= 118 0
imp 1793 89
all 1794
imp 1795 89
spec 1667 17 1724
+ 117 132
+ 1798 1
+ 0 132
= 1799 1800
imp 1801 89
all 1802
imp 1803 89
+ 132 5
+ 1805 1
+ 0 5
= 1806 1807
imp 1808 89
all 1809
imp 1810 89
= 133 0
imp 1812 89
all 1813
imp 1814 89
imp 1811 1815
+ 552 1
= 1817 18
imp 1818 89
all 1819
imp 1820 89
= 1334 17
imp 1822 89
all 1823
imp 1824 89
imp 1821 1825
all 1826
spec 171 17 1724
spec 1827 0 1828
spec 1816 117 1829
= 1781 1800
imp 1831 89
all 1832
imp 1833 89
= 1799 1780
imp 1835 89
all 1836
imp 1837 89
+ 132 272
+ 1839 1
+ 272 132
= 1840 1841
imp 1842 89
all 1843
imp 1844 89
+ 1841 1
= 1846 5
imp 1847 89
all 1848
imp 1849 89
= 1840 5
imp 1851 89
all 1852
imp 1853 89
imp 1850 1854
imp 1845 1855
+ 0 117
+ 272 589
+ 1858 1
= 1859 17
imp 1860 89
all 1861
imp 1862 89
= 1859 5
imp 1864 89
all 1865
imp 1866 89
imp 113 1867
imp 1863 1868
all 1869
+ 17 117
spec 130 1871 1724
spec 1870 1772 1872
spec 1856 1857 1873
= 1871 1772
= 1798 1
imp 1876 1854
spec 115 1871 1724
spec 1877 1772 1878
= 1 1780
+ 1 132
= 133 1881
spec 15 117 1724
spec 1882 17 1883
refl 1772
law 1885
subst 1880 1772 1871 1884 1886
mp 1875 1879 1887
mp 1838 1874 1888
= 133 1800
imp 1890 89
all 1891
imp 1892 89
= 1846 272
imp 1894 89
all 1895
imp 1896 89
= 1334 5
imp 1898 89
all 1899
imp 1900 89
imp 1901 1850
imp 1897 1902
+ 589 272
+ 1904 1
= 1905 17
imp 1906 89
all 1907
imp 1908 89
= 1905 5
imp 1910 89
all 1911
imp 1912 89
imp 113 1913
imp 1909 1914
all 1915
spec 130 1772 1724
spec 1916 117 1917
spec 1903 1857 1918
mp 1785 1919 1724
= 117 1857
= 132 1
imp 1922 1901
spec 115 117 1724
spec 1923 1857 1924
= 1 1800
spec 3 117 1724
refl 1857
law 1928
subst 1926 1857 117 1927 1929
mp 1921 1925 1930
mp 1893 1920 1931
mp 1834 1889 1932
mp 1804 1830 1933
mp 1796 1797 1934
mp 1223 1792 1935
intro 1936
* 272 5
+ 1938 1
= 1939 132
imp 1940 89
all 1941
imp 1942 89
= 1781 1938
imp 1944 89
all 1945
imp 1946 89
* 589 17
= 1846 1948
imp 1949 89
all 1950
imp 1951 89
+ 1948 1
= 1953 5
imp 1954 89
all 1955
imp 1956 89
imp 1957 1850
imp 1952 1958
spec 1916 1418 1917
spec 1959 117 1960
= 1772 1418
= 1780 1
imp 1963 1850
spec 115 1772 1724
spec 1964 1418 1965
= 1 1938
refl 1418
law 1968
subst 1967 1418 1772 1724 1969
mp 1962 1966 1970
mp 1947 1961 1971
* 272 17
+ 1973 1
= 1974 132
imp 1975 89
all 1976
imp 1977 89
= 1939 1973
imp 1979 89
all 1980
imp 1981 89
* 589 117
= 1953 1983
imp 1984 89
all 1985
imp 1986 89
+ 1983 1
= 1988 5
imp 1989 89
all 1990
imp 1991 89
imp 1992 1957
imp 1987 1993
* 596 117
+ 1995 1
= 1996 17
imp 1997 89
all 1998
imp 1999 89
= 1996 5
imp 2001 89
all 2002
imp 2003 89
imp 113 2004
imp 2000 2005
all 2006
* 132 5
spec 130 1418 1724
spec 2007 2008 2009
spec 1994 117 2010
= 1334 272
imp 2012 89
all 2013
imp 2014 89
= 1493 589
imp 2016 89
all 2017
imp 2018 89
* 589 5
= 1953 2020
imp 2021 89
all 2022
imp 2023 89
imp 113 2024
imp 2019 2025
+ 596 1
= 2027 596
imp 2028 89
all 2029
imp 2030 89
* 596 17
+ 2032 1
* 596 5
= 2033 2034
imp 2035 89
all 2036
imp 2037 89
imp 113 2038
imp 2031 2039
all 2040
+ 767 1
= 2042 117
imp 2043 89
all 2044
imp 2045 89
* 767 17
+ 2047 1
= 2048 153
imp 2049 89
all 2050
imp 2051 89
imp 113 2052
imp 2046 2053
all 2054
all 2055
spec 162 132 1724
spec 2056 132 2057
spec 2041 1 2058
spec 2026 5 2059
spec 97 132 1724
mp 2015 2060 2061
imp 365 357
spec 211 5 1724
spec 2063 1 2064
mp 205 2065 1724
mp 209 2062 2066
mp 1982 2011 2067
= 2008 117
= 1973 1
imp 2070 1992
spec 115 2008 1724
spec 2071 117 2072
mp 2069 2073 1724
mp 1978 2068 2074
mp 1943 1972 2075
mp 1785 1937 2076
mp 1779 1724 2077
intro 2078
= 1544 132
imp 2080 89
all 2081
imp 2082 89
spec 2081 1 1724
+ 132 1273
= 2085 1780
+ 1 2020
= 2087 1881
= 2020 132
imp 2088 2089
+ 1 2032
= 2091 13
= 2032 5
imp 2092 2093
all 2094
spec 46 1273 1724
spec 2095 117 2096
spec 2090 132 2097
+ 272 2020
= 2099 1
+ 1973 1273
+ 1983 2020
= 2102 1
* 272 25
* 589 140
= 2105 1
= 2105 1544
refl 2104
law 2108
subst 2107 25 5 1724 2109
subst 2106 1938 1780 1724 2110
= 1 2105
* 589 118
+ 1983 1544
= 2113 2114
* 596 8
* 596 1
+ 2034 2117
= 2116 2118
all 2119
spec 74 272 1724
spec 2120 17 2121
spec 2115 1 2122
subst 2112 2104 2101 2123 2109
subst 2103 2104 1780 2111 2124
= 2099 2087
= 1 1983
refl 1973
law 2128
subst 2127 1973 132 1724 2129
refl 2085
law 2131
subst 2126 132 1973 2130 2132
subst 2100 2101 1780 2125 2133
mp 2086 2098 2134
mp 1776 2084 2135
intro 2136
mp 2083 1724 2137
intro 2138
gen 2139
mp 112 1724 2140
intro 2141
dne 2142
mp 1779 1724 2143
intro 2144
mp 205 2079 2145
intro 2146
dne 2147
mp 1779 1724 2148
intro 2149
gen 2150
mp 1775 1724 2151
intro 2152
dne 2153
mp 1771 1724 2154
intro 2155
gen 2156
mp 334 1724 2157
intro 2158
dne 2159
intro 2160
intro 2161
gen 2162
gen 2163
gen 2164
mp 1677 1767 2165
intro 2166
spec 219 1 1724
spec 218 0 2168
mp 1666 2169 1724
spec 102 1 1724
mp 102 2170 2171
intro 2172
gen 2173
mp 1668 2167 2174
intro 2175
mp 1655 1724 1724
intro 2177
intro 2178
mp 1657 1724 2179
intro 2180
dne 2181
mp 1654 2182 1724
mp 196 1724 2183
intro 2184
imp 1214 1578
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 1543 1423
imp 1417 2191
imp 2192 89
imp 2190 2193
imp 2194 89
imp 2195 89
imp 1562 2196
imp 2197 89
imp 2198 89
imp 1406 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 196
= 70 117
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 1338 1405
imp 1269 1408
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 1224 1278
imp 1238 2217
imp 2218 89
imp 2216 2219
imp 2220 89
imp 2221 89
imp 1407 2222
imp 2223 89
imp 2224 89
imp 2211 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 196
all 2231
imp 1472 2232
spec 1616 5 1724
spec 2233 17 2234
mp 2210 2235 1724
spec 2205 1 2236
mp 1653 1724 1724
intro 2238
intro 2239
mp 1657 1724 2240
intro 2241
dne 2242
mp 1630 2243 1724
mp 1652 2237 2244
mp 196 1724 2245
intro 2246
mp 1654 2185 2247
intro 2248
dne 2249
intro 2250
gen 2251
intro 2252
gen 2253
gen 2254
mp 1663 2176 2255
intro 2256
imp 1404 1458
imp 1223 1458
imp 256 1105
all 2260
all 2261
imp 2262 958
imp 2263 89
imp 2264 89
imp 252 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
= 1048 117
imp 2274 89
imp 2273 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
= 1418 117
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 1224 2285
imp 1417 2286
imp 2287 89
imp 2280 2288
imp 2289 89
imp 2290 89
imp 2259 2291
imp 2292 89
imp 2293 89
imp 2258 2294
imp 2295 89
imp 1338 1458
imp 1340 1458
imp 256 1255
all 2299
all 2300
imp 2301 958
imp 2302 89
imp 2303 89
imp 252 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 1633
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 1377 1278
imp 1238 2318
imp 2319 89
imp 2317 2320
imp 2321 89
imp 2322 89
imp 2298 2323
imp 2324 89
imp 2325 89
imp 2297 2326
imp 2327 89
imp 2328 1223
imp 1393 2329
= 2027 51
imp 2331 89
all 2332
imp 2333 89
imp 2334 1499
= 272 0
imp 2336 1499
= 174 1239
imp 2338 89
all 2339
imp 2340 89
v n12
* 5 2342
s 2343
+ 2344 1
= 2345 278
imp 2346 89
all 2347
imp 2348 89
+ 283 2343
= 132 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2349 2355
imp 2356 89
imp 271 2357
imp 2341 2358
all 2359
all 2360
s 767
* 2362 5
s 2363
= 742 2364
imp 2365 89
all 2366
imp 2367 89
* 1 2364
+ 2369 117
= 17 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2368 2375
imp 2376 89
imp 2377 89
imp 2361 2378
imp 2379 89
imp 2380 89
imp 252 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
= 1048 589
imp 2390 89
imp 2389 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
= 237 596
imp 2397 89
all 2398
imp 2399 89
imp 2336 89
= 2117 117
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2401 2406
imp 2400 2407
imp 2408 89
imp 2396 2409
imp 2410 89
imp 2411 89
imp 2337 2412
imp 2413 89
imp 2414 89
imp 2335 2415
imp 2416 89
imp 2334 1405
imp 2336 1405
imp 1001 2358
all 2420
all 2421
imp 2422 1036
imp 2423 89
imp 2424 89
imp 252 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
= 64 589
imp 2434 89
imp 2433 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
= 2117 5
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 2401 2445
imp 2400 2446
imp 2447 89
imp 2440 2448
imp 2449 89
imp 2450 89
imp 2419 2451
imp 2452 89
imp 2453 89
imp 2418 2454
imp 2455 89
= 132 5
imp 2456 2457
imp 2417 2458
all 2459
all 2460
= 2042 51
imp 2462 89
all 2463
imp 2464 89
imp 2465 1340
= 589 0
imp 2467 1340
v n13
* 5 2469
s 2470
+ 2471 1
= 2472 278
imp 2473 89
all 2474
imp 2475 89
+ 283 2470
= 132 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2476 2482
imp 2483 89
imp 271 2484
imp 1282 2485
all 2486
all 2487
imp 2488 1302
imp 2489 89
imp 2490 89
imp 252 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
= 1048 596
imp 2500 89
imp 2499 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
= 237 767
imp 2507 89
all 2508
imp 2509 89
imp 2467 89
* 767 1
= 2512 117
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2511 2517
imp 2510 2518
imp 2519 89
imp 2506 2520
imp 2521 89
imp 2522 89
imp 2468 2523
imp 2524 89
imp 2525 89
imp 2466 2526
imp 2527 89
imp 2465 1405
imp 2467 1405
imp 1001 2485
all 2531
all 2532
imp 2533 1036
imp 2534 89
imp 2535 89
imp 252 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
= 64 596
imp 2545 89
imp 2544 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
= 2512 5
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2511 2556
imp 2510 2557
imp 2558 89
imp 2551 2559
imp 2560 89
imp 2561 89
imp 2530 2562
imp 2563 89
imp 2564 89
imp 2529 2565
imp 2566 89
imp 2567 1600
imp 2528 2568
all 2569
all 2570
all 2571
+ 800 1
= 2573 51
imp 2574 89
all 2575
imp 2576 89
imp 2577 1340
v n14
* 5 2579
s 2580
+ 2581 1
= 2582 278
imp 2583 89
all 2584
imp 2585 89
+ 283 2580
= 132 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2586 2592
imp 2593 89
imp 271 2594
imp 1282 2595
all 2596
all 2597
imp 2598 1302
imp 2599 89
imp 2600 89
imp 252 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 1533
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
= 237 800
imp 2615 89
all 2616
imp 2617 89
* 800 1
= 2619 117
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 1543 2624
imp 2618 2625
imp 2626 89
imp 2614 2627
imp 2628 89
imp 2629 89
imp 1500 2630
imp 2631 89
imp 2632 89
imp 2578 2633
imp 2634 89
imp 2577 1405
imp 1001 2595
all 2637
all 2638
imp 2639 1036
imp 2640 89
imp 2641 89
imp 252 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 1578
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
= 2619 5
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 1543 2660
imp 2618 2661
imp 2662 89
imp 2655 2663
imp 2664 89
imp 2665 89
imp 1562 2666
imp 2667 89
imp 2668 89
imp 2636 2669
imp 2670 89
imp 2671 1600
imp 2635 2672
all 2673
all 2674
all 2675
all 2676
spec 1607 117 1724
spec 2677 17 2678
spec 2572 5 2679
spec 2461 1 2680
spec 1603 0 2681
spec 2330 17 2682
mp 1434 2683 1724
refl 0
law 2685
intro 2686
mp 2258 1724 2687
mp 2259 1724 2687
imp 256 1017
all 2690
all 2691
imp 2692 296
imp 2693 89
imp 2694 89
imp 252 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
* 51 17
= 2704 17
imp 2705 89
imp 2703 2706
imp 2707 89
spec 2278 51 1724
spec 307 117 1724
mp 2703 1724 2710
spec 56 17 1724
mp 2705 2711 2712
intro 2713
mp 2708 2709 2714
intro 2715
mp 2280 1724 2716
intro 1724
intro 2718
mp 2287 2717 2719
intro 2720
mp 2290 2689 2721
intro 2722
mp 2293 2688 2723
intro 2724
mp 2296 2684 2725
mp 1405 1724 2726
intro 2727
gen 2728
mp 1611 1724 2729
intro 2730
dne 2731
intro 2732
gen 2733
intro 2734
gen 2735
gen 2736
mp 1617 2257 2737
intro 2738
imp 1497 89
= 25 132
imp 2741 89
all 2742
imp 2743 89
= 8 272
imp 2745 89
all 2746
imp 2747 89
imp 2748 1922
imp 1901 2749
spec 219 117 1724
spec 2750 5 2751
= 59 589
imp 2753 89
all 2754
imp 2755 89
imp 1531 2756
all 2757
imp 2758 1319
imp 1319 2758
imp 2760 89
imp 2759 2761
imp 1576 1577
all 2763
imp 1170 2358
all 2765
all 2766
imp 2767 1357
imp 2768 89
imp 2769 89
imp 252 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 2434
all 2779
= 59 596
imp 2781 89
all 2782
imp 2783 89
imp 2389 2784
all 2785
= 1334 117
imp 2787 89
all 2788
imp 2789 89
imp 2786 2790
imp 2790 2786
imp 2792 89
imp 2791 2793
imp 2794 89
imp 2445 2795
imp 2780 2796
imp 2401 2797
imp 2400 2798
imp 2544 2545
all 2800
= 174 1501
imp 2802 89
all 2803
imp 2804 89
imp 2805 2485
all 2806
all 2807
s 800
* 2809 5
s 2810
= 742 2811
imp 2812 89
all 2813
imp 2814 89
* 1 2811
+ 2816 117
= 17 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2815 2822
imp 2823 89
imp 2824 89
imp 2808 2825
imp 2826 89
imp 2827 89
imp 252 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
= 59 767
imp 2837 89
all 2838
imp 2839 89
imp 2836 2840
all 2841
= 1493 17
imp 2843 89
all 2844
imp 2845 89
imp 2842 2846
imp 2846 2842
imp 2848 89
imp 2847 2849
imp 2850 89
imp 2556 2851
imp 2801 2852
imp 2511 2853
imp 2510 2854
all 2855
imp 2650 1270
all 2857
= 174 2342
imp 2859 89
all 2860
imp 2861 89
imp 2862 2595
all 2863
all 2864
s 1239
* 2866 5
s 2867
= 742 2868
imp 2869 89
all 2870
imp 2871 89
* 1 2868
+ 2873 117
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2872 2879
imp 2880 89
imp 2881 89
imp 2865 2882
imp 2883 89
imp 2884 89
imp 252 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 574
all 2894
= 2027 17
imp 2896 89
all 2897
imp 2898 89
imp 2895 2899
imp 2899 2895
imp 2901 89
imp 2900 2902
imp 2903 89
imp 2660 2904
imp 2858 2905
imp 1224 2906
imp 2618 2907
all 2908
all 2909
= 237 1239
imp 2911 89
all 2912
imp 2913 89
v n15
* 5 2915
s 2916
+ 2917 1
= 2918 278
imp 2919 89
all 2920
imp 2921 89
+ 283 2916
= 132 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2922 2928
imp 2929 89
imp 271 2930
imp 1001 2931
all 2932
all 2933
imp 2934 1036
imp 2935 89
imp 2936 89
imp 252 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 1270
all 2946
* 1239 1
= 2948 5
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 1282 2931
all 2954
all 2955
imp 2956 1302
imp 2957 89
imp 2958 89
imp 252 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 574
all 2968
imp 2969 1319
imp 1319 2969
imp 2971 89
imp 2970 2972
imp 2973 89
imp 2953 2974
imp 2947 2975
imp 1224 2976
imp 2914 2977
all 2978
all 2979
all 2980
spec 1332 272 1724
spec 2981 117 2982
spec 2910 132 2983
spec 2856 5 2984
spec 2799 1 2985
= 2027 5
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
= 7 596
imp 2992 89
all 2993
imp 2994 89
imp 2991 2995
spec 636 272 1724
spec 2996 51 2997
mp 2740 2998 1724
mp 1542 2986 2999
mp 1543 3000 1724
imp 2334 1223
imp 2336 1223
imp 2778 2435
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 2448
imp 3009 89
imp 3010 89
imp 3003 3011
imp 3012 89
imp 3013 89
imp 3002 3014
imp 3015 89
imp 3016 2780
imp 2567 2801
all 3018
imp 2650 1408
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 1224 2660
imp 2618 3025
imp 3026 89
imp 3024 3027
imp 3028 89
imp 3029 89
imp 1407 3030
imp 3031 89
imp 3032 89
imp 2636 3033
imp 3034 89
imp 3035 2858
all 3036
all 3037
spec 1439 272 1724
spec 3038 132 3039
spec 3019 5 3040
spec 3017 1 3041
mp 1599 3042 1724
mp 2764 3001 3043
imp 3016 2447
imp 2567 2558
all 3046
imp 3035 3026
all 3048
all 3049
spec 1444 272 1724
spec 3050 132 3051
spec 3047 5 3052
spec 3045 1 3053
mp 1599 3054 1724
mp 1542 3055 2999
mp 1543 3056 1724
mp 1588 3044 3057
mp 2759 1724 1724
intro 3059
intro 3060
mp 2762 3058 3061
intro 3062
dne 3063
imp 2389 2435
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 2448
imp 3070 89
imp 3071 89
imp 2337 3072
imp 3073 89
imp 3074 89
imp 2335 3075
imp 3076 89
imp 3077 2786
imp 2544 2840
all 3079
imp 2567 3080
all 3081
imp 2650 574
all 3083
imp 3035 3084
all 3085
all 3086
spec 1451 272 1724
spec 3087 132 3088
spec 3082 117 3089
spec 3078 17 3090
mp 1560 3091 1724
mp 2758 3064 3092
mp 1319 2752 3093
imp 1576 2756
all 3095
imp 3096 2744
imp 2744 3096
imp 3098 89
imp 3097 3099
imp 1531 1532
all 3101
imp 2389 2434
all 3103
imp 2778 2784
all 3105
= 118 272
imp 3107 89
all 3108
imp 3109 89
imp 3106 3110
imp 3110 3106
imp 3112 89
imp 3111 3113
imp 3114 89
imp 2445 3115
imp 3104 3116
imp 2401 3117
imp 2400 3118
imp 2499 2840
all 3120
imp 3121 1319
imp 1319 3121
imp 3123 89
imp 3122 3124
imp 3125 89
imp 2556 3126
imp 2801 3127
imp 2511 3128
imp 2510 3129
all 3130
imp 2341 2595
all 3132
all 3133
imp 3134 2378
imp 3135 89
imp 3136 89
imp 252 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 574
all 3146
imp 3147 1825
imp 1825 3147
imp 3149 89
imp 3148 3150
imp 3151 89
imp 2660 3152
imp 2858 3153
imp 1224 3154
imp 2618 3155
all 3156
all 3157
spec 2981 5 2982
spec 3158 132 3159
spec 3131 117 3160
spec 3119 17 3161
mp 1542 3162 2999
mp 1543 3163 1724
imp 3077 3104
spec 3019 117 3040
spec 3165 17 3166
mp 1560 3167 1724
mp 3102 3164 3168
imp 3077 2447
spec 3047 117 3052
spec 3170 17 3171
mp 1560 3172 1724
mp 1542 3173 2999
mp 1543 3174 1724
mp 1549 3169 3175
mp 3097 1724 1724
intro 3177
intro 3178
mp 3100 3176 3179
intro 3180
dne 3181
imp 3016 3106
spec 3082 5 3089
spec 3183 1 3184
mp 1599 3185 1724
mp 3096 3182 3186
mp 2744 3094 3187
mp 1600 1724 3188
intro 3189
imp 1576 1461
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 1471 1588
imp 1542 3196
imp 3197 89
imp 3195 3198
imp 3199 89
imp 3200 89
imp 1459 3201
imp 3202 89
imp 3203 89
imp 1561 3204
imp 3205 89
imp 1458 1223
imp 2778 1461
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 1471 2445
imp 2400 3213
imp 3214 89
imp 3212 3215
imp 3216 89
imp 3217 89
imp 3207 3218
imp 3219 89
imp 3220 89
imp 3002 3221
imp 3222 89
imp 3223 1223
imp 2544 1461
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 1471 2556
imp 2510 3230
imp 3231 89
imp 3229 3232
imp 3233 89
imp 3234 89
imp 1459 3235
imp 3236 89
imp 3237 89
imp 2529 3238
imp 3239 89
imp 3240 1405
all 3241
spec 1486 272 1724
spec 3242 5 3243
spec 3224 1 3244
imp 196 1223
= 1369 5
imp 3247 89
imp 2778 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
= 2117 17
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 197 3258
imp 2400 3259
imp 3260 89
imp 3253 3261
imp 3262 89
imp 3263 89
imp 3246 3264
imp 3265 89
imp 3266 89
imp 3002 3267
imp 3268 89
subst 3269 132 0 1724 1724
mp 3206 3245 3270
refl 5
law 3272
subst 1624 5 0 3271 3273
imp 1458 1340
= 1048 0
imp 3276 89
imp 1531 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 1471 1549
imp 1542 3283
imp 3284 89
imp 3282 3285
imp 3286 89
imp 3287 89
imp 3275 3288
imp 3289 89
imp 3290 89
imp 1498 3291
imp 3292 89
imp 1458 1499
imp 2389 1461
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 3215
imp 3300 89
imp 3301 89
imp 3294 3302
imp 3303 89
imp 3304 89
imp 2335 3305
imp 3306 89
imp 3307 1499
spec 3242 117 3243
spec 3308 17 3309
imp 196 1499
* 1 132
= 3312 5
imp 3313 89
imp 2389 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
= 2117 132
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 197 3324
imp 2400 3325
imp 3326 89
imp 3319 3327
imp 3328 89
imp 3329 89
imp 3311 3330
imp 3331 89
imp 3332 89
imp 2335 3333
imp 3334 89
subst 3335 132 0 1724 1724
mp 3293 3310 3336
subst 1922 0 5 3274 3337
mp 1600 1724 3338
intro 3339
mp 1543 3190 3340
intro 3341
dne 3342
mp 1600 1724 3343
intro 3344
imp 3016 3002
imp 2567 2529
all 3347
imp 3035 2636
all 3349
all 3350
spec 1491 272 1724
spec 3351 132 3352
spec 3348 5 3353
spec 3346 1 3354
mp 1599 3355 1724
mp 1497 3356 1724
subst 1624 5 0 3357 3273
imp 3077 2335
spec 3348 117 3353
spec 3359 17 3360
mp 1560 3361 1724
mp 1497 3362 1724
subst 1922 0 5 3358 3363
mp 1600 1724 3364
intro 3365
mp 2740 3345 3366
intro 3367
dne 3368
intro 3369
intro 3370
gen 3371
gen 3372
gen 3373
gen 3374
gen 3375
gen 3376
mp 1608 2739 3377
intro 3378
mp 1404 1724 1724
intro 3380
mp 1425 1724 1724
intro 3382
intro 3383
mp 1427 1724 3384
intro 3385
dne 3386
mp 1425 3381 3387
intro 3388
mp 1413 1724 1724
intro 3390
intro 3391
mp 1427 1724 3392
intro 3393
dne 3394
mp 1413 3389 3395
intro 3396
mp 1428 1724 1724
intro 3398
intro 3399
mp 1430 1724 3400
intro 3401
dne 3402
mp 1428 3397 3403
intro 3404
mp 1407 1724 1724
intro 3406
intro 3407
mp 1430 1724 3408
intro 3409
dne 3410
mp 1407 3405 3411
intro 3412
mp 1431 1724 1724
intro 3414
intro 3415
mp 1433 1724 3416
intro 3417
dne 3418
mp 1431 3413 3419
intro 3420
mp 1406 1724 1724
intro 3422
intro 3423
mp 1433 1724 3424
intro 3425
dne 3426
mp 1406 3421 3427
intro 3428
mp 1434 3429 1724
intro 3430
intro 3431
gen 3432
gen 3433
gen 3434
gen 3435
mp 1492 3379 3436
intro 3437
mp 1458 1724 2686
intro 3439
mp 1474 1724 1724
intro 3441
intro 3442
mp 1476 1724 3443
intro 3444
dne 3445
mp 1474 3440 3446
intro 3447
mp 1466 1724 1724
intro 3449
intro 3450
mp 1476 1724 3451
intro 3452
dne 3453
mp 1466 3448 3454
intro 3455
mp 1477 1724 1724
intro 3457
intro 3458
mp 1479 1724 3459
intro 3460
dne 3461
mp 1477 3456 3462
intro 3463
mp 1459 1724 1724
intro 3465
intro 3466
mp 1479 1724 3467
intro 3468
dne 3469
mp 1459 3464 3470
intro 3471
mp 1480 1724 1724
intro 3473
intro 3474
mp 1482 1724 3475
intro 3476
dne 3477
mp 1480 3472 3478
intro 3479
mp 1457 1724 1724
intro 3481
intro 3482
mp 1482 1724 3483
intro 3484
dne 3485
mp 1457 3480 3486
intro 3487
mp 1483 3488 1724
intro 3489
gen 3490
gen 3491
gen 3492
mp 1487 3438 3493
intro 3494
spec 572 5 1724
imp 1368 1370
imp 1560 3497
= 1369 589
imp 3499 89
imp 2389 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 2401 3258
imp 2400 3506
imp 3507 89
imp 3505 3508
imp 3509 89
imp 3510 89
imp 2337 3511
imp 3512 89
imp 3513 89
imp 2335 3514
imp 3515 89
imp 1531 1577
imp 3516 3517
all 3518
imp 2465 1223
imp 2467 1223
imp 1170 2485
all 3522
all 3523
imp 3524 1357
imp 3525 89
imp 3526 89
imp 252 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
= 1369 596
imp 3536 89
imp 3535 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
= 2512 17
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 2511 3547
imp 2510 3548
imp 3549 89
imp 3542 3550
imp 3551 89
imp 3552 89
imp 3521 3553
imp 3554 89
imp 3555 89
imp 3520 3556
imp 3557 89
imp 2433 2434
imp 3558 3559
all 3560
all 3561
imp 2577 1223
imp 1170 2595
all 3564
all 3565
imp 3566 1357
imp 3567 89
imp 3568 89
imp 252 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 1371
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
= 2619 17
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 1377 3587
imp 2618 3588
imp 3589 89
imp 3582 3590
imp 3591 89
imp 3592 89
imp 1341 3593
imp 3594 89
imp 3595 89
imp 3563 3596
imp 3597 89
imp 2544 1270
imp 3598 3599
all 3600
all 3601
all 3602
spec 1399 132 1724
spec 3603 117 3604
spec 3562 17 3605
spec 3519 5 3606
spec 3498 1 3607
mp 1393 3608 1724
mp 1214 3609 1724
mp 1270 3496 3610
intro 3611
intro 3612
gen 3613
intro 3614
gen 3615
gen 3616
gen 3617
gen 3618
mp 1452 3495 3619
intro 3620
mp 1417 1724 1724
mp 1224 3622 1724
intro 3623
mp 1425 3624 3387
intro 3625
mp 1413 3626 3395
intro 3627
mp 1428 3628 3403
intro 3629
mp 1407 3630 3411
intro 3631
mp 1431 3632 3419
intro 3633
mp 1406 3634 3427
intro 3635
mp 1434 3636 1724
intro 3637
intro 3638
intro 3639
gen 3640
gen 3641
gen 3642
gen 3643
mp 1445 3621 3644
intro 3645
intro 3610
gen 3647
intro 3648
gen 3649
gen 3650
gen 3651
gen 3652
mp 1440 3646 3653
intro 3654
* 5 17
= 3656 132
imp 1344 1189
imp 3658 89
imp 3659 89
imp 252 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
= 639 1288
imp 3669 89
all 3670
imp 3671 89
+ 1293 132
= 17 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3672 3678
imp 3679 89
imp 3680 89
imp 1520 3681
imp 3682 89
imp 3683 89
imp 252 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 1531 109
imp 3692 3693
= 639 2364
imp 3695 89
all 3696
imp 3697 89
+ 2369 132
= 17 3699
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 3698 3704
imp 3705 89
imp 3706 89
imp 2361 3707
imp 3708 89
imp 3709 89
imp 252 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 2389 109
imp 3718 3719
all 3720
imp 2533 1072
imp 3722 89
imp 3723 89
imp 252 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 2544 109
imp 3732 3733
all 3734
all 3735
spec 1088 272 1724
spec 3736 117 3737
spec 3721 1 3738
spec 3694 5 3739
mp 1368 3740 1724
mp 3668 3741 1724
subst 1532 1 5 3742 1724
intro 3743
mp 1370 1724 1724
intro 3745
intro 3746
mp 1372 1724 3747
intro 3748
dne 3749
mp 1370 3744 3750
intro 3751
mp 1368 1724 1724
intro 3753
intro 3754
mp 1372 1724 3755
intro 3756
dne 3757
mp 1368 3752 3758
intro 3759
mp 1373 3760 1724
mp 3657 1724 3761
intro 3762
gen 3763
mp 1375 1724 3764
intro 3765
dne 3766
intro 3767
mp 1384 1724 1724
intro 3769
intro 3770
mp 1386 1724 3771
intro 3772
dne 3773
mp 1384 3768 3774
intro 3775
mp 1376 1724 1724
intro 3777
intro 3778
mp 1386 1724 3779
intro 3780
dne 3781
mp 1376 3776 3782
intro 3783
mp 1387 1724 1724
intro 3785
intro 3786
mp 1389 1724 3787
intro 3788
dne 3789
mp 1387 3784 3790
intro 3791
mp 1341 1724 1724
intro 3793
intro 3794
mp 1389 1724 3795
intro 3796
dne 3797
mp 1341 3792 3798
intro 3799
mp 1390 1724 1724
intro 3801
intro 3802
mp 1392 1724 3803
intro 3804
dne 3805
mp 1390 3800 3806
intro 3807
mp 1339 1724 1724
intro 3809
intro 3810
mp 1392 1724 3811
intro 3812
dne 3813
mp 1339 3808 3814
intro 3815
mp 1393 3816 1724
intro 3817
intro 3818
gen 3819
gen 3820
gen 3821
gen 3822
gen 3823
mp 1400 3655 3824
intro 3825
imp 1269 89
all 3827
imp 760 1517
all 3829
all 3830
imp 3831 854
imp 3832 89
imp 3833 89
imp 252 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
spec 912 132 1724
spec 3845 5 3846
imp 2341 1517
all 3848
all 3849
imp 3850 2378
imp 3851 89
imp 3852 89
imp 252 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 760 2358
all 3864
all 3865
imp 3866 854
imp 3867 89
imp 3868 89
imp 252 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
spec 912 272 1724
spec 3880 132 3881
* 17 596
* 3883 1
= 3884 272
imp 3885 89
all 3886
imp 3887 89
* 17 117
= 3884 3889
imp 3890 89
all 3891
imp 3892 89
imp 1405 89
* 117 767
* 3895 1
= 3896 153
imp 3897 89
all 3898
imp 3899 89
imp 3900 2555
imp 1224 3901
* 151 1
= 3903 2008
imp 3904 89
all 3905
imp 3906 89
imp 3907 917
imp 1377 3908
all 3909
spec 1233 5 1724
spec 3910 589 3911
spec 3902 17 3912
= 272 1
subst 1624 5 0 1724 3273
spec 49 17 1724
subst 3276 0 5 3915 3916
= 1 3889
refl 3656
law 3919
subst 3918 3656 132 1724 3920
subst 3914 3656 0 3917 3921
mp 1499 1724 3922
intro 3923
mp 3894 3913 3924
= 3896 5
imp 3926 89
all 3927
imp 3928 89
subst 3929 132 3656 3921 1724
mp 3893 3925 3930
mp 2405 1724 3931
intro 3932
= 3884 5
imp 3934 89
all 3935
imp 3936 89
= 3896 17
imp 3938 89
all 3939
imp 3940 89
imp 917 3929
imp 3941 3942
* 132 800
* 3944 1
= 3945 17
imp 3946 89
all 3947
imp 3948 89
= 3945 5
imp 3950 89
all 3951
imp 3952 89
imp 917 3953
imp 3949 3954
all 3955
spec 925 927 1724
spec 3956 1 3957
spec 3943 132 3958
= 174 2362
imp 3960 89
all 3961
imp 3962 89
imp 3963 1517
all 3964
all 3965
s 3944
+ 3967 1
s 866
* 3969 5
s 3970
= 3968 3971
imp 3972 89
all 3973
imp 3974 89
* 1 3971
+ 3976 3944
= 17 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3975 3982
imp 3983 89
imp 3984 89
imp 3966 3985
imp 3986 89
imp 3987 89
imp 252 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
= 639 589
imp 3997 89
all 3998
imp 3999 89
+ 640 1
= 4001 596
imp 4002 89
all 4003
imp 4004 89
= 174 2809
imp 4006 89
all 4007
imp 4008 89
imp 4009 2358
all 4010
all 4011
* 272 1239
s 4013
+ 4014 1
s 1286
* 4016 5
s 4017
= 4015 4018
imp 4019 89
all 4020
imp 4021 89
* 1 4018
+ 4023 4013
= 17 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4022 4029
imp 4030 89
imp 4031 89
imp 4012 4032
imp 4033 89
imp 4034 89
imp 252 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 2805 2358
all 4044
all 4045
imp 4046 2825
imp 4047 89
imp 4048 89
imp 252 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 3929
imp 4043 4058
imp 4005 4059
+ 866 1
= 4061 767
imp 4062 89
all 4063
imp 4064 89
= 174 2866
imp 4066 89
all 4067
imp 4068 89
imp 4069 2485
all 4070
all 4071
s 2362
* 4073 5
s 4074
= 639 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 132
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
imp 4088 89
imp 4072 4089
imp 4090 89
imp 4091 89
imp 252 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 2862 2485
all 4101
all 4102
imp 4103 2882
imp 4104 89
imp 4105 89
imp 252 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 917
imp 4100 4115
imp 4065 4116
all 4117
+ 1286 1
= 4119 117
imp 4120 89
all 4121
imp 4122 89
s 1501
= 174 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 2595
all 4129
all 4130
s 2809
* 4132 5
s 4133
= 639 4134
imp 4135 89
all 4136
imp 4137 89
* 1 4134
+ 4139 132
= 17 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4138 4145
imp 4146 89
imp 4147 89
imp 4131 4148
imp 4149 89
imp 4150 89
imp 252 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 2650 917
imp 4159 4160
imp 4123 4161
all 4162
all 4163
imp 1170 2931
all 4165
all 4166
imp 4167 1189
imp 4168 89
imp 4169 89
imp 252 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 2945 917
imp 4178 4179
imp 137 4180
all 4181
all 4182
all 4183
spec 1221 589 1724
spec 4184 376 4185
spec 4164 272 4186
spec 4118 927 4187
spec 4060 1 4188
= 1493 132
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
spec 2996 117 2997
mp 4194 4195 1724
mp 4000 4189 4196
imp 1170 1517
all 4198
all 4199
imp 4200 1189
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
imp 1282 2358
all 4212
all 4213
imp 4214 1302
imp 4215 89
imp 4216 89
imp 252 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
* 117 1239
s 4226
+ 4227 1
= 4228 4018
imp 4229 89
all 4230
imp 4231 89
+ 4023 4226
= 17 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 4240 89
imp 4012 4241
imp 4242 89
imp 4243 89
imp 252 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4225 4252
imp 760 2485
all 4254
all 4255
imp 4256 854
imp 4257 89
imp 4258 89
imp 252 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 870 2485
all 4268
all 4269
* 117 1501
s 4271
+ 4272 1
= 4273 879
imp 4274 89
all 4275
imp 4276 89
+ 884 4271
= 17 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4277 4283
imp 4284 89
imp 4285 89
imp 4270 4286
imp 4287 89
imp 4288 89
imp 252 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4267 4297
all 4298
spec 907 589 1724
spec 4299 117 4300
spec 4253 5 4301
mp 4211 4302 1724
mp 3996 4197 4303
mp 3861 4304 1724
mp 3937 3959 4305
imp 4057 2756
spec 4307 1 1724
mp 3861 4308 1724
mp 445 4306 4309
mp 3888 3933 4310
intro 4311
imp 4225 1532
spec 4313 5 1724
mp 4211 4314 1724
mp 3657 4312 4315
mp 89 1724 4316
intro 4317
gen 4318
mp 3863 3882 4319
intro 4320
dne 4321
mp 89 1724 4322
intro 4323
gen 4324
mp 3828 3847 4325
intro 4326
dne 4327
intro 4328
dne 4329
intro 4330
mp 1320 1724 4331
imp 4200 1357
imp 4333 89
imp 4334 89
imp 252 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
spec 3880 17 3881
= 70 272
imp 4347 89
all 4348
imp 4349 89
imp 917 1422
imp 1771 4351
all 4352
spec 925 5 1724
spec 4353 1 4354
spec 923 132 4355
imp 3850 3707
imp 4357 89
imp 4358 89
imp 252 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
= 2027 272
imp 4368 89
all 4369
imp 4370 89
= 4001 2811
imp 4372 89
all 4373
imp 4374 89
+ 2816 272
= 17 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4375 4381
imp 4382 89
imp 4383 89
imp 4046 4384
imp 4385 89
imp 4386 89
imp 252 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4225 921
imp 4395 4396
imp 4371 4397
= 2042 589
imp 4399 89
all 4400
imp 4401 89
= 639 2868
imp 4403 89
all 4404
imp 4405 89
+ 2873 132
= 17 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4406 4412
imp 4413 89
imp 4414 89
imp 4103 4415
imp 4416 89
imp 4417 89
imp 252 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 2341 2485
all 4427
all 4428
imp 4429 2378
imp 4430 89
imp 4431 89
imp 252 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 917
imp 4426 4441
imp 4402 4442
all 4443
= 2573 117
imp 4445 89
all 4446
imp 4447 89
= 174 2469
imp 4449 89
all 4450
imp 4451 89
imp 4452 2595
all 4453
all 4454
* 4124 5
s 4456
= 639 4457
imp 4458 89
all 4459
imp 4460 89
* 1 4457
+ 4462 132
= 17 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4461 4468
imp 4469 89
imp 4470 89
imp 4455 4471
imp 4472 89
imp 4473 89
imp 252 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 4160
imp 4448 4483
all 4484
all 4485
spec 4184 272 4185
spec 4486 117 4487
spec 4444 5 4488
spec 4398 1 4489
mp 4193 4490 1724
mp 4367 4491 1724
mp 4343 4492 1724
mp 917 4356 4493
spec 443 17 1724
spec 4313 1 1724
mp 4343 4496 1724
mp 1370 4495 4497
intro 4498
mp 445 4494 4499
mp 4350 1724 4500
intro 4501
gen 4502
mp 4345 4346 4503
intro 4504
dne 4505
intro 4506
gen 4507
intro 4508
mp 1321 4332 4509
intro 4510
intro 4511
intro 4512
intro 4513
intro 4514
gen 4515
gen 4516
gen 4517
gen 4518
gen 4519
mp 1333 3826 4520
intro 4521
spec 333 1 1724
= 132 198
imp 4524 89
all 4525
spec 203 117 1724
mp 1377 4527 1724
= 153 17
* 153 198
= 4530 225
* 151 198
* 117 198
= 4532 4533
= 151 117
imp 4534 4535
* 1128 198
= 4537 226
= 1128 5
imp 4538 4539
all 4540
spec 234 153 1724
spec 4541 17 4542
spec 4536 1 4543
= 3903 331
* 151 272
= 4546 1
* 132 117
* 4548 5
* 17 132
* 272 132
* 4551 17
= 4552 1
* 1 272
= 1273 4554
spec 66 132 1724
spec 4555 17 4556
subst 4553 151 4550 4557 1724
* 117 132
* 5 4559
= 1 4552
* 4559 5
* 132 272
* 4563 17
= 4564 1
* 5 132
* 117 4566
* 17 272
* 132 4568
= 4569 1
* 5 117
* 4571 132
* 4550 1
* 17 1418
= 4573 4574
* 153 1
* 117 59
= 4576 4577
all 4578
spec 86 5 1724
spec 4579 117 4580
spec 4575 132 4581
* 153 132
= 4546 4554
= 1418 3312
spec 66 117 1724
spec 4585 5 4586
refl 4583
law 4588
subst 4584 153 4571 4587 4589
= 1 4546
* 132 70
= 3903 4592
* 1938 1
* 272 59
= 4594 4595
all 4596
spec 86 117 1724
spec 4597 5 4598
spec 4593 132 4599
subst 4591 4583 4567 4600 4589
subst 4570 4583 4572 4590 4601
subst 4570 4572 4560 4582 4602
* 117 2008
* 132 1973
= 4605 1418
spec 4555 5 4556
refl 4604
law 4608
subst 4606 2008 4566 4607 4609
* 4563 1
* 132 1273
= 4611 4612
spec 4597 132 4598
spec 4613 5 4614
subst 4565 4604 4567 4610 4615
subst 4565 4567 4560 4603 4616
= 4552 1369
spec 4555 117 4556
refl 4549
law 4620
subst 4618 4548 4559 4619 4621
subst 4553 4562 4560 4617 4622
subst 4561 4549 4560 4623 4621
subst 4547 4572 4560 4582 4590
subst 4547 4560 4549 4624 4625
subst 4547 4549 4550 4558 4626
subst 4545 132 198 1724 4627
mp 4531 4544 4628
mp 4529 1724 4629
intro 4630
gen 4631
mp 4526 4528 4632
intro 4633
dne 4634
mp 914 4523 4635
intro 4636
mp 335 1724 4637
intro 4638
gen 4639
mp 1228 1724 4640
intro 4641
dne 4642
intro 4643
intro 4644
gen 4645
gen 4646
gen 4647
mp 1234 4522 4648
intro 4649
spec 3880 1 3881
= 4001 1288
imp 4652 89
all 4653
imp 4654 89
+ 1293 272
= 17 4656
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 4655 4661
imp 4662 89
imp 4663 89
imp 1520 4664
imp 4665 89
imp 4666 89
imp 252 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
s 1983
+ 4676 1
= 4677 1288
imp 4678 89
all 4679
imp 4680 89
+ 1293 1983
= 17 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4681 4687
imp 4688 89
imp 4689 89
imp 1520 4690
imp 4691 89
imp 4692 89
imp 252 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
* 596 132
s 4702
+ 4703 1
= 4704 2364
imp 4705 89
all 4706
imp 4707 89
+ 2369 4702
= 17 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4708 4714
imp 4715 89
imp 4716 89
imp 2361 4717
imp 4718 89
imp 4719 89
imp 252 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
= 2008 1
imp 2389 4729
imp 4728 4730
= 639 2811
imp 4732 89
all 4733
imp 4734 89
+ 2816 132
= 17 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 4735 4741
imp 4742 89
imp 4743 89
imp 2808 4744
imp 4745 89
imp 4746 89
imp 252 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 2836 109
imp 4755 4756
all 4757
imp 2639 1072
imp 4759 89
imp 4760 89
imp 252 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 2650 109
imp 4769 4770
all 4771
all 4772
spec 1088 589 1724
spec 4773 132 4774
spec 4758 331 4775
spec 4731 17 4776
imp 588 2358
all 4778
all 4779
* 376 5
s 4781
= 4704 4782
imp 4783 89
all 4784
imp 4785 89
* 1 4782
+ 4787 4702
= 17 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4786 4793
imp 4794 89
imp 4795 89
imp 4780 4796
imp 4797 89
imp 4798 89
imp 252 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
+ 1501 596
= 174 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 2358
all 4813
all 4814
s 1995
+ 4816 1
+ 800 272
s 4818
* 4819 5
s 4820
= 4817 4821
imp 4822 89
all 4823
imp 4824 89
* 1 4821
+ 4826 1995
= 17 4827
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 4825 4832
imp 4833 89
imp 4834 89
imp 4815 4835
imp 4836 89
imp 4837 89
imp 252 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 2433 4846
+ 2342 589
= 174 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 2485
all 4853
all 4854
* 767 117
s 4856
+ 4857 1
+ 1239 132
s 4859
* 4860 5
s 4861
= 4858 4862
imp 4863 89
all 4864
imp 4865 89
* 1 4862
+ 4867 4856
= 17 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4866 4873
imp 4874 89
imp 4875 89
imp 4855 4876
imp 4877 89
imp 4878 89
imp 252 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4267 4887
all 4888
= 4061 2364
imp 4890 89
all 4891
imp 4892 89
+ 2369 589
= 17 4894
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 4893 4899
imp 4900 89
imp 4901 89
imp 3850 4902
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
imp 760 2595
all 4914
all 4915
imp 4916 854
imp 4917 89
imp 4918 89
imp 252 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
+ 2469 589
= 174 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 2595
all 4933
all 4934
+ 1501 132
s 4936
* 4937 5
s 4938
= 1130 4939
imp 4940 89
all 4941
imp 4942 89
* 1 4939
+ 4944 1128
= 17 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4943 4950
imp 4951 89
imp 4952 89
imp 4935 4953
imp 4954 89
imp 4955 89
imp 252 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4927 4964
all 4965
all 4966
imp 4057 4967
imp 760 2931
all 4969
all 4970
imp 4971 854
imp 4972 89
imp 4973 89
imp 252 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 1124 2931
all 4983
all 4984
imp 4985 1148
imp 4986 89
imp 4987 89
imp 252 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4982 4996
all 4997
all 4998
imp 4267 4999
all 5000
spec 1165 589 1724
spec 5001 272 5002
spec 4968 117 5003
mp 4913 5004 1724
spec 4889 5 5005
spec 4847 1 5006
mp 3842 5007 1724
subst 4807 552 132 1724 5008
mp 4701 4777 5009
mp 4675 5010 1724
= 331 331
= 1418 2008
imp 5013 89
spec 5014 1 1724
refl 331
law 5016
mp 5012 5015 5017
intro 5018
subst 1277 331 17 5011 5019
mp 2284 1724 5020
intro 5021
gen 5022
mp 3844 4651 5023
intro 5024
dne 5025
mp 335 1724 5026
intro 5027
gen 5028
mp 136 1724 5029
intro 5030
dne 5031
intro 5032
intro 5033
intro 5034
gen 5035
gen 5036
gen 5037
gen 5038
gen 5039
mp 1222 4650 5040
intro 5041
imp 870 1105
all 5043
all 5044
imp 5045 986
imp 5046 89
imp 5047 89
imp 252 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
+ 767 866
= 174 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 1105
all 5062
all 5063
+ 589 638
s 5065
* 5066 5
s 5067
= 1130 5068
imp 5069 89
all 5070
imp 5071 89
* 1 5068
+ 5073 1128
= 17 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5072 5079
imp 5080 89
imp 5081 89
imp 5064 5082
imp 5083 89
imp 5084 89
imp 252 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5056 5093
all 5094
imp 1161 5095
all 5096
imp 2692 958
imp 5098 89
imp 5099 89
imp 252 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
+ 596 0
= 174 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 1017
all 5114
all 5115
s 4548
+ 5117 1
+ 272 0
s 5119
* 5120 5
s 5121
= 5118 5122
imp 5123 89
all 5124
imp 5125 89
* 1 5122
+ 5127 4548
= 17 5128
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
imp 5126 5133
imp 5134 89
imp 5135 89
imp 5116 5136
imp 5137 89
imp 5138 89
imp 252 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5108 5147
all 5148
ind 1161
+ 767 0
= 174 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 1105
all 5156
all 5157
+ 589 0
s 5159
* 5160 5
s 5161
= 742 5162
imp 5163 89
all 5164
imp 5165 89
* 1 5162
+ 5167 117
= 17 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 5166 5173
imp 5174 89
imp 5175 89
imp 5158 5176
imp 5177 89
imp 5178 89
imp 252 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
= 1 69
= 70 17
= 1 5
imp 2273 970
spec 972 117 1724
spec 5191 1 5192
mp 5108 5193 1724
refl 1
law 5195
subst 5190 1 51 5194 5196
spec 53 5 1724
subst 5189 51 1 5197 5198
refl 59
law 5200
subst 5188 59 5 5199 5201
imp 588 1105
all 5203
all 5204
= 4001 4782
imp 5206 89
all 5207
imp 5208 89
+ 4787 272
= 17 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5209 5215
imp 5216 89
imp 5217 89
imp 5205 5218
imp 5219 89
imp 5220 89
imp 252 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
+ 17 0
+ 117 0
= 1 5231
add0 17
law 5233
refl 5230
law 5235
subst 5232 5230 17 5234 5236
subst 5229 17 5230 5237 1724
subst 5187 5 59 5202 5238
intro 5239
gen 5240
mp 5149 5150 5241
= 5 4554
imp 5243 89
imp 1269 5244
imp 5245 89
imp 5246 89
all 5247
= 174 1286
imp 5249 89
all 5250
imp 5251 89
imp 5252 1255
all 5253
all 5254
s 640
* 5256 5
s 5257
= 742 5258
imp 5259 89
all 5260
imp 5261 89
* 1 5258
+ 5263 117
= 17 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5262 5269
imp 5270 89
imp 5271 89
imp 5255 5272
imp 5273 89
imp 5274 89
imp 252 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
* 1 589
= 5 5284
imp 5285 89
imp 4343 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5283 5291
imp 870 1517
all 5293
all 5294
imp 5295 986
imp 5296 89
imp 5297 89
imp 252 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
* 1 596
= 5 5307
imp 5308 89
imp 2433 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5306 5314
all 5315
spec 1058 132 1724
spec 5316 5 5317
spec 5292 1 5318
mp 5056 5319 1724
+ 800 1286
= 174 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 1255
all 5326
all 5327
s 1693
+ 5329 1
+ 596 640
s 5331
* 5332 5
s 5333
= 5330 5334
imp 5335 89
all 5336
imp 5337 89
* 1 5334
+ 5339 1693
= 17 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 5338 5345
imp 5346 89
imp 5347 89
imp 5328 5348
imp 5349 89
imp 5350 89
imp 252 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
+ 1239 2362
= 174 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 1517
all 5365
all 5366
s 5057
* 5368 5
s 5369
= 742 5370
imp 5371 89
all 5372
imp 5373 89
* 1 5370
+ 5375 117
= 17 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 5374 5381
imp 5382 89
imp 5383 89
imp 5367 5384
imp 5385 89
imp 5386 89
imp 252 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
* 331 272
* 2008 589
= 5397 1
* 117 4554
* 132 927
= 5400 1418
subst 1624 5 4554 1724 3273
refl 5399
law 5403
subst 5401 4554 5 5402 5404
* 1 874
= 1 5400
= 5400 1
* 1048 272
* 4566 1
* 5 1418
= 5410 5411
spec 86 1 1724
spec 85 117 5413
spec 5412 272 5414
= 5397 5284
spec 4585 1 4586
refl 5396
law 5418
subst 5416 331 1048 5417 5419
= 1 5397
* 2008 1
* 132 59
= 5422 5423
spec 4597 1 4598
spec 5424 272 5425
subst 5421 5396 5399 5426 5419
subst 5408 5396 5409 5420 5427
subst 5408 5409 5406 5415 5428
subst 5407 5399 5406 5429 5404
subst 5398 5409 5406 5415 5420
subst 5398 5406 5399 5430 5431
subst 5398 5399 153 5405 5432
imp 588 1517
all 5434
all 5435
* 4702 800
s 5437
+ 5438 1
= 5439 4782
imp 5440 89
all 5441
imp 5442 89
+ 4787 5437
= 17 5444
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 5443 5449
imp 5450 89
imp 5451 89
imp 5436 5452
imp 5453 89
imp 5454 89
imp 252 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
s 138
+ 132 173
+ 272 117
s 5466
= 5467 1
+ 17 132
+ 51 5469
+ 272 376
= 1 5471
= 5471 1
+ 51 17
+ 132 5474
+ 51 117
+ 272 5476
= 5477 1
+ 51 138
+ 51 5466
= 5480 309
+ 1 272
= 1334 5482
spec 15 132 1724
spec 5483 17 5484
refl 5479
law 5486
subst 5481 138 5469 5485 5487
+ 272 309
+ 51 1334
= 5489 5490
+ 589 8
+ 5 1493
= 5492 5493
all 5494
spec 34 132 1724
spec 5495 51 5496
spec 5491 17 5497
subst 5478 5479 5470 5488 5498
= 5471 1334
= 376 1
+ 17 51
+ 1 117
= 118 5503
spec 15 17 1724
spec 5504 51 5505
+ 117 51
= 1 5507
= 5507 1
s 5230
s 5231
= 5511 198
refl 5510
law 5513
subst 5512 5230 17 5234 5514
addS 17 0
law 5516
subst 5509 5510 173 5515 5517
refl 5502
law 5519
subst 5508 5502 173 5518 5520
subst 5501 5502 5474 5506 5521
refl 5465
law 5523
subst 5500 173 5474 5522 5524
subst 5473 5475 5470 5499 5525
subst 5472 5465 5470 5526 5524
+ 5469 51
+ 117 272
+ 5529 51
= 5530 1
+ 51 132
+ 17 5532
+ 117 309
+ 51 118
= 5534 5535
+ 132 8
+ 5 133
= 5537 5538
all 5539
spec 34 17 1724
spec 5540 51 5541
spec 5536 132 5542
+ 132 51
+ 17 5544
+ 272 51
+ 117 5546
= 5547 118
spec 5483 51 5484
refl 5545
law 5550
subst 5548 5544 5532 5549 5551
+ 5529 1
+ 117 1334
= 5553 5554
= 1806 5537
all 5556
spec 23 17 1724
spec 5557 132 5558
spec 5555 51 5559
subst 5531 5545 5533 5552 5560
subst 5531 5533 5470 5543 5561
s 5469
= 1 5530
+ 5469 0
s 5565
+ 5529 0
s 5567
= 5568 198
add0 5469
law 5570
refl 5566
law 5572
subst 5569 5565 5469 5571 5573
addS 5469 0
law 5575
subst 5531 5566 5563 5574 5576
refl 5528
law 5578
subst 5564 5528 5563 5577 5579
= 5467 198
refl 5464
law 5582
subst 5581 138 5469 5485 5583
subst 5468 5563 5528 5580 5584
subst 5468 5528 5470 5562 5585
subst 5468 5470 5465 5527 5586
+ 800 596
= 174 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 1255
all 5593
all 5594
+ 596 272
s 5596
* 5597 5
s 5598
= 4677 5599
imp 5600 89
all 5601
imp 5602 89
* 1 5599
+ 5604 1983
= 17 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5603 5610
imp 5611 89
imp 5612 89
imp 5595 5613
imp 5614 89
imp 5615 89
imp 252 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
+ 1239 767
= 174 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 1517
all 5630
all 5631
s 1120
* 5633 5
s 5634
= 742 5635
imp 5636 89
all 5637
imp 5638 89
* 1 5635
+ 5640 117
= 17 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5639 5646
imp 5647 89
imp 5648 89
imp 5632 5649
imp 5650 89
imp 5651 89
imp 252 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
s 5625
= 174 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 1517
all 5666
all 5667
* 117 800
s 5669
+ 5670 1
s 5633
* 5672 5
s 5673
= 5671 5674
imp 5675 89
all 5676
imp 5677 89
* 1 5674
+ 5679 5669
= 17 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5678 5685
imp 5686 89
imp 5687 89
imp 5668 5688
imp 5689 89
imp 5690 89
imp 252 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5660 5699
imp 870 2358
all 5701
all 5702
= 4228 879
imp 5704 89
all 5705
imp 5706 89
+ 884 4226
= 17 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5707 5713
imp 5714 89
imp 5715 89
imp 5703 5716
imp 5717 89
imp 5718 89
imp 252 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 3877 5727
all 5728
spec 907 272 1724
spec 5729 138 5730
spec 5700 331 5731
= 4817 5635
imp 5733 89
all 5734
imp 5735 89
+ 5640 1995
= 17 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5736 5742
imp 5743 89
imp 5744 89
imp 5632 5745
imp 5746 89
imp 5747 89
imp 252 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 4343 5756
spec 5757 1 1724
mp 1269 5758 1724
mp 5624 5732 5759
subst 5463 5464 5465 5587 5760
subst 5395 5396 153 5433 5761
intro 5762
mp 5243 1724 1724
intro 5764
intro 5765
mp 5245 1724 5766
intro 5767
dne 5768
mp 5243 5763 5769
intro 5770
mp 1269 1724 1724
intro 5772
intro 5773
mp 5245 1724 5774
intro 5775
dne 5776
mp 1269 5771 5777
intro 5778
mp 5246 5779 1724
mp 5359 1724 5780
intro 5781
gen 5782
mp 5248 5320 5783
intro 5784
dne 5785
intro 5786
gen 5787
intro 5788
gen 5789
mp 5097 5242 5790
intro 5791
gen 5792
gen 5793
gen 5794
mp 1166 5042 5795
intro 5796
imp 5252 1017
all 5798
all 5799
= 639 5258
imp 5801 89
all 5802
imp 5803 89
+ 5263 132
= 17 5805
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 5804 5810
imp 5811 89
imp 5812 89
imp 5800 5813
imp 5814 89
imp 5815 89
imp 252 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5800 5272
imp 5825 89
imp 5826 89
imp 252 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 109
imp 5824 5836
all 5837
all 5838
imp 1087 5839
all 5840
imp 256 850
all 5842
all 5843
= 639 239
imp 5845 89
all 5846
imp 5847 89
+ 244 132
= 17 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5848 5854
imp 5855 89
imp 5856 89
imp 5844 5857
imp 5858 89
imp 5859 89
imp 252 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5844 958
imp 5869 89
imp 5870 89
imp 252 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 109
imp 5868 5880
all 5881
all 5882
ind 1087
= 17 1
imp 5108 970
spec 972 17 1724
spec 5886 1 5887
mp 5879 5888 1724
subst 5190 1 51 5889 5196
spec 5886 5 5887
mp 5868 5891 1724
subst 5885 51 1 5890 5892
intro 5893
intro 5894
gen 5895
gen 5896
mp 5883 5884 5897
imp 1173 1357
imp 5899 89
imp 5900 89
imp 252 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
= 17 3312
imp 5910 89
imp 5909 5911
imp 5912 89
imp 5913 89
all 5914
imp 3963 1105
all 5916
all 5917
= 742 3971
imp 5919 89
all 5920
imp 5921 89
+ 3976 117
= 17 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
imp 5922 5928
imp 5929 89
imp 5930 89
imp 5918 5931
imp 5932 89
imp 5933 89
imp 252 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 1313 5244
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5942 5947
imp 870 1255
all 5949
all 5950
imp 5951 986
imp 5952 89
imp 5953 89
imp 252 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 1576 5286
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5962 5967
all 5968
spec 1058 117 1724
spec 5969 17 5970
spec 5948 5 5971
mp 5824 5972 1724
= 17 4554
imp 5974 89
imp 1313 5975
imp 5976 89
imp 5977 89
all 5978
= 639 3971
imp 5980 89
all 5981
imp 5982 89
+ 3976 132
= 17 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 5983 5989
imp 5990 89
imp 5991 89
imp 5918 5992
imp 5993 89
imp 5994 89
imp 252 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 4009 1255
all 6004
all 6005
= 742 4018
imp 6007 89
all 6008
imp 6009 89
+ 4023 117
= 17 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6010 6016
imp 6017 89
imp 6018 89
imp 6006 6019
imp 6020 89
imp 6021 89
imp 252 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 3861 5286
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6030 6035
spec 5316 117 5317
spec 6036 5 6037
mp 6003 6038 1724
= 117 17
* 17 589
= 6041 1
mp 5974 1724 1724
intro 6043
intro 6044
mp 5976 1724 6045
intro 6046
dne 6047
subst 1786 17 4554 6048 1788
= 6041 5284
imp 1285 3681
imp 6051 89
imp 6052 89
imp 252 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
= 4001 2364
imp 6062 89
all 6063
imp 6064 89
+ 2369 272
= 17 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6065 6071
imp 6072 89
imp 6073 89
imp 3850 6074
imp 6075 89
imp 6076 89
imp 252 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 3861 5885
imp 6085 6086
imp 4046 4744
imp 6088 89
imp 6089 89
imp 252 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 4057 109
imp 6098 6099
all 6100
spec 6101 5 1724
spec 6087 1 6102
= 117 273
imp 6104 89
imp 6061 6105
mp 6061 1724 1724
intro 6107
intro 6108
mp 6106 1724 6109
intro 6110
dne 6111
mp 6061 6103 6112
mp 1313 1724 1724
intro 6114
intro 6115
mp 5976 1724 6116
intro 6117
dne 6118
mp 1313 6113 6119
refl 273
law 6121
subst 6050 5 1 6120 6122
subst 6042 4554 17 6049 6123
mp 6104 1724 1724
intro 6125
intro 6126
mp 6106 1724 6127
intro 6128
dne 6129
subst 1922 273 17 6124 6130
mp 6040 1724 6131
intro 6132
gen 6133
mp 5979 6039 6134
intro 6135
dne 6136
mp 37 1724 6137
intro 6138
gen 6139
mp 5915 5973 6140
intro 6141
dne 6142
intro 6143
intro 6144
gen 6145
gen 6146
intro 6147
gen 6148
mp 5841 5898 6149
gen 6150
mp 1089 5797 6151
intro 6152
imp 5915 89
= 117 4554
imp 6155 89
imp 1313 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
* 640 17
s 6162
= 7 6163
imp 6164 89
all 6165
imp 6166 89
* 1 6163
+ 6168 5
= 117 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6167 6174
imp 6175 89
imp 6176 89
all 6177
= 272 264
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 262 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
all 6188
spec 413 5 1724
spec 6189 1 6190
spec 411 117 6191
= 132 5284
imp 6193 89
imp 3861 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
spec 6197 1 1724
= 132 245
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 243 6205
imp 6206 89
= 589 264
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 262 6212
imp 6213 89
= 589 1097
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 1096 6219
imp 6220 89
imp 6214 6221
imp 1170 6222
all 6223
all 6224
= 174 1175
imp 6226 89
all 6227
imp 6228 89
+ 1180 17
= 132 6230
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 6229 6235
imp 6236 89
imp 6237 89
imp 6225 6238
imp 6239 89
imp 6240 89
imp 6207 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
spec 1311 17 1724
s 2704
= 237 6248
imp 6249 89
all 6250
imp 6251 89
* 1 6248
+ 6253 51
= 117 6254
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6252 6259
imp 6260 89
* 276 132
s 6262
= 1004 6263
imp 6264 89
all 6265
imp 6266 89
* 1 6263
+ 6268 1002
= 272 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6267 6274
imp 6275 89
imp 824 6276
imp 1001 6277
all 6278
all 6279
imp 6280 6177
imp 6281 89
imp 6282 89
imp 6261 6283
imp 6284 89
spec 6244 5 1724
mp 6261 1724 1724
= 742 2362
imp 6288 89
all 6289
imp 6290 89
= 7 461
imp 6292 89
all 6293
imp 6294 89
* 1 461
+ 6296 5
= 589 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6295 6302
imp 6303 89
s 376
* 6305 272
s 6306
= 1092 6307
imp 6308 89
all 6309
imp 6310 89
* 1 6307
+ 6312 1090
= 589 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6311 6318
imp 6319 89
imp 6304 6320
imp 6291 6321
* 276 589
s 6323
= 1242 6324
imp 6325 89
all 6326
imp 6327 89
* 1 6324
+ 6329 1240
= 596 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6328 6335
imp 6336 89
imp 605 6337
imp 4009 6338
all 6339
spec 6340 5 1724
spec 6322 1 6341
= 2027 1286
imp 6343 89
all 6344
imp 6345 89
= 742 767
imp 6347 89
all 6348
imp 6349 89
= 2042 5
imp 6351 89
all 6352
imp 6353 89
= 742 5
imp 6355 89
all 6356
imp 6357 89
imp 6354 6358
imp 6350 6359
= 639 17
imp 6361 89
all 6362
imp 6363 89
= 639 5
imp 6365 89
all 6366
imp 6367 89
imp 113 6368
imp 6364 6369
all 6370
spec 130 6 1724
spec 6371 589 6372
spec 6360 866 6373
mp 1001 6374 1724
spec 107 589 1724
mp 6346 6375 6376
mp 5252 6342 6377
mp 824 6378 1724
intro 6379
intro 6380
gen 6381
gen 6382
mp 6280 1724 6383
mp 6176 6384 1724
intro 6385
mp 6282 6287 6386
intro 6387
mp 6285 6286 6388
intro 6389
mp 6246 6247 6390
intro 6391
mp 1313 1724 6392
* 5256 17
s 6394
= 929 6395
imp 6396 89
all 6397
imp 6398 89
* 1 6395
+ 6400 927
= 117 6401
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
imp 6399 6406
imp 6407 89
= 639 6395
imp 6409 89
all 6410
imp 6411 89
+ 6400 132
= 117 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6412 6418
imp 6419 89
* 3969 117
s 6421
= 4001 6422
imp 6423 89
all 6424
imp 6425 89
* 1 6422
+ 6427 272
= 132 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6426 6433
imp 6434 89
= 7 6422
imp 6436 89
all 6437
imp 6438 89
+ 6427 5
= 132 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6439 6445
imp 6446 89
imp 6447 1922
imp 6435 6448
* 4016 132
s 6450
= 174 6451
imp 6452 89
all 6453
imp 6454 89
* 1 6451
+ 6456 17
= 272 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6455 6462
imp 6463 89
= 7 6451
imp 6465 89
all 6466
imp 6467 89
+ 6456 5
= 272 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6468 6474
imp 6475 89
imp 6476 109
imp 6464 6477
all 6478
= 174 461
imp 6480 89
all 6481
imp 6482 89
+ 6296 17
= 589 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6483 6489
imp 6490 89
imp 6304 109
imp 6491 6492
all 6493
all 6494
= 596 539
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
imp 537 6500
imp 6501 89
= 596 694
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 693 6507
imp 6508 89
imp 6509 109
imp 6502 6510
all 6511
all 6512
all 6513
spec 707 17 1724
spec 6514 5 6515
spec 6495 638 6516
spec 6479 117 6517
spec 6449 4554 6518
mp 6420 6519 1724
= 4001 640
imp 6521 89
all 6522
imp 6523 89
= 4061 866
imp 6525 89
all 6526
imp 6527 89
* 866 117
s 6529
= 7 6530
imp 6531 89
all 6532
imp 6533 89
* 1 6530
+ 6535 5
= 132 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6534 6541
imp 6542 89
= 837 6422
imp 6544 89
all 6545
imp 6546 89
+ 6427 835
= 132 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6547 6553
imp 6554 89
imp 6543 6555
imp 6528 6556
imp 5252 6277
all 6558
spec 6559 132 1724
spec 6557 1 6560
spec 97 638 1724
mp 6524 6561 6562
mp 6176 6563 1724
mp 6408 6520 6564
mp 6155 6393 6565
intro 6566
mp 6158 6200 6567
intro 6568
mp 6199 1724 6569
intro 6570
gen 6571
mp 6178 6192 6572
intro 6573
dne 6574
intro 6575
mp 985 1724 1724
intro 6577
intro 6578
mp 987 1724 6579
intro 6580
dne 6581
mp 985 6576 6582
intro 6583
mp 873 1724 1724
intro 6585
intro 6586
mp 987 1724 6587
intro 6588
dne 6589
mp 873 6584 6590
intro 6591
mp 988 1724 1724
intro 6593
intro 6594
mp 990 1724 6595
intro 6596
dne 6597
mp 988 6592 6598
intro 6599
mp 252 1724 1724
intro 6601
intro 6602
mp 990 1724 6603
intro 6604
dne 6605
mp 252 6600 6606
intro 6607
mp 991 6608 1724
mp 6161 1724 6609
intro 6610
gen 6611
mp 993 1724 6612
intro 6613
dne 6614
mp 6154 1724 6615
intro 6616
gen 6617
mp 996 1724 6618
intro 6619
dne 6620
intro 6621
gen 6622
gen 6623
gen 6624
mp 1059 6153 6625
intro 6626
= 5 51
= 17 51
= 639 6248
imp 6630 89
all 6631
imp 6632 89
+ 6253 132
= 117 6634
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 6633 6639
imp 6640 89
= 7 6248
imp 6642 89
all 6643
imp 6644 89
+ 6253 5
= 117 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 6645 6651
imp 6652 89
= 117 1
imp 6653 6654
imp 6641 6655
* 51 117
s 6657
= 174 6658
imp 6659 89
all 6660
imp 6661 89
* 1 6658
+ 6663 17
= 132 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 6662 6669
imp 6670 89
= 7 6658
imp 6672 89
all 6673
imp 6674 89
+ 6663 5
= 132 6676
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 6675 6681
imp 6682 89
imp 6683 109
imp 6671 6684
all 6685
= 589 539
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 537 6691
imp 6692 89
= 589 694
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 693 6698
imp 6699 89
imp 6700 109
imp 6693 6701
all 6702
all 6703
all 6704
spec 707 5 1724
spec 6705 1 6706
spec 705 0 6707
spec 6686 17 6708
spec 6656 51 6709
mp 957 6710 1724
mp 252 6711 1724
intro 6712
mp 957 1724 1724
intro 6714
intro 6715
mp 959 1724 6716
intro 6717
dne 6718
mp 957 6713 6719
intro 6720
mp 945 1724 1724
intro 6722
intro 6723
mp 959 1724 6724
intro 6725
dne 6726
mp 945 6721 6727
intro 6728
mp 960 1724 1724
intro 6730
intro 6731
mp 962 1724 6732
intro 6733
dne 6734
mp 960 6729 6735
intro 6736
mp 962 1724 6603
intro 6738
dne 6739
mp 252 6737 6740
intro 6741
mp 963 6742 1724
mp 6629 1724 6743
intro 6744
gen 6745
mp 965 1724 6746
intro 6747
dne 6748
mp 6628 1724 6749
intro 6750
gen 6751
mp 968 1724 6752
intro 6753
dne 6754
intro 6755
gen 6756
gen 6757
mp 973 6627 6758
intro 6759
= 5423 17
spec 1777 59 1724
* 272 69
= 6763 1
* 1973 5
= 6765 1
= 6765 64
refl 5422
law 6768
subst 6767 2008 117 1724 6769
subst 6766 331 17 1724 6770
= 1 6765
* 1973 1
* 272 70
= 6773 6774
* 2020 1
* 589 59
= 6776 6777
all 6778
spec 86 132 1724
spec 6779 5 6780
spec 6775 1 6781
subst 6772 5422 5423 6782 6769
subst 6764 5422 17 6771 6783
mp 6761 6762 6784
intro 6785
mp 1779 1724 6786
intro 6787
gen 6788
mp 334 1724 6789
intro 6790
dne 6791
mp 1771 1724 6792
intro 6793
gen 6794
mp 334 1724 6795
intro 6796
dne 6797
intro 6798
intro 6799
gen 6800
gen 6801
gen 6802
mp 926 6760 6803
intro 6804
imp 997 89
all 6806
imp 6807 89
imp 911 6808
all 6809
imp 969 89
all 6811
imp 6812 89
ind 911
spec 6811 51 1724
spec 307 1 1724
mp 307 6815 6816
intro 6817
mp 6813 6814 6818
imp 5835 89
all 6820
imp 6821 89
spec 6820 1369 1724
* 117 589
s 6824
+ 6825 1
= 6826 5258
imp 6827 89
all 6828
imp 6829 89
+ 5263 6824
= 17 6831
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6830 6836
imp 6837 89
imp 6838 89
imp 5800 6839
imp 6840 89
imp 6841 89
imp 252 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 1047 6850
* 117 596
s 6852
+ 6853 1
= 6854 879
imp 6855 89
all 6856
imp 6857 89
+ 884 6852
= 17 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
imp 6858 6864
imp 6865 89
imp 6866 89
imp 5045 6867
imp 6868 89
imp 6869 89
imp 252 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 1119 6878
all 6879
spec 907 17 1724
spec 6880 5 6881
spec 6851 1 6882
mp 865 6883 1724
mp 904 6823 6884
intro 6885
mp 6822 1724 6886
intro 6887
gen 6888
mp 910 1724 6889
intro 6890
dne 6891
intro 6892
gen 6893
mp 6810 6819 6894
gen 6895
mp 913 6805 6896
intro 6897
* 132 589
s 6899
+ 6900 1
= 6901 5258
imp 6902 89
all 6903
imp 6904 89
+ 5263 6899
= 17 6906
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 6905 6911
imp 6912 89
imp 6913 89
imp 5800 6914
imp 6915 89
imp 6916 89
imp 252 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
* 272 596
s 6926
+ 6927 1
= 6928 3971
imp 6929 89
all 6930
imp 6931 89
+ 3976 6926
= 17 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6932 6938
imp 6939 89
imp 6940 89
imp 5918 6941
imp 6942 89
imp 6943 89
imp 252 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
= 7 458
imp 6953 89
all 6954
imp 6955 89
* 1 458
+ 6957 5
= 589 6958
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 6956 6963
imp 6964 89
imp 6965 271
imp 3963 6966
all 6967
all 6968
imp 6969 89
imp 6940 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 605 271
imp 4009 6978
all 6979
all 6980
imp 6981 89
imp 6018 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
= 800 769
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 766 6995
imp 6996 89
imp 6997 271
imp 760 6998
all 6999
all 7000
imp 7001 89
imp 756 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
all 7010
all 7011
spec 792 5 1724
spec 7012 1 7013
spec 790 376 7014
spec 6990 4550 7015
* 589 767
s 7017
+ 7018 1
= 7019 4018
imp 7020 89
all 7021
imp 7022 89
+ 4023 7017
= 17 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7023 7029
imp 7030 89
imp 7031 89
imp 6006 7032
imp 7033 89
imp 7034 89
imp 252 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 4069 1517
all 7044
all 7045
* 596 800
s 7047
+ 7048 1
= 7049 4075
imp 7050 89
all 7051
imp 7052 89
+ 4080 7047
= 17 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 7053 7059
imp 7060 89
imp 7061 89
imp 7046 7062
imp 7063 89
imp 7064 89
imp 252 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
= 117 245
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 243 7078
imp 7079 89
= 272 1247
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 1246 7085
imp 7086 89
imp 6185 7087
imp 4009 7088
all 7089
all 7090
= 117 7024
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7023 7096
imp 7097 89
imp 7098 89
imp 7091 7099
imp 7100 89
imp 7101 89
imp 7080 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
spec 7071 5 1724
spec 7105 1 1724
= 237 6658
imp 7110 89
all 7111
imp 7112 89
+ 6663 51
= 132 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7113 7119
imp 7120 89
= 309 866
imp 7122 89
all 7123
imp 7124 89
= 309 1286
imp 7126 89
all 7127
imp 7128 89
* 51 132
s 7130
= 7 7131
imp 7132 89
all 7133
imp 7134 89
* 1 7131
+ 7136 5
= 272 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 7135 7142
imp 7143 89
imp 7144 6653
imp 7129 7145
spec 6968 0 1724
spec 7146 51 7147
spec 313 272 1724
mp 7125 7148 7149
mp 7121 7150 1724
mp 252 1724 7151
= 5 596
imp 7153 89
* 276 272
s 7155
= 1092 7156
imp 7157 89
all 7158
imp 7159 89
* 1 7156
+ 7161 1090
= 589 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7160 7167
imp 7168 89
+ 276 1
= 7170 2362
imp 7171 89
all 7172
imp 7173 89
+ 6305 1
= 7175 2809
imp 7176 89
all 7177
imp 7178 89
* 6305 589
s 7180
= 7 7181
imp 7182 89
all 7183
imp 7184 89
* 1 7181
+ 7186 5
= 596 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7185 7192
imp 7193 89
* 6305 132
s 7195
= 7 7196
imp 7197 89
all 7198
imp 7199 89
* 1 7196
+ 7201 5
= 272 7202
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 7200 7207
imp 7208 89
imp 7194 7209
imp 7179 7210
* 1 767
imp 776 6965
imp 4069 7213
all 7214
spec 7215 6 1724
spec 7211 7212 7216
= 7175 6
imp 7218 89
all 7219
imp 7220 89
imp 6358 7221
spec 180 6 1724
spec 7222 596 7223
mp 1170 7224 1724
mp 7174 7217 7225
= 742 800
imp 7227 89
all 7228
imp 7229 89
* 376 589
s 7231
= 7 7232
imp 7233 89
all 7234
imp 7235 89
* 1 7232
+ 7237 5
= 596 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 7236 7243
imp 7244 89
= 1242 7181
imp 7246 89
all 7247
imp 7248 89
+ 7186 1240
= 596 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7249 7255
imp 7256 89
imp 7245 7257
imp 7230 7258
* 276 596
s 7260
= 1504 7261
imp 7262 89
all 7263
imp 7264 89
* 1 7261
+ 7266 1502
= 767 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7265 7272
imp 7273 89
imp 776 7274
imp 2341 7275
all 7276
spec 7277 5 1724
spec 7259 1 7278
mp 1170 7279 1724
all 7215
imp 4128 810
all 7282
all 7283
= 742 2809
imp 7285 89
all 7286
imp 7287 89
imp 701 7245
imp 7288 7289
imp 7284 7290
s 2342
= 174 7292
imp 7293 89
all 7294
imp 7295 89
* 173 800
s 7297
= 7 7298
imp 7299 89
all 7300
imp 7301 89
* 1 7298
+ 7303 5
= 1239 7304
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 7302 7309
imp 7310 89
imp 7311 776
imp 7296 7312
all 7313
all 7314
imp 6965 776
imp 4069 7316
imp 7315 7317
all 7318
* 173 1239
s 7320
= 7 7321
imp 7322 89
all 7323
imp 7324 89
* 1 7321
+ 7326 5
= 1501 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7325 7332
imp 7333 89
imp 7334 809
imp 588 7335
all 7336
all 7337
imp 605 809
imp 817 7339
imp 7338 7340
all 7341
all 7342
* 173 1501
s 7344
= 7 7345
imp 7346 89
all 7347
imp 7348 89
* 1 7345
+ 7350 5
= 2342 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7349 7356
imp 7357 89
= 1239 598
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 595 7363
imp 7364 89
imp 7358 7365
imp 588 7366
all 7367
all 7368
= 767 720
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 718 7374
imp 7375 89
imp 7376 7311
imp 817 7377
imp 7369 7378
all 7379
all 7380
all 7381
* 173 2342
s 7383
= 7 7384
imp 7385 89
all 7386
imp 7387 89
* 1 7384
+ 7389 5
= 2469 7390
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 7388 7395
imp 7396 89
imp 7397 605
imp 588 7398
all 7399
all 7400
imp 824 7334
imp 817 7402
imp 7401 7403
all 7404
all 7405
all 7406
all 7407
= 2579 802
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 799 7413
imp 7414 89
imp 7415 605
imp 588 7416
all 7417
all 7418
= 2342 598
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 595 7424
imp 7425 89
imp 824 7426
imp 817 7427
imp 7419 7428
all 7429
all 7430
all 7431
all 7432
all 7433
spec 833 272 1724
spec 7434 132 7435
spec 7408 117 7436
spec 7382 17 7437
spec 7343 1286 7438
spec 7319 5 7439
spec 7291 1 7440
mp 7281 7441 1724
mp 3963 7442 1724
mp 271 7443 1724
mp 6965 7280 7444
mp 7169 7226 7445
intro 7446
= 25 767
imp 7448 89
all 7449
imp 7450 89
imp 5885 89
imp 7452 6358
imp 126 7453
spec 215 5 1724
spec 7454 596 7455
= 742 6
imp 7457 89
all 7458
imp 7459 89
imp 7460 126
spec 345 5 1724
spec 7461 596 7462
mp 3963 7463 1724
mp 7451 7456 7464
mp 7154 7465 1724
mp 1170 7447 7466
mp 1104 1724 7467
intro 7468
* 17 1239
s 7470
+ 7471 1
s 6
* 7473 132
s 7474
= 7472 7475
imp 7476 89
all 7477
imp 7478 89
* 1 7475
+ 7480 7470
= 272 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7479 7486
imp 7487 89
subst 1624 5 596 1724 3273
* 4132 132
s 7490
= 1242 7491
imp 7492 89
all 7493
imp 7494 89
* 1 7491
+ 7496 1240
= 272 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7495 7502
imp 7503 89
* 2362 117
s 7505
= 7 7506
imp 7507 89
all 7508
imp 7509 89
* 1 7506
+ 7511 5
= 132 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7510 7517
imp 7518 89
= 4119 7506
imp 7520 89
all 7521
imp 7522 89
+ 7511 596
= 132 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7523 7529
imp 7530 89
+ 2362 1
* 2809 132
s 7533
= 7532 7534
imp 7535 89
all 7536
imp 7537 89
* 1 7534
+ 7539 767
= 272 7540
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 7538 7545
imp 7546 89
= 7 7534
imp 7548 89
all 7549
imp 7550 89
+ 7539 5
= 272 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7551 7557
imp 7558 89
= 596 1
imp 7559 7560
imp 7547 7561
* 2866 272
s 7563
= 174 7564
imp 7565 89
all 7566
imp 7567 89
* 1 7564
+ 7569 17
= 589 7570
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7568 7575
imp 7576 89
= 7 7564
imp 7578 89
all 7579
imp 7580 89
+ 7569 5
= 589 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7581 7587
imp 7588 89
imp 7589 109
imp 7577 7590
all 7591
= 174 7232
imp 7593 89
all 7594
imp 7595 89
+ 7237 17
= 596 7597
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 7596 7602
imp 7603 89
imp 7245 109
imp 7604 7605
all 7606
all 7607
= 767 539
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 537 7613
imp 7614 89
= 767 694
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 693 7620
imp 7621 89
imp 7622 109
imp 7615 7623
all 7624
all 7625
all 7626
spec 707 117 1724
spec 7627 17 7628
spec 7608 596 7629
spec 7592 589 7630
spec 7562 1 7631
* 2362 272
s 7633
= 4119 7634
imp 7635 89
all 7636
imp 7637 89
* 1 7634
+ 7639 596
= 589 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7638 7645
imp 7646 89
= 7532 2362
imp 7648 89
all 7649
imp 7650 89
+ 2809 1
= 7652 2809
imp 7653 89
all 7654
imp 7655 89
* 2809 589
s 7657
= 7 7658
imp 7659 89
all 7660
imp 7661 89
* 1 7658
+ 7663 5
= 596 7664
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 7662 7669
imp 7670 89
imp 7671 7559
imp 7656 7672
spec 7215 596 1724
spec 7673 589 7674
spec 97 1286 1724
mp 7651 7675 7676
mp 7647 7677 1724
mp 7531 7632 7678
= 174 502
imp 7680 89
all 7681
imp 7682 89
* 1 502
+ 7684 17
= 272 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7683 7690
imp 7691 89
subst 7692 5 596 1724 1724
mp 7519 7679 7693
subst 7504 589 1 7694 1724
subst 7488 596 5 7489 7695
mp 1104 1724 7696
intro 7697
mp 7154 7469 7698
intro 7699
dne 7700
intro 7701
intro 7702
gen 7703
gen 7704
mp 5918 1724 7705
mp 6940 7706 1724
intro 7707
mp 6943 7152 7708
intro 7709
mp 6946 7109 7710
intro 7711
mp 7107 7108 7712
intro 7713
intro 7714
mp 6969 1724 1724
intro 7716
intro 7717
mp 6971 1724 7718
intro 7719
dne 7720
mp 6969 7715 7721
intro 7722
mp 6940 1724 1724
intro 7724
intro 7725
mp 6971 1724 7726
intro 7727
dne 7728
mp 6940 7723 7729
intro 7730
mp 6972 7731 1724
mp 7073 1724 7732
intro 7733
gen 7734
mp 6974 1724 7735
intro 7736
dne 7737
mp 7043 1724 7738
intro 7739
gen 7740
mp 6977 7016 7741
intro 7742
dne 7743
intro 7744
mp 756 1724 1724
intro 7746
intro 7747
mp 855 1724 7748
intro 7749
dne 7750
mp 756 7745 7751
intro 7752
mp 853 1724 1724
intro 7754
intro 7755
mp 855 1724 7756
intro 7757
dne 7758
mp 853 7753 7759
intro 7760
mp 856 1724 1724
intro 7762
intro 7763
mp 858 1724 7764
intro 7765
dne 7766
mp 856 7761 7767
intro 7768
mp 858 1724 6603
intro 7770
dne 7771
mp 252 7769 7772
intro 7773
mp 859 7774 1724
mp 6952 1724 7775
intro 7776
gen 7777
mp 861 1724 7778
intro 7779
dne 7780
mp 6925 1724 7781
intro 7782
gen 7783
mp 864 1724 7784
intro 7785
dne 7786
intro 7787
gen 7788
gen 7789
gen 7790
mp 908 6898 7791
intro 7792
* 376 596
s 7794
= 7 7795
imp 7796 89
all 7797
imp 7798 89
* 1 7795
+ 7800 5
= 767 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7799 7806
imp 7807 89
imp 7808 89
all 7809
imp 809 89
all 7811
imp 7812 89
= 1239 264
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 262 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
all 7823
spec 413 589 1724
spec 7824 272 7825
spec 7813 5 7826
= 174 7795
imp 7828 89
all 7829
imp 7830 89
+ 7800 17
= 767 7832
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 7831 7837
imp 7838 89
* 638 767
s 7840
= 7 7841
imp 7842 89
all 7843
imp 7844 89
* 1 7841
+ 7846 5
= 800 7847
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 7845 7852
imp 7853 89
* 638 589
s 7855
= 174 7856
imp 7857 89
all 7858
imp 7859 89
* 1 7856
+ 7861 17
= 596 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 7860 7867
imp 7868 89
= 7 7856
imp 7870 89
all 7871
imp 7872 89
+ 7861 5
= 596 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7873 7879
imp 7880 89
imp 7881 109
imp 7869 7882
* 640 596
s 7884
= 174 7885
imp 7886 89
all 7887
imp 7888 89
* 1 7885
+ 7890 17
= 767 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7889 7896
imp 7897 89
= 7 7885
imp 7899 89
all 7900
imp 7901 89
+ 7890 5
= 767 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7902 7908
imp 7909 89
imp 7910 109
imp 7898 7911
all 7912
* 376 767
s 7914
= 174 7915
imp 7916 89
all 7917
imp 7918 89
* 1 7915
+ 7920 17
= 800 7921
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 7919 7926
imp 7927 89
= 7 7915
imp 7929 89
all 7930
imp 7931 89
+ 7920 5
= 800 7933
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 7932 7938
imp 7939 89
imp 7940 109
imp 7928 7941
all 7942
all 7943
= 1239 539
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 537 7949
imp 7950 89
= 1239 694
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 693 7956
imp 7957 89
imp 7958 109
imp 7951 7959
all 7960
all 7961
all 7962
spec 707 272 1724
spec 7963 132 7964
spec 7944 17 7965
spec 7913 1 7966
spec 7883 5 7967
= 742 132
imp 7969 89
all 7970
imp 7971 89
= 639 272
imp 7973 89
all 7974
imp 7975 89
imp 7854 7881
imp 7976 7977
imp 760 7312
all 7979
spec 7980 17 1724
spec 7978 1 7981
mp 7972 7982 1724
mp 7808 7983 1724
mp 6304 7968 7984
mp 6491 7985 1724
subst 7854 1 5 7986 1724
mp 7839 1724 7987
intro 7988
gen 7989
mp 7810 7827 7990
intro 7991
dne 7992
intro 7993
intro 7994
intro 7995
gen 7996
gen 7997
gen 7998
gen 7999
gen 8000
gen 8001
gen 8002
mp 834 7793 8003
intro 8004
imp 441 361
imp 322 8006
all 8007
+ 272 17
+ 8009 1
= 8010 5
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8008 8015
imp 8016 89
imp 8017 89
imp 322 8018
imp 8019 89
imp 8020 89
all 8021
+ 589 117
+ 8023 1
= 8024 5
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
imp 364 8029
imp 8030 89
imp 8031 89
imp 322 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
spec 374 118 1724
spec 8037 5 8038
imp 809 271
imp 1001 8040
all 8041
all 8042
imp 8043 89
imp 1071 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 776 727
imp 760 8053
all 8054
all 8055
imp 8056 89
all 8057
imp 2748 361
imp 322 8059
all 8060
= 1493 5
imp 8062 89
all 8063
imp 8064 89
imp 809 727
imp 1001 8066
all 8067
all 8068
imp 8069 89
all 8070
imp 8071 89
imp 8065 8072
imp 8061 8073
imp 322 8074
imp 7311 727
imp 588 8076
all 8077
all 8078
imp 8079 89
all 8080
imp 8081 89
imp 2990 8082
imp 364 8083
imp 322 8084
all 8085
= 1501 598
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 595 8091
imp 8092 89
imp 8093 727
imp 588 8094
all 8095
all 8096
imp 8097 89
all 8098
imp 8099 89
imp 6354 8100
imp 364 8101
imp 322 8102
all 8103
all 8104
spec 740 132 1724
spec 8105 117 8106
spec 8086 17 8107
spec 8075 1 8108
mp 322 8109 1724
mp 8008 8110 1724
= 1334 8009
imp 8112 89
all 8113
imp 8114 89
= 1493 8023
imp 8116 89
all 8117
imp 8118 89
imp 8028 8065
imp 8119 8120
imp 113 2990
imp 2899 8122
all 8123
spec 130 132 1724
spec 8124 1805 8125
spec 8121 1 8126
= 1805 1805
spec 8113 5 1724
refl 1805
law 8130
mp 8128 8129 8131
intro 8132
mp 8115 8127 8133
mp 8014 8134 1724
mp 1901 8111 8135
= 4001 1175
imp 8137 89
all 8138
imp 8139 89
+ 1180 272
= 17 8141
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8140 8146
imp 8147 89
imp 7311 271
imp 1170 8149
all 8150
all 8151
imp 8152 89
imp 8148 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
* 640 117
s 8162
= 639 8163
imp 8164 89
all 8165
imp 8166 89
* 1 8163
+ 8168 132
= 5 8169
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 8167 8174
imp 8175 89
= 132 6958
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 6956 8181
imp 8182 89
= 117 6958
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 6956 8188
imp 8189 89
imp 8183 8190
imp 1001 8191
all 8192
all 8193
imp 8194 89
imp 8176 8195
imp 8196 89
imp 8197 89
all 8198
imp 2748 493
imp 322 8200
all 8201
= 8 589
imp 8203 89
all 8204
imp 8205 89
imp 8206 574
imp 322 8207
all 8208
* 866 132
s 8210
= 174 8211
imp 8212 89
all 8213
imp 8214 89
* 1 8211
+ 8216 17
= 5 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8215 8222
imp 8223 89
= 272 598
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 595 8229
imp 8230 89
imp 8231 612
imp 1170 8232
all 8233
all 8234
imp 8235 89
imp 8224 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 357 8241
imp 8209 8242
imp 570 8243
imp 357 445
imp 322 8245
all 8246
= 5 6484
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 6483 8252
imp 8253 89
= 589 769
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 766 8259
imp 8260 89
= 117 769
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 766 8266
imp 8267 89
imp 8261 8268
imp 588 8269
all 8270
all 8271
imp 8272 89
imp 8254 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 441 8278
imp 8247 8279
imp 437 8280
all 8281
spec 628 1 1724
spec 627 5 8283
spec 8282 117 8284
spec 8244 17 8285
mp 318 8286 1724
mp 8202 8287 1724
= 8024 17
imp 8289 89
all 8290
imp 8291 89
= 118 8023
imp 8293 89
all 8294
imp 8295 89
+ 596 132
= 133 8297
imp 8298 89
all 8299
imp 8300 89
+ 8297 1
= 8302 5
imp 8303 89
all 8304
imp 8305 89
imp 8306 712
imp 8301 8307
imp 113 1901
imp 1825 8309
all 8310
spec 130 17 1724
spec 8311 8009 8312
spec 8308 5 8313
+ 17 272
= 8315 8009
spec 8294 272 1724
spec 5504 272 5505
mp 8316 8317 8318
intro 8319
mp 8296 8314 8320
mp 8292 8321 1724
mp 122 8288 8322
= 4061 1288
imp 8324 89
all 8325
imp 8326 89
+ 1293 589
= 17 8328
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 8327 8333
imp 8334 89
imp 7334 271
imp 1282 8336
all 8337
all 8338
imp 8339 89
imp 8335 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
spec 8346 1 1724
imp 809 8190
imp 1001 8350
all 8351
all 8352
imp 8353 89
imp 8176 8354
imp 8355 89
spec 8156 17 1724
mp 8176 1724 1724
= 272 7238
imp 8359 89
all 8360
imp 8361 89
imp 8362 89
imp 7236 8363
imp 8364 89
= 132 7238
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
imp 7236 8370
imp 8371 89
imp 8365 8372
imp 6350 8373
= 272 769
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 766 8379
imp 8380 89
imp 8261 8381
imp 1282 8382
all 8383
spec 8384 5 1724
spec 8374 1 8385
mp 1001 8386 1724
* 376 800
s 8388
= 7 8389
imp 8390 89
all 8391
imp 8392 89
* 1 8389
+ 8394 5
= 1239 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8393 8400
imp 8401 89
imp 8402 8365
imp 6350 8403
imp 7334 8261
imp 1282 8405
all 8406
spec 8407 5 1724
spec 8404 1 8408
mp 1001 8409 1724
mp 809 8410 1724
mp 8183 8387 8411
intro 8412
intro 8413
gen 8414
gen 8415
mp 8353 8358 8416
intro 8417
mp 8356 8357 8418
intro 8419
mp 8158 8349 8420
intro 8421
intro 8422
mp 8194 1724 1724
intro 8424
intro 8425
mp 8196 1724 8426
intro 8427
dne 8428
mp 8194 8423 8429
intro 8430
intro 8358
intro 8432
mp 8196 1724 8433
intro 8434
dne 8435
mp 8176 8431 8436
intro 8437
mp 8197 8438 1724
mp 8348 1724 8439
intro 8440
gen 8441
mp 8199 8323 8442
intro 8443
dne 8444
mp 8161 1724 8445
intro 8446
gen 8447
mp 8058 8136 8448
intro 8449
dne 8450
intro 8451
mp 8014 1724 1724
intro 8453
intro 8454
mp 8016 1724 8455
intro 8456
dne 8457
mp 8014 8452 8458
intro 8459
mp 8008 1724 1724
intro 8461
intro 8462
mp 8016 1724 8463
intro 8464
dne 8465
mp 8008 8460 8466
intro 8467
mp 8017 1724 1724
intro 8469
intro 8470
mp 8019 1724 8471
intro 8472
dne 8473
mp 8017 8468 8474
intro 8475
mp 322 1724 1724
intro 8477
intro 8478
mp 8019 1724 8479
intro 8480
dne 8481
mp 322 8476 8482
intro 8483
mp 8020 8484 1724
mp 8052 1724 8485
intro 8486
gen 8487
mp 8022 8039 8488
intro 8489
dne 8490
gen 8491
gen 8492
gen 8493
gen 8494
mp 793 8005 8495
intro 8496
= 174 132
imp 8498 89
all 8499
imp 8500 89
imp 776 8190
imp 8501 8502
all 8503
all 8504
imp 8505 89
all 8506
imp 8507 89
imp 357 8508
all 8509
= 25 17
imp 8511 89
all 8512
imp 8513 89
spec 8509 5 1724
spec 97 5 1724
mp 8514 8515 8516
intro 8517
= 174 638
imp 8519 89
all 8520
imp 8521 89
imp 8522 8502
all 8523
all 8524
imp 8525 89
all 8526
imp 8527 89
imp 500 8528
imp 8509 8529
all 8530
= 2 17
imp 8532 89
all 8533
imp 8534 89
imp 256 728
all 8536
all 8537
imp 8538 89
all 8539
imp 8540 89
imp 8535 8541
ind 8509
= 0 264
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
imp 262 8548
imp 8549 89
imp 6965 8550
imp 256 8551
all 8552
all 8553
spec 8539 0 1724
= 174 17
imp 8556 89
all 8557
imp 8558 89
spec 186 5 1724
= 742 0
imp 8561 89
all 8562
imp 8563 89
imp 102 6358
imp 8564 8565
spec 6371 0 6372
spec 8566 5 8567
mp 256 8568 1724
spec 102 5 1724
mp 8535 8569 8570
mp 8559 8560 8571
intro 8572
dne 8573
intro 8574
intro 8575
gen 8576
gen 8577
mp 8554 8555 8578
intro 8579
intro 8580
mp 8542 8543 8581
mp 357 1724 1724
= 174 640
imp 8584 89
all 8585
imp 8586 89
imp 809 612
imp 8587 8588
all 8589
all 8590
imp 8591 89
all 8592
imp 8593 89
imp 7245 89
all 8595
imp 776 89
all 8597
imp 8598 89
= 800 264
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
imp 262 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
all 8609
spec 413 272 1724
spec 8610 132 8611
spec 8599 5 8612
imp 7311 8268
imp 870 8614
all 8615
all 8616
imp 8617 89
all 8618
imp 8619 89
* 638 272
s 8621
= 174 8622
imp 8623 89
all 8624
imp 8625 89
* 1 8622
+ 8627 17
= 5 8628
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 8626 8633
imp 8634 89
imp 8381 8268
imp 760 8636
all 8637
all 8638
imp 8639 89
imp 8635 8640
imp 8641 89
imp 8642 89
all 8643
= 309 272
imp 8645 89
all 8646
imp 8647 89
imp 2748 2756
imp 322 8649
all 8650
* 640 589
s 8652
= 174 8653
imp 8654 89
all 8655
imp 8656 89
* 1 8653
+ 8658 17
= 5 8659
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
imp 8657 8664
imp 8665 89
= 589 802
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 799 8671
imp 8672 89
= 117 802
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
imp 799 8678
imp 8679 89
imp 8673 8680
imp 1001 8681
all 8682
all 8683
imp 8684 89
imp 8666 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 2748 8690
imp 8651 8691
imp 8648 8692
= 309 589
imp 8694 89
all 8695
imp 8696 89
imp 357 2784
imp 322 8698
all 8699
= 5 7832
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 7831 8705
imp 8706 89
= 596 7304
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 7302 8712
imp 8713 89
= 117 7304
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 7302 8719
imp 8720 89
imp 8714 8721
imp 588 8722
all 8723
all 8724
imp 8725 89
imp 8707 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8206 8731
imp 8700 8732
imp 8697 8733
all 8734
= 767 598
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 595 8740
imp 8741 89
imp 8742 612
imp 588 8743
all 8744
all 8745
imp 8746 89
imp 584 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 357 8752
imp 577 8753
imp 570 8754
all 8755
all 8756
spec 628 5 1724
spec 8757 117 8758
spec 8735 17 8759
spec 8693 1 8760
mp 437 8761 1724
= 8 596
imp 8763 89
all 8764
imp 8765 89
imp 8766 2756
imp 322 8767
spec 8768 1 1724
mp 322 8769 1724
= 133 589
imp 8771 89
all 8772
imp 8773 89
= 25 272
imp 8775 89
all 8776
imp 8777 89
imp 1901 113
imp 8778 8779
spec 130 1 1724
spec 129 117 8781
spec 8780 272 8782
mp 441 8783 1724
mp 8774 8784 1724
mp 8206 8770 8785
intro 8786
intro 8787
gen 8788
mp 448 8762 8789
= 2027 132
imp 8791 89
all 8792
imp 8793 89
imp 6354 113
imp 7451 8795
spec 129 589 8781
spec 8796 117 8797
* 638 596
s 8799
= 7 8800
imp 8801 89
all 8802
imp 8803 89
* 1 8800
+ 8805 5
= 767 8806
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 8804 8811
imp 8812 89
= 8 767
imp 8814 89
all 8815
imp 8816 89
imp 8813 8817
= 8 800
imp 8819 89
all 8820
imp 8821 89
imp 809 8822
all 8823
= 8 1239
imp 8825 89
all 8826
imp 8827 89
imp 7820 8828
all 8829
all 8830
spec 633 589 1724
spec 8831 272 8832
spec 8824 17 8833
spec 8818 1 8834
mp 7245 8835 1724
mp 8766 8798 8836
mp 8794 8837 1724
mp 441 8790 8838
imp 7334 8680
imp 5252 8840
all 8841
all 8842
imp 8843 89
all 8844
imp 8845 89
spec 8844 1 1724
= 5 272
imp 8848 89
= 742 596
imp 8850 89
all 8851
imp 8852 89
= 589 7933
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
imp 7932 8858
imp 8859 89
= 132 7933
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 7932 8865
imp 8866 89
imp 8860 8867
imp 8853 8868
= 272 7304
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
imp 7302 8874
imp 8875 89
imp 8714 8876
imp 1170 8877
all 8878
spec 8879 5 1724
spec 8869 1 8880
mp 760 8881 1724
* 376 1239
s 8883
= 7 8884
imp 8885 89
all 8886
imp 8887 89
* 1 8884
+ 8889 5
= 1501 8890
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 8888 8895
imp 8896 89
imp 8897 8860
imp 8853 8898
imp 7358 8714
imp 1170 8900
all 8901
spec 8902 5 1724
spec 8899 1 8903
mp 760 8904 1724
mp 7311 8905 1724
mp 8381 8882 8906
intro 8907
= 25 589
imp 8909 89
all 8910
imp 8911 89
spec 7454 272 7455
spec 7461 272 7462
mp 870 8914 1724
mp 8912 8913 8915
mp 8849 8916 1724
mp 760 8908 8917
mp 8268 1724 8918
intro 8919
* 6 767
s 8921
= 174 8922
imp 8923 89
all 8924
imp 8925 89
* 1 8922
+ 8927 17
= 132 8928
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
imp 8926 8933
imp 8934 89
subst 1624 5 272 1724 3273
* 866 800
s 8937
= 7 8938
imp 8939 89
all 8940
imp 8941 89
* 1 8938
+ 8943 5
= 1239 8944
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 8942 8949
imp 8950 89
* 1286 767
s 8952
= 7 8953
imp 8954 89
all 8955
imp 8956 89
* 1 8953
+ 8958 5
= 132 8959
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 8957 8964
imp 8965 89
= 639 8938
imp 8967 89
all 8968
imp 8969 89
+ 8943 132
= 1239 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8970 8976
imp 8977 89
* 1286 1239
s 8979
= 4001 8980
imp 8981 89
all 8982
imp 8983 89
* 1 8980
+ 8985 272
= 1501 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8984 8991
imp 8992 89
= 7 8980
imp 8994 89
all 8995
imp 8996 89
+ 8985 5
= 1501 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 8997 9003
imp 9004 89
imp 9005 1922
imp 8993 9006
* 2362 1501
s 9008
= 174 9009
imp 9010 89
all 9011
imp 9012 89
* 1 9009
+ 9014 17
= 2342 9015
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 9013 9020
imp 9021 89
= 7 9009
imp 9023 89
all 9024
imp 9025 89
+ 9014 5
= 2342 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9026 9032
imp 9033 89
imp 9034 109
imp 9022 9035
all 9036
* 376 2342
s 9038
= 174 9039
imp 9040 89
all 9041
imp 9042 89
* 1 9039
+ 9044 17
= 2469 9045
imp 9046 89
all 9047
imp 9048 89
imp 9049 89
imp 9043 9050
imp 9051 89
= 7 9039
imp 9053 89
all 9054
imp 9055 89
+ 9044 5
= 2469 9057
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 9056 9062
imp 9063 89
imp 9064 109
imp 9052 9065
all 9066
all 9067
= 2579 539
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 537 9073
imp 9074 89
= 2579 694
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
imp 693 9080
imp 9081 89
imp 9082 109
imp 9075 9083
all 9084
all 9085
all 9086
spec 707 800 1724
spec 9087 767 9088
spec 9068 272 9089
spec 9037 117 9090
spec 9007 1 9091
mp 8978 9092 1724
mp 8951 9093 1724
subst 8966 117 1 9094 1724
intro 9095
* 6 1239
s 9097
= 174 9098
imp 9099 89
all 9100
imp 9101 89
* 1 9098
+ 9103 17
= 1501 9104
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 9102 9109
imp 9110 89
= 1 589
refl 272
law 9113
subst 9112 272 5 8936 9114
subst 9111 5 272 9115 1724
mp 8951 9096 9116
subst 8935 272 5 8936 9117
mp 8268 1724 9118
intro 9119
mp 8849 8920 9120
intro 9121
dne 9122
intro 9123
intro 9124
gen 9125
gen 9126
mp 8617 8847 9127
intro 9128
intro 9129
mp 8639 1724 1724
intro 9131
intro 9132
mp 8641 1724 9133
intro 9134
dne 9135
mp 8639 9130 9136
intro 9137
mp 8635 1724 1724
intro 9139
intro 9140
mp 8641 1724 9141
intro 9142
dne 9143
mp 8635 9138 9144
intro 9145
mp 8642 9146 1724
mp 8846 1724 9147
intro 9148
gen 9149
mp 8644 8839 9150
intro 9151
dne 9152
mp 8620 1724 9153
intro 9154
gen 9155
mp 8596 8613 9156
intro 9157
dne 9158
mp 8594 1724 9159
intro 9160
gen 9161
mp 8507 8583 9162
intro 9163
dne 9164
intro 9165
= 25 173
imp 9167 89
all 9168
imp 9169 89
imp 191 113
imp 9170 9171
spec 129 198 8781
spec 9172 17 9173
spec 107 1 1724
mp 107 9174 9175
mp 500 9176 1724
mp 357 9166 9177
intro 9178
intro 9179
gen 9180
mp 8531 8582 9181
mp 8510 8518 9182
intro 9183
intro 9184
intro 9185
gen 9186
gen 9187
gen 9188
gen 9189
mp 741 8497 9190
intro 9191
+ 547 5
= 9193 272
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
imp 693 9198
imp 9199 89
+ 547 17
= 9201 272
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 537 9206
imp 9207 89
= 742 8622
imp 9209 89
all 9210
imp 9211 89
* 8622 1
+ 9213 117
= 9214 589
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 9212 9219
imp 9220 89
= 7 8622
imp 9222 89
all 9223
imp 9224 89
+ 9213 5
= 9226 589
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 9225 9231
imp 9232 89
imp 9233 5885
imp 9221 9234
* 8653 1
+ 9236 17
= 9237 596
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
imp 8657 9242
imp 9243 89
= 7 8653
imp 9245 89
all 9246
imp 9247 89
+ 9236 5
= 9249 596
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
imp 9248 9254
imp 9255 89
imp 9256 109
imp 9244 9257
all 9258
= 664 767
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
imp 663 9264
imp 9265 89
= 382 767
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 380 9271
imp 9272 89
imp 9273 109
imp 9266 9274
all 9275
all 9276
spec 683 132 1724
spec 9277 257 9278
spec 9259 5 9279
spec 9235 1 9280
+ 8627 5
= 589 9282
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 9225 9287
imp 9288 89
imp 9289 9233
* 591 1
+ 9291 5
= 9292 596
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
imp 595 9297
imp 9298 89
imp 605 9299
all 9300
= 767 264
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 262 9306
imp 9307 89
= 396 767
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 262 9313
imp 9314 89
imp 9308 9315
all 9316
all 9317
spec 688 132 1724
spec 9318 117 9319
spec 9301 17 9320
spec 9290 5 9321
mp 546 9322 1724
mp 9208 9281 9323
spec 9290 1 9321
mp 701 9325 1724
mp 9200 9324 9326
intro 9327
intro 9328
gen 9329
gen 9330
gen 9331
gen 9332
gen 9333
mp 708 9192 9334
intro 9335
mp 262 1724 1724
intro 9337
intro 9338
mp 270 1724 9339
intro 9340
dne 9341
mp 262 1724 9342
mp 268 1724 1724
intro 9344
intro 9345
mp 270 1724 9346
intro 9347
dne 9348
spec 9203 1 1724
* 505 5
+ 9351 17
= 9352 1
= 1 272
refl 132
law 9355
subst 9354 132 264 1724 9356
= 9352 42
= 547 538
spec 66 258 1724
spec 9359 1 9360
refl 396
law 9362
subst 9358 395 263 9361 9363
subst 9353 264 132 9357 9364
mp 397 9350 9365
intro 9366
mp 9205 1724 9367
intro 9368
gen 9369
mp 267 9349 9370
intro 9371
dne 9372
mp 400 9343 9373
intro 9374
intro 9375
gen 9376
gen 9377
gen 9378
gen 9379
mp 689 9336 9380
intro 9381
imp 650 89
all 9383
+ 645 17
= 646 9385
= 1881 5503
= 132 117
imp 9387 9388
= 5482 13
= 272 5
imp 9390 9391
all 9392
spec 46 117 1724
spec 9393 17 9394
spec 9389 645 9395
+ 6162 132
= 9397 1
= 589 1
* 640 1
+ 9400 117
+ 6162 117
= 9401 9402
imp 357 5885
imp 126 9404
spec 219 5 1724
spec 9405 1 9406
= 742 640
imp 9408 89
all 9409
imp 9410 89
= 639 866
imp 9412 89
all 9413
imp 9414 89
+ 1021 117
= 9416 589
+ 9400 132
= 9418 589
imp 9419 209
imp 9417 9420
imp 9415 9421
= 4001 1286
imp 9423 89
all 9424
imp 9425 89
+ 1174 132
= 9427 596
* 866 1
+ 9429 272
= 9430 596
imp 9431 209
imp 9428 9432
imp 9426 9433
all 9434
= 4061 2362
imp 9436 89
all 9437
imp 9438 89
+ 1287 272
= 9440 767
* 1286 1
+ 9442 17
= 9443 767
imp 9444 209
imp 9441 9445
imp 9439 9446
all 9447
all 9448
= 639 2809
imp 9450 89
all 9451
imp 9452 89
+ 2363 117
= 9454 800
* 2362 1
+ 9456 17
= 9457 800
imp 9458 209
imp 9455 9459
imp 9453 9460
all 9461
all 9462
all 9463
= 646 1239
= 649 1239
imp 9466 209
imp 9465 9467
imp 644 9468
all 9469
all 9470
all 9471
all 9472
spec 658 272 1724
spec 9473 132 9474
spec 9464 17 9475
spec 9449 117 9476
spec 9435 1 9477
spec 9422 5 9478
mp 9411 9479 1724
mp 650 9480 1724
mp 647 9481 1724
mp 113 9407 9482
= 4001 866
imp 9484 89
all 9485
imp 9486 89
= 9397 589
= 9401 589
imp 9489 357
imp 9488 9490
imp 9487 9491
= 4061 1286
imp 9493 89
all 9494
imp 9495 89
+ 1174 272
= 9497 596
+ 9429 132
= 9499 596
imp 9500 209
imp 9498 9501
imp 9496 9502
all 9503
= 4119 2362
imp 9505 89
all 9506
imp 9507 89
+ 1287 589
= 9509 767
imp 9510 9445
imp 9508 9511
all 9512
all 9513
spec 9464 117 9475
spec 9514 17 9515
spec 9504 5 9516
spec 9492 1 9517
mp 644 9518 1724
mp 647 9519 1724
mp 650 9520 1724
mp 209 9483 9521
subst 1624 5 1 9522 3273
subst 5190 1 5 9523 5196
refl 9385
law 9525
subst 9403 5 1 9524 9526
= 1 9416
refl 649
law 9529
subst 9528 649 272 1724 9530
subst 9399 649 9385 9527 9531
subst 9398 272 9385 9532 1724
mp 9386 9396 9533
mp 6040 1724 9534
intro 9535
gen 9536
mp 9384 1724 9537
intro 9538
dne 9539
mp 37 1724 9540
intro 9541
gen 9542
mp 667 1724 9543
intro 9544
dne 9545
intro 9546
mp 675 1724 1724
intro 9548
intro 9549
mp 677 1724 9550
intro 9551
dne 9552
mp 675 9547 9553
intro 9554
mp 380 1724 1724
intro 9556
intro 9557
mp 677 1724 9558
intro 9559
dne 9560
mp 380 9555 9561
intro 9562
mp 678 9563 1724
intro 9564
mp 668 1724 1724
intro 9566
intro 9567
mp 670 1724 9568
intro 9569
dne 9570
mp 668 9565 9571
intro 9572
mp 663 1724 1724
intro 9574
intro 9575
mp 670 1724 9576
intro 9577
dne 9578
mp 663 9573 9579
intro 9580
mp 671 9581 1724
intro 9582
intro 9583
gen 9584
gen 9585
gen 9586
gen 9587
mp 684 9382 9588
intro 9589
s 9397
+ 9591 1
= 9592 9397
imp 9593 89
all 9594
imp 9595 89
spec 186 646 1724
+ 9416 1
= 9598 9397
imp 9599 89
all 9600
imp 9601 89
= 9592 9416
imp 9603 89
all 9604
imp 9605 89
+ 6529 272
s 9607
+ 9608 1
* 866 17
+ 9610 132
= 9609 9611
imp 9612 89
all 9613
imp 9614 89
+ 9611 1
= 9616 5
imp 9617 89
all 9618
imp 9619 89
= 9609 5
imp 9621 89
all 9622
imp 9623 89
imp 9620 9624
imp 9615 9625
* 1286 132
+ 9627 589
s 9628
+ 9629 1
= 9630 17
imp 9631 89
all 9632
imp 9633 89
= 9630 5
imp 9635 89
all 9636
imp 9637 89
imp 113 9638
imp 9634 9639
all 9640
s 646
spec 130 9642 1724
spec 9641 649 9643
spec 9626 646 9644
+ 6162 640
+ 9646 1
= 9647 9416
imp 9648 89
all 9649
imp 9650 89
= 9592 9646
imp 9652 89
all 9653
imp 9654 89
+ 6529 866
= 9609 9656
imp 9657 89
all 9658
imp 9659 89
+ 9656 1
= 9661 5
imp 9662 89
all 9663
imp 9664 89
imp 9665 9624
imp 9660 9666
+ 645 638
spec 9641 9668 9643
spec 9667 649 9669
+ 6162 638
+ 9671 1
= 9672 9646
imp 9673 89
all 9674
imp 9675 89
= 9592 9671
imp 9677 89
all 9678
imp 9679 89
+ 6529 640
= 9609 9681
imp 9682 89
all 9683
imp 9684 89
+ 9681 1
= 9686 5
imp 9687 89
all 9688
imp 9689 89
imp 9690 9624
imp 9685 9691
+ 645 376
spec 9641 9693 9643
spec 9692 9668 9694
= 9642 9693
= 9591 1
imp 9697 9624
spec 115 9642 1724
spec 9698 9693 9699
= 1 9671
addS 645 117
law 9702
refl 9693
law 9704
subst 9701 9693 9642 9703 9705
mp 9696 9700 9706
mp 9680 9695 9707
+ 6162 1
= 9709 6162
imp 9710 89
all 9711
imp 9712 89
+ 6529 1
= 9714 6529
imp 9715 89
all 9716
imp 9717 89
= 4001 5
imp 9719 89
all 9720
imp 9721 89
+ 6529 5
= 9686 9723
imp 9724 89
all 9725
imp 9726 89
imp 9722 9727
imp 9718 9728
+ 9627 1
= 9730 9627
imp 9731 89
all 9732
imp 9733 89
+ 9627 17
+ 9735 1
+ 9627 5
= 9736 9737
imp 9738 89
all 9739
imp 9740 89
imp 113 9741
imp 9734 9742
all 9743
+ 7633 1
= 9745 117
imp 9746 89
all 9747
imp 9748 89
+ 7633 17
+ 9750 1
= 9751 140
imp 9752 89
all 9753
imp 9754 89
imp 113 9755
imp 9749 9756
all 9757
all 9758
spec 149 645 1724
spec 9759 645 9760
spec 9744 376 9761
spec 9729 638 9762
spec 97 645 1724
mp 9713 9763 9764
mp 644 9765 1724
mp 9676 9708 9766
mp 9655 9670 9767
+ 1021 1
= 9769 9416
imp 9770 89
all 9771
imp 9772 89
= 9647 1021
imp 9774 89
all 9775
imp 9776 89
= 9661 9610
imp 9778 89
all 9779
imp 9780 89
+ 9610 1
= 9782 5
imp 9783 89
all 9784
imp 9785 89
imp 9786 9665
imp 9781 9787
+ 9627 1286
+ 9789 1
= 9790 17
imp 9791 89
all 9792
imp 9793 89
= 9790 5
imp 9795 89
all 9796
imp 9797 89
imp 113 9798
imp 9794 9799
all 9800
spec 130 9668 1724
spec 9801 648 9802
spec 9788 649 9803
* 640 173
+ 9805 1
= 9806 1021
imp 9807 89
all 9808
imp 9809 89
= 9647 9805
imp 9811 89
all 9812
imp 9813 89
* 866 376
= 9661 9815
imp 9816 89
all 9817
imp 9818 89
+ 9815 1
= 9820 5
imp 9821 89
all 9822
imp 9823 89
imp 9824 9665
imp 9819 9825
* 638 6
spec 9801 9827 9802
spec 9826 648 9828
= 9668 9827
= 9646 1
imp 9831 9665
spec 115 9668 1724
spec 9832 9827 9833
= 1 9805
mulS 638 5
law 9836
refl 9827
law 9838
subst 9835 9827 9668 9837 9839
mp 9830 9834 9840
mp 9814 9829 9841
= 9820 1174
imp 9843 89
all 9844
imp 9845 89
imp 6358 9846
imp 6528 9847
= 4119 1286
imp 9849 89
all 9850
imp 9851 89
* 1286 17
+ 9853 1
= 9854 1287
imp 9855 89
all 9856
imp 9857 89
imp 113 9858
imp 9852 9859
all 9860
= 7532 117
imp 9862 89
all 9863
imp 9864 89
* 2362 17
+ 9866 1
= 9867 153
imp 9868 89
all 9869
imp 9870 89
imp 113 9871
imp 9865 9872
all 9873
all 9874
spec 162 638 1724
spec 9875 638 9876
spec 9861 6 9877
spec 9848 1 9878
mp 6524 9879 6562
mp 191 9880 1724
mp 9810 9842 9881
mp 9777 9804 9882
= 649 649
spec 9771 17 1724
mp 9884 9885 9530
intro 9886
mp 9773 9883 9887
mp 9651 9768 9888
mp 9606 9645 9889
= 649 646
= 9416 1
imp 9892 9620
spec 115 649 1724
spec 9893 646 9894
= 1 9397
refl 646
law 9897
subst 9896 646 272 1724 9898
subst 9892 272 646 9899 1724
mp 9891 9895 9900
mp 9602 9890 9901
mp 9596 9597 9902
intro 9903
imp 209 89
spec 636 1 1724
spec 635 5 9906
mp 9905 9907 1724
mp 191 9904 9908
intro 9909
dne 9910
intro 9911
intro 9912
intro 9913
gen 9914
gen 9915
gen 9916
gen 9917
gen 9918
gen 9919
mp 659 9590 9920
intro 9921
imp 5190 89
spec 215 1 1724
spec 214 5 9924
mp 209 9925 2066
imp 5885 126
spec 115 5 1724
spec 9927 1 9928
subst 5190 1 5 1724 5196
mp 109 9929 9930
mp 113 1724 9931
intro 9932
mp 9923 9926 9933
intro 9934
gen 9935
gen 9936
mp 637 9922 9937
intro 9938
+ 5 263
= 9940 132
spec 8776 263 1724
* 5 505
+ 17 9943
= 9944 1
= 25 42
spec 15 5 1724
spec 9946 263 9947
subst 9945 264 132 9357 9948
mp 9941 9942 9949
intro 9950
mp 8778 1724 9951
intro 9952
gen 9953
mp 267 9349 9954
intro 9955
dne 9956
intro 9957
gen 9958
gen 9959
gen 9960
gen 9961
mp 634 9939 9962
intro 9963
= 7 132
imp 9965 89
all 9966
imp 9967 89
* 6 272
s 9969
* 9970 1
* 8622 17
s 9972
= 9971 9973
imp 9974 89
all 9975
imp 9976 89
imp 9968 9977
all 9978
imp 9979 89
all 9980
imp 209 445
imp 322 9982
all 9983
* 6 589
s 9985
* 9986 1
* 7232 17
s 9988
= 9987 9989
imp 9990 89
all 9991
imp 9992 89
imp 500 9993
all 9994
imp 9995 89
all 9996
imp 9997 89
imp 9984 9998
imp 437 9999
spec 519 17 1724
spec 10000 5 10001
mp 570 10002 1724
mp 577 10003 1724
+ 8627 117
= 5 10005
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 9212 10010
imp 10011 89
imp 776 8268
imp 760 10013
all 10014
all 10015
imp 10016 89
imp 10012 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
s 9351
* 504 272
+ 10024 17
* 10023 10025
+ 272 10026
= 10027 539
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 537 10032
imp 10033 89
* 8653 117
s 10035
* 8652 596
+ 10037 132
* 10036 10038
+ 596 10039
= 10040 598
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
imp 595 10045
imp 10046 89
imp 605 10047
imp 588 10048
all 10049
all 10050
imp 10051 89
imp 10034 10052
imp 10053 89
s 395
* 257 132
+ 10056 5
* 10055 10057
+ 132 10058
spec 10020 10059 1724
= 25 504
imp 10061 89
all 10062
imp 10063 89
imp 126 7460
spec 180 5 1724
spec 10065 257 10066
= 133 504
imp 10068 89
all 10069
imp 10070 89
imp 1901 126
imp 3110 10072
imp 113 712
imp 1319 10074
all 10075
spec 130 5 1724
spec 10076 117 10077
spec 10073 257 10078
mp 2744 10079 1724
+ 7130 1
= 10081 504
imp 10082 89
all 10083
imp 10084 89
= 133 7130
imp 10086 89
all 10087
imp 10088 89
* 51 272
= 1334 10090
imp 10091 89
all 10092
imp 10093 89
+ 10090 1
= 10095 5
imp 10096 89
all 10097
imp 10098 89
imp 10099 1901
imp 10094 10100
imp 113 8065
imp 2846 10102
all 10103
spec 130 117 1724
spec 10104 6657 10105
spec 10101 257 10106
= 117 6657
spec 1923 6657 1924
= 1 7130
spec 56 117 1724
refl 6657
law 10112
subst 10110 6657 117 10111 10113
mp 10108 10109 10114
mp 10089 10107 10115
= 133 132
imp 10117 89
all 10118
imp 10119 89
= 309 376
imp 10121 89
all 10122
imp 10123 89
= 309 638
imp 10125 89
all 10126
imp 10127 89
= 10095 645
imp 10129 89
all 10130
imp 10131 89
imp 1901 10132
imp 10128 10133
= 309 640
imp 10135 89
all 10136
imp 10137 89
+ 2704 1
= 10139 1021
imp 10140 89
all 10141
imp 10142 89
imp 113 10143
imp 10138 10144
all 10145
= 10139 153
imp 10147 89
all 10148
imp 10149 89
imp 113 10150
imp 570 10151
all 10152
all 10153
spec 162 51 1724
spec 10154 173 10155
spec 10146 117 10156
spec 10134 117 10157
spec 313 17 1724
mp 10124 10158 10159
spec 97 117 1724
mp 10120 10160 10161
mp 10085 10116 10162
mp 10071 10080 10163
mp 10064 10067 10164
mp 537 1724 10165
* 1 10057
+ 10167 132
* 10168 258
+ 10169 5
= 10059 10170
spec 10029 10168 1724
s 547
* 10173 10025
+ 272 10174
* 1 10025
+ 10176 272
* 10177 505
+ 10178 17
= 10175 10179
s 9213
* 8621 589
+ 10182 5
* 10181 10183
+ 589 10184
* 1 10183
+ 10186 589
* 10187 8622
+ 10188 5
= 10185 10189
all 10190
s 9236
* 8652 17
+ 10193 5
* 10192 10194
+ 17 10195
* 1 10194
+ 10197 17
* 10198 8653
+ 10199 5
= 10196 10200
all 10201
all 10202
spec 532 257 1724
spec 10203 132 10204
spec 10191 5 10205
spec 10180 1 10206
mp 10171 10172 10207
intro 10208
mp 10031 10166 10209
intro 10210
mp 10034 1724 10211
= 9291 10039
imp 10213 89
all 10214
imp 10215 89
* 7795 1
= 10217 5
imp 10218 89
all 10219
imp 10220 89
+ 767 5
= 10222 7832
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 7831 10227
imp 10228 89
imp 10221 10229
imp 7839 10230
+ 10182 117
* 9973 10232
= 174 7841
imp 10234 89
all 10235
imp 10236 89
+ 7846 17
= 800 10238
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 10237 10243
imp 10244 89
* 7841 1
= 10246 5
imp 10247 89
all 10248
imp 10249 89
+ 800 5
= 10251 10238
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 10237 10256
imp 10257 89
imp 10250 10258
imp 10245 10259
all 10260
= 174 8389
imp 10262 89
all 10263
imp 10264 89
+ 8394 17
= 1239 10266
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
imp 10265 10271
imp 10272 89
* 8389 1
= 10274 5
imp 10275 89
all 10276
imp 10277 89
+ 1239 5
= 10279 10266
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
imp 10265 10284
imp 10285 89
imp 10278 10286
imp 10273 10287
all 10288
all 10289
= 1501 539
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
imp 537 10295
imp 10296 89
+ 1501 5
= 10298 539
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
imp 537 10303
imp 10304 89
imp 551 10305
imp 10297 10306
all 10307
all 10308
all 10309
spec 565 589 1724
spec 10310 272 10311
spec 10290 5 10312
spec 10261 1 10313
spec 10231 10233 10314
mp 605 10315 1724
= 9291 10036
imp 10317 89
all 10318
imp 10319 89
* 866 596
s 10321
* 10322 132
s 10323
= 10217 10324
imp 10325 89
all 10326
imp 10327 89
* 10324 5
= 10217 10329
imp 10330 89
all 10331
imp 10332 89
imp 10328 10333
= 10246 17
imp 10335 89
all 10336
imp 10337 89
= 10246 69
imp 10339 89
all 10340
imp 10341 89
imp 10338 10342
all 10343
spec 342 9970 1724
spec 10344 9973 10345
spec 10334 10232 10346
= 7 589
imp 10348 89
all 10349
imp 10350 89
* 6 596
s 10352
* 10353 1
= 10354 10324
imp 10355 89
all 10356
imp 10357 89
imp 10351 10358
spec 10359 5 1724
mp 588 10360 1724
mp 10320 10347 10361
mp 10216 10316 10362
intro 10363
intro 10364
gen 10365
gen 10366
mp 10051 10212 10367
intro 10368
mp 10054 10060 10369
intro 10370
mp 10022 1724 10371
intro 10372
gen 10373
mp 9981 10004 10374
intro 10375
dne 10376
intro 10377
intro 10378
intro 10379
gen 10380
gen 10381
gen 10382
gen 10383
mp 629 9964 10384
intro 10385
mp 537 1724 1724
intro 10387
intro 10388
mp 545 1724 10389
intro 10390
dne 10391
mp 537 1724 10392
mp 543 1724 1724
intro 10394
intro 10395
mp 545 1724 10396
intro 10397
dne 10398
+ 589 17
= 10400 10005
imp 10401 89
all 10402
imp 10403 89
= 9213 17
imp 10405 89
all 10406
+ 596 117
+ 8658 132
= 10408 10409
imp 10410 89
all 10411
imp 10412 89
* 8 8622
+ 10414 117
= 10400 10415
spec 10411 8 1724
* 18 8653
+ 10418 132
= 5503 10419
* 5 8622
+ 10421 117
= 1 596
refl 589
law 10424
subst 10423 589 10422 1724 10425
* 17 8653
+ 10427 132
+ 10428 1
= 10429 10419
* 8653 5
= 1 10431
refl 9213
law 10433
subst 10432 9213 17 1724 10434
subst 1786 17 9213 10435 1788
+ 10428 10431
= 10437 1
* 1 4563
* 5 4563
+ 273 117
+ 10440 10441
+ 5 10442
+ 4554 10443
+ 10439 10444
+ 1 10445
= 1 10419
= 10419 1
+ 10440 273
+ 5 10449
+ 4554 10450
+ 10439 10451
+ 1 10452
+ 10453 117
* 272 589
* 5 10455
* 17 10455
+ 10457 6041
+ 17 10458
+ 927 10459
+ 10456 10460
+ 5 10461
+ 10462 132
= 10463 1
+ 10452 117
+ 1 10465
+ 10461 132
+ 5 10467
= 10468 8
= 10467 1
+ 10451 117
+ 10439 10471
+ 10460 132
+ 10456 10473
+ 10456 1
= 10474 10475
= 10473 1
+ 10450 117
+ 4554 10478
+ 10459 132
+ 927 10480
+ 927 1
= 10481 10482
= 10480 1
+ 10449 117
+ 5 10485
+ 10458 132
+ 17 10487
= 10488 25
+ 10458 1
+ 6041 1
+ 10457 10491
= 10490 10492
* 589 596
* 117 10494
+ 10495 5
+ 10496 1
+ 10495 8
= 10497 10498
all 10499
spec 23 10440 1724
spec 10500 273 10501
spec 10493 117 10502
refl 10486
law 10504
subst 10489 10485 10442 10503 10505
+ 10459 1
+ 17 10490
= 10507 10508
+ 117 8
= 164 10510
all 10511
spec 23 5 1724
spec 10512 10449 10513
spec 10509 117 10514
subst 10484 10486 10443 10506 10515
refl 10479
law 10517
subst 10483 10478 10443 10516 10518
+ 10460 1
+ 927 10507
= 10520 10521
+ 3883 5
+ 10523 1
+ 3883 8
= 10524 10525
all 10526
spec 23 4554 1724
spec 10527 10450 10528
spec 10522 117 10529
subst 10477 10479 10444 10519 10530
refl 10472
law 10532
subst 10476 10471 10444 10531 10533
+ 10461 1
+ 10456 10520
= 10535 10536
* 17 10494
+ 10538 5
+ 10539 1
+ 10538 8
= 10540 10541
all 10542
spec 23 10439 1724
spec 10543 10451 10544
spec 10537 117 10545
subst 10470 10472 10445 10534 10546
refl 10466
law 10548
subst 10469 10465 10445 10547 10549
+ 10462 1
+ 5 10535
= 10551 10552
spec 23 1 1724
spec 22 10452 10554
spec 10553 117 10555
subst 10464 10466 10446 10550 10556
= 10419 1881
= 10418 1
+ 4563 272
+ 51 10560
* 13 10561
+ 5 17
+ 10455 589
+ 51 10564
* 10563 10565
= 10566 1
+ 10439 4554
+ 1 10568
+ 10569 10450
+ 10456 927
+ 5 10571
+ 10572 10459
= 10573 1
+ 10568 10450
+ 1 10575
+ 10571 10459
+ 5 10577
= 10578 8
+ 10571 1
+ 10456 10482
= 10580 10581
spec 10543 4554 10544
spec 10582 10450 10583
refl 10576
law 10585
subst 10579 10575 10452 10584 10586
+ 10572 1
+ 5 10580
= 10588 10589
spec 22 10568 10554
spec 10590 10450 10591
subst 10574 10576 10453 10587 10592
* 1 10561
* 5 10561
+ 10594 10595
* 5 10565
* 17 10565
+ 10597 10598
= 10599 1
+ 10569 10595
+ 10572 10598
= 10602 10588
= 10598 1
* 5 51
* 5 10560
+ 10605 10606
* 17 51
* 17 10564
+ 10608 10609
= 10610 1
+ 5 10606
+ 17 10609
= 10613 25
+ 10455 1
* 17 10615
+ 10457 70
= 10616 10617
* 117 8
+ 153 331
= 10619 10620
all 10621
spec 74 5 1724
spec 10622 4563 10623
spec 10618 272 10624
refl 10612
law 10626
subst 10614 10606 10449 10625 10627
+ 1 10609
= 10610 10629
refl 10607
law 10631
subst 10630 10605 5 5198 10632
subst 10611 10612 10450 10628 10633
* 17 309
+ 10608 70
= 10635 10636
spec 10622 51 10623
spec 10637 10560 10638
subst 10604 10607 10450 10634 10639
refl 10601
law 10641
subst 10603 10595 10450 10640 10642
+ 1 10598
= 10599 10644
= 10597 1
* 1 10560
+ 52 10647
* 5 10564
+ 10605 10649
= 10650 1
+ 1 10647
+ 5 10649
= 10653 8
* 5 10615
+ 10456 59
= 10655 10656
spec 74 1 1724
spec 73 4563 10658
spec 10657 272 10659
refl 10652
law 10661
subst 10654 10647 10568 10660 10662
+ 1 10649
= 10650 10664
spec 53 1 1724
refl 10648
law 10667
subst 10665 52 1 10666 10668
subst 10651 10652 10569 10663 10669
* 5 309
+ 10605 59
= 10671 10672
spec 73 51 10658
spec 10673 10560 10674
subst 10646 10648 10569 10670 10675
refl 10596
law 10677
subst 10645 10594 10569 10676 10678
subst 10600 10601 10570 10643 10679
* 10563 1
+ 59 70
= 10681 10682
spec 80 1 1724
spec 79 5 10684
spec 10683 10561 10685
subst 10567 10596 10570 10680 10686
subst 10567 10570 10453 10593 10687
* 13 8622
* 10563 8653
= 10690 10681
= 8653 1
+ 10560 51
+ 10564 51
= 10694 1
+ 51 272
+ 4563 10696
+ 10455 309
+ 51 10615
= 10698 10699
+ 10494 8
+ 10494 1
+ 5 10702
= 10701 10703
all 10704
spec 34 4563 1724
spec 10705 51 10706
spec 10700 272 10707
+ 4563 5546
+ 589 51
+ 10455 10710
= 10711 10615
+ 1 589
= 1493 10713
spec 15 272 1724
spec 10714 51 10715
refl 10709
law 10717
subst 10712 5546 10696 10716 10718
+ 10564 1
+ 10455 1493
= 10720 10721
+ 10494 5
+ 10723 1
= 10724 10701
all 10725
spec 23 4563 1724
spec 10726 272 10727
spec 10722 51 10728
subst 10695 10709 10697 10719 10729
subst 10695 10697 10561 10708 10730
s 10560
= 1 10694
+ 10560 0
s 10734
+ 10564 0
s 10736
= 10737 198
add0 10560
law 10739
refl 10735
law 10741
subst 10738 10734 10560 10740 10742
addS 10560 0
law 10744
subst 10695 10735 10732 10743 10745
refl 10693
law 10747
subst 10733 10693 10732 10746 10748
= 8653 198
= 8652 1
* 5532 272
* 10696 589
= 10753 1
+ 272 4563
spec 10714 4563 10715
+ 10090 4563
* 51 589
+ 10758 10455
+ 1 10455
= 10759 10760
spec 56 272 1724
refl 10757
law 10763
subst 10761 10090 272 10762 10764
* 10696 1
+ 55 1273
= 10766 10767
+ 51 5
* 10769 1
+ 55 59
= 10770 10771
all 10772
spec 80 51 1724
spec 10773 132 10774
spec 10768 272 10775
subst 10754 10757 10755 10765 10776
subst 10754 10755 10560 10756 10777
= 8652 5284
= 640 1
= 1 5546
= 5546 1
+ 132 0
s 10783
= 5120 198
add0 132
law 10786
refl 10784
law 10788
subst 10785 10783 132 10787 10789
addS 132 0
law 10791
subst 10782 10784 638 10790 10792
refl 5544
law 10794
subst 10781 5544 638 10793 10795
subst 10780 5544 5532 5549 10796
refl 8621
law 10798
subst 10779 638 5532 10797 10799
subst 10751 10752 10560 10778 10800
refl 8622
law 10802
subst 10750 8621 10560 10801 10803
subst 10692 10732 10693 10749 10804
subst 10692 10693 10561 10731 10805
refl 10689
law 10807
subst 10691 8622 10561 10806 10808
= 10418 8658
spec 9946 1 9947
refl 10414
law 10812
subst 10810 8 13 10811 10813
subst 10559 10689 10562 10809 10814
subst 10559 10562 10453 10688 10815
refl 10415
law 10817
subst 10558 10414 10453 10816 10818
subst 10448 10454 10446 10557 10819
subst 10447 10415 10446 10820 10818
+ 10443 10569
+ 6041 132
+ 10457 10823
+ 17 10824
+ 10825 10572
= 10826 1
+ 4554 10442
+ 10439 10828
+ 1 10829
+ 5 10830
+ 927 10824
+ 10456 10832
+ 5 10833
+ 17 10834
= 10835 1
+ 5 10829
+ 1 10837
+ 17 10833
+ 5 10839
= 10840 8
= 10839 1
+ 5 10828
+ 10439 10843
+ 17 10832
+ 10456 10845
= 10846 10475
+ 17 10482
+ 927 25
= 10848 10849
+ 5 118
= 10510 10851
all 10852
spec 34 5 1724
spec 10853 4554 10854
spec 10850 10442 10855
refl 10844
law 10857
subst 10847 10843 10444 10856 10858
+ 17 10475
+ 10456 25
= 10860 10861
spec 10853 10439 10854
spec 10862 10828 10863
subst 10842 10844 10445 10859 10864
refl 10838
law 10866
subst 10841 10837 10445 10865 10867
spec 10853 1 10854
spec 32 10829 10869
subst 10836 10838 10446 10868 10870
+ 10442 10569
+ 5 10872
+ 10824 10572
+ 17 10874
= 10875 25
= 10874 1
+ 4554 10441
+ 10439 10878
+ 1 10879
+ 10440 10880
+ 927 10823
+ 10456 10882
+ 5 10883
+ 10457 10884
= 10885 1
+ 10440 10879
+ 1 10887
+ 10457 10883
+ 5 10889
= 10890 8
= 10889 1
+ 10440 10878
+ 10439 10893
+ 10457 10882
+ 10456 10895
= 10896 10475
+ 10457 10482
+ 10457 1
+ 927 10899
= 10898 10900
+ 10495 1
+ 5 10902
= 10498 10903
all 10904
spec 34 10440 1724
spec 10905 4554 10906
spec 10901 10441 10907
refl 10894
law 10909
subst 10897 10893 10828 10908 10910
+ 10457 10475
+ 10456 10899
= 10912 10913
spec 10905 10439 10906
spec 10914 10878 10915
subst 10892 10894 10829 10911 10916
refl 10888
law 10918
subst 10891 10887 10829 10917 10919
+ 10457 8
+ 5 10899
= 10921 10922
spec 10905 1 10906
spec 10923 10879 10924
subst 10886 10888 10830 10920 10925
+ 10441 10569
+ 10440 10927
+ 10823 10572
+ 10457 10929
= 10930 10899
= 10929 1
+ 4554 117
+ 10439 10933
+ 1 10934
+ 273 10935
+ 927 132
+ 10456 10937
+ 5 10938
+ 6041 10939
= 10940 1
+ 273 10934
+ 1 10942
+ 6041 10938
+ 5 10944
= 10945 8
= 10944 1
+ 273 10933
+ 10439 10948
+ 6041 10937
+ 10456 10950
= 10951 10475
+ 6041 10482
+ 927 10491
= 10953 10954
+ 6852 8
+ 6852 1
+ 5 10957
= 10956 10958
all 10959
spec 34 273 1724
spec 10960 4554 10961
spec 10955 117 10962
refl 10949
law 10964
subst 10952 10948 10878 10963 10965
+ 6041 10475
+ 10456 10491
= 10967 10968
spec 10960 10439 10961
spec 10969 10933 10970
subst 10947 10949 10879 10966 10971
refl 10943
law 10973
subst 10946 10942 10879 10972 10974
+ 6041 8
+ 5 10491
= 10976 10977
spec 10960 1 10961
spec 10978 10934 10979
subst 10941 10943 10880 10975 10980
+ 117 10569
+ 273 10982
+ 132 10572
+ 6041 10984
= 10985 10491
= 10984 1
+ 117 10568
+ 1 10988
+ 132 10571
+ 5 10990
= 10991 8
= 10990 1
+ 117 4554
+ 10439 10994
+ 132 927
+ 10456 10996
= 10997 10475
spec 1882 4554 1883
refl 10995
law 11000
subst 10998 10994 10933 10999 11001
+ 132 10475
+ 10456 133
= 11003 11004
+ 272 8
+ 5 1334
= 11006 11007
all 11008
spec 34 117 1724
spec 11009 10439 11010
spec 11005 4554 11011
subst 10993 10995 10934 11002 11012
refl 10989
law 11014
subst 10992 10988 10934 11013 11015
spec 11009 1 11010
spec 5539 10568 11017
subst 10987 10989 10935 11016 11018
refl 10983
law 11020
subst 10986 10982 10935 11019 11021
+ 10823 1
+ 6041 133
= 11023 11024
+ 6852 5
+ 11026 1
= 11027 10956
all 11028
spec 23 273 1724
spec 11029 117 11030
spec 11025 10569 11031
subst 10932 10983 10936 11022 11032
subst 10932 10936 10880 10981 11033
refl 10928
law 11035
subst 10931 10927 10880 11034 11036
+ 10824 1
+ 10457 11023
= 11038 11039
spec 10500 10441 10501
spec 11040 10569 11041
subst 10877 10928 10881 11037 11042
subst 10877 10881 10830 10926 11043
refl 10873
law 11045
subst 10876 10872 10830 11044 11046
+ 10825 1
+ 17 11038
= 11048 11049
spec 10512 10442 10513
spec 11050 10569 11051
subst 10827 10873 10831 11047 11052
subst 10827 10831 10446 10871 11053
+ 10443 9213
+ 10825 10431
= 11056 11048
= 10431 1
* 10561 1
* 10565 5
= 11060 1
* 10560 1
+ 55 11062
* 10564 5
+ 238 11064
= 11065 1
+ 1 11062
+ 5 11064
= 11068 8
= 11064 1
+ 4611 1273
* 10455 5
+ 11072 2020
= 11073 1
+ 10439 1273
+ 10456 2020
= 11076 10475
= 1544 5284
spec 66 272 1724
spec 11078 1 11079
refl 11075
law 11081
subst 11077 1273 4554 11080 11082
= 11073 2087
= 11072 1
* 132 4554
* 272 927
= 11087 1
* 3312 272
* 273 1
* 5 1273
= 11090 11091
spec 85 132 5413
spec 11092 272 11093
* 1418 272
* 1938 589
= 11096 5284
spec 4555 1 4556
refl 11095
law 11099
subst 11097 1418 3312 11098 11100
= 1 11096
spec 6779 1 6780
spec 4596 272 11103
subst 11102 11095 11086 11104 11100
subst 11088 11095 11089 11101 11105
subst 11088 11089 10439 11094 11106
* 272 2020
= 11108 1273
refl 4612
law 11110
subst 11109 1273 4554 11080 11111
* 10455 1
* 272 1544
= 11113 11114
spec 6779 272 6780
spec 11115 1 11116
subst 11085 4612 11086 11112 11117
subst 11085 11086 10439 11107 11118
refl 11071
law 11120
subst 11084 4611 10439 11119 11121
subst 11074 11075 10568 11083 11122
* 10564 1
+ 11113 1544
= 11124 11125
* 10723 1
* 10494 1
+ 11128 59
= 11127 11129
all 11130
spec 80 4563 1724
spec 11131 272 11132
spec 11126 1 11133
subst 11070 11071 10568 11123 11134
refl 11067
law 11136
subst 11069 11062 10568 11135 11137
+ 1 11064
= 11065 11139
spec 56 1 1724
refl 11063
law 11142
subst 11140 55 1 11141 11143
subst 11066 11067 10569 11138 11144
* 10565 1
+ 55 11124
= 11146 11147
spec 10773 10560 10774
spec 11148 1 11149
subst 11061 11063 10569 11145 11150
= 10431 64
subst 11152 8622 10561 10806 10434
subst 11058 11059 10569 11151 11153
refl 11055
law 11155
subst 11057 9213 10569 11154 11156
+ 1 10431
= 10437 11158
= 10428 1
= 10428 1881
= 10427 1
= 10427 70
refl 10421
law 11164
subst 11163 8622 10561 10806 11165
subst 11162 10595 10450 10640 11166
refl 10422
law 11168
subst 11161 10421 10450 11167 11169
subst 11160 10478 10443 10516 11170
+ 10422 9213
refl 11172
law 11173
subst 11159 10422 10443 11171 11174
subst 10438 11055 10822 11157 11175
subst 10438 10822 10446 11054 11176
subst 10438 10446 10415 10821 11177
subst 10430 9213 17 10436 11178
subst 10420 10422 589 10426 11179
mp 10416 10417 11180
intro 11181
mp 10413 1724 11182
intro 11183
gen 11184
mp 10407 1724 11185
intro 11186
dne 11187
mp 10404 1724 11188
intro 11189
gen 11190
mp 542 10399 11191
intro 11192
dne 11193
mp 556 10393 11194
intro 11195
intro 11196
intro 11197
gen 11198
gen 11199
gen 11200
gen 11201
gen 11202
mp 566 10386 11203
intro 11204
+ 4548 17
* 743 11206
+ 117 11207
= 11208 1
* 1 4571
* 1 3889
* 117 117
* 17 11212
* 1 11213
+ 17 3889
+ 5 11215
+ 11214 11216
+ 11211 11217
+ 11210 11218
+ 64 11219
* 5 11206
+ 11221 117
* 11222 638
+ 11223 17
= 1 11224
= 11224 1
+ 11214 11215
+ 11211 11227
+ 11210 11228
+ 64 11229
+ 11230 5
* 5 4550
* 132 132
* 117 11233
* 5 11234
+ 117 4559
+ 11235 11236
+ 4560 11237
+ 11232 11238
+ 3656 11239
+ 11240 17
= 11241 1
+ 11229 5
+ 64 11243
+ 11239 17
+ 3656 11245
+ 3656 1
= 11246 11247
= 11245 1
+ 11228 5
+ 11210 11250
+ 11238 17
+ 11232 11252
+ 11232 1
= 11253 11254
= 11252 1
+ 11227 5
+ 11211 11257
+ 11237 17
+ 4560 11259
+ 4560 1
= 11260 11261
= 11259 1
+ 11215 5
+ 11214 11264
+ 11236 17
+ 11235 11266
+ 11235 1
= 11267 11268
= 11266 1
+ 5 3889
+ 17 11271
+ 117 25
+ 17 118
= 11273 11274
spec 5540 5 5541
spec 11275 3889 11276
+ 3889 5
+ 17 11278
+ 4559 17
+ 117 11280
= 11281 118
+ 4559 1
+ 1 4559
= 11283 11284
spec 15 3889 1724
spec 11285 5 11286
refl 11279
law 11288
subst 11282 11278 11271 11287 11289
+ 11236 1
+ 117 11283
= 11291 11292
spec 5557 3889 5558
spec 11293 5 11294
subst 11270 11279 11272 11290 11295
subst 11270 11272 11216 11277 11296
refl 11265
law 11298
subst 11269 11264 11216 11297 11299
+ 11237 1
+ 11235 11291
= 11301 11302
* 272 272
* 132 11304
* 17 11305
+ 11306 5
+ 11307 1
+ 11306 8
= 11308 11309
all 11310
spec 23 11214 1724
spec 11311 11215 11312
spec 11303 5 11313
subst 11263 11265 11217 11300 11314
refl 11258
law 11316
subst 11262 11257 11217 11315 11317
+ 11238 1
+ 4560 11301
= 11319 11320
* 17 4563
+ 11322 5
+ 11323 1
+ 11322 8
= 11324 11325
all 11326
spec 23 11211 1724
spec 11327 11227 11328
spec 11321 5 11329
subst 11256 11258 11218 11318 11330
refl 11251
law 11332
subst 11255 11250 11218 11331 11333
+ 11239 1
+ 11232 11319
= 11335 11336
* 17 874
+ 11338 5
+ 11339 1
+ 11338 8
= 11340 11341
all 11342
spec 23 11210 1724
spec 11343 11228 11344
spec 11337 5 11345
subst 11249 11251 11219 11334 11346
refl 11244
law 11348
subst 11248 11243 11219 11347 11349
+ 11240 1
+ 3656 11335
= 11351 11352
+ 11278 1
+ 3889 8
= 11354 11355
all 11356
spec 23 64 1724
spec 11357 11229 11358
spec 11353 5 11359
subst 11242 11244 11220 11350 11360
= 11224 42
= 11223 1
+ 11211 17
+ 64 11364
* 11365 5476
+ 4560 117
+ 3656 11367
* 11368 5532
= 11369 1
+ 64 11210
+ 11371 11228
+ 3656 11232
+ 11373 1
+ 3656 11254
= 11374 11375
spec 11357 11210 11358
spec 11376 11228 11377
* 64 5476
* 11364 5476
+ 11379 11380
* 3656 5532
* 11367 5532
+ 11382 11383
= 11384 1
+ 11371 11380
+ 11373 11383
= 11387 11374
= 11383 1
+ 11211 11214
+ 11390 11215
+ 4560 11235
+ 11392 1
+ 4560 11268
= 11393 11394
spec 11327 11214 11328
spec 11395 11215 11396
* 11211 5476
* 17 5476
+ 11398 11399
* 4560 5532
* 117 5532
+ 11401 11402
= 11403 1
+ 11390 11399
+ 11392 11402
= 11406 11393
= 11402 1
+ 10608 3889
* 117 51
+ 11410 4559
= 11411 11284
spec 53 17 1724
refl 11409
law 11414
subst 11412 10608 17 11413 11415
* 117 309
+ 11410 331
= 11417 11418
* 132 8
+ 2008 1418
= 11420 11421
all 11422
spec 74 17 1724
spec 11423 51 11424
spec 11419 117 11425
subst 11408 11409 11215 11416 11426
refl 11405
law 11428
subst 11407 11399 11215 11427 11429
+ 1 11402
= 11403 11431
= 11401 1
* 11211 51
* 11211 117
+ 11434 11435
* 4560 51
* 4560 132
+ 11437 11438
= 11439 1
+ 11211 11435
+ 4560 11438
= 11442 11261
= 11438 1
* 3889 117
* 1 11445
* 4559 132
* 5 11447
= 11448 59
* 4559 1
* 117 1418
= 11450 11451
all 5424
spec 86 17 1724
spec 11453 117 11454
spec 11452 117 11455
refl 11446
law 11457
subst 11449 11445 11213 11456 11458
* 4560 1
* 5 11450
= 11460 11461
spec 85 3889 5413
spec 11462 117 11463
subst 11444 11446 11214 11459 11464
refl 11441
law 11466
subst 11443 11435 11214 11465 11467
+ 1 11438
= 11439 11469
spec 53 11211 1724
refl 11436
law 11472
subst 11470 11434 11211 11471 11473
subst 11440 11441 11390 11468 11474
* 4560 309
+ 11437 11460
= 11476 11477
* 11322 8
* 11322 5
* 11322 1
+ 11480 11481
= 11479 11482
all 11483
spec 74 11211 1724
spec 11484 51 11485
spec 11478 117 11486
subst 11433 11436 11390 11475 11487
refl 11400
law 11489
subst 11432 11398 11390 11488 11490
subst 11404 11405 11391 11430 11491
* 11367 1
+ 11460 331
= 11493 11494
* 11323 1
+ 11481 59
= 11496 11497
all 11498
spec 80 11211 1724
spec 11499 17 11500
spec 11495 5476 11501
subst 11389 11400 11391 11492 11502
subst 11389 11391 11228 11397 11503
refl 11386
law 11505
subst 11388 11380 11228 11504 11506
+ 1 11383
= 11384 11508
= 11382 1
* 64 51
* 64 117
+ 11511 11512
* 3656 51
* 3656 132
+ 11514 11515
= 11516 1
+ 64 11512
+ 3656 11515
= 11519 11247
* 3656 1
* 5 70
= 11521 11522
spec 85 5 5413
spec 11523 117 11524
refl 11518
law 11526
subst 11520 11512 11210 11525 11527
+ 1 11515
= 11516 11529
spec 53 64 1724
refl 11513
law 11532
subst 11530 11511 64 11531 11533
subst 11517 11518 11371 11528 11534
* 3656 309
+ 11514 11521
= 11536 11537
* 3889 8
* 3889 5
* 3889 1
+ 11540 11541
= 11539 11542
all 11543
spec 74 64 1724
spec 11544 51 11545
spec 11538 117 11546
subst 11510 11513 11371 11535 11547
refl 11381
law 11549
subst 11509 11379 11371 11548 11550
subst 11385 11386 11372 11507 11551
* 11368 1
+ 11521 11493
= 11553 11554
* 11278 1
+ 11541 59
= 11556 11557
all 11558
spec 80 64 1724
spec 11559 11364 11560
spec 11555 5476 11561
subst 11370 11381 11372 11552 11562
subst 11370 11372 11230 11378 11563
* 11365 376
* 11368 638
= 11566 11553
= 638 1
spec 1882 51 1883
= 1 5544
= 5544 1
= 10784 198
add0 117
law 11573
refl 5511
law 11575
subst 11572 5231 117 11574 11576
addS 117 0
law 11578
subst 11571 5511 376 11577 11579
refl 5507
law 11581
subst 11570 5507 376 11580 11582
subst 11568 5507 5476 11569 11583
refl 11565
law 11585
subst 11567 376 5476 11584 11586
* 1 638
= 11223 11588
= 11222 1
+ 64 11211
+ 11591 17
+ 3656 4560
+ 11593 1
+ 3656 11261
= 11594 11595
spec 11357 11211 11358
spec 11596 17 11597
= 11222 5503
= 11221 1
* 1 11271
* 5 25
+ 3656 59
= 11602 11603
spec 73 5 10658
spec 11604 3889 11605
= 11221 59
= 11206 1
= 11206 42
spec 4585 17 4586
refl 522
law 11611
subst 11609 426 3889 11610 11612
subst 11608 11278 11271 11287 11613
refl 525
law 11615
subst 11607 522 11271 11614 11616
subst 11600 11601 11591 11606 11617
refl 526
law 11619
subst 11599 525 11591 11618 11620
subst 11590 11592 11365 11598 11621
refl 527
law 11623
subst 11589 526 11365 11622 11624
subst 11363 11565 11366 11587 11625
subst 11363 11366 11230 11564 11626
refl 528
law 11628
subst 11362 527 11230 11627 11629
subst 11226 11231 11220 11361 11630
subst 11225 528 11220 11631 11629
+ 11214 11271
+ 11211 11633
+ 11210 11634
+ 64 11635
+ 17 11636
+ 17 4559
+ 11235 11638
+ 4560 11639
+ 11232 11640
+ 3656 11641
+ 117 11642
= 11643 1
+ 17 11635
+ 64 11645
+ 117 11641
+ 3656 11647
= 11648 11247
= 11647 1
+ 17 11634
+ 11210 11651
+ 117 11640
+ 11232 11653
= 11654 11254
= 11653 1
+ 17 11633
+ 11211 11657
+ 117 11639
+ 4560 11659
= 11660 11261
= 11659 1
+ 11214 11272
+ 117 11638
+ 11235 11664
= 11665 11268
refl 11663
law 11667
subst 11666 11272 11216 11277 11668
+ 117 11268
+ 11235 118
= 11670 11671
spec 5540 11214 5541
spec 11672 11271 11673
subst 11662 11663 11217 11669 11674
refl 11658
law 11676
subst 11661 11657 11217 11675 11677
+ 117 11261
+ 4560 118
= 11679 11680
spec 5540 11211 5541
spec 11681 11633 11682
subst 11656 11658 11218 11678 11683
refl 11652
law 11685
subst 11655 11651 11218 11684 11686
+ 117 11254
+ 11232 118
= 11688 11689
spec 5540 11210 5541
spec 11690 11634 11691
subst 11650 11652 11219 11687 11692
refl 11646
law 11694
subst 11649 11645 11219 11693 11695
+ 117 11247
+ 3656 118
= 11697 11698
spec 5540 64 5541
spec 11699 11635 11700
subst 11644 11646 11220 11696 11701
= 11208 118
= 11207 1
+ 1 1048
+ 51 11705
* 11706 11271
+ 5 4566
+ 51 11708
* 11709 11638
= 11710 1
+ 11210 11390
+ 64 11712
+ 11271 11713
+ 11232 11392
+ 3656 11715
+ 11638 11716
= 11717 1
+ 11214 3889
+ 11211 11719
+ 11210 11720
+ 64 11721
+ 5 11722
+ 11235 4559
+ 4560 11724
+ 11232 11725
+ 3656 11726
+ 17 11727
= 11728 1
+ 5 11721
+ 64 11730
+ 17 11726
+ 3656 11732
= 11733 11247
= 11732 1
+ 5 11720
+ 11210 11736
+ 17 11725
+ 11232 11738
= 11739 11254
= 11738 1
+ 5 11719
+ 11211 11742
+ 17 11724
+ 4560 11744
= 11745 11261
+ 17 11268
+ 11235 25
= 11747 11748
spec 10853 11214 10854
spec 11749 3889 11750
refl 11743
law 11752
subst 11746 11742 11633 11751 11753
+ 17 11261
+ 4560 25
= 11755 11756
spec 10853 11211 10854
spec 11757 11719 11758
subst 11741 11743 11634 11754 11759
refl 11737
law 11761
subst 11740 11736 11634 11760 11762
+ 17 11254
+ 11232 25
= 11764 11765
spec 10853 11210 10854
spec 11766 11720 11767
subst 11735 11737 11635 11763 11768
refl 11731
law 11770
subst 11734 11730 11635 11769 11771
+ 17 11247
+ 3656 25
= 11773 11774
spec 10853 64 10854
spec 11775 11721 11776
subst 11729 11731 11636 11772 11777
+ 3889 11713
+ 5 11779
+ 4559 11716
+ 17 11781
= 11782 25
= 11781 1
+ 3889 11712
+ 64 11785
+ 4559 11715
+ 3656 11787
= 11788 11247
= 11787 1
+ 3889 11390
+ 11210 11791
+ 4559 11392
+ 11232 11793
= 11794 11254
= 11793 1
+ 3889 11214
+ 11211 11797
+ 4559 11235
+ 4560 11799
= 11800 11261
spec 11285 11214 11286
refl 11798
law 11803
subst 11801 11797 11719 11802 11804
+ 4559 11261
+ 4560 11283
= 11806 11807
+ 4563 8
+ 4563 1
+ 5 11810
= 11809 11811
all 11812
spec 34 3889 1724
spec 11813 11211 11814
spec 11808 11214 11815
subst 11796 11798 11720 11805 11816
refl 11792
law 11818
subst 11795 11791 11720 11817 11819
+ 4559 11254
+ 11232 11283
= 11821 11822
spec 11813 11210 11814
spec 11823 11390 11824
subst 11790 11792 11721 11820 11825
refl 11786
law 11827
subst 11789 11785 11721 11826 11828
+ 4559 11247
+ 3656 11283
= 11830 11831
spec 11813 64 11814
spec 11832 11712 11833
subst 11784 11786 11722 11829 11834
refl 11780
law 11836
subst 11783 11779 11722 11835 11837
+ 11638 1
+ 17 11283
= 11839 11840
spec 10512 3889 10513
spec 11841 11713 11842
subst 11718 11780 11723 11838 11843
subst 11718 11723 11636 11778 11844
* 51 11271
* 11705 11271
+ 11846 11847
* 51 11638
* 11708 11638
+ 11849 11850
= 11851 1
+ 11271 11847
+ 11638 11850
= 11854 11839
= 11850 1
+ 11210 11214
+ 11591 11857
+ 11232 11235
+ 11593 11859
= 11860 1
+ 11211 11857
+ 64 11862
+ 4560 11859
+ 3656 11864
= 11865 11247
+ 4560 11254
+ 11232 11261
= 11867 11868
+ 11322 1
+ 5 11870
= 11325 11871
all 11872
spec 34 11211 1724
spec 11873 11210 11874
spec 11869 11214 11875
refl 11863
law 11877
subst 11866 11862 11712 11876 11878
spec 11596 11857 11597
subst 11861 11863 11713 11879 11880
* 1048 11271
+ 11601 11882
* 5 11638
* 4566 11638
+ 11884 11885
= 11886 1
+ 11591 11882
+ 11593 11885
= 11889 11594
= 11885 1
* 1048 5
* 1048 3889
+ 11892 11893
* 4566 17
* 4566 4559
+ 11895 11896
= 11897 1
+ 11210 11893
+ 11232 11896
= 11900 11254
= 11896 1
* 117 3889
* 1 11903
* 132 4559
* 5 11905
= 11906 59
= 11905 1
* 426 117
* 4548 132
= 11910 3312
refl 11909
law 11912
subst 11911 426 3889 11610 11913
= 1 11910
* 4548 1
* 132 331
= 11916 11917
spec 4597 17 4598
spec 11918 117 11919
subst 11915 11909 11903 11920 11913
subst 11908 11909 11445 11914 11921
subst 11908 11445 11213 11456 11922
refl 11904
law 11924
subst 11907 11903 11213 11923 11925
spec 5412 3889 5414
subst 11902 11904 11214 11926 11927
refl 11899
law 11929
subst 11901 11893 11214 11928 11930
+ 1 11896
= 11897 11932
= 11895 1
* 1 153
* 5 151
= 11936 59
refl 11935
law 11938
subst 11937 153 4571 4587 11939
spec 5412 5 5414
subst 11934 11935 11210 11940 11941
refl 11894
law 11943
subst 11933 11892 11210 11942 11944
subst 11898 11899 11857 11931 11945
* 4566 25
+ 11895 5410
= 11947 11948
* 4568 8
* 4568 5
* 4568 1
+ 11951 11952
= 11950 11953
all 11954
spec 74 1048 1724
spec 11955 5 11956
spec 11949 3889 11957
subst 11891 11894 11857 11946 11958
refl 11888
law 11960
subst 11890 11882 11857 11959 11961
+ 1 11885
= 11886 11963
refl 11883
law 11965
subst 11964 11601 11591 11606 11966
subst 11887 11888 11858 11962 11967
* 11708 1
+ 59 5410
= 11969 11970
spec 79 1048 10684
spec 11971 11271 11972
subst 11856 11883 11858 11968 11973
subst 11856 11858 11713 11881 11974
refl 11853
law 11976
subst 11855 11847 11713 11975 11977
+ 1 11850
= 11851 11979
= 11849 1
* 51 3889
+ 238 11982
* 51 4559
+ 2704 11984
= 11985 1
+ 5 11982
+ 17 11984
= 11988 25
spec 56 3889 1724
refl 11987
law 11991
subst 11989 11982 3889 11990 11992
+ 1 11984
= 11985 11994
spec 56 5 1724
refl 11983
law 11997
subst 11995 238 5 11996 11998
subst 11986 11987 11271 11993 11999
* 51 25
+ 2704 55
= 12001 12002
* 51 8
+ 238 55
= 12004 12005
all 12006
spec 74 51 1724
spec 12007 5 12008
spec 12003 3889 12009
subst 11981 11983 11271 12000 12010
refl 11848
law 12012
subst 11980 11846 11271 12011 12013
subst 11852 11853 11714 11978 12014
* 11709 1
+ 55 11969
= 12016 12017
spec 10773 11705 10774
spec 12018 11271 12019
subst 11711 11848 11714 12015 12020
subst 11711 11714 11636 11845 12021
* 11706 522
* 11709 11206
= 12024 12016
refl 12023
law 12026
subst 12025 522 11271 11614 12027
* 1 11206
= 11207 12029
= 743 1
+ 11705 51
+ 11708 51
= 12033 1
+ 51 1048
+ 1 12035
+ 5 309
+ 51 8
= 12037 12038
spec 34 1 1724
spec 33 51 12040
spec 12039 1048 12041
+ 1048 51
+ 1 12043
+ 4566 51
+ 5 12045
= 12046 8
+ 4566 1
+ 1 4566
= 12048 12049
spec 15 1048 1724
spec 12050 51 12051
refl 12044
law 12053
subst 12047 12043 12035 12052 12054
+ 11708 1
+ 5 12048
= 12056 12057
spec 22 1048 10554
spec 12058 51 12059
subst 12034 12044 12036 12055 12060
subst 12034 12036 11706 12042 12061
s 11705
= 1 12033
+ 11705 0
s 12065
+ 11708 0
s 12067
= 12068 198
add0 11705
law 12070
refl 12066
law 12072
subst 12069 12065 11705 12071 12073
addS 11705 0
law 12075
subst 12034 12066 12063 12074 12076
refl 12032
law 12078
subst 12064 12032 12063 12077 12079
= 743 198
= 645 1
* 5476 1
* 5532 5
= 12084 1
+ 55 331
+ 238 2008
= 12087 1
+ 1 331
+ 5 2008
= 12090 8
refl 12089
law 12092
subst 12091 331 1048 5417 12093
+ 1 2008
= 12087 12095
refl 12086
law 12097
subst 12096 55 1 11141 12098
subst 12088 12089 11705 12094 12099
* 5532 1
+ 55 1418
= 12101 12102
spec 10773 117 10774
spec 12103 1 12104
subst 12085 12086 11705 12100 12105
= 645 64
refl 381
law 12108
subst 12107 376 5476 11584 12109
subst 12082 12083 11705 12106 12110
refl 521
law 12112
subst 12081 381 11705 12111 12113
subst 12031 12063 12032 12080 12114
subst 12031 12032 11706 12062 12115
refl 523
law 12117
subst 12030 521 11706 12116 12118
subst 11704 12023 11707 12028 12119
subst 11704 11707 11636 12022 12120
refl 524
law 12122
subst 11703 523 11636 12121 12123
subst 11209 11637 11220 11702 12124
subst 11209 11220 528 11632 12125
gen 12126
gen 12127
gen 12128
gen 12129
mp 533 11205 12130
intro 12131
imp 500 9977
all 12133
imp 12134 89
all 12135
imp 12136 89
imp 209 12137
all 12138
spec 12138 1 1724
spec 97 1 1724
mp 97 12140 12141
intro 12142
imp 380 9977
all 12144
imp 12145 89
all 12146
imp 12147 89
imp 456 12148
imp 12138 12149
all 12150
= 7 0
imp 12152 89
all 12153
imp 12154 89
imp 12155 511
all 12156
imp 12157 89
all 12158
imp 12159 89
imp 102 12160
ind 12138
* 6 117
s 12163
* 12164 1
* 258 0
s 12166
= 12165 12167
imp 12168 89
all 12169
imp 12170 89
imp 12155 12171
all 12172
spec 12158 0 1724
spec 186 1 1724
imp 102 191
imp 256 12176
= 742 17
imp 12178 89
all 12179
imp 12180 89
imp 113 6358
imp 12181 12182
all 12183
spec 130 198 1724
spec 12184 0 12185
spec 12177 1 12186
mp 12155 12187 1724
mp 102 12188 2171
mp 185 12175 12189
intro 12190
dne 12191
intro 12192
gen 12193
mp 12173 12174 12194
intro 12195
intro 12196
mp 12161 12162 12197
spec 9172 5 9173
mp 107 12199 9175
mp 456 12200 1724
mp 209 1724 12201
= 7 638
imp 12203 89
all 12204
imp 12205 89
* 8653 17
s 12207
= 9987 12208
imp 12209 89
all 12210
imp 12211 89
imp 12206 12212
all 12213
imp 12214 89
all 12215
imp 12216 89
* 461 5
= 12218 10181
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
all 12223
= 118 117
imp 12225 89
all 12226
imp 12227 89
* 591 5
= 12229 10192
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 9968 12236
imp 10120 12237
imp 8651 12238
imp 8648 12239
imp 8206 2784
imp 322 12241
all 12242
* 762 5
s 10217
= 12244 12245
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 456 12252
imp 8778 12253
imp 12243 12254
imp 8697 12255
all 12256
= 309 596
imp 12258 89
all 12259
imp 12260 89
imp 441 2840
imp 322 12262
all 12263
* 795 5
* 7915 1
s 12266
= 12265 12267
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 456 12274
imp 452 12275
imp 12264 12276
imp 12261 12277
all 12278
all 12279
spec 477 117 1724
spec 12280 17 12281
spec 12257 17 12282
spec 12240 5 12283
mp 437 12284 1724
mp 448 12285 1724
spec 97 17 1724
mp 12228 12286 12287
mp 817 12288 1724
= 7 640
imp 12290 89
all 12291
imp 12292 89
* 10322 17
s 12294
= 10354 12295
imp 12296 89
all 12297
imp 12298 89
imp 12293 12299
all 12300
imp 12301 89
all 12302
imp 12303 89
= 7 866
imp 12305 89
all 12306
imp 12307 89
* 8922 1
* 8953 17
s 12310
= 12309 12311
imp 12312 89
all 12313
imp 12314 89
imp 12308 12315
all 12316
imp 12317 89
all 12318
imp 12319 89
* 132 12295
+ 12321 17
* 10322 12322
s 12323
= 10354 12324
imp 12325 89
all 12326
imp 12327 89
imp 12293 12328
all 12329
* 17 10181
+ 12331 1
spec 12318 12332 1724
* 795 1
= 12334 5
imp 12335 89
all 12336
imp 12337 89
s 10431
* 10036 12339
* 117 12339
+ 12341 5
* 8653 12342
s 12343
= 1 12324
* 10322 1
s 12346
* 132 12347
+ 12348 1
* 10322 12349
s 12350
* 10324 12347
= 12351 12352
* 8953 1
s 12354
* 5 12355
+ 12356 1
* 8953 12357
s 12358
* 8953 5
s 12360
* 12361 12355
= 12359 12362
all 12363
spec 488 8653 1724
spec 12364 117 12365
spec 12353 5 12366
refl 12344
law 12368
subst 12345 12344 12340 12367 12369
= 1 132
imp 12371 89
* 10324 12295
= 10354 12373
imp 12374 89
all 12375
imp 12376 89
* 8953 272
s 12378
= 12334 12379
imp 12380 89
all 12381
imp 12382 89
* 12379 5
= 12334 12384
imp 12385 89
all 12386
imp 12387 89
imp 12383 12388
= 10274 17
imp 12390 89
all 12391
imp 12392 89
= 10274 69
imp 12394 89
all 12395
imp 12396 89
imp 12393 12397
all 12398
* 198 589
s 12400
spec 342 12401 1724
spec 12399 10036 12402
spec 12389 12339 12403
= 7 272
imp 12405 89
all 12406
imp 12407 89
= 12309 12379
imp 12409 89
all 12410
imp 12411 89
imp 10351 12412
spec 12413 1 1724
spec 214 132 9924
spec 345 1 1724
spec 344 132 12416
mp 12293 12417 1724
mp 2748 12415 12418
mp 12372 12419 1724
mp 12408 12414 12420
mp 10358 12404 12421
mp 12377 1724 12422
intro 12423
* 8953 117
s 12425
* 12379 12426
= 12309 12427
imp 12428 89
all 12429
imp 12430 89
subst 5190 1 132 1724 5196
* 866 767
s 12433
* 12434 1
= 12435 5
imp 12436 89
all 12437
imp 12438 89
* 12339 10036
= 1 12373
* 10324 1
* 1 10324
= 12442 12443
spec 66 10036 1724
spec 12444 12339 12445
refl 12340
law 12447
subst 12441 12340 12440 12446 12448
* 7885 1
= 12450 12295
imp 12451 89
all 12452
imp 12453 89
= 12435 12426
imp 12455 89
all 12456
imp 12457 89
* 12426 5
= 12435 12459
imp 12460 89
all 12461
imp 12462 89
imp 12458 12463
* 1286 800
s 12465
* 12466 1
= 12467 17
imp 12468 89
all 12469
imp 12470 89
= 12467 69
imp 12472 89
all 12473
imp 12474 89
imp 12471 12475
all 12476
spec 342 7856 1724
spec 12477 12339 12478
spec 12464 10036 12479
* 7856 17
= 12481 12339
spec 12452 17 1724
mp 12482 12483 1724
intro 12484
mp 12454 12480 12485
subst 12439 12440 12340 12449 12486
subst 12431 132 1 12432 12487
mp 12377 1724 12488
intro 12489
mp 12372 12424 12490
intro 12491
dne 12492
subst 12338 12340 12344 12370 12493
intro 12494
gen 12495
mp 12330 12333 12496
intro 12497
mp 12320 1724 12498
intro 12499
gen 12500
mp 12221 1724 12501
intro 12502
dne 12503
mp 12304 1724 12504
intro 12505
gen 12506
mp 12224 12289 12507
intro 12508
dne 12509
mp 12217 1724 12510
intro 12511
gen 12512
mp 12136 12202 12513
intro 12514
dne 12515
intro 12516
intro 12517
gen 12518
mp 12151 12198 12519
mp 12139 12143 12520
intro 12521
intro 12522
gen 12523
gen 12524
mp 520 12132 12525
intro 12526
s 153
* 17 12528
+ 12529 5
* 117 12530
s 12531
= 12532 1
* 17 17
* 5 12534
* 1 12535
+ 1369 3656
+ 12536 12537
+ 51 12538
s 426
* 12540 12528
= 1 12541
= 12541 1
+ 51 3656
+ 51 1369
* 12544 12545
+ 51 3889
+ 51 4571
* 12547 12548
= 12549 1
+ 12536 3656
+ 12545 12551
* 5 11213
+ 12553 3889
+ 12548 12554
= 12555 1
+ 1369 12551
+ 51 12557
+ 4571 12554
+ 51 12559
= 12560 309
+ 12553 1
+ 4571 12562
+ 4571 1
+ 12553 12564
= 12563 12565
+ 4550 8
+ 4550 1
+ 5 12568
= 12567 12569
all 12570
spec 34 1369 1724
spec 12571 12536 12572
spec 12566 3656 12573
refl 12558
law 12575
subst 12561 12557 12538 12574 12576
+ 12548 1
+ 51 12564
= 12578 12579
+ 10769 1
= 12581 12038
all 12582
spec 23 51 1724
spec 12583 1369 12584
spec 12580 12551 12585
subst 12556 12558 12539 12577 12586
* 51 12545
* 3656 12545
+ 12588 12589
* 51 12548
* 3889 12548
+ 12591 12592
= 12593 1
+ 12545 12589
+ 12548 12592
= 12596 12578
= 12592 1
+ 3656 12536
+ 3889 1
+ 1 3889
= 12600 12601
spec 15 3656 1724
spec 12602 12536 12603
* 3656 1369
+ 11514 12605
* 3889 51
* 3889 4571
+ 12607 12608
= 12609 1
+ 3656 12605
+ 3889 12608
= 12612 12600
= 12608 1
* 1 12534
* 5 12615
* 5 11212
* 17 12617
= 12618 1
* 64 12534
spec 11523 12534 11524
* 59 12534
* 69 11212
* 1 11212
= 12623 12624
= 70 1369
spec 66 5 1724
spec 12626 1 12627
refl 12622
law 12629
subst 12625 59 64 12628 12630
= 1 12623
spec 4579 1 4580
spec 84 12534 12633
subst 12632 12622 12616 12634 12630
subst 12619 12622 12620 12631 12635
subst 12619 12620 12536 12621 12636
* 17 1369
* 5 12638
* 117 4571
* 17 12640
= 12641 70
= 12640 1
* 1369 17
* 4571 1
* 5 331
= 12645 12646
spec 85 17 5413
spec 12647 17 12648
* 70 17
* 153 117
= 12651 1048
= 331 1048
spec 66 17 1724
spec 12653 1 12654
refl 12650
law 12656
subst 12652 70 1369 12655 12657
= 1 12651
spec 11453 1 11454
spec 4578 17 12660
subst 12659 12650 12638 12661 12657
subst 12643 12650 12644 12658 12662
subst 12643 12644 12615 12649 12663
refl 12639
law 12665
subst 12642 12638 12615 12664 12666
* 17 331
= 11541 12668
spec 4579 17 4580
spec 12669 1369 12670
subst 12614 12639 12616 12667 12671
subst 12614 12616 12536 12637 12672
refl 12611
law 12674
subst 12613 12605 12536 12673 12675
+ 1 12608
= 12609 12677
spec 53 3656 1724
refl 12606
law 12680
subst 12678 11514 3656 12679 12681
subst 12610 12611 12599 12676 12682
* 3889 309
+ 12607 11541
= 12684 12685
* 4559 8
+ 4562 11450
= 12687 12688
all 12689
spec 74 3656 1724
spec 12690 51 12691
spec 12686 1369 12692
subst 12598 12606 12599 12683 12693
subst 12598 12599 12551 12604 12694
refl 12595
law 12696
subst 12597 12589 12551 12695 12697
+ 1 12592
= 12593 12699
= 12591 1
* 51 51
* 51 1369
+ 12702 12703
* 51 4571
+ 12702 12705
= 12706 1
+ 51 12703
+ 51 12705
= 12709 309
spec 56 1369 1724
refl 12708
law 12712
subst 12710 12703 1369 12711 12713
+ 1 12705
= 12706 12715
spec 56 51 1724
refl 12704
law 12718
subst 12716 12702 51 12717 12719
subst 12707 12708 12545 12714 12720
* 51 309
+ 12702 55
= 12722 12723
spec 12007 51 12008
spec 12724 1369 12725
subst 12701 12704 12545 12721 12726
refl 12590
law 12728
subst 12700 12588 12545 12727 12729
subst 12594 12595 12552 12698 12730
* 12547 1
+ 55 11541
= 12732 12733
spec 10773 3656 10774
spec 12734 12545 12735
subst 12550 12590 12552 12731 12736
subst 12550 12552 12539 12587 12737
* 12544 479
* 12547 12528
= 12740 12732
= 12528 1
+ 1369 51
+ 1 4571
= 12564 12744
spec 15 1369 1724
spec 12745 51 12746
s 1369
+ 4571 51
= 1 12749
= 12749 1
+ 1369 0
s 12752
+ 4571 0
s 12754
= 12755 198
add0 1369
law 12757
refl 12753
law 12759
subst 12756 12752 1369 12758 12760
addS 1369 0
law 12762
subst 12751 12753 12748 12761 12763
refl 12743
law 12765
subst 12750 12743 12748 12764 12766
= 12528 198
refl 479
law 12769
subst 12768 70 1369 12655 12770
subst 12742 12748 12743 12767 12771
subst 12742 12743 12545 12747 12772
refl 12739
law 12774
subst 12741 479 12545 12773 12775
* 1 12528
= 12541 12777
= 12540 1
+ 3656 51
spec 12602 51 12603
s 3656
+ 3889 51
= 1 12783
= 12783 1
+ 3656 0
s 12786
+ 3889 0
s 12788
= 12789 198
add0 3656
law 12791
refl 12787
law 12793
subst 12790 12786 3656 12792 12794
addS 3656 0
law 12796
subst 12785 12787 12782 12795 12797
refl 12780
law 12799
subst 12784 12780 12782 12798 12800
= 12540 198
spec 12653 5 12654
refl 484
law 12804
subst 12802 69 3656 12803 12805
subst 12779 12782 12780 12801 12806
subst 12779 12780 12544 12781 12807
refl 485
law 12809
subst 12778 484 12544 12808 12810
subst 12543 12739 12546 12776 12811
subst 12543 12546 12539 12738 12812
subst 12542 485 12539 12813 12810
+ 12538 51
+ 4571 3889
+ 12553 12816
+ 12817 51
= 12818 1
+ 51 12537
+ 12536 12820
+ 12553 309
+ 51 12562
= 12822 12823
* 17 11234
+ 12825 8
+ 12825 1
+ 5 12827
= 12826 12828
all 12829
spec 34 12536 1724
spec 12830 51 12831
spec 12824 12537 12832
+ 12537 51
+ 12536 12834
+ 12816 51
+ 12553 12836
= 12837 12562
= 12836 1
+ 1369 12544
+ 4571 309
= 12841 12579
spec 12571 51 12572
spec 12842 3656 12843
+ 1369 12780
+ 4571 12783
= 12846 12564
refl 12845
law 12848
subst 12847 12780 12544 12781 12849
+ 12816 1
+ 4571 12600
= 12851 12852
+ 4550 5
+ 12854 1
= 12855 12567
all 12856
spec 23 1369 1724
spec 12857 3656 12858
spec 12853 51 12859
subst 12839 12845 12840 12850 12860
subst 12839 12840 12820 12844 12861
refl 12835
law 12863
subst 12838 12834 12820 12862 12864
+ 12817 1
+ 12553 12851
= 12866 12867
+ 12825 5
+ 12869 1
= 12870 12826
all 12871
spec 23 12536 1724
spec 12872 12537 12873
spec 12868 51 12874
subst 12819 12835 12821 12865 12875
subst 12819 12821 12539 12833 12876
s 12538
= 1 12818
+ 12538 0
s 12880
+ 12817 0
s 12882
= 12883 198
add0 12538
law 12885
refl 12881
law 12887
subst 12884 12880 12538 12886 12888
addS 12538 0
law 12890
subst 12819 12881 12878 12889 12891
refl 12815
law 12893
subst 12879 12815 12878 12892 12894
= 12532 198
= 12531 1
* 1 3656
+ 12898 5
+ 1 12899
* 17 12900
* 5 3889
+ 12902 17
+ 5 12903
* 117 12904
= 12905 1
* 17 12899
+ 70 12907
* 117 12903
+ 153 12909
= 12910 1
+ 1369 12907
+ 4571 12909
= 12913 12564
= 12909 1
* 17 12898
+ 12916 69
* 117 12902
+ 12918 426
= 12919 1
+ 12536 69
+ 12553 426
= 12922 12562
refl 12921
law 12924
subst 12923 69 3656 12803 12925
+ 1 426
= 12919 12927
= 12918 1
* 17 3656
* 1 12930
* 5 11903
= 12932 59
= 11903 1
* 3656 17
spec 12669 17 12670
* 69 17
= 11909 1048
refl 12937
law 12939
subst 12938 69 3656 12803 12940
= 1 11909
* 117 70
= 1225 12943
spec 11453 5 11454
spec 12944 17 12945
subst 12942 12937 12930 12946 12940
subst 12934 12937 12935 12941 12947
subst 12934 12935 12535 12936 12948
refl 12931
law 12950
subst 12933 12930 12535 12949 12951
* 1369 3656
spec 12647 3656 12648
* 70 3656
* 153 3889
= 12956 11211
refl 12955
law 12958
subst 12957 70 1369 12655 12959
= 1 12956
spec 4578 3656 12660
subst 12961 12955 12916 12962 12959
subst 12929 12955 12953 12960 12963
subst 12929 12953 12931 12954 12964
subst 12929 12931 12536 12952 12965
refl 12917
law 12967
subst 12928 12916 12536 12966 12968
subst 12920 12921 12551 12926 12969
+ 12902 1
* 117 12971
+ 12918 331
= 12972 12973
spec 11423 12898 11424
spec 12974 5 12975
subst 12915 12917 12551 12970 12976
refl 12912
law 12978
subst 12914 12907 12551 12977 12979
+ 1 12909
= 12910 12981
refl 12908
law 12983
subst 12982 70 1369 12655 12984
subst 12911 12912 12557 12980 12985
spec 11423 1 11424
spec 10621 12899 12987
subst 12906 12908 12557 12986 12988
subst 12906 12557 12538 12574 12989
= 12531 331
= 12530 1
+ 12899 1
+ 12903 5
= 12994 1
+ 12898 13
+ 12902 8
+ 5 12971
= 12997 12998
* 17 4559
+ 13000 8
+ 13000 1
+ 5 13002
= 13001 13003
all 13004
spec 34 12898 1724
spec 13005 1 13006
spec 12999 5 13007
+ 12898 8
+ 12902 18
= 13010 12971
refl 13009
law 13012
subst 13011 8 13 10811 13013
+ 12903 1
+ 12902 25
= 13015 13016
+ 13000 5
+ 13018 1
= 13019 13001
all 13020
spec 23 12898 1724
spec 13021 5 13022
spec 13017 1 13023
subst 12995 13009 12996 13014 13024
subst 12995 12996 12900 13008 13025
= 12530 13
= 12529 1
* 5 12545
* 17 12548
= 13030 1
+ 5 12898
spec 9946 12898 9947
* 5 1369
+ 10605 13034
* 17 4571
+ 10608 13036
= 13037 1
+ 5 13034
+ 17 13036
= 13040 25
= 13036 1
* 64 17
spec 11523 17 11524
* 59 17
* 69 117
= 13046 1048
refl 13045
law 13048
subst 13047 59 64 12628 13049
= 1 13046
spec 84 17 12633
subst 13051 13045 13034 13052 13049
subst 13042 13045 13043 13050 13053
subst 13042 13043 12898 13044 13054
refl 13039
law 13056
subst 13041 13034 12898 13055 13057
+ 1 13036
= 13037 13059
refl 13035
law 13061
subst 13060 10605 5 5198 13062
subst 13038 13039 13032 13058 13063
spec 10637 1369 10638
subst 13031 13035 13032 13064 13065
subst 13031 13032 12899 13033 13066
= 12529 70
refl 480
law 13069
subst 13068 479 12545 12773 13070
subst 13028 13029 12899 13067 13071
refl 481
law 13073
subst 13027 480 12899 13072 13074
subst 12992 12993 12900 13026 13075
refl 482
law 13077
subst 12991 481 12900 13076 13078
subst 12897 12901 12538 12990 13079
refl 483
law 13081
subst 12896 482 12538 13080 13082
subst 12533 12878 12815 12895 13083
subst 12533 12815 12539 12877 13084
subst 12533 12539 485 12814 13085
gen 13086
gen 13087
gen 13088
mp 489 12527 13089
intro 13090
* 7232 5
* 7856 1
s 13093
= 13092 13094
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
= 58 272
imp 13102 89
all 13103
spec 8650 198 1724
spec 313 1 1724
mp 313 13105 13106
= 118 132
imp 13108 89
all 13109
imp 13110 89
imp 712 191
imp 8501 13112
spec 12184 17 12185
spec 13113 117 13114
+ 198 5
= 13116 17
spec 498 5 1724
+ 6 17
= 13119 1
+ 51 13
+ 173 5
= 1 13122
= 13122 1
+ 5474 5
= 13125 1
+ 51 18
= 13127 309
refl 12038
law 13129
subst 13128 8 13 10811 13130
+ 5474 1
+ 51 25
= 13132 13133
spec 12583 5 12584
spec 13134 1 13135
subst 13126 12038 13121 13131 13136
= 13122 13
= 173 1
+ 5 51
spec 9946 51 9947
= 1 5502
= 5502 1
+ 5 0
s 13144
= 5510 198
add0 5
law 13147
refl 13145
law 13149
subst 13146 13144 5 13148 13150
addS 5 0
law 13152
subst 13143 13145 6 13151 13153
refl 13140
law 13155
subst 13142 13140 6 13154 13156
subst 13139 13140 10769 13141 13157
refl 7
law 13159
subst 13138 6 10769 13158 13160
subst 13124 12581 13121 13137 13161
subst 13123 7 13121 13162 13160
+ 309 5
spec 12583 1 12584
spec 12582 5 13165
= 13119 42
= 6 1
+ 1 51
spec 15 1 1724
spec 14 51 13170
= 1 13140
= 13140 1
+ 1 0
s 13174
= 13145 198
add0 1
law 13177
refl 13175
law 13179
subst 13176 13174 1 13178 13180
addS 1 0
law 13182
subst 13173 13175 198 13181 13183
refl 13169
law 13185
subst 13172 13169 198 13184 13186
subst 13168 13169 309 13171 13187
refl 13116
law 13189
subst 13167 198 309 13188 13190
subst 13120 13164 13121 13166 13191
subst 13120 13121 7 13163 13192
subst 13120 7 17 1724 13193
mp 13117 13118 13194
intro 13195
mp 500 13115 13196
mp 13111 13197 1724
mp 9968 13107 13198
* 8800 5
s 12450
= 13200 13201
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
* 7232 1
* 7231 7231
* 7231 13210
s 13211
= 13209 13212
imp 13213 89
all 13214
= 309 7231
imp 13216 89
all 13217
imp 13218 89
spec 424 457 1724
= 309 645
imp 13221 89
all 13222
imp 13223 89
imp 322 13224
imp 10128 13225
spec 329 173 1724
spec 13226 272 13227
mp 10124 13228 10159
mp 8697 13229 1724
mp 13219 13220 13230
* 640 767
s 13232
* 13233 5
s 12435
= 13234 13235
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
* 638 17
* 638 8799
* 13243 13244
+ 13245 5
* 8800 13246
= 13247 13201
imp 13248 89
all 13249
imp 13250 89
* 376 7231
* 4781 13252
+ 13253 1
spec 13240 13254 1724
* 7232 13254
* 7856 13253
s 13257
= 13256 13258
spec 13249 13253 1724
= 13247 1
* 7232 13253
+ 13262 13209
* 8800 13245
+ 13264 13200
= 13265 1
+ 13262 13212
* 8799 8799
* 8799 13268
s 13269
+ 13264 13270
= 13271 1
* 590 13253
s 13273
+ 13262 13274
* 7794 13245
s 13276
+ 13264 13277
= 13278 1
+ 7232 590
* 13280 13253
s 13281
+ 8800 7794
* 13283 13245
s 13284
* 1 13245
s 13286
= 13285 13287
= 1 7885
= 7885 1
+ 376 173
* 13291 589
s 13292
+ 638 376
* 13294 596
s 13295
= 13296 1
+ 7231 590
s 13298
= 1 13283
+ 8800 1
+ 8799 1
s 13302
= 13301 13303
spec 11 7231 1724
spec 13304 590 13305
refl 13280
law 13307
subst 13300 13280 13299 13306 13308
= 13296 198
* 13294 1
+ 648 381
= 13311 13312
+ 640 5
* 13314 1
+ 9400 59
= 13315 13316
all 13317
spec 80 376 1724
spec 13318 173 13319
spec 13313 589 13320
refl 13293
law 13322
subst 13310 13292 13298 13321 13323
subst 13297 13299 13280 13309 13324
s 5307
= 7885 13326
+ 376 17
s 13328
= 1 13294
addS 376 17
law 13331
refl 13291
law 13333
subst 13330 13291 13329 13332 13334
= 640 198
+ 638 117
= 1 13337
refl 13328
law 13339
subst 13338 13328 132 1724 13340
refl 638
law 13342
subst 13336 132 13328 13341 13343
subst 10780 13329 13291 13335 13344
refl 7856
law 13346
subst 13327 638 13291 13345 13347
subst 13290 13293 13280 13325 13348
subst 13289 7856 13280 13349 13347
refl 13282
law 13351
subst 13288 13280 7856 13350 13352
+ 13262 13273
s 13354
+ 13264 13276
s 13356
= 13357 198
= 1 13284
* 13283 1
* 8800 1
* 7794 1
+ 13361 13362
= 13360 13363
+ 13233 5
* 13365 1
* 13233 1
+ 13367 59
= 13366 13368
all 13369
spec 80 7232 1724
spec 13370 590 13371
spec 13364 13253 13372
refl 13281
law 13374
subst 13359 13281 13354 13373 13375
refl 13355
law 13377
subst 13358 13354 13281 13376 13378
addS 13262 13273
law 13380
subst 13279 13355 13282 13379 13381
subst 13279 13282 13258 13353 13382
+ 13264 198
= 13271 13384
= 1 13276
= 13276 1
* 173 4781
* 589 13252
* 13388 13389
* 596 13244
* 1 13391
= 13392 13269
* 376 13243
= 1 13394
= 13394 1
* 173 5
* 376 13397
* 376 17
* 638 13399
= 13400 648
refl 13398
law 13402
subst 13401 13397 589 1724 13403
+ 12902 4571
+ 3656 13405
+ 5 13406
= 1 13400
= 13400 1
+ 5 3656
* 5476 13410
* 5532 11215
= 13412 1
+ 13410 13405
+ 11215 1
+ 17 12600
= 13415 13416
spec 10512 3656 10513
spec 13417 13405 13418
* 51 13410
* 117 13410
+ 13420 13421
* 51 11215
* 132 11215
+ 13423 13424
= 13425 1
+ 13410 13421
+ 11215 13424
= 13428 13415
= 13424 1
+ 4571 12902
+ 1 4550
= 12568 13432
spec 15 4571 1724
spec 13433 12902 13434
* 117 3656
+ 153 13436
* 132 3889
+ 151 13438
= 13439 1
+ 4571 13436
+ 4550 13438
= 13442 12568
= 13438 1
* 5 426
* 17 4548
= 13446 70
refl 13445
law 13448
subst 13447 426 3889 11610 13449
* 4571 17
spec 4575 17 4581
* 153 17
* 151 117
= 13454 1048
refl 13453
law 13456
subst 13455 153 4571 4587 13457
= 1 13454
spec 4593 17 4599
subst 13459 13453 13436 13460 13457
subst 13444 13453 13451 13458 13461
subst 13444 13451 13445 13452 13462
subst 13444 13445 12902 13450 13463
refl 13441
law 13465
subst 13443 13436 12902 13464 13466
+ 1 13438
= 13439 13468
refl 13437
law 13470
subst 13469 153 4571 4587 13471
subst 13440 13441 13431 13467 13472
* 132 25
+ 151 1418
= 13474 13475
* 272 8
+ 1938 1273
= 13477 13478
all 13479
spec 74 117 1724
spec 13480 5 13481
spec 13476 3656 13482
subst 13430 13437 13431 13473 13483
subst 13430 13431 13405 13435 13484
refl 13427
law 13486
subst 13429 13421 13405 13485 13487
+ 1 13424
= 13425 13489
= 13423 1
* 51 3656
+ 238 13492
+ 2704 11982
= 13494 1
+ 5 13492
+ 17 11982
= 13497 25
spec 56 3656 1724
refl 13496
law 13500
subst 13498 13492 3656 13499 13501
+ 1 11982
= 13494 13503
refl 13493
law 13505
subst 13504 238 5 11996 13506
subst 13495 13496 13410 13502 13507
spec 12003 3656 12009
subst 13491 13493 13410 13508 13509
refl 13422
law 13511
subst 13490 13420 13410 13510 13512
subst 13426 13427 13414 13488 13513
spec 12103 13410 12104
subst 13413 13422 13414 13514 13515
subst 13413 13414 13407 13419 13516
* 5476 13397
* 5532 13399
= 13519 12101
= 13399 1
* 5474 5
* 5476 17
= 13523 1
+ 238 69
+ 2704 426
= 13526 1
+ 5 69
+ 17 426
= 13529 25
refl 13528
law 13531
subst 13530 69 3656 12803 13532
= 13526 12927
refl 13525
law 13535
subst 13534 238 5 11996 13536
subst 13527 13528 13410 13533 13537
= 12083 12086
spec 10773 17 10774
spec 13539 5 13540
subst 13524 13525 13410 13538 13541
= 13399 1369
refl 13397
law 13544
subst 13543 173 5474 5522 13545
subst 13521 13522 13410 13542 13546
refl 13518
law 13548
subst 13520 13397 13410 13547 13549
* 1 13399
= 13400 13551
subst 13552 376 5476 11584 13403
subst 13409 13518 13411 13550 13553
subst 13409 13411 13407 13517 13554
subst 13408 13398 13407 13555 13403
+ 5 4571
* 5474 13557
+ 17 4550
* 5476 13559
= 13560 1
+ 3656 12902
+ 13557 13562
+ 3889 13000
+ 13559 13564
= 13565 1
+ 4571 13562
+ 5 13567
+ 4550 13564
+ 17 13569
= 13570 25
= 13569 1
+ 3656 13431
+ 4550 13000
+ 3889 13574
= 13575 12600
refl 13573
law 13577
subst 13576 13431 13405 13435 13578
+ 4550 12600
+ 3889 12568
= 13580 13581
+ 874 8
+ 874 1
+ 5 13584
= 13583 13585
all 13586
spec 34 4571 1724
spec 13587 3656 13588
spec 13582 12902 13589
subst 13572 13573 13406 13579 13590
refl 13568
law 13592
subst 13571 13567 13406 13591 13593
+ 13559 1
+ 17 12568
= 13595 13596
spec 10512 4571 10513
spec 13597 13562 13598
subst 13566 13568 13407 13594 13599
* 51 13557
* 17 13557
+ 13601 13602
* 51 13559
* 117 13559
+ 13604 13605
= 13606 1
+ 13557 13602
+ 13559 13605
= 13609 13595
= 13605 1
+ 69 13036
* 117 4550
+ 426 13613
= 13614 1
+ 3656 13036
+ 3889 13613
= 13617 12600
= 13613 1
* 3656 117
spec 12669 117 12670
* 426 132
= 13622 3312
refl 13046
law 13624
subst 13623 69 3656 12803 13625
= 1 13622
spec 12944 117 12945
subst 13627 13046 13036 13628 13625
subst 13619 13046 13620 13626 13629
subst 13619 13620 12902 13621 13630
refl 13616
law 13632
subst 13618 13036 12902 13631 13633
+ 1 13613
= 13614 13635
refl 13612
law 13637
subst 13636 69 3656 12803 13638
subst 13615 13616 13562 13634 13639
* 117 25
+ 426 331
= 13641 13642
spec 11423 5 11424
spec 13643 4571 13644
subst 13611 13612 13562 13640 13645
refl 13608
law 13647
subst 13610 13602 13562 13646 13648
+ 1 13605
= 13606 13650
= 13604 1
+ 238 12705
* 51 4550
+ 2704 13654
= 13655 1
+ 5 12705
+ 17 13654
= 13658 25
spec 56 4571 1724
refl 13657
law 13661
subst 13659 12705 4571 13660 13662
+ 1 13654
= 13655 13664
refl 13653
law 13666
subst 13665 238 5 11996 13667
subst 13656 13657 13557 13663 13668
spec 12003 4571 12009
subst 13652 13653 13557 13669 13670
refl 13603
law 13672
subst 13651 13601 13557 13671 13673
subst 13607 13608 13563 13649 13674
spec 13539 13557 13540
subst 13561 13603 13563 13675 13676
subst 13561 13563 13407 13600 13677
* 5474 4781
* 5476 13243
= 13680 12083
= 13243 1
* 5476 5
* 5532 17
= 13684 1
+ 238 153
+ 2704 151
= 13687 1
+ 5 153
+ 17 151
= 13690 25
refl 13689
law 13692
subst 13691 153 4571 4587 13693
+ 1 151
= 13687 13695
refl 13686
law 13697
subst 13696 238 5 11996 13698
subst 13688 13689 13557 13694 13699
spec 12103 5 12104
subst 13685 13686 13557 13700 13701
= 13243 1369
refl 4781
law 13704
subst 13703 376 5476 11584 13705
subst 13682 13683 13557 13702 13706
refl 13679
law 13708
subst 13681 4781 13557 13707 13709
* 1 13243
= 13394 13711
refl 13388
law 13713
subst 13712 173 5474 5522 13714
subst 13396 13679 13558 13710 13715
subst 13396 13558 13407 13678 13716
subst 13396 13407 13398 13556 13717
subst 13396 13398 7231 13404 13718
subst 13395 13388 7231 13719 13714
* 8799 1
= 13721 13269
= 1 13391
= 13391 1
* 589 376
* 13725 7231
* 596 638
* 13727 8799
* 1 8799
= 13728 13729
= 2117 5307
spec 66 589 1724
spec 13731 376 13732
refl 13726
law 13734
subst 13730 13725 7231 13733 13735
= 1 13728
* 13727 1
* 596 648
= 13738 13739
* 767 5
* 13741 1
* 767 59
= 13742 13743
all 13744
spec 86 589 1724
spec 13745 376 13746
spec 13740 7231 13747
subst 13737 13726 13389 13748 13735
subst 13724 13726 13210 13736 13749
refl 13389
law 13751
subst 13723 13389 13210 13750 13752
refl 13211
law 13754
subst 13722 13210 13389 13753 13755
subst 13393 7231 13388 13720 13756
* 13243 1
* 7794 13758
* 13394 2117
= 13759 13760
* 7840 59
* 645 2512
= 13762 13763
all 13764
* 6162 59
* 1021 70
= 13766 13767
all 13768
all 13769
spec 432 173 1724
spec 13770 589 13771
spec 13765 4781 13772
spec 13761 13252 13773
subst 13387 13390 13211 13757 13774
refl 13273
law 13776
subst 13386 13273 13211 13775 13777
refl 13267
law 13779
subst 13385 13211 13273 13778 13780
subst 13272 13275 13258 13383 13781
+ 13264 1
= 13265 13783
refl 13263
law 13785
subst 13784 13209 13212 1724 13786
subst 13266 13267 13258 13782 13787
+ 13245 1
* 8800 13789
+ 13264 13361
= 13790 13791
* 13233 8
+ 13234 13367
= 13793 13794
all 13795
spec 74 7232 1724
spec 13796 13253 13797
spec 13792 1 13798
subst 13261 13263 13258 13788 13799
mp 13259 13260 13800
intro 13801
mp 13251 13255 13802
intro 13803
mp 13242 1724 13804
intro 13805
gen 13806
mp 13215 13231 13807
intro 13808
dne 13809
mp 13208 1724 13810
intro 13811
gen 13812
mp 13104 13199 13813
intro 13814
dne 13815
mp 13101 1724 13816
intro 13817
gen 13818
mp 455 1724 13819
intro 13820
dne 13821
intro 13822
intro 13823
intro 13824
intro 13825
gen 13826
gen 13827
gen 13828
gen 13829
mp 478 13091 13830
intro 13831
* 4548 69
= 13833 1
* 117 83
* 117 69
* 132 13836
= 13837 1
* 117 11522
* 151 153
= 1 13840
spec 4593 70 4599
refl 428
law 13843
subst 13841 428 13839 13842 13844
= 13837 1418
= 13836 1
* 17 153
= 1 13848
= 13848 1
= 13848 70
refl 11522
law 13852
subst 13851 70 1369 12655 13853
subst 13850 13034 12898 13055 13854
subst 13849 11522 12898 13855 13853
* 17 64
= 13436 1
* 1 69
= 13445 59
refl 13859
law 13861
subst 13860 69 3656 12803 13862
* 1369 5
spec 12647 5 12648
* 70 5
= 13453 1369
refl 13866
law 13868
subst 13867 70 1369 12655 13869
= 1 13453
spec 4578 5 12660
subst 13871 13866 13857 13872 13869
subst 13858 13866 13864 13870 13873
subst 13858 13864 13859 13865 13874
subst 13858 13859 12898 13863 13875
= 13836 331
refl 83
law 13878
subst 13877 59 64 12628 13879
subst 13847 13857 12898 13876 13880
subst 13847 12898 11522 13856 13881
refl 13835
law 13883
subst 13846 83 11522 13882 13884
subst 13838 13839 428 13845 13885
spec 11918 59 11919
subst 13834 13835 428 13886 13887
gen 13888
gen 13889
gen 13890
gen 13891
mp 433 13832 13892
intro 13893
spec 415 1 1724
mp 322 13895 1724
* 173 1
* 17 12534
s 13898
= 13897 13899
imp 13900 89
all 13901
imp 13902 89
s 59
* 6 13904
= 13905 419
spec 13901 13904 1724
s 64
* 198 13908
* 1 1
* 1 13910
s 13911
= 13909 13912
subst 1624 5 198 1724 3273
* 6 5
s 13915
* 7473 13916
= 13917 1
+ 13910 13911
+ 13910 13919
+ 13910 13920
+ 1 13921
+ 1 13922
+ 1 13923
+ 51 13924
+ 51 13925
* 198 198
* 198 13927
s 13928
* 6 6
* 6 13930
s 13931
= 1 13932
= 13932 1
+ 13925 51
+ 417 418
+ 417 13936
+ 417 13937
+ 5 13938
+ 5 13939
+ 5 13940
+ 51 13941
+ 13942 51
= 13943 1
+ 13924 51
+ 51 13945
+ 13941 51
+ 51 13947
= 13948 309
= 13947 1
+ 51 13923
+ 1 13951
spec 12039 13923 12041
+ 13923 51
+ 1 13954
+ 13940 51
+ 5 13956
= 13957 8
= 13956 1
+ 51 13922
+ 1 13960
spec 12039 13922 12041
+ 13922 51
+ 1 13963
+ 13939 51
+ 5 13965
= 13966 8
= 13965 1
+ 51 13921
+ 1 13969
spec 12039 13921 12041
+ 13921 51
+ 1 13972
+ 13938 51
+ 5 13974
= 13975 8
= 13974 1
+ 51 13920
+ 13910 13978
+ 417 309
+ 417 1
+ 51 13981
= 13980 13982
+ 12534 8
+ 12534 1
+ 5 13985
= 13984 13986
all 13987
spec 34 13910 1724
spec 13988 51 13989
spec 13983 13920 13990
+ 13920 51
+ 13910 13992
+ 13937 51
+ 417 13994
= 13995 13981
= 13994 1
+ 51 13919
+ 13910 13998
spec 13983 13919 13990
+ 13919 51
+ 13910 14001
+ 13936 51
+ 417 14003
= 14004 13981
= 14003 1
+ 51 13911
+ 13910 14007
spec 13983 13911 13990
+ 13911 51
+ 13910 14010
+ 418 51
+ 417 14012
= 14013 13981
+ 418 1
+ 1 418
= 14015 14016
spec 15 13911 1724
spec 14017 51 14018
refl 14011
law 14020
subst 14014 14010 14007 14019 14021
+ 13936 1
+ 417 14015
= 14023 14024
+ 12534 5
+ 14026 1
= 14027 13984
all 14028
spec 23 13910 1724
spec 14029 13911 14030
spec 14025 51 14031
subst 14006 14011 14008 14022 14032
subst 14006 14008 13998 14009 14033
refl 14002
law 14035
subst 14005 14001 13998 14034 14036
+ 13937 1
+ 417 14023
= 14038 14039
spec 14029 13919 14030
spec 14040 51 14041
subst 13997 14002 13999 14037 14042
subst 13997 13999 13978 14000 14043
refl 13993
law 14045
subst 13996 13992 13978 14044 14046
+ 13938 1
+ 417 14038
= 14048 14049
spec 14029 13920 14030
spec 14050 51 14051
subst 13977 13993 13979 14047 14052
subst 13977 13979 13969 13991 14053
refl 13973
law 14055
subst 13976 13972 13969 14054 14056
+ 13939 1
+ 5 14048
= 14058 14059
spec 22 13921 10554
spec 14060 51 14061
subst 13968 13973 13970 14057 14062
subst 13968 13970 13960 13971 14063
refl 13964
law 14065
subst 13967 13963 13960 14064 14066
+ 13940 1
+ 5 14058
= 14068 14069
spec 22 13922 10554
spec 14070 51 14071
subst 13959 13964 13961 14067 14072
subst 13959 13961 13951 13962 14073
refl 13955
law 14075
subst 13958 13954 13951 14074 14076
+ 13941 1
+ 5 14068
= 14078 14079
spec 22 13923 10554
spec 14080 51 14081
subst 13950 13955 13952 14077 14082
subst 13950 13952 13925 13953 14083
refl 13946
law 14085
subst 13949 13945 13925 14084 14086
+ 13942 1
+ 51 14078
= 14088 14089
spec 12583 13924 12584
spec 14090 51 14091
subst 13944 13946 13926 14087 14092
s 13925
= 1 13943
+ 13925 0
s 14096
+ 13942 0
s 14098
= 14099 198
add0 13925
law 14101
refl 14097
law 14103
subst 14100 14096 13925 14102 14104
addS 13925 0
law 14106
subst 13944 14097 14094 14105 14107
refl 13935
law 14109
subst 14095 13935 14094 14108 14110
= 13932 198
= 13931 1
+ 1 13910
+ 1 14114
+ 51 14115
* 309 14116
+ 5 417
+ 5 14118
+ 51 14119
* 10769 14120
= 14121 1
+ 1 13920
+ 14116 14123
+ 5 13937
+ 14120 14125
= 14126 1
+ 14115 14123
+ 51 14128
+ 14119 14125
+ 51 14130
= 14131 309
= 14130 1
+ 14114 14123
+ 1 14134
+ 14118 14125
+ 5 14136
= 14137 8
= 14136 1
+ 13910 14123
+ 1 14140
+ 417 14125
+ 5 14142
= 14143 8
+ 417 8
+ 5 13981
= 14145 14146
spec 13988 1 13989
spec 14147 13920 14148
refl 14141
law 14150
subst 14144 14140 13922 14149 14151
+ 14118 1
= 14153 14146
spec 22 13910 10554
spec 14154 14123 14155
subst 14139 14141 13923 14152 14156
refl 14135
law 14158
subst 14138 14134 13923 14157 14159
+ 14119 1
+ 5 14153
= 14161 14162
spec 22 14114 10554
spec 14163 14123 14164
subst 14133 14135 13924 14160 14165
refl 14129
law 14167
subst 14132 14128 13924 14166 14168
+ 14120 1
+ 51 14161
= 14170 14171
spec 12583 14115 12584
spec 14172 14123 14173
subst 14127 14129 13925 14169 14174
* 51 14116
* 1 14116
+ 14176 14177
* 51 14120
* 5 14120
+ 14179 14180
= 14181 1
+ 14116 14177
+ 14120 14180
= 14184 14170
= 14180 1
* 1 14115
+ 52 14187
* 5 14119
+ 10605 14189
= 14190 1
+ 1 14187
+ 5 14189
= 14193 8
= 14189 1
* 1 14114
+ 13910 14196
* 5 14118
+ 417 14198
= 14199 13981
* 5 8
+ 417 59
= 14201 14202
spec 73 1 10658
spec 14203 13910 14204
refl 14197
law 14206
subst 14200 14196 13919 14205 14207
spec 14203 14114 14204
subst 14195 14197 13920 14208 14209
refl 14192
law 14211
subst 14194 14187 13920 14210 14212
+ 1 14189
= 14190 14214
refl 14188
law 14216
subst 14215 52 1 10666 14217
subst 14191 14192 14123 14213 14218
spec 10673 14115 10674
subst 14186 14188 14123 14219 14220
refl 14183
law 14222
subst 14185 14177 14123 14221 14223
+ 1 14180
= 14181 14225
= 14179 1
* 51 14115
+ 12702 14228
* 51 14119
+ 12702 14230
= 14231 1
+ 51 14228
+ 51 14230
= 14234 309
= 14230 1
* 51 14114
+ 55 14237
* 51 14118
+ 238 14239
= 14240 1
+ 1 14237
+ 5 14239
= 14243 8
= 14239 1
* 51 13910
+ 55 14246
* 51 417
+ 238 14248
= 14249 1
+ 1 14246
+ 5 14248
= 14252 8
spec 56 13910 1724
refl 14251
law 14255
subst 14253 14246 13910 14254 14256
+ 1 14248
= 14249 14258
refl 14247
law 14260
subst 14259 55 1 11141 14261
subst 14250 14251 14114 14257 14262
spec 12007 1 12008
spec 12006 13910 14264
subst 14245 14247 14114 14263 14265
refl 14242
law 14267
subst 14244 14237 14114 14266 14268
+ 1 14239
= 14240 14270
refl 14238
law 14272
subst 14271 55 1 11141 14273
subst 14241 14242 14115 14269 14274
spec 12006 14114 14264
subst 14236 14238 14115 14275 14276
refl 14233
law 14278
subst 14235 14228 14115 14277 14279
+ 1 14230
= 14231 14281
refl 14229
law 14283
subst 14282 12702 51 12717 14284
subst 14232 14233 14116 14280 14285
spec 12724 14115 12725
subst 14227 14229 14116 14286 14287
refl 14178
law 14289
subst 14226 14176 14116 14288 14290
subst 14182 14183 14124 14224 14291
spec 10773 1 10774
spec 10772 14116 14293
subst 14122 14178 14124 14292 14294
subst 14122 14124 13925 14175 14295
* 309 13927
* 10769 13930
= 14298 10770
= 13930 1
* 309 309
* 10769 10769
= 14302 1
+ 309 14114
spec 12582 14114 13165
* 1 309
+ 12722 14306
* 51 10769
* 5 10769
+ 14308 14309
= 14310 1
+ 309 14306
+ 10769 14309
= 14313 12581
= 14309 1
+ 52 13910
+ 10605 417
+ 1 417
= 14317 14318
refl 14316
law 14320
subst 14319 52 1 10666 14321
spec 10673 1 10674
subst 14315 14316 14114 14322 14323
refl 14312
law 14325
subst 14314 14306 14114 14324 14326
+ 1 14309
= 14310 14328
= 14308 1
+ 12702 238
= 14331 1
+ 51 55
+ 51 238
= 14334 309
refl 14333
law 14336
subst 14335 55 1 11141 14337
+ 1 238
= 14331 14339
refl 12723
law 14341
subst 14340 12702 51 12717 14342
subst 14332 14333 309 14338 14343
spec 12724 1 12725
subst 14330 12723 309 14344 14345
refl 14307
law 14347
subst 14329 12722 309 14346 14348
subst 14311 14312 14304 14327 14349
spec 10772 309 14293
subst 14303 14307 14304 14350 14351
subst 14303 14304 14116 14305 14352
* 309 198
* 10769 6
= 14355 10770
refl 14354
law 14357
subst 14356 198 309 13188 14358
* 1 6
= 13930 14360
refl 13927
law 14362
subst 14361 198 309 13188 14363
subst 14300 14354 14301 14359 14364
subst 14300 14301 14116 14353 14365
refl 14297
law 14367
subst 14299 13927 14116 14366 14368
* 1 13930
= 13931 14370
refl 13928
law 14372
subst 14371 198 309 13188 14373
subst 14113 14297 14117 14369 14374
subst 14113 14117 13925 14296 14375
refl 13929
law 14377
subst 14112 13928 13925 14376 14378
subst 13934 14094 13935 14111 14379
subst 13934 13935 13926 14093 14380
subst 13933 13929 13926 14381 14378
+ 51 309
+ 51 14114
* 14383 14384
+ 51 10769
+ 51 14118
* 14386 14387
= 14388 1
+ 1 14123
+ 51 14390
+ 14384 14391
+ 5 14125
+ 51 14393
+ 14387 14394
= 14395 1
+ 14114 14391
+ 51 14397
+ 14118 14394
+ 51 14399
= 14400 309
= 14399 1
+ 13910 14391
+ 1 14403
+ 417 14394
+ 5 14405
= 14406 8
= 14405 1
+ 13910 14390
+ 51 14409
+ 417 14393
+ 51 14411
= 14412 309
= 14411 1
spec 14147 14123 14148
subst 14414 14141 13923 14152 14415
refl 14410
law 14417
subst 14413 14409 13923 14416 14418
spec 13983 14390 13990
subst 14408 14410 13951 14419 14420
refl 14404
law 14422
subst 14407 14403 13951 14421 14423
spec 14154 14391 14155
subst 14402 14404 13952 14424 14425
subst 14402 13952 13925 13953 14426
refl 14398
law 14428
subst 14401 14397 13925 14427 14429
+ 14387 1
+ 51 14153
= 14431 14432
spec 12583 14114 12584
spec 14433 14391 14434
subst 14396 14398 13926 14430 14435
* 51 14384
* 309 14384
+ 14437 14438
* 51 14387
* 10769 14387
+ 14440 14441
= 14442 1
+ 14384 14438
+ 14387 14441
= 14445 14431
= 14441 1
+ 1 13919
+ 14384 14448
+ 5 13936
+ 14387 14450
= 14451 1
+ 14114 14448
+ 51 14453
+ 14118 14450
+ 51 14455
= 14456 309
= 14455 1
+ 13910 14448
+ 1 14459
+ 417 14450
+ 5 14461
= 14462 8
spec 14147 13919 14148
refl 14460
law 14465
subst 14463 14459 14123 14464 14466
spec 14154 14448 14155
subst 14458 14460 14390 14467 14468
refl 14454
law 14470
subst 14457 14453 14390 14469 14471
spec 14433 14448 14434
subst 14452 14454 14391 14472 14473
* 1 14384
+ 14437 14475
* 5 14387
+ 14440 14477
= 14478 1
+ 14384 14475
+ 14387 14477
= 14481 14431
= 14477 1
+ 52 14196
+ 10605 14198
= 14485 1
+ 1 14196
+ 5 14198
= 14488 8
refl 14487
law 14490
subst 14489 14196 13919 14205 14491
+ 1 14198
= 14485 14493
refl 14484
law 14495
subst 14494 52 1 10666 14496
subst 14486 14487 14448 14492 14497
spec 10673 14114 10674
subst 14483 14484 14448 14498 14499
refl 14480
law 14501
subst 14482 14475 14448 14500 14502
+ 1 14477
= 14478 14504
= 14440 1
+ 12702 14237
+ 12702 14239
= 14508 1
+ 51 14237
+ 51 14239
= 14511 309
refl 14510
law 14513
subst 14512 14237 14114 14266 14514
= 14508 14270
refl 14507
law 14517
subst 14516 12702 51 12717 14518
subst 14509 14510 14384 14515 14519
spec 12724 14114 12725
subst 14506 14507 14384 14520 14521
refl 14476
law 14523
subst 14505 14437 14384 14522 14524
subst 14479 14480 14449 14503 14525
spec 10772 14384 14293
subst 14447 14476 14449 14526 14527
subst 14447 14449 14391 14474 14528
refl 14444
law 14530
subst 14446 14438 14391 14529 14531
+ 1 14441
= 14442 14533
refl 14439
law 14535
subst 14534 14437 14384 14522 14536
subst 14443 14444 14392 14532 14537
* 14386 1
+ 55 10770
= 14539 14540
spec 10773 309 10774
spec 14541 14384 14542
subst 14389 14439 14392 14538 14543
subst 14389 14392 13926 14436 14544
* 198 1
s 14546
* 14383 14547
* 14386 13916
= 14549 14539
= 13916 1
+ 14114 51
+ 14118 51
= 14553 1
+ 51 13910
+ 1 14555
spec 12039 13910 12041
+ 13910 51
+ 1 14558
+ 417 51
+ 5 14560
= 14561 8
= 13981 14318
spec 15 13910 1724
spec 14563 51 14564
refl 14559
law 14566
subst 14562 14558 14555 14565 14567
spec 14154 51 14155
subst 14554 14559 14556 14568 14569
subst 14554 14556 14384 14557 14570
s 14114
= 1 14553
+ 14114 0
s 14574
+ 14118 0
s 14576
= 14577 198
add0 14114
law 14579
refl 14575
law 14581
subst 14578 14574 14114 14580 14582
addS 14114 0
law 14584
subst 14554 14575 14572 14583 14585
refl 14552
law 14587
subst 14573 14552 14572 14586 14588
= 13916 198
= 13915 1
* 309 1
* 10769 5
= 14593 1
+ 55 13910
+ 238 417
= 14596 14318
refl 14595
law 14598
subst 14597 55 1 11141 14599
spec 10772 1 14293
subst 14594 14595 14114 14600 14601
= 13915 64
refl 14546
law 14604
subst 14603 198 309 13188 14605
subst 14591 14592 14114 14602 14606
refl 14547
law 14608
subst 14590 14546 14114 14607 14609
subst 14551 14572 14552 14589 14610
subst 14551 14552 14384 14571 14611
refl 14548
law 14613
subst 14550 14547 14384 14612 14614
* 1 13916
= 13917 14616
s 198
= 7473 1
+ 309 51
+ 10769 51
= 14621 1
+ 51 13169
+ 51 13140
= 14624 309
refl 14623
law 14626
subst 14625 13169 309 13171 14627
spec 12582 51 13165
subst 14622 14623 14383 14628 14629
s 309
= 1 14621
+ 309 0
s 14633
+ 10769 0
s 14635
= 14636 198
add0 309
law 14638
refl 14634
law 14640
subst 14637 14633 309 14639 14641
addS 309 0
law 14643
subst 14622 14634 14631 14642 14644
refl 14620
law 14646
subst 14632 14620 14631 14645 14647
= 7473 198
refl 14618
law 14650
subst 14649 198 309 13188 14651
subst 14619 14631 14620 14648 14652
subst 14619 14620 14383 14630 14653
* 14618 14547
refl 14655
law 14656
subst 14617 14618 14383 14654 14657
subst 13918 14548 14385 14615 14658
subst 13918 14385 13926 14545 14659
subst 13918 13926 13929 14382 14660
subst 13913 198 5 13914 14661
mp 13906 13907 14662
intro 14663
mp 13903 1724 14664
intro 14665
gen 14666
mp 201 13896 14667
intro 14668
dne 14669
intro 14670
gen 14671
mp 425 13894 14672
intro 14673
spec 203 1 1724
= 0 1
imp 14676 89
imp 322 14677
spec 194 0 1724
spec 14678 1 14679
mp 322 14680 1724
subst 5190 1 0 1724 5196
mp 14676 14681 14682
intro 14683
mp 197 14675 14684
intro 14685
gen 14686
mp 416 14674 14687
intro 14688
imp 403 89
all 14690
= 9193 17
imp 14692 89
all 14693
imp 14694 89
imp 14695 89
imp 693 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
* 198 5
spec 393 14702 1724
spec 14701 17 14703
imp 701 89
all 14705
imp 14706 89
spec 14705 1 1724
imp 9200 701
* 458 1
+ 14710 5
= 14711 589
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
imp 6956 14716
imp 14717 89
imp 14718 6965
all 14719
= 396 596
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
imp 262 14725
imp 14726 89
= 596 264
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
imp 262 14732
imp 14733 89
imp 14727 14734
all 14735
all 14736
spec 407 117 1724
spec 14737 17 14738
spec 14720 5 14739
spec 14709 1 14740
mp 403 14741 1724
mp 271 14708 14742
intro 14743
mp 14707 1724 14744
intro 14745
gen 14746
mp 14691 14704 14747
intro 14748
dne 14749
gen 14750
gen 14751
gen 14752
mp 414 14689 14753
intro 14754
mp 402 1724 9339
intro 14756
dne 14757
mp 262 1724 14758
mp 400 1724 1724
intro 14760
intro 14761
mp 402 1724 14762
intro 14763
dne 14764
spec 541 1 1724
= 1 9352
subst 14767 396 132 1724 9363
subst 3914 396 264 9364 14768
mp 265 14766 14769
intro 14770
mp 543 1724 14771
intro 14772
gen 14773
mp 399 14765 14774
intro 14775
dne 14776
mp 268 14759 14777
intro 14778
intro 14779
gen 14780
gen 14781
gen 14782
gen 14783
mp 408 14755 14784
intro 14785
= 382 173
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
imp 380 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 392 14796
all 14797
= 7 173
imp 14799 89
all 14800
imp 14801 89
+ 13897 5
= 14803 0
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
imp 14802 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
ind 392
+ 58 0
= 14815 0
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
imp 313 14820
imp 14821 89
spec 14811 0 1724
mp 313 1724 13106
* 198 0
+ 14825 0
= 14826 0
spec 14817 0 1724
* 6 0
+ 14829 0
= 14830 1
mul0 198
law 14832
add0 14825
law 14834
subst 14831 14825 0 14833 14835
mp 14827 14828 14836
intro 14837
mp 14819 14824 14838
intro 14839
mp 14822 14823 14840
intro 14841
mp 14813 14814 14842
+ 648 5
= 14844 376
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
imp 12206 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
mp 386 1724 1724
intro 14855
intro 14856
mp 388 1724 14857
intro 14858
dne 14859
+ 9400 5
= 14861 638
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
imp 12293 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
= 6 376
imp 14872 89
= 7170 638
imp 14874 89
all 14875
imp 14876 89
+ 648 173
= 14878 376
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
imp 14877 14883
imp 14884 89
spec 14869 6 1724
imp 13139 89
= 7175 5
imp 14888 89
all 14889
imp 14890 89
imp 14887 14891
imp 6358 14892
spec 215 6 1724
spec 14893 376 14894
mp 8522 14895 1724
mp 14873 14896 1724
mp 14877 1724 14897
+ 381 6
= 14899 173
spec 14880 1 1724
+ 645 173
= 14902 1
s 382
s 9385
= 14905 198
refl 14904
law 14907
subst 14906 382 17 1724 14908
addS 381 5
law 14910
subst 14903 14904 173 14909 14911
mp 14900 14901 14912
intro 14913
mp 14882 14898 14914
intro 14915
mp 14885 14886 14916
intro 14917
mp 14871 1724 14918
intro 14919
+ 648 0
= 14921 376
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
imp 10128 14926
imp 14927 89
spec 14869 0 1724
spec 313 117 1724
mp 10128 1724 14930
* 376 198
+ 14932 0
= 14933 173
spec 14923 198 1724
+ 9827 0
= 14936 1
+ 381 376
= 9668 1
+ 64 1
+ 64 173
= 14940 14941
= 1 638
= 1 173
refl 6
law 14945
subst 14944 6 376 1724 14946
refl 376
law 14948
subst 14943 376 6 14947 14949
+ 58 6
refl 14951
law 14952
subst 14942 6 376 14950 14953
subst 14939 14899 173 14912 14954
mulS 376 1
law 14956
add0 14932
law 14958
subst 14937 14932 14938 14957 14959
subst 14937 14938 173 14955 14960
mp 14934 14935 14961
intro 14962
mp 14925 14931 14963
intro 14964
mp 14928 14929 14965
intro 14966
mp 14871 1724 14967
intro 14968
mp 14873 14920 14969
intro 14970
dne 14971
mp 14871 1724 14972
intro 14973
gen 14974
mp 385 14860 14975
intro 14976
dne 14977
intro 14978
mp 388 1724 9558
intro 14980
dne 14981
mp 380 14979 14982
mp 14854 1724 14983
intro 14984
gen 14985
mp 391 1724 14986
intro 14987
dne 14988
intro 14989
gen 14990
mp 14798 14843 14991
gen 14992
mp 394 14786 14993
intro 14994
= 8 376
imp 14996 89
all 14997
imp 14998 89
imp 14999 361
imp 322 15000
all 15001
imp 15002 365
imp 15003 89
imp 15004 89
imp 322 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 373 15010
all 15011
imp 1666 361
imp 322 15013
all 15014
imp 15015 205
imp 15016 89
imp 15017 89
imp 322 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
ind 373
= 59 173
imp 15025 89
all 15026
imp 15027 89
imp 1666 15028
imp 322 15029
all 15030
imp 107 89
imp 15031 15032
imp 15033 89
imp 15034 89
imp 313 15035
imp 15036 89
spec 15021 198 1724
= 309 0
imp 15039 89
all 15040
imp 15041 89
spec 186 0 1724
imp 113 322
imp 318 15044
all 15045
spec 130 51 1724
spec 15046 1 15047
spec 15045 0 15048
mp 322 15049 1724
mp 1666 15050 1724
mp 15042 15043 15051
intro 15052
dne 15053
intro 15054
intro 15055
gen 15056
mp 15031 1724 15057
mp 107 15058 9175
intro 15059
mp 15034 14824 15060
intro 15061
mp 15037 15038 15062
intro 15063
mp 15023 15024 15064
= 8 638
imp 15066 89
all 15067
imp 15068 89
imp 15069 361
imp 322 15070
all 15071
imp 712 89
imp 15072 15073
imp 15074 89
imp 15075 89
imp 322 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
* 5 173
= 309 15082
imp 15083 89
all 15084
imp 15085 89
* 17 376
= 59 15087
imp 15088 89
all 15089
imp 15090 89
imp 14999 15091
imp 322 15092
all 15093
= 118 15082
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
imp 15094 15099
imp 15100 89
imp 15101 89
imp 15086 15102
imp 15103 89
spec 15079 14360 1724
= 309 173
imp 15106 89
all 15107
imp 15108 89
spec 329 1 1724
spec 328 6 15110
mp 322 15111 1724
spec 313 5 1724
mp 15109 15112 15113
mp 15086 1724 15114
imp 14944 89
= 70 153
imp 15117 89
all 15118
imp 15119 89
imp 2209 15120
spec 342 1 1724
spec 341 5 15122
spec 15121 173 15123
imp 441 493
imp 322 15125
spec 15126 1 1724
mp 322 15127 1724
spec 344 17 12416
spec 214 173 9924
mp 14999 15130 1724
mp 15116 15131 1724
mp 380 15129 15132
mp 357 15128 15133
mp 361 15124 15134
mp 15091 1724 15135
intro 15136
= 64 15082
spec 15089 5 1724
= 1369 15087
subst 5190 1 173 1724 5196
* 1 376
= 381 15142
spec 66 173 1724
spec 15143 5 15144
subst 15140 173 1 15141 15145
mp 15138 15139 15146
intro 15147
mp 15091 1724 15148
intro 15149
mp 15116 15137 15150
intro 15151
dne 15152
intro 15153
intro 15154
gen 15155
mp 15094 1724 15156
= 8 15082
imp 15158 89
all 15159
imp 15160 89
spec 8311 1 8312
spec 10075 14360 15162
mp 126 15163 1724
spec 352 1 1724
spec 351 6 15165
mp 15109 15166 15113
mp 15161 15164 15167
mp 15098 15157 15168
intro 15169
mp 15101 15115 15170
intro 15171
mp 15104 15105 15172
intro 15173
intro 15174
mp 126 1724 1724
intro 15176
intro 15177
mp 366 1724 15178
intro 15179
dne 15180
mp 126 15175 15181
intro 15182
mp 364 1724 1724
intro 15184
intro 15185
mp 366 1724 15186
intro 15187
dne 15188
mp 364 15183 15189
intro 15190
mp 367 1724 1724
intro 15192
intro 15193
mp 369 1724 15194
intro 15195
dne 15196
mp 367 15191 15197
intro 15198
mp 369 1724 8479
intro 15200
dne 15201
mp 322 15199 15202
intro 15203
mp 370 15204 1724
mp 15081 1724 15205
intro 15206
gen 15207
mp 372 1724 15208
intro 15209
dne 15210
intro 15211
gen 15212
mp 15012 15065 15213
gen 15214
mp 375 14995 15215
intro 15216
+ 10608 1
= 15218 69
imp 15219 89
all 15220
imp 15221 89
= 25 10608
imp 15223 89
all 15224
imp 15225 89
= 118 11410
imp 15227 89
all 15228
imp 15229 89
+ 11410 1
= 15231 5
imp 15232 89
all 15233
imp 15234 89
imp 15235 126
imp 15230 15236
spec 10076 10605 10077
spec 15237 59 15238
= 5 10605
spec 9927 10605 9928
= 1 10608
refl 10605
law 15243
subst 15242 10605 5 5198 15244
mp 15240 15241 15245
mp 15226 15239 15246
= 15231 153
imp 15248 89
all 15249
imp 15250 89
imp 322 15251
imp 12228 15252
= 152 2008
imp 15254 89
all 15255
imp 15256 89
imp 113 15257
imp 10120 15258
all 15259
= 1974 153
imp 15261 89
all 15262
imp 15263 89
imp 113 15264
imp 2790 15265
all 15266
all 15267
spec 162 5 1724
spec 15268 5 15269
spec 15260 51 15270
spec 15253 1 15271
mp 8514 15272 8516
mp 322 15273 1724
mp 15222 15247 15274
intro 15275
gen 15276
gen 15277
mp 353 15217 15278
intro 15279
+ 5502 1
= 15281 13140
imp 15282 89
all 15283
imp 15284 89
= 1806 18
imp 15286 89
all 15287
imp 15288 89
imp 15289 1319
all 15290
spec 171 5 1724
spec 15291 1 15292
spec 169 51 15293
= 174 13140
imp 15295 89
all 15296
imp 15297 89
= 15281 173
imp 15299 89
all 15300
imp 15301 89
+ 5507 1
= 15303 376
imp 15304 89
all 15305
imp 15306 89
= 15303 5
imp 15308 89
all 15309
imp 15310 89
imp 6358 15311
imp 15307 15312
+ 5544 1
= 15314 17
imp 15315 89
all 15316
imp 15317 89
= 15314 5
imp 15319 89
all 15320
imp 15321 89
imp 113 15322
imp 15318 15323
all 15324
spec 130 13140 1724
spec 15325 6 15326
spec 15313 13169 15327
= 13140 6
imp 13143 15311
spec 115 13140 1724
spec 15330 6 15331
subst 14944 6 10769 13158 14946
subst 13143 10769 6 15333 13141
mp 15329 15332 15334
mp 15302 15328 15335
= 7 13140
imp 15337 89
all 15338
imp 15339 89
= 742 173
imp 15341 89
all 15342
imp 15343 89
imp 191 6358
imp 15344 15345
spec 6371 198 6372
spec 15346 13169 15347
mp 178 15348 1724
= 198 13169
imp 13168 191
spec 115 198 1724
spec 15351 13169 15352
subst 13172 13169 309 13171 13186
subst 13168 309 13169 15354 13188
mp 15350 15353 15355
mp 15340 15349 15356
mp 15298 15336 15357
mp 15285 15294 15358
intro 15359
gen 15360
gen 15361
mp 346 15280 15362
intro 15363
= 1418 426
imp 15365 89
all 15366
imp 15367 89
* 117 64
= 15369 69
spec 15366 64 1724
* 132 3656
= 15372 1
* 331 5
* 2008 17
= 15375 1369
refl 15374
law 15377
subst 15376 331 17 1724 15378
= 1 15375
spec 5424 5 5425
subst 15380 15374 15369 15381 15378
subst 15373 15374 69 15379 15382
mp 15370 15371 15383
intro 15384
mp 15368 1724 15385
intro 15386
gen 15387
mp 334 1724 15388
intro 15389
dne 15390
intro 15391
gen 15392
gen 15393
gen 15394
mp 343 15364 15395
intro 15396
+ 12702 1
= 15398 69
imp 15399 89
all 15400
imp 15401 89
= 309 12702
imp 15403 89
all 15404
imp 15405 89
= 15398 5
imp 15407 89
all 15408
imp 15409 89
imp 15410 322
imp 15406 15411
spec 15046 12702 15047
spec 15412 59 15413
= 51 12702
= 51 1
imp 15416 322
spec 115 51 1724
spec 15417 12702 15418
= 1 12702
refl 12702
law 15421
subst 15420 12702 51 12717 15422
mp 15415 15419 15423
mp 15406 15414 15424
= 15398 153
imp 15426 89
all 15427
imp 15428 89
imp 322 15429
imp 570 15430
= 10139 2008
imp 15432 89
all 15433
imp 15434 89
imp 113 15435
imp 437 15436
all 15437
spec 10154 5 10155
spec 15438 51 15439
spec 15431 1 15440
mp 318 15441 1724
mp 322 15442 1724
mp 15402 15425 15443
intro 15444
intro 15445
gen 15446
gen 15447
mp 330 15397 15448
intro 15449
imp 102 313
spec 180 0 1724
spec 15451 1 15452
mp 102 15453 2171
gen 15454
mp 314 15450 15455
intro 15456
= 51 245
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 243 15462
imp 15463 89
= 51 264
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
imp 262 15469
imp 15470 89
s 4566
+ 15472 1
= 15473 278
imp 15474 89
all 15475
imp 15476 89
+ 283 4566
= 51 15478
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
imp 15477 15483
imp 15484 89
imp 15471 15485
imp 256 15486
all 15487
all 15488
imp 15464 89
imp 15489 15490
imp 15491 89
imp 15492 89
imp 15464 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
spec 305 51 1724
s 12702
= 237 15500
imp 15501 89
all 15502
imp 15503 89
* 1 15500
+ 15505 51
= 51 15506
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
imp 15504 15511
imp 15512 89
* 173 51
s 15514
= 7 15515
imp 15516 89
all 15517
imp 15518 89
* 1 15515
+ 15520 5
= 51 15521
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
imp 15519 15526
imp 15527 89
s 4571
+ 15529 1
* 276 51
s 15531
= 15530 15532
imp 15533 89
all 15534
imp 15535 89
* 1 15532
+ 15537 4571
= 51 15538
imp 15539 89
all 15540
imp 15541 89
imp 15542 89
imp 15536 15543
imp 15544 89
imp 15528 15545
imp 256 15546
all 15547
all 15548
imp 15513 89
imp 15549 15550
imp 15551 89
imp 15552 89
imp 15513 15553
imp 15554 89
spec 15496 51 1724
+ 236 0
= 15557 15500
spec 15502 0 1724
= 15557 1
+ 51 51
= 1 15500
= 15500 1
= 1 15561
= 15561 1
+ 51 0
s 15566
= 15567 198
add0 51
law 15569
refl 15567
law 15571
subst 15568 15566 51 15570 15572
addS 51 0
law 15574
subst 15565 15567 236 15573 15575
refl 15561
law 15577
subst 15564 15561 236 15576 15578
= 15500 198
refl 15500
law 15581
subst 15580 12702 51 12717 15582
subst 15563 236 15561 15579 15583
subst 15562 15500 15561 15584 15582
+ 15561 0
add0 15561
law 15587
= 15557 13174
refl 15557
law 15590
subst 15589 236 15561 15579 15591
subst 15560 15586 15561 15588 15592
subst 15560 15561 15500 15585 15593
mp 15558 15559 15594
intro 15595
mp 15504 1724 15596
* 0 15500
+ 15598 51
= 51 15599
spec 15508 0 1724
= 1 15599
= 15599 1
+ 0 51
spec 3 51 1724
= 15599 13169
= 15598 1
* 0 15561
spec 49 15561 1724
= 15598 48
refl 15598
law 15611
subst 15610 15500 15561 15584 15612
subst 15607 15608 0 15609 15613
refl 15599
law 15615
subst 15606 15598 0 15614 15616
subst 15603 15604 51 15605 15617
subst 15602 15599 51 15618 15616
mp 15600 15601 15619
intro 15620
mp 15510 15597 15621
intro 15622
mp 15513 1724 15623
mp 15549 1724 8578
mp 15513 15625 15623
intro 15626
mp 15552 15624 15627
intro 15628
mp 15555 15556 15629
intro 15630
mp 15498 15499 15631
intro 15632
gen 15633
mp 308 15457 15634
intro 15635
imp 122 89
= 226 225
= 225 4533
= 17 117
imp 15639 15640
imp 13111 15641
= 4533 226
imp 15643 1600
imp 1319 15644
all 15645
spec 231 5 1724
spec 15646 17 15647
spec 15642 1 15648
imp 15073 441
spec 211 17 1724
spec 15650 5 15651
mp 15637 15652 1724
mp 452 15649 15653
* 117 6
= 1 15655
refl 225
law 15657
subst 15656 225 226 1724 15658
mp 15638 15654 15659
subst 1624 5 17 15660 3273
mp 37 1724 15661
intro 15662
= 4533 225
imp 15664 6040
imp 137 15665
* 132 198
= 15667 226
imp 15668 2457
imp 1825 15669
all 15670
spec 231 17 1724
spec 15671 5 15672
spec 15666 1 15673
mp 122 15674 1724
mp 227 15675 1724
mp 37 1724 15676
intro 15677
mp 15637 15663 15678
intro 15679
dne 15680
intro 15681
gen 15682
gen 15683
gen 15684
mp 235 15636 15685
intro 15686
= 14360 0
= 132 133
= 1 10783
refl 5231
law 15691
subst 15690 5231 117 11574 15692
subst 15689 0 1 14682 15693
subst 1922 118 17 1724 15694
intro 15695
= 14940 0
= 11247 0
imp 15698 196
spec 223 64 1724
spec 15699 1 15700
+ 3656 5
= 15702 1
= 1 15082
mulS 1 5
law 15705
refl 14360
law 15707
subst 15704 14360 14940 15706 15708
subst 15703 14360 0 1724 15709
mp 15697 15701 15710
mp 196 15696 15711
intro 15712
+ 15655 14360
+ 15655 0
= 15714 15715
+ 1 15082
= 15717 13174
= 15082 0
imp 15718 15719
+ 1 15087
= 15721 13
= 15087 5
imp 15722 15723
all 15724
spec 46 14360 1724
spec 15725 0 15726
spec 15720 15655 15727
* 132 173
+ 15729 15082
= 15730 1
* 118 6
* 1805 173
= 15733 1
* 17 6
* 117 173
= 15736 1
+ 15729 0
= 1 15738
add0 15655
law 15740
refl 15715
law 15742
subst 15739 15715 15655 15741 15743
= 1 15729
refl 15655
law 15746
subst 15745 15655 15735 1724 15747
subst 15737 15655 15715 15744 15748
* 1 173
= 15733 15750
refl 15732
law 15752
subst 15751 118 17 1724 15753
subst 15734 15735 15715 15749 15754
+ 4571 117
+ 64 15756
+ 1 15757
= 1 15733
* 5503 10769
+ 5 132
* 15761 5474
= 15762 1
+ 1 64
+ 15764 15756
+ 13410 1
+ 5 11247
= 15766 15767
spec 22 64 10554
spec 15768 15756 15769
* 1 10769
* 117 10769
+ 15771 15772
* 5 5474
* 132 5474
+ 15774 15775
= 15776 1
+ 15764 15772
+ 13410 15775
= 15779 15766
= 15775 1
+ 117 4571
spec 1882 4571 1883
+ 11410 153
* 132 51
+ 15785 151
= 15786 1
+ 117 153
+ 132 151
= 15789 133
refl 15788
law 15791
subst 15790 153 4571 4587 15792
= 15786 13695
spec 53 117 1724
refl 15784
law 15796
subst 15794 11410 117 15795 15797
subst 15787 15788 15782 15793 15798
* 132 309
+ 15785 1418
= 15800 15801
spec 13480 51 13481
spec 15802 5 15803
subst 15781 15784 15782 15799 15804
subst 15781 15782 15756 15783 15805
refl 15778
law 15807
subst 15780 15772 15756 15806 15808
+ 1 15775
= 15776 15810
= 15774 1
+ 52 64
+ 10605 3656
+ 1 3656
= 15814 15815
refl 15813
law 15817
subst 15816 52 1 10666 15818
spec 10673 5 10674
subst 15812 15813 15764 15819 15820
refl 15773
law 15822
subst 15811 15771 15764 15821 15823
subst 15777 15778 15765 15809 15824
* 15761 1
+ 59 1418
= 15826 15827
spec 79 117 10684
spec 15828 10769 15829
subst 15763 15773 15765 15825 15830
subst 15763 15765 15758 15770 15831
* 5503 6
* 15761 173
= 15834 15826
refl 15833
law 15836
subst 15835 6 10769 13158 15837
spec 1882 1 1883
subst 15751 118 5503 15839 15753
subst 15734 15833 15760 15838 15840
subst 15734 15760 15758 15832 15841
subst 15759 15732 15758 15842 15753
+ 15756 15764
+ 4550 132
+ 15845 13410
= 15846 1
+ 64 117
+ 1 15848
+ 4571 15849
+ 3656 132
+ 5 15851
+ 4550 15852
= 15853 1
+ 4571 15848
+ 1 15855
+ 4550 15851
+ 5 15857
= 15858 8
+ 4550 11247
+ 3656 12568
= 15860 15861
spec 13587 64 13588
spec 15862 117 15863
refl 15856
law 15865
subst 15859 15855 15757 15864 15866
spec 13587 1 13588
spec 12570 15848 15868
subst 15854 15856 15758 15867 15869
+ 117 15764
+ 4571 15871
+ 132 13410
+ 4550 15873
= 15874 12568
= 15873 1
+ 117 64
+ 1 15877
+ 132 3656
+ 5 15879
= 15880 8
spec 1882 64 1883
refl 15878
law 15883
subst 15881 15877 15848 15882 15884
spec 5539 64 11017
subst 15876 15878 15849 15885 15886
refl 15872
law 15888
subst 15875 15871 15849 15887 15889
+ 15845 1
+ 4550 133
= 15891 15892
+ 874 5
+ 15894 1
= 15895 13583
all 15896
spec 23 4571 1724
spec 15897 117 15898
spec 15893 15764 15899
subst 15847 15872 15850 15890 15900
subst 15847 15850 15758 15870 15901
+ 15756 14360
+ 15845 15082
= 15904 15891
= 15082 1
= 15082 59
subst 15907 6 10769 13158 15708
subst 15906 15771 15764 15821 15908
refl 15903
law 15910
subst 15905 14360 15764 15909 15911
= 15730 15717
= 15729 1
= 15729 1418
subst 15915 6 10769 13158 15747
subst 15914 15772 15756 15806 15916
refl 15714
law 15918
subst 15913 15655 15756 15917 15919
subst 15731 15903 15844 15912 15920
subst 15731 15844 15758 15902 15921
subst 15731 15758 15732 15843 15922
subst 15731 15732 15715 15755 15923
mp 15716 15728 15924
mp 15688 15713 15925
mp 6040 1724 15926
intro 15927
gen 15928
mp 121 1724 15929
intro 15930
dne 15931
intro 15932
intro 15933
gen 15934
gen 15935
gen 15936
mp 232 15687 15937
intro 15938
+ 5 198
= 15940 0
= 198 0
imp 15941 15942
imp 222 15943
all 15944
= 13174 0
imp 15946 1458
ind 222
mp 15947 15948 2687
= 9 0
nz 8
law 15951
s 18
= 15953 1
+ 17 6
= 1 15955
addS 5 1
law 15957
refl 15940
law 15959
subst 15956 15940 9 15958 15960
subst 15954 15940 0 1724 15961
mp 15950 15952 15962
intro 15963
dne 15964
intro 15965
intro 15966
gen 15967
mp 15945 15949 15968
gen 15969
mp 224 15939 15970
intro 15971
spec 6371 1 6372
spec 12183 5 15973
spec 7454 1 7455
mp 113 15975 1724
mp 192 15976 1724
mp 191 15974 15977
mp 209 15978 1724
mp 8559 8560 15979
intro 15980
dne 15981
intro 15982
intro 15983
gen 15984
gen 15985
mp 220 15972 15986
intro 15987
mp 197 14675 1724
= 639 117
imp 15990 89
all 15991
imp 15992 89
spec 15991 1 1724
+ 638 5
= 15995 1
= 1 138
refl 140
law 15998
subst 15997 140 17 1724 15999
subst 1786 17 140 16000 1788
= 15995 133
+ 51 5503
+ 117 198
+ 132 6
= 1 16005
= 16005 1
+ 132 10769
= 16008 1
+ 51 1805
= 16010 309
refl 5535
law 16012
subst 16011 118 5503 15839 16013
+ 132 309
+ 51 133
= 16015 16016
spec 11009 51 11010
spec 16017 1 16018
subst 16009 5535 16003 16014 16019
= 16005 133
refl 16004
law 16022
subst 16021 198 309 13188 16023
subst 16007 5534 16003 16020 16024
subst 16006 16004 16003 16025 16023
+ 5476 1
+ 5532 5
= 16028 1
+ 5532 1
= 16030 16016
spec 12583 117 12584
spec 16031 1 16032
subst 16029 5535 16003 16014 16033
= 15995 13
refl 742
law 16036
subst 16035 376 5476 11584 16037
subst 15996 16027 16003 16034 16038
subst 15996 16003 16004 16026 16039
subst 16002 198 5 13914 16040
subst 15996 140 17 16001 16041
mp 12178 15994 16042
intro 16043
mp 15993 1724 16044
intro 16045
gen 16046
mp 201 15989 16047
intro 16048
dne 16049
mp 12181 1724 16050
intro 16051
= 117 118
subst 16053 0 1 14682 5237
subst 6654 25 5 1724 16054
mp 37 1724 16055
intro 16056
dne 16057
mp 12181 1724 16058
intro 16059
mp 197 16052 16060
intro 16061
dne 16062
mp 12181 1724 16063
intro 16064
gen 16065
mp 112 1724 16066
intro 16067
dne 16068
intro 16069
intro 16070
gen 16071
gen 16072
mp 216 15988 16073
intro 16074
imp 191 89
= 8 173
imp 16077 89
all 16078
imp 16079 89
imp 16076 16080
all 16081
imp 211 16082
all 16083
imp 102 89
imp 16085 1666
all 16086
ind 211
mp 102 1724 2171
intro 16089
dne 16090
intro 16091
gen 16092
mp 16087 16088 16093
= 25 376
imp 16095 89
all 16096
imp 16097 89
spec 180 1 1724
spec 179 17 16099
spec 15650 1 1724
= 639 6
imp 16102 89
all 16103
imp 16104 89
imp 712 16105
spec 180 17 1724
spec 16106 1 16107
mp 126 16108 1724
subst 6368 198 5 13914 16109
mp 12181 1724 16110
intro 16111
mp 365 16101 16112
mp 357 16100 16113
subst 15069 198 5 13914 16114
mp 16098 1724 16115
intro 16116
gen 16117
mp 201 15989 16118
intro 16119
dne 16120
mp 16080 1724 16121
intro 16122
spec 102 6 1724
subst 14999 0 1 14682 16124
mp 16080 1724 16125
intro 16126
mp 197 16123 16127
intro 16128
dne 16129
intro 16130
gen 16131
intro 16132
gen 16133
mp 16084 16094 16134
mp 212 16075 16135
intro 16136
imp 15942 89
= 6 198
imp 16139 89
all 16140
imp 16141 89
imp 16138 16142
imp 203 16143
all 16144
= 0 198
imp 16146 89
all 16147
imp 16148 89
imp 1471 16149
ind 203
dne 3440
intro 16152
mp 16150 16151 16153
= 198 198
spec 16140 1 1724
refl 198
law 16157
mp 16155 16156 16158
intro 16159
intro 16160
intro 16161
gen 16162
mp 16145 16154 16163
mp 204 16137 16164
intro 16165
mp 191 15974 1724
spec 115 1 1724
spec 114 5 16168
subst 1624 5 1 1724 3273
mp 5190 16169 16170
mp 209 16167 16171
mp 8559 8560 16172
intro 16173
intro 16174
gen 16175
gen 16176
mp 195 16166 16177
intro 16178
nz 1
law 16180
= 15940 13144
+ 1 6
= 16183 13174
= 6 0
imp 16184 16185
+ 1 173
= 16187 13
= 173 5
imp 16188 16189
all 16190
spec 46 198 1724
spec 16191 0 16192
spec 16186 5 16193
= 15955 1
= 1 5230
refl 13144
law 16197
subst 16196 13144 5 13148 16198
subst 13124 5 13144 16199 1724
+ 17 10769
= 16201 1
+ 17 309
= 16203 13133
spec 10853 51 10854
spec 16204 1 16205
subst 16202 12038 13121 13131 16206
= 15955 25
subst 16208 198 309 13188 15960
subst 16195 12037 13121 16207 16209
subst 16195 13121 7 13163 16210
subst 16195 7 13144 16200 16211
mp 16182 16194 16212
mp 15942 16181 16213
mp 89 1724 16214
intro 16215
gen 16216
mp 184 1724 16217
intro 16218
dne 16219
intro 16220
gen 16221
mp 187 16179 16222
intro 16223
spec 15342 1 1724
+ 376 5
= 16226 198
= 1 140
refl 25
law 16229
subst 16228 25 5 1724 16230
subst 1624 5 25 16231 3273
= 16226 1
+ 51 42
s 25
s 140
= 1 16236
= 16236 1
+ 42 51
+ 5 117
+ 16240 51
= 16241 1
+ 1 5474
spec 12039 17 12041
+ 1 5502
+ 5 5507
= 16246 8
refl 16245
law 16248
subst 16247 5502 5474 5506 16249
+ 16240 1
= 16251 10851
spec 22 17 10554
spec 16252 51 16253
subst 16242 16245 16243 16250 16254
subst 16242 16243 16234 16244 16255
s 42
= 1 16241
+ 42 0
s 16259
+ 16240 0
s 16261
= 16262 198
add0 42
law 16264
refl 16260
law 16266
subst 16263 16259 42 16265 16267
addS 42 0
law 16269
subst 16242 16260 16257 16268 16270
refl 16239
law 16272
subst 16258 16239 16257 16271 16273
= 16236 198
spec 5504 1 5505
refl 16235
law 16277
subst 16275 25 42 16276 16278
subst 16238 16257 16239 16274 16279
subst 16238 16239 16234 16256 16280
subst 16237 16235 16234 16281 16278
+ 5476 5
= 16283 1
+ 51 140
= 16285 309
refl 13133
law 16287
subst 16286 25 42 16276 16288
= 16027 5535
spec 12583 17 12584
spec 16290 1 16291
subst 16284 13133 16234 16289 16292
= 16226 13
refl 174
law 16295
subst 16294 173 5474 5522 16296
subst 16233 13132 16234 16293 16297
subst 16233 16234 16235 16282 16298
subst 16227 25 5 16232 16299
mp 175 16225 16300
intro 16301
mp 15344 1724 16302
intro 16303
gen 16304
mp 112 1724 16305
intro 16306
dne 16307
intro 16308
gen 16309
gen 16310
mp 181 16224 16311
intro 16312
spec 135 1 1724
+ 118 5
= 16315 18
= 1806 118
= 1805 117
imp 16317 16318
= 8010 8
= 8009 5
imp 16320 16321
all 16322
spec 40 118 1724
spec 16323 17 16324
spec 16319 5 16325
+ 1805 17
= 16327 1
+ 1 16240
+ 138 5
= 1 16330
= 16330 1
+ 5469 5
= 16333 1
+ 5 5503
spec 32 117 10869
+ 17 1805
= 16337 25
refl 10851
law 16339
subst 16338 118 5503 15839 16340
+ 5469 1
+ 17 133
= 16342 16343
spec 10512 117 10513
spec 16344 1 16345
subst 16334 10851 16335 16341 16346
subst 16334 16335 16329 16336 16347
= 16330 13
spec 1882 5 1883
refl 164
law 16351
subst 16349 140 16240 16350 16352
subst 16332 16251 16329 16348 16353
subst 16331 164 16329 16354 16352
+ 5503 5
+ 15761 17
= 16357 1
+ 1 140
+ 5 138
= 16360 8
refl 16359
law 16362
subst 16361 140 16240 16350 16363
+ 15761 1
= 16365 5538
spec 22 117 10554
spec 16366 5 16367
subst 16358 16359 16329 16364 16368
= 16327 42
refl 16315
law 16371
subst 16370 118 5503 15839 16372
subst 16328 16356 16329 16369 16373
subst 16328 16329 164 16355 16374
subst 16328 164 18 1724 16375
mp 16316 16326 16376
mp 119 16314 16377
intro 16378
mp 137 1724 16379
intro 16380
gen 16381
mp 167 1724 16382
intro 16383
dne 16384
intro 16385
gen 16386
gen 16387
gen 16388
mp 172 16313 16389
intro 16390
+ 1128 1
= 16392 151
imp 16393 89
all 16394
imp 16395 89
+ 1693 1
= 16397 1128
imp 16398 89
all 16399
imp 16400 89
+ 4571 1418
+ 1128 16402
= 16403 151
spec 16399 16402 1724
+ 4550 64
+ 1693 16406
= 16407 1048
= 1 10400
refl 552
law 16410
subst 16409 552 132 1724 16411
subst 9354 132 552 16412 9356
* 10400 5
+ 4550 16414
+ 1693 16415
* 10400 1
= 16416 16417
= 1 1805
refl 118
law 16420
subst 16419 118 17 1724 16421
subst 1786 17 118 16422 1788
= 16416 1
+ 4571 874
+ 4554 16425
+ 64 16426
* 552 118
* 10400 1805
= 1 16429
= 16429 1
+ 5 272
* 16432 5503
+ 17 589
* 16434 15761
= 16435 1
+ 64 4571
+ 4554 874
+ 16437 16438
+ 3656 4550
+ 927 6899
+ 16440 16441
= 16442 1
+ 4571 16438
+ 64 16444
+ 4550 16441
+ 3656 16446
= 16447 11247
+ 4550 10482
+ 927 12568
= 16449 16450
spec 13587 4554 13588
spec 16451 874 16452
refl 16445
law 16454
subst 16448 16444 16426 16453 16455
+ 16440 1
= 16457 15861
spec 11357 4571 11358
spec 16458 16438 16459
subst 16443 16445 16427 16456 16460
* 5 5503
* 272 5503
+ 16462 16463
* 17 15761
* 589 15761
+ 16465 16466
= 16467 1
+ 16437 16463
+ 16440 16466
= 16470 16457
= 16466 1
+ 1273 1128
+ 2020 1693
= 16474 1
+ 4554 1128
+ 927 1693
= 16477 10482
spec 11078 117 11079
refl 16476
law 16480
subst 16478 1128 874 16479 16481
+ 1 1693
= 16474 16483
refl 16473
law 16485
subst 16484 1273 4554 11080 16486
subst 16475 16476 16438 16482 16487
* 589 8
+ 2020 1544
= 16489 16490
spec 2120 1 2121
spec 16491 117 16492
subst 16472 16473 16438 16488 16493
refl 16469
law 16495
subst 16471 16463 16438 16494 16496
+ 1 16466
= 16467 16498
= 16465 1
+ 59 4571
+ 69 4550
= 16502 13432
refl 16501
law 16504
subst 16503 59 64 12628 16505
spec 10622 1 10623
spec 72 117 16507
subst 16500 16501 16437 16506 16508
refl 16464
law 16510
subst 16499 16462 16437 16509 16511
subst 16468 16469 16439 16497 16512
* 16434 1
+ 70 1544
= 16514 16515
* 140 1
+ 331 59
= 16517 16518
all 16519
spec 80 5 1724
spec 16520 272 16521
spec 16516 5503 16522
subst 16436 16464 16439 16513 16523
subst 16436 16439 16427 16461 16524
* 16432 118
* 16434 1805
= 16527 16514
refl 16526
law 16529
subst 16528 118 5503 15839 16530
* 1 1805
= 16429 16532
spec 10714 5 10715
refl 16428
law 16535
subst 16533 552 16432 16534 16536
subst 16431 16526 16433 16531 16537
subst 16431 16433 16427 16525 16538
subst 16430 16428 16427 16539 16536
+ 4554 4571
+ 64 16541
+ 874 16542
+ 927 4550
+ 3656 16544
+ 6899 16545
= 16546 1
+ 874 16541
+ 64 16548
+ 6899 16544
+ 3656 16550
= 16551 11247
= 16550 1
+ 874 4571
+ 4554 16554
+ 6899 4550
+ 927 16556
= 16557 10482
+ 6899 1
+ 1 6899
= 16559 16560
spec 15 874 1724
spec 16561 4571 16562
refl 16555
law 16564
subst 16558 16554 16425 16563 16565
+ 6899 10482
+ 927 16559
= 16567 16568
+ 6926 8
+ 6926 1
+ 5 16571
= 16570 16572
all 16573
spec 34 874 1724
spec 16574 4554 16575
spec 16569 4571 16576
subst 16553 16555 16426 16566 16577
refl 16549
law 16579
subst 16552 16548 16426 16578 16580
+ 6899 11247
+ 3656 16559
= 16582 16583
spec 16574 64 16575
spec 16584 16541 16585
subst 16547 16549 16427 16581 16586
* 552 1
+ 4571 16588
+ 874 16589
+ 6899 16415
= 16591 16559
= 16415 1
+ 64 4554
+ 4571 16594
+ 3656 927
+ 4550 16596
= 16597 1
+ 4571 4554
+ 64 16599
+ 4550 927
+ 3656 16601
= 16602 11247
spec 13433 4554 13434
refl 16600
law 16605
subst 16603 16599 16541 16604 16606
spec 15862 4554 15863
subst 16598 16600 16542 16607 16608
= 16415 12568
= 16414 1
* 16432 1
* 16434 5
= 16613 1
+ 59 1273
+ 69 2020
= 16616 1
+ 64 1273
+ 3656 2020
= 16619 11247
refl 16618
law 16621
subst 16620 1273 4554 11080 16622
= 16616 2087
refl 16615
law 16625
subst 16624 59 64 12628 16626
subst 16617 16618 16594 16623 16627
spec 16516 1 16522
subst 16614 16615 16594 16628 16629
= 16414 64
refl 16588
law 16632
subst 16631 552 16432 16534 16633
subst 16611 16612 16594 16630 16634
refl 16589
law 16636
subst 16610 16588 16594 16635 16637
subst 16593 16595 16542 16609 16638
refl 16590
law 16640
subst 16592 16589 16542 16639 16641
+ 1 16415
= 16416 16643
+ 1128 16589
refl 16645
law 16646
subst 16644 1128 874 16479 16647
subst 16424 16590 16543 16642 16648
subst 16424 16543 16427 16587 16649
subst 16424 16427 16428 16540 16650
subst 16418 118 17 16423 16651
subst 16408 552 132 16413 16652
mp 16404 16405 16653
intro 16654
mp 16401 1724 16655
intro 16656
gen 16657
mp 121 1724 16658
intro 16659
dne 16660
mp 16396 1724 16661
intro 16662
gen 16663
mp 136 1724 16664
intro 16665
dne 16666
intro 16667
intro 16668
gen 16669
gen 16670
gen 16671
gen 16672
mp 163 16391 16673
intro 16674
+ 5466 1
= 16676 138
imp 16677 89
all 16678
imp 16679 89
+ 1131 1
= 16681 5466
imp 16682 89
all 16683
imp 16684 89
+ 5466 8
= 16686 138
spec 16683 8 1724
+ 1131 18
= 16689 5503
+ 10400 1
= 16689 16691
= 16689 1
+ 5 5529
+ 1 16694
+ 552 118
+ 10400 1805
= 1 16697
= 16697 1
+ 16432 5503
+ 16434 15761
= 16701 1
+ 1 5529
+ 5 16703
spec 32 5529 10869
+ 272 5503
+ 5 16706
+ 589 15761
+ 17 16708
= 16709 25
= 16708 1
+ 1 5466
+ 5 1131
= 16713 8
spec 10714 117 10715
refl 16712
law 16716
subst 16714 5466 5529 16715 16717
+ 596 8
+ 5 2027
= 16719 16720
all 16721
spec 34 272 1724
spec 16722 1 16723
spec 5494 117 16724
subst 16711 16712 16703 16718 16725
refl 16707
law 16727
subst 16710 16706 16703 16726 16728
+ 16434 1
+ 17 1493
= 16730 16731
spec 10512 272 10513
spec 16732 5503 16733
subst 16702 16707 16704 16729 16734
subst 16702 16704 16695 16705 16735
+ 16432 118
+ 16434 1805
= 16738 16730
refl 16737
law 16740
subst 16739 118 5503 15839 16741
+ 1 1805
= 16697 16743
refl 16696
law 16745
subst 16744 552 16432 16534 16746
subst 16699 16737 16700 16742 16747
subst 16699 16700 16695 16736 16748
subst 16698 16696 16695 16749 16746
+ 5529 13
+ 132 589
+ 16752 10563
= 16753 1
+ 1 16432
+ 117 16755
+ 5 16434
+ 132 16757
= 16758 1
+ 117 16432
+ 1 16760
+ 132 16434
+ 5 16762
= 16763 8
+ 132 25
= 16765 16343
spec 11009 5 11010
spec 16766 272 16767
refl 16761
law 16769
subst 16764 16760 16694 16768 16770
spec 5539 16432 11017
subst 16759 16761 16695 16771 16772
+ 272 13
+ 117 16774
+ 589 10563
+ 132 16776
= 16777 133
= 16776 1
+ 1 552
+ 5 10400
= 16781 8
refl 16780
law 16783
subst 16782 552 16432 16534 16784
spec 5494 5 16724
subst 16779 16780 16755 16785 16786
refl 16775
law 16788
subst 16778 16774 16755 16787 16789
+ 16752 1
+ 132 1493
= 16791 16792
= 1817 11006
all 16794
spec 23 117 1724
spec 16795 272 16796
spec 16793 13 16797
subst 16754 16775 16756 16790 16798
subst 16754 16756 16695 16773 16799
+ 5529 8
+ 16752 18
= 16802 16791
refl 16801
law 16804
subst 16803 8 13 10811 16805
+ 1 18
= 16689 16807
refl 16686
law 16809
subst 16808 5466 5529 16715 16810
subst 16693 16801 16751 16806 16811
subst 16693 16751 16695 16800 16812
subst 16693 16695 16696 16750 16813
subst 16692 118 17 16423 16814
subst 16690 552 132 16413 16815
mp 16687 16688 16816
intro 16817
mp 16685 1724 16818
intro 16819
gen 16820
mp 121 1724 16821
intro 16822
dne 16823
mp 16680 1724 16824
intro 16825
gen 16826
mp 136 1724 16827
intro 16828
dne 16829
intro 16830
intro 16831
gen 16832
gen 16833
gen 16834
gen 16835
mp 150 16675 16836
intro 16837
= 5537 17
spec 2788 8 1724
+ 272 18
= 16841 1
= 16841 13
= 1 8009
subst 16844 1805 117 1724 8131
refl 117
law 16846
subst 12371 117 1805 16845 16847
+ 1 15761
+ 8009 5
= 1 16850
= 16850 1
+ 8315 5
= 16853 1
+ 5 1881
spec 32 132 10869
+ 17 552
= 16857 25
spec 5483 1 5484
refl 5538
law 16860
subst 16858 133 1881 16859 16861
+ 8315 1
+ 17 1334
= 16863 16864
spec 10512 132 10513
spec 16865 1 16866
subst 16854 5538 16855 16862 16867
subst 16854 16855 16849 16856 16868
= 16850 13
spec 5483 5 5484
refl 1806
law 16872
subst 16870 1805 15761 16871 16873
subst 16852 16365 16849 16869 16874
subst 16851 1806 16849 16875 16873
+ 132 13
+ 272 10563
= 16878 1
+ 5 8009
= 16880 8
refl 16743
law 16882
subst 16881 1805 15761 16871 16883
spec 5495 1 5496
spec 11008 5 16885
subst 16879 16743 16849 16884 16886
= 16841 1334
refl 5537
law 16889
subst 16888 8 13 10811 16890
subst 16842 16877 16849 16887 16891
subst 16842 16849 1806 16876 16892
subst 16843 1805 117 16848 16893
subst 16842 118 17 16423 16894
mp 16839 16840 16895
intro 16896
mp 2790 1724 16897
intro 16898
gen 16899
mp 121 1724 16900
intro 16901
dne 16902
mp 1319 1724 16903
intro 16904
gen 16905
mp 121 1724 16906
intro 16907
dne 16908
intro 16909
intro 16910
gen 16911
gen 16912
gen 16913
mp 131 16838 16914
intro 16915
= 13144 1
spec 111 0 1724
= 5230 1
subst 16919 5 1 1724 13148
mp 16917 16918 16920
intro 16921
intro 16922
gen 16923
gen 16924
mp 116 16916 16925
intro 16926
= 13169 198
spec 105 51 1724
= 1 6
subst 16930 198 309 13188 16158
subst 13173 309 198 16931 13171
mp 16928 16929 16932
intro 16933
gen 16934
mp 108 16927 16935
intro 16936
spec 100 1 1724
spec 3 1 1724
mp 3 16938 16939
intro 16940
gen 16941
mp 103 16937 16942
intro 16943
= 13174 1
spec 95 0 1724
mp 16945 16946 13178
intro 16947
gen 16948
mp 98 16944 16949
intro 16950
* 1 0
= 16952 0
spec 90 0 1724
mul0 1
law 16955
mp 16953 16954 16956
intro 16957
gen 16958
mp 93 16951 16959
intro 16960
* 69 198
* 17 226
= 16962 16963
imp 84 16964
all 16965
* 59 0
* 5 16952
= 16967 16968
ind 84
* 69 0
= 16971 1
* 5 0
* 17 0
= 16974 70
= 1 16973
refl 16952
law 16977
subst 16976 16952 0 16956 16978
refl 16973
law 16980
subst 16975 0 16952 16979 16981
= 1 16974
mul0 5
law 16984
subst 16983 16973 0 16985 16981
subst 14676 16973 16968 16982 16986
mul0 59
law 16988
subst 16972 0 16968 16987 16989
mp 16969 16970 16990
* 426 6
= 16992 1
+ 82 69
* 426 5
+ 16995 426
= 16996 1
+ 83 69
+ 13836 426
= 16999 1
+ 59 5
* 17 17001
+ 69 17
* 117 17003
= 17004 331
= 1 15735
mulS 5 1
law 17007
refl 226
law 17009
subst 17006 226 17001 17008 17010
refl 17002
law 17012
subst 17005 17001 226 17011 17013
= 1 17004
+ 69 1
* 117 17016
+ 13836 331
= 17017 17018
spec 11423 59 11424
spec 17019 5 17020
subst 17015 17002 16998 17021 17013
subst 17000 17002 16963 17014 17022
= 16996 12927
refl 16994
law 17025
subst 17024 82 83 1724 17026
subst 16997 16998 16963 17023 17027
mulS 69 1
law 17029
subst 16993 16994 16963 17028 17030
intro 17031
gen 17032
mp 16966 16991 17033
gen 17034
gen 17035
mp 87 16961 17036
intro 17037
* 1772 5
= 17039 1
* 1 18
* 5 1772
= 17042 1
+ 1369 64
+ 4571 3656
= 17045 1
+ 70 64
+ 153 3656
+ 153 1
= 17048 17049
spec 66 1 1724
spec 65 5 17051
refl 17047
law 17053
subst 17050 64 59 17052 17054
= 17045 15815
spec 65 17 17051
refl 17044
law 17058
subst 17056 1369 70 17057 17059
subst 17046 17047 77 17055 17060
* 5 118
+ 4571 59
= 17062 17063
spec 73 17 10658
spec 17064 5 17065
subst 17043 17044 77 17061 17066
* 1772 1
* 1 1772
= 17068 17069
spec 66 18 1724
spec 17070 1 17071
subst 17040 17041 77 17067 17072
gen 17073
gen 17074
gen 17075
mp 81 17038 17076
intro 17077
* 17 15940
+ 69 225
= 17079 17080
imp 72 17081
all 17082
* 5 13174
+ 59 16973
= 17084 17085
ind 72
* 17 13144
= 17088 1
= 69 1
+ 59 0
+ 69 0
= 17092 17016
refl 17091
law 17094
subst 17093 0 16973 16986 17095
= 1 17092
add0 59
law 17098
subst 17097 17091 59 17099 17095
subst 17090 17091 17085 17096 17100
= 17088 70
refl 17084
law 17103
subst 17102 13174 1 13178 17104
subst 17089 59 17085 17101 17105
mp 17086 17087 17106
* 117 15955
= 17108 1
* 17 9
* 117 15953
= 17111 1
+ 68 17
* 117 18
+ 17114 117
= 17115 1
+ 71 17
+ 426 153
+ 17118 117
= 17119 1
+ 70 17
+ 69 17121
+ 153 117
+ 426 17123
+ 426 1
= 17124 17125
mulS 17 1
law 17127
subst 15656 225 17121 17128 15658
refl 17122
law 17130
subst 17126 17121 225 17129 17131
+ 17118 1
+ 426 17049
= 17133 17134
+ 4548 5
+ 17136 1
+ 4548 8
= 17137 17138
all 17139
spec 23 69 1724
spec 17140 70 17141
spec 17135 17 17142
subst 17120 17122 17080 17132 17143
= 17115 5503
refl 17113
law 17146
subst 17145 68 71 1724 17147
subst 17116 17117 17080 17144 17148
mulS 17 8
law 17150
subst 17112 17113 17080 17149 17151
= 17108 331
refl 17079
law 17154
subst 17153 15940 9 15958 17155
subst 17109 17110 17080 17152 17156
intro 17157
gen 17158
mp 17083 17107 17159
gen 17160
gen 17161
mp 75 17078 17162
intro 17163
= 226 14702
imp 65 17165
all 17166
= 16952 48
ind 65
= 16973 1
* 0 5
= 1 17171
spec 49 1 1724
refl 48
law 17174
subst 17172 48 0 17173 17175
subst 17170 0 48 17176 16956
mp 17168 17169 17177
= 15735 1
= 17003 1
+ 64 5
* 6 17
= 1 17182
spec 62 1 1724
spec 61 5 17184
refl 14702
law 17186
subst 17183 14702 17181 17185 17187
= 17003 42
refl 17001
law 17190
subst 17189 59 64 1724 17191
subst 17180 17181 14702 17188 17192
subst 17179 17001 14702 17193 17008
intro 17194
gen 17195
mp 17167 17178 17196
gen 17197
mp 67 17164 17198
intro 17199
* 6 198
+ 226 198
= 17201 17202
imp 61 17203
all 17204
+ 16952 0
= 14825 17206
ind 61
= 14829 1
+ 16973 0
= 1 17210
add0 16952
law 17212
refl 17206
law 17214
subst 17211 17206 16952 17213 17215
subst 14676 16952 17206 17216 16979
subst 17209 0 17206 17217 14833
mp 17207 17208 17218
* 173 6
= 17220 1
+ 13397 173
= 17222 1
+ 60 6
+ 69 5
+ 17225 173
= 17226 1
+ 60 5
s 17228
+ 17225 17
s 17230
= 17231 1
+ 17001 1
s 17233
+ 17003 5
s 17235
= 17236 1
+ 17001 198
+ 17003 6
= 17239 16183
refl 17238
law 17241
subst 17240 17001 226 17011 17242
= 1 17239
addS 17001 1
law 17245
subst 17244 17238 17234 17246 17242
subst 17237 17238 17202 17243 17247
= 17231 198
+ 17225 1
+ 17016 5
= 17250 17251
+ 522 1
+ 17125 5
= 17253 17254
all 17255
spec 29 59 1724
spec 17256 1 17257
spec 17252 5 17258
refl 17229
law 17260
subst 17249 17228 17233 17259 17261
subst 17232 17234 17202 17248 17262
addS 60 5
law 17264
subst 17227 17229 17202 17263 17265
= 17222 16187
subst 17267 58 60 1724 14953
subst 17223 17224 17202 17266 17268
mulS 6 1
law 17270
subst 17221 14951 17202 17269 17271
intro 17272
gen 17273
mp 17205 17219 17274
gen 17275
mp 63 17200 17276
intro 17277
* 51 198
= 17279 198
imp 56 17280
all 17281
* 51 0
= 17283 0
ind 56
mul0 51
law 17286
mp 17284 17285 17287
* 51 6
= 17289 1
+ 55 51
+ 238 51
= 17292 1
+ 55 0
s 17294
+ 238 0
s 17296
= 17297 1
s 55
= 239 198
refl 17299
law 17301
subst 17300 55 1 1724 17302
= 17297 198
add0 55
law 17305
refl 17295
law 17307
subst 17304 17294 55 17306 17308
subst 17298 17299 198 17303 17309
addS 55 0
law 17311
subst 17293 17295 198 17310 17312
mulS 51 1
law 17314
subst 17290 17291 198 17313 17315
intro 17316
gen 17317
mp 17282 17288 17318
mp 57 17278 17319
intro 17320
= 10605 1
+ 16952 1
+ 16973 5
= 17324 1
= 17324 13
refl 17323
law 17327
subst 17326 16952 0 16956 17328
subst 17325 2 1 16939 17329
mulS 1 0
law 17331
subst 17322 17323 1 17330 17332
gen 17333
mp 54 17321 17334
intro 17335
* 0 198
= 17337 0
imp 49 17338
all 17339
* 0 0
= 17341 0
ind 49
mul0 0
law 17344
mp 17342 17343 17345
* 0 6
= 17347 1
+ 48 0
+ 17171 0
= 17350 1
add0 48
law 17352
subst 17351 48 0 1724 17353
mulS 0 1
law 17355
subst 17348 17349 0 17354 17356
intro 17357
gen 17358
mp 17340 17346 17359
mp 50 17336 17360
intro 17361
= 118 25
imp 17363 6040
= 133 8
imp 17365 2457
all 17366
spec 40 17 1724
spec 17367 5 17368
spec 17364 1 17369
= 140 1
= 16240 1
spec 14 5 13170
subst 17372 13 8 17373 1724
subst 17371 42 8 17374 16276
mp 36 17370 17375
intro 17376
gen 17377
gen 17378
gen 17379
mp 47 17362 17380
intro 17381
+ 17 198
= 17383 15940
imp 17384 37
imp 38 17385
all 17386
= 13144 13174
imp 17388 109
ind 38
subst 16919 13174 1 13178 1724
subst 5885 13144 1 17391 16199
intro 17392
mp 17389 17390 17393
= 16235 9
inj 25 8
law 17396
+ 117 6
= 17398 1
subst 17399 15940 9 15958 1724
= 1 17398
addS 17 1
law 17402
refl 17383
law 17404
subst 17401 17383 16235 17403 17405
subst 16238 17383 9 17400 17406
mp 17395 17397 17407
mp 36 1724 17408
intro 17409
intro 17410
gen 17411
mp 17387 17394 17412
gen 17413
gen 17414
mp 41 17382 17415
intro 17416
+ 117 18
= 17418 1
+ 1772 5
= 17420 1
+ 10563 1
+ 1871 1
= 17423 11274
spec 10512 17 10513
spec 17424 1 17425
= 17420 13
spec 5504 5 5505
refl 19
law 17429
subst 17427 18 10563 17428 17430
subst 17421 17422 31 17426 17431
= 1 17420
+ 1772 1
= 17434 11273
spec 5557 5 5558
spec 17435 1 17436
subst 17433 19 20 17437 17430
subst 17419 19 31 17432 17438
gen 17439
gen 17440
gen 17441
mp 35 17417 17442
intro 17443
+ 17 13
+ 140 17
= 1 17446
spec 5557 1 5558
spec 10511 5 17448
refl 26
law 17450
subst 17447 26 17445 17449 17451
= 17418 118
refl 20
law 17454
subst 17453 8 13 10811 17455
subst 17419 17445 26 17452 17456
subst 17421 20 26 17457 17437
gen 17458
gen 17459
gen 17460
mp 30 17444 17461
intro 17462
+ 18 198
+ 17 15940
= 17464 17465
imp 21 17466
all 17467
+ 8 0
+ 5 13174
= 17469 17470
ind 21
+ 18 0
= 17473 1
= 18 25
= 1 13144
refl 13174
law 17477
subst 17476 13174 1 13178 17478
refl 8
law 17480
subst 17475 1 13174 17479 17481
add0 8
law 17483
subst 17474 8 17470 17482 17484
mp 17471 17472 17485
+ 1772 6
= 17487 1
s 19
s 17420
= 17490 1
s 20
s 17418
= 17493 1
+ 17 9
+ 117 15953
= 17496 118
refl 17495
law 17498
subst 17497 9 15940 15961 17499
= 1 17496
addS 17 8
law 17502
subst 17501 17495 17492 17503 17499
subst 17494 17495 17465 17500 17504
= 17490 198
refl 17489
law 17507
subst 17506 19 20 1724 17508
subst 17491 17492 17465 17505 17509
addS 18 1
law 17511
subst 17488 17489 17465 17510 17512
intro 17513
gen 17514
mp 17468 17486 17515
gen 17516
gen 17517
mp 24 17463 17518
intro 17519
= 15940 13116
imp 14 17521
all 17522
= 13174 2
ind 14
= 1 1807
refl 2
law 17527
subst 17526 2 1 16939 17528
subst 16917 1 2 17529 13178
mp 17524 17525 17530
s 13
= 1 13119
spec 11 1 1724
spec 10 5 17534
subst 17533 13116 17532 17535 13190
= 15953 198
refl 9
law 17538
subst 17537 8 13 1724 17539
subst 15954 17532 13116 17536 17540
subst 16195 9 13116 17541 15958
intro 17542
gen 17543
mp 17523 17531 17544
gen 17545
mp 16 17520 17546
intro 17547
+ 6 198
s 15940
= 17549 17550
imp 10 17551
all 17552
+ 198 0
= 17554 13175
ind 10
+ 6 0
= 17557 1
subst 16139 1 13174 17479 16158
add0 198
law 17560
subst 17558 198 13175 17559 17561
mp 17555 17556 17562
+ 173 6
= 17564 1
s 7
s 13122
= 17567 1
s 9
s 15953
= 17570 198
refl 17569
law 17572
subst 17571 9 15940 15961 17573
= 17567 198
refl 17566
law 17576
subst 17575 7 9 1724 17577
subst 17568 17569 17550 17574 17578
addS 6 1
law 17580
subst 17565 17566 17550 17579 17581
intro 17582
gen 17583
mp 17553 17563 17584
gen 17585
mp 12 17548 17586
intro 17587
+ 0 198
= 17589 198
imp 3 17590
all 17591
+ 0 0
= 17593 0
ind 3
add0 0
law 17596
mp 17594 17595 17597
+ 0 6
= 17599 1
s 2
s 1807
= 17602 198
refl 17601
law 17604
subst 17603 2 1 1724 17605
addS 0 1
law 17607
subst 17600 17601 198 17606 17608
intro 17609
gen 17610
mp 17592 17598 17611
mp 4 17588 17612"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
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
    (link Peanis.Theory.pa target part9.rest 5 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → (∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((((n0 * n2) + n1) = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = ((n0 * n2) + n1)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((((n0 * n2) + n1) = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (n3 = 0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∀ n3 : Nat, (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((((n0 * n2) + n1) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = ((n0 * n2) + n1)))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((((n0 * n2) + n1) = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → False) → (n3 = 0))) → (n3 = 0))))))) :=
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
