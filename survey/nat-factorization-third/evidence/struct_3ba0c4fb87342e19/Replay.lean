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
= 3 0
imp 27 7
* 1 11
s 29
= 4 30
imp 31 7
all 32
imp 33 7
v n2
* 3 30
+ 36 1
= 35 37
imp 38 7
all 39
imp 40 7
imp 41 7
imp 34 42
imp 43 7
s 35
+ 45 3
v n7
= 46 47
imp 48 7
all 49
imp 50 7
s 11
+ 52 3
* 45 5
s 54
= 53 55
imp 56 7
all 57
imp 58 7
* 3 55
+ 60 11
= 13 61
imp 62 7
all 63
imp 64 7
imp 65 7
imp 59 66
imp 67 7
v n8
* 11 69
s 70
+ 71 3
s 45
* 73 5
s 74
= 72 75
imp 76 7
all 77
imp 78 7
* 3 75
+ 80 70
= 13 81
imp 82 7
all 83
imp 84 7
imp 85 7
imp 79 86
imp 87 7
imp 68 88
imp 51 89
all 90
all 91
s 5
+ 93 3
v n5
s 95
* 96 11
s 97
= 94 98
imp 99 7
all 100
imp 101 7
* 3 98
+ 103 5
= 35 104
imp 105 7
all 106
imp 107 7
imp 108 7
imp 102 109
imp 110 7
imp 111 7
imp 92 112
imp 113 7
imp 114 7
imp 44 115
imp 116 7
imp 117 7
all 118
imp 119 7
imp 120 7
all 121
imp 122 7
= 12 35
imp 124 7
all 125
imp 126 7
imp 123 127
all 128
v n9
= 46 130
imp 131 7
all 132
imp 133 7
v n10
* 11 135
s 136
+ 137 3
= 138 75
imp 139 7
all 140
imp 141 7
+ 80 136
= 13 143
imp 144 7
all 145
imp 146 7
imp 147 7
imp 142 148
imp 149 7
imp 68 150
imp 134 151
all 152
all 153
+ 96 3
s 47
* 156 11
s 157
= 155 158
imp 159 7
all 160
imp 161 7
* 3 158
+ 163 95
= 35 164
imp 165 7
all 166
imp 167 7
imp 168 7
imp 162 169
imp 170 7
imp 171 7
imp 154 172
imp 173 7
imp 174 7
imp 44 175
imp 176 7
imp 177 7
all 178
imp 179 7
imp 180 7
all 181
imp 182 7
v n6
= 4 184
imp 185 7
all 186
imp 187 7
= 12 47
imp 189 7
all 190
imp 191 7
= 3 184
imp 19 193
imp 192 194
all 195
imp 196 7
imp 188 197
imp 198 7
+ 47 3
= 200 1
imp 201 7
all 202
imp 203 7
= 35 0
imp 204 205
= 13 0
imp 207 205
= 46 69
imp 209 7
all 210
imp 211 7
v n12
* 11 213
s 214
+ 215 3
= 216 75
imp 217 7
all 218
imp 219 7
+ 80 214
= 13 221
imp 222 7
all 223
imp 224 7
imp 225 7
imp 220 226
imp 227 7
imp 68 228
imp 212 229
all 230
all 231
s 184
* 233 11
s 234
= 94 235
imp 236 7
all 237
imp 238 7
* 3 235
+ 240 5
= 35 241
imp 242 7
all 243
imp 244 7
imp 245 7
imp 239 246
imp 247 7
imp 248 7
imp 232 249
imp 250 7
imp 251 7
imp 44 252
imp 253 7
imp 254 7
all 255
imp 256 7
imp 257 7
all 258
imp 259 7
* 3 11
= 261 95
imp 262 7
imp 260 263
imp 264 7
imp 265 7
all 266
imp 267 7
= 4 47
imp 269 7
all 270
imp 271 7
imp 207 7
* 47 3
= 274 11
imp 275 7
all 276
imp 277 7
imp 278 7
imp 273 279
imp 272 280
imp 281 7
imp 268 282
imp 283 7
imp 284 7
imp 208 285
imp 286 7
imp 287 7
imp 206 288
imp 289 7
imp 290 7
all 291
imp 292 7
imp 199 293
imp 199 7
= 11 0
imp 295 296
imp 297 7
imp 294 298
imp 299 7
= 46 184
imp 301 7
all 302
imp 303 7
imp 304 151
all 305
all 306
s 13
* 308 11
s 309
= 94 310
imp 311 7
all 312
imp 313 7
* 3 310
+ 315 5
= 35 316
imp 317 7
all 318
imp 319 7
imp 320 7
imp 314 321
imp 322 7
imp 323 7
imp 307 324
imp 325 7
imp 326 7
imp 44 327
imp 328 7
imp 329 7
all 330
imp 331 7
imp 332 7
all 333
imp 334 7
* 5 3
= 336 11
imp 337 7
all 338
imp 339 7
imp 335 340
imp 300 341
imp 183 342
all 343
all 344
all 345
imp 129 346
imp 346 129
imp 348 7
imp 347 349
imp 350 7
imp 28 351
imp 26 352
all 353
all 354
all 355"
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
* 5 589
s 914
+ 915 1
= 916 278
imp 917 89
all 918
imp 919 89
+ 283 914
= 132 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 271 928
imp 256 929
all 930
all 931
= 742 239
imp 933 89
all 934
imp 935 89
+ 244 117
= 17 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
imp 944 89
imp 932 945
imp 946 89
imp 947 89
imp 252 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
= 1 51
imp 956 957
all 958
all 959
= 742 879
imp 961 89
all 962
imp 963 89
+ 884 117
= 17 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 964 970
imp 971 89
imp 972 89
imp 873 973
imp 974 89
imp 975 89
imp 252 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
= 174 596
imp 985 89
all 986
imp 987 89
* 5 767
s 989
+ 990 1
= 991 278
imp 992 89
all 993
imp 994 89
+ 283 989
= 132 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 271 1003
imp 988 1004
all 1005
all 1006
* 640 5
s 1008
= 742 1009
imp 1010 89
all 1011
imp 1012 89
* 1 1009
+ 1014 117
= 17 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1013 1020
imp 1021 89
imp 1022 89
imp 1007 1023
imp 1024 89
imp 1025 89
imp 252 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
* 1 117
= 5 1035
imp 1036 89
imp 1034 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 984 1042
all 1043
all 1044
all 1045
= 639 1009
imp 1047 89
all 1048
imp 1049 89
+ 1014 132
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1050 1056
imp 1057 89
imp 1058 89
imp 1007 1059
imp 1060 89
imp 1061 89
imp 252 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1034 109
imp 1070 1071
all 1072
all 1073
all 1074
all 1075
* 5 800
s 1077
+ 1078 1
= 1079 278
imp 1080 89
all 1081
imp 1082 89
+ 283 1077
= 132 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1083 1089
imp 1090 89
imp 271 1091
imp 760 1092
all 1093
all 1094
imp 1095 854
imp 1096 89
imp 1097 89
imp 252 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
+ 767 589
= 174 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 1092
all 1112
all 1113
* 272 117
s 1115
+ 1116 1
+ 589 132
s 1118
* 1119 5
s 1120
= 1117 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 1115
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1114 1135
imp 1136 89
imp 1137 89
imp 252 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1106 1146
all 1147
all 1148
imp 865 1149
all 1150
all 1151
all 1152
= 174 767
imp 1154 89
all 1155
imp 1156 89
imp 1157 1092
all 1158
all 1159
* 866 5
s 1161
= 639 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 132
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
imp 1175 89
imp 1160 1176
imp 1177 89
imp 1178 89
imp 252 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 988 1092
all 1188
all 1189
imp 1190 1023
imp 1191 89
imp 1192 89
imp 252 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
= 70 5
imp 1202 89
all 1203
imp 1204 89
imp 1201 1205
imp 1187 1206
imp 137 1207
all 1208
all 1209
all 1210
all 1211
all 1212
= 331 5
imp 1214 89
all 1215
imp 1216 89
imp 1205 1217
imp 335 1218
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
imp 1229 1205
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
imp 988 1255
all 1256
all 1257
imp 1258 1023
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
imp 1157 1255
all 1342
all 1343
= 742 1162
imp 1345 89
all 1346
imp 1347 89
+ 1167 117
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
imp 1201 1270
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
imp 1201 1408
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
imp 1034 361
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
= 237 17
imp 1509 89
all 1510
imp 1511 89
imp 957 89
= 1 17
imp 1513 1514
imp 493 1515
all 1516
imp 1517 89
imp 1512 1518
imp 1519 89
= 118 51
imp 1521 89
all 1522
imp 1523 89
imp 1524 1405
imp 1340 1405
= 64 132
imp 1527 89
imp 1034 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1217 89
imp 1377 1534
imp 1474 1535
imp 1536 89
imp 1533 1537
imp 1538 89
imp 1539 89
imp 1526 1540
imp 1541 89
imp 1542 89
imp 1525 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1520 1548
imp 1520 89
imp 1550 196
imp 1551 89
imp 1549 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
all 1557
all 1558
imp 1201 574
all 1560
imp 1434 1561
all 1562
all 1563
all 1564
all 1565
= 0 0
imp 1567 1405
= 64 0
imp 1569 89
imp 1034 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1567 89
imp 1576 1534
imp 1474 1577
imp 1578 89
imp 1575 1579
imp 1580 89
imp 1581 89
imp 1568 1582
imp 1583 89
imp 1584 89
imp 1525 1585
imp 1586 89
imp 1587 1405
all 1588
all 1589
all 1590
imp 1434 1406
all 1592
all 1593
all 1594
all 1595
+ 589 1
= 1597 51
imp 1598 89
all 1599
imp 1600 89
imp 1601 1340
= 132 0
imp 1603 1340
v n11
* 5 1605
s 1606
+ 1607 1
= 1608 278
imp 1609 89
all 1610
imp 1611 89
+ 283 1606
= 132 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1612 1618
imp 1619 89
imp 271 1620
imp 1282 1621
all 1622
all 1623
imp 1624 1302
imp 1625 89
imp 1626 89
imp 252 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
= 1035 272
imp 1636 89
imp 1635 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
= 237 589
imp 1643 89
all 1644
imp 1645 89
imp 1603 89
* 589 1
= 1648 117
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1647 1653
imp 1646 1654
imp 1655 89
imp 1642 1656
imp 1657 89
imp 1658 89
imp 1604 1659
imp 1660 89
imp 1661 89
imp 1602 1662
imp 1663 89
imp 1601 1405
imp 1603 1405
imp 988 1621
all 1667
all 1668
imp 1669 1023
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
= 64 272
imp 1681 89
imp 1680 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
= 1648 5
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1647 1692
imp 1646 1693
imp 1694 89
imp 1687 1695
imp 1696 89
imp 1697 89
imp 1666 1698
imp 1699 89
imp 1700 89
imp 1665 1701
imp 1702 89
= 117 5
imp 1703 1704
imp 1664 1705
all 1706
all 1707
all 1708
all 1709
all 1710
all 1711
imp 1368 1528
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1377 1278
imp 1238 1718
imp 1719 89
imp 1717 1720
imp 1721 89
imp 1722 89
imp 1341 1723
imp 1724 89
imp 1725 89
imp 1339 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1269 1528
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 1720
imp 1737 89
imp 1738 89
imp 1526 1739
imp 1740 89
imp 1741 89
imp 1477 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 109
imp 1731 1748
all 1749
all 1750
all 1751
all 1752
= 1 117
imp 1513 1754
imp 574 1755
all 1756
imp 1757 89
imp 1474 1758
imp 1759 89
= 1 132
imp 1513 1761
imp 445 1762
all 1763
imp 1764 89
imp 1417 1765
imp 1766 89
imp 1767 1496
imp 1767 89
imp 1769 196
imp 1770 89
imp 1768 1771
imp 1772 89
imp 1773 126
all 1774
imp 1476 1775
imp 1775 1476
imp 1777 89
imp 1776 1778
imp 1779 89
imp 197 1780
imp 1760 1781
all 1782
all 1783
all 1784
imp 1404 1223
imp 1603 1223
imp 1160 1357
imp 1788 89
imp 1789 89
imp 252 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 1682
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1647 1423
imp 1417 1804
imp 1805 89
imp 1803 1806
imp 1807 89
imp 1808 89
imp 1787 1809
imp 1810 89
imp 1811 89
imp 1786 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1760 1817
imp 1760 89
imp 1819 1405
imp 1820 89
imp 1818 1821
imp 1822 89
imp 865 574
imp 1823 1824
all 1825
all 1826
all 1827
all 1828
+ 640 1
= 1830 1288
imp 1831 89
all 1832
imp 1833 89
+ 1293 272
= 17 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1834 1840
imp 1841 89
imp 1842 89
imp 1285 1843
imp 1844 89
imp 1845 89
imp 252 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
= 59 596
imp 1855 89
all 1856
imp 1857 89
= 1 589
imp 1513 1859
imp 1858 1860
all 1861
imp 1862 89
imp 1646 1863
imp 1864 89
+ 596 1
= 1866 51
imp 1867 89
all 1868
imp 1869 89
imp 1870 1223
v n12
* 5 1872
s 1873
+ 1874 1
= 1875 278
imp 1876 89
all 1877
imp 1878 89
+ 283 1873
= 132 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1879 1885
imp 1886 89
imp 271 1887
imp 1157 1888
all 1889
all 1890
imp 1891 1357
imp 1892 89
imp 1893 89
imp 252 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 1682
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
= 237 596
imp 1908 89
all 1909
imp 1910 89
* 596 1
= 1912 5
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1647 1917
imp 1911 1918
imp 1919 89
imp 1907 1920
imp 1921 89
imp 1922 89
imp 1787 1923
imp 1924 89
imp 1925 89
imp 1871 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1865 1931
imp 1865 89
imp 1933 1405
imp 1934 89
imp 1932 1935
imp 1936 89
imp 760 1255
all 1938
all 1939
imp 1940 854
imp 1941 89
imp 1942 89
imp 252 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 1217
imp 1937 1952
imp 1854 1953
all 1954
all 1955
all 1956
imp 1957 1476
imp 1476 1957
hyp
= 1334 17
imp 1961 89
all 1962
imp 1963 89
= 1597 117
imp 1965 89
all 1966
imp 1967 89
= 174 1239
imp 1969 89
all 1970
imp 1971 89
imp 1972 1621
all 1973
all 1974
+ 866 1
s 767
* 1977 5
s 1978
= 1976 1979
imp 1980 89
all 1981
imp 1982 89
* 1 1979
+ 1984 589
= 17 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1983 1990
imp 1991 89
imp 1992 89
imp 1975 1993
imp 1994 89
imp 1995 89
imp 252 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 1680 1422
imp 2004 2005
imp 1968 2006
= 1866 132
imp 2008 89
all 2009
imp 2010 89
= 174 1605
imp 2012 89
all 2013
imp 2014 89
imp 2015 1888
all 2016
all 2017
s 800
* 2019 5
s 2020
= 639 2021
imp 2022 89
all 2023
imp 2024 89
* 1 2021
+ 2026 132
= 17 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2025 2032
imp 2033 89
imp 2034 89
imp 2018 2035
imp 2036 89
imp 2037 89
imp 252 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 1902 1205
imp 2046 2047
imp 2011 2048
all 2049
+ 767 1
= 2051 117
imp 2052 89
all 2053
imp 2054 89
= 174 1872
imp 2056 89
all 2057
imp 2058 89
v n13
* 5 2060
s 2061
+ 2062 1
= 2063 278
imp 2064 89
all 2065
imp 2066 89
+ 283 2061
= 132 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2067 2073
imp 2074 89
imp 271 2075
imp 2059 2076
all 2077
all 2078
s 1239
* 2080 5
s 2081
= 639 2082
imp 2083 89
all 2084
imp 2085 89
* 1 2082
+ 2087 132
= 17 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2086 2093
imp 2094 89
imp 2095 89
imp 2079 2096
imp 2097 89
imp 2098 89
imp 252 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 988 2076
all 2108
all 2109
imp 2110 1023
imp 2111 89
imp 2112 89
imp 252 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 1205
imp 2107 2122
imp 2055 2123
all 2124
all 2125
v n14
* 5 2127
s 2128
+ 2129 1
= 2130 278
imp 2131 89
all 2132
imp 2133 89
+ 283 2128
= 132 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2134 2140
imp 2141 89
imp 271 2142
imp 1157 2143
all 2144
all 2145
imp 2146 1176
imp 2147 89
imp 2148 89
imp 252 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 988 2143
all 2158
all 2159
imp 2160 1023
imp 2161 89
imp 2162 89
imp 252 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 1205
imp 2157 2172
imp 137 2173
all 2174
all 2175
all 2176
spec 1212 272 1960
spec 2177 132 2178
spec 2126 5 2179
spec 2050 17 2180
spec 2007 1 2181
= 59 767
imp 2183 89
all 2184
imp 2185 89
= 1 596
imp 1513 2187
imp 2186 2188
all 2189
imp 2190 89
imp 1911 2191
imp 2192 89
= 2051 51
imp 2194 89
all 2195
imp 2196 89
imp 2197 1405
= 272 0
imp 2199 1405
= 64 589
imp 2201 89
imp 2121 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
= 237 767
imp 2208 89
all 2209
imp 2210 89
imp 2199 89
* 767 1
= 2213 5
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 2212 2218
imp 2211 2219
imp 2220 89
imp 2207 2221
imp 2222 89
imp 2223 89
imp 2200 2224
imp 2225 89
imp 2226 89
imp 2198 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2193 2232
imp 2193 89
imp 2234 196
imp 2235 89
imp 2233 2236
imp 2237 89
= 1597 5
imp 2239 89
all 2240
imp 2241 89
imp 2238 2242
= 742 1979
imp 2244 89
all 2245
imp 2246 89
+ 1984 117
= 17 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2247 2253
imp 2254 89
imp 2255 89
imp 1975 2256
imp 2257 89
imp 2258 89
imp 252 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 445
all 2268
all 2243
imp 2269 2270
imp 2270 2269
imp 2272 89
imp 2271 2273
= 742 2021
imp 2275 89
all 2276
imp 2277 89
+ 2026 117
= 17 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2278 2284
imp 2285 89
imp 2286 89
imp 2018 2287
imp 2288 89
imp 2289 89
imp 252 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 361
all 2299
= 59 800
imp 2301 89
all 2302
imp 2303 89
= 1 767
imp 1513 2305
imp 2304 2306
all 2307
imp 2308 89
imp 2211 2309
imp 2310 89
+ 800 1
= 2312 51
imp 2313 89
all 2314
imp 2315 89
imp 2316 1405
imp 2171 1408
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
= 237 800
imp 2323 89
all 2324
imp 2325 89
* 800 1
= 2327 5
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 1224 2332
imp 2326 2333
imp 2334 89
imp 2322 2335
imp 2336 89
imp 2337 89
imp 1407 2338
imp 2339 89
imp 2340 89
imp 2317 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2311 2346
imp 2311 89
imp 2348 196
imp 2349 89
imp 2347 2350
imp 2351 89
= 1866 5
imp 2353 89
all 2354
imp 2355 89
imp 2352 2356
all 2357
imp 2300 2358
imp 2358 2300
imp 2360 89
imp 2359 2361
imp 2362 89
imp 197 2363
imp 2193 2364
imp 2121 361
all 2366
= 59 1239
imp 2368 89
all 2369
imp 2370 89
= 1 800
imp 1513 2372
imp 2371 2373
all 2374
imp 2375 89
imp 2326 2376
imp 2377 89
+ 1239 1
= 2379 51
imp 2380 89
all 2381
imp 2382 89
imp 2383 1405
v n15
* 5 2385
s 2386
+ 2387 1
= 2388 278
imp 2389 89
all 2390
imp 2391 89
+ 283 2386
= 132 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2392 2398
imp 2399 89
imp 271 2400
imp 988 2401
all 2402
all 2403
imp 2404 1023
imp 2405 89
imp 2406 89
imp 252 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 1408
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
= 237 1239
imp 2421 89
all 2422
imp 2423 89
* 1239 1
= 2425 5
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 1224 2430
imp 2424 2431
imp 2432 89
imp 2420 2433
imp 2434 89
imp 2435 89
imp 1407 2436
imp 2437 89
imp 2438 89
imp 2384 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2378 2444
imp 2378 89
imp 2446 196
imp 2447 89
imp 2445 2448
imp 2449 89
imp 2450 126
all 2451
imp 2367 2452
imp 2452 2367
imp 2454 89
imp 2453 2455
imp 2456 89
imp 197 2457
imp 2311 2458
all 2459
spec 1784 272 1960
spec 2460 132 2461
spec 2365 117 2462
mp 1865 2463 1960
mp 1377 2464 1960
mp 2271 1960 1960
intro 2466
intro 2467
mp 2274 2465 2468
intro 2469
dne 2470
mp 2269 2471 1960
spec 2243 5 2472
mp 1937 2473 1960
mp 1964 2182 2474
mp 1854 2475 1960
mp 1951 2476 1960
intro 2477
intro 2478
intro 2479
gen 2480
gen 2481
gen 2482
intro 2483
mp 1959 1960 2484
= 59 589
imp 2486 89
all 2487
imp 2488 89
= 1 272
imp 1513 2490
imp 2489 2491
all 2492
imp 2493 89
imp 1238 2494
imp 2495 89
imp 1680 1528
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 1377 1692
imp 1646 2502
imp 2503 89
imp 2501 2504
imp 2505 89
imp 2506 89
imp 1526 2507
imp 2508 89
imp 2509 89
imp 1665 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2496 2515
imp 2496 89
imp 2517 196
imp 2518 89
imp 2516 2519
imp 2520 89
imp 2521 89
all 2522
imp 1034 1682
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 1647 1534
imp 1474 2529
imp 2530 89
imp 2528 2531
imp 2532 89
imp 2533 89
imp 1666 2534
imp 2535 89
imp 2536 89
imp 1525 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 1520 2542
imp 2543 1552
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
spec 1558 5 1960
spec 2548 117 2549
= 70 117
imp 2551 89
all 2552
imp 2553 89
imp 1951 89
all 2555
imp 760 1621
all 2557
all 2558
imp 2559 854
imp 2560 89
imp 2561 89
imp 252 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
spec 912 132 1960
spec 2573 1 2574
= 331 132
imp 2576 89
all 2577
imp 2578 89
= 1418 17
imp 2580 89
all 2581
imp 2582 89
imp 1205 1422
imp 2583 2584
imp 1205 1277
imp 1381 2586
all 2587
spec 1221 17 1960
spec 2588 1 2589
spec 2585 117 2590
imp 2197 1340
imp 2199 1340
imp 1282 2076
all 2594
all 2595
imp 2596 1302
imp 2597 89
imp 2598 89
imp 252 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 2202
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 2221
imp 2613 89
imp 2614 89
imp 2593 2615
imp 2616 89
imp 2617 89
imp 2592 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2193 2623
imp 2234 1223
imp 2625 89
imp 2624 2626
imp 2627 89
imp 2628 2005
imp 2004 2629
+ 1286 1
= 2631 2021
imp 2632 89
all 2633
imp 2634 89
+ 2026 596
= 17 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2635 2641
imp 2642 89
imp 2643 89
imp 2018 2644
imp 2645 89
imp 2646 89
imp 252 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2316 1223
= 589 0
imp 2657 1223
imp 2146 1357
imp 2659 89
imp 2660 89
imp 252 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
= 64 596
imp 2670 89
imp 2669 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2657 89
imp 2677 2332
imp 2326 2678
imp 2679 89
imp 2676 2680
imp 2681 89
imp 2682 89
imp 2658 2683
imp 2684 89
imp 2685 89
imp 2656 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2311 2691
imp 2348 1405
imp 2693 89
imp 2692 2694
imp 2695 89
imp 760 1888
all 2697
all 2698
imp 2699 854
imp 2700 89
imp 2701 89
imp 252 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 1277
imp 2696 2711
imp 2655 2712
all 2713
= 1830 2082
imp 2715 89
all 2716
imp 2717 89
+ 2087 272
= 17 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2718 2724
imp 2725 89
imp 2726 89
imp 2079 2727
imp 2728 89
imp 2729 89
imp 252 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2383 1223
= 596 0
imp 2740 1223
imp 1157 2401
all 2742
all 2743
imp 2744 1357
imp 2745 89
imp 2746 89
imp 252 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
= 64 767
imp 2756 89
imp 2755 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2740 89
imp 2763 2430
imp 2424 2764
imp 2765 89
imp 2762 2766
imp 2767 89
imp 2768 89
imp 2741 2769
imp 2770 89
imp 2771 89
imp 2739 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2378 2777
imp 2446 1405
imp 2779 89
imp 2778 2780
imp 2781 89
imp 760 2076
all 2783
all 2784
imp 2785 854
imp 2786 89
imp 2787 89
imp 252 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 1217
imp 2782 2797
imp 2738 2798
all 2799
all 2800
spec 2801 17 1960
spec 2714 5 2802
spec 2630 1 2803
mp 1854 2804 1960
mp 1937 2805 1960
mp 1951 2806 1960
mp 1217 2591 2807
imp 1680 445
imp 2628 2809
imp 2710 2489
imp 2696 2811
all 2812
imp 1798 2757
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2763 1423
imp 1417 2819
imp 2820 89
imp 2818 2821
imp 2822 89
imp 2823 89
imp 2741 2824
imp 2825 89
imp 2826 89
imp 1786 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 1760 2832
imp 2833 1821
imp 2834 89
imp 865 1858
imp 2835 2836
all 2837
all 2838
spec 1828 117 1960
spec 2839 272 2840
spec 2813 5 2841
spec 2810 1 2842
mp 1937 2843 1960
mp 1951 2844 1960
mp 574 2808 2845
mp 2579 1960 2846
intro 2847
gen 2848
mp 2556 2575 2849
intro 2850
dne 2851
mp 2554 1960 2852
intro 2853
gen 2854
mp 2523 2550 2855
intro 2856
dne 2857
intro 2858
gen 2859
intro 2860
mp 1958 2485 2861
intro 2862
intro 2863
intro 2864
gen 2865
gen 2866
gen 2867
intro 2868
= 1 5
imp 256 850
all 2871
all 2872
imp 2873 945
imp 2874 89
imp 2875 89
imp 252 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 256 1004
all 2885
all 2886
imp 2887 945
imp 2888 89
imp 2889 89
imp 252 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 957
spec 959 17 1960
spec 2899 1 2900
imp 588 1004
all 2902
all 2903
* 376 5
s 2905
= 639 2906
imp 2907 89
all 2908
imp 2909 89
* 1 2906
+ 2911 132
= 17 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2910 2917
imp 2918 89
imp 2919 89
imp 2904 2920
imp 2921 89
imp 2922 89
imp 252 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
mp 1820 1960 1960
intro 2932
intro 2933
mp 1822 1960 2934
intro 2935
dne 2936
mp 1819 2937 1960
subst 2931 5 0 2938 1960
mp 2884 2901 2939
refl 1
law 2941
subst 2870 1 51 2940 2942
spec 92 117 1960
subst 445 51 1 2943 2944
mp 574 1960 2945
intro 2946
mp 1818 1960 1960
intro 2948
intro 2949
mp 1822 1960 2950
intro 2951
dne 2952
mp 1760 2953 1960
= 70 272
imp 2955 89
all 2956
imp 2957 89
spec 2956 1 1960
imp 1338 1340
= 1369 589
imp 2961 89
imp 1313 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2212 1382
imp 1238 2968
imp 2969 89
imp 2967 2970
imp 2971 89
imp 2972 89
imp 2593 2973
imp 2974 89
imp 2975 89
imp 2960 2976
imp 2977 89
imp 1798 1681
imp 2978 2979
imp 1601 1603
imp 2657 1603
= 1369 596
imp 2983 89
imp 2267 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
= 1648 17
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
imp 2677 2994
imp 1646 2995
imp 2996 89
imp 2989 2997
imp 2998 89
imp 2999 89
imp 2982 3000
imp 3001 89
imp 3002 89
imp 2981 3003
imp 3004 89
imp 1313 2201
imp 3005 3006
all 3007
= 1369 767
imp 3009 89
imp 1902 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
= 1912 17
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 2763 3020
imp 1911 3021
imp 3022 89
imp 3015 3023
imp 3024 89
imp 3025 89
imp 2741 3026
imp 3027 89
imp 3028 89
imp 1871 3029
imp 3030 89
imp 1680 2670
imp 3031 3032
all 3033
all 3034
imp 2197 1223
imp 1157 2076
all 3037
all 3038
imp 3039 1357
imp 3040 89
imp 3041 89
imp 252 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 1371
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
= 2213 17
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 1377 3060
imp 2211 3061
imp 3062 89
imp 3055 3063
imp 3064 89
imp 3065 89
imp 1341 3066
imp 3067 89
imp 3068 89
imp 3036 3069
imp 3070 89
imp 988 1888
all 3072
all 3073
imp 3074 1023
imp 3075 89
imp 3076 89
imp 252 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 1270
imp 3071 3086
all 3087
all 3088
all 3089
spec 1399 117 1960
spec 3090 132 3091
spec 3035 17 3092
spec 3008 1 3093
spec 2980 5 3094
mp 1814 3095 1960
mp 1070 3096 1960
mp 571 2959 3097
intro 3098
mp 2958 1960 3099
intro 3100
gen 3101
mp 1816 2954 3102
intro 3103
dne 3104
mp 574 1960 3105
intro 3106
mp 1819 2947 3107
intro 3108
dne 3109
intro 3110
intro 3111
gen 3112
gen 3113
gen 3114
gen 3115
mp 1829 2869 3116
intro 3117
imp 2515 712
spec 3119 1 1960
mp 1768 1960 1960
intro 3121
intro 3122
mp 1772 1960 3123
intro 3124
dne 3125
mp 1767 3126 1960
mp 1496 3120 3127
intro 3128
gen 3129
intro 3130
imp 1798 361
all 3132
imp 1680 1408
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 1224 1692
imp 1646 3139
imp 3140 89
imp 3138 3141
imp 3142 89
imp 3143 89
imp 1407 3144
imp 3145 89
imp 3146 89
imp 1665 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 712
all 3153
imp 3133 3154
imp 3154 3133
imp 3156 89
imp 3155 3157
imp 3158 89
imp 197 3159
imp 1417 3160
imp 1269 361
all 3162
imp 1870 1405
imp 3085 1408
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 1224 1917
imp 1911 3170
imp 3171 89
imp 3169 3172
imp 3173 89
imp 3174 89
imp 1407 3175
imp 3176 89
imp 3177 89
imp 3164 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 126
all 3184
imp 3163 3185
imp 3185 3163
imp 3187 89
imp 3186 3188
imp 3189 89
imp 197 3190
imp 1238 3191
all 3192
spec 1507 17 1960
spec 3193 5 3194
spec 3161 1 3195
mp 1474 1960 1960
intro 3197
intro 3198
mp 1759 1960 3199
intro 3200
dne 3201
mp 1474 3196 3202
mp 197 3203 1960
mp 1499 1960 1960
intro 3205
intro 3206
mp 1502 3204 3207
intro 3208
dne 3209
mp 1476 3210 1960
mp 1498 3131 3211
intro 3212
mp 1776 1960 3213
mp 1500 1960 1960
intro 3215
intro 3216
mp 1502 3204 3217
intro 3218
dne 3219
= 1334 5
imp 3221 89
all 3222
imp 3223 89
imp 1601 1223
imp 1157 1621
all 3226
all 3227
imp 3228 1357
imp 3229 89
imp 3230 89
imp 252 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 1528
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 2504
imp 3245 89
imp 3246 89
imp 1341 3247
imp 3248 89
imp 3249 89
imp 3225 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3085 1682
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 1920
imp 3261 89
imp 3262 89
imp 1666 3263
imp 3264 89
imp 3265 89
imp 3164 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 109
imp 1931 3272
imp 2199 1223
imp 3050 2202
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 2221
imp 3280 89
imp 3281 89
imp 3274 3282
imp 3283 89
imp 3284 89
imp 3036 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 2232 109
imp 3290 3291
all 3292
imp 2669 1528
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 1377 2332
imp 2326 3299
imp 3300 89
imp 3298 3301
imp 3302 89
imp 3303 89
imp 1341 3304
imp 3305 89
imp 3306 89
imp 2656 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 2171 1528
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 3301
imp 3318 89
imp 3319 89
imp 1526 3320
imp 3321 89
imp 3322 89
imp 2317 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 109
imp 3312 3329
all 3330
all 3331
spec 1752 132 1960
spec 3332 17 3333
spec 3293 1 3334
spec 3273 5 3335
mp 2516 1960 1960
intro 3337
intro 3338
mp 2520 1960 3339
intro 3340
dne 3341
mp 2496 3342 1960
mp 2515 3336 3343
mp 3255 3344 1960
imp 1865 3271
imp 1933 196
imp 3347 89
imp 3346 3348
imp 3349 89
imp 3350 3224
spec 3351 1 1960
mp 2521 3352 1960
subst 3224 1 5 3345 3353
mp 1319 1960 3354
intro 3355
gen 3356
mp 2523 2550 3357
intro 3358
dne 3359
intro 3360
gen 3361
mp 1498 3220 3362
intro 3363
mp 1777 3214 3364
intro 3365
intro 3366
intro 3367
gen 3368
gen 3369
gen 3370
mp 1785 3118 3371
intro 3372
imp 3239 1682
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 1695
imp 3379 89
imp 3380 89
imp 1787 3381
imp 3382 89
imp 3383 89
imp 3225 3384
imp 3385 89
imp 3386 89
all 3387
= 117 17
= 1369 272
imp 3390 89
imp 1635 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 1647 2994
imp 1646 3397
imp 3398 89
imp 3396 3399
imp 3400 89
imp 3401 89
imp 1604 3402
imp 3403 89
imp 3404 89
imp 1602 3405
imp 3406 89
imp 1870 1603
imp 2199 1603
imp 1972 1888
all 3410
all 3411
imp 3412 2256
imp 3413 89
imp 3414 89
imp 252 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
= 1035 589
imp 3424 89
imp 3423 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
= 1912 117
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 2212 3435
imp 1911 3436
imp 3437 89
imp 3430 3438
imp 3439 89
imp 3440 89
imp 3409 3441
imp 3442 89
imp 3443 89
imp 3408 3444
imp 3445 89
imp 1870 1340
imp 1282 1888
all 3448
all 3449
imp 3450 1302
imp 3451 89
imp 3452 89
imp 252 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 2202
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 2212 1917
imp 1911 3467
imp 3468 89
imp 3466 3469
imp 3470 89
imp 3471 89
imp 2593 3472
imp 3473 89
imp 3474 89
imp 3447 3475
imp 3476 89
= 132 117
imp 3477 3478
imp 3446 3479
imp 2197 2199
imp 2657 2199
imp 2015 2076
all 3483
all 3484
imp 3485 2287
imp 3486 89
imp 3487 89
imp 252 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
* 1 132
= 3497 596
imp 3498 89
imp 3496 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
= 2213 132
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 2677 3509
imp 2211 3510
imp 3511 89
imp 3504 3512
imp 3513 89
imp 3514 89
imp 3482 3515
imp 3516 89
imp 3517 89
imp 3481 3518
imp 3519 89
imp 2657 1405
imp 2121 2671
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 2677 2218
imp 2211 3527
imp 3528 89
imp 3526 3529
imp 3530 89
imp 3531 89
imp 3521 3532
imp 3533 89
imp 3534 89
imp 2198 3535
imp 3536 89
= 272 5
imp 3537 3538
imp 3520 3539
all 3540
imp 2316 2657
imp 2740 2657
imp 2059 2143
all 3544
all 3545
= 742 2082
imp 3547 89
all 3548
imp 3549 89
+ 2087 117
= 17 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3550 3556
imp 3557 89
imp 3558 89
imp 3546 3559
imp 3560 89
imp 3561 89
imp 252 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
= 1035 767
imp 3571 89
imp 3570 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
= 2327 117
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 2763 3582
imp 2326 3583
imp 3584 89
imp 3577 3585
imp 3586 89
imp 3587 89
imp 3543 3588
imp 3589 89
imp 3590 89
imp 3542 3591
imp 3592 89
imp 2740 1405
imp 2171 2757
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 2763 2332
imp 2326 3600
imp 3601 89
imp 3599 3602
imp 3603 89
imp 3604 89
imp 3594 3605
imp 3606 89
imp 3607 89
imp 2317 3608
imp 3609 89
= 589 5
imp 3610 3611
imp 3593 3612
all 3613
all 3614
imp 2383 1340
= 767 0
imp 3617 1340
imp 1282 2401
all 3619
all 3620
imp 3621 1302
imp 3622 89
imp 3623 89
imp 252 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
= 1035 800
imp 3633 89
imp 3632 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3617 89
= 2425 117
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3640 3645
imp 2424 3646
imp 3647 89
imp 3639 3648
imp 3649 89
imp 3650 89
imp 3618 3651
imp 3652 89
imp 3653 89
imp 3616 3654
imp 3655 89
imp 3617 1405
= 64 800
imp 3658 89
imp 2415 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3640 2430
imp 2424 3665
imp 3666 89
imp 3664 3667
imp 3668 89
imp 3669 89
imp 3657 3670
imp 3671 89
imp 3672 89
imp 2384 3673
imp 3674 89
imp 3675 1704
imp 3656 3676
all 3677
all 3678
all 3679
+ 1605 1
= 3681 51
imp 3682 89
all 3683
imp 3684 89
imp 3685 1340
v n16
* 5 3687
s 3688
+ 3689 1
= 3690 278
imp 3691 89
all 3692
imp 3693 89
+ 283 3688
= 132 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3694 3700
imp 3701 89
imp 271 3702
imp 1282 3703
all 3704
all 3705
imp 3706 1302
imp 3707 89
imp 3708 89
imp 252 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 1637
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
= 237 1605
imp 3723 89
all 3724
imp 3725 89
* 1605 1
= 3727 117
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 1647 3732
imp 3726 3733
imp 3734 89
imp 3722 3735
imp 3736 89
imp 3737 89
imp 1604 3738
imp 3739 89
imp 3740 89
imp 3686 3741
imp 3742 89
imp 3685 1405
imp 988 3703
all 3745
all 3746
imp 3747 1023
imp 3748 89
imp 3749 89
imp 252 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 1682
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
= 3727 5
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 1647 3768
imp 3726 3769
imp 3770 89
imp 3763 3771
imp 3772 89
imp 3773 89
imp 1666 3774
imp 3775 89
imp 3776 89
imp 3744 3777
imp 3778 89
imp 3779 1704
imp 3743 3780
all 3781
all 3782
all 3783
all 3784
spec 1711 272 1960
spec 3785 132 3786
spec 3680 117 3787
spec 3615 5 3788
spec 3541 17 3789
spec 3480 1 3790
mp 3407 3791 1960
mp 3386 3792 1960
mp 3389 1960 3793
intro 3794
gen 3795
mp 3388 1960 3796
intro 3797
dne 3798
mp 37 1960 3799
intro 3800
gen 3801
mp 1730 1960 3802
intro 3803
dne 3804
intro 3805
intro 3806
gen 3807
gen 3808
gen 3809
gen 3810
mp 1753 3373 3811
intro 3812
imp 1601 89
= 25 132
imp 3815 89
all 3816
imp 3817 89
= 8 272
imp 3819 89
all 3820
imp 3821 89
= 132 1
imp 3822 3823
imp 3224 3824
spec 219 117 1960
spec 3825 5 3826
imp 1635 2489
all 3828
imp 3829 1319
imp 1319 3829
imp 3831 89
imp 3830 3832
imp 1680 1681
all 3834
imp 1902 2201
all 3836
imp 3423 1858
all 3838
= 1334 117
imp 3840 89
all 3841
imp 3842 89
imp 3839 3843
imp 3843 3839
imp 3845 89
imp 3844 3846
imp 3847 89
imp 1917 3848
imp 3837 3849
imp 2212 3850
imp 1911 3851
imp 2121 2670
all 3853
imp 3496 2186
all 3855
= 1597 17
imp 3857 89
all 3858
imp 3859 89
imp 3856 3860
imp 3860 3856
imp 3862 89
imp 3861 3863
imp 3864 89
imp 2218 3865
imp 3854 3866
imp 2677 3867
imp 2211 3868
all 3869
imp 2171 1270
all 3871
imp 3570 574
all 3873
= 1866 17
imp 3875 89
all 3876
imp 3877 89
imp 3874 3878
imp 3878 3874
imp 3880 89
imp 3879 3881
imp 3882 89
imp 2332 3883
imp 3872 3884
imp 1224 3885
imp 2326 3886
all 3887
all 3888
imp 2415 1270
all 3890
imp 3632 574
all 3892
imp 3893 1319
imp 1319 3893
imp 3895 89
imp 3894 3896
imp 3897 89
imp 2430 3898
imp 3891 3899
imp 1224 3900
imp 2424 3901
all 3902
all 3903
all 3904
spec 1332 272 1960
spec 3905 117 3906
spec 3889 132 3907
spec 3870 5 3908
spec 3852 1 3909
imp 2356 89
= 7 596
imp 3912 89
all 3913
imp 3914 89
imp 3911 3915
spec 636 272 1960
spec 3916 51 3917
mp 3814 3918 1960
mp 1646 3910 3919
mp 1647 3920 1960
imp 1902 2202
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 3469
imp 3927 89
imp 3928 89
imp 3274 3929
imp 3930 89
imp 3931 89
imp 1871 3932
imp 3933 89
imp 3934 3837
imp 3537 3854
all 3936
imp 2343 3872
all 3938
all 3939
spec 1439 272 1960
spec 3940 132 3941
spec 3937 5 3942
spec 3935 1 3943
mp 1703 3944 1960
mp 3835 3921 3945
imp 3934 3468
imp 3537 3528
all 3948
imp 2343 2334
all 3950
all 3951
spec 1444 272 1960
spec 3952 132 3953
spec 3949 5 3954
spec 3947 1 3955
mp 1703 3956 1960
mp 1646 3957 3919
mp 1647 3958 1960
mp 1692 3946 3959
mp 3830 1960 1960
intro 3961
intro 3962
mp 3833 3960 3963
intro 3964
dne 3965
imp 3423 2202
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 3469
imp 3972 89
imp 3973 89
imp 3409 3974
imp 3975 89
imp 3976 89
imp 3408 3977
imp 3978 89
imp 3979 3839
imp 2121 2186
all 3981
imp 3537 3982
all 3983
imp 2171 574
all 3985
imp 2343 3986
all 3987
all 3988
spec 1565 272 1960
spec 3989 132 3990
spec 3984 117 3991
spec 3980 17 3992
mp 1664 3993 1960
mp 3829 3966 3994
mp 1319 3827 3995
imp 1680 2489
all 3997
imp 3998 3818
imp 3818 3998
imp 4000 89
imp 3999 4001
imp 1635 1636
all 4003
imp 3423 2201
all 4005
imp 1902 1858
all 4007
= 118 272
imp 4009 89
all 4010
imp 4011 89
imp 4008 4012
imp 4012 4008
imp 4014 89
imp 4013 4015
imp 4016 89
imp 1917 4017
imp 4006 4018
imp 2212 4019
imp 1911 4020
imp 2607 2186
all 4022
imp 4023 1319
imp 1319 4023
imp 4025 89
imp 4024 4026
imp 4027 89
imp 2218 4028
imp 3854 4029
imp 2677 4030
imp 2211 4031
all 4032
imp 1972 2143
all 4034
all 4035
imp 4036 2256
imp 4037 89
imp 4038 89
imp 252 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 574
all 4048
imp 4049 1964
imp 1964 4049
imp 4051 89
imp 4050 4052
imp 4053 89
imp 2332 4054
imp 3872 4055
imp 1224 4056
imp 2326 4057
all 4058
all 4059
spec 3905 5 3906
spec 4060 132 4061
spec 4033 117 4062
spec 4021 17 4063
mp 1646 4064 3919
mp 1647 4065 1960
imp 3979 4006
spec 3937 117 3942
spec 4067 17 4068
mp 1664 4069 1960
mp 4004 4066 4070
imp 3979 3468
spec 3949 117 3954
spec 4072 17 4073
mp 1664 4074 1960
mp 1646 4075 3919
mp 1647 4076 1960
mp 1653 4071 4077
mp 3999 1960 1960
intro 4079
intro 4080
mp 4002 4078 4081
intro 4082
dne 4083
imp 3934 4008
spec 3984 5 3991
spec 4085 1 4086
mp 1703 4087 1960
mp 3998 4084 4088
mp 3818 3996 4089
mp 1704 1960 4090
intro 4091
imp 1680 1570
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 1576 1692
imp 1646 4098
imp 4099 89
imp 4097 4100
imp 4101 89
imp 4102 89
imp 1568 4103
imp 4104 89
imp 4105 89
imp 1665 4106
imp 4107 89
imp 1567 1223
imp 1902 1570
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 1576 1917
imp 1911 4115
imp 4116 89
imp 4114 4117
imp 4118 89
imp 4119 89
imp 4109 4120
imp 4121 89
imp 4122 89
imp 1871 4123
imp 4124 89
imp 4125 1223
imp 2121 1570
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 1576 2218
imp 2211 4132
imp 4133 89
imp 4131 4134
imp 4135 89
imp 4136 89
imp 1568 4137
imp 4138 89
imp 4139 89
imp 2198 4140
imp 4141 89
imp 4142 1405
all 4143
spec 1590 272 1960
spec 4144 5 4145
spec 4126 1 4146
imp 196 1223
= 1369 5
imp 4149 89
imp 1902 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 197 3020
imp 1911 4156
imp 4157 89
imp 4155 4158
imp 4159 89
imp 4160 89
imp 4148 4161
imp 4162 89
imp 4163 89
imp 1871 4164
imp 4165 89
subst 4166 132 0 1960 1960
mp 4108 4147 4167
refl 5
law 4169
subst 1514 5 0 4168 4170
imp 1567 1340
= 1035 0
imp 4173 89
imp 1635 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 1576 1653
imp 1646 4180
imp 4181 89
imp 4179 4182
imp 4183 89
imp 4184 89
imp 4172 4185
imp 4186 89
imp 4187 89
imp 1602 4188
imp 4189 89
imp 1567 1603
imp 3423 1570
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 4117
imp 4197 89
imp 4198 89
imp 4191 4199
imp 4200 89
imp 4201 89
imp 3408 4202
imp 4203 89
imp 4204 1603
spec 4144 117 4145
spec 4205 17 4206
imp 196 1603
= 3497 5
imp 4209 89
imp 3423 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
= 1912 132
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 197 4220
imp 1911 4221
imp 4222 89
imp 4215 4223
imp 4224 89
imp 4225 89
imp 4208 4226
imp 4227 89
imp 4228 89
imp 3408 4229
imp 4230 89
subst 4231 132 0 1960 1960
mp 4190 4207 4232
subst 3823 0 5 4171 4233
mp 1704 1960 4234
intro 4235
mp 1647 4092 4236
intro 4237
dne 4238
mp 1704 1960 4239
intro 4240
imp 3934 1871
imp 3537 2198
all 4243
imp 2343 2317
all 4245
all 4246
spec 1595 272 1960
spec 4247 132 4248
spec 4244 5 4249
spec 4242 1 4250
mp 1703 4251 1960
mp 1601 4252 1960
subst 1514 5 0 4253 4170
imp 3979 3408
spec 4244 117 4249
spec 4255 17 4256
mp 1664 4257 1960
mp 1601 4258 1960
subst 3823 0 5 4254 4259
mp 1704 1960 4260
intro 4261
mp 3814 4241 4262
intro 4263
dne 4264
intro 4265
intro 4266
gen 4267
gen 4268
gen 4269
gen 4270
gen 4271
gen 4272
mp 1712 3813 4273
intro 4274
mp 1404 1960 1960
intro 4276
mp 1425 1960 1960
intro 4278
intro 4279
mp 1427 1960 4280
intro 4281
dne 4282
mp 1425 4277 4283
intro 4284
mp 1413 1960 1960
intro 4286
intro 4287
mp 1427 1960 4288
intro 4289
dne 4290
mp 1413 4285 4291
intro 4292
mp 1428 1960 1960
intro 4294
intro 4295
mp 1430 1960 4296
intro 4297
dne 4298
mp 1428 4293 4299
intro 4300
mp 1407 1960 1960
intro 4302
intro 4303
mp 1430 1960 4304
intro 4305
dne 4306
mp 1407 4301 4307
intro 4308
mp 1431 1960 1960
intro 4310
intro 4311
mp 1433 1960 4312
intro 4313
dne 4314
mp 1431 4309 4315
intro 4316
mp 1406 1960 1960
intro 4318
intro 4319
mp 1433 1960 4320
intro 4321
dne 4322
mp 1406 4317 4323
intro 4324
mp 1434 4325 1960
intro 4326
intro 4327
gen 4328
gen 4329
gen 4330
gen 4331
mp 1596 4275 4332
intro 4333
refl 0
law 4335
mp 1567 1960 4336
intro 4337
mp 1578 1960 1960
intro 4339
intro 4340
mp 1580 1960 4341
intro 4342
dne 4343
mp 1578 4338 4344
intro 4345
mp 1575 1960 1960
intro 4347
intro 4348
mp 1580 1960 4349
intro 4350
dne 4351
mp 1575 4346 4352
intro 4353
mp 1581 1960 1960
intro 4355
intro 4356
mp 1583 1960 4357
intro 4358
dne 4359
mp 1581 4354 4360
intro 4361
mp 1568 1960 1960
intro 4363
intro 4364
mp 1583 1960 4365
intro 4366
dne 4367
mp 1568 4362 4368
intro 4369
mp 1584 1960 1960
intro 4371
intro 4372
mp 1586 1960 4373
intro 4374
dne 4375
mp 1584 4370 4376
intro 4377
mp 1525 1960 1960
intro 4379
intro 4380
mp 1586 1960 4381
intro 4382
dne 4383
mp 1525 4378 4384
intro 4385
mp 1587 4386 1960
intro 4387
gen 4388
gen 4389
gen 4390
mp 1591 4334 4391
intro 4392
spec 572 5 1960
imp 1368 1370
imp 1664 4395
imp 3423 2962
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 2212 3020
imp 1911 4402
imp 4403 89
imp 4401 4404
imp 4405 89
imp 4406 89
imp 3409 4407
imp 4408 89
imp 4409 89
imp 3408 4410
imp 4411 89
imp 1635 1681
imp 4412 4413
all 4414
imp 3050 2984
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 2677 3060
imp 2211 4421
imp 4422 89
imp 4420 4423
imp 4424 89
imp 4425 89
imp 2658 4426
imp 4427 89
imp 4428 89
imp 3036 4429
imp 4430 89
imp 3085 2201
imp 4431 4432
all 4433
all 4434
imp 2669 1371
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
= 2327 17
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 1377 4445
imp 2326 4446
imp 4447 89
imp 4440 4448
imp 4449 89
imp 4450 89
imp 1341 4451
imp 4452 89
imp 4453 89
imp 2656 4454
imp 4455 89
imp 2121 1270
imp 4456 4457
all 4458
all 4459
all 4460
spec 1399 132 1960
spec 4461 117 4462
spec 4435 17 4463
spec 4415 5 4464
spec 4396 1 4465
mp 1393 4466 1960
mp 1201 4467 1960
mp 1270 4394 4468
intro 4469
intro 4470
gen 4471
intro 4472
gen 4473
gen 4474
gen 4475
gen 4476
mp 1566 4393 4477
intro 4478
= 237 5
imp 4480 89
all 4481
imp 4482 89
imp 1513 2870
imp 361 4484
all 4485
imp 4486 89
imp 4483 4487
imp 4488 89
imp 4489 89
= 25 51
imp 4491 89
all 4492
imp 4493 89
imp 4494 1567
imp 1223 1567
imp 2884 1408
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 1205 89
imp 1224 4502
imp 1512 4503
imp 4504 89
imp 4501 4505
imp 4506 89
imp 4507 89
imp 4496 4508
imp 4509 89
imp 4510 89
imp 4495 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4489 4516
imp 4490 1567
imp 4518 89
imp 4517 4519
imp 4520 89
spec 1555 0 1960
mp 4489 1960 1960
intro 4523
dne 4524
intro 4525
mp 4517 1960 4526
intro 4336
mp 4518 4527 4528
intro 4529
mp 4521 4522 4530
intro 4531
mp 1557 1960 4532
intro 4533
imp 1548 89
all 4535
spec 1469 1 1960
spec 1468 5 4537
imp 1201 1682
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 1806
imp 4544 89
imp 4545 89
imp 1666 4546
imp 4547 89
imp 4548 89
imp 1406 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 1760 4554
imp 1819 196
imp 4556 89
imp 4555 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
spec 4560 1 1960
intro 1960
mp 1549 1960 4564
mp 1520 1960 1960
intro 4566
dne 4567
intro 4568
mp 1551 4565 4569
intro 4570
mp 1554 4563 4571
intro 4572
mp 4562 1960 4573
intro 4574
gen 4575
mp 4536 4538 4576
intro 4577
dne 4578
mp 1557 1960 4579
intro 4580
mp 4490 4534 4581
intro 4582
dne 4583
gen 4584
gen 4585
mp 1559 4479 4586
intro 4587
imp 1496 89
all 4589
imp 4590 89
spec 1469 5 1960
spec 4591 1 4592
imp 1747 89
all 4594
imp 4595 89
imp 1703 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
spec 4600 5 1960
spec 1729 1 1960
mp 1434 4604 1960
intro 4605
mp 1731 4603 4606
intro 4607
mp 4602 1960 4608
intro 4609
gen 4610
mp 1464 1960 4611
intro 4612
dne 4613
mp 4596 1960 4614
intro 4615
gen 4616
mp 1467 4593 4617
intro 4618
dne 4619
gen 4620
gen 4621
mp 1470 4588 4622
intro 4623
imp 3239 1527
all 4625
imp 2269 3843
imp 3843 2269
imp 4628 89
imp 4627 4629
imp 4630 89
imp 1692 4631
imp 4626 4632
imp 1377 4633
imp 1646 4634
imp 3085 1681
all 4636
imp 2298 2489
all 4638
imp 4639 3860
imp 3860 4639
imp 4641 89
imp 4640 4642
imp 4643 89
imp 1917 4644
imp 4637 4645
imp 1647 4646
imp 1911 4647
all 4648
all 4457
imp 2079 3559
imp 4651 89
imp 4652 89
imp 252 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 574
all 4662
imp 4663 3878
imp 3878 4663
imp 4665 89
imp 4664 4666
imp 4667 89
imp 2218 4668
imp 4650 4669
imp 1224 4670
imp 2211 4671
all 4672
all 4673
imp 1282 2143
all 4675
all 4676
imp 4677 1302
imp 4678 89
imp 4679 89
imp 252 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 574
all 4689
imp 4690 1319
imp 1319 4690
imp 4692 89
imp 4691 4693
imp 4694 89
imp 2332 4695
imp 3872 4696
imp 1224 4697
imp 2326 4698
all 4699
all 4700
all 4701
spec 1332 132 1960
spec 4702 117 4703
spec 4674 17 4704
spec 4649 5 4705
spec 4635 1 4706
mp 1238 4707 1960
mp 1224 4708 1960
imp 3252 4626
imp 3268 4637
all 4711
imp 2121 1408
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 1224 2218
imp 2211 4718
imp 4719 89
imp 4717 4720
imp 4721 89
imp 4722 89
imp 1407 4723
imp 4724 89
imp 4725 89
imp 2198 4726
imp 4727 89
imp 4728 4650
all 4729
all 4730
spec 1439 132 1960
spec 4731 17 4732
spec 4712 5 4733
spec 4710 1 4734
mp 1493 4735 1960
mp 1272 4709 4736
imp 3252 2503
imp 3268 1919
all 4739
imp 4728 4719
all 4741
all 4742
spec 1444 132 1960
spec 4743 17 4744
spec 4740 5 4745
spec 4738 1 4746
mp 1493 4747 1960
mp 1238 4748 1960
mp 1224 4749 1960
mp 1278 4737 4750
mp 1320 1960 1960
intro 4752
intro 4753
mp 1323 4751 4754
intro 4755
dne 4756
mp 1315 4757 1960
mp 1319 1960 4758
intro 4759
gen 4760
mp 1495 1960 4761
intro 4762
dne 4763
intro 4764
gen 4765
intro 4766
mp 1499 1960 4767
imp 3152 89
all 4769
imp 4770 89
spec 1469 17 1960
spec 4771 1 4772
imp 1798 493
all 4774
mp 1321 1960 1960
intro 4776
intro 4777
mp 1323 4751 4778
intro 4779
dne 4780
imp 3271 3224
spec 4782 5 1960
spec 3253 1 1960
mp 1493 4784 1960
intro 4785
mp 3255 4783 4786
mp 1319 4781 4787
mp 1315 1960 4788
intro 4789
gen 4790
mp 1495 1960 4791
intro 4792
dne 4793
mp 4775 1960 4794
intro 4795
gen 4796
mp 4590 4773 4797
intro 4798
dne 4799
intro 4800
mp 1500 4768 4801
intro 4802
intro 4803
intro 4804
gen 4805
gen 4806
gen 4807
mp 1508 4624 4808
intro 4809
imp 456 4591
all 4811
all 4812
= 7 6
imp 4814 89
all 4815
imp 4816 89
= 7 173
imp 4818 89
all 4819
imp 4820 89
imp 4821 4591
imp 456 4771
all 4823
spec 4824 198 1960
spec 4822 1 4825
spec 97 198 1960
mp 4817 4826 4827
gen 4828
intro 4829
all 4822
imp 4812 4831
all 4832
= 7 0
imp 4834 89
all 4835
imp 4836 89
imp 4837 1468
all 4838
ind 4812
spec 186 1 1960
imp 102 191
imp 256 4842
= 742 17
imp 4844 89
all 4845
imp 4846 89
= 742 5
imp 4848 89
all 4849
imp 4850 89
imp 113 4851
imp 4847 4852
all 4853
spec 130 198 1960
spec 4854 0 4855
spec 4843 1 4856
mp 4837 4857 1960
spec 102 1 1960
mp 102 4858 4859
mp 185 4841 4860
intro 4861
dne 4862
intro 4863
gen 4864
mp 4839 4840 4865
imp 1524 89
imp 1404 1567
imp 1405 1567
imp 256 1092
all 4870
all 4871
imp 4872 945
imp 4873 89
imp 4874 89
imp 252 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
= 64 17
imp 4884 89
imp 4883 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 1405 89
imp 4891 1423
imp 1417 4892
imp 4893 89
imp 4890 4894
imp 4895 89
imp 4896 89
imp 4869 4897
imp 4898 89
imp 4899 89
imp 4868 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
spec 4589 0 1960
imp 1524 1567
imp 196 1567
= 64 5
imp 4909 89
imp 2898 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 197 1534
imp 1474 4916
imp 4917 89
imp 4915 4918
imp 4919 89
imp 4920 89
imp 4908 4921
imp 4922 89
imp 4923 89
imp 4907 4924
imp 4925 89
spec 4903 1 1960
mp 4907 1960 4528
mp 4908 1960 4528
imp 2873 296
imp 4930 89
imp 4931 89
imp 252 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 56 89
imp 4940 4941
imp 4942 89
spec 4913 51 1960
spec 307 17 1960
mp 4940 1960 4945
spec 56 1 1960
mp 56 4946 4947
intro 4948
mp 4943 4944 4949
intro 4950
mp 4915 1960 4951
intro 4564
mp 4917 4952 4953
intro 4954
mp 4920 4929 4955
intro 4956
mp 4923 4928 4957
intro 4958
mp 4926 4927 4959
intro 4960
mp 4905 4906 4961
intro 4962
mp 4591 1960 4963
intro 4964
imp 2515 89
all 4966
imp 4967 89
imp 3183 89
all 4969
imp 4970 89
imp 500 4971
spec 4972 1 1960
+ 239 1
= 4974 17
imp 4975 89
all 4976
imp 4977 89
= 7 239
imp 4979 89
all 4980
imp 4981 89
* 51 17
s 4983
= 174 4984
imp 4985 89
all 4986
imp 4987 89
+ 4984 1
= 4989 5
imp 4990 89
all 4991
imp 4992 89
imp 4993 191
imp 4988 4994
s 55
spec 4854 4996 4855
spec 4995 5 4997
= 198 4996
= 6 1
imp 5000 191
spec 115 198 1960
spec 5001 4996 5002
= 1 239
= 239 1
+ 1 51
spec 15 1 1960
spec 14 51 5007
+ 5 51
= 1 5009
= 5009 1
+ 1 0
s 5012
+ 5 0
s 5014
= 5015 198
add0 1
law 5017
refl 5013
law 5019
subst 5016 5012 1 5018 5020
addS 1 0
law 5022
subst 5011 5013 198 5021 5023
refl 5006
law 5025
subst 5010 5006 198 5024 5026
= 239 198
refl 4996
law 5029
subst 5028 55 1 4947 5030
subst 5005 198 5006 5027 5031
subst 5005 5006 309 5008 5032
subst 5004 4996 309 5033 5030
subst 5000 5006 309 5008 5027
subst 5000 309 4996 5034 5035
mp 4999 5003 5036
mp 4982 4998 5037
* 132 5
+ 5039 1
= 5040 17
imp 5041 89
all 5042
imp 5043 89
= 4974 5039
imp 5045 89
all 5046
imp 5047 89
* 272 17
= 4989 5049
imp 5050 89
all 5051
imp 5052 89
+ 5049 1
= 5054 5
imp 5055 89
all 5056
imp 5057 89
imp 5058 4993
imp 5053 5059
* 51 117
s 5061
+ 5062 1
= 5063 17
imp 5064 89
all 5065
imp 5066 89
= 5063 5
imp 5068 89
all 5069
imp 5070 89
imp 113 5071
imp 5067 5072
all 5073
spec 130 4996 1960
spec 5074 331 5075
spec 5060 5 5076
* 272 5
= 4989 5078
imp 5079 89
all 5080
imp 5081 89
imp 113 5082
imp 318 5083
imp 1238 5084
* 589 5
= 4989 5086
imp 5087 89
all 5088
imp 5089 89
imp 113 5090
imp 318 5091
imp 1646 5092
all 5093
= 4989 153
imp 5095 89
all 5096
imp 5097 89
imp 113 5098
imp 318 5099
imp 1474 5100
all 5101
all 5102
spec 1461 51 1960
spec 5103 117 5104
spec 5094 1 5105
spec 5085 1 5106
imp 1404 89
imp 3224 89
= 7 272
imp 5110 89
all 5111
imp 5112 89
imp 5109 5113
spec 636 117 1960
spec 5114 51 5115
mp 5108 5116 1960
mp 1417 5107 5117
= 0 1
imp 5119 89
imp 5120 322
imp 102 5121
spec 215 0 1960
spec 5122 1 5123
mp 102 5124 4859
= 17 1
= 1418 0
subst 2870 1 0 1960 2942
mul0 117
law 5129
subst 5127 0 1 5128 5130
= 1 5039
refl 331
law 5133
subst 5132 331 5 1960 5134
subst 5126 331 0 5131 5135
mp 1405 1960 5136
intro 5137
subst 196 0 1 1960 4336
mp 196 5138 5139
intro 5140
mp 5120 5125 5141
mp 322 5118 5142
spec 97 1 1960
mp 97 5143 5144
mp 5048 5077 5145
= 5039 1
imp 5147 5058
spec 115 331 1960
spec 5148 5 5149
mp 1214 5150 1960
mp 5044 5146 5151
mp 4978 5038 5152
mp 456 4973 5153
imp 3271 89
all 5155
imp 5156 89
imp 2232 89
all 5158
imp 5159 89
imp 2171 2671
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 2680
imp 5166 89
imp 5167 89
imp 3521 5168
imp 5169 89
imp 5170 89
imp 2317 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
= 376 0
imp 2197 5180
imp 2199 5180
= 174 2019
imp 5183 89
all 5184
imp 5185 89
imp 5186 2076
all 5187
all 5188
s 1286
* 5190 5
s 5191
= 742 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 117
= 17 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
imp 5205 89
imp 5189 5206
imp 5207 89
imp 5208 89
imp 252 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 2202
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 2221
imp 5223 89
imp 5224 89
imp 5182 5225
imp 5226 89
imp 5227 89
imp 5181 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
spec 5177 173 1960
= 173 0
imp 1870 5235
imp 1603 5235
= 174 1977
imp 5238 89
all 5239
imp 5240 89
imp 5241 1888
all 5242
all 5243
s 866
* 5245 5
s 5246
= 742 5247
imp 5248 89
all 5249
imp 5250 89
* 1 5247
+ 5252 117
= 17 5253
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
imp 5251 5258
imp 5259 89
imp 5260 89
imp 5244 5261
imp 5262 89
imp 5263 89
imp 252 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 3391
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 1647 3020
imp 1911 5278
imp 5279 89
imp 5277 5280
imp 5281 89
imp 5282 89
imp 5237 5283
imp 5284 89
imp 5285 89
imp 5236 5286
imp 5287 89
spec 5231 5 1960
mp 1870 1960 1960
intro 5290
dne 5291
intro 5292
mp 5236 1960 5293
mp 1603 1960 1960
intro 5295
dne 5296
intro 5297
mp 5237 1960 5298
= 174 1286
imp 5300 89
all 5301
imp 5302 89
imp 5303 1621
all 5304
all 5305
* 117 800
s 5307
+ 5308 1
s 640
* 5310 5
s 5311
= 5309 5312
imp 5313 89
all 5314
imp 5315 89
* 1 5312
+ 5317 5307
= 17 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5316 5323
imp 5324 89
imp 5325 89
imp 5306 5326
imp 5327 89
imp 5328 89
imp 252 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
* 1 589
* 5338 5
= 5339 132
imp 5340 89
imp 5337 5341
imp 5342 89
spec 5275 5338 1960
* 117 1239
s 5345
+ 5346 1
= 5347 5247
imp 5348 89
all 5349
imp 5350 89
+ 5252 5345
= 17 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5351 5357
imp 5358 89
imp 5359 89
imp 5244 5360
imp 5361 89
imp 5362 89
imp 252 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 1902 5371
imp 870 2076
all 5373
all 5374
* 117 1605
s 5376
+ 5377 1
= 5378 879
imp 5379 89
all 5380
imp 5381 89
+ 884 5376
= 17 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5382 5388
imp 5389 89
imp 5390 89
imp 5375 5391
imp 5392 89
imp 5393 89
imp 252 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 2796 5402
all 5403
spec 907 589 1960
spec 5404 17 5405
spec 5372 1 5406
mp 1680 5407 1960
mp 5337 1960 5408
* 835 17
= 5410 1
* 589 64
* 5 17
* 596 5413
= 5414 1
* 589 117
= 5414 1912
refl 5412
law 5418
subst 5417 64 117 1960 5419
subst 5415 5416 132 1960 5420
* 1 914
= 1 5414
* 1 5086
* 596 17
* 5 5425
= 5426 59
* 1 596
= 1912 5428
spec 66 589 1960
spec 5429 5 5430
refl 5424
law 5432
subst 5427 5086 914 5431 5433
* 835 1
* 5 1912
= 5435 5436
spec 86 1 1960
spec 85 589 5438
spec 5437 5 5439
* 1648 5
* 596 5
* 5442 17
= 5443 1369
spec 5429 1 5430
refl 5441
law 5446
subst 5444 1648 5338 5445 5447
= 1 5443
* 5442 1
* 596 59
= 5450 5451
* 767 5
* 5453 1
* 767 59
= 5454 5455
all 5456
spec 86 589 1960
spec 5457 1 5458
spec 5452 5 5459
subst 5449 5441 5412 5460 5447
subst 5415 5441 5339 5448 5461
subst 5415 5339 5424 5440 5462
subst 5415 5424 5422 5434 5463
subst 5423 5412 5422 5464 5419
subst 5411 5424 5422 5434 5440
subst 5411 5422 5412 5465 5466
subst 5411 5412 132 5421 5467
mp 5340 5409 5468
intro 5469
mp 5343 5344 5470
intro 5471
mp 5277 1960 5472
mp 1911 1960 1960
= 272 1
= 1912 0
refl 117
law 5477
subst 1761 117 0 1960 5478
mul0 589
law 5480
subst 5476 0 117 5479 5481
* 596 132
= 1 5483
refl 5416
law 5485
subst 5484 5416 132 1960 5486
subst 5475 5416 0 5482 5487
mp 1603 1960 5488
intro 5489
mp 1377 5474 5490
intro 5491
intro 5492
mp 5279 5473 5493
intro 5494
mp 5282 5299 5495
intro 5496
mp 5285 5294 5497
intro 5498
mp 5288 5289 5499
intro 5500
mp 5233 5234 5501
intro 5502
intro 5503
mp 1270 1960 1960
intro 5505
intro 5506
mp 3134 1960 5507
intro 5508
dne 5509
mp 1270 5504 5510
intro 5511
mp 1680 1960 1960
intro 5513
intro 5514
mp 3134 1960 5515
intro 5516
dne 5517
mp 1680 5512 5518
intro 5519
mp 3135 5520 1960
mp 5179 1960 5521
intro 5522
gen 5523
mp 3137 1960 5524
intro 5525
dne 5526
intro 5527
mp 3140 1960 1960
intro 5529
intro 5530
mp 3142 1960 5531
intro 5532
dne 5533
mp 3140 5528 5534
intro 5535
mp 3138 1960 1960
intro 5537
intro 5538
mp 3142 1960 5539
intro 5540
dne 5541
mp 3138 5536 5542
intro 5543
mp 3143 1960 1960
intro 5545
intro 5546
mp 3145 1960 5547
intro 5548
dne 5549
mp 3143 5544 5550
intro 5551
mp 3145 1960 4304
intro 5553
dne 5554
mp 1407 5552 5555
intro 5556
mp 3146 1960 1960
intro 5558
intro 5559
mp 3148 1960 5560
intro 5561
dne 5562
mp 3146 5557 5563
intro 5564
mp 1665 1960 1960
intro 5566
intro 5567
mp 3148 1960 5568
intro 5569
dne 5570
mp 1665 5565 5571
intro 5572
mp 3149 5573 1960
mp 5160 1960 5574
intro 5575
gen 5576
mp 3151 1960 5577
intro 5578
dne 5579
mp 5157 1960 5580
intro 5581
gen 5582
mp 4770 5154 5583
intro 5584
dne 5585
mp 4968 1960 5586
intro 5587
gen 5588
mp 1216 1960 5589
intro 5590
dne 5591
mp 4591 1960 5592
intro 5593
mp 1534 4965 5594
intro 5595
dne 5596
mp 4591 1960 5597
intro 5598
mp 196 1960 1960
intro 5600
dne 5601
intro 5602
intro 5603
mp 4917 4952 5604
intro 5605
mp 4920 4929 5606
intro 5607
mp 4923 4928 5608
intro 5609
mp 4926 4927 5610
intro 5611
mp 4905 4906 5612
intro 5613
mp 4591 1960 5614
intro 5615
mp 197 5599 5616
intro 5617
dne 5618
mp 4591 1960 5619
intro 5620
= 237 51
imp 5622 89
all 5623
imp 5624 89
spec 186 51 1960
imp 712 4483
imp 1417 5627
imp 113 4483
imp 1512 5629
all 5630
spec 130 236 1960
spec 5631 17 5632
spec 5628 51 5633
mp 1474 5634 1960
mp 1524 5635 1960
mp 5625 5626 5636
intro 5637
dne 5638
intro 5639
intro 5640
mp 4917 4952 5641
intro 5642
mp 4920 4929 5643
intro 5644
mp 4923 4928 5645
intro 5646
mp 4926 4927 5647
intro 5648
mp 4905 4906 5649
intro 5650
mp 4591 1960 5651
intro 5652
mp 4867 5621 5653
intro 5654
dne 5655
intro 5656
= 7 132
imp 5658 89
all 5659
imp 5660 89
imp 5661 4971
spec 5662 1 1960
imp 126 191
imp 817 5664
spec 4854 5 4855
spec 5665 17 5666
mp 456 5667 1960
= 742 6
imp 5669 89
all 5670
imp 5671 89
imp 5672 126
spec 345 5 1960
spec 5673 17 5674
mp 663 5675 1960
mp 452 5668 5676
mp 500 5663 5677
intro 5678
gen 5679
mp 4824 5657 5680
intro 5681
gen 5682
intro 5683
gen 5684
mp 4833 4866 5685
mp 4813 4830 5686
gen 5687
mp 1470 4810 5688
intro 5689
* 638 17
+ 5691 1
= 5692 153
imp 5693 89
all 5694
imp 5695 89
= 1451 5691
imp 5697 89
all 5698
imp 5699 89
* 640 117
= 1117 5701
imp 5702 89
all 5703
imp 5704 89
+ 5701 1
= 5706 5
imp 5707 89
all 5708
imp 5709 89
= 1117 5
imp 5711 89
all 5712
imp 5713 89
imp 5710 5714
imp 5705 5715
* 589 132
s 5717
+ 5718 1
= 5719 17
imp 5720 89
all 5721
imp 5722 89
= 5719 5
imp 5724 89
all 5725
imp 5726 89
imp 113 5727
imp 5723 5728
all 5729
s 153
spec 130 5731 1960
spec 5730 2905 5732
spec 5716 70 5733
+ 151 51
+ 5735 1
= 5736 5691
imp 5737 89
all 5738
imp 5739 89
= 1451 5735
imp 5741 89
all 5742
imp 5743 89
+ 1115 51
= 1117 5745
imp 5746 89
all 5747
imp 5748 89
+ 5745 1
= 5750 5
imp 5751 89
all 5752
imp 5753 89
imp 5754 5714
imp 5749 5755
+ 153 51
spec 5730 5757 5732
spec 5756 2905 5758
= 5731 5757
= 1450 1
imp 5761 5714
spec 115 5731 1960
spec 5762 5757 5763
* 5 117
+ 51 5765
= 1 5735
= 5735 1
+ 5765 51
* 17 132
+ 5770 1
+ 1 5770
= 5771 5772
spec 15 5765 1960
spec 5773 51 5774
= 5735 5006
= 1418 3497
spec 66 117 1960
spec 5777 5 5778
refl 5757
law 5780
subst 5776 153 5765 5779 5781
subst 5768 5769 5766 5775 5782
subst 5767 5757 5766 5783 5781
s 5765
+ 5770 51
= 1 5786
= 5786 1
+ 5765 0
s 5789
+ 5770 0
s 5791
= 5792 198
add0 5765
law 5794
refl 5790
law 5796
subst 5793 5789 5765 5795 5797
addS 5765 0
law 5799
subst 5788 5790 5785 5798 5800
refl 5769
law 5802
subst 5787 5769 5785 5801 5803
= 1450 198
refl 5731
law 5806
subst 5805 153 5765 5779 5807
subst 5761 5785 5769 5804 5808
subst 5761 5769 5766 5775 5809
subst 5761 5766 5757 5784 5810
mp 5760 5764 5811
mp 5744 5759 5812
+ 151 17
+ 5814 1
= 5815 5691
imp 5816 89
all 5817
imp 5818 89
= 5736 5814
imp 5820 89
all 5821
imp 5822 89
+ 1115 117
= 5750 5824
imp 5825 89
all 5826
imp 5827 89
+ 5824 1
= 5829 5
imp 5830 89
all 5831
imp 5832 89
imp 5833 5754
imp 5828 5834
+ 5717 51
+ 5836 1
= 5837 17
imp 5838 89
all 5839
imp 5840 89
= 5837 5
imp 5842 89
all 5843
imp 5844 89
imp 113 5845
imp 5841 5846
all 5847
+ 153 5
spec 130 5757 1960
spec 5848 5849 5850
spec 5835 2905 5851
= 152 151
imp 5853 89
all 5854
imp 5855 89
+ 1115 1
= 5857 1115
imp 5858 89
all 5859
imp 5860 89
+ 1115 5
= 5750 5862
imp 5863 89
all 5864
imp 5865 89
imp 322 5866
imp 5861 5867
+ 5717 1
= 5869 5717
imp 5870 89
all 5871
imp 5872 89
+ 5717 17
+ 5874 1
+ 5717 5
= 5875 5876
imp 5877 89
all 5878
imp 5879 89
imp 113 5880
imp 5873 5881
all 5882
* 596 272
+ 5884 1
= 5885 117
imp 5886 89
all 5887
imp 5888 89
+ 5884 17
+ 5890 1
= 5891 140
imp 5892 89
all 5893
imp 5894 89
imp 113 5895
imp 5889 5896
all 5897
all 5898
spec 149 153 1960
spec 5899 153 5900
spec 5883 51 5901
spec 5868 5 5902
spec 97 153 1960
mp 5856 5903 5904
mp 318 5905 1960
mp 5823 5852 5906
= 5849 2905
= 5814 1
imp 5909 5833
spec 115 5849 1960
spec 5910 2905 5911
+ 5 5765
= 1 5691
= 5691 1
+ 51 117
* 5916 5
+ 51 132
* 5918 17
= 5919 1
+ 238 153
+ 4983 151
= 5922 1
+ 5 153
+ 17 151
= 5925 25
refl 5924
law 5927
subst 5926 153 5765 5779 5928
+ 1 151
= 5922 5930
spec 56 5 1960
refl 5921
law 5933
subst 5931 238 5 5932 5934
subst 5923 5924 5913 5929 5935
* 5918 1
+ 55 1418
= 5937 5938
+ 51 5
* 5940 1
+ 55 59
= 5941 5942
all 5943
spec 80 51 1960
spec 5944 117 5945
spec 5939 5 5946
subst 5920 5921 5913 5936 5947
= 5691 1369
= 638 1
+ 117 51
+ 1 132
= 133 5952
spec 15 117 1960
spec 5953 51 5954
+ 132 51
= 1 5956
= 5956 1
+ 117 0
s 5959
+ 132 0
s 5961
= 5962 198
add0 117
law 5964
refl 5960
law 5966
subst 5963 5959 117 5965 5967
addS 117 0
law 5969
subst 5958 5960 376 5968 5970
refl 5951
law 5972
subst 5957 5951 376 5971 5973
subst 5950 5951 5916 5955 5974
refl 2905
law 5976
subst 5949 376 5916 5975 5977
subst 5915 5917 5913 5948 5978
subst 5914 2905 5913 5979 5977
+ 5765 5
spec 5773 5 5774
= 5814 42
refl 5849
law 5984
subst 5983 153 5765 5779 5985
subst 5909 5981 5913 5982 5986
subst 5909 5913 2905 5980 5987
mp 5908 5912 5988
mp 5819 5907 5989
mp 5740 5813 5990
mp 5700 5734 5991
= 1830 132
imp 5993 89
all 5994
imp 5995 89
= 5706 5039
imp 5997 89
all 5998
imp 5999 89
imp 126 6000
imp 5996 6001
= 1976 272
imp 6003 89
all 6004
imp 6005 89
* 866 17
+ 6007 1
= 6008 5078
imp 6009 89
all 6010
imp 6011 89
imp 113 6012
imp 6006 6013
all 6014
= 2631 117
imp 6016 89
all 6017
imp 6018 89
* 1286 17
+ 6020 1
= 6021 153
imp 6022 89
all 6023
imp 6024 89
imp 113 6025
imp 6019 6026
all 6027
all 6028
spec 162 376 1960
spec 6029 17 6030
spec 6015 5 6031
spec 6002 1 6032
mp 1449 6033 1960
mp 113 6034 1960
mp 5696 5992 6035
intro 6036
intro 6037
intro 6038
gen 6039
gen 6040
gen 6041
gen 6042
mp 1462 5690 6043
intro 6044
mp 1417 1960 1960
mp 1224 6046 1960
intro 6047
mp 1425 6048 4283
intro 6049
mp 1413 6050 4291
intro 6051
mp 1428 6052 4299
intro 6053
mp 1407 6054 4307
intro 6055
mp 1431 6056 4315
intro 6057
mp 1406 6058 4323
intro 6059
mp 1434 6060 1960
intro 6061
intro 6062
intro 6063
gen 6064
gen 6065
gen 6066
gen 6067
mp 1445 6045 6068
intro 6069
intro 4468
gen 6071
intro 6072
gen 6073
gen 6074
gen 6075
gen 6076
mp 1440 6070 6077
intro 6078
= 5413 132
imp 1344 1176
imp 6081 89
imp 6082 89
imp 252 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
= 639 1288
imp 6092 89
all 6093
imp 6094 89
+ 1293 132
= 17 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 6095 6101
imp 6102 89
imp 6103 89
imp 1624 6104
imp 6105 89
imp 6106 89
imp 252 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 1635 109
imp 6115 6116
= 639 1979
imp 6118 89
all 6119
imp 6120 89
+ 1984 132
= 17 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6121 6127
imp 6128 89
imp 6129 89
imp 3412 6130
imp 6131 89
imp 6132 89
imp 252 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 3423 109
imp 6141 6142
all 6143
imp 2110 1059
imp 6145 89
imp 6146 89
imp 252 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 2121 109
imp 6155 6156
all 6157
all 6158
spec 1075 272 1960
spec 6159 117 6160
spec 6144 1 6161
spec 6117 5 6162
mp 1368 6163 1960
mp 6091 6164 1960
subst 1636 1 5 6165 1960
intro 6166
mp 1370 1960 1960
intro 6168
intro 6169
mp 1372 1960 6170
intro 6171
dne 6172
mp 1370 6167 6173
intro 6174
mp 1368 1960 1960
intro 6176
intro 6177
mp 1372 1960 6178
intro 6179
dne 6180
mp 1368 6175 6181
intro 6182
mp 1373 6183 1960
mp 6080 1960 6184
intro 6185
gen 6186
mp 1375 1960 6187
intro 6188
dne 6189
intro 6190
mp 1384 1960 1960
intro 6192
intro 6193
mp 1386 1960 6194
intro 6195
dne 6196
mp 1384 6191 6197
intro 6198
mp 1376 1960 1960
intro 6200
intro 6201
mp 1386 1960 6202
intro 6203
dne 6204
mp 1376 6199 6205
intro 6206
mp 1387 1960 1960
intro 6208
intro 6209
mp 1389 1960 6210
intro 6211
dne 6212
mp 1387 6207 6213
intro 6214
mp 1341 1960 1960
intro 6216
intro 6217
mp 1389 1960 6218
intro 6219
dne 6220
mp 1341 6215 6221
intro 6222
mp 1390 1960 1960
intro 6224
intro 6225
mp 1392 1960 6226
intro 6227
dne 6228
mp 1390 6223 6229
intro 6230
mp 1339 1960 1960
intro 6232
intro 6233
mp 1392 1960 6234
intro 6235
dne 6236
mp 1339 6231 6237
intro 6238
mp 1393 6239 1960
intro 6240
intro 6241
gen 6242
gen 6243
gen 6244
gen 6245
gen 6246
mp 1400 6079 6247
intro 6248
imp 1269 89
all 6250
spec 2573 5 2574
imp 2267 89
all 6253
imp 2710 89
all 6255
imp 6256 89
spec 912 272 1960
spec 6257 132 6258
* 17 596
* 6260 1
= 6261 272
imp 6262 89
all 6263
imp 6264 89
* 17 117
= 6261 6266
imp 6267 89
all 6268
imp 6269 89
* 117 767
* 6271 1
= 6272 153
imp 6273 89
all 6274
imp 6275 89
imp 6276 2217
imp 1224 6277
* 151 1
= 6279 5039
imp 6280 89
all 6281
imp 6282 89
imp 6283 1205
imp 1377 6284
all 6285
spec 1233 5 1960
spec 6286 589 6287
spec 6278 17 6288
subst 1514 5 0 1960 4170
spec 49 17 1960
subst 4173 0 5 6290 6291
= 1 6266
refl 5413
law 6294
subst 6293 5413 132 1960 6295
subst 5475 5413 0 6292 6296
mp 1603 1960 6297
intro 6298
mp 4891 6289 6299
= 6272 5
imp 6301 89
all 6302
imp 6303 89
subst 6304 132 5413 6296 1960
mp 6270 6300 6305
mp 3434 1960 6306
intro 6307
= 6261 5
imp 6309 89
all 6310
imp 6311 89
= 6272 17
imp 6313 89
all 6314
imp 6315 89
imp 1205 6304
imp 6316 6317
* 132 800
* 6319 1
= 6320 17
imp 6321 89
all 6322
imp 6323 89
= 6320 5
imp 6325 89
all 6326
imp 6327 89
imp 1205 6328
imp 6324 6329
all 6330
spec 1221 914 1960
spec 6331 1 6332
spec 6318 132 6333
imp 5241 1621
all 6335
all 6336
s 6319
+ 6338 1
= 6339 5247
imp 6340 89
all 6341
imp 6342 89
+ 5252 6319
= 17 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6343 6349
imp 6350 89
imp 6351 89
imp 6337 6352
imp 6353 89
imp 6354 89
imp 252 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
= 639 589
imp 6364 89
all 6365
imp 6366 89
= 1830 596
imp 6368 89
all 6369
imp 6370 89
imp 5186 1888
all 6372
all 6373
* 272 1239
s 6375
+ 6376 1
= 6377 5192
imp 6378 89
all 6379
imp 6380 89
+ 5197 6375
= 17 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6381 6387
imp 6388 89
imp 6389 89
imp 6374 6390
imp 6391 89
imp 6392 89
imp 252 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 2298 6304
imp 6401 6402
imp 6371 6403
= 1976 767
imp 6405 89
all 6406
imp 6407 89
= 174 2080
imp 6409 89
all 6410
imp 6411 89
imp 6412 2076
all 6413
all 6414
s 1977
* 6416 5
s 6417
= 639 6418
imp 6419 89
all 6420
imp 6421 89
* 1 6418
+ 6423 132
= 17 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6422 6429
imp 6430 89
imp 6431 89
imp 6415 6432
imp 6433 89
imp 6434 89
imp 252 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 4661 1205
imp 6443 6444
imp 6408 6445
all 6446
s 1605
= 174 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 2143
all 6453
all 6454
s 2019
* 6456 5
s 6457
= 639 6458
imp 6459 89
all 6460
imp 6461 89
* 1 6458
+ 6463 132
= 17 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
imp 6471 89
imp 6455 6472
imp 6473 89
imp 6474 89
imp 252 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 2172
imp 6019 6484
all 6485
all 6486
imp 2744 1176
imp 6488 89
imp 6489 89
imp 252 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 2415 1205
imp 6498 6499
imp 137 6500
all 6501
all 6502
all 6503
spec 1212 589 1960
spec 6504 376 6505
spec 6487 272 6506
spec 6447 914 6507
spec 6404 1 6508
= 1597 132
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
spec 3916 117 3917
mp 6514 6515 1960
mp 6367 6509 6516
imp 3228 1176
imp 6518 89
imp 6519 89
imp 252 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
= 5347 5192
imp 6529 89
all 6530
imp 6531 89
+ 5197 5345
= 17 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6532 6538
imp 6539 89
imp 6540 89
imp 6374 6541
imp 6542 89
imp 6543 89
imp 252 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 3461 6552
spec 5404 117 5405
spec 6553 5 6554
mp 6528 6555 1960
mp 6363 6517 6556
mp 2267 6557 1960
mp 6312 6334 6558
spec 4638 1 1960
mp 2267 6560 1960
mp 445 6559 6561
mp 6265 6308 6562
intro 6563
imp 3461 1636
spec 6565 5 1960
mp 6528 6566 1960
mp 6080 6564 6567
mp 89 1960 6568
intro 6569
gen 6570
mp 6254 6259 6571
intro 6572
dne 6573
mp 89 1960 6574
intro 6575
gen 6576
mp 6251 6252 6577
intro 6578
dne 6579
intro 6580
dne 6581
intro 6582
mp 1320 1960 6583
imp 3239 89
all 6585
spec 6257 17 6258
all 2585
spec 1221 5 1960
spec 6588 1 6589
spec 1219 132 6590
imp 1975 6130
imp 6592 89
imp 6593 89
imp 252 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
= 1866 272
imp 6603 89
all 6604
imp 6605 89
= 1830 2021
imp 6607 89
all 6608
imp 6609 89
+ 2026 272
= 17 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6610 6616
imp 6617 89
imp 6618 89
imp 2018 6619
imp 6620 89
imp 6621 89
imp 252 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 3461 1217
imp 6630 6631
imp 6606 6632
= 2051 589
imp 6634 89
all 6635
imp 6636 89
imp 1972 2076
all 6638
all 6639
imp 6640 2256
imp 6641 89
imp 6642 89
imp 252 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 1205
imp 2107 6652
imp 6637 6653
all 6654
= 2312 117
imp 6656 89
all 6657
imp 6658 89
= 174 2060
imp 6660 89
all 6661
imp 6662 89
imp 6663 2143
all 6664
all 6665
* 6448 5
s 6667
= 639 6668
imp 6669 89
all 6670
imp 6671 89
* 1 6668
+ 6673 132
= 17 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6672 6679
imp 6680 89
imp 6681 89
imp 6666 6682
imp 6683 89
imp 6684 89
imp 252 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 2172
imp 6659 6694
all 6695
all 6696
spec 6504 272 6505
spec 6697 117 6698
spec 6655 5 6699
spec 6633 1 6700
mp 6513 6701 1960
mp 6602 6702 1960
mp 3239 6703 1960
mp 1205 6591 6704
spec 443 17 1960
spec 6565 1 1960
mp 3239 6707 1960
mp 1370 6706 6708
intro 6709
mp 445 6705 6710
mp 2958 1960 6711
intro 6712
gen 6713
mp 6586 6587 6714
intro 6715
dne 6716
intro 6717
gen 6718
intro 6719
mp 1321 6584 6720
intro 6721
intro 6722
intro 6723
intro 6724
intro 6725
gen 6726
gen 6727
gen 6728
gen 6729
gen 6730
mp 1333 6249 6731
intro 6732
spec 333 1 1960
= 132 198
imp 6735 89
all 6736
spec 203 117 1960
mp 1377 6738 1960
= 153 17
* 153 198
= 6741 225
* 151 198
* 117 198
= 6743 6744
= 151 117
imp 6745 6746
* 1115 198
= 6748 226
= 1115 5
imp 6749 6750
all 6751
spec 234 153 1960
spec 6752 17 6753
spec 6747 1 6754
= 6279 331
* 151 272
= 6757 1
* 132 117
* 6759 5
* 272 132
* 6761 17
= 6762 1
* 1 272
= 1273 6764
spec 66 132 1960
spec 6765 17 6766
subst 6763 151 5770 6767 1960
* 117 132
* 5 6769
= 1 6762
* 6769 5
* 132 272
* 6773 17
= 6774 1
* 5 132
* 117 6776
* 17 272
* 132 6778
= 6779 1
* 5765 132
* 5770 1
* 17 1418
= 6782 6783
* 153 1
* 117 59
= 6785 6786
all 6787
spec 86 5 1960
spec 6788 117 6789
spec 6784 132 6790
* 153 132
= 6757 6764
refl 6792
law 6794
subst 6793 153 5765 5779 6795
= 1 6757
* 132 70
= 6279 6798
* 5078 1
* 272 59
= 6800 6801
all 6802
spec 86 117 1960
spec 6803 5 6804
spec 6799 132 6805
subst 6797 6792 6777 6806 6795
subst 6780 6792 6781 6796 6807
subst 6780 6781 6770 6791 6808
* 117 5039
* 132 5049
= 6811 1418
spec 6765 5 6766
refl 6810
law 6814
subst 6812 5039 6776 6813 6815
* 6773 1
* 132 1273
= 6817 6818
spec 6803 132 6804
spec 6819 5 6820
subst 6775 6810 6777 6816 6821
subst 6775 6777 6770 6809 6822
= 6762 1369
spec 6765 117 6766
refl 6760
law 6826
subst 6824 6759 6769 6825 6827
subst 6763 6772 6770 6823 6828
subst 6771 6760 6770 6829 6827
subst 6758 6781 6770 6791 6796
subst 6758 6770 6760 6830 6831
subst 6758 6760 5770 6768 6832
subst 6756 132 198 1960 6833
mp 6742 6755 6834
mp 6740 1960 6835
intro 6836
gen 6837
mp 6737 6739 6838
intro 6839
dne 6840
mp 1202 6734 6841
intro 6842
mp 335 1960 6843
intro 6844
gen 6845
mp 1228 1960 6846
intro 6847
dne 6848
intro 6849
intro 6850
gen 6851
gen 6852
gen 6853
mp 1234 6733 6854
intro 6855
= 1273 117
imp 6857 89
all 6858
imp 6859 89
* 132 59
= 6861 17
spec 6858 59 1960
* 272 69
= 6864 1
* 5039 1
* 5049 5
= 6867 1
= 6867 64
refl 6866
law 6870
subst 6869 5039 117 1960 6871
subst 6868 331 17 1960 6872
= 1 6867
* 5049 1
* 272 70
= 6875 6876
* 5086 1
* 589 59
= 6878 6879
all 6880
spec 86 132 1960
spec 6881 5 6882
spec 6877 1 6883
subst 6874 6866 6861 6884 6871
subst 6865 6866 17 6873 6885
mp 6862 6863 6886
intro 6887
mp 6860 1960 6888
intro 6889
gen 6890
mp 334 1960 6891
intro 6892
dne 6893
mp 2583 1960 6894
intro 6895
gen 6896
mp 334 1960 6897
intro 6898
dne 6899
intro 6900
intro 6901
gen 6902
gen 6903
gen 6904
mp 1222 6856 6905
intro 6906
spec 6257 1 6258
= 1418 117
imp 6909 89
all 6910
imp 6911 89
imp 1624 1843
imp 6913 89
imp 6914 89
imp 252 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
s 5416
+ 6924 1
= 6925 1288
imp 6926 89
all 6927
imp 6928 89
+ 1293 5416
= 17 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6929 6935
imp 6936 89
imp 6937 89
imp 1624 6938
imp 6939 89
imp 6940 89
imp 252 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
s 5483
+ 6950 1
= 6951 1979
imp 6952 89
all 6953
imp 6954 89
+ 1984 5483
= 17 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6955 6961
imp 6962 89
imp 6963 89
imp 3412 6964
imp 6965 89
imp 6966 89
imp 252 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 3423 5147
imp 6975 6976
imp 3485 2035
imp 6978 89
imp 6979 89
imp 252 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 3496 109
imp 6988 6989
all 6990
imp 2160 1059
imp 6992 89
imp 6993 89
imp 252 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 2171 109
imp 7002 7003
all 7004
all 7005
spec 1075 589 1960
spec 7006 132 7007
spec 6991 331 7008
spec 6977 17 7009
imp 588 1888
all 7011
all 7012
= 6951 2906
imp 7014 89
all 7015
imp 7016 89
+ 2911 5483
= 17 7018
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 7017 7023
imp 7024 89
imp 7025 89
imp 7013 7026
imp 7027 89
imp 7028 89
imp 252 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
+ 1605 596
= 174 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 1888
all 7043
all 7044
* 596 117
s 7046
+ 7047 1
+ 800 272
s 7049
* 7050 5
s 7051
= 7048 7052
imp 7053 89
all 7054
imp 7055 89
* 1 7052
+ 7057 7046
= 17 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7056 7063
imp 7064 89
imp 7065 89
imp 7045 7066
imp 7067 89
imp 7068 89
imp 252 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 3085 7077
+ 1872 589
= 174 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 2076
all 7084
all 7085
* 767 117
s 7087
+ 7088 1
+ 1239 132
s 7090
* 7091 5
s 7092
= 7089 7093
imp 7094 89
all 7095
imp 7096 89
* 1 7093
+ 7098 7087
= 17 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7097 7104
imp 7105 89
imp 7106 89
imp 7086 7107
imp 7108 89
imp 7109 89
imp 252 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 2796 7118
all 7119
imp 760 2143
all 7121
all 7122
imp 7123 854
imp 7124 89
imp 7125 89
imp 252 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
+ 2060 589
= 174 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 2143
all 7140
all 7141
+ 1605 132
s 7143
* 7144 5
s 7145
= 1117 7146
imp 7147 89
all 7148
imp 7149 89
* 1 7146
+ 7151 1115
= 17 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 7150 7157
imp 7158 89
imp 7159 89
imp 7142 7160
imp 7161 89
imp 7162 89
imp 252 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7134 7171
all 7172
all 7173
imp 2298 7174
imp 760 2401
all 7176
all 7177
imp 7178 854
imp 7179 89
imp 7180 89
imp 252 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 1111 2401
all 7190
all 7191
imp 7192 1135
imp 7193 89
imp 7194 89
imp 252 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7189 7203
all 7204
all 7205
imp 2796 7206
all 7207
spec 1152 589 1960
spec 7208 272 7209
spec 7175 117 7210
mp 2004 7211 1960
spec 7120 5 7212
spec 7078 1 7213
mp 2570 7214 1960
subst 7037 552 132 1960 7215
mp 6949 7010 7216
mp 6923 7217 1960
= 331 331
= 1418 5039
imp 7220 89
spec 7221 1 1960
mp 7219 7222 5134
intro 7223
subst 1277 331 17 7218 7224
mp 6912 1960 7225
intro 7226
gen 7227
mp 2572 6908 7228
intro 7229
dne 7230
mp 335 1960 7231
intro 7232
gen 7233
mp 136 1960 7234
intro 7235
dne 7236
intro 7237
intro 7238
intro 7239
gen 7240
gen 7241
gen 7242
gen 7243
gen 7244
mp 1213 6907 7245
intro 7246
imp 870 1092
all 7248
all 7249
imp 7250 973
imp 7251 89
imp 7252 89
imp 252 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
+ 767 866
= 174 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 1092
all 7267
all 7268
+ 589 638
s 7270
* 7271 5
s 7272
= 1117 7273
imp 7274 89
all 7275
imp 7276 89
* 1 7273
+ 7278 1115
= 17 7279
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 7277 7284
imp 7285 89
imp 7286 89
imp 7269 7287
imp 7288 89
imp 7289 89
imp 252 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7261 7298
all 7299
imp 1148 7300
all 7301
+ 596 0
= 174 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 1004
all 7308
all 7309
s 6759
+ 7311 1
+ 272 0
s 7313
* 7314 5
s 7315
= 7312 7316
imp 7317 89
all 7318
imp 7319 89
* 1 7316
+ 7321 6759
= 17 7322
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
imp 7320 7327
imp 7328 89
imp 7329 89
imp 7310 7330
imp 7331 89
imp 7332 89
imp 252 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 2898 7341
all 7342
ind 1148
+ 767 0
= 174 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 1092
all 7350
all 7351
+ 589 0
s 7353
* 7354 5
s 7355
= 742 7356
imp 7357 89
all 7358
imp 7359 89
* 1 7356
+ 7361 117
= 17 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7360 7367
imp 7368 89
imp 7369 89
imp 7352 7370
imp 7371 89
imp 7372 89
imp 252 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
= 1 69
= 70 17
imp 4883 957
spec 959 117 1960
spec 7384 1 7385
mp 2898 7386 1960
subst 2870 1 51 7387 2942
spec 53 5 1960
subst 7383 51 1 7388 7389
refl 59
law 7391
subst 7382 59 5 7390 7392
imp 588 1092
all 7394
all 7395
= 1830 2906
imp 7397 89
all 7398
imp 7399 89
+ 2911 272
= 17 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7400 7406
imp 7407 89
imp 7408 89
imp 7396 7409
imp 7410 89
imp 7411 89
imp 252 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
+ 17 0
= 1 5959
add0 17
law 7423
refl 7421
law 7425
subst 7422 7421 17 7424 7426
subst 7420 17 7421 7427 1960
subst 7381 5 59 7393 7428
intro 7429
gen 7430
mp 7343 7344 7431
= 5 6764
imp 7433 89
imp 1269 7434
imp 7435 89
imp 7436 89
all 7437
imp 5303 1255
all 7439
all 7440
= 742 5312
imp 7442 89
all 7443
imp 7444 89
+ 5317 117
= 17 7446
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 7445 7451
imp 7452 89
imp 7453 89
imp 7441 7454
imp 7455 89
imp 7456 89
imp 252 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
= 5 5338
imp 7466 89
imp 3239 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7465 7472
imp 870 1621
all 7474
all 7475
imp 7476 973
imp 7477 89
imp 7478 89
imp 252 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
= 5 5428
imp 7488 89
imp 3085 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7487 7494
all 7495
spec 1045 132 1960
spec 7496 5 7497
spec 7473 1 7498
mp 7261 7499 1960
+ 800 1286
= 174 7501
imp 7502 89
all 7503
imp 7504 89
imp 7505 1255
all 7506
all 7507
+ 596 640
s 7509
* 7510 5
s 7511
= 5719 7512
imp 7513 89
all 7514
imp 7515 89
* 1 7512
+ 7517 5717
= 17 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7516 7523
imp 7524 89
imp 7525 89
imp 7508 7526
imp 7527 89
imp 7528 89
imp 252 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
+ 1239 1977
= 174 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 1621
all 7543
all 7544
s 7262
* 7546 5
s 7547
= 742 7548
imp 7549 89
all 7550
imp 7551 89
* 1 7548
+ 7553 117
= 17 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7552 7559
imp 7560 89
imp 7561 89
imp 7545 7562
imp 7563 89
imp 7564 89
imp 252 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
* 331 272
* 5039 589
= 7575 1
* 117 6764
* 132 914
= 7578 1418
subst 1514 5 6764 1960 4170
refl 7577
law 7581
subst 7579 6764 5 7580 7582
* 1 874
= 1 7578
= 7578 1
* 1035 272
* 6776 1
* 5 1418
= 7588 7589
spec 85 117 5438
spec 7590 272 7591
= 7575 5338
spec 5777 1 5778
refl 7574
law 7595
subst 7593 331 1035 7594 7596
= 1 7575
= 6866 6861
spec 6803 1 6804
spec 7599 272 7600
subst 7598 7574 7577 7601 7596
subst 7586 7574 7587 7597 7602
subst 7586 7587 7584 7592 7603
subst 7585 7577 7584 7604 7582
subst 7576 7587 7584 7592 7597
subst 7576 7584 7577 7605 7606
subst 7576 7577 153 7583 7607
imp 588 1621
all 7609
all 7610
* 5483 800
s 7612
+ 7613 1
= 7614 2906
imp 7615 89
all 7616
imp 7617 89
+ 2911 7612
= 17 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7618 7624
imp 7625 89
imp 7626 89
imp 7611 7627
imp 7628 89
imp 7629 89
imp 252 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
s 138
+ 132 173
+ 272 117
s 7641
= 7642 1
+ 17 132
+ 51 7644
+ 272 376
= 1 7646
= 7646 1
+ 51 17
+ 132 7649
+ 272 5916
= 7651 1
+ 51 138
+ 51 7641
= 7654 309
+ 1 272
= 1334 7656
spec 15 132 1960
spec 7657 17 7658
refl 7653
law 7660
subst 7655 138 7644 7659 7661
+ 272 309
+ 51 1334
= 7663 7664
+ 589 8
+ 5 1597
= 7666 7667
all 7668
spec 34 132 1960
spec 7669 51 7670
spec 7665 17 7671
subst 7652 7653 7645 7662 7672
= 7646 1334
= 376 1
+ 17 51
+ 1 117
= 118 7677
spec 15 17 1960
spec 7678 51 7679
= 1 5951
= 5951 1
s 7421
= 5960 198
refl 7683
law 7685
subst 7684 7421 17 7424 7686
addS 17 0
law 7688
subst 7682 7683 173 7687 7689
refl 7676
law 7691
subst 7681 7676 173 7690 7692
subst 7675 7676 7649 7680 7693
refl 7640
law 7695
subst 7674 173 7649 7694 7696
subst 7648 7650 7645 7673 7697
subst 7647 7640 7645 7698 7696
+ 7644 51
+ 117 272
+ 7701 51
= 7702 1
+ 17 5918
+ 117 309
+ 51 118
= 7705 7706
+ 132 8
+ 5 133
= 7708 7709
all 7710
spec 34 17 1960
spec 7711 51 7712
spec 7707 132 7713
+ 17 5956
+ 272 51
+ 117 7716
= 7717 118
spec 7657 51 7658
refl 7715
law 7720
subst 7718 5956 5918 7719 7721
+ 7701 1
+ 117 1334
= 7723 7724
+ 132 5
+ 7726 1
= 7727 7708
all 7728
spec 23 17 1960
spec 7729 132 7730
spec 7725 51 7731
subst 7703 7715 7704 7722 7732
subst 7703 7704 7645 7714 7733
s 7644
= 1 7702
+ 7644 0
s 7737
+ 7701 0
s 7739
= 7740 198
add0 7644
law 7742
refl 7738
law 7744
subst 7741 7737 7644 7743 7745
addS 7644 0
law 7747
subst 7703 7738 7735 7746 7748
refl 7700
law 7750
subst 7736 7700 7735 7749 7751
= 7642 198
refl 7639
law 7754
subst 7753 138 7644 7659 7755
subst 7643 7735 7700 7752 7756
subst 7643 7700 7645 7734 7757
subst 7643 7645 7640 7699 7758
+ 800 596
= 174 7760
imp 7761 89
all 7762
imp 7763 89
imp 7764 1255
all 7765
all 7766
+ 596 272
s 7768
* 7769 5
s 7770
= 6925 7771
imp 7772 89
all 7773
imp 7774 89
* 1 7771
+ 7776 5416
= 17 7777
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 7775 7782
imp 7783 89
imp 7784 89
imp 7767 7785
imp 7786 89
imp 7787 89
imp 252 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
+ 1239 767
= 174 7797
imp 7798 89
all 7799
imp 7800 89
imp 7801 1621
all 7802
all 7803
s 1107
* 7805 5
s 7806
= 742 7807
imp 7808 89
all 7809
imp 7810 89
* 1 7807
+ 7812 117
= 17 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 7811 7818
imp 7819 89
imp 7820 89
imp 7804 7821
imp 7822 89
imp 7823 89
imp 252 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
s 7797
= 174 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 1621
all 7838
all 7839
s 7805
* 7841 5
s 7842
= 5309 7843
imp 7844 89
all 7845
imp 7846 89
* 1 7843
+ 7848 5307
= 17 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7847 7854
imp 7855 89
imp 7856 89
imp 7840 7857
imp 7858 89
imp 7859 89
imp 252 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7832 7868
imp 870 1888
all 7870
all 7871
= 5347 879
imp 7873 89
all 7874
imp 7875 89
+ 884 5345
= 17 7877
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 7876 7882
imp 7883 89
imp 7884 89
imp 7872 7885
imp 7886 89
imp 7887 89
imp 252 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 2710 7896
all 7897
spec 907 272 1960
spec 7898 138 7899
spec 7869 331 7900
= 7048 7807
imp 7902 89
all 7903
imp 7904 89
+ 7812 7046
= 17 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7905 7911
imp 7912 89
imp 7913 89
imp 7804 7914
imp 7915 89
imp 7916 89
imp 252 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 3239 7925
spec 7926 1 1960
mp 1269 7927 1960
mp 7796 7901 7928
subst 7638 7639 7640 7759 7929
subst 7573 7574 153 7608 7930
intro 7931
mp 7433 1960 1960
intro 7933
intro 7934
mp 7435 1960 7935
intro 7936
dne 7937
mp 7433 7932 7938
intro 7939
mp 1269 1960 1960
intro 7941
intro 7942
mp 7435 1960 7943
intro 7944
dne 7945
mp 1269 7940 7946
intro 7947
mp 7436 7948 1960
mp 7537 1960 7949
intro 7950
gen 7951
mp 7438 7500 7952
intro 7953
dne 7954
intro 7955
gen 7956
intro 7957
gen 7958
mp 7302 7432 7959
intro 7960
gen 7961
gen 7962
gen 7963
mp 1153 7247 7964
intro 7965
imp 5303 1004
all 7967
all 7968
= 639 5312
imp 7970 89
all 7971
imp 7972 89
+ 5317 132
= 17 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 7973 7979
imp 7980 89
imp 7981 89
imp 7969 7982
imp 7983 89
imp 7984 89
imp 252 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7969 7454
imp 7994 89
imp 7995 89
imp 252 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 8004 109
imp 7993 8005
all 8006
all 8007
imp 1074 8008
all 8009
= 639 239
imp 8011 89
all 8012
imp 8013 89
+ 244 132
= 17 8015
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 8014 8020
imp 8021 89
imp 8022 89
imp 2873 8023
imp 8024 89
imp 8025 89
imp 252 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 2884 109
imp 8034 8035
all 8036
all 8037
ind 1074
mp 2884 2901 1960
subst 2870 1 51 8040 2942
spec 2899 5 2900
mp 8034 8042 1960
subst 5126 51 1 8041 8043
intro 8044
intro 8045
gen 8046
gen 8047
mp 8038 8039 8048
= 17 3497
imp 8050 89
imp 1798 8051
imp 8052 89
imp 8053 89
all 8054
imp 5241 1092
all 8056
all 8057
imp 8058 5261
imp 8059 89
imp 8060 89
imp 252 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 1313 7434
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8069 8074
imp 870 1255
all 8076
all 8077
imp 8078 973
imp 8079 89
imp 8080 89
imp 252 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 1680 7467
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8089 8094
all 8095
spec 1045 117 1960
spec 8096 17 8097
spec 8075 5 8098
mp 7993 8099 1960
= 17 6764
imp 8101 89
imp 1313 8102
imp 8103 89
imp 8104 89
all 8105
= 639 5247
imp 8107 89
all 8108
imp 8109 89
+ 5252 132
= 17 8111
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 8110 8116
imp 8117 89
imp 8118 89
imp 8058 8119
imp 8120 89
imp 8121 89
imp 252 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 5186 1255
all 8131
all 8132
imp 8133 5206
imp 8134 89
imp 8135 89
imp 252 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 2267 7467
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8144 8149
spec 7496 117 7497
spec 8150 5 8151
mp 8130 8152 1960
* 17 589
= 8154 1
mp 8101 1960 1960
intro 8156
intro 8157
mp 8103 1960 8158
intro 8159
dne 8160
refl 17
law 8162
subst 1754 17 6764 8161 8163
= 8154 5338
imp 1285 6104
imp 8166 89
imp 8167 89
imp 252 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
= 1830 1979
imp 8177 89
all 8178
imp 8179 89
+ 1984 272
= 17 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 8180 8186
imp 8187 89
imp 8188 89
imp 1975 8189
imp 8190 89
imp 8191 89
imp 252 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 2267 5126
imp 8200 8201
imp 2298 109
imp 2046 8203
all 8204
spec 8205 5 1960
spec 8202 1 8206
= 117 273
imp 8208 89
imp 8176 8209
mp 8176 1960 1960
intro 8211
intro 8212
mp 8210 1960 8213
intro 8214
dne 8215
mp 8176 8207 8216
mp 1313 1960 1960
intro 8218
intro 8219
mp 8103 1960 8220
intro 8221
dne 8222
mp 1313 8217 8223
refl 273
law 8225
subst 8165 5 1 8224 8226
subst 8155 6764 17 8164 8227
mp 8208 1960 1960
intro 8229
intro 8230
mp 8210 1960 8231
intro 8232
dne 8233
subst 3823 273 17 8228 8234
mp 3389 1960 8235
intro 8236
gen 8237
mp 8106 8153 8238
intro 8239
dne 8240
mp 37 1960 8241
intro 8242
gen 8243
mp 8055 8100 8244
intro 8245
dne 8246
intro 8247
intro 8248
gen 8249
gen 8250
intro 8251
gen 8252
mp 8010 8049 8253
gen 8254
mp 1076 7966 8255
intro 8256
imp 8055 89
= 117 6764
imp 8259 89
imp 1313 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
* 640 17
s 8266
= 7 8267
imp 8268 89
all 8269
imp 8270 89
* 1 8267
+ 8272 5
= 117 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 8271 8278
imp 8279 89
imp 8280 89
all 8281
= 272 264
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 262 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
all 8292
spec 413 5 1960
spec 8293 1 8294
spec 411 117 8295
= 132 5338
imp 8297 89
imp 2267 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
spec 8301 1 1960
= 132 245
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 243 8309
imp 8310 89
= 589 264
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
imp 262 8316
imp 8317 89
= 589 1084
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 1083 8323
imp 8324 89
imp 8318 8325
imp 1157 8326
all 8327
all 8328
= 174 1162
imp 8330 89
all 8331
imp 8332 89
+ 1167 17
= 132 8334
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8333 8339
imp 8340 89
imp 8341 89
imp 8329 8342
imp 8343 89
imp 8344 89
imp 8311 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
spec 1311 17 1960
= 237 4984
imp 8352 89
all 8353
imp 8354 89
* 1 4984
+ 8356 51
= 117 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8355 8362
imp 8363 89
* 276 132
s 8365
= 991 8366
imp 8367 89
all 8368
imp 8369 89
* 1 8366
+ 8371 989
= 272 8372
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
imp 8370 8377
imp 8378 89
imp 824 8379
imp 988 8380
all 8381
all 8382
imp 8383 8281
imp 8384 89
imp 8385 89
imp 8364 8386
imp 8387 89
spec 8348 5 1960
mp 8364 1960 1960
= 742 1977
imp 8391 89
all 8392
imp 8393 89
= 7 461
imp 8395 89
all 8396
imp 8397 89
* 1 461
+ 8399 5
= 589 8400
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 8398 8405
imp 8406 89
s 376
* 8408 272
s 8409
= 1079 8410
imp 8411 89
all 8412
imp 8413 89
* 1 8410
+ 8415 1077
= 589 8416
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 8414 8421
imp 8422 89
imp 8407 8423
imp 8394 8424
* 276 589
s 8426
= 1242 8427
imp 8428 89
all 8429
imp 8430 89
* 1 8427
+ 8432 1240
= 596 8433
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 8431 8438
imp 8439 89
imp 605 8440
imp 5186 8441
all 8442
spec 8443 5 1960
spec 8425 1 8444
= 1866 1286
imp 8446 89
all 8447
imp 8448 89
= 742 767
imp 8450 89
all 8451
imp 8452 89
= 2051 5
imp 8454 89
all 8455
imp 8456 89
imp 8457 4851
imp 8453 8458
= 639 17
imp 8460 89
all 8461
imp 8462 89
= 639 5
imp 8464 89
all 8465
imp 8466 89
imp 113 8467
imp 8463 8468
all 8469
spec 130 6 1960
spec 8470 589 8471
spec 8459 866 8472
mp 988 8473 1960
spec 107 589 1960
mp 8449 8474 8475
mp 5303 8445 8476
mp 824 8477 1960
intro 8478
intro 8479
gen 8480
gen 8481
mp 8383 1960 8482
mp 8280 8483 1960
intro 8484
mp 8385 8390 8485
intro 8486
mp 8388 8389 8487
intro 8488
mp 8350 8351 8489
intro 8490
mp 1313 1960 8491
* 5310 17
s 8493
= 916 8494
imp 8495 89
all 8496
imp 8497 89
* 1 8494
+ 8499 914
= 117 8500
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 8498 8505
imp 8506 89
= 639 8494
imp 8508 89
all 8509
imp 8510 89
+ 8499 132
= 117 8512
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
imp 8511 8517
imp 8518 89
* 5245 117
s 8520
= 1830 8521
imp 8522 89
all 8523
imp 8524 89
* 1 8521
+ 8526 272
= 132 8527
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
imp 8525 8532
imp 8533 89
= 7 8521
imp 8535 89
all 8536
imp 8537 89
+ 8526 5
= 132 8539
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 8538 8544
imp 8545 89
imp 8546 3823
imp 8534 8547
* 5190 132
s 8549
= 174 8550
imp 8551 89
all 8552
imp 8553 89
* 1 8550
+ 8555 17
= 272 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 8554 8561
imp 8562 89
= 7 8550
imp 8564 89
all 8565
imp 8566 89
+ 8555 5
= 272 8568
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
imp 8567 8573
imp 8574 89
imp 8575 109
imp 8563 8576
all 8577
= 174 461
imp 8579 89
all 8580
imp 8581 89
+ 8399 17
= 589 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8582 8588
imp 8589 89
imp 8407 109
imp 8590 8591
all 8592
all 8593
= 596 539
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 537 8599
imp 8600 89
= 596 694
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
imp 693 8606
imp 8607 89
imp 8608 109
imp 8601 8609
all 8610
all 8611
all 8612
spec 707 17 1960
spec 8613 5 8614
spec 8594 638 8615
spec 8578 117 8616
spec 8548 6764 8617
mp 8519 8618 1960
= 1830 640
imp 8620 89
all 8621
imp 8622 89
= 1976 866
imp 8624 89
all 8625
imp 8626 89
* 866 117
s 8628
= 7 8629
imp 8630 89
all 8631
imp 8632 89
* 1 8629
+ 8634 5
= 132 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 8633 8640
imp 8641 89
= 837 8521
imp 8643 89
all 8644
imp 8645 89
+ 8526 835
= 132 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8646 8652
imp 8653 89
imp 8642 8654
imp 8627 8655
imp 5303 8380
all 8657
spec 8658 132 1960
spec 8656 1 8659
spec 97 638 1960
mp 8623 8660 8661
mp 8280 8662 1960
mp 8507 8619 8663
mp 8259 8492 8664
intro 8665
mp 8262 8304 8666
intro 8667
mp 8303 1960 8668
intro 8669
gen 8670
mp 8282 8296 8671
intro 8672
dne 8673
intro 8674
mp 972 1960 1960
intro 8676
intro 8677
mp 974 1960 8678
intro 8679
dne 8680
mp 972 8675 8681
intro 8682
mp 873 1960 1960
intro 8684
intro 8685
mp 974 1960 8686
intro 8687
dne 8688
mp 873 8683 8689
intro 8690
mp 975 1960 1960
intro 8692
intro 8693
mp 977 1960 8694
intro 8695
dne 8696
mp 975 8691 8697
intro 8698
mp 252 1960 1960
intro 8700
intro 8701
mp 977 1960 8702
intro 8703
dne 8704
mp 252 8699 8705
intro 8706
mp 978 8707 1960
mp 8265 1960 8708
intro 8709
gen 8710
mp 980 1960 8711
intro 8712
dne 8713
mp 8258 1960 8714
intro 8715
gen 8716
mp 983 1960 8717
intro 8718
dne 8719
intro 8720
gen 8721
gen 8722
gen 8723
mp 1046 8257 8724
intro 8725
= 5 51
= 17 51
= 639 4984
imp 8729 89
all 8730
imp 8731 89
+ 8356 132
= 117 8733
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
imp 8732 8738
imp 8739 89
= 7 4984
imp 8741 89
all 8742
imp 8743 89
+ 8356 5
= 117 8745
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
imp 8744 8750
imp 8751 89
= 117 1
imp 8752 8753
imp 8740 8754
= 174 5062
imp 8756 89
all 8757
imp 8758 89
* 1 5062
+ 8760 17
= 132 8761
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 8759 8766
imp 8767 89
= 7 5062
imp 8769 89
all 8770
imp 8771 89
+ 8760 5
= 132 8773
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 8772 8778
imp 8779 89
imp 8780 109
imp 8768 8781
all 8782
= 589 539
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 537 8788
imp 8789 89
= 589 694
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 693 8795
imp 8796 89
imp 8797 109
imp 8790 8798
all 8799
all 8800
all 8801
spec 707 5 1960
spec 8802 1 8803
spec 705 0 8804
spec 8783 17 8805
spec 8755 51 8806
mp 944 8807 1960
mp 252 8808 1960
intro 8809
mp 944 1960 1960
intro 8811
intro 8812
mp 946 1960 8813
intro 8814
dne 8815
mp 944 8810 8816
intro 8817
mp 932 1960 1960
intro 8819
intro 8820
mp 946 1960 8821
intro 8822
dne 8823
mp 932 8818 8824
intro 8825
mp 947 1960 1960
intro 8827
intro 8828
mp 949 1960 8829
intro 8830
dne 8831
mp 947 8826 8832
intro 8833
mp 949 1960 8702
intro 8835
dne 8836
mp 252 8834 8837
intro 8838
mp 950 8839 1960
mp 8728 1960 8840
intro 8841
gen 8842
mp 952 1960 8843
intro 8844
dne 8845
mp 8727 1960 8846
intro 8847
gen 8848
mp 955 1960 8849
intro 8850
dne 8851
intro 8852
gen 8853
gen 8854
mp 960 8726 8855
intro 8856
imp 984 89
all 8858
imp 8859 89
imp 911 8860
all 8861
imp 956 89
all 8863
imp 8864 89
ind 911
spec 8863 51 1960
spec 307 1 1960
mp 307 8867 8868
intro 8869
mp 8865 8866 8870
imp 8004 89
all 8872
imp 8873 89
spec 8872 1369 1960
* 117 589
s 8876
+ 8877 1
= 8878 5312
imp 8879 89
all 8880
imp 8881 89
+ 5317 8876
= 17 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8882 8888
imp 8889 89
imp 8890 89
imp 7969 8891
imp 8892 89
imp 8893 89
imp 252 8894
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 1034 8902
* 117 596
s 8904
+ 8905 1
= 8906 879
imp 8907 89
all 8908
imp 8909 89
+ 884 8904
= 17 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 8910 8916
imp 8917 89
imp 8918 89
imp 7250 8919
imp 8920 89
imp 8921 89
imp 252 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 1106 8930
all 8931
spec 907 17 1960
spec 8932 5 8933
spec 8903 1 8934
mp 865 8935 1960
mp 904 8875 8936
intro 8937
mp 8874 1960 8938
intro 8939
gen 8940
mp 910 1960 8941
intro 8942
dne 8943
intro 8944
gen 8945
mp 8862 8871 8946
gen 8947
mp 913 8857 8948
intro 8949
* 132 589
s 8951
+ 8952 1
= 8953 5312
imp 8954 89
all 8955
imp 8956 89
+ 5317 8951
= 17 8958
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
imp 8957 8963
imp 8964 89
imp 8965 89
imp 7969 8966
imp 8967 89
imp 8968 89
imp 252 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
* 272 596
s 8978
+ 8979 1
= 8980 5247
imp 8981 89
all 8982
imp 8983 89
+ 5252 8978
= 17 8985
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 8984 8990
imp 8991 89
imp 8992 89
imp 8058 8993
imp 8994 89
imp 8995 89
imp 252 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
= 7 458
imp 9005 89
all 9006
imp 9007 89
* 1 458
+ 9009 5
= 589 9010
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 9008 9015
imp 9016 89
imp 9017 271
imp 5241 9018
all 9019
all 9020
imp 9021 89
imp 8992 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
all 9028
imp 605 271
imp 5186 9030
all 9031
all 9032
imp 9033 89
imp 5205 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
= 800 769
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 766 9047
imp 9048 89
imp 9049 271
imp 760 9050
all 9051
all 9052
imp 9053 89
imp 756 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
all 9062
all 9063
spec 792 5 1960
spec 9064 1 9065
spec 790 376 9066
spec 9042 5770 9067
* 589 767
s 9069
+ 9070 1
= 9071 5192
imp 9072 89
all 9073
imp 9074 89
+ 5197 9069
= 17 9076
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 9075 9081
imp 9082 89
imp 9083 89
imp 8133 9084
imp 9085 89
imp 9086 89
imp 252 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 6412 1621
all 9096
all 9097
* 596 800
s 9099
+ 9100 1
= 9101 6418
imp 9102 89
all 9103
imp 9104 89
+ 6423 9099
= 17 9106
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
imp 9105 9111
imp 9112 89
imp 9113 89
imp 9098 9114
imp 9115 89
imp 9116 89
imp 252 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
= 117 245
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
imp 243 9130
imp 9131 89
= 272 1247
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
imp 1246 9137
imp 9138 89
imp 8289 9139
imp 5186 9140
all 9141
all 9142
= 117 9076
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
imp 9075 9148
imp 9149 89
imp 9150 89
imp 9143 9151
imp 9152 89
imp 9153 89
imp 9132 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
spec 9123 5 1960
spec 9157 1 1960
= 237 5062
imp 9162 89
all 9163
imp 9164 89
+ 8760 51
= 132 9166
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
imp 9165 9171
imp 9172 89
= 309 866
imp 9174 89
all 9175
imp 9176 89
= 309 1286
imp 9178 89
all 9179
imp 9180 89
* 51 132
s 9182
= 7 9183
imp 9184 89
all 9185
imp 9186 89
* 1 9183
+ 9188 5
= 272 9189
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 9187 9194
imp 9195 89
imp 9196 8752
imp 9181 9197
spec 9020 0 1960
spec 9198 51 9199
spec 313 272 1960
mp 9177 9200 9201
mp 9173 9202 1960
mp 252 1960 9203
= 5 596
imp 9205 89
* 276 272
s 9207
= 1079 9208
imp 9209 89
all 9210
imp 9211 89
* 1 9208
+ 9213 1077
= 589 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 9212 9219
imp 9220 89
+ 276 1
= 9222 1977
imp 9223 89
all 9224
imp 9225 89
+ 8408 1
= 9227 2019
imp 9228 89
all 9229
imp 9230 89
* 8408 589
s 9232
= 7 9233
imp 9234 89
all 9235
imp 9236 89
* 1 9233
+ 9238 5
= 596 9239
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
imp 9237 9244
imp 9245 89
* 8408 132
s 9247
= 7 9248
imp 9249 89
all 9250
imp 9251 89
* 1 9248
+ 9253 5
= 272 9254
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 9252 9259
imp 9260 89
imp 9246 9261
imp 9231 9262
* 1 767
imp 776 9017
imp 6412 9265
all 9266
spec 9267 6 1960
spec 9263 9264 9268
= 9227 6
imp 9270 89
all 9271
imp 9272 89
imp 4851 9273
spec 180 6 1960
spec 9274 596 9275
mp 1157 9276 1960
mp 9226 9269 9277
= 742 800
imp 9279 89
all 9280
imp 9281 89
* 376 589
s 9283
= 7 9284
imp 9285 89
all 9286
imp 9287 89
* 1 9284
+ 9289 5
= 596 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 9288 9295
imp 9296 89
= 1242 9233
imp 9298 89
all 9299
imp 9300 89
+ 9238 1240
= 596 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9301 9307
imp 9308 89
imp 9297 9309
imp 9282 9310
* 276 596
s 9312
= 1608 9313
imp 9314 89
all 9315
imp 9316 89
* 1 9313
+ 9318 1606
= 767 9319
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
imp 9317 9324
imp 9325 89
imp 776 9326
imp 1972 9327
all 9328
spec 9329 5 1960
spec 9311 1 9330
mp 1157 9331 1960
all 9267
imp 6452 810
all 9334
all 9335
= 742 2019
imp 9337 89
all 9338
imp 9339 89
imp 701 9297
imp 9340 9341
imp 9336 9342
s 1872
= 174 9344
imp 9345 89
all 9346
imp 9347 89
* 173 800
s 9349
= 7 9350
imp 9351 89
all 9352
imp 9353 89
* 1 9350
+ 9355 5
= 1239 9356
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 9354 9361
imp 9362 89
imp 9363 776
imp 9348 9364
all 9365
all 9366
imp 9017 776
imp 6412 9368
imp 9367 9369
all 9370
* 173 1239
s 9372
= 7 9373
imp 9374 89
all 9375
imp 9376 89
* 1 9373
+ 9378 5
= 1605 9379
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 9377 9384
imp 9385 89
imp 9386 809
imp 588 9387
all 9388
all 9389
imp 605 809
imp 817 9391
imp 9390 9392
all 9393
all 9394
* 173 1605
s 9396
= 7 9397
imp 9398 89
all 9399
imp 9400 89
* 1 9397
+ 9402 5
= 1872 9403
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
imp 9401 9408
imp 9409 89
= 1239 598
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 595 9415
imp 9416 89
imp 9410 9417
imp 588 9418
all 9419
all 9420
= 767 720
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
imp 718 9426
imp 9427 89
imp 9428 9363
imp 817 9429
imp 9421 9430
all 9431
all 9432
all 9433
* 173 1872
s 9435
= 7 9436
imp 9437 89
all 9438
imp 9439 89
* 1 9436
+ 9441 5
= 2060 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 9440 9447
imp 9448 89
imp 9449 605
imp 588 9450
all 9451
all 9452
imp 824 9386
imp 817 9454
imp 9453 9455
all 9456
all 9457
all 9458
all 9459
= 2127 802
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 799 9465
imp 9466 89
imp 9467 605
imp 588 9468
all 9469
all 9470
= 1872 598
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
imp 595 9476
imp 9477 89
imp 824 9478
imp 817 9479
imp 9471 9480
all 9481
all 9482
all 9483
all 9484
all 9485
spec 833 272 1960
spec 9486 132 9487
spec 9460 117 9488
spec 9434 17 9489
spec 9395 1286 9490
spec 9371 5 9491
spec 9343 1 9492
mp 9333 9493 1960
mp 5241 9494 1960
mp 271 9495 1960
mp 9017 9332 9496
mp 9221 9278 9497
intro 9498
= 25 767
imp 9500 89
all 9501
imp 9502 89
imp 5126 89
imp 9504 4851
imp 126 9505
spec 215 5 1960
spec 9506 596 9507
spec 5673 596 5674
mp 5241 9509 1960
mp 9503 9508 9510
mp 9206 9511 1960
mp 1157 9499 9512
mp 1091 1960 9513
intro 9514
* 17 1239
s 9516
+ 9517 1
s 6
* 9519 132
s 9520
= 9518 9521
imp 9522 89
all 9523
imp 9524 89
* 1 9521
+ 9526 9516
= 272 9527
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 9525 9532
imp 9533 89
subst 1514 5 596 1960 4170
* 6456 132
s 9536
= 1242 9537
imp 9538 89
all 9539
imp 9540 89
* 1 9537
+ 9542 1240
= 272 9543
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 9541 9548
imp 9549 89
* 1977 117
s 9551
= 7 9552
imp 9553 89
all 9554
imp 9555 89
* 1 9552
+ 9557 5
= 132 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 9556 9563
imp 9564 89
= 2631 9552
imp 9566 89
all 9567
imp 9568 89
+ 9557 596
= 132 9570
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
imp 9569 9575
imp 9576 89
+ 1977 1
* 2019 132
s 9579
= 9578 9580
imp 9581 89
all 9582
imp 9583 89
* 1 9580
+ 9585 767
= 272 9586
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
imp 9584 9591
imp 9592 89
= 7 9580
imp 9594 89
all 9595
imp 9596 89
+ 9585 5
= 272 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9597 9603
imp 9604 89
= 596 1
imp 9605 9606
imp 9593 9607
* 2080 272
s 9609
= 174 9610
imp 9611 89
all 9612
imp 9613 89
* 1 9610
+ 9615 17
= 589 9616
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
imp 9614 9621
imp 9622 89
= 7 9610
imp 9624 89
all 9625
imp 9626 89
+ 9615 5
= 589 9628
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
imp 9627 9633
imp 9634 89
imp 9635 109
imp 9623 9636
all 9637
= 174 9284
imp 9639 89
all 9640
imp 9641 89
+ 9289 17
= 596 9643
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 9642 9648
imp 9649 89
imp 9297 109
imp 9650 9651
all 9652
all 9653
= 767 539
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
imp 537 9659
imp 9660 89
= 767 694
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 693 9666
imp 9667 89
imp 9668 109
imp 9661 9669
all 9670
all 9671
all 9672
spec 707 117 1960
spec 9673 17 9674
spec 9654 596 9675
spec 9638 589 9676
spec 9608 1 9677
* 1977 272
s 9679
= 2631 9680
imp 9681 89
all 9682
imp 9683 89
* 1 9680
+ 9685 596
= 589 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9684 9691
imp 9692 89
= 9578 1977
imp 9694 89
all 9695
imp 9696 89
+ 2019 1
= 9698 2019
imp 9699 89
all 9700
imp 9701 89
* 2019 589
s 9703
= 7 9704
imp 9705 89
all 9706
imp 9707 89
* 1 9704
+ 9709 5
= 596 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 9708 9715
imp 9716 89
imp 9717 9605
imp 9702 9718
spec 9267 596 1960
spec 9719 589 9720
spec 97 1286 1960
mp 9697 9721 9722
mp 9693 9723 1960
mp 9577 9678 9724
= 174 502
imp 9726 89
all 9727
imp 9728 89
* 1 502
+ 9730 17
= 272 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 9729 9736
imp 9737 89
subst 9738 5 596 1960 1960
mp 9565 9725 9739
subst 9550 589 1 9740 1960
subst 9534 596 5 9535 9741
mp 1091 1960 9742
intro 9743
mp 9206 9515 9744
intro 9745
dne 9746
intro 9747
intro 9748
gen 9749
gen 9750
mp 8058 1960 9751
mp 8992 9752 1960
intro 9753
mp 8995 9204 9754
intro 9755
mp 8998 9161 9756
intro 9757
mp 9159 9160 9758
intro 9759
intro 9760
mp 9021 1960 1960
intro 9762
intro 9763
mp 9023 1960 9764
intro 9765
dne 9766
mp 9021 9761 9767
intro 9768
mp 8992 1960 1960
intro 9770
intro 9771
mp 9023 1960 9772
intro 9773
dne 9774
mp 8992 9769 9775
intro 9776
mp 9024 9777 1960
mp 9125 1960 9778
intro 9779
gen 9780
mp 9026 1960 9781
intro 9782
dne 9783
mp 9095 1960 9784
intro 9785
gen 9786
mp 9029 9068 9787
intro 9788
dne 9789
intro 9790
mp 756 1960 1960
intro 9792
intro 9793
mp 855 1960 9794
intro 9795
dne 9796
mp 756 9791 9797
intro 9798
mp 853 1960 1960
intro 9800
intro 9801
mp 855 1960 9802
intro 9803
dne 9804
mp 853 9799 9805
intro 9806
mp 856 1960 1960
intro 9808
intro 9809
mp 858 1960 9810
intro 9811
dne 9812
mp 856 9807 9813
intro 9814
mp 858 1960 8702
intro 9816
dne 9817
mp 252 9815 9818
intro 9819
mp 859 9820 1960
mp 9004 1960 9821
intro 9822
gen 9823
mp 861 1960 9824
intro 9825
dne 9826
mp 8977 1960 9827
intro 9828
gen 9829
mp 864 1960 9830
intro 9831
dne 9832
intro 9833
gen 9834
gen 9835
gen 9836
mp 908 8950 9837
intro 9838
* 376 596
s 9840
= 7 9841
imp 9842 89
all 9843
imp 9844 89
* 1 9841
+ 9846 5
= 767 9847
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 9845 9852
imp 9853 89
imp 9854 89
all 9855
imp 809 89
all 9857
imp 9858 89
= 1239 264
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 262 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
all 9869
spec 413 589 1960
spec 9870 272 9871
spec 9859 5 9872
= 174 9841
imp 9874 89
all 9875
imp 9876 89
+ 9846 17
= 767 9878
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 9877 9883
imp 9884 89
* 638 767
s 9886
= 7 9887
imp 9888 89
all 9889
imp 9890 89
* 1 9887
+ 9892 5
= 800 9893
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 9891 9898
imp 9899 89
* 638 589
s 9901
= 174 9902
imp 9903 89
all 9904
imp 9905 89
* 1 9902
+ 9907 17
= 596 9908
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
imp 9906 9913
imp 9914 89
= 7 9902
imp 9916 89
all 9917
imp 9918 89
+ 9907 5
= 596 9920
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
imp 9919 9925
imp 9926 89
imp 9927 109
imp 9915 9928
* 640 596
s 9930
= 174 9931
imp 9932 89
all 9933
imp 9934 89
* 1 9931
+ 9936 17
= 767 9937
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
imp 9935 9942
imp 9943 89
= 7 9931
imp 9945 89
all 9946
imp 9947 89
+ 9936 5
= 767 9949
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
imp 9948 9954
imp 9955 89
imp 9956 109
imp 9944 9957
all 9958
* 376 767
s 9960
= 174 9961
imp 9962 89
all 9963
imp 9964 89
* 1 9961
+ 9966 17
= 800 9967
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
imp 9965 9972
imp 9973 89
= 7 9961
imp 9975 89
all 9976
imp 9977 89
+ 9966 5
= 800 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9978 9984
imp 9985 89
imp 9986 109
imp 9974 9987
all 9988
all 9989
= 1239 539
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
imp 537 9995
imp 9996 89
= 1239 694
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
imp 693 10002
imp 10003 89
imp 10004 109
imp 9997 10005
all 10006
all 10007
all 10008
spec 707 272 1960
spec 10009 132 10010
spec 9990 17 10011
spec 9959 1 10012
spec 9929 5 10013
= 742 132
imp 10015 89
all 10016
imp 10017 89
= 639 272
imp 10019 89
all 10020
imp 10021 89
imp 9900 9927
imp 10022 10023
imp 760 9364
all 10025
spec 10026 17 1960
spec 10024 1 10027
mp 10018 10028 1960
mp 9854 10029 1960
mp 8407 10014 10030
mp 8590 10031 1960
subst 9900 1 5 10032 1960
mp 9885 1960 10033
intro 10034
gen 10035
mp 9856 9873 10036
intro 10037
dne 10038
intro 10039
intro 10040
intro 10041
gen 10042
gen 10043
gen 10044
gen 10045
gen 10046
gen 10047
gen 10048
mp 834 9839 10049
intro 10050
imp 441 361
imp 322 10052
all 10053
+ 272 17
+ 10055 1
= 10056 5
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 10054 10061
imp 10062 89
imp 10063 89
imp 322 10064
imp 10065 89
imp 10066 89
all 10067
+ 589 117
+ 10069 1
= 10070 5
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
imp 364 10075
imp 10076 89
imp 10077 89
imp 322 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
spec 374 118 1960
spec 10083 5 10084
imp 809 271
imp 988 10086
all 10087
all 10088
imp 10089 89
imp 1058 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 776 727
imp 760 10099
all 10100
all 10101
imp 10102 89
all 10103
imp 3822 361
imp 322 10105
all 10106
imp 809 727
imp 988 10108
all 10109
all 10110
imp 10111 89
all 10112
imp 10113 89
imp 2242 10114
imp 10107 10115
imp 322 10116
imp 9363 727
imp 588 10118
all 10119
all 10120
imp 10121 89
all 10122
imp 10123 89
imp 2356 10124
imp 364 10125
imp 322 10126
all 10127
= 1605 598
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 595 10133
imp 10134 89
imp 10135 727
imp 588 10136
all 10137
all 10138
imp 10139 89
all 10140
imp 10141 89
imp 8457 10142
imp 364 10143
imp 322 10144
all 10145
all 10146
spec 740 132 1960
spec 10147 117 10148
spec 10128 17 10149
spec 10117 1 10150
mp 322 10151 1960
mp 10054 10152 1960
= 1334 10055
imp 10154 89
all 10155
imp 10156 89
= 1597 10069
imp 10158 89
all 10159
imp 10160 89
imp 10074 2242
imp 10161 10162
imp 113 2356
imp 3878 10164
all 10165
spec 130 132 1960
spec 10166 7726 10167
spec 10163 1 10168
= 7726 7726
spec 10155 5 1960
refl 7726
law 10172
mp 10170 10171 10173
intro 10174
mp 10157 10169 10175
mp 10060 10176 1960
mp 3224 10153 10177
= 1830 1162
imp 10179 89
all 10180
imp 10181 89
+ 1167 272
= 17 10183
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
imp 10182 10188
imp 10189 89
imp 9363 271
imp 1157 10191
all 10192
all 10193
imp 10194 89
imp 10190 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
s 5701
= 639 10204
imp 10205 89
all 10206
imp 10207 89
* 1 10204
+ 10209 132
= 5 10210
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
imp 10208 10215
imp 10216 89
= 132 9010
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 9008 10222
imp 10223 89
= 117 9010
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 9008 10229
imp 10230 89
imp 10224 10231
imp 988 10232
all 10233
all 10234
imp 10235 89
imp 10217 10236
imp 10237 89
imp 10238 89
all 10239
imp 3822 493
imp 322 10241
all 10242
= 8 589
imp 10244 89
all 10245
imp 10246 89
imp 10247 574
imp 322 10248
all 10249
* 866 132
s 10251
= 174 10252
imp 10253 89
all 10254
imp 10255 89
* 1 10252
+ 10257 17
= 5 10258
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
imp 10256 10263
imp 10264 89
= 272 598
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 595 10270
imp 10271 89
imp 10272 612
imp 1157 10273
all 10274
all 10275
imp 10276 89
imp 10265 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 357 10282
imp 10250 10283
imp 570 10284
imp 357 445
imp 322 10286
all 10287
= 5 8583
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 8582 10293
imp 10294 89
= 589 769
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
imp 766 10300
imp 10301 89
= 117 769
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
imp 766 10307
imp 10308 89
imp 10302 10309
imp 588 10310
all 10311
all 10312
imp 10313 89
imp 10295 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 441 10319
imp 10288 10320
imp 437 10321
all 10322
spec 628 1 1960
spec 627 5 10324
spec 10323 117 10325
spec 10285 17 10326
mp 318 10327 1960
mp 10243 10328 1960
= 10070 17
imp 10330 89
all 10331
imp 10332 89
= 118 10069
imp 10334 89
all 10335
imp 10336 89
+ 596 132
= 133 10338
imp 10339 89
all 10340
imp 10341 89
+ 10338 1
= 10343 5
imp 10344 89
all 10345
imp 10346 89
imp 10347 712
imp 10342 10348
imp 113 3224
imp 1964 10350
all 10351
spec 130 17 1960
spec 10352 10055 10353
spec 10349 5 10354
+ 17 272
= 10356 10055
spec 10335 272 1960
spec 7678 272 7679
mp 10357 10358 10359
intro 10360
mp 10337 10355 10361
mp 10333 10362 1960
mp 122 10329 10363
= 1976 1288
imp 10365 89
all 10366
imp 10367 89
+ 1293 589
= 17 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10368 10374
imp 10375 89
imp 9386 271
imp 1282 10377
all 10378
all 10379
imp 10380 89
imp 10376 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
spec 10387 1 1960
imp 809 10231
imp 988 10391
all 10392
all 10393
imp 10394 89
imp 10217 10395
imp 10396 89
spec 10198 17 1960
mp 10217 1960 1960
= 272 9290
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 9288 10404
imp 10405 89
= 132 9290
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
imp 9288 10411
imp 10412 89
imp 10406 10413
imp 8453 10414
= 272 769
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 766 10420
imp 10421 89
imp 10302 10422
imp 1282 10423
all 10424
spec 10425 5 1960
spec 10415 1 10426
mp 988 10427 1960
* 376 800
s 10429
= 7 10430
imp 10431 89
all 10432
imp 10433 89
* 1 10430
+ 10435 5
= 1239 10436
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
imp 10434 10441
imp 10442 89
imp 10443 10406
imp 8453 10444
imp 9386 10302
imp 1282 10446
all 10447
spec 10448 5 1960
spec 10445 1 10449
mp 988 10450 1960
mp 809 10451 1960
mp 10224 10428 10452
intro 10453
intro 10454
gen 10455
gen 10456
mp 10394 10399 10457
intro 10458
mp 10397 10398 10459
intro 10460
mp 10200 10390 10461
intro 10462
intro 10463
mp 10235 1960 1960
intro 10465
intro 10466
mp 10237 1960 10467
intro 10468
dne 10469
mp 10235 10464 10470
intro 10471
intro 10399
intro 10473
mp 10237 1960 10474
intro 10475
dne 10476
mp 10217 10472 10477
intro 10478
mp 10238 10479 1960
mp 10389 1960 10480
intro 10481
gen 10482
mp 10240 10364 10483
intro 10484
dne 10485
mp 10203 1960 10486
intro 10487
gen 10488
mp 10104 10178 10489
intro 10490
dne 10491
intro 10492
mp 10060 1960 1960
intro 10494
intro 10495
mp 10062 1960 10496
intro 10497
dne 10498
mp 10060 10493 10499
intro 10500
mp 10054 1960 1960
intro 10502
intro 10503
mp 10062 1960 10504
intro 10505
dne 10506
mp 10054 10501 10507
intro 10508
mp 10063 1960 1960
intro 10510
intro 10511
mp 10065 1960 10512
intro 10513
dne 10514
mp 10063 10509 10515
intro 10516
mp 322 1960 1960
intro 10518
intro 10519
mp 10065 1960 10520
intro 10521
dne 10522
mp 322 10517 10523
intro 10524
mp 10066 10525 1960
mp 10098 1960 10526
intro 10527
gen 10528
mp 10068 10085 10529
intro 10530
dne 10531
gen 10532
gen 10533
gen 10534
gen 10535
mp 793 10051 10536
intro 10537
= 174 132
imp 10539 89
all 10540
imp 10541 89
imp 776 10231
imp 10542 10543
all 10544
all 10545
imp 10546 89
all 10547
imp 10548 89
imp 357 10549
all 10550
= 25 17
imp 10552 89
all 10553
imp 10554 89
spec 10550 5 1960
spec 97 5 1960
mp 10555 10556 10557
intro 10558
= 174 638
imp 10560 89
all 10561
imp 10562 89
imp 10563 10543
all 10564
all 10565
imp 10566 89
all 10567
imp 10568 89
imp 500 10569
imp 10550 10570
all 10571
= 2 17
imp 10573 89
all 10574
imp 10575 89
imp 256 728
all 10577
all 10578
imp 10579 89
all 10580
imp 10581 89
imp 10576 10582
ind 10550
= 0 264
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 262 10589
imp 10590 89
imp 9017 10591
imp 256 10592
all 10593
all 10594
spec 10580 0 1960
= 174 17
imp 10597 89
all 10598
imp 10599 89
spec 186 5 1960
= 742 0
imp 10602 89
all 10603
imp 10604 89
imp 102 4851
imp 10605 10606
spec 8470 0 8471
spec 10607 5 10608
mp 256 10609 1960
spec 102 5 1960
mp 10576 10610 10611
mp 10600 10601 10612
intro 10613
dne 10614
intro 10615
intro 10616
gen 10617
gen 10618
mp 10595 10596 10619
intro 10620
intro 10621
mp 10583 10584 10622
mp 357 1960 1960
= 174 640
imp 10625 89
all 10626
imp 10627 89
imp 809 612
imp 10628 10629
all 10630
all 10631
imp 10632 89
all 10633
imp 10634 89
imp 9297 89
all 10636
imp 776 89
all 10638
imp 10639 89
= 800 264
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 262 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
all 10650
spec 413 272 1960
spec 10651 132 10652
spec 10640 5 10653
imp 9363 10309
imp 870 10655
all 10656
all 10657
imp 10658 89
all 10659
imp 10660 89
* 638 272
s 10662
= 174 10663
imp 10664 89
all 10665
imp 10666 89
* 1 10663
+ 10668 17
= 5 10669
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
imp 10667 10674
imp 10675 89
imp 10422 10309
imp 760 10677
all 10678
all 10679
imp 10680 89
imp 10676 10681
imp 10682 89
imp 10683 89
all 10684
= 309 272
imp 10686 89
all 10687
imp 10688 89
imp 3822 2489
imp 322 10690
all 10691
* 640 589
s 10693
= 174 10694
imp 10695 89
all 10696
imp 10697 89
* 1 10694
+ 10699 17
= 5 10700
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
imp 10698 10705
imp 10706 89
= 589 802
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
imp 799 10712
imp 10713 89
= 117 802
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 799 10719
imp 10720 89
imp 10714 10721
imp 988 10722
all 10723
all 10724
imp 10725 89
imp 10707 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 3822 10731
imp 10692 10732
imp 10689 10733
= 309 589
imp 10735 89
all 10736
imp 10737 89
imp 357 1858
imp 322 10739
all 10740
= 5 9878
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 9877 10746
imp 10747 89
= 596 9356
imp 10749 89
all 10750
imp 10751 89
imp 10752 89
imp 9354 10753
imp 10754 89
= 117 9356
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 9354 10760
imp 10761 89
imp 10755 10762
imp 588 10763
all 10764
all 10765
imp 10766 89
imp 10748 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
imp 10247 10772
imp 10741 10773
imp 10738 10774
all 10775
= 767 598
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
imp 595 10781
imp 10782 89
imp 10783 612
imp 588 10784
all 10785
all 10786
imp 10787 89
imp 584 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 357 10793
imp 577 10794
imp 570 10795
all 10796
all 10797
spec 628 5 1960
spec 10798 117 10799
spec 10776 17 10800
spec 10734 1 10801
mp 437 10802 1960
= 8 596
imp 10804 89
all 10805
imp 10806 89
imp 10807 2489
imp 322 10808
spec 10809 1 1960
mp 322 10810 1960
= 133 589
imp 10812 89
all 10813
imp 10814 89
= 25 272
imp 10816 89
all 10817
imp 10818 89
imp 3224 113
imp 10819 10820
spec 130 1 1960
spec 129 117 10822
spec 10821 272 10823
mp 441 10824 1960
mp 10815 10825 1960
mp 10247 10811 10826
intro 10827
intro 10828
gen 10829
mp 448 10803 10830
imp 8457 113
imp 9503 10832
spec 129 589 10822
spec 10833 117 10834
* 638 596
s 10836
= 7 10837
imp 10838 89
all 10839
imp 10840 89
* 1 10837
+ 10842 5
= 767 10843
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 10841 10848
imp 10849 89
= 8 767
imp 10851 89
all 10852
imp 10853 89
imp 10850 10854
= 8 800
imp 10856 89
all 10857
imp 10858 89
imp 809 10859
all 10860
= 8 1239
imp 10862 89
all 10863
imp 10864 89
imp 9866 10865
all 10866
all 10867
spec 633 589 1960
spec 10868 272 10869
spec 10861 17 10870
spec 10855 1 10871
mp 9297 10872 1960
mp 10807 10835 10873
mp 2011 10874 1960
mp 441 10831 10875
imp 9386 10721
imp 5303 10877
all 10878
all 10879
imp 10880 89
all 10881
imp 10882 89
spec 10881 1 1960
= 5 272
imp 10885 89
= 742 596
imp 10887 89
all 10888
imp 10889 89
= 589 9979
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
imp 9978 10895
imp 10896 89
= 132 9979
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 9978 10902
imp 10903 89
imp 10897 10904
imp 10890 10905
= 272 9356
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
imp 9354 10911
imp 10912 89
imp 10755 10913
imp 1157 10914
all 10915
spec 10916 5 1960
spec 10906 1 10917
mp 760 10918 1960
* 376 1239
s 10920
= 7 10921
imp 10922 89
all 10923
imp 10924 89
* 1 10921
+ 10926 5
= 1605 10927
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 10925 10932
imp 10933 89
imp 10934 10897
imp 10890 10935
imp 9410 10755
imp 1157 10937
all 10938
spec 10939 5 1960
spec 10936 1 10940
mp 760 10941 1960
mp 9363 10942 1960
mp 10422 10919 10943
intro 10944
= 25 589
imp 10946 89
all 10947
imp 10948 89
spec 9506 272 9507
spec 5673 272 5674
mp 870 10951 1960
mp 10949 10950 10952
mp 10886 10953 1960
mp 760 10945 10954
mp 10309 1960 10955
intro 10956
* 6 767
s 10958
= 174 10959
imp 10960 89
all 10961
imp 10962 89
* 1 10959
+ 10964 17
= 132 10965
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
imp 10963 10970
imp 10971 89
subst 1514 5 272 1960 4170
* 866 800
s 10974
= 7 10975
imp 10976 89
all 10977
imp 10978 89
* 1 10975
+ 10980 5
= 1239 10981
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
imp 10979 10986
imp 10987 89
* 1286 767
s 10989
= 7 10990
imp 10991 89
all 10992
imp 10993 89
* 1 10990
+ 10995 5
= 132 10996
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 10994 11001
imp 11002 89
= 639 10975
imp 11004 89
all 11005
imp 11006 89
+ 10980 132
= 1239 11008
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11007 11013
imp 11014 89
* 1286 1239
s 11016
= 1830 11017
imp 11018 89
all 11019
imp 11020 89
* 1 11017
+ 11022 272
= 1605 11023
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
imp 11021 11028
imp 11029 89
= 7 11017
imp 11031 89
all 11032
imp 11033 89
+ 11022 5
= 1605 11035
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
imp 11034 11040
imp 11041 89
imp 11042 3823
imp 11030 11043
* 1977 1605
s 11045
= 174 11046
imp 11047 89
all 11048
imp 11049 89
* 1 11046
+ 11051 17
= 1872 11052
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 11050 11057
imp 11058 89
= 7 11046
imp 11060 89
all 11061
imp 11062 89
+ 11051 5
= 1872 11064
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
imp 11063 11069
imp 11070 89
imp 11071 109
imp 11059 11072
all 11073
* 376 1872
s 11075
= 174 11076
imp 11077 89
all 11078
imp 11079 89
* 1 11076
+ 11081 17
= 2060 11082
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 11080 11087
imp 11088 89
= 7 11076
imp 11090 89
all 11091
imp 11092 89
+ 11081 5
= 2060 11094
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
imp 11093 11099
imp 11100 89
imp 11101 109
imp 11089 11102
all 11103
all 11104
= 2127 539
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 537 11110
imp 11111 89
= 2127 694
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
imp 693 11117
imp 11118 89
imp 11119 109
imp 11112 11120
all 11121
all 11122
all 11123
spec 707 800 1960
spec 11124 767 11125
spec 11105 272 11126
spec 11074 117 11127
spec 11044 1 11128
mp 11015 11129 1960
mp 10988 11130 1960
subst 11003 117 1 11131 1960
intro 11132
* 6 1239
s 11134
= 174 11135
imp 11136 89
all 11137
imp 11138 89
* 1 11135
+ 11140 17
= 1605 11141
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
imp 11139 11146
imp 11147 89
refl 272
law 11149
subst 1859 272 5 10973 11150
subst 11148 5 272 11151 1960
mp 10988 11133 11152
subst 10972 272 5 10973 11153
mp 10309 1960 11154
intro 11155
mp 10886 10957 11156
intro 11157
dne 11158
intro 11159
intro 11160
gen 11161
gen 11162
mp 10658 10884 11163
intro 11164
intro 11165
mp 10680 1960 1960
intro 11167
intro 11168
mp 10682 1960 11169
intro 11170
dne 11171
mp 10680 11166 11172
intro 11173
mp 10676 1960 1960
intro 11175
intro 11176
mp 10682 1960 11177
intro 11178
dne 11179
mp 10676 11174 11180
intro 11181
mp 10683 11182 1960
mp 10883 1960 11183
intro 11184
gen 11185
mp 10685 10876 11186
intro 11187
dne 11188
mp 10661 1960 11189
intro 11190
gen 11191
mp 10637 10654 11192
intro 11193
dne 11194
mp 10635 1960 11195
intro 11196
gen 11197
mp 10548 10624 11198
intro 11199
dne 11200
intro 11201
= 25 173
imp 11203 89
all 11204
imp 11205 89
imp 191 113
imp 11206 11207
spec 129 198 10822
spec 11208 17 11209
spec 107 1 1960
mp 107 11210 11211
mp 500 11212 1960
mp 357 11202 11213
intro 11214
intro 11215
gen 11216
mp 10572 10623 11217
mp 10551 10559 11218
intro 11219
intro 11220
intro 11221
gen 11222
gen 11223
gen 11224
gen 11225
mp 741 10538 11226
intro 11227
+ 547 5
= 11229 272
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 693 11234
imp 11235 89
+ 547 17
= 11237 272
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 537 11242
imp 11243 89
= 742 10663
imp 11245 89
all 11246
imp 11247 89
* 10663 1
+ 11249 117
= 11250 589
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
imp 11248 11255
imp 11256 89
= 7 10663
imp 11258 89
all 11259
imp 11260 89
+ 11249 5
= 11262 589
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
imp 11261 11267
imp 11268 89
imp 11269 5126
imp 11257 11270
* 10694 1
+ 11272 17
= 11273 596
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 10698 11278
imp 11279 89
= 7 10694
imp 11281 89
all 11282
imp 11283 89
+ 11272 5
= 11285 596
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
imp 11284 11290
imp 11291 89
imp 11292 109
imp 11280 11293
all 11294
= 664 767
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 663 11300
imp 11301 89
= 382 767
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 380 11307
imp 11308 89
imp 11309 109
imp 11302 11310
all 11311
all 11312
spec 683 132 1960
spec 11313 257 11314
spec 11295 5 11315
spec 11271 1 11316
+ 10668 5
= 589 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11261 11323
imp 11324 89
imp 11325 11269
* 591 1
+ 11327 5
= 11328 596
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
imp 595 11333
imp 11334 89
imp 605 11335
all 11336
= 767 264
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
imp 262 11342
imp 11343 89
= 396 767
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 262 11349
imp 11350 89
imp 11344 11351
all 11352
all 11353
spec 688 132 1960
spec 11354 117 11355
spec 11337 17 11356
spec 11326 5 11357
mp 546 11358 1960
mp 11244 11317 11359
spec 11326 1 11357
mp 701 11361 1960
mp 11236 11360 11362
intro 11363
intro 11364
gen 11365
gen 11366
gen 11367
gen 11368
gen 11369
mp 708 11228 11370
intro 11371
mp 262 1960 1960
intro 11373
intro 11374
mp 270 1960 11375
intro 11376
dne 11377
mp 262 1960 11378
mp 268 1960 1960
intro 11380
intro 11381
mp 270 1960 11382
intro 11383
dne 11384
spec 11239 1 1960
* 505 5
+ 11387 17
= 11388 1
refl 132
law 11390
subst 2490 132 264 1960 11391
= 11388 42
= 547 538
spec 66 258 1960
spec 11394 1 11395
refl 396
law 11397
subst 11393 395 263 11396 11398
subst 11389 264 132 11392 11399
mp 397 11386 11400
intro 11401
mp 11241 1960 11402
intro 11403
gen 11404
mp 267 11385 11405
intro 11406
dne 11407
mp 400 11379 11408
intro 11409
intro 11410
gen 11411
gen 11412
gen 11413
gen 11414
mp 689 11372 11415
intro 11416
imp 650 89
all 11418
+ 645 17
= 646 11420
= 5952 7677
imp 11422 3478
= 7656 13
imp 11424 3538
all 11425
spec 46 117 1960
spec 11426 17 11427
spec 11423 645 11428
+ 8266 132
= 11430 1
= 589 1
* 640 1
+ 11433 117
+ 8266 117
= 11434 11435
imp 357 5126
imp 126 11437
spec 219 5 1960
spec 11438 1 11439
= 742 640
imp 11441 89
all 11442
imp 11443 89
= 639 866
imp 11445 89
all 11446
imp 11447 89
+ 1008 117
= 11449 589
+ 11433 132
= 11451 589
imp 11452 209
imp 11450 11453
imp 11448 11454
= 1830 1286
imp 11456 89
all 11457
imp 11458 89
+ 1161 132
= 11460 596
* 866 1
+ 11462 272
= 11463 596
imp 11464 209
imp 11461 11465
imp 11459 11466
all 11467
= 1976 1977
imp 11469 89
all 11470
imp 11471 89
+ 1287 272
= 11473 767
* 1286 1
+ 11475 17
= 11476 767
imp 11477 209
imp 11474 11478
imp 11472 11479
all 11480
all 11481
= 639 2019
imp 11483 89
all 11484
imp 11485 89
+ 1978 117
= 11487 800
* 1977 1
+ 11489 17
= 11490 800
imp 11491 209
imp 11488 11492
imp 11486 11493
all 11494
all 11495
all 11496
= 646 1239
= 649 1239
imp 11499 209
imp 11498 11500
imp 644 11501
all 11502
all 11503
all 11504
all 11505
spec 658 272 1960
spec 11506 132 11507
spec 11497 17 11508
spec 11482 117 11509
spec 11468 1 11510
spec 11455 5 11511
mp 11444 11512 1960
mp 650 11513 1960
mp 647 11514 1960
mp 113 11440 11515
= 1830 866
imp 11517 89
all 11518
imp 11519 89
= 11430 589
= 11434 589
imp 11522 357
imp 11521 11523
imp 11520 11524
= 1976 1286
imp 11526 89
all 11527
imp 11528 89
+ 1161 272
= 11530 596
+ 11462 132
= 11532 596
imp 11533 209
imp 11531 11534
imp 11529 11535
all 11536
= 2631 1977
imp 11538 89
all 11539
imp 11540 89
+ 1287 589
= 11542 767
imp 11543 11478
imp 11541 11544
all 11545
all 11546
spec 11497 117 11508
spec 11547 17 11548
spec 11537 5 11549
spec 11525 1 11550
mp 644 11551 1960
mp 647 11552 1960
mp 650 11553 1960
mp 209 11516 11554
subst 1514 5 1 11555 4170
subst 2870 1 5 11556 2942
refl 11420
law 11558
subst 11436 5 1 11557 11559
= 1 11449
refl 649
law 11562
subst 11561 649 272 1960 11563
subst 11432 649 11420 11560 11564
subst 11431 272 11420 11565 1960
mp 11421 11429 11566
mp 3389 1960 11567
intro 11568
gen 11569
mp 11419 1960 11570
intro 11571
dne 11572
mp 37 1960 11573
intro 11574
gen 11575
mp 667 1960 11576
intro 11577
dne 11578
intro 11579
mp 675 1960 1960
intro 11581
intro 11582
mp 677 1960 11583
intro 11584
dne 11585
mp 675 11580 11586
intro 11587
mp 380 1960 1960
intro 11589
intro 11590
mp 677 1960 11591
intro 11592
dne 11593
mp 380 11588 11594
intro 11595
mp 678 11596 1960
intro 11597
mp 668 1960 1960
intro 11599
intro 11600
mp 670 1960 11601
intro 11602
dne 11603
mp 668 11598 11604
intro 11605
mp 663 1960 1960
intro 11607
intro 11608
mp 670 1960 11609
intro 11610
dne 11611
mp 663 11606 11612
intro 11613
mp 671 11614 1960
intro 11615
intro 11616
gen 11617
gen 11618
gen 11619
gen 11620
mp 684 11417 11621
intro 11622
s 11430
+ 11624 1
= 11625 11430
imp 11626 89
all 11627
imp 11628 89
spec 186 646 1960
+ 11449 1
= 11631 11430
imp 11632 89
all 11633
imp 11634 89
= 11625 11449
imp 11636 89
all 11637
imp 11638 89
+ 8628 272
s 11640
+ 11641 1
+ 6007 132
= 11642 11643
imp 11644 89
all 11645
imp 11646 89
+ 11643 1
= 11648 5
imp 11649 89
all 11650
imp 11651 89
= 11642 5
imp 11653 89
all 11654
imp 11655 89
imp 11652 11656
imp 11647 11657
* 1286 132
+ 11659 589
s 11660
+ 11661 1
= 11662 17
imp 11663 89
all 11664
imp 11665 89
= 11662 5
imp 11667 89
all 11668
imp 11669 89
imp 113 11670
imp 11666 11671
all 11672
s 646
spec 130 11674 1960
spec 11673 649 11675
spec 11658 646 11676
+ 8266 640
+ 11678 1
= 11679 11449
imp 11680 89
all 11681
imp 11682 89
= 11625 11678
imp 11684 89
all 11685
imp 11686 89
+ 8628 866
= 11642 11688
imp 11689 89
all 11690
imp 11691 89
+ 11688 1
= 11693 5
imp 11694 89
all 11695
imp 11696 89
imp 11697 11656
imp 11692 11698
+ 645 638
spec 11673 11700 11675
spec 11699 649 11701
+ 8266 638
+ 11703 1
= 11704 11678
imp 11705 89
all 11706
imp 11707 89
= 11625 11703
imp 11709 89
all 11710
imp 11711 89
+ 8628 640
= 11642 11713
imp 11714 89
all 11715
imp 11716 89
+ 11713 1
= 11718 5
imp 11719 89
all 11720
imp 11721 89
imp 11722 11656
imp 11717 11723
+ 645 376
spec 11673 11725 11675
spec 11724 11700 11726
= 11674 11725
= 11624 1
imp 11729 11656
spec 115 11674 1960
spec 11730 11725 11731
= 1 11703
addS 645 117
law 11734
refl 11725
law 11736
subst 11733 11725 11674 11735 11737
mp 11728 11732 11738
mp 11712 11727 11739
+ 8266 1
= 11741 8266
imp 11742 89
all 11743
imp 11744 89
+ 8628 1
= 11746 8628
imp 11747 89
all 11748
imp 11749 89
= 1830 5
imp 11751 89
all 11752
imp 11753 89
+ 8628 5
= 11718 11755
imp 11756 89
all 11757
imp 11758 89
imp 11754 11759
imp 11750 11760
+ 11659 1
= 11762 11659
imp 11763 89
all 11764
imp 11765 89
+ 11659 17
+ 11767 1
+ 11659 5
= 11768 11769
imp 11770 89
all 11771
imp 11772 89
imp 113 11773
imp 11766 11774
all 11775
+ 9679 1
= 11777 117
imp 11778 89
all 11779
imp 11780 89
+ 9679 17
+ 11782 1
= 11783 140
imp 11784 89
all 11785
imp 11786 89
imp 113 11787
imp 11781 11788
all 11789
all 11790
spec 149 645 1960
spec 11791 645 11792
spec 11776 376 11793
spec 11761 638 11794
spec 97 645 1960
mp 11745 11795 11796
mp 644 11797 1960
mp 11708 11740 11798
mp 11687 11702 11799
+ 1008 1
= 11801 11449
imp 11802 89
all 11803
imp 11804 89
= 11679 1008
imp 11806 89
all 11807
imp 11808 89
= 11693 6007
imp 11810 89
all 11811
imp 11812 89
= 6008 5
imp 11814 89
all 11815
imp 11816 89
imp 11817 11697
imp 11813 11818
+ 11659 1286
+ 11820 1
= 11821 17
imp 11822 89
all 11823
imp 11824 89
= 11821 5
imp 11826 89
all 11827
imp 11828 89
imp 113 11829
imp 11825 11830
all 11831
spec 130 11700 1960
spec 11832 648 11833
spec 11819 649 11834
* 640 173
+ 11836 1
= 11837 1008
imp 11838 89
all 11839
imp 11840 89
= 11679 11836
imp 11842 89
all 11843
imp 11844 89
* 866 376
= 11693 11846
imp 11847 89
all 11848
imp 11849 89
+ 11846 1
= 11851 5
imp 11852 89
all 11853
imp 11854 89
imp 11855 11697
imp 11850 11856
* 638 6
spec 11832 11858 11833
spec 11857 648 11859
= 11700 11858
= 11678 1
imp 11862 11697
spec 115 11700 1960
spec 11863 11858 11864
= 1 11836
mulS 638 5
law 11867
refl 11858
law 11869
subst 11866 11858 11700 11868 11870
mp 11861 11865 11871
mp 11845 11860 11872
= 11851 1161
imp 11874 89
all 11875
imp 11876 89
imp 4851 11877
imp 8627 11878
= 2631 1286
imp 11880 89
all 11881
imp 11882 89
= 6021 1287
imp 11884 89
all 11885
imp 11886 89
imp 113 11887
imp 11883 11888
all 11889
= 9578 117
imp 11891 89
all 11892
imp 11893 89
* 1977 17
+ 11895 1
= 11896 153
imp 11897 89
all 11898
imp 11899 89
imp 113 11900
imp 11894 11901
all 11902
all 11903
spec 162 638 1960
spec 11904 638 11905
spec 11890 6 11906
spec 11879 1 11907
mp 8623 11908 8661
mp 191 11909 1960
mp 11841 11873 11910
mp 11809 11835 11911
= 649 649
spec 11803 17 1960
mp 11913 11914 11563
intro 11915
mp 11805 11912 11916
mp 11683 11800 11917
mp 11639 11677 11918
= 649 646
= 11449 1
imp 11921 11652
spec 115 649 1960
spec 11922 646 11923
= 1 11430
refl 646
law 11926
subst 11925 646 272 1960 11927
subst 11921 272 646 11928 1960
mp 11920 11924 11929
mp 11635 11919 11930
mp 11629 11630 11931
intro 11932
imp 209 89
spec 636 1 1960
spec 635 5 11935
mp 11934 11936 1960
mp 191 11933 11937
intro 11938
dne 11939
intro 11940
intro 11941
intro 11942
gen 11943
gen 11944
gen 11945
gen 11946
gen 11947
gen 11948
mp 659 11623 11949
intro 11950
imp 2870 89
spec 215 1 1960
spec 214 5 11953
imp 365 357
spec 211 5 1960
spec 11955 1 11956
mp 205 11957 1960
mp 209 11954 11958
imp 5126 126
spec 115 5 1960
spec 11960 1 11961
subst 2870 1 5 1960 2942
mp 109 11962 11963
mp 113 1960 11964
intro 11965
mp 11952 11959 11966
intro 11967
gen 11968
gen 11969
mp 637 11951 11970
intro 11971
+ 5 263
= 11973 132
spec 10817 263 1960
* 5 505
+ 17 11976
= 11977 1
= 25 42
spec 15 5 1960
spec 11979 263 11980
subst 11978 264 132 11392 11981
mp 11974 11975 11982
intro 11983
mp 10819 1960 11984
intro 11985
gen 11986
mp 267 11385 11987
intro 11988
dne 11989
intro 11990
gen 11991
gen 11992
gen 11993
gen 11994
mp 634 11972 11995
intro 11996
* 6 272
s 11998
* 11999 1
* 10663 17
s 12001
= 12000 12002
imp 12003 89
all 12004
imp 12005 89
imp 5661 12006
all 12007
imp 12008 89
all 12009
imp 209 445
imp 322 12011
all 12012
* 6 589
s 12014
* 12015 1
* 9284 17
s 12017
= 12016 12018
imp 12019 89
all 12020
imp 12021 89
imp 500 12022
all 12023
imp 12024 89
all 12025
imp 12026 89
imp 12013 12027
imp 437 12028
spec 519 17 1960
spec 12029 5 12030
mp 570 12031 1960
mp 577 12032 1960
+ 10668 117
= 5 12034
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
imp 11248 12039
imp 12040 89
imp 776 10309
imp 760 12042
all 12043
all 12044
imp 12045 89
imp 12041 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
s 11387
* 504 272
+ 12053 17
* 12052 12054
+ 272 12055
= 12056 539
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
imp 537 12061
imp 12062 89
* 10694 117
s 12064
* 10693 596
+ 12066 132
* 12065 12067
+ 596 12068
= 12069 598
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 595 12074
imp 12075 89
imp 605 12076
imp 588 12077
all 12078
all 12079
imp 12080 89
imp 12063 12081
imp 12082 89
s 395
* 257 132
+ 12085 5
* 12084 12086
+ 132 12087
spec 12049 12088 1960
= 25 504
imp 12090 89
all 12091
imp 12092 89
imp 126 5672
spec 180 5 1960
spec 12094 257 12095
= 133 504
imp 12097 89
all 12098
imp 12099 89
imp 3224 126
imp 4012 12101
imp 113 712
imp 1319 12103
all 12104
spec 130 5 1960
spec 12105 117 12106
spec 12102 257 12107
mp 3818 12108 1960
+ 9182 1
= 12110 504
imp 12111 89
all 12112
imp 12113 89
= 133 9182
imp 12115 89
all 12116
imp 12117 89
* 51 272
= 1334 12119
imp 12120 89
all 12121
imp 12122 89
+ 12119 1
= 12124 5
imp 12125 89
all 12126
imp 12127 89
imp 12128 3224
imp 12123 12129
imp 113 2242
imp 3860 12131
all 12132
spec 130 117 1960
spec 12133 5061 12134
spec 12130 257 12135
= 117 5061
imp 3823 3224
spec 115 117 1960
spec 12138 5061 12139
= 1 9182
spec 56 117 1960
refl 5061
law 12143
subst 12141 5061 117 12142 12144
mp 12137 12140 12145
mp 12118 12136 12146
= 133 132
imp 12148 89
all 12149
imp 12150 89
= 309 376
imp 12152 89
all 12153
imp 12154 89
= 309 638
imp 12156 89
all 12157
imp 12158 89
= 12124 645
imp 12160 89
all 12161
imp 12162 89
imp 3224 12163
imp 12159 12164
= 309 640
imp 12166 89
all 12167
imp 12168 89
+ 4983 1
= 12170 1008
imp 12171 89
all 12172
imp 12173 89
imp 113 12174
imp 12169 12175
all 12176
= 12170 153
imp 12178 89
all 12179
imp 12180 89
imp 113 12181
imp 570 12182
all 12183
all 12184
spec 162 51 1960
spec 12185 173 12186
spec 12177 117 12187
spec 12165 117 12188
spec 313 17 1960
mp 12155 12189 12190
spec 97 117 1960
mp 12151 12191 12192
mp 12114 12147 12193
mp 12100 12109 12194
mp 12093 12096 12195
mp 537 1960 12196
* 1 12086
+ 12198 132
* 12199 258
+ 12200 5
= 12088 12201
spec 12058 12199 1960
s 547
* 12204 12054
+ 272 12205
* 1 12054
+ 12207 272
* 12208 505
+ 12209 17
= 12206 12210
s 11249
* 10662 589
+ 12213 5
* 12212 12214
+ 589 12215
* 1 12214
+ 12217 589
* 12218 10663
+ 12219 5
= 12216 12220
all 12221
s 11272
* 10693 17
+ 12224 5
* 12223 12225
+ 17 12226
* 1 12225
+ 12228 17
* 12229 10694
+ 12230 5
= 12227 12231
all 12232
all 12233
spec 532 257 1960
spec 12234 132 12235
spec 12222 5 12236
spec 12211 1 12237
mp 12202 12203 12238
intro 12239
mp 12060 12197 12240
intro 12241
mp 12063 1960 12242
= 11327 12068
imp 12244 89
all 12245
imp 12246 89
* 9841 1
= 12248 5
imp 12249 89
all 12250
imp 12251 89
+ 767 5
= 12253 9878
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
imp 9877 12258
imp 12259 89
imp 12252 12260
imp 9885 12261
+ 12213 117
* 12002 12263
= 174 9887
imp 12265 89
all 12266
imp 12267 89
+ 9892 17
= 800 12269
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 12268 12274
imp 12275 89
* 9887 1
= 12277 5
imp 12278 89
all 12279
imp 12280 89
+ 800 5
= 12282 12269
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 12268 12287
imp 12288 89
imp 12281 12289
imp 12276 12290
all 12291
= 174 10430
imp 12293 89
all 12294
imp 12295 89
+ 10435 17
= 1239 12297
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
imp 12296 12302
imp 12303 89
* 10430 1
= 12305 5
imp 12306 89
all 12307
imp 12308 89
+ 1239 5
= 12310 12297
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12296 12315
imp 12316 89
imp 12309 12317
imp 12304 12318
all 12319
all 12320
= 1605 539
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
imp 537 12326
imp 12327 89
+ 1605 5
= 12329 539
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
imp 537 12334
imp 12335 89
imp 551 12336
imp 12328 12337
all 12338
all 12339
all 12340
spec 565 589 1960
spec 12341 272 12342
spec 12321 5 12343
spec 12292 1 12344
spec 12262 12264 12345
mp 605 12346 1960
= 11327 12065
imp 12348 89
all 12349
imp 12350 89
* 866 596
s 12352
* 12353 132
s 12354
= 12248 12355
imp 12356 89
all 12357
imp 12358 89
* 12355 5
= 12248 12360
imp 12361 89
all 12362
imp 12363 89
imp 12359 12364
= 12277 17
imp 12366 89
all 12367
imp 12368 89
= 12277 69
imp 12370 89
all 12371
imp 12372 89
imp 12369 12373
all 12374
spec 342 11999 1960
spec 12375 12002 12376
spec 12365 12263 12377
= 7 589
imp 12379 89
all 12380
imp 12381 89
* 6 596
s 12383
* 12384 1
= 12385 12355
imp 12386 89
all 12387
imp 12388 89
imp 12382 12389
spec 12390 5 1960
mp 588 12391 1960
mp 12351 12378 12392
mp 12247 12347 12393
intro 12394
intro 12395
gen 12396
gen 12397
mp 12080 12243 12398
intro 12399
mp 12083 12089 12400
intro 12401
mp 12051 1960 12402
intro 12403
gen 12404
mp 12010 12033 12405
intro 12406
dne 12407
intro 12408
intro 12409
intro 12410
gen 12411
gen 12412
gen 12413
gen 12414
mp 629 11997 12415
intro 12416
mp 537 1960 1960
intro 12418
intro 12419
mp 545 1960 12420
intro 12421
dne 12422
mp 537 1960 12423
mp 543 1960 1960
intro 12425
intro 12426
mp 545 1960 12427
intro 12428
dne 12429
+ 589 17
= 12431 12034
imp 12432 89
all 12433
imp 12434 89
= 11249 17
imp 12436 89
all 12437
+ 596 117
+ 10699 132
= 12439 12440
imp 12441 89
all 12442
imp 12443 89
* 8 10663
+ 12445 117
= 12431 12446
spec 12442 8 1960
* 18 10694
+ 12449 132
= 7677 12450
* 5 10663
+ 12452 117
refl 589
law 12454
subst 2187 589 12453 1960 12455
* 17 10694
+ 12457 132
+ 12458 1
= 12459 12450
* 10694 5
= 1 12461
refl 11249
law 12463
subst 12462 11249 17 1960 12464
subst 1754 17 11249 12465 8163
+ 12458 12461
= 12467 1
* 1 6773
* 5 6773
+ 273 117
+ 12470 12471
+ 5 12472
+ 6764 12473
+ 12469 12474
+ 1 12475
= 1 12450
= 12450 1
+ 12470 273
+ 5 12479
+ 6764 12480
+ 12469 12481
+ 1 12482
+ 12483 117
* 272 589
* 5 12485
* 17 12485
+ 12487 8154
+ 17 12488
+ 914 12489
+ 12486 12490
+ 5 12491
+ 12492 132
= 12493 1
+ 12482 117
+ 1 12495
+ 12491 132
+ 5 12497
= 12498 8
= 12497 1
+ 12481 117
+ 12469 12501
+ 12490 132
+ 12486 12503
+ 12486 1
= 12504 12505
= 12503 1
+ 12480 117
+ 6764 12508
+ 12489 132
+ 914 12510
+ 914 1
= 12511 12512
= 12510 1
+ 12479 117
+ 5 12515
+ 12488 132
+ 17 12517
= 12518 25
+ 12488 1
+ 8154 1
+ 12487 12521
= 12520 12522
* 589 596
* 117 12524
+ 12525 5
+ 12526 1
+ 12525 8
= 12527 12528
all 12529
spec 23 12470 1960
spec 12530 273 12531
spec 12523 117 12532
refl 12516
law 12534
subst 12519 12515 12472 12533 12535
+ 12489 1
+ 17 12520
= 12537 12538
+ 117 8
= 164 12540
all 12541
spec 23 5 1960
spec 12542 12479 12543
spec 12539 117 12544
subst 12514 12516 12473 12536 12545
refl 12509
law 12547
subst 12513 12508 12473 12546 12548
+ 12490 1
+ 914 12537
= 12550 12551
+ 6260 5
+ 12553 1
+ 6260 8
= 12554 12555
all 12556
spec 23 6764 1960
spec 12557 12480 12558
spec 12552 117 12559
subst 12507 12509 12474 12549 12560
refl 12502
law 12562
subst 12506 12501 12474 12561 12563
+ 12491 1
+ 12486 12550
= 12565 12566
* 17 12524
+ 12568 5
+ 12569 1
+ 12568 8
= 12570 12571
all 12572
spec 23 12469 1960
spec 12573 12481 12574
spec 12567 117 12575
subst 12500 12502 12475 12564 12576
refl 12496
law 12578
subst 12499 12495 12475 12577 12579
+ 12492 1
+ 5 12565
= 12581 12582
spec 23 1 1960
spec 22 12482 12584
spec 12583 117 12585
subst 12494 12496 12476 12580 12586
= 12450 5952
= 12449 1
+ 6773 272
+ 51 12590
* 13 12591
+ 5 17
+ 12485 589
+ 51 12594
* 12593 12595
= 12596 1
+ 12469 6764
+ 1 12598
+ 12599 12480
+ 12486 914
+ 5 12601
+ 12602 12489
= 12603 1
+ 12598 12480
+ 1 12605
+ 12601 12489
+ 5 12607
= 12608 8
+ 12601 1
+ 12486 12512
= 12610 12611
spec 12573 6764 12574
spec 12612 12480 12613
refl 12606
law 12615
subst 12609 12605 12482 12614 12616
+ 12602 1
+ 5 12610
= 12618 12619
spec 22 12598 12584
spec 12620 12480 12621
subst 12604 12606 12483 12617 12622
* 1 12591
* 5 12591
+ 12624 12625
* 5 12595
* 17 12595
+ 12627 12628
= 12629 1
+ 12599 12625
+ 12602 12628
= 12632 12618
= 12628 1
* 5 51
* 5 12590
+ 12635 12636
* 17 51
* 17 12594
+ 12638 12639
= 12640 1
+ 5 12636
+ 17 12639
= 12643 25
+ 12485 1
* 17 12645
+ 12487 70
= 12646 12647
* 117 8
+ 153 331
= 12649 12650
all 12651
spec 74 5 1960
spec 12652 6773 12653
spec 12648 272 12654
refl 12642
law 12656
subst 12644 12636 12479 12655 12657
+ 1 12639
= 12640 12659
refl 12637
law 12661
subst 12660 12635 5 7389 12662
subst 12641 12642 12480 12658 12663
* 17 309
+ 12638 70
= 12665 12666
spec 12652 51 12653
spec 12667 12590 12668
subst 12634 12637 12480 12664 12669
refl 12631
law 12671
subst 12633 12625 12480 12670 12672
+ 1 12628
= 12629 12674
= 12627 1
* 1 12590
+ 52 12677
* 5 12594
+ 12635 12679
= 12680 1
+ 1 12677
+ 5 12679
= 12683 8
* 5 12645
+ 12486 59
= 12685 12686
spec 74 1 1960
spec 73 6773 12688
spec 12687 272 12689
refl 12682
law 12691
subst 12684 12677 12598 12690 12692
+ 1 12679
= 12680 12694
spec 53 1 1960
refl 12678
law 12697
subst 12695 52 1 12696 12698
subst 12681 12682 12599 12693 12699
* 5 309
+ 12635 59
= 12701 12702
spec 73 51 12688
spec 12703 12590 12704
subst 12676 12678 12599 12700 12705
refl 12626
law 12707
subst 12675 12624 12599 12706 12708
subst 12630 12631 12600 12673 12709
* 12593 1
+ 59 70
= 12711 12712
spec 80 1 1960
spec 79 5 12714
spec 12713 12591 12715
subst 12597 12626 12600 12710 12716
subst 12597 12600 12483 12623 12717
* 13 10663
* 12593 10694
= 12720 12711
= 10694 1
+ 12590 51
+ 12594 51
= 12724 1
+ 51 272
+ 6773 12726
+ 12485 309
+ 51 12645
= 12728 12729
+ 12524 8
+ 12524 1
+ 5 12732
= 12731 12733
all 12734
spec 34 6773 1960
spec 12735 51 12736
spec 12730 272 12737
+ 6773 7716
+ 589 51
+ 12485 12740
= 12741 12645
+ 1 589
= 1597 12743
spec 15 272 1960
spec 12744 51 12745
refl 12739
law 12747
subst 12742 7716 12726 12746 12748
+ 12594 1
+ 12485 1597
= 12750 12751
+ 12524 5
+ 12753 1
= 12754 12731
all 12755
spec 23 6773 1960
spec 12756 272 12757
spec 12752 51 12758
subst 12725 12739 12727 12749 12759
subst 12725 12727 12591 12738 12760
s 12590
= 1 12724
+ 12590 0
s 12764
+ 12594 0
s 12766
= 12767 198
add0 12590
law 12769
refl 12765
law 12771
subst 12768 12764 12590 12770 12772
addS 12590 0
law 12774
subst 12725 12765 12762 12773 12775
refl 12723
law 12777
subst 12763 12723 12762 12776 12778
= 10694 198
= 10693 1
* 5918 272
* 12726 589
= 12783 1
+ 272 6773
spec 12744 6773 12745
+ 12119 6773
* 51 589
+ 12788 12485
+ 1 12485
= 12789 12790
spec 56 272 1960
refl 12787
law 12793
subst 12791 12119 272 12792 12794
* 12726 1
+ 55 1273
= 12796 12797
spec 5944 132 5945
spec 12798 272 12799
subst 12784 12787 12785 12795 12800
subst 12784 12785 12590 12786 12801
= 10693 5338
= 640 1
= 1 7716
= 7716 1
= 7314 198
add0 132
law 12808
refl 5962
law 12810
subst 12807 5961 132 12809 12811
addS 132 0
law 12813
subst 12806 5962 638 12812 12814
refl 5956
law 12816
subst 12805 5956 638 12815 12817
subst 12804 5956 5918 7719 12818
refl 10662
law 12820
subst 12803 638 5918 12819 12821
subst 12781 12782 12590 12802 12822
refl 10663
law 12824
subst 12780 10662 12590 12823 12825
subst 12722 12762 12723 12779 12826
subst 12722 12723 12591 12761 12827
refl 12719
law 12829
subst 12721 10663 12591 12828 12830
= 12449 10699
spec 11979 1 11980
refl 12445
law 12834
subst 12832 8 13 12833 12835
subst 12589 12719 12592 12831 12836
subst 12589 12592 12483 12718 12837
refl 12446
law 12839
subst 12588 12445 12483 12838 12840
subst 12478 12484 12476 12587 12841
subst 12477 12446 12476 12842 12840
+ 12473 12599
+ 8154 132
+ 12487 12845
+ 17 12846
+ 12847 12602
= 12848 1
+ 6764 12472
+ 12469 12850
+ 1 12851
+ 5 12852
+ 914 12846
+ 12486 12854
+ 5 12855
+ 17 12856
= 12857 1
+ 5 12851
+ 1 12859
+ 17 12855
+ 5 12861
= 12862 8
= 12861 1
+ 5 12850
+ 12469 12865
+ 17 12854
+ 12486 12867
= 12868 12505
+ 17 12512
+ 914 25
= 12870 12871
+ 5 118
= 12540 12873
all 12874
spec 34 5 1960
spec 12875 6764 12876
spec 12872 12472 12877
refl 12866
law 12879
subst 12869 12865 12474 12878 12880
+ 17 12505
+ 12486 25
= 12882 12883
spec 12875 12469 12876
spec 12884 12850 12885
subst 12864 12866 12475 12881 12886
refl 12860
law 12888
subst 12863 12859 12475 12887 12889
spec 12875 1 12876
spec 32 12851 12891
subst 12858 12860 12476 12890 12892
+ 12472 12599
+ 5 12894
+ 12846 12602
+ 17 12896
= 12897 25
= 12896 1
+ 6764 12471
+ 12469 12900
+ 1 12901
+ 12470 12902
+ 914 12845
+ 12486 12904
+ 5 12905
+ 12487 12906
= 12907 1
+ 12470 12901
+ 1 12909
+ 12487 12905
+ 5 12911
= 12912 8
= 12911 1
+ 12470 12900
+ 12469 12915
+ 12487 12904
+ 12486 12917
= 12918 12505
+ 12487 12512
+ 12487 1
+ 914 12921
= 12920 12922
+ 12525 1
+ 5 12924
= 12528 12925
all 12926
spec 34 12470 1960
spec 12927 6764 12928
spec 12923 12471 12929
refl 12916
law 12931
subst 12919 12915 12850 12930 12932
+ 12487 12505
+ 12486 12921
= 12934 12935
spec 12927 12469 12928
spec 12936 12900 12937
subst 12914 12916 12851 12933 12938
refl 12910
law 12940
subst 12913 12909 12851 12939 12941
+ 12487 8
+ 5 12921
= 12943 12944
spec 12927 1 12928
spec 12945 12901 12946
subst 12908 12910 12852 12942 12947
+ 12471 12599
+ 12470 12949
+ 12845 12602
+ 12487 12951
= 12952 12921
= 12951 1
+ 6764 117
+ 12469 12955
+ 1 12956
+ 273 12957
+ 914 132
+ 12486 12959
+ 5 12960
+ 8154 12961
= 12962 1
+ 273 12956
+ 1 12964
+ 8154 12960
+ 5 12966
= 12967 8
= 12966 1
+ 273 12955
+ 12469 12970
+ 8154 12959
+ 12486 12972
= 12973 12505
+ 8154 12512
+ 914 12521
= 12975 12976
+ 8904 8
+ 8904 1
+ 5 12979
= 12978 12980
all 12981
spec 34 273 1960
spec 12982 6764 12983
spec 12977 117 12984
refl 12971
law 12986
subst 12974 12970 12900 12985 12987
+ 8154 12505
+ 12486 12521
= 12989 12990
spec 12982 12469 12983
spec 12991 12955 12992
subst 12969 12971 12901 12988 12993
refl 12965
law 12995
subst 12968 12964 12901 12994 12996
+ 8154 8
+ 5 12521
= 12998 12999
spec 12982 1 12983
spec 13000 12956 13001
subst 12963 12965 12902 12997 13002
+ 117 12599
+ 273 13004
+ 132 12602
+ 8154 13006
= 13007 12521
= 13006 1
+ 117 12598
+ 1 13010
+ 132 12601
+ 5 13012
= 13013 8
= 13012 1
+ 117 6764
+ 12469 13016
+ 132 914
+ 12486 13018
= 13019 12505
spec 5953 6764 5954
refl 13017
law 13022
subst 13020 13016 12955 13021 13023
+ 132 12505
+ 12486 133
= 13025 13026
+ 272 8
+ 5 1334
= 13028 13029
all 13030
spec 34 117 1960
spec 13031 12469 13032
spec 13027 6764 13033
subst 13015 13017 12956 13024 13034
refl 13011
law 13036
subst 13014 13010 12956 13035 13037
spec 13031 1 13032
spec 7710 12598 13039
subst 13009 13011 12957 13038 13040
refl 13005
law 13042
subst 13008 13004 12957 13041 13043
+ 12845 1
+ 8154 133
= 13045 13046
+ 8904 5
+ 13048 1
= 13049 12978
all 13050
spec 23 273 1960
spec 13051 117 13052
spec 13047 12599 13053
subst 12954 13005 12958 13044 13054
subst 12954 12958 12902 13003 13055
refl 12950
law 13057
subst 12953 12949 12902 13056 13058
+ 12846 1
+ 12487 13045
= 13060 13061
spec 12530 12471 12531
spec 13062 12599 13063
subst 12899 12950 12903 13059 13064
subst 12899 12903 12852 12948 13065
refl 12895
law 13067
subst 12898 12894 12852 13066 13068
+ 12847 1
+ 17 13060
= 13070 13071
spec 12542 12472 12543
spec 13072 12599 13073
subst 12849 12895 12853 13069 13074
subst 12849 12853 12476 12893 13075
+ 12473 11249
+ 12847 12461
= 13078 13070
= 12461 1
* 12591 1
* 12595 5
= 13082 1
* 12590 1
+ 55 13084
* 12594 5
+ 238 13086
= 13087 1
+ 1 13084
+ 5 13086
= 13090 8
= 13086 1
+ 6817 1273
* 12485 5
+ 13094 5086
= 13095 1
+ 12469 1273
+ 12486 5086
= 13098 12505
= 1648 5338
spec 66 272 1960
spec 13100 1 13101
refl 13097
law 13103
subst 13099 1273 6764 13102 13104
+ 1 5086
= 13095 13106
= 13094 1
* 132 6764
* 272 914
= 13110 1
* 3497 272
* 273 1
* 5 1273
= 13113 13114
spec 85 132 5438
spec 13115 272 13116
* 1418 272
* 5078 589
= 13119 5338
spec 6765 1 6766
refl 13118
law 13122
subst 13120 1418 3497 13121 13123
= 1 13119
spec 6881 1 6882
spec 6802 272 13126
subst 13125 13118 13109 13127 13123
subst 13111 13118 13112 13124 13128
subst 13111 13112 12469 13117 13129
* 272 5086
= 13131 1273
refl 6818
law 13133
subst 13132 1273 6764 13102 13134
* 12485 1
* 272 1648
= 13136 13137
spec 6881 272 6882
spec 13138 1 13139
subst 13108 6818 13109 13135 13140
subst 13108 13109 12469 13130 13141
refl 13093
law 13143
subst 13107 6817 12469 13142 13144
subst 13096 13097 12598 13105 13145
* 12594 1
+ 13136 1648
= 13147 13148
* 12753 1
* 12524 1
+ 13151 59
= 13150 13152
all 13153
spec 80 6773 1960
spec 13154 272 13155
spec 13149 1 13156
subst 13092 13093 12598 13146 13157
refl 13089
law 13159
subst 13091 13084 12598 13158 13160
+ 1 13086
= 13087 13162
refl 13085
law 13164
subst 13163 55 1 4947 13165
subst 13088 13089 12599 13161 13166
* 12595 1
+ 55 13147
= 13168 13169
spec 5944 12590 5945
spec 13170 1 13171
subst 13083 13085 12599 13167 13172
= 12461 64
subst 13174 10663 12591 12828 12464
subst 13080 13081 12599 13173 13175
refl 13077
law 13177
subst 13079 11249 12599 13176 13178
+ 1 12461
= 12467 13180
= 12458 1
= 12458 5952
= 12457 1
= 12457 70
refl 12452
law 13186
subst 13185 10663 12591 12828 13187
subst 13184 12625 12480 12670 13188
refl 12453
law 13190
subst 13183 12452 12480 13189 13191
subst 13182 12508 12473 12546 13192
+ 12453 11249
refl 13194
law 13195
subst 13181 12453 12473 13193 13196
subst 12468 13077 12844 13179 13197
subst 12468 12844 12476 13076 13198
subst 12468 12476 12446 12843 13199
subst 12460 11249 17 12466 13200
subst 12451 12453 589 12456 13201
mp 12447 12448 13202
intro 13203
mp 12444 1960 13204
intro 13205
gen 13206
mp 12438 1960 13207
intro 13208
dne 13209
mp 12435 1960 13210
intro 13211
gen 13212
mp 542 12430 13213
intro 13214
dne 13215
mp 556 12424 13216
intro 13217
intro 13218
intro 13219
gen 13220
gen 13221
gen 13222
gen 13223
gen 13224
mp 566 12417 13225
intro 13226
+ 6759 17
* 743 13228
+ 117 13229
= 13230 1
* 1 5765
* 1 6266
* 117 117
* 17 13234
* 1 13235
+ 17 6266
+ 5 13237
+ 13236 13238
+ 13233 13239
+ 13232 13240
+ 64 13241
* 5 13228
+ 13243 117
* 13244 638
+ 13245 17
= 1 13246
= 13246 1
+ 13236 13237
+ 13233 13249
+ 13232 13250
+ 64 13251
+ 13252 5
* 5 5770
* 132 132
* 117 13255
* 5 13256
+ 117 6769
+ 13257 13258
+ 6770 13259
+ 13254 13260
+ 5413 13261
+ 13262 17
= 13263 1
+ 13251 5
+ 64 13265
+ 13261 17
+ 5413 13267
+ 5413 1
= 13268 13269
= 13267 1
+ 13250 5
+ 13232 13272
+ 13260 17
+ 13254 13274
+ 13254 1
= 13275 13276
= 13274 1
+ 13249 5
+ 13233 13279
+ 13259 17
+ 6770 13281
+ 6770 1
= 13282 13283
= 13281 1
+ 13237 5
+ 13236 13286
+ 13258 17
+ 13257 13288
+ 13257 1
= 13289 13290
= 13288 1
+ 5 6266
+ 17 13293
+ 117 25
+ 17 118
= 13295 13296
spec 7711 5 7712
spec 13297 6266 13298
+ 6266 5
+ 17 13300
+ 6769 17
+ 117 13302
= 13303 118
+ 6769 1
+ 1 6769
= 13305 13306
spec 15 6266 1960
spec 13307 5 13308
refl 13301
law 13310
subst 13304 13300 13293 13309 13311
+ 13258 1
+ 117 13305
= 13313 13314
spec 7729 6266 7730
spec 13315 5 13316
subst 13292 13301 13294 13312 13317
subst 13292 13294 13238 13299 13318
refl 13287
law 13320
subst 13291 13286 13238 13319 13321
+ 13259 1
+ 13257 13313
= 13323 13324
* 272 272
* 132 13326
* 17 13327
+ 13328 5
+ 13329 1
+ 13328 8
= 13330 13331
all 13332
spec 23 13236 1960
spec 13333 13237 13334
spec 13325 5 13335
subst 13285 13287 13239 13322 13336
refl 13280
law 13338
subst 13284 13279 13239 13337 13339
+ 13260 1
+ 6770 13323
= 13341 13342
* 17 6773
+ 13344 5
+ 13345 1
+ 13344 8
= 13346 13347
all 13348
spec 23 13233 1960
spec 13349 13249 13350
spec 13343 5 13351
subst 13278 13280 13240 13340 13352
refl 13273
law 13354
subst 13277 13272 13240 13353 13355
+ 13261 1
+ 13254 13341
= 13357 13358
* 17 874
+ 13360 5
+ 13361 1
+ 13360 8
= 13362 13363
all 13364
spec 23 13232 1960
spec 13365 13250 13366
spec 13359 5 13367
subst 13271 13273 13241 13356 13368
refl 13266
law 13370
subst 13270 13265 13241 13369 13371
+ 13262 1
+ 5413 13357
= 13373 13374
+ 13300 1
+ 6266 8
= 13376 13377
all 13378
spec 23 64 1960
spec 13379 13251 13380
spec 13375 5 13381
subst 13264 13266 13242 13372 13382
= 13246 42
= 13245 1
+ 13233 17
+ 64 13386
* 13387 5916
+ 6770 117
+ 5413 13389
* 13390 5918
= 13391 1
+ 64 13232
+ 13393 13250
+ 5413 13254
+ 13395 1
+ 5413 13276
= 13396 13397
spec 13379 13232 13380
spec 13398 13250 13399
* 64 5916
* 13386 5916
+ 13401 13402
* 5413 5918
* 13389 5918
+ 13404 13405
= 13406 1
+ 13393 13402
+ 13395 13405
= 13409 13396
= 13405 1
+ 13233 13236
+ 13412 13237
+ 6770 13257
+ 13414 1
+ 6770 13290
= 13415 13416
spec 13349 13236 13350
spec 13417 13237 13418
* 13233 5916
* 17 5916
+ 13420 13421
* 6770 5918
* 117 5918
+ 13423 13424
= 13425 1
+ 13412 13421
+ 13414 13424
= 13428 13415
= 13424 1
+ 12638 6266
* 117 51
+ 13432 6769
= 13433 13306
spec 53 17 1960
refl 13431
law 13436
subst 13434 12638 17 13435 13437
* 117 309
+ 13432 331
= 13439 13440
* 132 8
+ 5039 1418
= 13442 13443
all 13444
spec 74 17 1960
spec 13445 51 13446
spec 13441 117 13447
subst 13430 13431 13237 13438 13448
refl 13427
law 13450
subst 13429 13421 13237 13449 13451
+ 1 13424
= 13425 13453
= 13423 1
* 13233 51
* 13233 117
+ 13456 13457
* 6770 51
* 6770 132
+ 13459 13460
= 13461 1
+ 13233 13457
+ 6770 13460
= 13464 13283
= 13460 1
* 6266 117
* 1 13467
* 6769 132
* 5 13469
= 13470 59
* 6769 1
* 117 1418
= 13472 13473
all 7599
spec 86 17 1960
spec 13475 117 13476
spec 13474 117 13477
refl 13468
law 13479
subst 13471 13467 13235 13478 13480
* 6770 1
* 5 13472
= 13482 13483
spec 85 6266 5438
spec 13484 117 13485
subst 13466 13468 13236 13481 13486
refl 13463
law 13488
subst 13465 13457 13236 13487 13489
+ 1 13460
= 13461 13491
spec 53 13233 1960
refl 13458
law 13494
subst 13492 13456 13233 13493 13495
subst 13462 13463 13412 13490 13496
* 6770 309
+ 13459 13482
= 13498 13499
* 13344 8
* 13344 5
* 13344 1
+ 13502 13503
= 13501 13504
all 13505
spec 74 13233 1960
spec 13506 51 13507
spec 13500 117 13508
subst 13455 13458 13412 13497 13509
refl 13422
law 13511
subst 13454 13420 13412 13510 13512
subst 13426 13427 13413 13452 13513
* 13389 1
+ 13482 331
= 13515 13516
* 13345 1
+ 13503 59
= 13518 13519
all 13520
spec 80 13233 1960
spec 13521 17 13522
spec 13517 5916 13523
subst 13411 13422 13413 13514 13524
subst 13411 13413 13250 13419 13525
refl 13408
law 13527
subst 13410 13402 13250 13526 13528
+ 1 13405
= 13406 13530
= 13404 1
* 64 51
* 64 117
+ 13533 13534
* 5413 51
* 5413 132
+ 13536 13537
= 13538 1
+ 64 13534
+ 5413 13537
= 13541 13269
* 5413 1
* 5 70
= 13543 13544
spec 85 5 5438
spec 13545 117 13546
refl 13540
law 13548
subst 13542 13534 13232 13547 13549
+ 1 13537
= 13538 13551
spec 53 64 1960
refl 13535
law 13554
subst 13552 13533 64 13553 13555
subst 13539 13540 13393 13550 13556
* 5413 309
+ 13536 13543
= 13558 13559
* 6266 8
* 6266 5
* 6266 1
+ 13562 13563
= 13561 13564
all 13565
spec 74 64 1960
spec 13566 51 13567
spec 13560 117 13568
subst 13532 13535 13393 13557 13569
refl 13403
law 13571
subst 13531 13401 13393 13570 13572
subst 13407 13408 13394 13529 13573
* 13390 1
+ 13543 13515
= 13575 13576
* 13300 1
+ 13563 59
= 13578 13579
all 13580
spec 80 64 1960
spec 13581 13386 13582
spec 13577 5916 13583
subst 13392 13403 13394 13574 13584
subst 13392 13394 13252 13400 13585
* 13387 376
* 13390 638
= 13588 13575
refl 13587
law 13590
subst 13589 376 5916 5975 13591
* 1 638
= 13245 13593
= 13244 1
+ 64 13233
+ 13596 17
+ 5413 6770
+ 13598 1
+ 5413 13283
= 13599 13600
spec 13379 13233 13380
spec 13601 17 13602
= 13244 7677
= 13243 1
* 1 13293
* 5 25
+ 5413 59
= 13607 13608
spec 73 5 12688
spec 13609 6266 13610
= 13243 59
= 13228 1
= 13228 42
spec 5777 17 5778
refl 522
law 13616
subst 13614 426 6266 13615 13617
subst 13613 13300 13293 13309 13618
refl 525
law 13620
subst 13612 522 13293 13619 13621
subst 13605 13606 13596 13611 13622
refl 526
law 13624
subst 13604 525 13596 13623 13625
subst 13595 13597 13387 13603 13626
refl 527
law 13628
subst 13594 526 13387 13627 13629
subst 13385 13587 13388 13592 13630
subst 13385 13388 13252 13586 13631
refl 528
law 13633
subst 13384 527 13252 13632 13634
subst 13248 13253 13242 13383 13635
subst 13247 528 13242 13636 13634
+ 13236 13293
+ 13233 13638
+ 13232 13639
+ 64 13640
+ 17 13641
+ 17 6769
+ 13257 13643
+ 6770 13644
+ 13254 13645
+ 5413 13646
+ 117 13647
= 13648 1
+ 17 13640
+ 64 13650
+ 117 13646
+ 5413 13652
= 13653 13269
= 13652 1
+ 17 13639
+ 13232 13656
+ 117 13645
+ 13254 13658
= 13659 13276
= 13658 1
+ 17 13638
+ 13233 13662
+ 117 13644
+ 6770 13664
= 13665 13283
= 13664 1
+ 13236 13294
+ 117 13643
+ 13257 13669
= 13670 13290
refl 13668
law 13672
subst 13671 13294 13238 13299 13673
+ 117 13290
+ 13257 118
= 13675 13676
spec 7711 13236 7712
spec 13677 13293 13678
subst 13667 13668 13239 13674 13679
refl 13663
law 13681
subst 13666 13662 13239 13680 13682
+ 117 13283
+ 6770 118
= 13684 13685
spec 7711 13233 7712
spec 13686 13638 13687
subst 13661 13663 13240 13683 13688
refl 13657
law 13690
subst 13660 13656 13240 13689 13691
+ 117 13276
+ 13254 118
= 13693 13694
spec 7711 13232 7712
spec 13695 13639 13696
subst 13655 13657 13241 13692 13697
refl 13651
law 13699
subst 13654 13650 13241 13698 13700
+ 117 13269
+ 5413 118
= 13702 13703
spec 7711 64 7712
spec 13704 13640 13705
subst 13649 13651 13242 13701 13706
= 13230 118
= 13229 1
+ 1 1035
+ 51 13710
* 13711 13293
+ 5 6776
+ 51 13713
* 13714 13643
= 13715 1
+ 13232 13412
+ 64 13717
+ 13293 13718
+ 13254 13414
+ 5413 13720
+ 13643 13721
= 13722 1
+ 13236 6266
+ 13233 13724
+ 13232 13725
+ 64 13726
+ 5 13727
+ 13257 6769
+ 6770 13729
+ 13254 13730
+ 5413 13731
+ 17 13732
= 13733 1
+ 5 13726
+ 64 13735
+ 17 13731
+ 5413 13737
= 13738 13269
= 13737 1
+ 5 13725
+ 13232 13741
+ 17 13730
+ 13254 13743
= 13744 13276
= 13743 1
+ 5 13724
+ 13233 13747
+ 17 13729
+ 6770 13749
= 13750 13283
+ 17 13290
+ 13257 25
= 13752 13753
spec 12875 13236 12876
spec 13754 6266 13755
refl 13748
law 13757
subst 13751 13747 13638 13756 13758
+ 17 13283
+ 6770 25
= 13760 13761
spec 12875 13233 12876
spec 13762 13724 13763
subst 13746 13748 13639 13759 13764
refl 13742
law 13766
subst 13745 13741 13639 13765 13767
+ 17 13276
+ 13254 25
= 13769 13770
spec 12875 13232 12876
spec 13771 13725 13772
subst 13740 13742 13640 13768 13773
refl 13736
law 13775
subst 13739 13735 13640 13774 13776
+ 17 13269
+ 5413 25
= 13778 13779
spec 12875 64 12876
spec 13780 13726 13781
subst 13734 13736 13641 13777 13782
+ 6266 13718
+ 5 13784
+ 6769 13721
+ 17 13786
= 13787 25
= 13786 1
+ 6266 13717
+ 64 13790
+ 6769 13720
+ 5413 13792
= 13793 13269
= 13792 1
+ 6266 13412
+ 13232 13796
+ 6769 13414
+ 13254 13798
= 13799 13276
= 13798 1
+ 6266 13236
+ 13233 13802
+ 6769 13257
+ 6770 13804
= 13805 13283
spec 13307 13236 13308
refl 13803
law 13808
subst 13806 13802 13724 13807 13809
+ 6769 13283
+ 6770 13305
= 13811 13812
+ 6773 8
+ 6773 1
+ 5 13815
= 13814 13816
all 13817
spec 34 6266 1960
spec 13818 13233 13819
spec 13813 13236 13820
subst 13801 13803 13725 13810 13821
refl 13797
law 13823
subst 13800 13796 13725 13822 13824
+ 6769 13276
+ 13254 13305
= 13826 13827
spec 13818 13232 13819
spec 13828 13412 13829
subst 13795 13797 13726 13825 13830
refl 13791
law 13832
subst 13794 13790 13726 13831 13833
+ 6769 13269
+ 5413 13305
= 13835 13836
spec 13818 64 13819
spec 13837 13717 13838
subst 13789 13791 13727 13834 13839
refl 13785
law 13841
subst 13788 13784 13727 13840 13842
+ 13643 1
+ 17 13305
= 13844 13845
spec 12542 6266 12543
spec 13846 13718 13847
subst 13723 13785 13728 13843 13848
subst 13723 13728 13641 13783 13849
* 51 13293
* 13710 13293
+ 13851 13852
* 51 13643
* 13713 13643
+ 13854 13855
= 13856 1
+ 13293 13852
+ 13643 13855
= 13859 13844
= 13855 1
+ 13232 13236
+ 13596 13862
+ 13254 13257
+ 13598 13864
= 13865 1
+ 13233 13862
+ 64 13867
+ 6770 13864
+ 5413 13869
= 13870 13269
+ 6770 13276
+ 13254 13283
= 13872 13873
+ 13344 1
+ 5 13875
= 13347 13876
all 13877
spec 34 13233 1960
spec 13878 13232 13879
spec 13874 13236 13880
refl 13868
law 13882
subst 13871 13867 13717 13881 13883
spec 13601 13862 13602
subst 13866 13868 13718 13884 13885
* 1035 13293
+ 13606 13887
* 5 13643
* 6776 13643
+ 13889 13890
= 13891 1
+ 13596 13887
+ 13598 13890
= 13894 13599
= 13890 1
* 1035 5
* 1035 6266
+ 13897 13898
* 6776 17
* 6776 6769
+ 13900 13901
= 13902 1
+ 13232 13898
+ 13254 13901
= 13905 13276
= 13901 1
* 117 6266
* 1 13908
* 132 6769
* 5 13910
= 13911 59
= 13910 1
* 426 117
* 6759 132
= 13915 3497
refl 13914
law 13917
subst 13916 426 6266 13615 13918
= 1 13915
* 6759 1
* 132 331
= 13921 13922
spec 6803 17 6804
spec 13923 117 13924
subst 13920 13914 13908 13925 13918
subst 13913 13914 13467 13919 13926
subst 13913 13467 13235 13478 13927
refl 13909
law 13929
subst 13912 13908 13235 13928 13930
spec 7590 6266 7591
subst 13907 13909 13236 13931 13932
refl 13904
law 13934
subst 13906 13898 13236 13933 13935
+ 1 13901
= 13902 13937
= 13900 1
* 1 153
* 5 151
= 13941 59
refl 13940
law 13943
subst 13942 153 5765 5779 13944
spec 7590 5 7591
subst 13939 13940 13232 13945 13946
refl 13899
law 13948
subst 13938 13897 13232 13947 13949
subst 13903 13904 13862 13936 13950
* 6776 25
+ 13900 7588
= 13952 13953
* 6778 8
* 6778 5
* 6778 1
+ 13956 13957
= 13955 13958
all 13959
spec 74 1035 1960
spec 13960 5 13961
spec 13954 6266 13962
subst 13896 13899 13862 13951 13963
refl 13893
law 13965
subst 13895 13887 13862 13964 13966
+ 1 13890
= 13891 13968
refl 13888
law 13970
subst 13969 13606 13596 13611 13971
subst 13892 13893 13863 13967 13972
* 13713 1
+ 59 7588
= 13974 13975
spec 79 1035 12714
spec 13976 13293 13977
subst 13861 13888 13863 13973 13978
subst 13861 13863 13718 13886 13979
refl 13858
law 13981
subst 13860 13852 13718 13980 13982
+ 1 13855
= 13856 13984
= 13854 1
* 51 6266
+ 238 13987
* 51 6769
+ 4983 13989
= 13990 1
+ 5 13987
+ 17 13989
= 13993 25
spec 56 6266 1960
refl 13992
law 13996
subst 13994 13987 6266 13995 13997
+ 1 13989
= 13990 13999
refl 13988
law 14001
subst 14000 238 5 5932 14002
subst 13991 13992 13293 13998 14003
* 51 25
+ 4983 55
= 14005 14006
* 51 8
+ 238 55
= 14008 14009
all 14010
spec 74 51 1960
spec 14011 5 14012
spec 14007 6266 14013
subst 13986 13988 13293 14004 14014
refl 13853
law 14016
subst 13985 13851 13293 14015 14017
subst 13857 13858 13719 13983 14018
* 13714 1
+ 55 13974
= 14020 14021
spec 5944 13710 5945
spec 14022 13293 14023
subst 13716 13853 13719 14019 14024
subst 13716 13719 13641 13850 14025
* 13711 522
* 13714 13228
= 14028 14020
refl 14027
law 14030
subst 14029 522 13293 13619 14031
* 1 13228
= 13229 14033
= 743 1
+ 13710 51
+ 13713 51
= 14037 1
+ 51 1035
+ 1 14039
+ 5 309
+ 51 8
= 14041 14042
spec 34 1 1960
spec 33 51 14044
spec 14043 1035 14045
+ 1035 51
+ 1 14047
+ 6776 51
+ 5 14049
= 14050 8
+ 6776 1
+ 1 6776
= 14052 14053
spec 15 1035 1960
spec 14054 51 14055
refl 14048
law 14057
subst 14051 14047 14039 14056 14058
+ 13713 1
+ 5 14052
= 14060 14061
spec 22 1035 12584
spec 14062 51 14063
subst 14038 14048 14040 14059 14064
subst 14038 14040 13711 14046 14065
s 13710
= 1 14037
+ 13710 0
s 14069
+ 13713 0
s 14071
= 14072 198
add0 13710
law 14074
refl 14070
law 14076
subst 14073 14069 13710 14075 14077
addS 13710 0
law 14079
subst 14038 14070 14067 14078 14080
refl 14036
law 14082
subst 14068 14036 14067 14081 14083
= 743 198
= 645 1
* 5916 1
* 5918 5
= 14088 1
+ 55 331
+ 238 5039
= 14091 1
+ 1 331
+ 5 5039
= 14094 8
refl 14093
law 14096
subst 14095 331 1035 7594 14097
+ 1 5039
= 14091 14099
refl 14090
law 14101
subst 14100 55 1 4947 14102
subst 14092 14093 13710 14098 14103
spec 5939 1 5946
subst 14089 14090 13710 14104 14105
= 645 64
refl 381
law 14108
subst 14107 376 5916 5975 14109
subst 14086 14087 13710 14106 14110
refl 521
law 14112
subst 14085 381 13710 14111 14113
subst 14035 14067 14036 14084 14114
subst 14035 14036 13711 14066 14115
refl 523
law 14117
subst 14034 521 13711 14116 14118
subst 13709 14027 13712 14032 14119
subst 13709 13712 13641 14026 14120
refl 524
law 14122
subst 13708 523 13641 14121 14123
subst 13231 13642 13242 13707 14124
subst 13231 13242 528 13637 14125
gen 14126
gen 14127
gen 14128
gen 14129
mp 533 13227 14130
intro 14131
imp 500 12006
all 14133
imp 14134 89
all 14135
imp 14136 89
imp 209 14137
all 14138
spec 14138 1 1960
mp 97 14140 5144
intro 14141
imp 380 12006
all 14143
imp 14144 89
all 14145
imp 14146 89
imp 456 14147
imp 14138 14148
all 14149
imp 4837 511
all 14151
imp 14152 89
all 14153
imp 14154 89
imp 102 14155
ind 14138
* 6 117
s 14158
* 14159 1
* 258 0
s 14161
= 14160 14162
imp 14163 89
all 14164
imp 14165 89
imp 4837 14166
all 14167
spec 14153 0 1960
mp 14168 14169 4865
intro 14170
intro 14171
mp 14156 14157 14172
spec 11208 5 11209
mp 107 14174 11211
mp 456 14175 1960
mp 209 1960 14176
= 7 638
imp 14178 89
all 14179
imp 14180 89
* 10694 17
s 14182
= 12016 14183
imp 14184 89
all 14185
imp 14186 89
imp 14181 14187
all 14188
imp 14189 89
all 14190
imp 14191 89
* 461 5
= 14193 12212
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
all 14198
= 118 117
imp 14200 89
all 14201
imp 14202 89
* 591 5
= 14204 12223
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
imp 5661 14211
imp 12151 14212
imp 10692 14213
imp 10689 14214
imp 10247 1858
imp 322 14216
all 14217
* 762 5
s 12248
= 14219 14220
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 456 14227
imp 10819 14228
imp 14218 14229
imp 10738 14230
all 14231
= 309 596
imp 14233 89
all 14234
imp 14235 89
imp 441 2186
imp 322 14237
all 14238
* 795 5
* 9961 1
s 14241
= 14240 14242
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
imp 456 14249
imp 452 14250
imp 14239 14251
imp 14236 14252
all 14253
all 14254
spec 477 117 1960
spec 14255 17 14256
spec 14232 17 14257
spec 14215 5 14258
mp 437 14259 1960
mp 448 14260 1960
spec 97 17 1960
mp 14203 14261 14262
mp 817 14263 1960
= 7 640
imp 14265 89
all 14266
imp 14267 89
* 12353 17
s 14269
= 12385 14270
imp 14271 89
all 14272
imp 14273 89
imp 14268 14274
all 14275
imp 14276 89
all 14277
imp 14278 89
= 7 866
imp 14280 89
all 14281
imp 14282 89
* 10959 1
* 10990 17
s 14285
= 14284 14286
imp 14287 89
all 14288
imp 14289 89
imp 14283 14290
all 14291
imp 14292 89
all 14293
imp 14294 89
* 132 14270
+ 14296 17
* 12353 14297
s 14298
= 12385 14299
imp 14300 89
all 14301
imp 14302 89
imp 14268 14303
all 14304
* 17 12212
+ 14306 1
spec 14293 14307 1960
* 795 1
= 14309 5
imp 14310 89
all 14311
imp 14312 89
s 12461
* 12065 14314
* 117 14314
+ 14316 5
* 10694 14317
s 14318
= 1 14299
* 12353 1
s 14321
* 132 14322
+ 14323 1
* 12353 14324
s 14325
* 12355 14322
= 14326 14327
* 10990 1
s 14329
* 5 14330
+ 14331 1
* 10990 14332
s 14333
* 10990 5
s 14335
* 14336 14330
= 14334 14337
all 14338
spec 488 10694 1960
spec 14339 117 14340
spec 14328 5 14341
refl 14319
law 14343
subst 14320 14319 14315 14342 14344
imp 1761 89
* 12355 14270
= 12385 14347
imp 14348 89
all 14349
imp 14350 89
* 10990 272
s 14352
= 14309 14353
imp 14354 89
all 14355
imp 14356 89
* 14353 5
= 14309 14358
imp 14359 89
all 14360
imp 14361 89
imp 14357 14362
= 12305 17
imp 14364 89
all 14365
imp 14366 89
= 12305 69
imp 14368 89
all 14369
imp 14370 89
imp 14367 14371
all 14372
* 198 589
s 14374
spec 342 14375 1960
spec 14373 12065 14376
spec 14363 14314 14377
= 14284 14353
imp 14379 89
all 14380
imp 14381 89
imp 12382 14382
spec 14383 1 1960
spec 214 132 11953
spec 345 1 1960
spec 344 132 14386
mp 14268 14387 1960
mp 3822 14385 14388
mp 14346 14389 1960
mp 5113 14384 14390
mp 12389 14378 14391
mp 14351 1960 14392
intro 14393
* 10990 117
s 14395
* 14353 14396
= 14284 14397
imp 14398 89
all 14399
imp 14400 89
subst 2870 1 132 1960 2942
* 866 767
s 14403
* 14404 1
= 14405 5
imp 14406 89
all 14407
imp 14408 89
* 14314 12065
= 1 14347
* 12355 1
* 1 12355
= 14412 14413
spec 66 12065 1960
spec 14414 14314 14415
refl 14315
law 14417
subst 14411 14315 14410 14416 14418
* 9931 1
= 14420 14270
imp 14421 89
all 14422
imp 14423 89
= 14405 14396
imp 14425 89
all 14426
imp 14427 89
* 14396 5
= 14405 14429
imp 14430 89
all 14431
imp 14432 89
imp 14428 14433
* 1286 800
s 14435
* 14436 1
= 14437 17
imp 14438 89
all 14439
imp 14440 89
= 14437 69
imp 14442 89
all 14443
imp 14444 89
imp 14441 14445
all 14446
spec 342 9902 1960
spec 14447 14314 14448
spec 14434 12065 14449
* 9902 17
= 14451 14314
spec 14422 17 1960
mp 14452 14453 1960
intro 14454
mp 14424 14450 14455
subst 14409 14410 14315 14419 14456
subst 14401 132 1 14402 14457
mp 14351 1960 14458
intro 14459
mp 14346 14394 14460
intro 14461
dne 14462
subst 14313 14315 14319 14345 14463
intro 14464
gen 14465
mp 14305 14308 14466
intro 14467
mp 14295 1960 14468
intro 14469
gen 14470
mp 14196 1960 14471
intro 14472
dne 14473
mp 14279 1960 14474
intro 14475
gen 14476
mp 14199 14264 14477
intro 14478
dne 14479
mp 14192 1960 14480
intro 14481
gen 14482
mp 14136 14177 14483
intro 14484
dne 14485
intro 14486
intro 14487
gen 14488
mp 14150 14173 14489
mp 14139 14142 14490
intro 14491
intro 14492
gen 14493
gen 14494
mp 520 14132 14495
intro 14496
* 17 5731
+ 14498 5
* 117 14499
s 14500
= 14501 1
* 17 17
* 5 14503
* 1 14504
+ 1369 5413
+ 14505 14506
+ 51 14507
s 426
* 14509 5731
= 1 14510
= 14510 1
+ 51 5413
+ 51 1369
* 14513 14514
+ 51 6266
* 14516 5766
= 14517 1
+ 14505 5413
+ 14514 14519
* 5 13235
+ 14521 6266
+ 5766 14522
= 14523 1
+ 1369 14519
+ 51 14525
+ 5765 14522
+ 51 14527
= 14528 309
+ 14521 1
+ 5765 14530
+ 5765 1
+ 14521 14532
= 14531 14533
+ 5770 8
+ 5 5771
= 14535 14536
all 14537
spec 34 1369 1960
spec 14538 14505 14539
spec 14534 5413 14540
refl 14526
law 14542
subst 14529 14525 14507 14541 14543
+ 5766 1
+ 51 14532
= 14545 14546
+ 5940 1
= 14548 14042
all 14549
spec 23 51 1960
spec 14550 1369 14551
spec 14547 14519 14552
subst 14524 14526 14508 14544 14553
* 51 14514
* 5413 14514
+ 14555 14556
* 51 5766
* 6266 5766
+ 14558 14559
= 14560 1
+ 14514 14556
+ 5766 14559
= 14563 14545
= 14559 1
+ 5413 14505
+ 6266 1
+ 1 6266
= 14567 14568
spec 15 5413 1960
spec 14569 14505 14570
* 5413 1369
+ 13536 14572
* 6266 51
* 6266 5765
+ 14574 14575
= 14576 1
+ 5413 14572
+ 6266 14575
= 14579 14567
= 14575 1
* 1 14503
* 5 14582
* 5 13234
* 17 14584
= 14585 1
* 64 14503
spec 13545 14503 13546
* 59 14503
* 69 13234
* 1 13234
= 14590 14591
= 70 1369
spec 66 5 1960
spec 14593 1 14594
refl 14589
law 14596
subst 14592 59 64 14595 14597
= 1 14590
spec 6788 1 6789
spec 84 14503 14600
subst 14599 14589 14583 14601 14597
subst 14586 14589 14587 14598 14602
subst 14586 14587 14505 14588 14603
* 17 1369
* 5 14605
* 117 5765
* 17 14607
= 14608 70
= 14607 1
* 1369 17
* 5765 1
* 5 331
= 14612 14613
spec 85 17 5438
spec 14614 17 14615
* 70 17
* 153 117
= 14618 1035
= 331 1035
spec 66 17 1960
spec 14620 1 14621
refl 14617
law 14623
subst 14619 70 1369 14622 14624
= 1 14618
spec 13475 1 13476
spec 6787 17 14627
subst 14626 14617 14605 14628 14624
subst 14610 14617 14611 14625 14629
subst 14610 14611 14582 14616 14630
refl 14606
law 14632
subst 14609 14605 14582 14631 14633
* 17 331
= 13563 14635
spec 6788 17 6789
spec 14636 1369 14637
subst 14581 14606 14583 14634 14638
subst 14581 14583 14505 14604 14639
refl 14578
law 14641
subst 14580 14572 14505 14640 14642
+ 1 14575
= 14576 14644
spec 53 5413 1960
refl 14573
law 14647
subst 14645 13536 5413 14646 14648
subst 14577 14578 14566 14643 14649
* 6266 309
+ 14574 13563
= 14651 14652
* 6769 8
+ 6772 13472
= 14654 14655
all 14656
spec 74 5413 1960
spec 14657 51 14658
spec 14653 1369 14659
subst 14565 14573 14566 14650 14660
subst 14565 14566 14519 14571 14661
refl 14562
law 14663
subst 14564 14556 14519 14662 14664
+ 1 14559
= 14560 14666
= 14558 1
* 51 51
* 51 1369
+ 14669 14670
* 51 5765
+ 14669 14672
= 14673 1
+ 51 14670
+ 51 14672
= 14676 309
spec 56 1369 1960
refl 14675
law 14679
subst 14677 14670 1369 14678 14680
+ 1 14672
= 14673 14682
spec 56 51 1960
refl 14671
law 14685
subst 14683 14669 51 14684 14686
subst 14674 14675 14514 14681 14687
* 51 309
+ 14669 55
= 14689 14690
spec 14011 51 14012
spec 14691 1369 14692
subst 14668 14671 14514 14688 14693
refl 14557
law 14695
subst 14667 14555 14514 14694 14696
subst 14561 14562 14520 14665 14697
* 14516 1
+ 55 13563
= 14699 14700
spec 5944 5413 5945
spec 14701 14514 14702
subst 14518 14557 14520 14698 14703
subst 14518 14520 14508 14554 14704
* 14513 479
* 14516 5731
= 14707 14699
= 5731 1
+ 1369 51
+ 1 5765
= 14532 14711
spec 15 1369 1960
spec 14712 51 14713
s 1369
= 1 5769
= 5769 1
+ 1369 0
s 14718
= 5790 198
add0 1369
law 14721
refl 14719
law 14723
subst 14720 14718 1369 14722 14724
addS 1369 0
law 14726
subst 14717 14719 14715 14725 14727
refl 14710
law 14729
subst 14716 14710 14715 14728 14730
= 5731 198
refl 479
law 14733
subst 14732 70 1369 14622 14734
subst 14709 14715 14710 14731 14735
subst 14709 14710 14514 14714 14736
refl 14706
law 14738
subst 14708 479 14514 14737 14739
* 1 5731
= 14510 14741
= 14509 1
+ 5413 51
spec 14569 51 14570
s 5413
+ 6266 51
= 1 14747
= 14747 1
+ 5413 0
s 14750
+ 6266 0
s 14752
= 14753 198
add0 5413
law 14755
refl 14751
law 14757
subst 14754 14750 5413 14756 14758
addS 5413 0
law 14760
subst 14749 14751 14746 14759 14761
refl 14744
law 14763
subst 14748 14744 14746 14762 14764
= 14509 198
spec 14620 5 14621
refl 484
law 14768
subst 14766 69 5413 14767 14769
subst 14743 14746 14744 14765 14770
subst 14743 14744 14513 14745 14771
refl 485
law 14773
subst 14742 484 14513 14772 14774
subst 14512 14706 14515 14740 14775
subst 14512 14515 14508 14705 14776
subst 14511 485 14508 14777 14774
+ 14507 51
+ 5765 6266
+ 14521 14780
+ 14781 51
= 14782 1
+ 51 14506
+ 14505 14784
+ 14521 309
+ 51 14530
= 14786 14787
* 17 13256
+ 14789 8
+ 14789 1
+ 5 14791
= 14790 14792
all 14793
spec 34 14505 1960
spec 14794 51 14795
spec 14788 14506 14796
+ 14506 51
+ 14505 14798
+ 14780 51
+ 14521 14800
= 14801 14530
= 14800 1
+ 1369 14513
+ 5765 309
= 14805 14546
spec 14538 51 14539
spec 14806 5413 14807
+ 1369 14744
+ 5765 14747
= 14810 14532
refl 14809
law 14812
subst 14811 14744 14513 14745 14813
+ 14780 1
+ 5765 14567
= 14815 14816
+ 5770 5
+ 14818 1
= 14819 14535
all 14820
spec 23 1369 1960
spec 14821 5413 14822
spec 14817 51 14823
subst 14803 14809 14804 14814 14824
subst 14803 14804 14784 14808 14825
refl 14799
law 14827
subst 14802 14798 14784 14826 14828
+ 14781 1
+ 14521 14815
= 14830 14831
+ 14789 5
+ 14833 1
= 14834 14790
all 14835
spec 23 14505 1960
spec 14836 14506 14837
spec 14832 51 14838
subst 14783 14799 14785 14829 14839
subst 14783 14785 14508 14797 14840
s 14507
= 1 14782
+ 14507 0
s 14844
+ 14781 0
s 14846
= 14847 198
add0 14507
law 14849
refl 14845
law 14851
subst 14848 14844 14507 14850 14852
addS 14507 0
law 14854
subst 14783 14845 14842 14853 14855
refl 14779
law 14857
subst 14843 14779 14842 14856 14858
= 14501 198
= 14500 1
* 1 5413
+ 14862 5
+ 1 14863
* 17 14864
* 5 6266
+ 14866 17
+ 5 14867
* 117 14868
= 14869 1
* 17 14863
+ 70 14871
* 117 14867
+ 153 14873
= 14874 1
+ 1369 14871
+ 5765 14873
= 14877 14532
= 14873 1
* 17 14862
+ 14880 69
* 117 14866
+ 14882 426
= 14883 1
+ 14505 69
+ 14521 426
= 14886 14530
refl 14885
law 14888
subst 14887 69 5413 14767 14889
+ 1 426
= 14883 14891
= 14882 1
* 17 5413
* 1 14894
* 5 13908
= 14896 59
= 13908 1
* 5413 17
spec 14636 17 14637
* 69 17
= 13914 1035
refl 14901
law 14903
subst 14902 69 5413 14767 14904
= 1 13914
* 117 70
= 1225 14907
spec 13475 5 13476
spec 14908 17 14909
subst 14906 14901 14894 14910 14904
subst 14898 14901 14899 14905 14911
subst 14898 14899 14504 14900 14912
refl 14895
law 14914
subst 14897 14894 14504 14913 14915
* 1369 5413
spec 14614 5413 14615
* 70 5413
* 153 6266
= 14920 13233
refl 14919
law 14922
subst 14921 70 1369 14622 14923
= 1 14920
spec 6787 5413 14627
subst 14925 14919 14880 14926 14923
subst 14893 14919 14917 14924 14927
subst 14893 14917 14895 14918 14928
subst 14893 14895 14505 14916 14929
refl 14881
law 14931
subst 14892 14880 14505 14930 14932
subst 14884 14885 14519 14890 14933
+ 14866 1
* 117 14935
+ 14882 331
= 14936 14937
spec 13445 14862 13446
spec 14938 5 14939
subst 14879 14881 14519 14934 14940
refl 14876
law 14942
subst 14878 14871 14519 14941 14943
+ 1 14873
= 14874 14945
refl 14872
law 14947
subst 14946 70 1369 14622 14948
subst 14875 14876 14525 14944 14949
spec 13445 1 13446
spec 12651 14863 14951
subst 14870 14872 14525 14950 14952
subst 14870 14525 14507 14541 14953
= 14500 331
= 14499 1
+ 14863 1
+ 14867 5
= 14958 1
+ 14862 13
+ 14866 8
+ 5 14935
= 14961 14962
* 17 6769
+ 14964 8
+ 14964 1
+ 5 14966
= 14965 14967
all 14968
spec 34 14862 1960
spec 14969 1 14970
spec 14963 5 14971
+ 14862 8
+ 14866 18
= 14974 14935
refl 14973
law 14976
subst 14975 8 13 12833 14977
+ 14867 1
+ 14866 25
= 14979 14980
+ 14964 5
+ 14982 1
= 14983 14965
all 14984
spec 23 14862 1960
spec 14985 5 14986
spec 14981 1 14987
subst 14959 14973 14960 14978 14988
subst 14959 14960 14864 14972 14989
= 14499 13
= 14498 1
* 5 14514
* 17 5766
= 14994 1
+ 5 14862
spec 11979 14862 11980
* 5 1369
+ 12635 14998
* 17 5765
+ 12638 15000
= 15001 1
+ 5 14998
+ 17 15000
= 15004 25
= 15000 1
* 64 17
spec 13545 17 13546
* 59 17
* 69 117
= 15010 1035
refl 15009
law 15012
subst 15011 59 64 14595 15013
= 1 15010
spec 84 17 14600
subst 15015 15009 14998 15016 15013
subst 15006 15009 15007 15014 15017
subst 15006 15007 14862 15008 15018
refl 15003
law 15020
subst 15005 14998 14862 15019 15021
+ 1 15000
= 15001 15023
refl 14999
law 15025
subst 15024 12635 5 7389 15026
subst 15002 15003 14996 15022 15027
spec 12667 1369 12668
subst 14995 14999 14996 15028 15029
subst 14995 14996 14863 14997 15030
= 14498 70
refl 480
law 15033
subst 15032 479 14514 14737 15034
subst 14992 14993 14863 15031 15035
refl 481
law 15037
subst 14991 480 14863 15036 15038
subst 14956 14957 14864 14990 15039
refl 482
law 15041
subst 14955 481 14864 15040 15042
subst 14861 14865 14507 14954 15043
refl 483
law 15045
subst 14860 482 14507 15044 15046
subst 14502 14842 14779 14859 15047
subst 14502 14779 14508 14841 15048
subst 14502 14508 485 14778 15049
gen 15050
gen 15051
gen 15052
mp 489 14497 15053
intro 15054
* 9284 5
* 9902 1
s 15057
= 15056 15058
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
= 58 272
imp 15066 89
all 15067
spec 10691 198 1960
spec 313 1 1960
mp 313 15069 15070
= 118 132
imp 15072 89
all 15073
imp 15074 89
imp 712 191
imp 10542 15076
spec 4854 17 4855
spec 15077 117 15078
+ 198 5
= 15080 17
spec 498 5 1960
+ 6 17
= 15083 1
+ 51 13
+ 173 5
= 1 15086
= 15086 1
+ 7649 5
= 15089 1
+ 51 18
= 15091 309
refl 14042
law 15093
subst 15092 8 13 12833 15094
+ 7649 1
+ 51 25
= 15096 15097
spec 14550 5 14551
spec 15098 1 15099
subst 15090 14042 15085 15095 15100
= 15086 13
= 173 1
spec 11979 51 11980
= 1 7676
= 7676 1
= 7683 198
add0 5
law 15108
refl 5015
law 15110
subst 15107 5014 5 15109 15111
addS 5 0
law 15113
subst 15106 5015 6 15112 15114
refl 5009
law 15116
subst 15105 5009 6 15115 15117
subst 15103 5009 5940 15104 15118
refl 7
law 15120
subst 15102 6 5940 15119 15121
subst 15088 14548 15085 15101 15122
subst 15087 7 15085 15123 15121
+ 309 5
spec 14550 1 14551
spec 14549 5 15126
= 15083 42
refl 15080
law 15129
subst 15128 198 309 5035 15130
subst 15084 15125 15085 15127 15131
subst 15084 15085 7 15124 15132
subst 15084 7 17 1960 15133
mp 15081 15082 15134
intro 15135
mp 500 15079 15136
mp 15075 15137 1960
mp 5661 15071 15138
* 10837 5
s 14420
= 15140 15141
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
* 9284 1
* 9283 9283
* 9283 15150
s 15151
= 15149 15152
imp 15153 89
all 15154
= 309 9283
imp 15156 89
all 15157
imp 15158 89
spec 424 457 1960
= 309 645
imp 15161 89
all 15162
imp 15163 89
imp 322 15164
imp 12159 15165
spec 329 173 1960
spec 15166 272 15167
mp 12155 15168 12190
mp 10738 15169 1960
mp 15159 15160 15170
* 640 767
s 15172
* 15173 5
s 14405
= 15174 15175
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
* 638 10836
* 5691 15183
+ 15184 5
* 10837 15185
= 15186 15141
imp 15187 89
all 15188
imp 15189 89
* 376 9283
* 2905 15191
+ 15192 1
spec 15180 15193 1960
* 9284 15193
* 9902 15192
s 15196
= 15195 15197
spec 15188 15192 1960
= 15186 1
* 9284 15192
+ 15201 15149
* 10837 15184
+ 15203 15140
= 15204 1
+ 15201 15152
* 10836 10836
* 10836 15207
s 15208
+ 15203 15209
= 15210 1
* 590 15192
s 15212
+ 15201 15213
* 9840 15184
s 15215
+ 15203 15216
= 15217 1
+ 9284 590
* 15219 15192
s 15220
+ 10837 9840
* 15222 15184
s 15223
* 1 15184
s 15225
= 15224 15226
= 1 9931
= 9931 1
+ 376 173
* 15230 589
s 15231
+ 638 376
* 15233 596
s 15234
= 15235 1
+ 9283 590
s 15237
= 1 15222
+ 10837 1
+ 10836 1
s 15241
= 15240 15242
spec 11 9283 1960
spec 15243 590 15244
refl 15219
law 15246
subst 15239 15219 15238 15245 15247
= 15235 198
* 15233 1
+ 648 381
= 15250 15251
+ 640 5
* 15253 1
+ 11433 59
= 15254 15255
all 15256
spec 80 376 1960
spec 15257 173 15258
spec 15252 589 15259
refl 15232
law 15261
subst 15249 15231 15237 15260 15262
subst 15236 15238 15219 15248 15263
s 5428
= 9931 15265
+ 376 17
s 15267
= 1 15233
addS 376 17
law 15270
refl 15230
law 15272
subst 15269 15230 15268 15271 15273
= 640 198
+ 638 117
= 1 15276
refl 15267
law 15278
subst 15277 15267 132 1960 15279
refl 638
law 15281
subst 15275 132 15267 15280 15282
subst 12804 15268 15230 15274 15283
refl 9902
law 15285
subst 15266 638 15230 15284 15286
subst 15229 15232 15219 15264 15287
subst 15228 9902 15219 15288 15286
refl 15221
law 15290
subst 15227 15219 9902 15289 15291
+ 15201 15212
s 15293
+ 15203 15215
s 15295
= 15296 198
= 1 15223
* 15222 1
* 10837 1
* 9840 1
+ 15300 15301
= 15299 15302
+ 15173 5
* 15304 1
* 15173 1
+ 15306 59
= 15305 15307
all 15308
spec 80 9284 1960
spec 15309 590 15310
spec 15303 15192 15311
refl 15220
law 15313
subst 15298 15220 15293 15312 15314
refl 15294
law 15316
subst 15297 15293 15220 15315 15317
addS 15201 15212
law 15319
subst 15218 15294 15221 15318 15320
subst 15218 15221 15197 15292 15321
+ 15203 198
= 15210 15323
= 1 15215
= 15215 1
* 173 2905
* 589 15191
* 15327 15328
* 596 15183
* 1 15330
= 15331 15208
* 376 5691
= 1 15333
= 15333 1
* 173 5
* 376 15336
* 376 17
* 638 15338
= 15339 648
refl 15337
law 15341
subst 15340 15336 589 1960 15342
+ 14866 5765
+ 5413 15344
+ 5 15345
= 1 15339
= 15339 1
+ 5 5413
* 5916 15349
* 5918 13237
= 15351 1
+ 15349 15344
+ 13237 1
+ 17 14567
= 15354 15355
spec 12542 5413 12543
spec 15356 15344 15357
* 51 15349
* 117 15349
+ 15359 15360
* 51 13237
* 132 13237
+ 15362 15363
= 15364 1
+ 15349 15360
+ 13237 15363
= 15367 15354
= 15363 1
+ 5765 14866
spec 5773 14866 5774
* 117 5413
+ 153 15372
* 132 6266
+ 151 15374
= 15375 1
+ 5765 15372
+ 5770 15374
= 15378 5771
= 15374 1
* 5 426
* 17 6759
= 15382 70
refl 15381
law 15384
subst 15383 426 6266 13615 15385
* 5765 17
spec 6784 17 6790
* 153 17
* 151 117
= 15390 1035
refl 15389
law 15392
subst 15391 153 5765 5779 15393
= 1 15390
spec 6799 17 6805
subst 15395 15389 15372 15396 15393
subst 15380 15389 15387 15394 15397
subst 15380 15387 15381 15388 15398
subst 15380 15381 14866 15386 15399
refl 15377
law 15401
subst 15379 15372 14866 15400 15402
+ 1 15374
= 15375 15404
refl 15373
law 15406
subst 15405 153 5765 5779 15407
subst 15376 15377 15370 15403 15408
* 132 25
+ 151 1418
= 15410 15411
* 272 8
+ 5078 1273
= 15413 15414
all 15415
spec 74 117 1960
spec 15416 5 15417
spec 15412 5413 15418
subst 15369 15373 15370 15409 15419
subst 15369 15370 15344 15371 15420
refl 15366
law 15422
subst 15368 15360 15344 15421 15423
+ 1 15363
= 15364 15425
= 15362 1
* 51 5413
+ 238 15428
+ 4983 13987
= 15430 1
+ 5 15428
+ 17 13987
= 15433 25
spec 56 5413 1960
refl 15432
law 15436
subst 15434 15428 5413 15435 15437
+ 1 13987
= 15430 15439
refl 15429
law 15441
subst 15440 238 5 5932 15442
subst 15431 15432 15349 15438 15443
spec 14007 5413 14013
subst 15427 15429 15349 15444 15445
refl 15361
law 15447
subst 15426 15359 15349 15446 15448
subst 15365 15366 15353 15424 15449
spec 5939 15349 5946
subst 15352 15361 15353 15450 15451
subst 15352 15353 15346 15358 15452
* 5916 15336
* 5918 15338
= 15455 5937
= 15338 1
* 7649 5
* 5916 17
= 15459 1
+ 238 69
+ 4983 426
= 15462 1
+ 5 69
+ 17 426
= 15465 25
refl 15464
law 15467
subst 15466 69 5413 14767 15468
= 15462 14891
refl 15461
law 15471
subst 15470 238 5 5932 15472
subst 15463 15464 15349 15469 15473
= 14087 14090
spec 5944 17 5945
spec 15475 5 15476
subst 15460 15461 15349 15474 15477
= 15338 1369
refl 15336
law 15480
subst 15479 173 7649 7694 15481
subst 15457 15458 15349 15478 15482
refl 15454
law 15484
subst 15456 15336 15349 15483 15485
* 1 15338
= 15339 15487
subst 15488 376 5916 5975 15342
subst 15348 15454 15350 15486 15489
subst 15348 15350 15346 15453 15490
subst 15347 15337 15346 15491 15342
* 7649 5913
+ 17 5770
* 5916 15494
= 15495 1
+ 5413 14866
+ 5913 15497
+ 6266 14964
+ 15494 15499
= 15500 1
+ 5765 15497
+ 5 15502
+ 5770 15499
+ 17 15504
= 15505 25
= 15504 1
+ 5413 15370
+ 5770 14964
+ 6266 15509
= 15510 14567
refl 15508
law 15512
subst 15511 15370 15344 15371 15513
+ 5770 14567
+ 6266 5771
= 15515 15516
+ 874 8
+ 874 1
+ 5 15519
= 15518 15520
all 15521
spec 34 5765 1960
spec 15522 5413 15523
spec 15517 14866 15524
subst 15507 15508 15345 15514 15525
refl 15503
law 15527
subst 15506 15502 15345 15526 15528
+ 15494 1
+ 17 5771
= 15530 15531
spec 12542 5765 12543
spec 15532 15497 15533
subst 15501 15503 15346 15529 15534
* 51 5913
* 17 5913
+ 15536 15537
* 51 15494
* 117 15494
+ 15539 15540
= 15541 1
+ 5913 15537
+ 15494 15540
= 15544 15530
= 15540 1
+ 69 15000
* 117 5770
+ 426 15548
= 15549 1
+ 5413 15000
+ 6266 15548
= 15552 14567
= 15548 1
* 5413 117
spec 14636 117 14637
* 426 132
= 15557 3497
refl 15010
law 15559
subst 15558 69 5413 14767 15560
= 1 15557
spec 14908 117 14909
subst 15562 15010 15000 15563 15560
subst 15554 15010 15555 15561 15564
subst 15554 15555 14866 15556 15565
refl 15551
law 15567
subst 15553 15000 14866 15566 15568
+ 1 15548
= 15549 15570
refl 15547
law 15572
subst 15571 69 5413 14767 15573
subst 15550 15551 15497 15569 15574
* 117 25
+ 426 331
= 15576 15577
spec 13445 5 13446
spec 15578 5765 15579
subst 15546 15547 15497 15575 15580
refl 15543
law 15582
subst 15545 15537 15497 15581 15583
+ 1 15540
= 15541 15585
= 15539 1
+ 238 14672
* 51 5770
+ 4983 15589
= 15590 1
+ 5 14672
+ 17 15589
= 15593 25
spec 56 5765 1960
refl 15592
law 15596
subst 15594 14672 5765 15595 15597
+ 1 15589
= 15590 15599
refl 15588
law 15601
subst 15600 238 5 5932 15602
subst 15591 15592 5913 15598 15603
spec 14007 5765 14013
subst 15587 15588 5913 15604 15605
refl 15538
law 15607
subst 15586 15536 5913 15606 15608
subst 15542 15543 15498 15584 15609
spec 15475 5913 15476
subst 15496 15538 15498 15610 15611
subst 15496 15498 15346 15535 15612
* 7649 2905
* 5916 5691
= 15615 14087
refl 15614
law 15617
subst 15616 2905 5913 5979 15618
* 1 5691
= 15333 15620
refl 15327
law 15622
subst 15621 173 7649 7694 15623
subst 15335 15614 15493 15619 15624
subst 15335 15493 15346 15613 15625
subst 15335 15346 15337 15492 15626
subst 15335 15337 9283 15343 15627
subst 15334 15327 9283 15628 15623
* 10836 1
= 15630 15208
= 1 15330
= 15330 1
* 589 376
* 15634 9283
* 596 638
* 15636 10836
* 1 10836
= 15637 15638
spec 5429 376 5430
refl 15635
law 15641
subst 15639 15634 9283 15640 15642
= 1 15637
* 15636 1
* 596 648
= 15645 15646
spec 5457 376 5458
spec 15647 9283 15648
subst 15644 15635 15328 15649 15642
subst 15633 15635 15150 15643 15650
refl 15328
law 15652
subst 15632 15328 15150 15651 15653
refl 15151
law 15655
subst 15631 15150 15328 15654 15656
subst 15332 9283 15327 15629 15657
* 5691 1
* 9840 15659
* 15333 1912
= 15660 15661
* 9886 59
* 645 2213
= 15663 15664
all 15665
* 8266 59
* 1008 70
= 15667 15668
all 15669
all 15670
spec 432 173 1960
spec 15671 589 15672
spec 15666 2905 15673
spec 15662 15191 15674
subst 15326 15329 15151 15658 15675
refl 15212
law 15677
subst 15325 15212 15151 15676 15678
refl 15206
law 15680
subst 15324 15151 15212 15679 15681
subst 15211 15214 15197 15322 15682
+ 15203 1
= 15204 15684
refl 15202
law 15686
subst 15685 15149 15152 1960 15687
subst 15205 15206 15197 15683 15688
+ 15184 1
* 10837 15690
+ 15203 15300
= 15691 15692
* 15173 8
+ 15174 15306
= 15694 15695
all 15696
spec 74 9284 1960
spec 15697 15192 15698
spec 15693 1 15699
subst 15200 15202 15197 15689 15700
mp 15198 15199 15701
intro 15702
mp 15190 15194 15703
intro 15704
mp 15182 1960 15705
intro 15706
gen 15707
mp 15155 15171 15708
intro 15709
dne 15710
mp 15148 1960 15711
intro 15712
gen 15713
mp 15068 15139 15714
intro 15715
dne 15716
mp 15065 1960 15717
intro 15718
gen 15719
mp 455 1960 15720
intro 15721
dne 15722
intro 15723
intro 15724
intro 15725
intro 15726
gen 15727
gen 15728
gen 15729
gen 15730
mp 478 15055 15731
intro 15732
* 6759 69
= 15734 1
* 117 83
* 117 69
* 132 15737
= 15738 1
* 117 13544
* 151 153
= 1 15741
spec 6799 70 6805
refl 428
law 15744
subst 15742 428 15740 15743 15745
= 15738 1418
= 15737 1
* 17 153
= 1 15749
= 15749 1
= 15749 70
refl 13544
law 15753
subst 15752 70 1369 14622 15754
subst 15751 14998 14862 15019 15755
subst 15750 13544 14862 15756 15754
* 17 64
= 15372 1
* 1 69
= 15381 59
refl 15760
law 15762
subst 15761 69 5413 14767 15763
* 1369 5
spec 14614 5 14615
* 70 5
= 15389 1369
refl 15767
law 15769
subst 15768 70 1369 14622 15770
= 1 15389
spec 6787 5 14627
subst 15772 15767 15758 15773 15770
subst 15759 15767 15765 15771 15774
subst 15759 15765 15760 15766 15775
subst 15759 15760 14862 15764 15776
= 15737 331
refl 83
law 15779
subst 15778 59 64 14595 15780
subst 15748 15758 14862 15777 15781
subst 15748 14862 13544 15757 15782
refl 15736
law 15784
subst 15747 83 13544 15783 15785
subst 15739 15740 428 15746 15786
spec 13923 59 13924
subst 15735 15736 428 15787 15788
gen 15789
gen 15790
gen 15791
gen 15792
mp 433 15733 15793
intro 15794
spec 415 1 1960
mp 322 15796 1960
* 173 1
* 17 14503
s 15799
= 15798 15800
imp 15801 89
all 15802
imp 15803 89
s 59
* 6 15805
= 15806 419
spec 15802 15805 1960
s 64
* 198 15809
* 1 1
* 1 15811
s 15812
= 15810 15813
subst 1514 5 198 1960 4170
* 6 5
s 15816
* 9519 15817
= 15818 1
+ 15811 15812
+ 15811 15820
+ 15811 15821
+ 1 15822
+ 1 15823
+ 1 15824
+ 51 15825
+ 51 15826
* 198 198
* 198 15828
s 15829
* 6 6
* 6 15831
s 15832
= 1 15833
= 15833 1
+ 15826 51
+ 417 418
+ 417 15837
+ 417 15838
+ 5 15839
+ 5 15840
+ 5 15841
+ 51 15842
+ 15843 51
= 15844 1
+ 15825 51
+ 51 15846
+ 15842 51
+ 51 15848
= 15849 309
= 15848 1
+ 51 15824
+ 1 15852
spec 14043 15824 14045
+ 15824 51
+ 1 15855
+ 15841 51
+ 5 15857
= 15858 8
= 15857 1
+ 51 15823
+ 1 15861
spec 14043 15823 14045
+ 15823 51
+ 1 15864
+ 15840 51
+ 5 15866
= 15867 8
= 15866 1
+ 51 15822
+ 1 15870
spec 14043 15822 14045
+ 15822 51
+ 1 15873
+ 15839 51
+ 5 15875
= 15876 8
= 15875 1
+ 51 15821
+ 15811 15879
+ 417 309
+ 417 1
+ 51 15882
= 15881 15883
+ 14503 8
+ 14503 1
+ 5 15886
= 15885 15887
all 15888
spec 34 15811 1960
spec 15889 51 15890
spec 15884 15821 15891
+ 15821 51
+ 15811 15893
+ 15838 51
+ 417 15895
= 15896 15882
= 15895 1
+ 51 15820
+ 15811 15899
spec 15884 15820 15891
+ 15820 51
+ 15811 15902
+ 15837 51
+ 417 15904
= 15905 15882
= 15904 1
+ 51 15812
+ 15811 15908
spec 15884 15812 15891
+ 15812 51
+ 15811 15911
+ 418 51
+ 417 15913
= 15914 15882
+ 418 1
+ 1 418
= 15916 15917
spec 15 15812 1960
spec 15918 51 15919
refl 15912
law 15921
subst 15915 15911 15908 15920 15922
+ 15837 1
+ 417 15916
= 15924 15925
+ 14503 5
+ 15927 1
= 15928 15885
all 15929
spec 23 15811 1960
spec 15930 15812 15931
spec 15926 51 15932
subst 15907 15912 15909 15923 15933
subst 15907 15909 15899 15910 15934
refl 15903
law 15936
subst 15906 15902 15899 15935 15937
+ 15838 1
+ 417 15924
= 15939 15940
spec 15930 15820 15931
spec 15941 51 15942
subst 15898 15903 15900 15938 15943
subst 15898 15900 15879 15901 15944
refl 15894
law 15946
subst 15897 15893 15879 15945 15947
+ 15839 1
+ 417 15939
= 15949 15950
spec 15930 15821 15931
spec 15951 51 15952
subst 15878 15894 15880 15948 15953
subst 15878 15880 15870 15892 15954
refl 15874
law 15956
subst 15877 15873 15870 15955 15957
+ 15840 1
+ 5 15949
= 15959 15960
spec 22 15822 12584
spec 15961 51 15962
subst 15869 15874 15871 15958 15963
subst 15869 15871 15861 15872 15964
refl 15865
law 15966
subst 15868 15864 15861 15965 15967
+ 15841 1
+ 5 15959
= 15969 15970
spec 22 15823 12584
spec 15971 51 15972
subst 15860 15865 15862 15968 15973
subst 15860 15862 15852 15863 15974
refl 15856
law 15976
subst 15859 15855 15852 15975 15977
+ 15842 1
+ 5 15969
= 15979 15980
spec 22 15824 12584
spec 15981 51 15982
subst 15851 15856 15853 15978 15983
subst 15851 15853 15826 15854 15984
refl 15847
law 15986
subst 15850 15846 15826 15985 15987
+ 15843 1
+ 51 15979
= 15989 15990
spec 14550 15825 14551
spec 15991 51 15992
subst 15845 15847 15827 15988 15993
s 15826
= 1 15844
+ 15826 0
s 15997
+ 15843 0
s 15999
= 16000 198
add0 15826
law 16002
refl 15998
law 16004
subst 16001 15997 15826 16003 16005
addS 15826 0
law 16007
subst 15845 15998 15995 16006 16008
refl 15836
law 16010
subst 15996 15836 15995 16009 16011
= 15833 198
= 15832 1
+ 1 15811
+ 1 16015
+ 51 16016
* 309 16017
+ 5 417
+ 5 16019
+ 51 16020
* 5940 16021
= 16022 1
+ 1 15821
+ 16017 16024
+ 5 15838
+ 16021 16026
= 16027 1
+ 16016 16024
+ 51 16029
+ 16020 16026
+ 51 16031
= 16032 309
= 16031 1
+ 16015 16024
+ 1 16035
+ 16019 16026
+ 5 16037
= 16038 8
= 16037 1
+ 15811 16024
+ 1 16041
+ 417 16026
+ 5 16043
= 16044 8
+ 417 8
+ 5 15882
= 16046 16047
spec 15889 1 15890
spec 16048 15821 16049
refl 16042
law 16051
subst 16045 16041 15823 16050 16052
+ 16019 1
= 16054 16047
spec 22 15811 12584
spec 16055 16024 16056
subst 16040 16042 15824 16053 16057
refl 16036
law 16059
subst 16039 16035 15824 16058 16060
+ 16020 1
+ 5 16054
= 16062 16063
spec 22 16015 12584
spec 16064 16024 16065
subst 16034 16036 15825 16061 16066
refl 16030
law 16068
subst 16033 16029 15825 16067 16069
+ 16021 1
+ 51 16062
= 16071 16072
spec 14550 16016 14551
spec 16073 16024 16074
subst 16028 16030 15826 16070 16075
* 51 16017
* 1 16017
+ 16077 16078
* 51 16021
* 5 16021
+ 16080 16081
= 16082 1
+ 16017 16078
+ 16021 16081
= 16085 16071
= 16081 1
* 1 16016
+ 52 16088
* 5 16020
+ 12635 16090
= 16091 1
+ 1 16088
+ 5 16090
= 16094 8
= 16090 1
* 1 16015
+ 15811 16097
* 5 16019
+ 417 16099
= 16100 15882
* 5 8
+ 417 59
= 16102 16103
spec 73 1 12688
spec 16104 15811 16105
refl 16098
law 16107
subst 16101 16097 15820 16106 16108
spec 16104 16015 16105
subst 16096 16098 15821 16109 16110
refl 16093
law 16112
subst 16095 16088 15821 16111 16113
+ 1 16090
= 16091 16115
refl 16089
law 16117
subst 16116 52 1 12696 16118
subst 16092 16093 16024 16114 16119
spec 12703 16016 12704
subst 16087 16089 16024 16120 16121
refl 16084
law 16123
subst 16086 16078 16024 16122 16124
+ 1 16081
= 16082 16126
= 16080 1
* 51 16016
+ 14669 16129
* 51 16020
+ 14669 16131
= 16132 1
+ 51 16129
+ 51 16131
= 16135 309
= 16131 1
* 51 16015
+ 55 16138
* 51 16019
+ 238 16140
= 16141 1
+ 1 16138
+ 5 16140
= 16144 8
= 16140 1
* 51 15811
+ 55 16147
* 51 417
+ 238 16149
= 16150 1
+ 1 16147
+ 5 16149
= 16153 8
spec 56 15811 1960
refl 16152
law 16156
subst 16154 16147 15811 16155 16157
+ 1 16149
= 16150 16159
refl 16148
law 16161
subst 16160 55 1 4947 16162
subst 16151 16152 16015 16158 16163
spec 14011 1 14012
spec 14010 15811 16165
subst 16146 16148 16015 16164 16166
refl 16143
law 16168
subst 16145 16138 16015 16167 16169
+ 1 16140
= 16141 16171
refl 16139
law 16173
subst 16172 55 1 4947 16174
subst 16142 16143 16016 16170 16175
spec 14010 16015 16165
subst 16137 16139 16016 16176 16177
refl 16134
law 16179
subst 16136 16129 16016 16178 16180
+ 1 16131
= 16132 16182
refl 16130
law 16184
subst 16183 14669 51 14684 16185
subst 16133 16134 16017 16181 16186
spec 14691 16016 14692
subst 16128 16130 16017 16187 16188
refl 16079
law 16190
subst 16127 16077 16017 16189 16191
subst 16083 16084 16025 16125 16192
spec 5944 1 5945
spec 5943 16017 16194
subst 16023 16079 16025 16193 16195
subst 16023 16025 15826 16076 16196
* 309 15828
* 5940 15831
= 16199 5941
= 15831 1
* 309 309
* 5940 5940
= 16203 1
+ 309 16015
spec 14549 16015 15126
* 1 309
+ 14689 16207
* 51 5940
* 5 5940
+ 16209 16210
= 16211 1
+ 309 16207
+ 5940 16210
= 16214 14548
= 16210 1
+ 52 15811
+ 12635 417
+ 1 417
= 16218 16219
refl 16217
law 16221
subst 16220 52 1 12696 16222
spec 12703 1 12704
subst 16216 16217 16015 16223 16224
refl 16213
law 16226
subst 16215 16207 16015 16225 16227
+ 1 16210
= 16211 16229
= 16209 1
+ 14669 238
= 16232 1
+ 51 55
+ 51 238
= 16235 309
refl 16234
law 16237
subst 16236 55 1 4947 16238
+ 1 238
= 16232 16240
refl 14690
law 16242
subst 16241 14669 51 14684 16243
subst 16233 16234 309 16239 16244
spec 14691 1 14692
subst 16231 14690 309 16245 16246
refl 16208
law 16248
subst 16230 14689 309 16247 16249
subst 16212 16213 16205 16228 16250
spec 5943 309 16194
subst 16204 16208 16205 16251 16252
subst 16204 16205 16017 16206 16253
* 309 198
* 5940 6
= 16256 5941
refl 16255
law 16258
subst 16257 198 309 5035 16259
* 1 6
= 15831 16261
refl 15828
law 16263
subst 16262 198 309 5035 16264
subst 16201 16255 16202 16260 16265
subst 16201 16202 16017 16254 16266
refl 16198
law 16268
subst 16200 15828 16017 16267 16269
* 1 15831
= 15832 16271
refl 15829
law 16273
subst 16272 198 309 5035 16274
subst 16014 16198 16018 16270 16275
subst 16014 16018 15826 16197 16276
refl 15830
law 16278
subst 16013 15829 15826 16277 16279
subst 15835 15995 15836 16012 16280
subst 15835 15836 15827 15994 16281
subst 15834 15830 15827 16282 16279
+ 51 309
+ 51 16015
* 16284 16285
+ 51 5940
+ 51 16019
* 16287 16288
= 16289 1
+ 1 16024
+ 51 16291
+ 16285 16292
+ 5 16026
+ 51 16294
+ 16288 16295
= 16296 1
+ 16015 16292
+ 51 16298
+ 16019 16295
+ 51 16300
= 16301 309
= 16300 1
+ 15811 16292
+ 1 16304
+ 417 16295
+ 5 16306
= 16307 8
= 16306 1
+ 15811 16291
+ 51 16310
+ 417 16294
+ 51 16312
= 16313 309
= 16312 1
spec 16048 16024 16049
subst 16315 16042 15824 16053 16316
refl 16311
law 16318
subst 16314 16310 15824 16317 16319
spec 15884 16291 15891
subst 16309 16311 15852 16320 16321
refl 16305
law 16323
subst 16308 16304 15852 16322 16324
spec 16055 16292 16056
subst 16303 16305 15853 16325 16326
subst 16303 15853 15826 15854 16327
refl 16299
law 16329
subst 16302 16298 15826 16328 16330
+ 16288 1
+ 51 16054
= 16332 16333
spec 14550 16015 14551
spec 16334 16292 16335
subst 16297 16299 15827 16331 16336
* 51 16285
* 309 16285
+ 16338 16339
* 51 16288
* 5940 16288
+ 16341 16342
= 16343 1
+ 16285 16339
+ 16288 16342
= 16346 16332
= 16342 1
+ 1 15820
+ 16285 16349
+ 5 15837
+ 16288 16351
= 16352 1
+ 16015 16349
+ 51 16354
+ 16019 16351
+ 51 16356
= 16357 309
= 16356 1
+ 15811 16349
+ 1 16360
+ 417 16351
+ 5 16362
= 16363 8
spec 16048 15820 16049
refl 16361
law 16366
subst 16364 16360 16024 16365 16367
spec 16055 16349 16056
subst 16359 16361 16291 16368 16369
refl 16355
law 16371
subst 16358 16354 16291 16370 16372
spec 16334 16349 16335
subst 16353 16355 16292 16373 16374
* 1 16285
+ 16338 16376
* 5 16288
+ 16341 16378
= 16379 1
+ 16285 16376
+ 16288 16378
= 16382 16332
= 16378 1
+ 52 16097
+ 12635 16099
= 16386 1
+ 1 16097
+ 5 16099
= 16389 8
refl 16388
law 16391
subst 16390 16097 15820 16106 16392
+ 1 16099
= 16386 16394
refl 16385
law 16396
subst 16395 52 1 12696 16397
subst 16387 16388 16349 16393 16398
spec 12703 16015 12704
subst 16384 16385 16349 16399 16400
refl 16381
law 16402
subst 16383 16376 16349 16401 16403
+ 1 16378
= 16379 16405
= 16341 1
+ 14669 16138
+ 14669 16140
= 16409 1
+ 51 16138
+ 51 16140
= 16412 309
refl 16411
law 16414
subst 16413 16138 16015 16167 16415
= 16409 16171
refl 16408
law 16418
subst 16417 14669 51 14684 16419
subst 16410 16411 16285 16416 16420
spec 14691 16015 14692
subst 16407 16408 16285 16421 16422
refl 16377
law 16424
subst 16406 16338 16285 16423 16425
subst 16380 16381 16350 16404 16426
spec 5943 16285 16194
subst 16348 16377 16350 16427 16428
subst 16348 16350 16292 16375 16429
refl 16345
law 16431
subst 16347 16339 16292 16430 16432
+ 1 16342
= 16343 16434
refl 16340
law 16436
subst 16435 16338 16285 16423 16437
subst 16344 16345 16293 16433 16438
* 16287 1
+ 55 5941
= 16440 16441
spec 5944 309 5945
spec 16442 16285 16443
subst 16290 16340 16293 16439 16444
subst 16290 16293 15827 16337 16445
* 198 1
s 16447
* 16284 16448
* 16287 15817
= 16450 16440
= 15817 1
+ 16015 51
+ 16019 51
= 16454 1
+ 51 15811
+ 1 16456
spec 14043 15811 14045
+ 15811 51
+ 1 16459
+ 417 51
+ 5 16461
= 16462 8
= 15882 16219
spec 15 15811 1960
spec 16464 51 16465
refl 16460
law 16467
subst 16463 16459 16456 16466 16468
spec 16055 51 16056
subst 16455 16460 16457 16469 16470
subst 16455 16457 16285 16458 16471
s 16015
= 1 16454
+ 16015 0
s 16475
+ 16019 0
s 16477
= 16478 198
add0 16015
law 16480
refl 16476
law 16482
subst 16479 16475 16015 16481 16483
addS 16015 0
law 16485
subst 16455 16476 16473 16484 16486
refl 16453
law 16488
subst 16474 16453 16473 16487 16489
= 15817 198
= 15816 1
* 309 1
* 5940 5
= 16494 1
+ 55 15811
+ 238 417
= 16497 16219
refl 16496
law 16499
subst 16498 55 1 4947 16500
spec 5943 1 16194
subst 16495 16496 16015 16501 16502
= 15816 64
refl 16447
law 16505
subst 16504 198 309 5035 16506
subst 16492 16493 16015 16503 16507
refl 16448
law 16509
subst 16491 16447 16015 16508 16510
subst 16452 16473 16453 16490 16511
subst 16452 16453 16285 16472 16512
refl 16449
law 16514
subst 16451 16448 16285 16513 16515
* 1 15817
= 15818 16517
s 198
= 9519 1
+ 309 51
+ 5940 51
= 16522 1
+ 51 5006
+ 51 5009
= 16525 309
refl 16524
law 16527
subst 16526 5006 309 5008 16528
spec 14549 51 15126
subst 16523 16524 16284 16529 16530
s 309
= 1 16522
+ 309 0
s 16534
+ 5940 0
s 16536
= 16537 198
add0 309
law 16539
refl 16535
law 16541
subst 16538 16534 309 16540 16542
addS 309 0
law 16544
subst 16523 16535 16532 16543 16545
refl 16521
law 16547
subst 16533 16521 16532 16546 16548
= 9519 198
refl 16519
law 16551
subst 16550 198 309 5035 16552
subst 16520 16532 16521 16549 16553
subst 16520 16521 16284 16531 16554
* 16519 16448
refl 16556
law 16557
subst 16518 16519 16284 16555 16558
subst 15819 16449 16286 16516 16559
subst 15819 16286 15827 16446 16560
subst 15819 15827 15830 16283 16561
subst 15814 198 5 15815 16562
mp 15807 15808 16563
intro 16564
mp 15804 1960 16565
intro 16566
gen 16567
mp 201 15797 16568
intro 16569
dne 16570
intro 16571
gen 16572
mp 425 15795 16573
intro 16574
spec 203 1 1960
imp 322 5120
spec 194 0 1960
spec 16577 1 16578
mp 322 16579 1960
mp 5119 16580 5128
intro 16581
mp 197 16576 16582
intro 16583
gen 16584
mp 416 16575 16585
intro 16586
imp 403 89
all 16588
= 11229 17
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
imp 693 16594
imp 16595 89
imp 16596 89
all 16597
imp 16598 89
* 198 5
spec 393 16600 1960
spec 16599 17 16601
imp 701 89
all 16603
imp 16604 89
spec 16603 1 1960
imp 11236 701
* 458 1
+ 16608 5
= 16609 589
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
imp 9008 16614
imp 16615 89
imp 16616 9017
all 16617
= 396 596
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
imp 262 16623
imp 16624 89
= 596 264
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
imp 262 16630
imp 16631 89
imp 16625 16632
all 16633
all 16634
spec 407 117 1960
spec 16635 17 16636
spec 16618 5 16637
spec 16607 1 16638
mp 403 16639 1960
mp 271 16606 16640
intro 16641
mp 16605 1960 16642
intro 16643
gen 16644
mp 16589 16602 16645
intro 16646
dne 16647
gen 16648
gen 16649
gen 16650
mp 414 16587 16651
intro 16652
mp 402 1960 11375
intro 16654
dne 16655
mp 262 1960 16656
mp 400 1960 1960
intro 16658
intro 16659
mp 402 1960 16660
intro 16661
dne 16662
spec 541 1 1960
= 1 11388
subst 16665 396 132 1960 11398
subst 5475 396 264 11399 16666
mp 265 16664 16667
intro 16668
mp 543 1960 16669
intro 16670
gen 16671
mp 399 16663 16672
intro 16673
dne 16674
mp 268 16657 16675
intro 16676
intro 16677
gen 16678
gen 16679
gen 16680
gen 16681
mp 408 16653 16682
intro 16683
= 382 173
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
imp 380 16689
imp 16690 89
imp 16691 89
all 16692
imp 16693 89
imp 392 16694
all 16695
+ 15798 5
= 16697 0
imp 16698 89
all 16699
imp 16700 89
imp 16701 89
imp 4821 16702
imp 16703 89
imp 16704 89
all 16705
imp 16706 89
ind 392
+ 58 0
= 16709 0
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
imp 313 16714
imp 16715 89
spec 16705 0 1960
mp 313 1960 15070
* 198 0
+ 16719 0
= 16720 0
spec 16711 0 1960
* 6 0
+ 16723 0
= 16724 1
mul0 198
law 16726
add0 16719
law 16728
subst 16725 16719 0 16727 16729
mp 16721 16722 16730
intro 16731
mp 16713 16718 16732
intro 16733
mp 16716 16717 16734
intro 16735
mp 16707 16708 16736
+ 648 5
= 16738 376
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
imp 14181 16743
imp 16744 89
imp 16745 89
all 16746
imp 16747 89
mp 386 1960 1960
intro 16749
intro 16750
mp 388 1960 16751
intro 16752
dne 16753
+ 11433 5
= 16755 638
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
imp 14268 16760
imp 16761 89
imp 16762 89
all 16763
imp 16764 89
= 6 376
imp 16766 89
= 9222 638
imp 16768 89
all 16769
imp 16770 89
+ 648 173
= 16772 376
imp 16773 89
all 16774
imp 16775 89
imp 16776 89
imp 16771 16777
imp 16778 89
spec 16763 6 1960
imp 15103 89
= 9227 5
imp 16782 89
all 16783
imp 16784 89
imp 16781 16785
imp 4851 16786
spec 215 6 1960
spec 16787 376 16788
mp 10563 16789 1960
mp 16767 16790 1960
mp 16771 1960 16791
+ 381 6
= 16793 173
spec 16774 1 1960
+ 645 173
= 16796 1
s 382
s 11420
= 16799 198
refl 16798
law 16801
subst 16800 382 17 1960 16802
addS 381 5
law 16804
subst 16797 16798 173 16803 16805
mp 16794 16795 16806
intro 16807
mp 16776 16792 16808
intro 16809
mp 16779 16780 16810
intro 16811
mp 16765 1960 16812
intro 16813
+ 648 0
= 16815 376
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
imp 12159 16820
imp 16821 89
spec 16763 0 1960
spec 313 117 1960
mp 12159 1960 16824
* 376 198
+ 16826 0
= 16827 173
spec 16817 198 1960
+ 11858 0
= 16830 1
+ 381 376
= 11700 1
+ 64 1
+ 64 173
= 16834 16835
= 1 638
= 1 173
refl 6
law 16839
subst 16838 6 376 1960 16840
refl 376
law 16842
subst 16837 376 6 16841 16843
+ 58 6
refl 16845
law 16846
subst 16836 6 376 16844 16847
subst 16833 16793 173 16806 16848
mulS 376 1
law 16850
add0 16826
law 16852
subst 16831 16826 16832 16851 16853
subst 16831 16832 173 16849 16854
mp 16828 16829 16855
intro 16856
mp 16819 16825 16857
intro 16858
mp 16822 16823 16859
intro 16860
mp 16765 1960 16861
intro 16862
mp 16767 16814 16863
intro 16864
dne 16865
mp 16765 1960 16866
intro 16867
gen 16868
mp 385 16754 16869
intro 16870
dne 16871
intro 16872
mp 388 1960 11591
intro 16874
dne 16875
mp 380 16873 16876
mp 16748 1960 16877
intro 16878
gen 16879
mp 391 1960 16880
intro 16881
dne 16882
intro 16883
gen 16884
mp 16696 16737 16885
gen 16886
mp 394 16684 16887
intro 16888
= 8 376
imp 16890 89
all 16891
imp 16892 89
imp 16893 361
imp 322 16894
all 16895
imp 16896 365
imp 16897 89
imp 16898 89
imp 322 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 373 16904
all 16905
imp 221 89
all 16907
imp 16908 89
imp 16909 361
imp 322 16910
all 16911
imp 16912 205
imp 16913 89
imp 16914 89
imp 322 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
ind 373
= 59 173
imp 16922 89
all 16923
imp 16924 89
imp 16909 16925
imp 322 16926
all 16927
imp 107 89
imp 16928 16929
imp 16930 89
imp 16931 89
imp 313 16932
imp 16933 89
spec 16918 198 1960
= 309 0
imp 16936 89
all 16937
imp 16938 89
spec 186 0 1960
imp 113 322
imp 318 16941
all 16942
spec 130 51 1960
spec 16943 1 16944
spec 16942 0 16945
mp 322 16946 1960
mp 16909 16947 1960
mp 16939 16940 16948
intro 16949
dne 16950
intro 16951
intro 16952
gen 16953
mp 16928 1960 16954
mp 107 16955 11211
intro 16956
mp 16931 16718 16957
intro 16958
mp 16934 16935 16959
intro 16960
mp 16920 16921 16961
= 8 638
imp 16963 89
all 16964
imp 16965 89
imp 16966 361
imp 322 16967
all 16968
imp 712 89
imp 16969 16970
imp 16971 89
imp 16972 89
imp 322 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
* 5 173
= 309 16979
imp 16980 89
all 16981
imp 16982 89
* 17 376
= 59 16984
imp 16985 89
all 16986
imp 16987 89
imp 16893 16988
imp 322 16989
all 16990
= 118 16979
imp 16992 89
all 16993
imp 16994 89
imp 16995 89
imp 16991 16996
imp 16997 89
imp 16998 89
imp 16983 16999
imp 17000 89
spec 16976 16261 1960
= 309 173
imp 17003 89
all 17004
imp 17005 89
spec 329 1 1960
spec 328 6 17007
mp 322 17008 1960
spec 313 5 1960
mp 17006 17009 17010
mp 16983 1960 17011
imp 16838 89
= 70 153
imp 17014 89
all 17015
imp 17016 89
imp 2554 17017
spec 342 1 1960
spec 341 5 17019
spec 17018 173 17020
imp 441 493
imp 322 17022
spec 17023 1 1960
mp 322 17024 1960
spec 344 17 14386
spec 214 173 11953
mp 16893 17027 1960
mp 17013 17028 1960
mp 380 17026 17029
mp 357 17025 17030
mp 361 17021 17031
mp 16988 1960 17032
intro 17033
= 64 16979
spec 16986 5 1960
= 1369 16984
subst 2870 1 173 1960 2942
* 1 376
= 381 17039
spec 66 173 1960
spec 17040 5 17041
subst 17037 173 1 17038 17042
mp 17035 17036 17043
intro 17044
mp 16988 1960 17045
intro 17046
mp 17013 17034 17047
intro 17048
dne 17049
intro 17050
intro 17051
gen 17052
mp 16991 1960 17053
= 8 16979
imp 17055 89
all 17056
imp 17057 89
spec 10352 1 10353
spec 12104 16261 17059
mp 126 17060 1960
spec 352 1 1960
spec 351 6 17062
mp 17006 17063 17010
mp 17058 17061 17064
mp 16995 17054 17065
intro 17066
mp 16998 17012 17067
intro 17068
mp 17001 17002 17069
intro 17070
intro 17071
mp 126 1960 1960
intro 17073
intro 17074
mp 366 1960 17075
intro 17076
dne 17077
mp 126 17072 17078
intro 17079
mp 364 1960 1960
intro 17081
intro 17082
mp 366 1960 17083
intro 17084
dne 17085
mp 364 17080 17086
intro 17087
mp 367 1960 1960
intro 17089
intro 17090
mp 369 1960 17091
intro 17092
dne 17093
mp 367 17088 17094
intro 17095
mp 369 1960 10520
intro 17097
dne 17098
mp 322 17096 17099
intro 17100
mp 370 17101 1960
mp 16978 1960 17102
intro 17103
gen 17104
mp 372 1960 17105
intro 17106
dne 17107
intro 17108
gen 17109
mp 16906 16962 17110
gen 17111
mp 375 16889 17112
intro 17113
+ 12638 1
= 17115 69
imp 17116 89
all 17117
imp 17118 89
= 25 12638
imp 17120 89
all 17121
imp 17122 89
= 118 13432
imp 17124 89
all 17125
imp 17126 89
+ 13432 1
= 17128 5
imp 17129 89
all 17130
imp 17131 89
imp 17132 126
imp 17127 17133
spec 12105 12635 12106
spec 17134 59 17135
= 5 12635
spec 11960 12635 11961
= 1 12638
refl 12635
law 17140
subst 17139 12635 5 7389 17141
mp 17137 17138 17142
mp 17123 17136 17143
= 17128 153
imp 17145 89
all 17146
imp 17147 89
imp 322 17148
imp 14203 17149
= 152 5039
imp 17151 89
all 17152
imp 17153 89
imp 113 17154
imp 12151 17155
all 17156
= 5054 153
imp 17158 89
all 17159
imp 17160 89
imp 113 17161
imp 3843 17162
all 17163
all 17164
spec 162 5 1960
spec 17165 5 17166
spec 17157 51 17167
spec 17150 1 17168
mp 10555 17169 10557
mp 322 17170 1960
mp 17119 17144 17171
intro 17172
gen 17173
gen 17174
mp 353 17114 17175
intro 17176
+ 7676 1
= 17178 5009
imp 17179 89
all 17180
imp 17181 89
= 7727 18
imp 17183 89
all 17184
imp 17185 89
imp 17186 1319
all 17187
spec 171 5 1960
spec 17188 1 17189
spec 169 51 17190
= 174 5009
imp 17192 89
all 17193
imp 17194 89
= 17178 173
imp 17196 89
all 17197
imp 17198 89
+ 5951 1
= 17200 376
imp 17201 89
all 17202
imp 17203 89
= 17200 5
imp 17205 89
all 17206
imp 17207 89
imp 4851 17208
imp 17204 17209
+ 5956 1
= 17211 17
imp 17212 89
all 17213
imp 17214 89
= 17211 5
imp 17216 89
all 17217
imp 17218 89
imp 113 17219
imp 17215 17220
all 17221
spec 130 5009 1960
spec 17222 6 17223
spec 17210 5006 17224
= 5009 6
imp 15106 17208
spec 115 5009 1960
spec 17227 6 17228
subst 16838 6 5940 15119 16840
subst 15106 5940 6 17230 15104
mp 17226 17229 17231
mp 17199 17225 17232
= 7 5009
imp 17234 89
all 17235
imp 17236 89
= 742 173
imp 17238 89
all 17239
imp 17240 89
imp 191 4851
imp 17241 17242
spec 8470 198 8471
spec 17243 5006 17244
mp 178 17245 1960
= 198 5006
spec 5001 5006 5002
subst 5010 5006 309 5008 5026
subst 5000 309 5006 17249 5035
mp 17247 17248 17250
mp 17237 17246 17251
mp 17195 17233 17252
mp 17182 17191 17253
intro 17254
gen 17255
gen 17256
mp 346 17177 17257
intro 17258
= 1418 426
imp 17260 89
all 17261
imp 17262 89
* 117 64
= 17264 69
spec 17261 64 1960
* 132 5413
= 17267 1
* 331 5
* 5039 17
= 17270 1369
refl 17269
law 17272
subst 17271 331 17 1960 17273
= 1 17270
spec 7599 5 7600
subst 17275 17269 17264 17276 17273
subst 17268 17269 69 17274 17277
mp 17265 17266 17278
intro 17279
mp 17263 1960 17280
intro 17281
gen 17282
mp 334 1960 17283
intro 17284
dne 17285
intro 17286
gen 17287
gen 17288
gen 17289
mp 343 17259 17290
intro 17291
+ 14669 1
= 17293 69
imp 17294 89
all 17295
imp 17296 89
= 309 14669
imp 17298 89
all 17299
imp 17300 89
= 17293 5
imp 17302 89
all 17303
imp 17304 89
imp 17305 322
imp 17301 17306
spec 16943 14669 16944
spec 17307 59 17308
= 51 14669
= 51 1
imp 17311 322
spec 115 51 1960
spec 17312 14669 17313
= 1 14669
refl 14669
law 17316
subst 17315 14669 51 14684 17317
mp 17310 17314 17318
mp 17301 17309 17319
= 17293 153
imp 17321 89
all 17322
imp 17323 89
imp 322 17324
imp 570 17325
= 12170 5039
imp 17327 89
all 17328
imp 17329 89
imp 113 17330
imp 437 17331
all 17332
spec 12185 5 12186
spec 17333 51 17334
spec 17326 1 17335
mp 318 17336 1960
mp 322 17337 1960
mp 17297 17320 17338
intro 17339
intro 17340
gen 17341
gen 17342
mp 330 17292 17343
intro 17344
imp 102 313
spec 180 0 1960
spec 17346 1 17347
mp 102 17348 4859
gen 17349
mp 314 17345 17350
intro 17351
= 51 245
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
imp 243 17357
imp 17358 89
= 51 264
imp 17360 89
all 17361
imp 17362 89
imp 17363 89
imp 262 17364
imp 17365 89
s 6776
+ 17367 1
= 17368 278
imp 17369 89
all 17370
imp 17371 89
+ 283 6776
= 51 17373
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
imp 17372 17378
imp 17379 89
imp 17366 17380
imp 256 17381
all 17382
all 17383
imp 17359 89
imp 17384 17385
imp 17386 89
imp 17387 89
imp 17359 17388
imp 17389 89
imp 17390 89
all 17391
imp 17392 89
spec 305 51 1960
s 14669
= 237 17395
imp 17396 89
all 17397
imp 17398 89
* 1 17395
+ 17400 51
= 51 17401
imp 17402 89
all 17403
imp 17404 89
imp 17405 89
imp 17399 17406
imp 17407 89
* 173 51
s 17409
= 7 17410
imp 17411 89
all 17412
imp 17413 89
* 1 17410
+ 17415 5
= 51 17416
imp 17417 89
all 17418
imp 17419 89
imp 17420 89
imp 17414 17421
imp 17422 89
+ 5785 1
* 276 51
s 17425
= 17424 17426
imp 17427 89
all 17428
imp 17429 89
* 1 17426
+ 17431 5765
= 51 17432
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
imp 17430 17437
imp 17438 89
imp 17423 17439
imp 256 17440
all 17441
all 17442
imp 17408 89
imp 17443 17444
imp 17445 89
imp 17446 89
imp 17408 17447
imp 17448 89
spec 17391 51 1960
+ 236 0
= 17451 17395
spec 17397 0 1960
= 17451 1
+ 51 51
= 1 17395
= 17395 1
= 1 17455
= 17455 1
+ 51 0
s 17460
= 17461 198
add0 51
law 17463
refl 17461
law 17465
subst 17462 17460 51 17464 17466
addS 51 0
law 17468
subst 17459 17461 236 17467 17469
refl 17455
law 17471
subst 17458 17455 236 17470 17472
= 17395 198
refl 17395
law 17475
subst 17474 14669 51 14684 17476
subst 17457 236 17455 17473 17477
subst 17456 17395 17455 17478 17476
+ 17455 0
add0 17455
law 17481
= 17451 5012
refl 17451
law 17484
subst 17483 236 17455 17473 17485
subst 17454 17480 17455 17482 17486
subst 17454 17455 17395 17479 17487
mp 17452 17453 17488
intro 17489
mp 17399 1960 17490
* 0 17395
+ 17492 51
= 51 17493
spec 17403 0 1960
= 1 17493
= 17493 1
+ 0 51
spec 3 51 1960
= 17493 5006
= 17492 1
* 0 17455
spec 49 17455 1960
= 17492 48
refl 17492
law 17505
subst 17504 17395 17455 17478 17506
subst 17501 17502 0 17503 17507
refl 17493
law 17509
subst 17500 17492 0 17508 17510
subst 17497 17498 51 17499 17511
subst 17496 17493 51 17512 17510
mp 17494 17495 17513
intro 17514
mp 17405 17491 17515
intro 17516
mp 17408 1960 17517
mp 17443 1960 10619
mp 17408 17519 17517
intro 17520
mp 17446 17518 17521
intro 17522
mp 17449 17450 17523
intro 17524
mp 17393 17394 17525
intro 17526
gen 17527
mp 308 17352 17528
intro 17529
imp 122 89
= 226 225
= 225 6744
= 17 117
imp 17533 17534
imp 15075 17535
= 6744 226
imp 17537 1704
imp 1319 17538
all 17539
spec 231 5 1960
spec 17540 17 17541
spec 17536 1 17542
imp 16970 441
spec 211 17 1960
spec 17544 5 17545
mp 17531 17546 1960
mp 452 17543 17547
* 117 6
= 1 17549
refl 225
law 17551
subst 17550 225 226 1960 17552
mp 17532 17548 17553
subst 1514 5 17 17554 4170
mp 37 1960 17555
intro 17556
= 6744 225
imp 17558 3389
imp 137 17559
* 132 198
= 17561 226
= 132 5
imp 17562 17563
imp 1964 17564
all 17565
spec 231 17 1960
spec 17566 5 17567
spec 17560 1 17568
mp 122 17569 1960
mp 227 17570 1960
mp 37 1960 17571
intro 17572
mp 17531 17557 17573
intro 17574
dne 17575
intro 17576
gen 17577
gen 17578
gen 17579
mp 235 17530 17580
intro 17581
= 16261 0
= 132 133
= 1 5961
refl 5959
law 17586
subst 17585 5959 117 5965 17587
subst 17584 0 1 5128 17588
subst 3823 118 17 1960 17589
intro 17590
= 16834 0
= 13269 0
imp 17593 196
spec 223 64 1960
spec 17594 1 17595
+ 5413 5
= 17597 1
= 1 16979
mulS 1 5
law 17600
refl 16261
law 17602
subst 17599 16261 16834 17601 17603
subst 17598 16261 0 1960 17604
mp 17592 17596 17605
mp 196 17591 17606
intro 17607
+ 17549 16261
+ 17549 0
= 17609 17610
+ 1 16979
= 17612 5012
= 16979 0
imp 17613 17614
+ 1 16984
= 17616 13
= 16984 5
imp 17617 17618
all 17619
spec 46 16261 1960
spec 17620 0 17621
spec 17615 17549 17622
* 132 173
+ 17624 16979
= 17625 1
* 118 6
* 7726 173
= 17628 1
* 17 6
* 117 173
= 17631 1
+ 17624 0
= 1 17633
add0 17549
law 17635
refl 17610
law 17637
subst 17634 17610 17549 17636 17638
= 1 17624
refl 17549
law 17641
subst 17640 17549 17630 1960 17642
subst 17632 17549 17610 17639 17643
* 1 173
= 17628 17645
refl 17627
law 17647
subst 17646 118 17 1960 17648
subst 17629 17630 17610 17644 17649
+ 5765 117
+ 64 17651
+ 1 17652
= 1 17628
* 7677 5940
+ 5 132
* 17656 7649
= 17657 1
+ 1 64
+ 17659 17651
+ 15349 1
+ 5 13269
= 17661 17662
spec 22 64 12584
spec 17663 17651 17664
* 1 5940
* 117 5940
+ 17666 17667
* 5 7649
* 132 7649
+ 17669 17670
= 17671 1
+ 17659 17667
+ 15349 17670
= 17674 17661
= 17670 1
+ 117 5765
spec 5953 5765 5954
+ 13432 153
* 132 51
+ 17680 151
= 17681 1
+ 117 153
+ 132 151
= 17684 133
refl 17683
law 17686
subst 17685 153 5765 5779 17687
= 17681 5930
spec 53 117 1960
refl 17679
law 17691
subst 17689 13432 117 17690 17692
subst 17682 17683 17677 17688 17693
* 132 309
+ 17680 1418
= 17695 17696
spec 15416 51 15417
spec 17697 5 17698
subst 17676 17679 17677 17694 17699
subst 17676 17677 17651 17678 17700
refl 17673
law 17702
subst 17675 17667 17651 17701 17703
+ 1 17670
= 17671 17705
= 17669 1
+ 52 64
+ 12635 5413
+ 1 5413
= 17709 17710
refl 17708
law 17712
subst 17711 52 1 12696 17713
spec 12703 5 12704
subst 17707 17708 17659 17714 17715
refl 17668
law 17717
subst 17706 17666 17659 17716 17718
subst 17672 17673 17660 17704 17719
* 17656 1
+ 59 1418
= 17721 17722
spec 79 117 12714
spec 17723 5940 17724
subst 17658 17668 17660 17720 17725
subst 17658 17660 17653 17665 17726
* 7677 6
* 17656 173
= 17729 17721
refl 17728
law 17731
subst 17730 6 5940 15119 17732
spec 5953 1 5954
subst 17646 118 7677 17734 17648
subst 17629 17728 17655 17733 17735
subst 17629 17655 17653 17727 17736
subst 17654 17627 17653 17737 17648
+ 17651 17659
+ 5770 132
+ 17740 15349
= 17741 1
+ 64 117
+ 1 17743
+ 5765 17744
+ 5413 132
+ 5 17746
+ 5770 17747
= 17748 1
+ 5765 17743
+ 1 17750
+ 5770 17746
+ 5 17752
= 17753 8
+ 5770 13269
+ 5413 5771
= 17755 17756
spec 15522 64 15523
spec 17757 117 17758
refl 17751
law 17760
subst 17754 17750 17652 17759 17761
spec 15522 1 15523
spec 14537 17743 17763
subst 17749 17751 17653 17762 17764
+ 117 17659
+ 5765 17766
+ 132 15349
+ 5770 17768
= 17769 5771
= 17768 1
+ 117 64
+ 1 17772
+ 132 5413
+ 5 17774
= 17775 8
spec 5953 64 5954
refl 17773
law 17778
subst 17776 17772 17743 17777 17779
spec 7710 64 13039
subst 17771 17773 17744 17780 17781
refl 17767
law 17783
subst 17770 17766 17744 17782 17784
+ 17740 1
+ 5770 133
= 17786 17787
+ 874 5
+ 17789 1
= 17790 15518
all 17791
spec 23 5765 1960
spec 17792 117 17793
spec 17788 17659 17794
subst 17742 17767 17745 17785 17795
subst 17742 17745 17653 17765 17796
+ 17651 16261
+ 17740 16979
= 17799 17786
= 16979 1
= 16979 59
subst 17802 6 5940 15119 17603
subst 17801 17666 17659 17716 17803
refl 17798
law 17805
subst 17800 16261 17659 17804 17806
= 17625 17612
= 17624 1
= 17624 1418
subst 17810 6 5940 15119 17642
subst 17809 17667 17651 17701 17811
refl 17609
law 17813
subst 17808 17549 17651 17812 17814
subst 17626 17798 17739 17807 17815
subst 17626 17739 17653 17797 17816
subst 17626 17653 17627 17738 17817
subst 17626 17627 17610 17650 17818
mp 17611 17623 17819
mp 17583 17608 17820
mp 3389 1960 17821
intro 17822
gen 17823
mp 121 1960 17824
intro 17825
dne 17826
intro 17827
intro 17828
gen 17829
gen 17830
gen 17831
mp 232 17582 17832
intro 17833
+ 5 198
= 17835 0
= 198 0
imp 17836 17837
imp 222 17838
all 17839
= 5012 0
imp 17841 1567
ind 222
mp 17842 17843 4528
= 9 0
nz 8
law 17846
s 18
= 17848 1
+ 17 6
= 1 17850
addS 5 1
law 17852
refl 17835
law 17854
subst 17851 17835 9 17853 17855
subst 17849 17835 0 1960 17856
mp 17845 17847 17857
intro 17858
dne 17859
intro 17860
intro 17861
gen 17862
mp 17840 17844 17863
gen 17864
mp 224 17834 17865
intro 17866
spec 8470 1 8471
spec 4853 5 17868
spec 9506 1 9507
mp 113 17870 1960
mp 192 17871 1960
mp 191 17869 17872
mp 209 17873 1960
mp 10600 10601 17874
intro 17875
dne 17876
intro 17877
intro 17878
gen 17879
gen 17880
mp 220 17867 17881
intro 17882
mp 197 16576 1960
spec 1447 1 1960
+ 638 5
= 17886 1
= 1 138
refl 140
law 17889
subst 17888 140 17 1960 17890
subst 1754 17 140 17891 8163
= 17886 133
+ 51 7677
+ 117 198
+ 132 6
= 1 17896
= 17896 1
+ 132 5940
= 17899 1
+ 51 7726
= 17901 309
refl 7706
law 17903
subst 17902 118 7677 17734 17904
+ 132 309
+ 51 133
= 17906 17907
spec 13031 51 13032
spec 17908 1 17909
subst 17900 7706 17894 17905 17910
= 17896 133
refl 17895
law 17913
subst 17912 198 309 5035 17914
subst 17898 7705 17894 17911 17915
subst 17897 17895 17894 17916 17914
+ 5916 1
+ 5918 5
= 17919 1
+ 5918 1
= 17921 17907
spec 14550 117 14551
spec 17922 1 17923
subst 17920 7706 17894 17905 17924
= 17886 13
refl 742
law 17927
subst 17926 376 5916 5975 17928
subst 17887 17918 17894 17925 17929
subst 17887 17894 17895 17917 17930
subst 17893 198 5 15815 17931
subst 17887 140 17 17892 17932
mp 4844 17885 17933
intro 17934
mp 1449 1960 17935
intro 17936
gen 17937
mp 201 17884 17938
intro 17939
dne 17940
mp 4847 1960 17941
intro 17942
= 117 118
subst 17944 0 1 5128 7427
subst 8753 25 5 1960 17945
mp 37 1960 17946
intro 17947
dne 17948
mp 4847 1960 17949
intro 17950
mp 197 17943 17951
intro 17952
dne 17953
mp 4847 1960 17954
intro 17955
gen 17956
mp 112 1960 17957
intro 17958
dne 17959
intro 17960
intro 17961
gen 17962
gen 17963
mp 216 17883 17964
intro 17965
imp 191 89
= 8 173
imp 17968 89
all 17969
imp 17970 89
imp 17967 17971
all 17972
imp 211 17973
all 17974
imp 102 89
imp 17976 16909
all 17977
ind 211
mp 102 1960 4859
intro 17980
dne 17981
intro 17982
gen 17983
mp 17978 17979 17984
= 25 376
imp 17986 89
all 17987
imp 17988 89
spec 180 1 1960
spec 179 17 17990
spec 17544 1 1960
= 639 6
imp 17993 89
all 17994
imp 17995 89
imp 712 17996
spec 180 17 1960
spec 17997 1 17998
mp 126 17999 1960
subst 8467 198 5 15815 18000
mp 4847 1960 18001
intro 18002
mp 365 17992 18003
mp 357 17991 18004
subst 16966 198 5 15815 18005
mp 17989 1960 18006
intro 18007
gen 18008
mp 201 17884 18009
intro 18010
dne 18011
mp 17971 1960 18012
intro 18013
spec 102 6 1960
subst 16893 0 1 5128 18015
mp 17971 1960 18016
intro 18017
mp 197 18014 18018
intro 18019
dne 18020
intro 18021
gen 18022
intro 18023
gen 18024
mp 17975 17985 18025
mp 212 17966 18026
intro 18027
imp 17837 89
= 6 198
imp 18030 89
all 18031
imp 18032 89
imp 18029 18033
imp 203 18034
all 18035
= 0 198
imp 18037 89
all 18038
imp 18039 89
imp 1576 18040
ind 203
dne 4338
intro 18043
mp 18041 18042 18044
= 198 198
spec 18031 1 1960
refl 198
law 18048
mp 18046 18047 18049
intro 18050
intro 18051
intro 18052
gen 18053
mp 18036 18045 18054
mp 204 18028 18055
intro 18056
mp 191 17869 1960
spec 115 1 1960
spec 114 5 18059
subst 1514 5 1 1960 4170
mp 2870 18060 18061
mp 209 18058 18062
mp 10600 10601 18063
intro 18064
intro 18065
gen 18066
gen 18067
mp 195 18057 18068
intro 18069
nz 1
law 18071
= 17835 5014
+ 1 6
= 18074 5012
= 6 0
imp 18075 18076
+ 1 173
= 18078 13
= 173 5
imp 18079 18080
all 18081
spec 46 198 1960
spec 18082 0 18083
spec 18077 5 18084
= 17850 1
= 1 7421
refl 5014
law 18088
subst 18087 5014 5 15109 18089
subst 15088 5 5014 18090 1960
+ 17 5940
= 18092 1
+ 17 309
= 18094 15097
spec 12875 51 12876
spec 18095 1 18096
subst 18093 14042 15085 15095 18097
= 17850 25
subst 18099 198 309 5035 17855
subst 18086 14041 15085 18098 18100
subst 18086 15085 7 15124 18101
subst 18086 7 5014 18091 18102
mp 18073 18085 18103
mp 17837 18072 18104
mp 89 1960 18105
intro 18106
gen 18107
mp 184 1960 18108
intro 18109
dne 18110
intro 18111
gen 18112
mp 187 18070 18113
intro 18114
spec 17239 1 1960
+ 376 5
= 18117 198
= 1 140
refl 25
law 18120
subst 18119 25 5 1960 18121
subst 1514 5 25 18122 4170
= 18117 1
+ 51 42
s 25
s 140
= 1 18127
= 18127 1
+ 42 51
+ 5 117
+ 18131 51
= 18132 1
+ 1 7649
spec 14043 17 14045
+ 1 7676
+ 5 5951
= 18137 8
refl 18136
law 18139
subst 18138 7676 7649 7680 18140
+ 18131 1
= 18142 12873
spec 22 17 12584
spec 18143 51 18144
subst 18133 18136 18134 18141 18145
subst 18133 18134 18125 18135 18146
s 42
= 1 18132
+ 42 0
s 18150
+ 18131 0
s 18152
= 18153 198
add0 42
law 18155
refl 18151
law 18157
subst 18154 18150 42 18156 18158
addS 42 0
law 18160
subst 18133 18151 18148 18159 18161
refl 18130
law 18163
subst 18149 18130 18148 18162 18164
= 18127 198
spec 7678 1 7679
refl 18126
law 18168
subst 18166 25 42 18167 18169
subst 18129 18148 18130 18165 18170
subst 18129 18130 18125 18147 18171
subst 18128 18126 18125 18172 18169
+ 5916 5
= 18174 1
+ 51 140
= 18176 309
refl 15097
law 18178
subst 18177 25 42 18167 18179
= 17918 7706
spec 14550 17 14551
spec 18181 1 18182
subst 18175 15097 18125 18180 18183
= 18117 13
refl 174
law 18186
subst 18185 173 7649 7694 18187
subst 18124 15096 18125 18184 18188
subst 18124 18125 18126 18173 18189
subst 18118 25 5 18123 18190
mp 175 18116 18191
intro 18192
mp 17241 1960 18193
intro 18194
gen 18195
mp 112 1960 18196
intro 18197
dne 18198
intro 18199
gen 18200
gen 18201
mp 181 18115 18202
intro 18203
spec 135 1 1960
+ 118 5
= 18206 18
= 7727 118
= 7726 117
imp 18208 18209
= 10056 8
= 10055 5
imp 18211 18212
all 18213
spec 40 118 1960
spec 18214 17 18215
spec 18210 5 18216
+ 7726 17
= 18218 1
+ 1 18131
+ 138 5
= 1 18221
= 18221 1
+ 7644 5
= 18224 1
+ 5 7677
spec 32 117 12891
+ 17 7726
= 18228 25
refl 12873
law 18230
subst 18229 118 7677 17734 18231
+ 7644 1
+ 17 133
= 18233 18234
spec 12542 117 12543
spec 18235 1 18236
subst 18225 12873 18226 18232 18237
subst 18225 18226 18220 18227 18238
= 18221 13
spec 5953 5 5954
refl 164
law 18242
subst 18240 140 18131 18241 18243
subst 18223 18142 18220 18239 18244
subst 18222 164 18220 18245 18243
+ 7677 5
+ 17656 17
= 18248 1
+ 1 140
+ 5 138
= 18251 8
refl 18250
law 18253
subst 18252 140 18131 18241 18254
+ 17656 1
= 18256 7709
spec 22 117 12584
spec 18257 5 18258
subst 18249 18250 18220 18255 18259
= 18218 42
refl 18206
law 18262
subst 18261 118 7677 17734 18263
subst 18219 18247 18220 18260 18264
subst 18219 18220 164 18246 18265
subst 18219 164 18 1960 18266
mp 18207 18217 18267
mp 119 18205 18268
intro 18269
mp 137 1960 18270
intro 18271
gen 18272
mp 167 1960 18273
intro 18274
dne 18275
intro 18276
gen 18277
gen 18278
gen 18279
mp 172 18204 18280
intro 18281
= 5857 151
imp 18283 89
all 18284
imp 18285 89
= 5869 1115
imp 18287 89
all 18288
imp 18289 89
+ 5765 1418
+ 1115 18291
= 18292 151
spec 18288 18291 1960
+ 5770 64
+ 5717 18295
= 18296 1035
= 1 12431
refl 552
law 18299
subst 18298 552 132 1960 18300
subst 2490 132 552 18301 11391
* 12431 5
+ 5770 18303
+ 5717 18304
* 12431 1
= 18305 18306
= 1 7726
refl 118
law 18309
subst 18308 118 17 1960 18310
subst 1754 17 118 18311 8163
= 18305 1
+ 5765 874
+ 6764 18314
+ 64 18315
* 552 118
* 12431 7726
= 1 18318
= 18318 1
+ 5 272
* 18321 7677
+ 17 589
* 18323 17656
= 18324 1
+ 64 5765
+ 6764 874
+ 18326 18327
+ 5413 5770
+ 914 8951
+ 18329 18330
= 18331 1
+ 5765 18327
+ 64 18333
+ 5770 18330
+ 5413 18335
= 18336 13269
+ 5770 12512
+ 914 5771
= 18338 18339
spec 15522 6764 15523
spec 18340 874 18341
refl 18334
law 18343
subst 18337 18333 18315 18342 18344
+ 18329 1
= 18346 17756
spec 13379 5765 13380
spec 18347 18327 18348
subst 18332 18334 18316 18345 18349
* 5 7677
* 272 7677
+ 18351 18352
* 17 17656
* 589 17656
+ 18354 18355
= 18356 1
+ 18326 18352
+ 18329 18355
= 18359 18346
= 18355 1
+ 1273 1115
+ 5086 5717
= 18363 1
+ 6764 1115
+ 914 5717
= 18366 12512
spec 13100 117 13101
refl 18365
law 18369
subst 18367 1115 874 18368 18370
+ 1 5717
= 18363 18372
refl 18362
law 18374
subst 18373 1273 6764 13102 18375
subst 18364 18365 18327 18371 18376
* 589 8
+ 5086 1648
= 18378 18379
* 596 8
+ 5442 1912
= 18381 18382
all 18383
spec 74 272 1960
spec 18384 1 18385
spec 18380 117 18386
subst 18361 18362 18327 18377 18387
refl 18358
law 18389
subst 18360 18352 18327 18388 18390
+ 1 18355
= 18356 18392
= 18354 1
+ 59 5765
+ 69 5770
= 18396 5772
refl 18395
law 18398
subst 18397 59 64 14595 18399
spec 12652 1 12653
spec 72 117 18401
subst 18394 18395 18326 18400 18402
refl 18353
law 18404
subst 18393 18351 18326 18403 18405
subst 18357 18358 18328 18391 18406
* 18323 1
+ 70 1648
= 18408 18409
* 140 1
+ 331 59
= 18411 18412
all 18413
spec 80 5 1960
spec 18414 272 18415
spec 18410 7677 18416
subst 18325 18353 18328 18407 18417
subst 18325 18328 18316 18350 18418
* 18321 118
* 18323 7726
= 18421 18408
refl 18420
law 18423
subst 18422 118 7677 17734 18424
* 1 7726
= 18318 18426
spec 12744 5 12745
refl 18317
law 18429
subst 18427 552 18321 18428 18430
subst 18320 18420 18322 18425 18431
subst 18320 18322 18316 18419 18432
subst 18319 18317 18316 18433 18430
+ 6764 5765
+ 64 18435
+ 874 18436
+ 914 5770
+ 5413 18438
+ 8951 18439
= 18440 1
+ 874 18435
+ 64 18442
+ 8951 18438
+ 5413 18444
= 18445 13269
= 18444 1
+ 874 5765
+ 6764 18448
+ 8951 5770
+ 914 18450
= 18451 12512
+ 8951 1
+ 1 8951
= 18453 18454
spec 15 874 1960
spec 18455 5765 18456
refl 18449
law 18458
subst 18452 18448 18314 18457 18459
+ 8951 12512
+ 914 18453
= 18461 18462
+ 8978 8
+ 8978 1
+ 5 18465
= 18464 18466
all 18467
spec 34 874 1960
spec 18468 6764 18469
spec 18463 5765 18470
subst 18447 18449 18315 18460 18471
refl 18443
law 18473
subst 18446 18442 18315 18472 18474
+ 8951 13269
+ 5413 18453
= 18476 18477
spec 18468 64 18469
spec 18478 18435 18479
subst 18441 18443 18316 18475 18480
* 552 1
+ 5765 18482
+ 874 18483
+ 8951 18304
= 18485 18453
= 18304 1
+ 64 6764
+ 5765 18488
+ 5413 914
+ 5770 18490
= 18491 1
+ 5765 6764
+ 64 18493
+ 5770 914
+ 5413 18495
= 18496 13269
spec 5773 6764 5774
refl 18494
law 18499
subst 18497 18493 18435 18498 18500
spec 17757 6764 17758
subst 18492 18494 18436 18501 18502
= 18304 5771
= 18303 1
* 18321 1
* 18323 5
= 18507 1
+ 59 1273
+ 69 5086
= 18510 1
+ 64 1273
+ 5413 5086
= 18513 13269
refl 18512
law 18515
subst 18514 1273 6764 13102 18516
= 18510 13106
refl 18509
law 18519
subst 18518 59 64 14595 18520
subst 18511 18512 18488 18517 18521
spec 18410 1 18416
subst 18508 18509 18488 18522 18523
= 18303 64
refl 18482
law 18526
subst 18525 552 18321 18428 18527
subst 18505 18506 18488 18524 18528
refl 18483
law 18530
subst 18504 18482 18488 18529 18531
subst 18487 18489 18436 18503 18532
refl 18484
law 18534
subst 18486 18483 18436 18533 18535
+ 1 18304
= 18305 18537
+ 1115 18483
refl 18539
law 18540
subst 18538 1115 874 18368 18541
subst 18313 18484 18437 18536 18542
subst 18313 18437 18316 18481 18543
subst 18313 18316 18317 18434 18544
subst 18307 118 17 18312 18545
subst 18297 552 132 18302 18546
mp 18293 18294 18547
intro 18548
mp 18290 1960 18549
intro 18550
gen 18551
mp 121 1960 18552
intro 18553
dne 18554
mp 18286 1960 18555
intro 18556
gen 18557
mp 136 1960 18558
intro 18559
dne 18560
intro 18561
intro 18562
gen 18563
gen 18564
gen 18565
gen 18566
mp 163 18282 18567
intro 18568
+ 7641 1
= 18570 138
imp 18571 89
all 18572
imp 18573 89
+ 1118 1
= 18575 7641
imp 18576 89
all 18577
imp 18578 89
+ 7641 8
= 18580 138
spec 18577 8 1960
+ 1118 18
= 18583 7677
+ 12431 1
= 18583 18585
= 18583 1
+ 5 7701
+ 1 18588
+ 552 118
+ 12431 7726
= 1 18591
= 18591 1
+ 18321 7677
+ 18323 17656
= 18595 1
+ 1 7701
+ 5 18597
spec 32 7701 12891
+ 272 7677
+ 5 18600
+ 589 17656
+ 17 18602
= 18603 25
= 18602 1
+ 1 7641
+ 5 1118
= 18607 8
spec 12744 117 12745
refl 18606
law 18610
subst 18608 7641 7701 18609 18611
+ 596 8
+ 5 1866
= 18613 18614
all 18615
spec 34 272 1960
spec 18616 1 18617
spec 7668 117 18618
subst 18605 18606 18597 18612 18619
refl 18601
law 18621
subst 18604 18600 18597 18620 18622
+ 18323 1
+ 17 1597
= 18624 18625
spec 12542 272 12543
spec 18626 7677 18627
subst 18596 18601 18598 18623 18628
subst 18596 18598 18589 18599 18629
+ 18321 118
+ 18323 7726
= 18632 18624
refl 18631
law 18634
subst 18633 118 7677 17734 18635
+ 1 7726
= 18591 18637
refl 18590
law 18639
subst 18638 552 18321 18428 18640
subst 18593 18631 18594 18636 18641
subst 18593 18594 18589 18630 18642
subst 18592 18590 18589 18643 18640
+ 7701 13
+ 132 589
+ 18646 12593
= 18647 1
+ 1 18321
+ 117 18649
+ 5 18323
+ 132 18651
= 18652 1
+ 117 18321
+ 1 18654
+ 132 18323
+ 5 18656
= 18657 8
+ 132 25
= 18659 18234
spec 13031 5 13032
spec 18660 272 18661
refl 18655
law 18663
subst 18658 18654 18588 18662 18664
spec 7710 18321 13039
subst 18653 18655 18589 18665 18666
+ 272 13
+ 117 18668
+ 589 12593
+ 132 18670
= 18671 133
= 18670 1
+ 1 552
+ 5 12431
= 18675 8
refl 18674
law 18677
subst 18676 552 18321 18428 18678
spec 7668 5 18618
subst 18673 18674 18649 18679 18680
refl 18669
law 18682
subst 18672 18668 18649 18681 18683
+ 18646 1
+ 132 1597
= 18685 18686
+ 552 1
= 18688 13028
all 18689
spec 23 117 1960
spec 18690 272 18691
spec 18687 13 18692
subst 18648 18669 18650 18684 18693
subst 18648 18650 18589 18667 18694
+ 7701 8
+ 18646 18
= 18697 18685
refl 18696
law 18699
subst 18698 8 13 12833 18700
+ 1 18
= 18583 18702
refl 18580
law 18704
subst 18703 7641 7701 18609 18705
subst 18587 18696 18645 18701 18706
subst 18587 18645 18589 18695 18707
subst 18587 18589 18590 18644 18708
subst 18586 118 17 18312 18709
subst 18584 552 132 18302 18710
mp 18581 18582 18711
intro 18712
mp 18579 1960 18713
intro 18714
gen 18715
mp 121 1960 18716
intro 18717
dne 18718
mp 18574 1960 18719
intro 18720
gen 18721
mp 136 1960 18722
intro 18723
dne 18724
intro 18725
intro 18726
gen 18727
gen 18728
gen 18729
gen 18730
mp 150 18569 18731
intro 18732
= 7708 17
spec 3841 8 1960
+ 272 18
= 18736 1
= 18736 13
= 1 10055
subst 18739 7726 117 1960 10173
subst 1761 117 7726 18740 5478
+ 1 17656
+ 10055 5
= 1 18743
= 18743 1
+ 10356 5
= 18746 1
+ 5 5952
spec 32 132 12891
+ 17 552
= 18750 25
spec 7657 1 7658
refl 7709
law 18753
subst 18751 133 5952 18752 18754
+ 10356 1
+ 17 1334
= 18756 18757
spec 12542 132 12543
spec 18758 1 18759
subst 18747 7709 18748 18755 18760
subst 18747 18748 18742 18749 18761
= 18743 13
spec 7657 5 7658
refl 7727
law 18765
subst 18763 7726 17656 18764 18766
subst 18745 18256 18742 18762 18767
subst 18744 7727 18742 18768 18766
+ 132 13
+ 272 12593
= 18771 1
+ 5 10055
= 18773 8
refl 18637
law 18775
subst 18774 7726 17656 18764 18776
spec 7669 1 7670
spec 13030 5 18778
subst 18772 18637 18742 18777 18779
= 18736 1334
refl 7708
law 18782
subst 18781 8 13 12833 18783
subst 18737 18770 18742 18780 18784
subst 18737 18742 7727 18769 18785
subst 18738 7726 117 18741 18786
subst 18737 118 17 18312 18787
mp 18734 18735 18788
intro 18789
mp 3843 1960 18790
intro 18791
gen 18792
mp 121 1960 18793
intro 18794
dne 18795
mp 1319 1960 18796
intro 18797
gen 18798
mp 121 1960 18799
intro 18800
dne 18801
intro 18802
intro 18803
gen 18804
gen 18805
gen 18806
mp 131 18733 18807
intro 18808
= 5014 1
spec 111 0 1960
= 7421 1
subst 18812 5 1 1960 15109
mp 18810 18811 18813
intro 18814
intro 18815
gen 18816
gen 18817
mp 116 18809 18818
intro 18819
= 5006 198
spec 105 51 1960
= 1 6
subst 18823 198 309 5035 18049
subst 5011 309 198 18824 5008
mp 18821 18822 18825
intro 18826
gen 18827
mp 108 18820 18828
intro 18829
spec 100 1 1960
spec 3 1 1960
mp 3 18831 18832
intro 18833
gen 18834
mp 103 18830 18835
intro 18836
= 5012 1
spec 95 0 1960
mp 18838 18839 5018
intro 18840
gen 18841
mp 98 18837 18842
intro 18843
spec 90 1 1960
mp 56 18845 4947
intro 18846
gen 18847
mp 93 18844 18848
intro 18849
* 69 198
* 17 226
= 18851 18852
imp 84 18853
all 18854
* 59 0
* 1 0
* 5 18857
= 18856 18858
ind 84
* 69 0
= 18861 1
* 5 0
* 17 0
= 18864 70
= 1 18863
mul0 1
law 18867
refl 18857
law 18869
subst 18866 18857 0 18868 18870
refl 18863
law 18872
subst 18865 0 18857 18871 18873
= 1 18864
mul0 5
law 18876
subst 18875 18863 0 18877 18873
subst 5119 18863 18858 18874 18878
mul0 59
law 18880
subst 18862 0 18858 18879 18881
mp 18859 18860 18882
* 426 6
= 18884 1
+ 82 69
* 426 5
+ 18887 426
= 18888 1
+ 83 69
+ 15737 426
= 18891 1
+ 59 5
* 17 18893
+ 69 17
* 117 18895
= 18896 331
= 1 17630
mulS 5 1
law 18899
refl 226
law 18901
subst 18898 226 18893 18900 18902
refl 18894
law 18904
subst 18897 18893 226 18903 18905
= 1 18896
+ 69 1
* 117 18908
+ 15737 331
= 18909 18910
spec 13445 59 13446
spec 18911 5 18912
subst 18907 18894 18890 18913 18905
subst 18892 18894 18852 18906 18914
= 18888 14891
refl 18886
law 18917
subst 18916 82 83 1960 18918
subst 18889 18890 18852 18915 18919
mulS 69 1
law 18921
subst 18885 18886 18852 18920 18922
intro 18923
gen 18924
mp 18855 18883 18925
gen 18926
gen 18927
mp 87 18850 18928
intro 18929
+ 117 17
* 18931 5
= 18932 1
* 1 18
* 5 18931
= 18935 1
+ 1369 64
+ 5765 5413
= 18938 1
+ 70 64
+ 153 5413
+ 153 1
= 18941 18942
spec 66 1 1960
spec 65 5 18944
refl 18940
law 18946
subst 18943 64 59 18945 18947
= 18938 17710
spec 65 17 18944
refl 18937
law 18951
subst 18949 1369 70 18950 18952
subst 18939 18940 77 18948 18953
* 5 118
+ 5765 59
= 18955 18956
spec 73 17 12688
spec 18957 5 18958
subst 18936 18937 77 18954 18959
* 18931 1
* 1 18931
= 18961 18962
spec 66 18 1960
spec 18963 1 18964
subst 18933 18934 77 18960 18965
gen 18966
gen 18967
gen 18968
mp 81 18930 18969
intro 18970
* 17 17835
+ 69 225
= 18972 18973
imp 72 18974
all 18975
* 5 5012
+ 59 18863
= 18977 18978
ind 72
* 17 5014
= 18981 1
= 69 1
+ 59 0
+ 69 0
= 18985 18908
refl 18984
law 18987
subst 18986 0 18863 18878 18988
= 1 18985
add0 59
law 18991
subst 18990 18984 59 18992 18988
subst 18983 18984 18978 18989 18993
= 18981 70
refl 18977
law 18996
subst 18995 5012 1 5018 18997
subst 18982 59 18978 18994 18998
mp 18979 18980 18999
* 117 17850
= 19001 1
* 17 9
* 117 17848
= 19004 1
+ 68 17
* 117 18
+ 19007 117
= 19008 1
+ 71 17
+ 426 153
+ 19011 117
= 19012 1
+ 70 17
+ 69 19014
+ 153 117
+ 426 19016
+ 426 1
= 19017 19018
mulS 17 1
law 19020
subst 17550 225 19014 19021 17552
refl 19015
law 19023
subst 19019 19014 225 19022 19024
+ 19011 1
+ 426 18942
= 19026 19027
+ 6759 5
+ 19029 1
+ 6759 8
= 19030 19031
all 19032
spec 23 69 1960
spec 19033 70 19034
spec 19028 17 19035
subst 19013 19015 18973 19025 19036
= 19008 7677
refl 19006
law 19039
subst 19038 68 71 1960 19040
subst 19009 19010 18973 19037 19041
mulS 17 8
law 19043
subst 19005 19006 18973 19042 19044
= 19001 331
refl 18972
law 19047
subst 19046 17835 9 17853 19048
subst 19002 19003 18973 19045 19049
intro 19050
gen 19051
mp 18976 19000 19052
gen 19053
gen 19054
mp 75 18971 19055
intro 19056
= 226 16600
imp 65 19058
all 19059
= 18857 48
ind 65
= 18863 1
* 0 5
= 1 19064
spec 49 1 1960
refl 48
law 19067
subst 19065 48 0 19066 19068
subst 19063 0 48 19069 18868
mp 19061 19062 19070
= 17630 1
= 18895 1
+ 64 5
* 6 17
= 1 19075
spec 62 1 1960
spec 61 5 19077
refl 16600
law 19079
subst 19076 16600 19074 19078 19080
= 18895 42
refl 18893
law 19083
subst 19082 59 64 1960 19084
subst 19073 19074 16600 19081 19085
subst 19072 18893 16600 19086 18900
intro 19087
gen 19088
mp 19060 19071 19089
gen 19090
mp 67 19057 19091
intro 19092
* 6 198
+ 226 198
= 19094 19095
imp 61 19096
all 19097
+ 18857 0
= 16719 19099
ind 61
= 16723 1
+ 18863 0
= 1 19103
add0 18857
law 19105
refl 19099
law 19107
subst 19104 19099 18857 19106 19108
subst 5119 18857 19099 19109 18871
subst 19102 0 19099 19110 16727
mp 19100 19101 19111
* 173 6
= 19113 1
+ 15336 173
= 19115 1
+ 60 6
+ 69 5
+ 19118 173
= 19119 1
+ 60 5
s 19121
+ 19118 17
s 19123
= 19124 1
+ 18893 1
s 19126
+ 18895 5
s 19128
= 19129 1
+ 18893 198
+ 18895 6
= 19132 18074
refl 19131
law 19134
subst 19133 18893 226 18903 19135
= 1 19132
addS 18893 1
law 19138
subst 19137 19131 19127 19139 19135
subst 19130 19131 19095 19136 19140
= 19124 198
+ 19118 1
+ 18908 5
= 19143 19144
+ 522 1
+ 19018 5
= 19146 19147
all 19148
spec 29 59 1960
spec 19149 1 19150
spec 19145 5 19151
refl 19122
law 19153
subst 19142 19121 19126 19152 19154
subst 19125 19127 19095 19141 19155
addS 60 5
law 19157
subst 19120 19122 19095 19156 19158
= 19115 18078
subst 19160 58 60 1960 16847
subst 19116 19117 19095 19159 19161
mulS 6 1
law 19163
subst 19114 16845 19095 19162 19164
intro 19165
gen 19166
mp 19098 19112 19167
gen 19168
mp 63 19093 19169
intro 19170
* 51 198
= 19172 198
imp 56 19173
all 19174
* 51 0
= 19176 0
ind 56
mul0 51
law 19179
mp 19177 19178 19180
* 51 6
= 19182 1
+ 55 51
+ 238 51
= 19185 1
+ 55 0
s 19187
+ 238 0
s 19189
= 19190 1
subst 5028 55 1 1960 5030
= 19190 198
add0 55
law 19194
refl 19188
law 19196
subst 19193 19187 55 19195 19197
subst 19191 4996 198 19192 19198
addS 55 0
law 19200
subst 19186 19188 198 19199 19201
mulS 51 1
law 19203
subst 19183 19184 198 19202 19204
intro 19205
gen 19206
mp 19175 19181 19207
mp 57 19171 19208
intro 19209
= 12635 1
+ 18857 1
+ 18863 5
= 19213 1
= 19213 13
refl 19212
law 19216
subst 19215 18857 0 18868 19217
subst 19214 2 1 18832 19218
mulS 1 0
law 19220
subst 19211 19212 1 19219 19221
gen 19222
mp 54 19210 19223
intro 19224
* 0 198
= 19226 0
imp 49 19227
all 19228
* 0 0
= 19230 0
ind 49
mul0 0
law 19233
mp 19231 19232 19234
* 0 6
= 19236 1
+ 48 0
+ 19064 0
= 19239 1
add0 48
law 19241
subst 19240 48 0 1960 19242
mulS 0 1
law 19244
subst 19237 19238 0 19243 19245
intro 19246
gen 19247
mp 19229 19235 19248
mp 50 19225 19249
intro 19250
= 118 25
imp 19252 3389
= 133 8
imp 19254 17563
all 19255
spec 40 17 1960
spec 19256 5 19257
spec 19253 1 19258
= 140 1
= 18131 1
spec 14 5 5007
subst 19261 13 8 19262 1960
subst 19260 42 8 19263 18167
mp 36 19259 19264
intro 19265
gen 19266
gen 19267
gen 19268
mp 47 19251 19269
intro 19270
+ 17 198
= 19272 17835
imp 19273 37
imp 38 19274
all 19275
= 5014 5012
imp 19277 109
ind 38
subst 18812 5012 1 5018 1960
subst 5126 5014 1 19280 18090
intro 19281
mp 19278 19279 19282
= 18126 9
inj 25 8
law 19285
+ 117 6
= 19287 1
subst 19288 17835 9 17853 1960
= 1 19287
addS 17 1
law 19291
refl 19272
law 19293
subst 19290 19272 18126 19292 19294
subst 18129 19272 9 19289 19295
mp 19284 19286 19296
mp 36 1960 19297
intro 19298
intro 19299
gen 19300
mp 19276 19283 19301
gen 19302
gen 19303
mp 41 19271 19304
intro 19305
+ 117 18
= 19307 1
+ 18931 5
= 19309 1
+ 12593 1
+ 17 117
+ 19312 1
= 19313 13296
spec 12542 17 12543
spec 19314 1 19315
= 19309 13
spec 7678 5 7679
refl 19
law 19319
subst 19317 18 12593 19318 19320
subst 19310 19311 31 19316 19321
= 1 19309
+ 18931 1
= 19324 13295
spec 7729 5 7730
spec 19325 1 19326
subst 19323 19 20 19327 19320
subst 19308 19 31 19322 19328
gen 19329
gen 19330
gen 19331
mp 35 19306 19332
intro 19333
+ 17 13
+ 140 17
= 1 19336
spec 7729 1 7730
spec 12541 5 19338
refl 26
law 19340
subst 19337 26 19335 19339 19341
= 19307 118
refl 20
law 19344
subst 19343 8 13 12833 19345
subst 19308 19335 26 19342 19346
subst 19310 20 26 19347 19327
gen 19348
gen 19349
gen 19350
mp 30 19334 19351
intro 19352
+ 18 198
+ 17 17835
= 19354 19355
imp 21 19356
all 19357
+ 8 0
+ 5 5012
= 19359 19360
ind 21
+ 18 0
= 19363 1
= 18 25
= 1 5014
refl 5012
law 19367
subst 19366 5012 1 5018 19368
refl 8
law 19370
subst 19365 1 5012 19369 19371
add0 8
law 19373
subst 19364 8 19360 19372 19374
mp 19361 19362 19375
+ 18931 6
= 19377 1
s 19
s 19309
= 19380 1
s 20
s 19307
= 19383 1
+ 17 9
+ 117 17848
= 19386 118
refl 19385
law 19388
subst 19387 9 17835 17856 19389
= 1 19386
addS 17 8
law 19392
subst 19391 19385 19382 19393 19389
subst 19384 19385 19355 19390 19394
= 19380 198
refl 19379
law 19397
subst 19396 19 20 1960 19398
subst 19381 19382 19355 19395 19399
addS 18 1
law 19401
subst 19378 19379 19355 19400 19402
intro 19403
gen 19404
mp 19358 19376 19405
gen 19406
gen 19407
mp 24 19353 19408
intro 19409
= 17835 15080
imp 14 19411
all 19412
= 5012 2
ind 14
+ 0 5
= 1 19416
refl 2
law 19418
subst 19417 2 1 18832 19419
subst 18810 1 2 19420 5018
mp 19414 19415 19421
s 13
= 1 15083
spec 11 1 1960
spec 10 5 19425
subst 19424 15080 19423 19426 15130
= 17848 198
refl 9
law 19429
subst 19428 8 13 1960 19430
subst 17849 19423 15080 19427 19431
subst 18086 9 15080 19432 17853
intro 19433
gen 19434
mp 19413 19422 19435
gen 19436
mp 16 19410 19437
intro 19438
+ 6 198
s 17835
= 19440 19441
imp 10 19442
all 19443
+ 198 0
= 19445 5013
ind 10
+ 6 0
= 19448 1
subst 18030 1 5012 19369 18049
add0 198
law 19451
subst 19449 198 5013 19450 19452
mp 19446 19447 19453
+ 173 6
= 19455 1
s 7
s 15086
= 19458 1
s 9
s 17848
= 19461 198
refl 19460
law 19463
subst 19462 9 17835 17856 19464
= 19458 198
refl 19457
law 19467
subst 19466 7 9 1960 19468
subst 19459 19460 19441 19465 19469
addS 6 1
law 19471
subst 19456 19457 19441 19470 19472
intro 19473
gen 19474
mp 19444 19454 19475
gen 19476
mp 12 19439 19477
intro 19478
+ 0 198
= 19480 198
imp 3 19481
all 19482
+ 0 0
= 19484 0
ind 3
add0 0
law 19487
mp 19485 19486 19488
+ 0 6
= 19490 1
s 2
s 19416
= 19493 198
refl 19492
law 19495
subst 19494 2 1 1960 19496
addS 0 1
law 19498
subst 19491 19492 198 19497 19499
intro 19500
gen 19501
mp 19483 19489 19502
mp 4 19479 19503"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 6 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((n2 = 0) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False)))))))) → (((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False))))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((n2 = 0) → False) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n4 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n3 * n6) = n5))))))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n4 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n3 * n6) = n5)))))))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n2))))))))))) :=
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
