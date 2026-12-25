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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
+ 39 3
= 103 5
imp 104 9
all 105
imp 106 9
imp 102 107
all 108
= 4 32
imp 110 9
all 111
imp 112 9
* 5 3
= 114 39
imp 115 9
all 116
imp 117 9
= 3 1
imp 119 9
= 3 32
imp 120 121
imp 118 122
all 123
imp 124 9
imp 113 125
imp 126 9
= 103 1
imp 128 9
all 129
imp 130 9
= 5 0
imp 131 132
= 39 0
imp 134 132
= 24 49
imp 136 9
all 137
imp 138 9
v n9
* 5 140
s 141
+ 142 3
= 143 55
imp 144 9
all 145
imp 146 9
+ 60 141
= 39 148
imp 149 9
all 150
imp 151 9
imp 152 9
imp 147 153
imp 154 9
imp 48 155
imp 139 156
all 157
all 158
v n5
s 160
* 161 5
s 162
= 74 163
imp 164 9
all 165
imp 166 9
* 3 163
+ 168 32
= 13 169
imp 170 9
all 171
imp 172 9
imp 173 9
imp 167 174
imp 175 9
imp 176 9
imp 159 177
imp 178 9
imp 179 9
imp 22 180
imp 181 9
imp 182 9
all 183
imp 184 9
imp 185 9
all 186
imp 187 9
* 3 5
= 189 160
imp 190 9
imp 188 191
imp 192 9
imp 193 9
all 194
imp 195 9
= 4 39
imp 197 9
all 198
imp 199 9
imp 134 9
* 39 3
= 202 5
imp 203 9
all 204
imp 205 9
imp 206 9
imp 201 207
imp 200 208
imp 209 9
imp 196 210
imp 211 9
imp 212 9
imp 135 213
imp 214 9
imp 215 9
imp 133 216
imp 217 9
imp 218 9
all 219
imp 220 9
imp 127 221
imp 127 9
= 3 0
imp 223 224
imp 225 9
imp 222 226
imp 227 9
+ 5 3
= 229 13
imp 230 9
all 231
imp 232 9
imp 228 233
all 234
imp 109 235
all 236
all 237
all 238"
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
s 51
+ 221 1
* 51 5
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 51
= 17 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
= 174 0
imp 238 89
all 239
imp 240 89
* 173 117
s 242
= 7 243
imp 244 89
all 245
imp 246 89
* 1 243
+ 248 5
= 132 249
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
v n5
* 5 257
s 258
+ 259 1
s 173
* 261 117
s 262
= 260 263
imp 264 89
all 265
imp 266 89
* 1 263
+ 268 258
= 132 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 267 274
imp 275 89
imp 256 276
imp 241 277
all 278
all 279
imp 237 89
imp 280 281
imp 282 89
imp 283 89
imp 237 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 289 89
all 290
imp 291 89
all 292
+ 51 1
= 294 6
imp 295 89
all 296
imp 297 89
all 298
= 294 17
imp 300 89
all 301
imp 302 89
= 294 5
imp 304 89
all 305
imp 306 89
= 294 69
imp 308 89
all 309
imp 310 89
imp 307 311
imp 303 312
all 313
all 314
* 117 1
= 316 17
imp 317 89
all 318
imp 319 89
= 316 69
imp 321 89
all 322
imp 323 89
imp 320 324
all 325
all 326
all 327
imp 178 113
all 329
all 330
= 25 69
imp 332 89
all 333
imp 334 89
imp 307 335
all 336
all 337
= 8 117
imp 339 89
all 340
imp 341 89
= 59 17
imp 343 89
all 344
imp 345 89
imp 342 346
imp 307 347
all 348
imp 126 89
imp 349 350
imp 351 89
imp 352 89
imp 307 353
imp 354 89
imp 355 89
all 356
imp 357 89
all 358
all 359
s 117
= 7 361
imp 362 89
all 363
imp 364 89
* 361 1
+ 366 5
= 367 17
imp 368 89
all 369
imp 370 89
imp 371 89
imp 365 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
* 243 1
+ 380 5
= 381 132
imp 382 89
all 383
imp 384 89
imp 385 89
imp 247 386
imp 387 89
imp 388 256
all 389
all 390
all 391
all 392
imp 256 89
all 394
imp 395 89
all 396
all 397
all 398
imp 307 202
all 400
* 5 5
* 5 402
s 403
= 58 404
imp 405 89
all 406
imp 407 89
imp 307 408
all 409
* 117 17
* 411 59
* 153 70
= 412 413
all 414
all 415
all 416
all 417
= 294 132
imp 419 89
all 420
imp 421 89
= 8 132
imp 423 89
all 424
imp 425 89
= 59 257
imp 427 89
all 428
imp 429 89
imp 426 430
imp 307 431
all 432
= 25 117
imp 434 89
all 435
imp 436 89
= 7 17
imp 438 89
all 439
imp 440 89
* 173 257
s 442
* 443 5
* 361 257
s 445
* 446 1
s 447
= 444 448
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 441 455
imp 437 456
imp 433 457
imp 422 458
all 459
all 460
all 461
all 462
s 70
* 5 464
+ 465 1
* 17 466
s 467
s 69
* 469 464
= 468 470
all 471
all 472
all 473
= 59 117
imp 475 89
all 476
imp 477 89
imp 209 478
imp 307 479
all 480
= 7 117
imp 482 89
all 483
imp 484 89
* 6 132
s 486
* 487 1
* 361 132
s 489
* 490 17
s 491
= 488 492
imp 493 89
all 494
imp 495 89
imp 485 496
all 497
imp 498 89
all 499
imp 500 89
imp 481 501
imp 303 502
all 503
all 504
s 366
+ 411 5
* 506 507
+ 17 508
* 1 507
+ 510 17
* 511 361
+ 512 5
= 509 513
all 514
all 515
all 516
all 517
= 174 490
imp 519 89
all 520
imp 521 89
* 1 490
+ 523 17
= 257 524
imp 525 89
all 526
imp 527 89
imp 528 89
imp 522 529
imp 530 89
* 490 1
= 532 5
imp 533 89
all 534
imp 535 89
+ 257 5
= 537 524
imp 538 89
all 539
imp 540 89
imp 541 89
imp 522 542
imp 543 89
imp 536 544
imp 531 545
all 546
all 547
all 548
all 549
all 550
= 294 117
imp 552 89
all 553
imp 554 89
= 59 132
imp 556 89
all 557
imp 558 89
imp 342 559
imp 307 560
all 561
= 5 524
imp 563 89
all 564
imp 565 89
imp 566 89
imp 522 567
imp 568 89
= 174 257
imp 570 89
all 571
imp 572 89
v n6
* 173 574
s 575
= 7 576
imp 577 89
all 578
imp 579 89
v n7
* 1 576
+ 582 5
= 581 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 580 588
imp 589 89
= 117 583
imp 591 89
all 592
imp 593 89
imp 594 89
imp 580 595
imp 596 89
imp 590 597
imp 573 598
all 599
all 600
imp 601 89
imp 569 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 342 607
imp 562 608
imp 555 609
all 610
all 611
all 612
all 613
imp 256 426
all 615
all 616
all 617
all 618
imp 205 441
all 620
all 621
s 132
+ 623 1
s 257
= 624 625
imp 626 89
all 627
imp 628 89
* 623 5
+ 630 117
= 631 257
* 623 1
+ 633 17
= 634 257
imp 635 209
imp 632 636
imp 629 637
all 638
all 639
all 640
all 641
all 642
all 643
= 174 361
imp 645 89
all 646
imp 647 89
+ 366 17
= 649 132
imp 650 89
all 651
imp 652 89
imp 653 89
imp 648 654
imp 655 89
= 367 132
imp 657 89
all 658
imp 659 89
imp 660 89
imp 365 661
imp 662 89
imp 663 109
imp 656 664
all 665
all 666
all 667
all 668
imp 256 388
all 670
all 671
all 672
all 673
= 7 490
imp 675 89
all 676
imp 677 89
+ 523 5
= 257 679
imp 680 89
all 681
imp 682 89
imp 683 89
imp 678 684
imp 685 89
imp 686 109
imp 531 687
all 688
all 689
all 690
all 691
all 692
= 133 5
imp 694 89
all 695
imp 696 89
* 173 132
s 698
= 7 699
imp 700 89
all 701
imp 702 89
* 1 699
+ 704 5
= 117 705
imp 706 89
all 707
imp 708 89
imp 709 89
imp 703 710
imp 711 89
imp 590 712
imp 573 713
all 714
all 715
imp 716 89
all 717
imp 718 89
imp 697 719
imp 349 720
imp 307 721
all 722
all 723
all 724
all 725
+ 361 1
s 630
= 727 728
imp 729 89
all 730
imp 731 89
* 1 728
+ 733 117
= 17 734
imp 735 89
all 736
imp 737 89
imp 738 89
imp 732 739
imp 740 89
= 174 574
imp 742 89
all 743
imp 744 89
* 173 581
s 746
= 7 747
imp 748 89
all 749
imp 750 89
v n8
* 1 747
+ 753 5
= 752 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 751 759
imp 760 89
imp 761 256
imp 745 762
all 763
all 764
imp 765 89
imp 741 766
imp 767 89
imp 768 89
all 769
imp 770 89
imp 771 89
all 772
imp 773 89
all 774
all 775
all 776
all 777
* 173 752
s 779
= 7 780
imp 781 89
all 782
imp 783 89
v n9
* 1 780
+ 786 5
= 785 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 784 792
imp 793 89
imp 794 590
imp 573 795
all 796
all 797
= 174 117
imp 799 89
all 800
imp 801 89
= 257 705
imp 803 89
all 804
imp 805 89
imp 806 89
imp 703 807
imp 808 89
imp 809 590
imp 802 810
imp 798 811
all 812
all 813
all 814
all 815
all 816
all 817
all 818
* 5 581
s 820
+ 821 1
= 822 263
imp 823 89
all 824
imp 825 89
+ 268 820
= 132 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 826 832
imp 833 89
imp 256 834
imp 745 835
all 836
all 837
imp 741 89
imp 838 839
imp 840 89
imp 841 89
imp 237 842
imp 843 89
imp 844 89
all 845
imp 846 89
imp 847 89
all 848
imp 849 89
s 574
= 174 851
imp 852 89
all 853
imp 854 89
imp 855 835
all 856
all 857
* 117 257
s 859
+ 860 1
s 623
* 862 5
s 863
= 861 864
imp 865 89
all 866
imp 867 89
* 1 864
+ 869 859
= 17 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 868 875
imp 876 89
imp 877 89
imp 858 878
imp 879 89
imp 880 89
imp 237 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 850 889
all 890
all 891
all 892
imp 850 89
all 894
imp 895 89
all 896
all 897
imp 191 89
imp 899 209
all 900
all 901
= 624 117
imp 903 89
all 904
imp 905 89
s 151
+ 907 1
= 908 153
imp 909 89
all 910
imp 911 89
imp 113 912
imp 303 913
imp 906 914
all 915
all 916
all 917
all 918
* 5 574
s 920
+ 921 1
= 922 263
imp 923 89
all 924
imp 925 89
+ 268 920
= 132 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 926 932
imp 933 89
imp 256 934
imp 241 935
all 936
all 937
= 727 224
imp 939 89
all 940
imp 941 89
+ 229 117
= 17 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 942 948
imp 949 89
imp 950 89
imp 938 951
imp 952 89
imp 953 89
imp 237 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 959 89
all 960
imp 961 89
= 1 51
imp 962 963
all 964
all 965
= 727 864
imp 967 89
all 968
imp 969 89
+ 869 117
= 17 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 970 976
imp 977 89
imp 978 89
imp 858 979
imp 980 89
imp 981 89
imp 237 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
= 174 581
imp 991 89
all 992
imp 993 89
* 5 752
s 995
+ 996 1
= 997 263
imp 998 89
all 999
imp 1000 89
+ 268 995
= 132 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1001 1007
imp 1008 89
imp 256 1009
imp 994 1010
all 1011
all 1012
* 625 5
s 1014
= 727 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 117
= 17 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
imp 1028 89
imp 1013 1029
imp 1030 89
imp 1031 89
imp 237 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
* 1 117
= 5 1041
imp 1042 89
imp 1040 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 990 1048
all 1049
all 1050
all 1051
imp 850 307
all 1053
all 1054
imp 307 1055
all 1056
= 70 5
imp 1058 89
all 1059
imp 1060 89
imp 197 113
imp 1061 1062
all 1063
all 1064
= 624 1015
imp 1066 89
all 1067
imp 1068 89
+ 1020 132
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 1077 89
imp 1013 1078
imp 1079 89
imp 1080 89
imp 237 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1040 109
imp 1089 1090
all 1091
all 1092
all 1093
all 1094
* 5 785
s 1096
+ 1097 1
= 1098 263
imp 1099 89
all 1100
imp 1101 89
+ 268 1096
= 132 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 1102 1108
imp 1109 89
imp 256 1110
imp 745 1111
all 1112
all 1113
imp 1114 839
imp 1115 89
imp 1116 89
imp 237 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
+ 752 574
= 174 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 1111
all 1131
all 1132
* 257 117
s 1134
+ 1135 1
+ 574 132
s 1137
* 1138 5
s 1139
= 1136 1140
imp 1141 89
all 1142
imp 1143 89
* 1 1140
+ 1145 1134
= 17 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1144 1151
imp 1152 89
imp 1153 89
imp 1133 1154
imp 1155 89
imp 1156 89
imp 237 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1125 1165
all 1166
all 1167
imp 850 1168
all 1169
all 1170
all 1171
= 174 752
imp 1173 89
all 1174
imp 1175 89
imp 1176 1111
all 1177
all 1178
* 851 5
s 1180
= 624 1181
imp 1182 89
all 1183
imp 1184 89
* 1 1181
+ 1186 132
= 17 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1185 1192
imp 1193 89
imp 1194 89
imp 1179 1195
imp 1196 89
imp 1197 89
imp 237 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 994 1111
all 1207
all 1208
imp 1209 1029
imp 1210 89
imp 1211 89
imp 237 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 1061
imp 1206 1221
imp 137 1222
all 1223
all 1224
all 1225
all 1226
all 1227
= 294 257
imp 1229 89
all 1230
imp 1231 89
imp 1220 113
imp 1206 1233
imp 137 1234
imp 1232 1235
all 1236
all 1237
all 1238
all 1239
all 1240
= 222 257
imp 1242 89
all 1243
imp 1244 89
imp 1220 191
imp 1206 1246
imp 906 1247
imp 1245 1248
all 1249
all 1250
all 1251
all 1252
all 1253
+ 257 1
= 1255 51
imp 1256 89
all 1257
imp 1258 89
= 17 0
imp 1259 1260
= 117 0
imp 1262 1260
v n10
* 5 1264
s 1265
+ 1266 1
= 1267 263
imp 1268 89
all 1269
imp 1270 89
+ 268 1265
= 132 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1271 1277
imp 1278 89
imp 256 1279
imp 1176 1280
all 1281
all 1282
= 727 1181
imp 1284 89
all 1285
imp 1286 89
+ 1186 117
= 17 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1287 1293
imp 1294 89
imp 1295 89
imp 1283 1296
imp 1297 89
imp 1298 89
imp 237 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
* 1 17
= 1308 132
imp 1309 89
imp 1307 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1262 89
* 257 1
= 1317 17
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1316 1322
imp 1245 1323
imp 1324 89
imp 1315 1325
imp 1326 89
imp 1327 89
imp 1263 1328
imp 1329 89
imp 1330 89
imp 1261 1331
imp 1332 89
= 64 117
imp 1220 1334
imp 1333 1335
all 1336
all 1337
all 1338
all 1339
all 1340
= 222 117
imp 1342 89
all 1343
imp 1344 89
imp 963 89
= 1 117
imp 1346 1347
imp 559 1348
all 1349
imp 1350 89
imp 1345 1351
imp 1352 89
= 133 51
imp 1354 89
all 1355
imp 1356 89
imp 1357 1260
= 132 0
imp 1359 1260
imp 1179 1296
imp 1361 89
imp 1362 89
imp 237 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
= 64 257
imp 1372 89
imp 1371 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 222 132
imp 1379 89
all 1380
imp 1381 89
imp 1359 89
* 132 1
= 1384 5
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1383 1389
imp 1382 1390
imp 1391 89
imp 1378 1392
imp 1393 89
imp 1394 89
imp 1360 1395
imp 1396 89
imp 1397 89
imp 1358 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1353 1403
imp 1353 89
= 5 0
imp 1405 1406
imp 1407 89
imp 1404 1408
imp 1409 89
imp 850 559
imp 1410 1411
all 1412
all 1413
all 1414
all 1415
imp 1406 89
imp 850 426
imp 1410 1418
all 1419
all 1420
imp 1417 1421
all 1422
all 1423
= 118 51
imp 1425 89
all 1426
imp 1427 89
imp 1428 1406
= 0 0
imp 1430 1406
= 64 0
imp 1432 89
imp 1040 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1430 89
= 316 5
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1439 1444
imp 1345 1445
imp 1446 89
imp 1438 1447
imp 1448 89
imp 1449 89
imp 1431 1450
imp 1451 89
imp 1452 89
imp 1429 1453
imp 1454 89
imp 1455 1406
all 1456
all 1457
all 1458
imp 1455 89
all 1460
imp 1461 89
imp 1462 196
all 1463
all 1464
= 222 17
imp 1466 89
all 1467
imp 1468 89
= 1 17
imp 1346 1470
imp 478 1471
all 1472
imp 1473 89
imp 1469 1474
imp 1475 89
imp 1476 1462
imp 1476 89
imp 1478 196
imp 1479 89
imp 1477 1480
imp 1481 89
imp 1482 196
all 1483
all 1484
hyp
= 1 5
imp 1357 1406
imp 1359 1406
imp 1220 1373
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 1392
imp 1495 89
imp 1496 89
imp 1489 1497
imp 1498 89
imp 1499 89
imp 1488 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1353 1505
imp 1405 196
imp 1507 89
imp 1506 1508
mp 1507 1486 1486
intro 1510
intro 1511
mp 1509 1486 1512
intro 1513
dne 1514
mp 1405 1515 1486
refl 1
law 1517
subst 1487 1 0 1516 1518
spec 102 5 1486
subst 342 0 1 1519 1520
mp 209 1486 1521
intro 1522
imp 1040 89
all 1524
imp 1125 89
all 1526
imp 1527 89
spec 897 17 1486
spec 1528 5 1529
imp 1220 89
all 1531
imp 745 1280
all 1533
all 1534
imp 1535 839
imp 1536 89
imp 1537 89
imp 237 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
spec 897 117 1486
spec 1549 5 1550
= 118 132
imp 1552 89
all 1553
imp 1554 89
imp 906 89
+ 625 1
= 1557 5
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
= 8 257
imp 1563 89
all 1564
imp 1565 89
imp 1562 1566
spec 901 117 1486
spec 1567 17 1568
= 174 17
imp 1570 89
all 1571
imp 1572 89
spec 186 5 1486
= 727 17
imp 1575 89
all 1576
imp 1577 89
= 727 5
imp 1579 89
all 1580
imp 1581 89
imp 113 1582
imp 1578 1583
= 624 17
imp 1585 89
all 1586
imp 1587 89
= 624 5
imp 1589 89
all 1590
imp 1591 89
imp 113 1592
imp 1588 1593
all 1594
spec 130 6 1486
spec 1595 1 1596
spec 1584 5 1597
= 222 574
imp 1599 89
all 1600
imp 1601 89
= 1557 132
imp 1603 89
all 1604
imp 1605 89
= 174 785
imp 1607 89
all 1608
imp 1609 89
imp 1610 1280
all 1611
all 1612
s 581
* 1614 5
s 1615
= 1557 1616
imp 1617 89
all 1618
imp 1619 89
* 1 1616
+ 1621 257
= 17 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1620 1627
imp 1628 89
imp 1629 89
imp 1613 1630
imp 1631 89
imp 1632 89
imp 237 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1307 1582
imp 1641 1642
imp 1606 1643
imp 1602 1644
= 222 581
imp 1646 89
all 1647
imp 1648 89
+ 851 1
= 1650 257
imp 1651 89
all 1652
imp 1653 89
= 174 1264
imp 1655 89
all 1656
imp 1657 89
v n11
* 5 1659
s 1660
+ 1661 1
= 1662 263
imp 1663 89
all 1664
imp 1665 89
+ 268 1660
= 132 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
imp 256 1674
imp 1658 1675
all 1676
all 1677
s 752
* 1679 5
s 1680
= 624 1681
imp 1682 89
all 1683
imp 1684 89
* 1 1681
+ 1686 132
= 17 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1685 1692
imp 1693 89
imp 1694 89
imp 1678 1695
imp 1696 89
imp 1697 89
imp 237 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1610 1675
all 1707
all 1708
= 727 1616
imp 1710 89
all 1711
imp 1712 89
+ 1621 117
= 17 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1713 1719
imp 1720 89
imp 1721 89
imp 1709 1722
imp 1723 89
imp 1724 89
imp 237 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 191
imp 1706 1734
imp 1654 1735
imp 1649 1736
all 1737
= 222 752
imp 1739 89
all 1740
imp 1741 89
+ 1614 1
= 1743 117
imp 1744 89
all 1745
imp 1746 89
= 174 1659
imp 1748 89
all 1749
imp 1750 89
v n12
* 5 1752
s 1753
+ 1754 1
= 1755 263
imp 1756 89
all 1757
imp 1758 89
+ 268 1753
= 132 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1759 1765
imp 1766 89
imp 256 1767
imp 1751 1768
all 1769
all 1770
s 785
* 1772 5
s 1773
= 624 1774
imp 1775 89
all 1776
imp 1777 89
* 1 1774
+ 1779 132
= 17 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1778 1785
imp 1786 89
imp 1787 89
imp 1771 1788
imp 1789 89
imp 1790 89
imp 237 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 994 1768
all 1800
all 1801
imp 1802 1029
imp 1803 89
imp 1804 89
imp 237 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 191
imp 1799 1814
imp 1747 1815
imp 1742 1816
all 1817
all 1818
= 222 785
imp 1820 89
all 1821
imp 1822 89
v n13
* 5 1824
s 1825
+ 1826 1
= 1827 263
imp 1828 89
all 1829
imp 1830 89
+ 268 1825
= 132 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1831 1837
imp 1838 89
imp 256 1839
imp 1176 1840
all 1841
all 1842
imp 1843 1195
imp 1844 89
imp 1845 89
imp 237 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 994 1840
all 1855
all 1856
imp 1857 1029
imp 1858 89
imp 1859 89
imp 237 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 191
imp 1854 1869
imp 906 1870
imp 1823 1871
all 1872
all 1873
all 1874
spec 1253 132 1486
spec 1875 117 1876
spec 1819 17 1877
spec 1738 5 1878
spec 1645 1 1879
= 59 574
imp 1881 89
all 1882
imp 1883 89
= 1 257
imp 1346 1885
imp 1884 1886
all 1887
imp 1888 89
imp 1245 1889
mp 1245 1486 1486
intro 1891
intro 1892
mp 1890 1486 1893
intro 1894
dne 1895
mp 1245 1880 1896
mp 906 1897 1486
mp 1206 1898 1486
mp 1220 1899 1486
mp 191 1598 1900
+ 574 1
= 1902 17
imp 1903 89
all 1904
imp 1905 89
= 8 574
imp 1907 89
all 1908
imp 1909 89
= 25 581
imp 1911 89
all 1912
imp 1913 89
+ 581 1
= 1915 5
imp 1916 89
all 1917
imp 1918 89
imp 1919 113
imp 1914 1920
spec 130 1 1486
spec 129 257 1922
spec 1921 5 1923
imp 1890 89
= 1902 51
imp 1926 89
all 1927
imp 1928 89
imp 1929 1262
= 574 0
imp 1931 1262
= 64 581
imp 1933 89
imp 1733 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1931 89
* 574 1
= 1941 5
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1940 1946
imp 1602 1947
imp 1948 89
imp 1939 1949
imp 1950 89
imp 1951 89
imp 1932 1952
imp 1953 89
imp 1954 89
imp 1930 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1925 1960
imp 1925 89
imp 1962 1260
imp 1963 89
imp 1961 1964
imp 1965 89
= 59 581
imp 1967 89
all 1968
imp 1969 89
= 1 574
imp 1346 1971
imp 1970 1972
all 1973
imp 1974 89
imp 1602 1975
imp 1976 89
= 1915 51
imp 1978 89
all 1979
imp 1980 89
imp 1981 1359
= 581 0
imp 1983 1359
imp 1658 1768
all 1985
all 1986
= 727 1681
imp 1988 89
all 1989
imp 1990 89
+ 1686 117
= 17 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1991 1997
imp 1998 89
imp 1999 89
imp 1987 2000
imp 2001 89
imp 2002 89
imp 237 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
= 64 752
imp 2012 89
imp 2011 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 1983 89
* 581 1
= 2020 5
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2019 2025
imp 1649 2026
imp 2027 89
imp 2018 2028
imp 2029 89
imp 2030 89
imp 1984 2031
imp 2032 89
imp 2033 89
imp 1982 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 1977 2039
imp 1977 89
imp 2041 1262
imp 2042 89
imp 2040 2043
imp 2044 89
= 8 581
imp 2046 89
all 2047
imp 2048 89
imp 1307 2049
imp 2045 2050
= 59 752
imp 2052 89
all 2053
imp 2054 89
= 1 581
imp 1346 2056
imp 2055 2057
all 2058
imp 2059 89
imp 1649 2060
imp 2061 89
+ 752 1
= 2063 51
imp 2064 89
all 2065
imp 2066 89
imp 2067 1260
= 752 0
imp 2069 1260
imp 1843 1296
imp 2071 89
imp 2072 89
imp 237 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
= 64 785
imp 2082 89
imp 2081 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2069 89
* 752 1
= 2090 5
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2089 2095
imp 1742 2096
imp 2097 89
imp 2088 2098
imp 2099 89
imp 2100 89
imp 2070 2101
imp 2102 89
imp 2103 89
imp 2068 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2062 2109
imp 2062 89
imp 2111 1406
imp 2112 89
imp 2110 2113
imp 2114 89
imp 745 1675
all 2116
all 2117
imp 2118 839
imp 2119 89
imp 2120 89
imp 237 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
= 8 752
imp 2130 89
all 2131
imp 2132 89
imp 2129 2133
imp 2115 2134
all 2135
= 257 0
imp 2137 89
= 785 0
imp 2139 1260
= 64 1264
imp 2141 89
imp 1371 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2139 89
imp 2148 1389
imp 1382 2149
imp 2150 89
imp 2147 2151
imp 2152 89
imp 2153 89
imp 2140 2154
imp 2155 89
imp 2156 89
imp 1358 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 1353 2162
imp 2163 1408
imp 2164 89
= 8 785
imp 2166 89
all 2167
imp 2168 89
imp 850 2169
imp 2165 2170
all 2171
all 2172
imp 1940 2173
spec 1423 257 1486
spec 2174 132 2175
mp 2138 2176 1486
spec 2136 17 2177
spec 2051 1 2178
mp 1966 2179 1486
mp 1220 2180 1486
mp 1910 1924 2181
imp 1613 1722
imp 2183 89
imp 2184 89
imp 237 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 1919
spec 2194 5 1486
mp 1206 2195 1486
mp 1906 2182 2196
mp 209 1901 2197
mp 1573 1574 2198
intro 2199
mp 1556 1569 2200
mp 1555 1486 2201
intro 2202
gen 2203
mp 1532 1551 2204
intro 2205
dne 2206
mp 437 1486 2207
intro 2208
gen 2209
mp 1525 1530 2210
intro 2211
dne 2212
mp 209 1486 2213
intro 2214
imp 1220 1433
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 1439 1389
imp 1382 2221
imp 2222 89
imp 2220 2223
imp 2224 89
imp 2225 89
imp 1431 2226
imp 2227 89
imp 2228 89
imp 1488 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 1353 2234
imp 2235 1508
imp 2236 89
= 1 132
imp 1346 2238
imp 430 2239
all 2240
imp 2241 89
imp 1382 2242
imp 2243 89
imp 1259 1406
imp 994 1280
all 2246
all 2247
imp 2248 1029
imp 2249 89
imp 2250 89
imp 237 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 1433
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
= 1317 5
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 1439 2269
imp 1245 2270
imp 2271 89
imp 2264 2272
imp 2273 89
imp 2274 89
imp 1431 2275
imp 2276 89
imp 2277 89
imp 2245 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2244 2283
imp 2244 89
imp 2285 196
imp 2286 89
imp 2284 2287
imp 2288 89
imp 2289 196
spec 1484 17 1486
spec 2290 1 2291
imp 1406 1260
= 64 17
imp 2294 89
imp 1307 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 1417 2269
imp 1245 2301
imp 2302 89
imp 2300 2303
imp 2304 89
imp 2305 89
imp 2293 2306
imp 2307 89
imp 2308 89
imp 1261 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2244 2314
imp 2285 1406
imp 2316 89
imp 2315 2317
imp 2318 89
subst 2319 117 0 1486 1486
mp 2237 2292 2320
subst 1487 1 0 2321 1518
subst 342 0 1 2322 1520
mp 209 1486 2323
intro 2324
mp 1316 2215 2325
intro 2326
dne 2327
mp 209 1486 2328
intro 2329
mp 1405 1523 2330
intro 2331
dne 2332
intro 2333
gen 2334
intro 2335
gen 2336
gen 2337
gen 2338
intro 2339
mp 1479 1486 1486
intro 2341
intro 2342
mp 1481 1486 2343
intro 2344
dne 2345
mp 1478 2346 1486
mp 196 1486 2347
intro 2348
imp 2234 196
spec 1464 5 1486
spec 2350 1 2351
mp 1477 1486 1486
intro 2353
intro 2354
mp 1481 1486 2355
intro 2356
dne 2357
mp 1476 2358 1486
mp 1462 2352 2359
mp 196 1486 2360
intro 2361
mp 1478 2349 2362
intro 2363
dne 2364
intro 2365
gen 2366
gen 2367
mp 1485 2340 2368
intro 2369
imp 1430 1260
imp 1371 1433
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 2223
imp 2377 89
imp 2378 89
imp 2371 2379
imp 2380 89
imp 2381 89
imp 1358 2382
imp 2383 89
imp 2384 1260
imp 2280 1406
all 2386
spec 1458 17 1486
spec 2387 5 2388
spec 2385 1 2389
mp 1455 2390 1486
mp 1406 1486 2391
intro 2392
gen 2393
mp 1461 1486 2394
intro 2395
dne 2396
intro 2397
gen 2398
gen 2399
mp 1465 2370 2400
intro 2401
refl 0
law 2403
mp 1430 1486 2404
intro 2405
mp 1446 1486 1486
intro 2407
intro 2408
mp 1448 1486 2409
intro 2410
dne 2411
mp 1446 2406 2412
intro 2413
mp 1438 1486 1486
intro 2415
intro 2416
mp 1448 1486 2417
intro 2418
dne 2419
mp 1438 2414 2420
intro 2421
mp 1449 1486 1486
intro 2423
intro 2424
mp 1451 1486 2425
intro 2426
dne 2427
mp 1449 2422 2428
intro 2429
mp 1431 1486 1486
intro 2431
intro 2432
mp 1451 1486 2433
intro 2434
dne 2435
mp 1431 2430 2436
intro 2437
mp 1452 1486 1486
intro 2439
intro 2440
mp 1454 1486 2441
intro 2442
dne 2443
mp 1452 2438 2444
intro 2445
mp 1429 1486 1486
intro 2447
intro 2448
mp 1454 1486 2449
intro 2450
dne 2451
mp 1429 2446 2452
intro 2453
mp 1455 2454 1486
intro 2455
gen 2456
gen 2457
gen 2458
mp 1459 2402 2459
intro 2460
spec 1064 1 1486
spec 1063 117 2462
imp 1259 1262
imp 2137 1262
= 64 574
imp 2466 89
imp 2193 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2138 2269
imp 1245 2473
imp 2474 89
imp 2472 2475
imp 2476 89
imp 2477 89
imp 2465 2478
imp 2479 89
imp 2480 89
imp 2464 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2244 2486
imp 2285 1260
imp 2488 89
imp 2487 2489
imp 2490 89
imp 1040 430
imp 2491 2492
imp 1929 1260
imp 1931 1260
imp 1176 1675
all 2496
all 2497
imp 2498 1296
imp 2499 89
imp 2500 89
imp 237 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 1934
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 1949
imp 2515 89
imp 2516 89
imp 2495 2517
imp 2518 89
imp 2519 89
imp 2494 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 1925 2525
imp 1962 1406
imp 2527 89
imp 2526 2528
imp 2529 89
imp 1125 1884
imp 2530 2531
all 2532
imp 1983 1260
imp 1371 2013
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2019 1389
imp 1382 2540
imp 2541 89
imp 2539 2542
imp 2543 89
imp 2544 89
imp 2534 2545
imp 2546 89
imp 2547 89
imp 1358 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 1353 2553
imp 2554 1408
imp 2555 89
imp 850 1970
imp 2556 2557
all 2558
all 2559
spec 1415 117 1486
spec 2560 17 2561
spec 2533 5 2562
spec 2493 1 2563
mp 1410 2564 1486
mp 850 2565 1486
mp 559 2463 2566
mp 1316 2567 1486
intro 2568
intro 2569
gen 2570
gen 2571
intro 2572
gen 2573
gen 2574
mp 1424 2461 2575
intro 2576
imp 241 835
all 2578
all 2579
imp 2580 951
imp 2581 89
imp 2582 89
imp 237 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 241 1010
all 2592
all 2593
imp 2594 951
imp 2595 89
imp 2596 89
imp 237 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 963
spec 965 17 1486
spec 2606 1 2607
imp 573 1010
all 2609
all 2610
* 361 5
s 2612
= 624 2613
imp 2614 89
all 2615
imp 2616 89
* 1 2613
+ 2618 132
= 17 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2617 2624
imp 2625 89
imp 2626 89
imp 2611 2627
imp 2628 89
imp 2629 89
imp 237 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
mp 1407 1486 1486
intro 2639
intro 2640
mp 1409 1486 2641
intro 2642
dne 2643
mp 1405 2644 1486
subst 2638 5 0 2645 1486
mp 2591 2608 2646
subst 1487 1 51 2647 1518
spec 92 117 1486
subst 430 51 1 2648 2649
mp 559 1486 2650
intro 2651
mp 1404 1486 1486
intro 2653
intro 2654
mp 1409 1486 2655
intro 2656
dne 2657
mp 1353 2658 1486
= 70 257
imp 2660 89
all 2661
imp 2662 89
spec 2661 1 1486
= 1308 574
imp 2665 89
imp 2193 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2138 1322
imp 1245 2672
imp 2673 89
imp 2671 2674
imp 2675 89
imp 2676 89
imp 2465 2677
imp 2678 89
imp 2679 89
imp 2464 2680
imp 2681 89
imp 1371 1372
imp 2682 2683
imp 1929 1359
imp 1931 1359
imp 1678 2000
imp 2687 89
imp 2688 89
imp 237 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
= 1308 581
imp 2698 89
imp 2697 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
= 1941 17
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
imp 1940 2709
imp 1602 2710
imp 2711 89
imp 2704 2712
imp 2713 89
imp 2714 89
imp 2686 2715
imp 2716 89
imp 2717 89
imp 2685 2718
imp 2719 89
imp 2193 2466
imp 2720 2721
all 2722
imp 1981 1260
imp 1176 1768
all 2725
all 2726
imp 2727 1296
imp 2728 89
imp 2729 89
imp 237 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
= 1308 752
imp 2739 89
imp 2738 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
= 2020 17
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2019 2750
imp 1649 2751
imp 2752 89
imp 2745 2753
imp 2754 89
imp 2755 89
imp 2534 2756
imp 2757 89
imp 2758 89
imp 2724 2759
imp 2760 89
imp 994 1675
all 2762
all 2763
imp 2764 1029
imp 2765 89
imp 2766 89
imp 237 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 1933
imp 2761 2776
all 2777
all 2778
imp 2081 1310
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
= 2090 17
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 1316 2789
imp 1742 2790
imp 2791 89
imp 2784 2792
imp 2793 89
imp 2794 89
imp 1263 2795
imp 2796 89
imp 2797 89
imp 2068 2798
imp 2799 89
imp 1813 1334
imp 2800 2801
all 2802
all 2803
all 2804
spec 1340 117 1486
spec 2805 132 2806
spec 2779 17 2807
spec 2723 1 2808
spec 2684 5 2809
mp 1400 2810 1486
mp 1089 2811 1486
mp 556 2664 2812
intro 2813
mp 2663 1486 2814
intro 2815
gen 2816
mp 1402 2659 2817
intro 2818
dne 2819
mp 559 1486 2820
intro 2821
mp 1405 2652 2822
intro 2823
dne 2824
intro 2825
intro 2826
gen 2827
gen 2828
gen 2829
gen 2830
mp 1416 2577 2831
intro 2832
* 5 17
= 2834 132
= 1041 257
imp 1283 1195
imp 2837 89
imp 2838 89
imp 237 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
= 624 1616
imp 2848 89
all 2849
imp 2850 89
+ 1621 132
= 17 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2851 2857
imp 2858 89
imp 2859 89
imp 1709 2860
imp 2861 89
imp 2862 89
imp 237 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 1733 109
imp 2871 2872
imp 1987 1695
imp 2874 89
imp 2875 89
imp 237 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2011 109
imp 2884 2885
all 2886
imp 1857 1078
imp 2888 89
imp 2889 89
imp 237 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 1868 109
imp 2898 2899
all 2900
all 2901
spec 1094 257 1486
spec 2902 117 2903
spec 2887 1 2904
spec 2873 5 2905
mp 1307 2906 1486
mp 2847 2907 1486
subst 2836 1 5 2908 1486
intro 2909
mp 1309 1486 1486
intro 2911
intro 2912
mp 1311 1486 2913
intro 2914
dne 2915
mp 1309 2910 2916
intro 2917
mp 1307 1486 1486
intro 2919
intro 2920
mp 1311 1486 2921
intro 2922
dne 2923
mp 1307 2918 2924
intro 2925
mp 1312 2926 1486
mp 2835 1486 2927
intro 2928
gen 2929
mp 1314 1486 2930
intro 2931
dne 2932
intro 2933
mp 1324 1486 1486
intro 2935
intro 2936
mp 1326 1486 2937
intro 2938
dne 2939
mp 1324 2934 2940
intro 2941
mp 1315 1486 1486
intro 2943
intro 2944
mp 1326 1486 2945
intro 2946
dne 2947
mp 1315 2942 2948
intro 2949
mp 1327 1486 1486
intro 2951
intro 2952
mp 1329 1486 2953
intro 2954
dne 2955
mp 1327 2950 2956
intro 2957
mp 1263 1486 1486
intro 2959
intro 2960
mp 1329 1486 2961
intro 2962
dne 2963
mp 1263 2958 2964
intro 2965
mp 1330 1486 1486
intro 2967
intro 2968
mp 1332 1486 2969
intro 2970
dne 2971
mp 1330 2966 2972
intro 2973
mp 1261 1486 1486
intro 2975
intro 2976
mp 1332 1486 2977
intro 2978
dne 2979
mp 1261 2974 2980
intro 2981
mp 1333 2982 1486
intro 2983
intro 2984
gen 2985
gen 2986
gen 2987
gen 2988
gen 2989
mp 1341 2833 2990
intro 2991
* 17 257
+ 2993 1
= 2994 5
imp 2995 89
all 2996
imp 2997 89
= 174 2993
imp 2999 89
all 3000
imp 3001 89
* 117 574
= 727 3003
imp 3004 89
all 3005
imp 3006 89
+ 3003 1
= 3008 5
imp 3009 89
all 3010
imp 3011 89
imp 3012 1582
imp 3007 3013
* 5 132
spec 1595 3015 1596
spec 3014 1 3016
* 51 17
s 3018
+ 3019 1
= 3020 2993
imp 3021 89
all 3022
imp 3023 89
= 174 3019
imp 3025 89
all 3026
imp 3027 89
* 51 117
s 3029
= 727 3030
imp 3031 89
all 3032
imp 3033 89
+ 3030 1
= 3035 5
imp 3036 89
all 3037
imp 3038 89
imp 3039 1582
imp 3034 3040
spec 1595 224 1596
spec 3041 3015 3042
= 6 224
= 173 1
imp 3045 1582
spec 115 6 1486
spec 3046 224 3047
+ 51 5
= 1 3019
= 3019 1
+ 5 51
= 25 42
spec 15 5 1486
spec 3053 51 3054
+ 17 51
= 1 3056
= 3056 1
+ 5 0
s 3059
+ 17 0
s 3061
= 3062 198
add0 5
law 3064
refl 3060
law 3066
subst 3063 3059 5 3065 3067
addS 5 0
law 3069
subst 3058 3060 6 3068 3070
refl 3052
law 3072
subst 3057 3052 6 3071 3073
= 3019 198
spec 56 5 1486
refl 224
law 3077
subst 3075 223 5 3076 3078
subst 3051 6 3052 3074 3079
subst 3051 3052 3049 3055 3080
subst 3050 224 3049 3081 3078
subst 3045 3052 3049 3055 3074
subst 3045 3049 224 3082 3083
mp 3044 3048 3084
mp 3028 3043 3085
* 257 17
+ 3087 1
= 3088 2993
imp 3089 89
all 3090
imp 3091 89
= 3020 3087
imp 3093 89
all 3094
imp 3095 89
* 574 117
= 3035 3097
imp 3098 89
all 3099
imp 3100 89
+ 3097 1
= 3102 5
imp 3103 89
all 3104
imp 3105 89
imp 3106 3039
imp 3101 3107
* 51 132
s 3109
+ 3110 1
= 3111 17
imp 3112 89
all 3113
imp 3114 89
= 3111 5
imp 3116 89
all 3117
imp 3118 89
imp 113 3119
imp 3115 3120
all 3121
* 132 5
spec 130 224 1486
spec 3122 3123 3124
spec 3108 3015 3125
= 25 17
imp 3127 89
all 3128
imp 3129 89
* 574 5
= 3035 3131
imp 3132 89
all 3133
imp 3134 89
imp 126 3135
imp 555 3136
imp 1602 3137
* 581 5
= 3020 3139
imp 3140 89
all 3141
imp 3142 89
imp 113 3143
imp 303 3144
imp 1649 3145
all 3146
= 3020 153
imp 3148 89
all 3149
imp 3150 89
imp 113 3151
imp 303 3152
imp 1345 3153
all 3154
all 3155
spec 918 51 1486
spec 3156 132 3157
spec 3147 5 3158
spec 3138 5 3159
mp 1245 3160 1486
imp 2193 307
imp 2129 307
all 3163
spec 1056 132 1486
= 294 221
imp 3166 89
all 3167
imp 3168 89
= 222 5
imp 3170 89
all 3171
imp 3172 89
imp 3173 307
imp 3169 3174
imp 113 307
imp 303 3176
all 3177
spec 130 51 1486
spec 3178 221 3179
spec 3175 132 3180
spec 107 51 1486
mp 3169 3181 3182
mp 1245 3183 1486
mp 1232 3165 3184
spec 3164 117 3185
spec 3162 5 3186
mp 1206 3187 1486
mp 303 3161 3188
spec 97 5 1486
mp 3130 3189 3190
mp 3096 3126 3191
= 3123 3015
= 3087 1
imp 3194 3106
spec 115 3123 1486
spec 3195 3015 3196
* 1 257
= 1317 3198
spec 66 132 1486
spec 3199 5 3200
mp 3193 3197 3201
mp 3092 3192 3202
mp 3024 3086 3203
mp 3002 3017 3204
= 174 1679
imp 3206 89
all 3207
imp 3208 89
imp 3209 1111
all 3210
all 3211
* 132 581
s 3213
+ 3214 1
s 851
* 3216 5
s 3217
= 3215 3218
imp 3219 89
all 3220
imp 3221 89
* 1 3218
+ 3223 3213
= 17 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3222 3229
imp 3230 89
imp 3231 89
imp 3212 3232
imp 3233 89
imp 3234 89
imp 237 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
= 294 574
imp 3244 89
all 3245
imp 3246 89
= 174 1772
imp 3248 89
all 3249
imp 3250 89
imp 3251 1280
all 3252
all 3253
* 257 752
s 3255
+ 3256 1
s 1614
* 3258 5
s 3259
= 3257 3260
imp 3261 89
all 3262
imp 3263 89
* 1 3260
+ 3265 3255
= 17 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3264 3271
imp 3272 89
imp 3273 89
imp 3254 3274
imp 3275 89
imp 3276 89
imp 237 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 1307 3012
imp 3285 3286
imp 1606 3287
imp 3247 3288
= 294 581
imp 3290 89
all 3291
imp 3292 89
s 1264
= 174 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 1675
all 3299
all 3300
s 1679
* 3302 5
s 3303
= 624 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 132
= 17 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
imp 3317 89
imp 3301 3318
imp 3319 89
imp 3320 89
imp 237 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 1733 113
imp 3329 3330
imp 1654 3331
imp 3293 3332
all 3333
= 294 752
imp 3335 89
all 3336
imp 3337 89
s 1659
= 174 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 1768
all 3344
all 3345
s 1772
* 3347 5
s 3348
= 624 3349
imp 3350 89
all 3351
imp 3352 89
* 1 3349
+ 3354 132
= 17 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3353 3360
imp 3361 89
imp 3362 89
imp 3346 3363
imp 3364 89
imp 3365 89
imp 237 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 1813 113
imp 3374 3375
imp 1747 3376
imp 3338 3377
all 3378
all 3379
= 294 785
imp 3381 89
all 3382
imp 3383 89
imp 1868 113
imp 1854 3385
imp 137 3386
imp 3384 3387
all 3388
all 3389
all 3390
spec 1240 132 1486
spec 3391 361 3392
spec 3380 17 3393
spec 3334 3015 3394
spec 3289 1 3395
mp 1232 3396 3184
mp 906 3397 1486
* 117 752
s 3399
+ 3400 1
= 3401 3260
imp 3402 89
all 3403
imp 3404 89
+ 3265 3399
= 17 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3405 3411
imp 3412 89
imp 3413 89
imp 3254 3414
imp 3415 89
imp 3416 89
imp 237 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 2193 3425
imp 855 1675
all 3427
all 3428
* 117 785
s 3430
+ 3431 1
= 3432 864
imp 3433 89
all 3434
imp 3435 89
+ 869 3430
= 17 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3436 3442
imp 3443 89
imp 3444 89
imp 3429 3445
imp 3446 89
imp 3447 89
imp 237 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 2129 3456
all 3457
spec 892 132 1486
spec 3458 117 3459
spec 3426 5 3460
mp 1206 3461 1486
mp 3243 3398 3462
mp 1220 3463 1486
mp 2998 3205 3464
intro 3465
intro 3466
intro 3467
intro 3468
gen 3469
gen 3470
gen 3471
gen 3472
gen 3473
mp 1254 2992 3474
intro 3475
imp 197 126
imp 1443 3477
spec 1064 5 1486
spec 3478 1 3479
= 1255 132
imp 3481 89
all 3482
imp 3483 89
imp 1307 1443
imp 1641 3485
imp 3484 3486
= 1902 257
imp 3488 89
all 3489
imp 3490 89
imp 1733 1061
imp 1706 3492
imp 3491 3493
all 3494
= 1915 117
imp 3496 89
all 3497
imp 3498 89
imp 1813 1061
imp 1799 3500
imp 3499 3501
all 3502
all 3503
imp 1868 1061
imp 1854 3505
imp 137 3506
all 3507
all 3508
all 3509
spec 1227 132 1486
spec 3510 117 3511
spec 3504 17 3512
spec 3495 5 3513
spec 3487 1 3514
mp 137 3515 1486
mp 1206 3516 1486
mp 1220 3517 1486
mp 1061 3480 3518
= 0 1
imp 3520 89
imp 307 3521
spec 194 0 1486
spec 3522 1 3523
imp 1307 307
mp 1232 3165 1486
spec 3164 17 3526
spec 3525 1 3527
mp 1220 3528 1486
mp 307 3524 3529
subst 1487 1 0 1486 1518
mp 3520 3530 3531
intro 3532
mp 197 3519 3533
intro 3534
intro 3535
intro 3536
intro 3537
gen 3538
gen 3539
gen 3540
gen 3541
gen 3542
mp 1241 3476 3543
intro 3544
imp 2129 89
all 3546
imp 745 1768
all 3548
all 3549
imp 3550 839
imp 3551 89
imp 3552 89
imp 237 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
spec 897 257 1486
spec 3564 1 3565
= 1384 117
imp 3567 89
all 3568
imp 3569 89
imp 1709 1630
imp 3571 89
imp 3572 89
imp 237 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
s 3097
+ 3582 1
= 3583 1616
imp 3584 89
all 3585
imp 3586 89
+ 1621 3097
= 17 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3587 3593
imp 3594 89
imp 3595 89
imp 1709 3596
imp 3597 89
imp 3598 89
imp 237 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
* 581 132
s 3608
+ 3609 1
= 3610 1681
imp 3611 89
all 3612
imp 3613 89
+ 1686 3608
= 17 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3614 3620
imp 3621 89
imp 3622 89
imp 1987 3623
imp 3624 89
imp 3625 89
imp 237 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
= 3123 1
imp 2011 3635
imp 3634 3636
imp 1751 1840
all 3638
all 3639
imp 3640 1788
imp 3641 89
imp 3642 89
imp 237 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
= 727 1774
imp 3652 89
all 3653
imp 3654 89
+ 1779 117
= 17 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3655 3661
imp 3662 89
imp 3663 89
imp 3640 3664
imp 3665 89
imp 3666 89
imp 237 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 109
imp 3651 3676
all 3677
v n14
* 5 3679
s 3680
+ 3681 1
= 3682 263
imp 3683 89
all 3684
imp 3685 89
+ 268 3680
= 132 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3686 3692
imp 3693 89
imp 256 3694
imp 994 3695
all 3696
all 3697
imp 3698 1078
imp 3699 89
imp 3700 89
imp 237 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3698 1029
imp 3710 89
imp 3711 89
imp 237 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 109
imp 3709 3721
all 3722
all 3723
spec 1094 574 1486
spec 3724 132 3725
spec 3678 316 3726
spec 3637 17 3727
imp 573 1768
all 3729
all 3730
= 3610 2613
imp 3732 89
all 3733
imp 3734 89
+ 2618 3608
= 17 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3735 3741
imp 3742 89
imp 3743 89
imp 3731 3744
imp 3745 89
imp 3746 89
imp 237 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
+ 1659 581
= 174 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 1768
all 3761
all 3762
* 581 117
s 3764
+ 3765 1
+ 785 257
s 3767
* 3768 5
s 3769
= 3766 3770
imp 3771 89
all 3772
imp 3773 89
* 1 3770
+ 3775 3764
= 17 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3774 3781
imp 3782 89
imp 3783 89
imp 3763 3784
imp 3785 89
imp 3786 89
imp 237 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 1813 3795
imp 745 1840
all 3797
all 3798
imp 3799 839
imp 3800 89
imp 3801 89
imp 237 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
+ 1752 574
= 174 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 1840
all 3816
all 3817
* 752 117
s 3819
+ 3820 1
+ 1264 132
s 3822
* 3823 5
s 3824
= 3821 3825
imp 3826 89
all 3827
imp 3828 89
* 1 3825
+ 3830 3819
= 17 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3829 3836
imp 3837 89
imp 3838 89
imp 3818 3839
imp 3840 89
imp 3841 89
imp 237 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3810 3850
all 3851
= 1650 1681
imp 3853 89
all 3854
imp 3855 89
+ 1686 574
= 17 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3856 3862
imp 3863 89
imp 3864 89
imp 1678 3865
imp 3866 89
imp 3867 89
imp 237 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 1771 3664
imp 3877 89
imp 3878 89
imp 237 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 745 3695
all 3888
all 3889
imp 3890 839
imp 3891 89
imp 3892 89
imp 237 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
+ 1824 574
= 174 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 3695
all 3907
all 3908
+ 1659 132
s 3910
* 3911 5
s 3912
= 1136 3913
imp 3914 89
all 3915
imp 3916 89
* 1 3913
+ 3918 1134
= 17 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3917 3924
imp 3925 89
imp 3926 89
imp 3909 3927
imp 3928 89
imp 3929 89
imp 237 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3901 3938
all 3939
all 3940
imp 3887 3941
v n15
* 5 3943
s 3944
+ 3945 1
= 3946 263
imp 3947 89
all 3948
imp 3949 89
+ 268 3944
= 132 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3950 3956
imp 3957 89
imp 256 3958
imp 745 3959
all 3960
all 3961
imp 3962 839
imp 3963 89
imp 3964 89
imp 237 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 1130 3959
all 3974
all 3975
imp 3976 1154
imp 3977 89
imp 3978 89
imp 237 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3973 3987
all 3988
all 3989
imp 3810 3990
all 3991
spec 1171 574 1486
spec 3992 257 3993
spec 3942 117 3994
mp 3876 3995 1486
spec 3852 5 3996
spec 3796 1 3997
mp 2129 3998 1486
subst 3755 537 132 1486 3999
mp 3607 3728 4000
mp 3581 4001 1486
= 316 316
= 1384 3123
imp 4004 89
spec 4005 1 1486
refl 316
law 4007
mp 4003 4006 4008
intro 4009
subst 2268 316 17 4002 4010
mp 3570 1486 4011
intro 4012
gen 4013
mp 3547 3566 4014
intro 4015
dne 4016
mp 320 1486 4017
intro 4018
gen 4019
mp 136 1486 4020
intro 4021
dne 4022
intro 4023
intro 4024
intro 4025
gen 4026
gen 4027
gen 4028
gen 4029
gen 4030
mp 1228 3545 4031
intro 4032
imp 855 1111
all 4034
all 4035
imp 4036 979
imp 4037 89
imp 4038 89
imp 237 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
+ 752 851
= 174 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 1111
all 4053
all 4054
+ 574 623
s 4056
* 4057 5
s 4058
= 1136 4059
imp 4060 89
all 4061
imp 4062 89
* 1 4059
+ 4064 1134
= 17 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4063 4070
imp 4071 89
imp 4072 89
imp 4055 4073
imp 4074 89
imp 4075 89
imp 237 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4047 4084
all 4085
imp 1167 4086
all 4087
+ 581 0
= 174 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 1010
all 4094
all 4095
* 132 117
s 4097
+ 4098 1
+ 257 0
s 4100
* 4101 5
s 4102
= 4099 4103
imp 4104 89
all 4105
imp 4106 89
* 1 4103
+ 4108 4097
= 17 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4107 4114
imp 4115 89
imp 4116 89
imp 4096 4117
imp 4118 89
imp 4119 89
imp 237 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 2605 4128
all 4129
ind 1167
+ 752 0
= 174 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 1111
all 4137
all 4138
+ 574 0
s 4140
* 4141 5
s 4142
= 727 4143
imp 4144 89
all 4145
imp 4146 89
* 1 4143
+ 4148 117
= 17 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4147 4154
imp 4155 89
imp 4156 89
imp 4139 4157
imp 4158 89
imp 4159 89
imp 237 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
= 1 69
= 70 17
imp 241 1111
all 4171
all 4172
imp 4173 951
imp 4174 89
imp 4175 89
imp 237 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 963
spec 965 117 1486
spec 4185 1 4186
mp 2605 4187 1486
subst 1487 1 51 4188 1518
spec 53 5 1486
subst 4170 51 1 4189 4190
refl 59
law 4192
subst 4169 59 5 4191 4193
imp 573 1111
all 4195
all 4196
= 1557 2613
imp 4198 89
all 4199
imp 4200 89
+ 2618 257
= 17 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 4201 4207
imp 4208 89
imp 4209 89
imp 4197 4210
imp 4211 89
imp 4212 89
imp 237 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
+ 117 0
= 1 4222
add0 17
law 4224
refl 3061
law 4226
subst 4223 3061 17 4225 4227
subst 4221 17 3061 4228 1486
subst 4168 5 59 4194 4229
intro 4230
gen 4231
mp 4130 4131 4232
= 5 3198
imp 4234 89
imp 2259 4235
imp 4236 89
imp 4237 89
all 4238
= 174 1614
imp 4240 89
all 4241
imp 4242 89
imp 4243 1280
all 4244
all 4245
s 625
* 4247 5
s 4248
= 727 4249
imp 4250 89
all 4251
imp 4252 89
* 1 4249
+ 4254 117
= 17 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4253 4260
imp 4261 89
imp 4262 89
imp 4246 4263
imp 4264 89
imp 4265 89
imp 237 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
* 1 574
= 5 4275
imp 4276 89
imp 2509 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4274 4282
imp 3429 979
imp 4284 89
imp 4285 89
imp 237 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
* 1 581
= 5 4295
imp 4296 89
imp 1813 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4294 4302
all 4303
spec 1051 132 1486
spec 4304 5 4305
spec 4283 1 4306
mp 4047 4307 1486
+ 785 1614
= 174 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 1280
all 4314
all 4315
* 574 132
s 4317
+ 4318 1
+ 581 625
s 4320
* 4321 5
s 4322
= 4319 4323
imp 4324 89
all 4325
imp 4326 89
* 1 4323
+ 4328 4317
= 17 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4327 4334
imp 4335 89
imp 4336 89
imp 4316 4337
imp 4338 89
imp 4339 89
imp 237 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
+ 1264 1679
= 174 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 1675
all 4354
all 4355
s 4048
* 4357 5
s 4358
= 727 4359
imp 4360 89
all 4361
imp 4362 89
* 1 4359
+ 4364 117
= 17 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4363 4370
imp 4371 89
imp 4372 89
imp 4356 4373
imp 4374 89
imp 4375 89
imp 237 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
* 316 257
* 3123 574
= 4386 1
* 117 3198
* 132 920
= 4389 1384
refl 5
law 4391
subst 1470 5 3198 1486 4392
refl 4388
law 4394
subst 4390 3198 5 4393 4395
* 1 859
= 1 4389
= 4389 1
* 1041 257
* 3015 1
* 5 1384
= 4401 4402
spec 86 1 1486
spec 85 117 4404
spec 4403 257 4405
= 4386 4275
* 1 132
= 1384 4408
spec 66 117 1486
spec 4409 1 4410
refl 4385
law 4412
subst 4407 316 1041 4411 4413
= 1 4386
* 3123 1
* 132 59
= 4416 4417
* 257 5
* 4419 1
* 257 59
= 4420 4421
all 4422
spec 86 117 1486
spec 4423 1 4424
spec 4418 257 4425
subst 4415 4385 4388 4426 4413
subst 4399 4385 4400 4414 4427
subst 4399 4400 4397 4406 4428
subst 4398 4388 4397 4429 4395
subst 4387 4400 4397 4406 4414
subst 4387 4397 4388 4430 4431
subst 4387 4388 153 4396 4432
imp 573 1675
all 4434
all 4435
* 3608 785
s 4437
+ 4438 1
= 4439 2613
imp 4440 89
all 4441
imp 4442 89
+ 2618 4437
= 17 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4443 4449
imp 4450 89
imp 4451 89
imp 4436 4452
imp 4453 89
imp 4454 89
imp 237 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
s 138
+ 132 173
+ 257 117
s 4466
= 4467 1
+ 17 132
+ 51 4469
+ 257 361
= 1 4471
= 4471 1
+ 51 17
+ 132 4474
+ 51 117
+ 257 4476
= 4477 1
+ 51 138
+ 51 4466
= 4480 294
+ 1 257
= 1255 4482
spec 15 132 1486
spec 4483 17 4484
refl 4479
law 4486
subst 4481 138 4469 4485 4487
+ 257 294
+ 51 1255
= 4489 4490
+ 574 8
+ 5 1902
= 4492 4493
all 4494
spec 34 132 1486
spec 4495 51 4496
spec 4491 17 4497
subst 4478 4479 4470 4488 4498
= 4471 1255
= 361 1
+ 1 117
= 118 4502
spec 15 17 1486
spec 4503 51 4504
+ 117 51
= 1 4506
= 4506 1
s 4222
= 4509 198
refl 3062
law 4511
subst 4510 3061 17 4225 4512
addS 17 0
law 4514
subst 4508 3062 173 4513 4515
refl 3056
law 4517
subst 4507 3056 173 4516 4518
subst 4501 3056 4474 4505 4519
refl 4465
law 4521
subst 4500 173 4474 4520 4522
subst 4473 4475 4470 4499 4523
subst 4472 4465 4470 4524 4522
+ 4469 51
+ 117 257
+ 4527 51
= 4528 1
+ 51 132
+ 17 4530
+ 117 294
+ 51 118
= 4532 4533
+ 132 8
+ 5 133
= 4535 4536
all 4537
spec 34 17 1486
spec 4538 51 4539
spec 4534 132 4540
+ 132 51
+ 17 4542
+ 257 51
+ 117 4544
= 4545 118
spec 4483 51 4484
refl 4543
law 4548
subst 4546 4542 4530 4547 4549
+ 4527 1
+ 117 1255
= 4551 4552
+ 132 5
+ 4554 1
= 4555 4535
all 4556
spec 23 17 1486
spec 4557 132 4558
spec 4553 51 4559
subst 4529 4543 4531 4550 4560
subst 4529 4531 4470 4541 4561
s 4469
= 1 4528
+ 4469 0
s 4565
+ 4527 0
s 4567
= 4568 198
add0 4469
law 4570
refl 4566
law 4572
subst 4569 4565 4469 4571 4573
addS 4469 0
law 4575
subst 4529 4566 4563 4574 4576
refl 4526
law 4578
subst 4564 4526 4563 4577 4579
= 4467 198
refl 4464
law 4582
subst 4581 138 4469 4485 4583
subst 4468 4563 4526 4580 4584
subst 4468 4526 4470 4562 4585
subst 4468 4470 4465 4525 4586
+ 785 581
= 174 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 1280
all 4593
all 4594
+ 581 257
s 4596
* 4597 5
s 4598
= 3583 4599
imp 4600 89
all 4601
imp 4602 89
* 1 4599
+ 4604 3097
= 17 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4603 4610
imp 4611 89
imp 4612 89
imp 4595 4613
imp 4614 89
imp 4615 89
imp 237 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
+ 1264 752
= 174 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 1675
all 4630
all 4631
s 1126
* 4633 5
s 4634
= 727 4635
imp 4636 89
all 4637
imp 4638 89
* 1 4635
+ 4640 117
= 17 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
imp 4648 89
imp 4632 4649
imp 4650 89
imp 4651 89
imp 237 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
s 4625
= 174 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 1675
all 4666
all 4667
s 4633
* 4669 5
s 4670
= 3432 4671
imp 4672 89
all 4673
imp 4674 89
* 1 4671
+ 4676 3430
= 17 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 4675 4682
imp 4683 89
imp 4684 89
imp 4668 4685
imp 4686 89
imp 4687 89
imp 237 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4660 4696
imp 855 1768
all 4698
all 4699
* 117 1264
s 4701
+ 4702 1
= 4703 864
imp 4704 89
all 4705
imp 4706 89
+ 869 4701
= 17 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4707 4713
imp 4714 89
imp 4715 89
imp 4700 4716
imp 4717 89
imp 4718 89
imp 237 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 3561 4727
all 4728
spec 892 257 1486
spec 4729 138 4730
spec 4697 316 4731
= 3766 4635
imp 4733 89
all 4734
imp 4735 89
+ 4640 3764
= 17 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4736 4742
imp 4743 89
imp 4744 89
imp 4632 4745
imp 4746 89
imp 4747 89
imp 237 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 2509 4756
spec 4757 1 1486
mp 2259 4758 1486
mp 4624 4732 4759
subst 4463 4464 4465 4587 4760
subst 4384 4385 153 4433 4761
intro 4762
mp 4234 1486 1486
intro 4764
intro 4765
mp 4236 1486 4766
intro 4767
dne 4768
mp 4234 4763 4769
intro 4770
mp 2259 1486 1486
intro 4772
intro 4773
mp 4236 1486 4774
intro 4775
dne 4776
mp 2259 4771 4777
intro 4778
mp 4237 4779 1486
mp 4348 1486 4780
intro 4781
gen 4782
mp 4239 4308 4783
intro 4784
dne 4785
intro 4786
gen 4787
intro 4788
gen 4789
mp 4088 4233 4790
intro 4791
gen 4792
gen 4793
gen 4794
mp 1172 4033 4795
intro 4796
imp 4243 1010
all 4798
all 4799
= 624 4249
imp 4801 89
all 4802
imp 4803 89
+ 4254 132
= 17 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4804 4810
imp 4811 89
imp 4812 89
imp 4800 4813
imp 4814 89
imp 4815 89
imp 237 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4800 4263
imp 4825 89
imp 4826 89
imp 237 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 109
imp 4824 4836
all 4837
all 4838
imp 1093 4839
all 4840
= 624 224
imp 4842 89
all 4843
imp 4844 89
+ 229 132
= 17 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4845 4851
imp 4852 89
imp 4853 89
imp 2580 4854
imp 4855 89
imp 4856 89
imp 237 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 2591 109
imp 4865 4866
all 4867
all 4868
ind 1093
= 17 1
mp 2591 2608 1486
subst 1487 1 51 4872 1518
spec 2606 5 2607
mp 4865 4874 1486
subst 4871 51 1 4873 4875
intro 4876
intro 4877
gen 4878
gen 4879
mp 4869 4870 4880
= 17 4408
imp 4882 89
imp 1371 4883
imp 4884 89
imp 4885 89
all 4886
= 727 3218
imp 4888 89
all 4889
imp 4890 89
+ 3223 117
= 17 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4891 4897
imp 4898 89
imp 4899 89
imp 3212 4900
imp 4901 89
imp 4902 89
imp 237 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 2193 4235
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4911 4916
imp 855 1280
all 4918
all 4919
imp 4920 979
imp 4921 89
imp 4922 89
imp 237 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 2775 4277
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4931 4936
all 4937
spec 1051 117 1486
spec 4938 17 4939
spec 4917 5 4940
mp 4824 4941 1486
= 17 3198
imp 4943 89
imp 2193 4944
imp 4945 89
imp 4946 89
all 4947
= 624 3218
imp 4949 89
all 4950
imp 4951 89
+ 3223 132
= 17 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4952 4958
imp 4959 89
imp 4960 89
imp 3212 4961
imp 4962 89
imp 4963 89
imp 237 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
= 727 3260
imp 4973 89
all 4974
imp 4975 89
+ 3265 117
= 17 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4976 4982
imp 4983 89
imp 4984 89
imp 3254 4985
imp 4986 89
imp 4987 89
imp 237 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 2697 4277
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 4996 5001
spec 4304 117 4305
spec 5002 5 5003
mp 4972 5004 1486
= 117 17
= 132 1
* 17 574
= 5008 1
mp 4943 1486 1486
intro 5010
intro 5011
mp 4945 1486 5012
intro 5013
dne 5014
refl 17
law 5016
subst 1347 17 3198 5015 5017
= 5008 4275
imp 1613 2860
imp 5020 89
imp 5021 89
imp 237 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
= 1557 1681
imp 5031 89
all 5032
imp 5033 89
+ 1686 257
= 17 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 5034 5040
imp 5041 89
imp 5042 89
imp 1678 5043
imp 5044 89
imp 5045 89
imp 237 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 2697 4871
imp 5054 5055
imp 3887 109
imp 1799 5057
all 5058
spec 5059 5 1486
spec 5056 1 5060
= 117 258
imp 5062 89
imp 5030 5063
mp 5030 1486 1486
intro 5065
intro 5066
mp 5064 1486 5067
intro 5068
dne 5069
mp 5030 5061 5070
mp 2193 1486 1486
intro 5072
intro 5073
mp 4945 1486 5074
intro 5075
dne 5076
mp 2193 5071 5077
refl 258
law 5079
subst 5019 5 1 5078 5080
subst 5009 3198 17 5018 5081
mp 5062 1486 1486
intro 5083
intro 5084
mp 5064 1486 5085
intro 5086
dne 5087
subst 5007 258 17 5082 5088
mp 5006 1486 5089
intro 5090
gen 5091
mp 4948 5005 5092
intro 5093
dne 5094
mp 37 1486 5095
intro 5096
gen 5097
mp 4887 4942 5098
intro 5099
dne 5100
intro 5101
intro 5102
gen 5103
gen 5104
intro 5105
gen 5106
mp 4841 4881 5107
gen 5108
mp 1095 4797 5109
intro 5110
+ 153 1
= 5112 17
imp 5113 89
all 5114
imp 5115 89
= 118 153
imp 5117 89
all 5118
imp 5119 89
= 133 151
imp 5121 89
all 5122
imp 5123 89
= 152 5
imp 5125 89
all 5126
imp 5127 89
imp 5128 697
imp 5124 5129
= 1255 17
imp 5131 89
all 5132
imp 5133 89
= 1255 5
imp 5135 89
all 5136
imp 5137 89
imp 113 5138
imp 5134 5139
all 5140
spec 130 17 1486
spec 5141 70 5142
spec 5130 5 5143
= 133 3123
imp 5145 89
all 5146
imp 5147 89
imp 307 5148
spec 337 17 1486
spec 5149 1 5150
imp 3521 307
imp 102 5152
spec 215 0 1486
spec 5153 1 5154
spec 102 1 1486
mp 102 5155 5156
subst 196 0 1 1486 2404
mp 196 1486 5158
intro 5159
mp 3521 5157 5160
mp 307 5151 5161
mp 5120 5144 5162
= 153 1
imp 5164 5128
spec 115 70 1486
spec 5165 5 5166
mp 1058 5167 1486
mp 5116 5163 5168
intro 5169
* 17 0
mul0 17
law 5172
= 153 316
refl 70
law 5175
subst 5174 1 0 1486 5176
subst 5164 5171 0 5173 5177
= 1 153
subst 5179 70 5 1486 5176
subst 4871 70 0 5178 5180
mp 1406 1486 5181
intro 5182
mp 197 5170 5183
mp 122 1486 5184
intro 5185
gen 5186
mp 1060 1486 5187
intro 5188
dne 5189
intro 5190
intro 5191
gen 5192
gen 5193
mp 1065 5111 5194
intro 5195
imp 990 307
all 5197
imp 1054 5198
all 5199
imp 962 307
all 5201
ind 1054
imp 2591 963
spec 965 5 1486
spec 5204 1 5205
mp 962 5206 1486
subst 1487 1 51 5207 1518
spec 97 51 1486
subst 307 51 1 5208 5209
intro 5210
gen 5211
mp 5202 5203 5212
= 5 4408
imp 5214 89
imp 1371 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 4835 5220
imp 4239 89
imp 4047 5222
all 5223
spec 1051 17 1486
spec 5224 5 5225
spec 5221 1 5226
mp 990 5227 1486
mp 1042 1486 1486
intro 5229
intro 5230
mp 1044 1486 5231
intro 5232
dne 5233
subst 1470 5 1041 5234 4392
spec 314 1 1486
spec 313 117 5236
imp 1371 307
spec 5238 1 1486
mp 1040 1486 1486
intro 5240
intro 5241
mp 1044 1486 5242
intro 5243
dne 5244
mp 1040 5239 5245
mp 307 5237 5246
mp 422 5247 1486
subst 307 1041 5 5235 5248
mp 303 1486 5249
intro 5250
gen 5251
mp 1047 5228 5252
intro 5253
dne 5254
intro 5255
gen 5256
intro 5257
gen 5258
mp 5200 5213 5259
intro 5260
gen 5261
mp 1057 5196 5262
intro 5263
imp 4887 89
= 117 3198
imp 5266 89
imp 2193 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
* 625 17
s 5273
= 7 5274
imp 5275 89
all 5276
imp 5277 89
* 1 5274
+ 5279 5
= 117 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5278 5285
imp 5286 89
imp 5287 89
all 5288
= 257 249
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 247 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
all 5299
spec 398 5 1486
spec 5300 1 5301
spec 396 117 5302
= 132 4275
imp 5304 89
imp 2697 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
spec 5308 1 1486
= 132 230
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 228 5316
imp 5317 89
= 574 249
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 247 5323
imp 5324 89
= 574 1103
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 1102 5330
imp 5331 89
imp 5325 5332
imp 1176 5333
all 5334
all 5335
= 174 1181
imp 5337 89
all 5338
imp 5339 89
+ 1186 17
= 132 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5340 5346
imp 5347 89
imp 5348 89
imp 5336 5349
imp 5350 89
imp 5351 89
imp 5318 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
spec 2191 17 1486
= 222 3019
imp 5359 89
all 5360
imp 5361 89
* 1 3019
+ 5363 51
= 117 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5362 5369
imp 5370 89
* 261 132
s 5372
= 997 5373
imp 5374 89
all 5375
imp 5376 89
* 1 5373
+ 5378 995
= 257 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5377 5384
imp 5385 89
imp 809 5386
imp 994 5387
all 5388
all 5389
imp 5390 5288
imp 5391 89
imp 5392 89
imp 5371 5393
imp 5394 89
spec 5355 5 1486
mp 5371 1486 1486
= 727 1679
imp 5398 89
all 5399
imp 5400 89
= 7 446
imp 5402 89
all 5403
imp 5404 89
* 1 446
+ 5406 5
= 574 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5405 5412
imp 5413 89
s 361
* 5415 257
s 5416
= 1098 5417
imp 5418 89
all 5419
imp 5420 89
* 1 5417
+ 5422 1096
= 574 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 5421 5428
imp 5429 89
imp 5414 5430
imp 5401 5431
* 261 574
s 5433
= 1267 5434
imp 5435 89
all 5436
imp 5437 89
* 1 5434
+ 5439 1265
= 581 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5438 5445
imp 5446 89
imp 590 5447
imp 3251 5448
all 5449
spec 5450 5 1486
spec 5432 1 5451
= 1915 1614
imp 5453 89
all 5454
imp 5455 89
= 727 752
imp 5457 89
all 5458
imp 5459 89
= 2063 5
imp 5461 89
all 5462
imp 5463 89
imp 5464 1582
imp 5460 5465
spec 1595 574 1596
spec 5466 851 5467
mp 994 5468 1486
spec 107 574 1486
mp 5456 5469 5470
mp 4243 5452 5471
mp 809 5472 1486
intro 5473
intro 5474
gen 5475
gen 5476
mp 5390 1486 5477
mp 5287 5478 1486
intro 5479
mp 5392 5397 5480
intro 5481
mp 5395 5396 5482
intro 5483
mp 5357 5358 5484
intro 5485
mp 2193 1486 5486
* 4247 17
s 5488
= 922 5489
imp 5490 89
all 5491
imp 5492 89
* 1 5489
+ 5494 920
= 117 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5493 5500
imp 5501 89
= 624 5489
imp 5503 89
all 5504
imp 5505 89
+ 5494 132
= 117 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5506 5512
imp 5513 89
* 3216 117
s 5515
= 1557 5516
imp 5517 89
all 5518
imp 5519 89
* 1 5516
+ 5521 257
= 132 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5520 5527
imp 5528 89
= 7 5516
imp 5530 89
all 5531
imp 5532 89
+ 5521 5
= 132 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 5533 5539
imp 5540 89
imp 5541 5007
imp 5529 5542
* 3258 132
s 5544
= 174 5545
imp 5546 89
all 5547
imp 5548 89
* 1 5545
+ 5550 17
= 257 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5549 5556
imp 5557 89
= 7 5545
imp 5559 89
all 5560
imp 5561 89
+ 5550 5
= 257 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5562 5568
imp 5569 89
imp 5570 109
imp 5558 5571
all 5572
= 174 446
imp 5574 89
all 5575
imp 5576 89
+ 5406 17
= 574 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5577 5583
imp 5584 89
imp 5414 109
imp 5585 5586
all 5587
all 5588
= 581 524
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 522 5594
imp 5595 89
= 581 679
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 678 5601
imp 5602 89
imp 5603 109
imp 5596 5604
all 5605
all 5606
all 5607
spec 692 17 1486
spec 5608 5 5609
spec 5589 623 5610
spec 5573 117 5611
spec 5543 3198 5612
mp 5514 5613 1486
= 1557 625
imp 5615 89
all 5616
imp 5617 89
= 1650 851
imp 5619 89
all 5620
imp 5621 89
* 851 117
s 5623
= 7 5624
imp 5625 89
all 5626
imp 5627 89
* 1 5624
+ 5629 5
= 132 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5628 5635
imp 5636 89
= 822 5516
imp 5638 89
all 5639
imp 5640 89
+ 5521 820
= 132 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5641 5647
imp 5648 89
imp 5637 5649
imp 5622 5650
imp 4243 5387
all 5652
spec 5653 132 1486
spec 5651 1 5654
spec 97 623 1486
mp 5618 5655 5656
mp 5287 5657 1486
mp 5502 5614 5658
mp 5266 5487 5659
intro 5660
mp 5269 5311 5661
intro 5662
mp 5310 1486 5663
intro 5664
gen 5665
mp 5289 5303 5666
intro 5667
dne 5668
intro 5669
mp 978 1486 1486
intro 5671
intro 5672
mp 980 1486 5673
intro 5674
dne 5675
mp 978 5670 5676
intro 5677
mp 858 1486 1486
intro 5679
intro 5680
mp 980 1486 5681
intro 5682
dne 5683
mp 858 5678 5684
intro 5685
mp 981 1486 1486
intro 5687
intro 5688
mp 983 1486 5689
intro 5690
dne 5691
mp 981 5686 5692
intro 5693
mp 237 1486 1486
intro 5695
intro 5696
mp 983 1486 5697
intro 5698
dne 5699
mp 237 5694 5700
intro 5701
mp 984 5702 1486
mp 5272 1486 5703
intro 5704
gen 5705
mp 986 1486 5706
intro 5707
dne 5708
mp 5265 1486 5709
intro 5710
gen 5711
mp 989 1486 5712
intro 5713
dne 5714
intro 5715
gen 5716
gen 5717
gen 5718
mp 1052 5264 5719
intro 5720
= 5 51
= 17 51
= 624 3019
imp 5724 89
all 5725
imp 5726 89
+ 5363 132
= 117 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 5727 5733
imp 5734 89
= 7 3019
imp 5736 89
all 5737
imp 5738 89
+ 5363 5
= 117 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5739 5745
imp 5746 89
= 117 1
imp 5747 5748
imp 5735 5749
= 174 3030
imp 5751 89
all 5752
imp 5753 89
* 1 3030
+ 5755 17
= 132 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 5754 5761
imp 5762 89
= 7 3030
imp 5764 89
all 5765
imp 5766 89
+ 5755 5
= 132 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5767 5773
imp 5774 89
imp 5775 109
imp 5763 5776
all 5777
= 574 524
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 522 5783
imp 5784 89
= 574 679
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 678 5790
imp 5791 89
imp 5792 109
imp 5785 5793
all 5794
all 5795
all 5796
spec 692 5 1486
spec 5797 1 5798
spec 690 0 5799
spec 5778 17 5800
spec 5750 51 5801
mp 950 5802 1486
mp 237 5803 1486
intro 5804
mp 950 1486 1486
intro 5806
intro 5807
mp 952 1486 5808
intro 5809
dne 5810
mp 950 5805 5811
intro 5812
mp 938 1486 1486
intro 5814
intro 5815
mp 952 1486 5816
intro 5817
dne 5818
mp 938 5813 5819
intro 5820
mp 953 1486 1486
intro 5822
intro 5823
mp 955 1486 5824
intro 5825
dne 5826
mp 953 5821 5827
intro 5828
mp 955 1486 5697
intro 5830
dne 5831
mp 237 5829 5832
intro 5833
mp 956 5834 1486
mp 5723 1486 5835
intro 5836
gen 5837
mp 958 1486 5838
intro 5839
dne 5840
mp 5722 1486 5841
intro 5842
gen 5843
mp 961 1486 5844
intro 5845
dne 5846
intro 5847
gen 5848
gen 5849
mp 966 5721 5850
intro 5851
* 623 17
+ 5853 1
= 5854 153
imp 5855 89
all 5856
imp 5857 89
= 908 5853
imp 5859 89
all 5860
imp 5861 89
* 625 117
= 1136 5863
imp 5864 89
all 5865
imp 5866 89
+ 5863 1
= 5868 5
imp 5869 89
all 5870
imp 5871 89
= 1136 5
imp 5873 89
all 5874
imp 5875 89
imp 5872 5876
imp 5867 5877
= 4319 17
imp 5879 89
all 5880
imp 5881 89
= 4319 5
imp 5883 89
all 5884
imp 5885 89
imp 113 5886
imp 5882 5887
all 5888
s 153
spec 130 5890 1486
spec 5889 2612 5891
spec 5878 70 5892
+ 151 51
+ 5894 1
= 5895 5853
imp 5896 89
all 5897
imp 5898 89
= 908 5894
imp 5900 89
all 5901
imp 5902 89
+ 1134 51
= 1136 5904
imp 5905 89
all 5906
imp 5907 89
+ 5904 1
= 5909 5
imp 5910 89
all 5911
imp 5912 89
imp 5913 5876
imp 5908 5914
+ 153 51
spec 5889 5916 5891
spec 5915 2612 5917
= 5890 5916
= 907 1
imp 5920 5876
spec 115 5890 1486
spec 5921 5916 5922
* 5 117
+ 51 5924
= 1 5894
= 5894 1
+ 5924 51
* 17 132
+ 5929 1
+ 1 5929
= 5930 5931
spec 15 5924 1486
spec 5932 51 5933
+ 1 51
= 5894 5935
spec 4409 5 4410
refl 5916
law 5938
subst 5936 153 5924 5937 5939
subst 5927 5928 5925 5934 5940
subst 5926 5916 5925 5941 5939
s 5924
+ 5929 51
= 1 5944
= 5944 1
+ 5924 0
s 5947
+ 5929 0
s 5949
= 5950 198
add0 5924
law 5952
refl 5948
law 5954
subst 5951 5947 5924 5953 5955
addS 5924 0
law 5957
subst 5946 5948 5943 5956 5958
refl 5928
law 5960
subst 5945 5928 5943 5959 5961
= 907 198
refl 5890
law 5964
subst 5963 153 5924 5937 5965
subst 5920 5943 5928 5962 5966
subst 5920 5928 5925 5934 5967
subst 5920 5925 5916 5942 5968
mp 5919 5923 5969
mp 5903 5918 5970
+ 151 17
+ 5972 1
= 5973 5853
imp 5974 89
all 5975
imp 5976 89
= 5895 5972
imp 5978 89
all 5979
imp 5980 89
+ 1134 117
= 5909 5982
imp 5983 89
all 5984
imp 5985 89
+ 5982 1
= 5987 5
imp 5988 89
all 5989
imp 5990 89
imp 5991 5913
imp 5986 5992
+ 4317 51
+ 5994 1
= 5995 17
imp 5996 89
all 5997
imp 5998 89
= 5995 5
imp 6000 89
all 6001
imp 6002 89
imp 113 6003
imp 5999 6004
all 6005
+ 153 5
spec 130 5916 1486
spec 6006 6007 6008
spec 5993 2612 6009
= 152 151
imp 6011 89
all 6012
imp 6013 89
+ 1134 1
= 6015 1134
imp 6016 89
all 6017
imp 6018 89
+ 1134 5
= 5909 6020
imp 6021 89
all 6022
imp 6023 89
imp 307 6024
imp 6019 6025
+ 4317 1
= 6027 4317
imp 6028 89
all 6029
imp 6030 89
+ 4317 17
+ 6032 1
+ 4317 5
= 6033 6034
imp 6035 89
all 6036
imp 6037 89
imp 113 6038
imp 6031 6039
all 6040
* 581 257
+ 6042 1
= 6043 117
imp 6044 89
all 6045
imp 6046 89
+ 6042 17
+ 6048 1
= 6049 140
imp 6050 89
all 6051
imp 6052 89
imp 113 6053
imp 6047 6054
all 6055
all 6056
spec 149 153 1486
spec 6057 153 6058
spec 6041 51 6059
spec 6026 5 6060
spec 97 153 1486
mp 6014 6061 6062
mp 303 6063 1486
mp 5981 6010 6064
= 6007 2612
= 5972 1
imp 6067 5991
spec 115 6007 1486
spec 6068 2612 6069
+ 5 5924
= 1 5853
= 5853 1
* 4476 5
* 4530 17
= 6075 1
+ 223 153
+ 3018 151
= 6078 1
+ 5 153
+ 17 151
= 6081 25
refl 6080
law 6083
subst 6082 153 5924 5937 6084
+ 1 151
= 6078 6086
refl 6077
law 6088
subst 6087 223 5 3076 6089
subst 6079 6080 6071 6085 6090
* 4530 1
+ 55 1384
= 6092 6093
* 3049 1
+ 55 59
= 6095 6096
all 6097
spec 80 51 1486
spec 6098 117 6099
spec 6094 5 6100
subst 6076 6077 6071 6091 6101
= 5853 1308
= 623 1
+ 1 132
= 133 6105
spec 15 117 1486
spec 6106 51 6107
= 1 4542
= 4542 1
+ 132 0
s 6111
= 6112 198
add0 117
law 6114
refl 4509
law 6116
subst 6113 4222 117 6115 6117
addS 117 0
law 6119
subst 6110 4509 361 6118 6120
refl 4506
law 6122
subst 6109 4506 361 6121 6123
subst 6104 4506 4476 6108 6124
refl 2612
law 6126
subst 6103 361 4476 6125 6127
subst 6073 6074 6071 6102 6128
subst 6072 2612 6071 6129 6127
+ 5924 5
spec 5932 5 5933
= 5972 42
refl 6007
law 6134
subst 6133 153 5924 5937 6135
subst 6067 6131 6071 6132 6136
subst 6067 6071 2612 6130 6137
mp 6066 6070 6138
mp 5977 6065 6139
mp 5899 5971 6140
mp 5862 5893 6141
= 5868 3123
imp 6143 89
all 6144
imp 6145 89
imp 126 6146
imp 1606 6147
* 851 17
+ 6149 1
= 6150 4419
imp 6151 89
all 6152
imp 6153 89
imp 113 6154
imp 1654 6155
all 6156
* 1614 17
+ 6158 1
= 6159 153
imp 6160 89
all 6161
imp 6162 89
imp 113 6163
imp 1747 6164
all 6165
all 6166
spec 162 361 1486
spec 6167 17 6168
spec 6157 5 6169
spec 6148 1 6170
mp 906 6171 1486
mp 113 6172 1486
mp 5858 6142 6173
intro 6174
intro 6175
intro 6176
gen 6177
gen 6178
gen 6179
gen 6180
mp 919 5852 6181
intro 6182
imp 209 89
spec 621 1 1486
spec 620 5 6185
mp 6184 6186 1486
mp 191 1486 6187
intro 6188
dne 6189
intro 6190
gen 6191
gen 6192
mp 902 6183 6193
intro 6194
imp 990 89
all 6196
imp 6197 89
imp 896 6198
all 6199
imp 962 89
all 6201
imp 6202 89
ind 896
spec 6201 51 1486
spec 292 1 1486
mp 292 6205 6206
intro 6207
mp 6203 6204 6208
imp 4835 89
all 6210
imp 6211 89
spec 6210 1308 1486
s 3003
+ 6214 1
= 6215 4249
imp 6216 89
all 6217
imp 6218 89
+ 4254 3003
= 17 6220
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 6219 6225
imp 6226 89
imp 6227 89
imp 4800 6228
imp 6229 89
imp 6230 89
imp 237 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 1040 6239
* 117 581
s 6241
+ 6242 1
= 6243 864
imp 6244 89
all 6245
imp 6246 89
+ 869 6241
= 17 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6247 6253
imp 6254 89
imp 6255 89
imp 4036 6256
imp 6257 89
imp 6258 89
imp 237 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 1125 6267
all 6268
spec 892 17 1486
spec 6269 5 6270
spec 6240 1 6271
mp 850 6272 1486
mp 889 6213 6273
intro 6274
mp 6212 1486 6275
intro 6276
gen 6277
mp 895 1486 6278
intro 6279
dne 6280
intro 6281
gen 6282
mp 6200 6209 6283
gen 6284
mp 898 6195 6285
intro 6286
* 132 574
s 6288
+ 6289 1
= 6290 4249
imp 6291 89
all 6292
imp 6293 89
+ 4254 6288
= 17 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6294 6300
imp 6301 89
imp 6302 89
imp 4800 6303
imp 6304 89
imp 6305 89
imp 237 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
* 257 581
s 6315
+ 6316 1
= 6317 3218
imp 6318 89
all 6319
imp 6320 89
+ 3223 6315
= 17 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6321 6327
imp 6328 89
imp 6329 89
imp 3212 6330
imp 6331 89
imp 6332 89
imp 237 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
= 7 443
imp 6342 89
all 6343
imp 6344 89
* 1 443
+ 6346 5
= 574 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6345 6352
imp 6353 89
imp 6354 256
imp 3209 6355
all 6356
all 6357
imp 6358 89
imp 6329 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 590 256
imp 3251 6367
all 6368
all 6369
imp 6370 89
imp 4984 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
= 785 754
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 751 6384
imp 6385 89
imp 6386 256
imp 745 6387
all 6388
all 6389
imp 6390 89
imp 741 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
all 6399
all 6400
spec 777 5 1486
spec 6401 1 6402
spec 775 361 6403
spec 6379 5929 6404
* 574 752
s 6406
+ 6407 1
= 6408 3260
imp 6409 89
all 6410
imp 6411 89
+ 3265 6406
= 17 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6412 6418
imp 6419 89
imp 6420 89
imp 3254 6421
imp 6422 89
imp 6423 89
imp 237 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
* 581 785
s 6433
+ 6434 1
= 6435 3304
imp 6436 89
all 6437
imp 6438 89
+ 3309 6433
= 17 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6439 6445
imp 6446 89
imp 6447 89
imp 3301 6448
imp 6449 89
imp 6450 89
imp 237 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
= 117 230
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 228 6464
imp 6465 89
= 257 1272
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 1271 6471
imp 6472 89
imp 5296 6473
imp 3251 6474
all 6475
all 6476
= 117 6413
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6412 6482
imp 6483 89
imp 6484 89
imp 6477 6485
imp 6486 89
imp 6487 89
imp 6466 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
spec 6457 5 1486
spec 6491 1 1486
= 222 3030
imp 6496 89
all 6497
imp 6498 89
+ 5755 51
= 132 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6499 6505
imp 6506 89
= 294 851
imp 6508 89
all 6509
imp 6510 89
= 294 1614
imp 6512 89
all 6513
imp 6514 89
= 7 3110
imp 6516 89
all 6517
imp 6518 89
* 1 3110
+ 6520 5
= 257 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 6519 6526
imp 6527 89
imp 6528 5747
imp 6515 6529
spec 6357 0 1486
spec 6530 51 6531
spec 298 257 1486
mp 6511 6532 6533
mp 6507 6534 1486
mp 237 1486 6535
= 5 581
imp 6537 89
* 261 257
s 6539
= 1098 6540
imp 6541 89
all 6542
imp 6543 89
* 1 6540
+ 6545 1096
= 574 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6544 6551
imp 6552 89
+ 261 1
= 6554 1679
imp 6555 89
all 6556
imp 6557 89
+ 5415 1
= 6559 1772
imp 6560 89
all 6561
imp 6562 89
* 5415 574
s 6564
= 7 6565
imp 6566 89
all 6567
imp 6568 89
* 1 6565
+ 6570 5
= 581 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6569 6576
imp 6577 89
* 5415 132
s 6579
= 7 6580
imp 6581 89
all 6582
imp 6583 89
* 1 6580
+ 6585 5
= 257 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6584 6591
imp 6592 89
imp 6578 6593
imp 6563 6594
* 1 752
imp 761 6354
imp 3298 6597
all 6598
spec 6599 6 1486
spec 6595 6596 6600
= 6559 6
imp 6602 89
all 6603
imp 6604 89
imp 1582 6605
spec 180 6 1486
spec 6606 581 6607
mp 1176 6608 1486
mp 6558 6601 6609
= 727 785
imp 6611 89
all 6612
imp 6613 89
* 361 574
s 6615
= 7 6616
imp 6617 89
all 6618
imp 6619 89
* 1 6616
+ 6621 5
= 581 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6620 6627
imp 6628 89
= 1267 6565
imp 6630 89
all 6631
imp 6632 89
+ 6570 1265
= 581 6634
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 6633 6639
imp 6640 89
imp 6629 6641
imp 6614 6642
* 261 581
s 6644
= 1662 6645
imp 6646 89
all 6647
imp 6648 89
* 1 6645
+ 6650 1660
= 752 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6649 6656
imp 6657 89
imp 761 6658
imp 1658 6659
all 6660
spec 6661 5 1486
spec 6643 1 6662
mp 1176 6663 1486
all 6599
imp 3343 795
all 6666
all 6667
= 727 1772
imp 6669 89
all 6670
imp 6671 89
imp 686 6629
imp 6672 6673
imp 6668 6674
s 1752
= 174 6676
imp 6677 89
all 6678
imp 6679 89
* 173 785
s 6681
= 7 6682
imp 6683 89
all 6684
imp 6685 89
* 1 6682
+ 6687 5
= 1264 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6686 6693
imp 6694 89
imp 6695 761
imp 6680 6696
all 6697
all 6698
imp 6354 761
imp 3298 6700
imp 6699 6701
all 6702
* 173 1264
s 6704
= 7 6705
imp 6706 89
all 6707
imp 6708 89
* 1 6705
+ 6710 5
= 1659 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6709 6716
imp 6717 89
imp 6718 794
imp 573 6719
all 6720
all 6721
imp 590 794
imp 802 6723
imp 6722 6724
all 6725
all 6726
* 173 1659
s 6728
= 7 6729
imp 6730 89
all 6731
imp 6732 89
* 1 6729
+ 6734 5
= 1752 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6733 6740
imp 6741 89
= 1264 583
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 580 6747
imp 6748 89
imp 6742 6749
imp 573 6750
all 6751
all 6752
= 752 705
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 703 6758
imp 6759 89
imp 6760 6695
imp 802 6761
imp 6753 6762
all 6763
all 6764
all 6765
* 173 1752
s 6767
= 7 6768
imp 6769 89
all 6770
imp 6771 89
* 1 6768
+ 6773 5
= 1824 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6772 6779
imp 6780 89
imp 6781 590
imp 573 6782
all 6783
all 6784
imp 809 6718
imp 802 6786
imp 6785 6787
all 6788
all 6789
all 6790
all 6791
= 3679 787
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 784 6797
imp 6798 89
imp 6799 590
imp 573 6800
all 6801
all 6802
= 1752 583
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 580 6808
imp 6809 89
imp 809 6810
imp 802 6811
imp 6803 6812
all 6813
all 6814
all 6815
all 6816
all 6817
spec 818 257 1486
spec 6818 132 6819
spec 6792 117 6820
spec 6766 17 6821
spec 6727 1614 6822
spec 6703 5 6823
spec 6675 1 6824
mp 6665 6825 1486
mp 3209 6826 1486
mp 256 6827 1486
mp 6354 6664 6828
mp 6553 6610 6829
intro 6830
= 25 752
imp 6832 89
all 6833
imp 6834 89
imp 4871 89
imp 6836 1582
imp 126 6837
spec 215 5 1486
spec 6838 581 6839
= 727 6
imp 6841 89
all 6842
imp 6843 89
imp 6844 126
spec 330 5 1486
spec 6845 581 6846
mp 3209 6847 1486
mp 6835 6840 6848
mp 6538 6849 1486
mp 1176 6831 6850
mp 1110 1486 6851
intro 6852
* 17 1264
s 6854
+ 6855 1
s 6
* 6857 132
s 6858
= 6856 6859
imp 6860 89
all 6861
imp 6862 89
* 1 6859
+ 6864 6854
= 257 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6863 6870
imp 6871 89
subst 1470 5 581 1486 4392
* 3347 132
s 6874
= 1267 6875
imp 6876 89
all 6877
imp 6878 89
* 1 6875
+ 6880 1265
= 257 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 6879 6886
imp 6887 89
* 1679 117
s 6889
= 7 6890
imp 6891 89
all 6892
imp 6893 89
* 1 6890
+ 6895 5
= 132 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6894 6901
imp 6902 89
= 1743 6890
imp 6904 89
all 6905
imp 6906 89
+ 6895 581
= 132 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 6907 6913
imp 6914 89
+ 1679 1
* 1772 132
s 6917
= 6916 6918
imp 6919 89
all 6920
imp 6921 89
* 1 6918
+ 6923 752
= 257 6924
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
imp 6922 6929
imp 6930 89
= 7 6918
imp 6932 89
all 6933
imp 6934 89
+ 6923 5
= 257 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6935 6941
imp 6942 89
= 581 1
imp 6943 6944
imp 6931 6945
* 3294 257
s 6947
= 174 6948
imp 6949 89
all 6950
imp 6951 89
* 1 6948
+ 6953 17
= 574 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6952 6959
imp 6960 89
= 7 6948
imp 6962 89
all 6963
imp 6964 89
+ 6953 5
= 574 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6965 6971
imp 6972 89
imp 6973 109
imp 6961 6974
all 6975
= 174 6616
imp 6977 89
all 6978
imp 6979 89
+ 6621 17
= 581 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6980 6986
imp 6987 89
imp 6629 109
imp 6988 6989
all 6990
all 6991
= 752 524
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 522 6997
imp 6998 89
= 752 679
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 678 7004
imp 7005 89
imp 7006 109
imp 6999 7007
all 7008
all 7009
all 7010
spec 692 117 1486
spec 7011 17 7012
spec 6992 581 7013
spec 6976 574 7014
spec 6946 1 7015
* 1679 257
s 7017
= 1743 7018
imp 7019 89
all 7020
imp 7021 89
* 1 7018
+ 7023 581
= 574 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7022 7029
imp 7030 89
= 6916 1679
imp 7032 89
all 7033
imp 7034 89
+ 1772 1
= 7036 1772
imp 7037 89
all 7038
imp 7039 89
* 1772 574
s 7041
= 7 7042
imp 7043 89
all 7044
imp 7045 89
* 1 7042
+ 7047 5
= 581 7048
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 7046 7053
imp 7054 89
imp 7055 6943
imp 7040 7056
spec 6599 581 1486
spec 7057 574 7058
spec 97 1614 1486
mp 7035 7059 7060
mp 7031 7061 1486
mp 6915 7016 7062
= 174 487
imp 7064 89
all 7065
imp 7066 89
* 1 487
+ 7068 17
= 257 7069
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 7067 7074
imp 7075 89
subst 7076 5 581 1486 1486
mp 6903 7063 7077
subst 6888 574 1 7078 1486
subst 6872 581 5 6873 7079
mp 1110 1486 7080
intro 7081
mp 6538 6853 7082
intro 7083
dne 7084
intro 7085
intro 7086
gen 7087
gen 7088
mp 3212 1486 7089
mp 6329 7090 1486
intro 7091
mp 6332 6536 7092
intro 7093
mp 6335 6495 7094
intro 7095
mp 6493 6494 7096
intro 7097
intro 7098
mp 6358 1486 1486
intro 7100
intro 7101
mp 6360 1486 7102
intro 7103
dne 7104
mp 6358 7099 7105
intro 7106
mp 6329 1486 1486
intro 7108
intro 7109
mp 6360 1486 7110
intro 7111
dne 7112
mp 6329 7107 7113
intro 7114
mp 6361 7115 1486
mp 6459 1486 7116
intro 7117
gen 7118
mp 6363 1486 7119
intro 7120
dne 7121
mp 6432 1486 7122
intro 7123
gen 7124
mp 6366 6405 7125
intro 7126
dne 7127
intro 7128
mp 741 1486 1486
intro 7130
intro 7131
mp 840 1486 7132
intro 7133
dne 7134
mp 741 7129 7135
intro 7136
mp 838 1486 1486
intro 7138
intro 7139
mp 840 1486 7140
intro 7141
dne 7142
mp 838 7137 7143
intro 7144
mp 841 1486 1486
intro 7146
intro 7147
mp 843 1486 7148
intro 7149
dne 7150
mp 841 7145 7151
intro 7152
mp 843 1486 5697
intro 7154
dne 7155
mp 237 7153 7156
intro 7157
mp 844 7158 1486
mp 6341 1486 7159
intro 7160
gen 7161
mp 846 1486 7162
intro 7163
dne 7164
mp 6314 1486 7165
intro 7166
gen 7167
mp 849 1486 7168
intro 7169
dne 7170
intro 7171
gen 7172
gen 7173
gen 7174
mp 893 6287 7175
intro 7176
* 361 581
s 7178
= 7 7179
imp 7180 89
all 7181
imp 7182 89
* 1 7179
+ 7184 5
= 752 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 7183 7190
imp 7191 89
imp 7192 89
all 7193
imp 794 89
all 7195
imp 7196 89
= 1264 249
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 247 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
all 7207
spec 398 574 1486
spec 7208 257 7209
spec 7197 5 7210
= 174 7179
imp 7212 89
all 7213
imp 7214 89
+ 7184 17
= 752 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 7215 7221
imp 7222 89
* 623 752
s 7224
= 7 7225
imp 7226 89
all 7227
imp 7228 89
* 1 7225
+ 7230 5
= 785 7231
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 7229 7236
imp 7237 89
* 623 574
s 7239
= 174 7240
imp 7241 89
all 7242
imp 7243 89
* 1 7240
+ 7245 17
= 581 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7244 7251
imp 7252 89
= 7 7240
imp 7254 89
all 7255
imp 7256 89
+ 7245 5
= 581 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 7257 7263
imp 7264 89
imp 7265 109
imp 7253 7266
* 625 581
s 7268
= 174 7269
imp 7270 89
all 7271
imp 7272 89
* 1 7269
+ 7274 17
= 752 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7273 7280
imp 7281 89
= 7 7269
imp 7283 89
all 7284
imp 7285 89
+ 7274 5
= 752 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7286 7292
imp 7293 89
imp 7294 109
imp 7282 7295
all 7296
* 361 752
s 7298
= 174 7299
imp 7300 89
all 7301
imp 7302 89
* 1 7299
+ 7304 17
= 785 7305
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 7303 7310
imp 7311 89
= 7 7299
imp 7313 89
all 7314
imp 7315 89
+ 7304 5
= 785 7317
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 7316 7322
imp 7323 89
imp 7324 109
imp 7312 7325
all 7326
all 7327
= 1264 524
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 522 7333
imp 7334 89
= 1264 679
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 678 7340
imp 7341 89
imp 7342 109
imp 7335 7343
all 7344
all 7345
all 7346
spec 692 257 1486
spec 7347 132 7348
spec 7328 17 7349
spec 7297 1 7350
spec 7267 5 7351
= 727 132
imp 7353 89
all 7354
imp 7355 89
= 624 257
imp 7357 89
all 7358
imp 7359 89
imp 7238 7265
imp 7360 7361
imp 745 6696
all 7363
spec 7364 17 1486
spec 7362 1 7365
mp 7356 7366 1486
mp 7192 7367 1486
mp 5414 7352 7368
mp 5585 7369 1486
subst 7238 1 5 7370 1486
mp 7223 1486 7371
intro 7372
gen 7373
mp 7194 7211 7374
intro 7375
dne 7376
intro 7377
intro 7378
intro 7379
gen 7380
gen 7381
gen 7382
gen 7383
gen 7384
gen 7385
gen 7386
mp 819 7177 7387
intro 7388
imp 426 346
imp 307 7390
all 7391
+ 257 17
+ 7393 1
= 7394 5
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 7392 7399
imp 7400 89
imp 7401 89
imp 307 7402
imp 7403 89
imp 7404 89
all 7405
+ 574 117
+ 7407 1
= 7408 5
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 349 7413
imp 7414 89
imp 7415 89
imp 307 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
spec 359 118 1486
spec 7421 5 7422
imp 794 256
imp 994 7424
all 7425
all 7426
imp 7427 89
imp 1077 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 761 712
imp 745 7437
all 7438
all 7439
imp 7440 89
all 7441
imp 1566 346
imp 307 7443
all 7444
= 1902 5
imp 7446 89
all 7447
imp 7448 89
imp 794 712
imp 994 7450
all 7451
all 7452
imp 7453 89
all 7454
imp 7455 89
imp 7449 7456
imp 7445 7457
imp 307 7458
imp 6695 712
imp 573 7460
all 7461
all 7462
imp 7463 89
all 7464
imp 7465 89
imp 1919 7466
imp 349 7467
imp 307 7468
all 7469
= 1659 583
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 580 7475
imp 7476 89
imp 7477 712
imp 573 7478
all 7479
all 7480
imp 7481 89
all 7482
imp 7483 89
imp 5464 7484
imp 349 7485
imp 307 7486
all 7487
all 7488
spec 725 132 1486
spec 7489 117 7490
spec 7470 17 7491
spec 7459 1 7492
mp 307 7493 1486
mp 7392 7494 1486
= 1255 7393
imp 7496 89
all 7497
imp 7498 89
= 1902 7407
imp 7500 89
all 7501
imp 7502 89
imp 7412 7449
imp 7503 7504
= 1915 17
imp 7506 89
all 7507
imp 7508 89
imp 113 1919
imp 7509 7510
all 7511
spec 130 132 1486
spec 7512 4554 7513
spec 7505 1 7514
= 4554 4554
spec 7497 5 1486
refl 4554
law 7518
mp 7516 7517 7519
intro 7520
mp 7499 7515 7521
mp 7398 7522 1486
mp 5138 7495 7523
= 1557 1181
imp 7525 89
all 7526
imp 7527 89
+ 1186 257
= 17 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 7528 7534
imp 7535 89
imp 6695 256
imp 1176 7537
all 7538
all 7539
imp 7540 89
imp 7536 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
s 5863
= 624 7550
imp 7551 89
all 7552
imp 7553 89
* 1 7550
+ 7555 132
= 5 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 7554 7561
imp 7562 89
= 132 6347
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 6345 7568
imp 7569 89
= 117 6347
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 6345 7575
imp 7576 89
imp 7570 7577
imp 994 7578
all 7579
all 7580
imp 7581 89
imp 7563 7582
imp 7583 89
imp 7584 89
all 7585
imp 1566 478
imp 307 7587
all 7588
imp 1910 559
imp 307 7590
all 7591
* 851 132
s 7593
= 174 7594
imp 7595 89
all 7596
imp 7597 89
* 1 7594
+ 7599 17
= 5 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7598 7605
imp 7606 89
= 257 583
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 580 7612
imp 7613 89
imp 7614 597
imp 1176 7615
all 7616
all 7617
imp 7618 89
imp 7607 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 342 7624
imp 7592 7625
imp 555 7626
imp 342 430
imp 307 7628
all 7629
= 5 5578
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 5577 7635
imp 7636 89
= 574 754
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 751 7642
imp 7643 89
= 117 754
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 751 7649
imp 7650 89
imp 7644 7651
imp 573 7652
all 7653
all 7654
imp 7655 89
imp 7637 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 426 7661
imp 7630 7662
imp 422 7663
all 7664
spec 613 1 1486
spec 612 5 7666
spec 7665 117 7667
spec 7627 17 7668
mp 303 7669 1486
mp 7589 7670 1486
= 7408 17
imp 7672 89
all 7673
imp 7674 89
= 118 7407
imp 7676 89
all 7677
imp 7678 89
+ 581 132
= 133 7680
imp 7681 89
all 7682
imp 7683 89
+ 7680 1
= 7685 5
imp 7686 89
all 7687
imp 7688 89
imp 7689 697
imp 7684 7690
spec 5141 7393 5142
spec 7691 5 7692
+ 17 257
= 7694 7393
spec 7677 257 1486
spec 4503 257 4504
mp 7695 7696 7697
intro 7698
mp 7679 7693 7699
mp 7675 7700 1486
mp 122 7671 7701
= 1650 1616
imp 7703 89
all 7704
imp 7705 89
+ 1621 574
= 17 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7706 7712
imp 7713 89
imp 6718 256
imp 1610 7715
all 7716
all 7717
imp 7718 89
imp 7714 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
spec 7725 1 1486
imp 794 7577
imp 994 7729
all 7730
all 7731
imp 7732 89
imp 7563 7733
imp 7734 89
spec 7544 17 1486
mp 7563 1486 1486
= 257 6622
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 6620 7742
imp 7743 89
= 132 6622
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 6620 7749
imp 7750 89
imp 7744 7751
imp 5460 7752
= 257 754
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 751 7758
imp 7759 89
imp 7644 7760
imp 1610 7761
all 7762
spec 7763 5 1486
spec 7753 1 7764
mp 994 7765 1486
* 361 785
s 7767
= 7 7768
imp 7769 89
all 7770
imp 7771 89
* 1 7768
+ 7773 5
= 1264 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7772 7779
imp 7780 89
imp 7781 7744
imp 5460 7782
imp 6718 7644
imp 1610 7784
all 7785
spec 7786 5 1486
spec 7783 1 7787
mp 994 7788 1486
mp 794 7789 1486
mp 7570 7766 7790
intro 7791
intro 7792
gen 7793
gen 7794
mp 7732 7737 7795
intro 7796
mp 7735 7736 7797
intro 7798
mp 7546 7728 7799
intro 7800
intro 7801
mp 7581 1486 1486
intro 7803
intro 7804
mp 7583 1486 7805
intro 7806
dne 7807
mp 7581 7802 7808
intro 7809
intro 7737
intro 7811
mp 7583 1486 7812
intro 7813
dne 7814
mp 7563 7810 7815
intro 7816
mp 7584 7817 1486
mp 7727 1486 7818
intro 7819
gen 7820
mp 7586 7702 7821
intro 7822
dne 7823
mp 7549 1486 7824
intro 7825
gen 7826
mp 7442 7524 7827
intro 7828
dne 7829
intro 7830
mp 7398 1486 1486
intro 7832
intro 7833
mp 7400 1486 7834
intro 7835
dne 7836
mp 7398 7831 7837
intro 7838
mp 7392 1486 1486
intro 7840
intro 7841
mp 7400 1486 7842
intro 7843
dne 7844
mp 7392 7839 7845
intro 7846
mp 7401 1486 1486
intro 7848
intro 7849
mp 7403 1486 7850
intro 7851
dne 7852
mp 7401 7847 7853
intro 7854
mp 307 1486 1486
intro 7856
intro 7857
mp 7403 1486 7858
intro 7859
dne 7860
mp 307 7855 7861
intro 7862
mp 7404 7863 1486
mp 7436 1486 7864
intro 7865
gen 7866
mp 7406 7423 7867
intro 7868
dne 7869
gen 7870
gen 7871
gen 7872
gen 7873
mp 778 7389 7874
intro 7875
= 174 132
imp 7877 89
all 7878
imp 7879 89
imp 761 7577
imp 7880 7881
all 7882
all 7883
imp 7884 89
all 7885
imp 7886 89
imp 342 7887
all 7888
spec 7888 5 1486
mp 3130 7890 3190
intro 7891
= 174 623
imp 7893 89
all 7894
imp 7895 89
imp 7896 7881
all 7897
all 7898
imp 7899 89
all 7900
imp 7901 89
imp 485 7902
imp 7888 7903
all 7904
= 2 17
imp 7906 89
all 7907
imp 7908 89
imp 241 713
all 7910
all 7911
imp 7912 89
all 7913
imp 7914 89
imp 7909 7915
ind 7888
= 0 249
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
imp 247 7922
imp 7923 89
imp 6354 7924
imp 241 7925
all 7926
all 7927
spec 7913 0 1486
= 727 0
imp 7930 89
all 7931
imp 7932 89
imp 102 1582
imp 7933 7934
spec 1595 0 1596
spec 7935 5 7936
mp 241 7937 1486
mp 7909 7938 1520
mp 1573 1574 7939
intro 7940
dne 7941
intro 7942
intro 7943
gen 7944
gen 7945
mp 7928 7929 7946
intro 7947
intro 7948
mp 7916 7917 7949
mp 342 1486 1486
= 174 625
imp 7952 89
all 7953
imp 7954 89
imp 794 597
imp 7955 7956
all 7957
all 7958
imp 7959 89
all 7960
imp 7961 89
imp 6629 89
all 7963
imp 761 89
all 7965
imp 7966 89
= 785 249
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 247 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
all 7977
spec 398 257 1486
spec 7978 132 7979
spec 7967 5 7980
imp 6695 7651
imp 855 7982
all 7983
all 7984
imp 7985 89
all 7986
imp 7987 89
* 623 257
s 7989
= 174 7990
imp 7991 89
all 7992
imp 7993 89
* 1 7990
+ 7995 17
= 5 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 7994 8001
imp 8002 89
imp 7760 7651
imp 745 8004
all 8005
all 8006
imp 8007 89
imp 8003 8008
imp 8009 89
imp 8010 89
all 8011
imp 1566 1884
imp 307 8013
all 8014
* 625 574
s 8016
= 174 8017
imp 8018 89
all 8019
imp 8020 89
* 1 8017
+ 8022 17
= 5 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8021 8028
imp 8029 89
= 574 787
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 784 8035
imp 8036 89
= 117 787
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
imp 784 8042
imp 8043 89
imp 8037 8044
imp 994 8045
all 8046
all 8047
imp 8048 89
imp 8030 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 1566 8054
imp 8015 8055
imp 1232 8056
imp 342 1970
imp 307 8058
all 8059
= 5 7216
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 7215 8065
imp 8066 89
= 581 6688
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 6686 8072
imp 8073 89
= 117 6688
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
imp 6686 8079
imp 8080 89
imp 8074 8081
imp 573 8082
all 8083
all 8084
imp 8085 89
imp 8067 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 1910 8091
imp 8060 8092
imp 3247 8093
all 8094
= 752 583
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 580 8100
imp 8101 89
imp 8102 597
imp 573 8103
all 8104
all 8105
imp 8106 89
imp 569 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 342 8112
imp 562 8113
imp 555 8114
all 8115
all 8116
spec 613 5 1486
spec 8117 117 8118
spec 8095 17 8119
spec 8057 1 8120
mp 422 8121 1486
imp 2049 1884
imp 307 8123
spec 8124 1 1486
mp 307 8125 1486
= 133 574
imp 8127 89
all 8128
imp 8129 89
= 25 257
imp 8131 89
all 8132
imp 8133 89
imp 5138 113
imp 8134 8135
spec 129 117 1922
spec 8136 257 8137
mp 426 8138 1486
mp 8130 8139 1486
mp 1910 8126 8140
intro 8141
intro 8142
gen 8143
mp 433 8122 8144
= 1915 132
imp 8146 89
all 8147
imp 8148 89
imp 5464 113
imp 6835 8150
spec 129 574 1922
spec 8151 117 8152
* 623 581
s 8154
= 7 8155
imp 8156 89
all 8157
imp 8158 89
* 1 8155
+ 8160 5
= 752 8161
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 8159 8166
imp 8167 89
imp 8168 2133
imp 794 2169
all 8170
= 8 1264
imp 8172 89
all 8173
imp 8174 89
imp 7204 8175
all 8176
all 8177
spec 618 574 1486
spec 8178 257 8179
spec 8171 17 8180
spec 8169 1 8181
mp 6629 8182 1486
mp 2049 8153 8183
mp 8149 8184 1486
mp 426 8145 8185
imp 6718 8044
imp 4243 8187
all 8188
all 8189
imp 8190 89
all 8191
imp 8192 89
spec 8191 1 1486
= 5 257
imp 8195 89
= 727 581
imp 8197 89
all 8198
imp 8199 89
= 574 7317
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
imp 7316 8205
imp 8206 89
= 132 7317
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 7316 8212
imp 8213 89
imp 8207 8214
imp 8200 8215
= 257 6688
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 6686 8221
imp 8222 89
imp 8074 8223
imp 1176 8224
all 8225
spec 8226 5 1486
spec 8216 1 8227
mp 745 8228 1486
* 361 1264
s 8230
= 7 8231
imp 8232 89
all 8233
imp 8234 89
* 1 8231
+ 8236 5
= 1659 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8235 8242
imp 8243 89
imp 8244 8207
imp 8200 8245
imp 6742 8074
imp 1176 8247
all 8248
spec 8249 5 1486
spec 8246 1 8250
mp 745 8251 1486
mp 6695 8252 1486
mp 7760 8229 8253
intro 8254
= 25 574
imp 8256 89
all 8257
imp 8258 89
spec 6838 257 6839
spec 6845 257 6846
mp 855 8261 1486
mp 8259 8260 8262
mp 8196 8263 1486
mp 745 8255 8264
mp 7651 1486 8265
intro 8266
* 6 752
s 8268
= 174 8269
imp 8270 89
all 8271
imp 8272 89
* 1 8269
+ 8274 17
= 132 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8273 8280
imp 8281 89
subst 1470 5 257 1486 4392
* 851 785
s 8284
= 7 8285
imp 8286 89
all 8287
imp 8288 89
* 1 8285
+ 8290 5
= 1264 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8289 8296
imp 8297 89
* 1614 752
s 8299
= 7 8300
imp 8301 89
all 8302
imp 8303 89
* 1 8300
+ 8305 5
= 132 8306
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 8304 8311
imp 8312 89
= 624 8285
imp 8314 89
all 8315
imp 8316 89
+ 8290 132
= 1264 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 8317 8323
imp 8324 89
* 1614 1264
s 8326
= 1557 8327
imp 8328 89
all 8329
imp 8330 89
* 1 8327
+ 8332 257
= 1659 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8331 8338
imp 8339 89
= 7 8327
imp 8341 89
all 8342
imp 8343 89
+ 8332 5
= 1659 8345
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 8344 8350
imp 8351 89
imp 8352 5007
imp 8340 8353
* 1679 1659
s 8355
= 174 8356
imp 8357 89
all 8358
imp 8359 89
* 1 8356
+ 8361 17
= 1752 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8360 8367
imp 8368 89
= 7 8356
imp 8370 89
all 8371
imp 8372 89
+ 8361 5
= 1752 8374
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 8373 8379
imp 8380 89
imp 8381 109
imp 8369 8382
all 8383
* 361 1752
s 8385
= 174 8386
imp 8387 89
all 8388
imp 8389 89
* 1 8386
+ 8391 17
= 1824 8392
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 8390 8397
imp 8398 89
= 7 8386
imp 8400 89
all 8401
imp 8402 89
+ 8391 5
= 1824 8404
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 8403 8409
imp 8410 89
imp 8411 109
imp 8399 8412
all 8413
all 8414
= 3679 524
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 522 8420
imp 8421 89
= 3679 679
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 678 8427
imp 8428 89
imp 8429 109
imp 8422 8430
all 8431
all 8432
all 8433
spec 692 785 1486
spec 8434 752 8435
spec 8415 257 8436
spec 8384 117 8437
spec 8354 1 8438
mp 8325 8439 1486
mp 8298 8440 1486
subst 8313 117 1 8441 1486
intro 8442
* 6 1264
s 8444
= 174 8445
imp 8446 89
all 8447
imp 8448 89
* 1 8445
+ 8450 17
= 1659 8451
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8449 8456
imp 8457 89
refl 257
law 8459
subst 1971 257 5 8283 8460
subst 8458 5 257 8461 1486
mp 8298 8443 8462
subst 8282 257 5 8283 8463
mp 7651 1486 8464
intro 8465
mp 8196 8267 8466
intro 8467
dne 8468
intro 8469
intro 8470
gen 8471
gen 8472
mp 7985 8194 8473
intro 8474
intro 8475
mp 8007 1486 1486
intro 8477
intro 8478
mp 8009 1486 8479
intro 8480
dne 8481
mp 8007 8476 8482
intro 8483
mp 8003 1486 1486
intro 8485
intro 8486
mp 8009 1486 8487
intro 8488
dne 8489
mp 8003 8484 8490
intro 8491
mp 8010 8492 1486
mp 8193 1486 8493
intro 8494
gen 8495
mp 8012 8186 8496
intro 8497
dne 8498
mp 7988 1486 8499
intro 8500
gen 8501
mp 7964 7981 8502
intro 8503
dne 8504
mp 7962 1486 8505
intro 8506
gen 8507
mp 7886 7951 8508
intro 8509
dne 8510
intro 8511
= 25 173
imp 8513 89
all 8514
imp 8515 89
imp 191 113
imp 8516 8517
spec 129 198 1922
spec 8518 17 8519
spec 107 1 1486
mp 107 8520 8521
mp 485 8522 1486
mp 342 8512 8523
intro 8524
intro 8525
gen 8526
mp 7905 7950 8527
mp 7889 7892 8528
intro 8529
intro 8530
intro 8531
gen 8532
gen 8533
gen 8534
gen 8535
mp 726 7876 8536
intro 8537
+ 532 5
= 8539 257
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 678 8544
imp 8545 89
+ 532 17
= 8547 257
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
imp 522 8552
imp 8553 89
= 727 7990
imp 8555 89
all 8556
imp 8557 89
* 7990 1
+ 8559 117
= 8560 574
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
imp 8558 8565
imp 8566 89
= 7 7990
imp 8568 89
all 8569
imp 8570 89
+ 8559 5
= 8572 574
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8571 8577
imp 8578 89
imp 8579 4871
imp 8567 8580
* 8017 1
+ 8582 17
= 8583 581
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8021 8588
imp 8589 89
= 7 8017
imp 8591 89
all 8592
imp 8593 89
+ 8582 5
= 8595 581
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8594 8600
imp 8601 89
imp 8602 109
imp 8590 8603
all 8604
= 649 752
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 648 8610
imp 8611 89
= 367 752
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
imp 365 8617
imp 8618 89
imp 8619 109
imp 8612 8620
all 8621
all 8622
spec 668 132 1486
spec 8623 242 8624
spec 8605 5 8625
spec 8581 1 8626
+ 7995 5
= 574 8628
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 8571 8633
imp 8634 89
imp 8635 8579
* 576 1
+ 8637 5
= 8638 581
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 580 8643
imp 8644 89
imp 590 8645
all 8646
= 752 249
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 247 8652
imp 8653 89
= 381 752
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 247 8659
imp 8660 89
imp 8654 8661
all 8662
all 8663
spec 673 132 1486
spec 8664 117 8665
spec 8647 17 8666
spec 8636 5 8667
mp 531 8668 1486
mp 8554 8627 8669
spec 8636 1 8667
mp 686 8671 1486
mp 8546 8670 8672
intro 8673
intro 8674
gen 8675
gen 8676
gen 8677
gen 8678
gen 8679
mp 693 8538 8680
intro 8681
mp 247 1486 1486
intro 8683
intro 8684
mp 255 1486 8685
intro 8686
dne 8687
mp 247 1486 8688
mp 253 1486 1486
intro 8690
intro 8691
mp 255 1486 8692
intro 8693
dne 8694
spec 8549 1 1486
* 490 5
+ 8697 17
= 8698 1
refl 132
law 8700
subst 1885 132 249 1486 8701
= 8698 42
= 532 523
spec 66 243 1486
spec 8704 1 8705
refl 381
law 8707
subst 8703 380 248 8706 8708
subst 8699 249 132 8702 8709
mp 382 8696 8710
intro 8711
mp 8551 1486 8712
intro 8713
gen 8714
mp 252 8695 8715
intro 8716
dne 8717
mp 385 8689 8718
intro 8719
intro 8720
gen 8721
gen 8722
gen 8723
gen 8724
mp 674 8682 8725
intro 8726
imp 635 89
all 8728
+ 630 17
= 631 8730
= 6105 4502
= 132 117
imp 8732 8733
= 4482 13
= 257 5
imp 8735 8736
all 8737
spec 46 117 1486
spec 8738 17 8739
spec 8734 630 8740
+ 5273 132
= 8742 1
= 574 1
* 625 1
+ 8745 117
+ 5273 117
= 8746 8747
imp 342 4871
imp 126 8749
spec 219 5 1486
spec 8750 1 8751
= 727 625
imp 8753 89
all 8754
imp 8755 89
= 624 851
imp 8757 89
all 8758
imp 8759 89
+ 1014 117
= 8761 574
+ 8745 132
= 8763 574
imp 8764 209
imp 8762 8765
imp 8760 8766
= 1557 1614
imp 8768 89
all 8769
imp 8770 89
+ 1180 132
= 8772 581
* 851 1
+ 8774 257
= 8775 581
imp 8776 209
imp 8773 8777
imp 8771 8778
all 8779
= 1650 1679
imp 8781 89
all 8782
imp 8783 89
+ 1615 257
= 8785 752
* 1614 1
+ 8787 17
= 8788 752
imp 8789 209
imp 8786 8790
imp 8784 8791
all 8792
all 8793
= 624 1772
imp 8795 89
all 8796
imp 8797 89
+ 1680 117
= 8799 785
* 1679 1
+ 8801 17
= 8802 785
imp 8803 209
imp 8800 8804
imp 8798 8805
all 8806
all 8807
all 8808
= 631 1264
= 634 1264
imp 8811 209
imp 8810 8812
imp 629 8813
all 8814
all 8815
all 8816
all 8817
spec 643 257 1486
spec 8818 132 8819
spec 8809 17 8820
spec 8794 117 8821
spec 8780 1 8822
spec 8767 5 8823
mp 8756 8824 1486
mp 635 8825 1486
mp 632 8826 1486
mp 113 8752 8827
= 1557 851
imp 8829 89
all 8830
imp 8831 89
= 8742 574
= 8746 574
imp 8834 342
imp 8833 8835
imp 8832 8836
= 1650 1614
imp 8838 89
all 8839
imp 8840 89
+ 1180 257
= 8842 581
+ 8774 132
= 8844 581
imp 8845 209
imp 8843 8846
imp 8841 8847
all 8848
= 1743 1679
imp 8850 89
all 8851
imp 8852 89
+ 1615 574
= 8854 752
imp 8855 8790
imp 8853 8856
all 8857
all 8858
spec 8809 117 8820
spec 8859 17 8860
spec 8849 5 8861
spec 8837 1 8862
mp 629 8863 1486
mp 632 8864 1486
mp 635 8865 1486
mp 209 8828 8866
subst 1470 5 1 8867 4392
subst 1487 1 5 8868 1518
refl 8730
law 8870
subst 8748 5 1 8869 8871
= 1 8761
refl 634
law 8874
subst 8873 634 257 1486 8875
subst 8744 634 8730 8872 8876
subst 8743 257 8730 8877 1486
mp 8731 8741 8878
mp 5006 1486 8879
intro 8880
gen 8881
mp 8729 1486 8882
intro 8883
dne 8884
mp 37 1486 8885
intro 8886
gen 8887
mp 652 1486 8888
intro 8889
dne 8890
intro 8891
mp 660 1486 1486
intro 8893
intro 8894
mp 662 1486 8895
intro 8896
dne 8897
mp 660 8892 8898
intro 8899
mp 365 1486 1486
intro 8901
intro 8902
mp 662 1486 8903
intro 8904
dne 8905
mp 365 8900 8906
intro 8907
mp 663 8908 1486
intro 8909
mp 653 1486 1486
intro 8911
intro 8912
mp 655 1486 8913
intro 8914
dne 8915
mp 653 8910 8916
intro 8917
mp 648 1486 1486
intro 8919
intro 8920
mp 655 1486 8921
intro 8922
dne 8923
mp 648 8918 8924
intro 8925
mp 656 8926 1486
intro 8927
intro 8928
gen 8929
gen 8930
gen 8931
gen 8932
mp 669 8727 8933
intro 8934
s 8742
+ 8936 1
= 8937 8742
imp 8938 89
all 8939
imp 8940 89
spec 186 631 1486
+ 8761 1
= 8943 8742
imp 8944 89
all 8945
imp 8946 89
= 8937 8761
imp 8948 89
all 8949
imp 8950 89
+ 5623 257
s 8952
+ 8953 1
+ 6149 132
= 8954 8955
imp 8956 89
all 8957
imp 8958 89
+ 8955 1
= 8960 5
imp 8961 89
all 8962
imp 8963 89
= 8954 5
imp 8965 89
all 8966
imp 8967 89
imp 8964 8968
imp 8959 8969
* 1614 132
+ 8971 574
s 8972
+ 8973 1
= 8974 17
imp 8975 89
all 8976
imp 8977 89
= 8974 5
imp 8979 89
all 8980
imp 8981 89
imp 113 8982
imp 8978 8983
all 8984
s 631
spec 130 8986 1486
spec 8985 634 8987
spec 8970 631 8988
+ 5273 625
+ 8990 1
= 8991 8761
imp 8992 89
all 8993
imp 8994 89
= 8937 8990
imp 8996 89
all 8997
imp 8998 89
+ 5623 851
= 8954 9000
imp 9001 89
all 9002
imp 9003 89
+ 9000 1
= 9005 5
imp 9006 89
all 9007
imp 9008 89
imp 9009 8968
imp 9004 9010
+ 630 623
spec 8985 9012 8987
spec 9011 634 9013
+ 5273 623
+ 9015 1
= 9016 8990
imp 9017 89
all 9018
imp 9019 89
= 8937 9015
imp 9021 89
all 9022
imp 9023 89
+ 5623 625
= 8954 9025
imp 9026 89
all 9027
imp 9028 89
+ 9025 1
= 9030 5
imp 9031 89
all 9032
imp 9033 89
imp 9034 8968
imp 9029 9035
+ 630 361
spec 8985 9037 8987
spec 9036 9012 9038
= 8986 9037
= 8936 1
imp 9041 8968
spec 115 8986 1486
spec 9042 9037 9043
= 1 9015
addS 630 117
law 9046
refl 9037
law 9048
subst 9045 9037 8986 9047 9049
mp 9040 9044 9050
mp 9024 9039 9051
+ 5273 1
= 9053 5273
imp 9054 89
all 9055
imp 9056 89
+ 5623 1
= 9058 5623
imp 9059 89
all 9060
imp 9061 89
+ 5623 5
= 9030 9063
imp 9064 89
all 9065
imp 9066 89
imp 1561 9067
imp 9062 9068
+ 8971 1
= 9070 8971
imp 9071 89
all 9072
imp 9073 89
+ 8971 17
+ 9075 1
+ 8971 5
= 9076 9077
imp 9078 89
all 9079
imp 9080 89
imp 113 9081
imp 9074 9082
all 9083
+ 7017 1
= 9085 117
imp 9086 89
all 9087
imp 9088 89
+ 7017 17
+ 9090 1
= 9091 140
imp 9092 89
all 9093
imp 9094 89
imp 113 9095
imp 9089 9096
all 9097
all 9098
spec 149 630 1486
spec 9099 630 9100
spec 9084 361 9101
spec 9069 623 9102
spec 97 630 1486
mp 9057 9103 9104
mp 629 9105 1486
mp 9020 9052 9106
mp 8999 9014 9107
+ 1014 1
= 9109 8761
imp 9110 89
all 9111
imp 9112 89
= 8991 1014
imp 9114 89
all 9115
imp 9116 89
= 9005 6149
imp 9118 89
all 9119
imp 9120 89
= 6150 5
imp 9122 89
all 9123
imp 9124 89
imp 9125 9009
imp 9121 9126
+ 8971 1614
+ 9128 1
= 9129 17
imp 9130 89
all 9131
imp 9132 89
= 9129 5
imp 9134 89
all 9135
imp 9136 89
imp 113 9137
imp 9133 9138
all 9139
spec 130 9012 1486
spec 9140 633 9141
spec 9127 634 9142
* 625 173
+ 9144 1
= 9145 1014
imp 9146 89
all 9147
imp 9148 89
= 8991 9144
imp 9150 89
all 9151
imp 9152 89
* 851 361
= 9005 9154
imp 9155 89
all 9156
imp 9157 89
+ 9154 1
= 9159 5
imp 9160 89
all 9161
imp 9162 89
imp 9163 9009
imp 9158 9164
* 623 6
spec 9140 9166 9141
spec 9165 633 9167
= 9012 9166
= 8990 1
imp 9170 9009
spec 115 9012 1486
spec 9171 9166 9172
= 1 9144
mulS 623 5
law 9175
refl 9166
law 9177
subst 9174 9166 9012 9176 9178
mp 9169 9173 9179
mp 9153 9168 9180
= 9159 1180
imp 9182 89
all 9183
imp 9184 89
imp 1582 9185
imp 5622 9186
= 1743 1614
imp 9188 89
all 9189
imp 9190 89
= 6159 1615
imp 9192 89
all 9193
imp 9194 89
imp 113 9195
imp 9191 9196
all 9197
= 6916 117
imp 9199 89
all 9200
imp 9201 89
* 1679 17
+ 9203 1
= 9204 153
imp 9205 89
all 9206
imp 9207 89
imp 113 9208
imp 9202 9209
all 9210
all 9211
spec 162 623 1486
spec 9212 623 9213
spec 9198 6 9214
spec 9187 1 9215
mp 5618 9216 5656
mp 191 9217 1486
mp 9149 9181 9218
mp 9117 9143 9219
= 634 634
spec 9111 17 1486
mp 9221 9222 8875
intro 9223
mp 9113 9220 9224
mp 8995 9108 9225
mp 8951 8989 9226
= 634 631
= 8761 1
imp 9229 8964
spec 115 634 1486
spec 9230 631 9231
= 1 8742
refl 631
law 9234
subst 9233 631 257 1486 9235
subst 9229 257 631 9236 1486
mp 9228 9232 9237
mp 8947 9227 9238
mp 8941 8942 9239
intro 9240
mp 191 9241 6187
intro 9242
dne 9243
intro 9244
intro 9245
intro 9246
gen 9247
gen 9248
gen 9249
gen 9250
gen 9251
gen 9252
mp 644 8935 9253
intro 9254
imp 1487 89
spec 215 1 1486
spec 214 5 9257
imp 350 342
spec 211 5 1486
spec 9259 1 9260
mp 205 9261 1486
mp 209 9258 9262
imp 4871 126
spec 115 5 1486
spec 9264 1 9265
subst 1487 1 5 1486 1518
mp 109 9266 9267
mp 113 1486 9268
intro 9269
mp 9256 9263 9270
intro 9271
gen 9272
gen 9273
mp 622 9255 9274
intro 9275
+ 5 248
= 9277 132
spec 8132 248 1486
* 5 490
+ 17 9280
= 9281 1
spec 3053 248 3054
subst 9282 249 132 8702 9283
mp 9278 9279 9284
intro 9285
mp 8134 1486 9286
intro 9287
gen 9288
mp 252 8695 9289
intro 9290
dne 9291
intro 9292
gen 9293
gen 9294
gen 9295
gen 9296
mp 619 9276 9297
intro 9298
= 7 132
imp 9300 89
all 9301
imp 9302 89
* 6 257
s 9304
* 9305 1
* 7990 17
s 9307
= 9306 9308
imp 9309 89
all 9310
imp 9311 89
imp 9303 9312
all 9313
imp 9314 89
all 9315
imp 209 430
imp 307 9317
all 9318
* 6 574
s 9320
* 9321 1
* 6616 17
s 9323
= 9322 9324
imp 9325 89
all 9326
imp 9327 89
imp 485 9328
all 9329
imp 9330 89
all 9331
imp 9332 89
imp 9319 9333
imp 422 9334
spec 504 17 1486
spec 9335 5 9336
mp 555 9337 1486
mp 562 9338 1486
+ 7995 117
= 5 9340
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
imp 8558 9345
imp 9346 89
imp 761 7651
imp 745 9348
all 9349
all 9350
imp 9351 89
imp 9347 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
s 8697
* 489 257
+ 9359 17
* 9358 9360
+ 257 9361
= 9362 524
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
imp 522 9367
imp 9368 89
* 8017 117
s 9370
* 8016 581
+ 9372 132
* 9371 9373
+ 581 9374
= 9375 583
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 580 9380
imp 9381 89
imp 590 9382
imp 573 9383
all 9384
all 9385
imp 9386 89
imp 9369 9387
imp 9388 89
s 380
* 242 132
+ 9391 5
* 9390 9392
+ 132 9393
spec 9355 9394 1486
= 25 489
imp 9396 89
all 9397
imp 9398 89
imp 126 6844
spec 180 5 1486
spec 9400 242 9401
= 133 489
imp 9403 89
all 9404
imp 9405 89
= 25 132
imp 9407 89
all 9408
imp 9409 89
= 118 257
imp 9411 89
all 9412
imp 9413 89
imp 5138 126
imp 9414 9415
= 133 17
imp 9417 89
all 9418
imp 9419 89
imp 113 697
imp 9420 9421
all 9422
spec 130 5 1486
spec 9423 117 9424
spec 9416 242 9425
mp 9410 9426 1486
+ 3109 1
= 9428 489
imp 9429 89
all 9430
imp 9431 89
= 133 3109
imp 9433 89
all 9434
imp 9435 89
* 51 257
= 1255 9437
imp 9438 89
all 9439
imp 9440 89
+ 9437 1
= 9442 5
imp 9443 89
all 9444
imp 9445 89
imp 9446 5138
imp 9441 9447
imp 113 7449
imp 1906 9449
all 9450
spec 130 117 1486
spec 9451 3029 9452
spec 9448 242 9453
= 117 3029
imp 5007 5138
spec 115 117 1486
spec 9456 3029 9457
= 1 3109
spec 56 117 1486
refl 3029
law 9461
subst 9459 3029 117 9460 9462
mp 9455 9458 9463
mp 9436 9454 9464
= 133 132
imp 9466 89
all 9467
imp 9468 89
= 294 361
imp 9470 89
all 9471
imp 9472 89
= 294 623
imp 9474 89
all 9475
imp 9476 89
= 9442 630
imp 9478 89
all 9479
imp 9480 89
imp 5138 9481
imp 9477 9482
= 294 625
imp 9484 89
all 9485
imp 9486 89
+ 3018 1
= 9488 1014
imp 9489 89
all 9490
imp 9491 89
imp 113 9492
imp 9487 9493
all 9494
= 9488 153
imp 9496 89
all 9497
imp 9498 89
imp 113 9499
imp 555 9500
all 9501
all 9502
spec 162 51 1486
spec 9503 173 9504
spec 9495 117 9505
spec 9483 117 9506
spec 298 17 1486
mp 9473 9507 9508
spec 97 117 1486
mp 9469 9509 9510
mp 9432 9465 9511
mp 9406 9427 9512
mp 9399 9402 9513
mp 522 1486 9514
* 1 9392
+ 9516 132
* 9517 243
+ 9518 5
= 9394 9519
spec 9364 9517 1486
s 532
* 9522 9360
+ 257 9523
* 1 9360
+ 9525 257
* 9526 490
+ 9527 17
= 9524 9528
s 8559
* 7989 574
+ 9531 5
* 9530 9532
+ 574 9533
* 1 9532
+ 9535 574
* 9536 7990
+ 9537 5
= 9534 9538
all 9539
s 8582
* 8016 17
+ 9542 5
* 9541 9543
+ 17 9544
* 1 9543
+ 9546 17
* 9547 8017
+ 9548 5
= 9545 9549
all 9550
all 9551
spec 517 242 1486
spec 9552 132 9553
spec 9540 5 9554
spec 9529 1 9555
mp 9520 9521 9556
intro 9557
mp 9366 9515 9558
intro 9559
mp 9369 1486 9560
= 8637 9374
imp 9562 89
all 9563
imp 9564 89
* 7179 1
= 9566 5
imp 9567 89
all 9568
imp 9569 89
+ 752 5
= 9571 7216
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 7215 9576
imp 9577 89
imp 9570 9578
imp 7223 9579
+ 9531 117
* 9308 9581
= 174 7225
imp 9583 89
all 9584
imp 9585 89
+ 7230 17
= 785 9587
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
imp 9586 9592
imp 9593 89
* 7225 1
= 9595 5
imp 9596 89
all 9597
imp 9598 89
+ 785 5
= 9600 9587
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
imp 9586 9605
imp 9606 89
imp 9599 9607
imp 9594 9608
all 9609
= 174 7768
imp 9611 89
all 9612
imp 9613 89
+ 7773 17
= 1264 9615
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
imp 9614 9620
imp 9621 89
* 7768 1
= 9623 5
imp 9624 89
all 9625
imp 9626 89
+ 1264 5
= 9628 9615
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
imp 9614 9633
imp 9634 89
imp 9627 9635
imp 9622 9636
all 9637
all 9638
= 1659 524
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 522 9644
imp 9645 89
+ 1659 5
= 9647 524
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
imp 522 9652
imp 9653 89
imp 536 9654
imp 9646 9655
all 9656
all 9657
all 9658
spec 550 574 1486
spec 9659 257 9660
spec 9639 5 9661
spec 9610 1 9662
spec 9580 9582 9663
mp 590 9664 1486
= 8637 9371
imp 9666 89
all 9667
imp 9668 89
* 851 581
s 9670
* 9671 132
s 9672
= 9566 9673
imp 9674 89
all 9675
imp 9676 89
* 9673 5
= 9566 9678
imp 9679 89
all 9680
imp 9681 89
imp 9677 9682
= 9595 17
imp 9684 89
all 9685
imp 9686 89
= 9595 69
imp 9688 89
all 9689
imp 9690 89
imp 9687 9691
all 9692
spec 327 9305 1486
spec 9693 9308 9694
spec 9683 9581 9695
= 7 574
imp 9697 89
all 9698
imp 9699 89
* 6 581
s 9701
* 9702 1
= 9703 9673
imp 9704 89
all 9705
imp 9706 89
imp 9700 9707
spec 9708 5 1486
mp 573 9709 1486
mp 9669 9696 9710
mp 9565 9665 9711
intro 9712
intro 9713
gen 9714
gen 9715
mp 9386 9561 9716
intro 9717
mp 9389 9395 9718
intro 9719
mp 9357 1486 9720
intro 9721
gen 9722
mp 9316 9339 9723
intro 9724
dne 9725
intro 9726
intro 9727
intro 9728
gen 9729
gen 9730
gen 9731
gen 9732
mp 614 9299 9733
intro 9734
mp 522 1486 1486
intro 9736
intro 9737
mp 530 1486 9738
intro 9739
dne 9740
mp 522 1486 9741
mp 528 1486 1486
intro 9743
intro 9744
mp 530 1486 9745
intro 9746
dne 9747
+ 574 17
= 9749 9340
imp 9750 89
all 9751
imp 9752 89
= 8559 17
imp 9754 89
all 9755
+ 581 117
+ 8022 132
= 9757 9758
imp 9759 89
all 9760
imp 9761 89
* 8 7990
+ 9763 117
= 9749 9764
spec 9760 8 1486
* 18 8017
+ 9767 132
= 4502 9768
* 5 7990
+ 9770 117
refl 574
law 9772
subst 2056 574 9771 1486 9773
* 17 8017
+ 9775 132
+ 9776 1
= 9777 9768
* 8017 5
= 1 9779
refl 8559
law 9781
subst 9780 8559 17 1486 9782
subst 1347 17 8559 9783 5017
+ 9776 9779
= 9785 1
* 132 257
* 1 9787
* 5 9787
+ 258 117
+ 9789 9790
+ 5 9791
+ 3198 9792
+ 9788 9793
+ 1 9794
= 1 9768
= 9768 1
+ 9789 258
+ 5 9798
+ 3198 9799
+ 9788 9800
+ 1 9801
+ 9802 117
* 257 574
* 5 9804
* 17 9804
+ 9806 5008
+ 17 9807
+ 920 9808
+ 9805 9809
+ 5 9810
+ 9811 132
= 9812 1
+ 9801 117
+ 1 9814
+ 9810 132
+ 5 9816
= 9817 8
= 9816 1
+ 9800 117
+ 9788 9820
+ 9809 132
+ 9805 9822
+ 9805 1
= 9823 9824
= 9822 1
+ 9799 117
+ 3198 9827
+ 9808 132
+ 920 9829
+ 920 1
= 9830 9831
= 9829 1
+ 9798 117
+ 5 9834
+ 9807 132
+ 17 9836
= 9837 25
+ 9807 1
+ 5008 1
+ 9806 9840
= 9839 9841
* 574 581
* 117 9843
+ 9844 5
+ 9845 1
+ 9844 8
= 9846 9847
all 9848
spec 23 9789 1486
spec 9849 258 9850
spec 9842 117 9851
refl 9835
law 9853
subst 9838 9834 9791 9852 9854
+ 9808 1
+ 17 9839
= 9856 9857
+ 117 8
= 164 9859
all 9860
spec 23 5 1486
spec 9861 9798 9862
spec 9858 117 9863
subst 9833 9835 9792 9855 9864
refl 9828
law 9866
subst 9832 9827 9792 9865 9867
+ 9809 1
+ 920 9856
= 9869 9870
* 17 581
+ 9872 5
+ 9873 1
+ 9872 8
= 9874 9875
all 9876
spec 23 3198 1486
spec 9877 9799 9878
spec 9871 117 9879
subst 9826 9828 9793 9868 9880
refl 9821
law 9882
subst 9825 9820 9793 9881 9883
+ 9810 1
+ 9805 9869
= 9885 9886
* 17 9843
+ 9888 5
+ 9889 1
+ 9888 8
= 9890 9891
all 9892
spec 23 9788 1486
spec 9893 9800 9894
spec 9887 117 9895
subst 9819 9821 9794 9884 9896
refl 9815
law 9898
subst 9818 9814 9794 9897 9899
+ 9811 1
+ 5 9885
= 9901 9902
spec 23 1 1486
spec 22 9801 9904
spec 9903 117 9905
subst 9813 9815 9795 9900 9906
= 9768 6105
= 9767 1
+ 9787 257
+ 51 9910
* 13 9911
+ 5 17
+ 9804 574
+ 51 9914
* 9913 9915
= 9916 1
+ 9788 3198
+ 1 9918
+ 9919 9799
+ 9805 920
+ 5 9921
+ 9922 9808
= 9923 1
+ 9918 9799
+ 1 9925
+ 9921 9808
+ 5 9927
= 9928 8
+ 9921 1
+ 9805 9831
= 9930 9931
spec 9893 3198 9894
spec 9932 9799 9933
refl 9926
law 9935
subst 9929 9925 9801 9934 9936
+ 9922 1
+ 5 9930
= 9938 9939
spec 22 9918 9904
spec 9940 9799 9941
subst 9924 9926 9802 9937 9942
* 1 9911
* 5 9911
+ 9944 9945
* 5 9915
* 17 9915
+ 9947 9948
= 9949 1
+ 9919 9945
+ 9922 9948
= 9952 9938
= 9948 1
* 5 51
* 5 9910
+ 9955 9956
* 17 51
* 17 9914
+ 9958 9959
= 9960 1
+ 5 9956
+ 17 9959
= 9963 25
+ 9804 1
* 17 9965
+ 9806 70
= 9966 9967
* 117 8
+ 153 316
= 9969 9970
all 9971
spec 74 5 1486
spec 9972 9787 9973
spec 9968 257 9974
refl 9962
law 9976
subst 9964 9956 9798 9975 9977
+ 1 9959
= 9960 9979
refl 9957
law 9981
subst 9980 9955 5 4190 9982
subst 9961 9962 9799 9978 9983
* 17 294
+ 9958 70
= 9985 9986
spec 9972 51 9973
spec 9987 9910 9988
subst 9954 9957 9799 9984 9989
refl 9951
law 9991
subst 9953 9945 9799 9990 9992
+ 1 9948
= 9949 9994
= 9947 1
* 1 9910
+ 52 9997
* 5 9914
+ 9955 9999
= 10000 1
+ 1 9997
+ 5 9999
= 10003 8
* 5 9965
+ 9805 59
= 10005 10006
spec 74 1 1486
spec 73 9787 10008
spec 10007 257 10009
refl 10002
law 10011
subst 10004 9997 9918 10010 10012
+ 1 9999
= 10000 10014
spec 53 1 1486
refl 9998
law 10017
subst 10015 52 1 10016 10018
subst 10001 10002 9919 10013 10019
* 5 294
+ 9955 59
= 10021 10022
spec 73 51 10008
spec 10023 9910 10024
subst 9996 9998 9919 10020 10025
refl 9946
law 10027
subst 9995 9944 9919 10026 10028
subst 9950 9951 9920 9993 10029
* 9913 1
+ 59 70
= 10031 10032
spec 80 1 1486
spec 79 5 10034
spec 10033 9911 10035
subst 9917 9946 9920 10030 10036
subst 9917 9920 9802 9943 10037
* 13 7990
* 9913 8017
= 10040 10031
= 8017 1
+ 9910 51
+ 9914 51
= 10044 1
+ 51 257
+ 9787 10046
+ 9804 294
+ 51 9965
= 10048 10049
+ 9843 8
+ 9843 1
+ 5 10052
= 10051 10053
all 10054
spec 34 9787 1486
spec 10055 51 10056
spec 10050 257 10057
+ 9787 4544
+ 574 51
+ 9804 10060
= 10061 9965
+ 1 574
= 1902 10063
spec 15 257 1486
spec 10064 51 10065
refl 10059
law 10067
subst 10062 4544 10046 10066 10068
+ 9914 1
+ 9804 1902
= 10070 10071
+ 9843 5
+ 10073 1
= 10074 10051
all 10075
spec 23 9787 1486
spec 10076 257 10077
spec 10072 51 10078
subst 10045 10059 10047 10069 10079
subst 10045 10047 9911 10058 10080
s 9910
= 1 10044
+ 9910 0
s 10084
+ 9914 0
s 10086
= 10087 198
add0 9910
law 10089
refl 10085
law 10091
subst 10088 10084 9910 10090 10092
addS 9910 0
law 10094
subst 10045 10085 10082 10093 10095
refl 10043
law 10097
subst 10083 10043 10082 10096 10098
= 8017 198
= 8016 1
* 4530 257
* 10046 574
= 10103 1
+ 257 9787
spec 10064 9787 10065
+ 9437 9787
* 51 574
+ 10108 9804
+ 1 9804
= 10109 10110
spec 56 257 1486
refl 10107
law 10113
subst 10111 9437 257 10112 10114
* 10046 1
+ 55 1317
= 10116 10117
spec 6098 132 6099
spec 10118 257 10119
subst 10104 10107 10105 10115 10120
subst 10104 10105 9910 10106 10121
= 8016 4275
= 625 1
= 1 4544
= 4544 1
= 4101 198
add0 132
law 10128
refl 6112
law 10130
subst 10127 6111 132 10129 10131
addS 132 0
law 10133
subst 10126 6112 623 10132 10134
refl 4542
law 10136
subst 10125 4542 623 10135 10137
subst 10124 4542 4530 4547 10138
refl 7989
law 10140
subst 10123 623 4530 10139 10141
subst 10101 10102 9910 10122 10142
refl 7990
law 10144
subst 10100 7989 9910 10143 10145
subst 10042 10082 10043 10099 10146
subst 10042 10043 9911 10081 10147
refl 10039
law 10149
subst 10041 7990 9911 10148 10150
= 9767 8022
spec 3053 1 3054
refl 9763
law 10154
subst 10152 8 13 10153 10155
subst 9909 10039 9912 10151 10156
subst 9909 9912 9802 10038 10157
refl 9764
law 10159
subst 9908 9763 9802 10158 10160
subst 9797 9803 9795 9907 10161
subst 9796 9764 9795 10162 10160
+ 9792 9919
+ 5008 132
+ 9806 10165
+ 17 10166
+ 10167 9922
= 10168 1
+ 3198 9791
+ 9788 10170
+ 1 10171
+ 5 10172
+ 920 10166
+ 9805 10174
+ 5 10175
+ 17 10176
= 10177 1
+ 5 10171
+ 1 10179
+ 17 10175
+ 5 10181
= 10182 8
= 10181 1
+ 5 10170
+ 9788 10185
+ 17 10174
+ 9805 10187
= 10188 9824
+ 17 9831
+ 920 25
= 10190 10191
+ 5 118
= 9859 10193
all 10194
spec 34 5 1486
spec 10195 3198 10196
spec 10192 9791 10197
refl 10186
law 10199
subst 10189 10185 9793 10198 10200
+ 17 9824
+ 9805 25
= 10202 10203
spec 10195 9788 10196
spec 10204 10170 10205
subst 10184 10186 9794 10201 10206
refl 10180
law 10208
subst 10183 10179 9794 10207 10209
spec 10195 1 10196
spec 32 10171 10211
subst 10178 10180 9795 10210 10212
+ 9791 9919
+ 5 10214
+ 10166 9922
+ 17 10216
= 10217 25
= 10216 1
+ 3198 9790
+ 9788 10220
+ 1 10221
+ 9789 10222
+ 920 10165
+ 9805 10224
+ 5 10225
+ 9806 10226
= 10227 1
+ 9789 10221
+ 1 10229
+ 9806 10225
+ 5 10231
= 10232 8
= 10231 1
+ 9789 10220
+ 9788 10235
+ 9806 10224
+ 9805 10237
= 10238 9824
+ 9806 9831
+ 9806 1
+ 920 10241
= 10240 10242
+ 9844 1
+ 5 10244
= 9847 10245
all 10246
spec 34 9789 1486
spec 10247 3198 10248
spec 10243 9790 10249
refl 10236
law 10251
subst 10239 10235 10170 10250 10252
+ 9806 9824
+ 9805 10241
= 10254 10255
spec 10247 9788 10248
spec 10256 10220 10257
subst 10234 10236 10171 10253 10258
refl 10230
law 10260
subst 10233 10229 10171 10259 10261
+ 9806 8
+ 5 10241
= 10263 10264
spec 10247 1 10248
spec 10265 10221 10266
subst 10228 10230 10172 10262 10267
+ 9790 9919
+ 9789 10269
+ 10165 9922
+ 9806 10271
= 10272 10241
= 10271 1
+ 3198 117
+ 9788 10275
+ 1 10276
+ 258 10277
+ 920 132
+ 9805 10279
+ 5 10280
+ 5008 10281
= 10282 1
+ 258 10276
+ 1 10284
+ 5008 10280
+ 5 10286
= 10287 8
= 10286 1
+ 258 10275
+ 9788 10290
+ 5008 10279
+ 9805 10292
= 10293 9824
+ 5008 9831
+ 920 9840
= 10295 10296
+ 6241 8
+ 6241 1
+ 5 10299
= 10298 10300
all 10301
spec 34 258 1486
spec 10302 3198 10303
spec 10297 117 10304
refl 10291
law 10306
subst 10294 10290 10220 10305 10307
+ 5008 9824
+ 9805 9840
= 10309 10310
spec 10302 9788 10303
spec 10311 10275 10312
subst 10289 10291 10221 10308 10313
refl 10285
law 10315
subst 10288 10284 10221 10314 10316
+ 5008 8
+ 5 9840
= 10318 10319
spec 10302 1 10303
spec 10320 10276 10321
subst 10283 10285 10222 10317 10322
+ 117 9919
+ 258 10324
+ 132 9922
+ 5008 10326
= 10327 9840
= 10326 1
+ 117 9918
+ 1 10330
+ 132 9921
+ 5 10332
= 10333 8
= 10332 1
+ 117 3198
+ 9788 10336
+ 132 920
+ 9805 10338
= 10339 9824
spec 6106 3198 6107
refl 10337
law 10342
subst 10340 10336 10275 10341 10343
+ 132 9824
+ 9805 133
= 10345 10346
+ 257 8
+ 5 1255
= 10348 10349
all 10350
spec 34 117 1486
spec 10351 9788 10352
spec 10347 3198 10353
subst 10335 10337 10276 10344 10354
refl 10331
law 10356
subst 10334 10330 10276 10355 10357
spec 10351 1 10352
spec 4537 9918 10359
subst 10329 10331 10277 10358 10360
refl 10325
law 10362
subst 10328 10324 10277 10361 10363
+ 10165 1
+ 5008 133
= 10365 10366
+ 6241 5
+ 10368 1
= 10369 10298
all 10370
spec 23 258 1486
spec 10371 117 10372
spec 10367 9919 10373
subst 10274 10325 10278 10364 10374
subst 10274 10278 10222 10323 10375
refl 10270
law 10377
subst 10273 10269 10222 10376 10378
+ 10166 1
+ 9806 10365
= 10380 10381
spec 9849 9790 9850
spec 10382 9919 10383
subst 10219 10270 10223 10379 10384
subst 10219 10223 10172 10268 10385
refl 10215
law 10387
subst 10218 10214 10172 10386 10388
+ 10167 1
+ 17 10380
= 10390 10391
spec 9861 9791 9862
spec 10392 9919 10393
subst 10169 10215 10173 10389 10394
subst 10169 10173 9795 10213 10395
+ 9792 8559
+ 10167 9779
= 10398 10390
= 9779 1
* 9911 1
* 9915 5
= 10402 1
* 9910 1
+ 55 10404
* 9914 5
+ 223 10406
= 10407 1
+ 1 10404
+ 5 10406
= 10410 8
= 10406 1
* 9787 1
+ 10413 1317
* 9804 5
+ 10415 3131
= 10416 1
+ 9788 1317
+ 9805 3131
= 10419 9824
= 1941 4275
spec 66 257 1486
spec 10421 1 10422
refl 10418
law 10424
subst 10420 1317 3198 10423 10425
+ 1 3131
= 10416 10427
= 10415 1
* 132 3198
* 257 920
= 10431 1
* 4408 257
* 258 1
* 5 1317
= 10434 10435
spec 85 132 4404
spec 10436 257 10437
* 1384 257
* 4419 574
= 10440 4275
spec 3199 1 3200
refl 10439
law 10443
subst 10441 1384 4408 10442 10444
= 1 10440
* 3131 1
* 574 59
= 10447 10448
all 10449
spec 86 132 1486
spec 10450 1 10451
spec 4422 257 10452
subst 10446 10439 10430 10453 10444
subst 10432 10439 10433 10445 10454
subst 10432 10433 9788 10438 10455
* 132 1317
* 257 3131
= 10458 1317
refl 10457
law 10460
subst 10459 1317 3198 10423 10461
* 9804 1
* 257 1941
= 10463 10464
spec 10450 257 10451
spec 10465 1 10466
subst 10429 10457 10430 10462 10467
subst 10429 10430 9788 10456 10468
refl 10414
law 10470
subst 10428 10413 9788 10469 10471
subst 10417 10418 9918 10426 10472
* 9914 1
+ 10463 1941
= 10474 10475
* 10073 1
* 9843 1
+ 10478 59
= 10477 10479
all 10480
spec 80 9787 1486
spec 10481 257 10482
spec 10476 1 10483
subst 10412 10414 9918 10473 10484
refl 10409
law 10486
subst 10411 10404 9918 10485 10487
+ 1 10406
= 10407 10489
spec 56 1 1486
refl 10405
law 10492
subst 10490 55 1 10491 10493
subst 10408 10409 9919 10488 10494
* 9915 1
+ 55 10474
= 10496 10497
spec 6098 9910 6099
spec 10498 1 10499
subst 10403 10405 9919 10495 10500
= 9779 64
subst 10502 7990 9911 10148 9782
subst 10400 10401 9919 10501 10503
refl 10397
law 10505
subst 10399 8559 9919 10504 10506
+ 1 9779
= 9785 10508
= 9776 1
= 9776 6105
= 9775 1
= 9775 70
refl 9770
law 10514
subst 10513 7990 9911 10148 10515
subst 10512 9945 9799 9990 10516
refl 9771
law 10518
subst 10511 9770 9799 10517 10519
subst 10510 9827 9792 9865 10520
+ 9771 8559
refl 10522
law 10523
subst 10509 9771 9792 10521 10524
subst 9786 10397 10164 10507 10525
subst 9786 10164 9795 10396 10526
subst 9786 9795 9764 10163 10527
subst 9778 8559 17 9784 10528
subst 9769 9771 574 9774 10529
mp 9765 9766 10530
intro 10531
mp 9762 1486 10532
intro 10533
gen 10534
mp 9756 1486 10535
intro 10536
dne 10537
mp 9753 1486 10538
intro 10539
gen 10540
mp 527 9748 10541
intro 10542
dne 10543
mp 541 9742 10544
intro 10545
intro 10546
intro 10547
gen 10548
gen 10549
gen 10550
gen 10551
gen 10552
mp 551 9735 10553
intro 10554
+ 4097 17
* 728 10556
+ 117 10557
= 10558 1
* 1 5924
* 17 117
* 1 10561
* 117 117
* 17 10563
* 1 10564
+ 17 10561
+ 5 10566
+ 10565 10567
+ 10562 10568
+ 10560 10569
+ 64 10570
* 5 10556
+ 10572 117
* 10573 623
+ 10574 17
= 1 10575
= 10575 1
+ 10565 10566
+ 10562 10578
+ 10560 10579
+ 64 10580
+ 10581 5
* 5 5929
* 117 132
* 5 10584
* 132 132
* 117 10586
* 5 10587
+ 117 10584
+ 10588 10589
+ 10585 10590
+ 10583 10591
+ 2834 10592
+ 10593 17
= 10594 1
+ 10580 5
+ 64 10596
+ 10592 17
+ 2834 10598
+ 2834 1
= 10599 10600
= 10598 1
+ 10579 5
+ 10560 10603
+ 10591 17
+ 10583 10605
+ 10583 1
= 10606 10607
= 10605 1
+ 10578 5
+ 10562 10610
+ 10590 17
+ 10585 10612
+ 10585 1
= 10613 10614
= 10612 1
+ 10566 5
+ 10565 10617
+ 10589 17
+ 10588 10619
+ 10588 1
= 10620 10621
= 10619 1
+ 5 10561
+ 17 10624
+ 117 25
+ 17 118
= 10626 10627
spec 4538 5 4539
spec 10628 10561 10629
+ 10561 5
+ 17 10631
+ 10584 17
+ 117 10633
= 10634 118
+ 10584 1
+ 1 10584
= 10636 10637
spec 15 10561 1486
spec 10638 5 10639
refl 10632
law 10641
subst 10635 10631 10624 10640 10642
+ 10589 1
+ 117 10636
= 10644 10645
spec 4557 10561 4558
spec 10646 5 10647
subst 10623 10632 10625 10643 10648
subst 10623 10625 10567 10630 10649
refl 10618
law 10651
subst 10622 10617 10567 10650 10652
+ 10590 1
+ 10588 10644
= 10654 10655
* 257 257
* 132 10657
* 17 10658
+ 10659 5
+ 10660 1
+ 10659 8
= 10661 10662
all 10663
spec 23 10565 1486
spec 10664 10566 10665
spec 10656 5 10666
subst 10616 10618 10568 10653 10667
refl 10611
law 10669
subst 10615 10610 10568 10668 10670
+ 10591 1
+ 10585 10654
= 10672 10673
* 17 9787
+ 10675 5
+ 10676 1
+ 10675 8
= 10677 10678
all 10679
spec 23 10562 1486
spec 10680 10578 10681
spec 10674 5 10682
subst 10609 10611 10569 10671 10683
refl 10604
law 10685
subst 10608 10603 10569 10684 10686
+ 10592 1
+ 10583 10672
= 10688 10689
* 17 859
+ 10691 5
+ 10692 1
+ 10691 8
= 10693 10694
all 10695
spec 23 10560 1486
spec 10696 10579 10697
spec 10690 5 10698
subst 10602 10604 10570 10687 10699
refl 10597
law 10701
subst 10601 10596 10570 10700 10702
+ 10593 1
+ 2834 10688
= 10704 10705
+ 10631 1
+ 10561 8
= 10707 10708
all 10709
spec 23 64 1486
spec 10710 10580 10711
spec 10706 5 10712
subst 10595 10597 10571 10703 10713
= 10575 42
= 10574 1
+ 10562 17
+ 64 10717
* 10718 4476
+ 10585 117
+ 2834 10720
* 10721 4530
= 10722 1
+ 64 10560
+ 10724 10579
+ 2834 10583
+ 10726 1
+ 2834 10607
= 10727 10728
spec 10710 10560 10711
spec 10729 10579 10730
* 64 4476
* 10717 4476
+ 10732 10733
* 2834 4530
* 10720 4530
+ 10735 10736
= 10737 1
+ 10724 10733
+ 10726 10736
= 10740 10727
= 10736 1
+ 10562 10565
+ 10743 10566
+ 10585 10588
+ 10745 1
+ 10585 10621
= 10746 10747
spec 10680 10565 10681
spec 10748 10566 10749
* 10562 4476
* 17 4476
+ 10751 10752
* 10585 4530
* 117 4530
+ 10754 10755
= 10756 1
+ 10743 10752
+ 10745 10755
= 10759 10746
= 10755 1
+ 9958 10561
* 117 51
+ 10763 10584
= 10764 10637
spec 53 17 1486
refl 10762
law 10767
subst 10765 9958 17 10766 10768
* 117 294
+ 10763 316
= 10770 10771
* 132 8
+ 3123 1384
= 10773 10774
all 10775
spec 74 17 1486
spec 10776 51 10777
spec 10772 117 10778
subst 10761 10762 10566 10769 10779
refl 10758
law 10781
subst 10760 10752 10566 10780 10782
+ 1 10755
= 10756 10784
= 10754 1
* 10562 51
* 10562 117
+ 10787 10788
* 10585 51
* 10585 132
+ 10790 10791
= 10792 1
+ 10562 10788
+ 10585 10791
= 10795 10614
= 10791 1
* 10561 117
* 1 10798
* 10584 132
* 5 10800
= 10801 59
* 10584 1
* 117 1384
= 10803 10804
all 4418
spec 86 17 1486
spec 10806 117 10807
spec 10805 117 10808
refl 10799
law 10810
subst 10802 10798 10564 10809 10811
* 10585 1
* 5 10803
= 10813 10814
spec 85 10561 4404
spec 10815 117 10816
subst 10797 10799 10565 10812 10817
refl 10794
law 10819
subst 10796 10788 10565 10818 10820
+ 1 10791
= 10792 10822
spec 53 10562 1486
refl 10789
law 10825
subst 10823 10787 10562 10824 10826
subst 10793 10794 10743 10821 10827
* 10585 294
+ 10790 10813
= 10829 10830
* 10675 8
* 10675 5
* 10675 1
+ 10833 10834
= 10832 10835
all 10836
spec 74 10562 1486
spec 10837 51 10838
spec 10831 117 10839
subst 10786 10789 10743 10828 10840
refl 10753
law 10842
subst 10785 10751 10743 10841 10843
subst 10757 10758 10744 10783 10844
* 10720 1
+ 10813 316
= 10846 10847
* 10676 1
+ 10834 59
= 10849 10850
all 10851
spec 80 10562 1486
spec 10852 17 10853
spec 10848 4476 10854
subst 10742 10753 10744 10845 10855
subst 10742 10744 10579 10750 10856
refl 10739
law 10858
subst 10741 10733 10579 10857 10859
+ 1 10736
= 10737 10861
= 10735 1
* 64 51
* 64 117
+ 10864 10865
* 2834 51
* 2834 132
+ 10867 10868
= 10869 1
+ 64 10865
+ 2834 10868
= 10872 10600
* 2834 1
* 5 70
= 10874 10875
spec 85 5 4404
spec 10876 117 10877
refl 10871
law 10879
subst 10873 10865 10560 10878 10880
+ 1 10868
= 10869 10882
spec 53 64 1486
refl 10866
law 10885
subst 10883 10864 64 10884 10886
subst 10870 10871 10724 10881 10887
* 2834 294
+ 10867 10874
= 10889 10890
* 10561 8
* 10561 5
* 10561 1
+ 10893 10894
= 10892 10895
all 10896
spec 74 64 1486
spec 10897 51 10898
spec 10891 117 10899
subst 10863 10866 10724 10888 10900
refl 10734
law 10902
subst 10862 10732 10724 10901 10903
subst 10738 10739 10725 10860 10904
* 10721 1
+ 10874 10846
= 10906 10907
* 10631 1
+ 10894 59
= 10909 10910
all 10911
spec 80 64 1486
spec 10912 10717 10913
spec 10908 4476 10914
subst 10723 10734 10725 10905 10915
subst 10723 10725 10581 10731 10916
* 10718 361
* 10721 623
= 10919 10906
refl 10918
law 10921
subst 10920 361 4476 6125 10922
* 1 623
= 10574 10924
= 10573 1
+ 64 10562
+ 10927 17
+ 2834 10585
+ 10929 1
+ 2834 10614
= 10930 10931
spec 10710 10562 10711
spec 10932 17 10933
= 10573 4502
= 10572 1
* 1 10624
* 5 25
+ 2834 59
= 10938 10939
spec 73 5 10008
spec 10940 10561 10941
= 10572 59
= 10556 1
= 10556 42
spec 4409 17 4410
refl 507
law 10947
subst 10945 411 10561 10946 10948
subst 10944 10631 10624 10640 10949
refl 510
law 10951
subst 10943 507 10624 10950 10952
subst 10936 10937 10927 10942 10953
refl 511
law 10955
subst 10935 510 10927 10954 10956
subst 10926 10928 10718 10934 10957
refl 512
law 10959
subst 10925 511 10718 10958 10960
subst 10716 10918 10719 10923 10961
subst 10716 10719 10581 10917 10962
refl 513
law 10964
subst 10715 512 10581 10963 10965
subst 10577 10582 10571 10714 10966
subst 10576 513 10571 10967 10965
+ 10565 10624
+ 10562 10969
+ 10560 10970
+ 64 10971
+ 17 10972
+ 17 10584
+ 10588 10974
+ 10585 10975
+ 10583 10976
+ 2834 10977
+ 117 10978
= 10979 1
+ 17 10971
+ 64 10981
+ 117 10977
+ 2834 10983
= 10984 10600
= 10983 1
+ 17 10970
+ 10560 10987
+ 117 10976
+ 10583 10989
= 10990 10607
= 10989 1
+ 17 10969
+ 10562 10993
+ 117 10975
+ 10585 10995
= 10996 10614
= 10995 1
+ 10565 10625
+ 117 10974
+ 10588 11000
= 11001 10621
refl 10999
law 11003
subst 11002 10625 10567 10630 11004
+ 117 10621
+ 10588 118
= 11006 11007
spec 4538 10565 4539
spec 11008 10624 11009
subst 10998 10999 10568 11005 11010
refl 10994
law 11012
subst 10997 10993 10568 11011 11013
+ 117 10614
+ 10585 118
= 11015 11016
spec 4538 10562 4539
spec 11017 10969 11018
subst 10992 10994 10569 11014 11019
refl 10988
law 11021
subst 10991 10987 10569 11020 11022
+ 117 10607
+ 10583 118
= 11024 11025
spec 4538 10560 4539
spec 11026 10970 11027
subst 10986 10988 10570 11023 11028
refl 10982
law 11030
subst 10985 10981 10570 11029 11031
+ 117 10600
+ 2834 118
= 11033 11034
spec 4538 64 4539
spec 11035 10971 11036
subst 10980 10982 10571 11032 11037
= 10558 118
= 10557 1
+ 1 1041
+ 51 11041
* 11042 10624
+ 5 3015
+ 51 11044
* 11045 10974
= 11046 1
+ 10560 10743
+ 64 11048
+ 10624 11049
+ 10583 10745
+ 2834 11051
+ 10974 11052
= 11053 1
+ 10565 10561
+ 10562 11055
+ 10560 11056
+ 64 11057
+ 5 11058
+ 10588 10584
+ 10585 11060
+ 10583 11061
+ 2834 11062
+ 17 11063
= 11064 1
+ 5 11057
+ 64 11066
+ 17 11062
+ 2834 11068
= 11069 10600
= 11068 1
+ 5 11056
+ 10560 11072
+ 17 11061
+ 10583 11074
= 11075 10607
= 11074 1
+ 5 11055
+ 10562 11078
+ 17 11060
+ 10585 11080
= 11081 10614
+ 17 10621
+ 10588 25
= 11083 11084
spec 10195 10565 10196
spec 11085 10561 11086
refl 11079
law 11088
subst 11082 11078 10969 11087 11089
+ 17 10614
+ 10585 25
= 11091 11092
spec 10195 10562 10196
spec 11093 11055 11094
subst 11077 11079 10970 11090 11095
refl 11073
law 11097
subst 11076 11072 10970 11096 11098
+ 17 10607
+ 10583 25
= 11100 11101
spec 10195 10560 10196
spec 11102 11056 11103
subst 11071 11073 10971 11099 11104
refl 11067
law 11106
subst 11070 11066 10971 11105 11107
+ 17 10600
+ 2834 25
= 11109 11110
spec 10195 64 10196
spec 11111 11057 11112
subst 11065 11067 10972 11108 11113
+ 10561 11049
+ 5 11115
+ 10584 11052
+ 17 11117
= 11118 25
= 11117 1
+ 10561 11048
+ 64 11121
+ 10584 11051
+ 2834 11123
= 11124 10600
= 11123 1
+ 10561 10743
+ 10560 11127
+ 10584 10745
+ 10583 11129
= 11130 10607
= 11129 1
+ 10561 10565
+ 10562 11133
+ 10584 10588
+ 10585 11135
= 11136 10614
spec 10638 10565 10639
refl 11134
law 11139
subst 11137 11133 11055 11138 11140
+ 10584 10614
+ 10585 10636
= 11142 11143
+ 9787 8
+ 9787 1
+ 5 11146
= 11145 11147
all 11148
spec 34 10561 1486
spec 11149 10562 11150
spec 11144 10565 11151
subst 11132 11134 11056 11141 11152
refl 11128
law 11154
subst 11131 11127 11056 11153 11155
+ 10584 10607
+ 10583 10636
= 11157 11158
spec 11149 10560 11150
spec 11159 10743 11160
subst 11126 11128 11057 11156 11161
refl 11122
law 11163
subst 11125 11121 11057 11162 11164
+ 10584 10600
+ 2834 10636
= 11166 11167
spec 11149 64 11150
spec 11168 11048 11169
subst 11120 11122 11058 11165 11170
refl 11116
law 11172
subst 11119 11115 11058 11171 11173
+ 10974 1
+ 17 10636
= 11175 11176
spec 9861 10561 9862
spec 11177 11049 11178
subst 11054 11116 11059 11174 11179
subst 11054 11059 10972 11114 11180
* 51 10624
* 11041 10624
+ 11182 11183
* 51 10974
* 11044 10974
+ 11185 11186
= 11187 1
+ 10624 11183
+ 10974 11186
= 11190 11175
= 11186 1
+ 10560 10565
+ 10927 11193
+ 10583 10588
+ 10929 11195
= 11196 1
+ 10562 11193
+ 64 11198
+ 10585 11195
+ 2834 11200
= 11201 10600
+ 10585 10607
+ 10583 10614
= 11203 11204
+ 10675 1
+ 5 11206
= 10678 11207
all 11208
spec 34 10562 1486
spec 11209 10560 11210
spec 11205 10565 11211
refl 11199
law 11213
subst 11202 11198 11048 11212 11214
spec 10932 11193 10933
subst 11197 11199 11049 11215 11216
* 1041 10624
+ 10937 11218
* 5 10974
* 3015 10974
+ 11220 11221
= 11222 1
+ 10927 11218
+ 10929 11221
= 11225 10930
= 11221 1
* 1041 5
* 1041 10561
+ 11228 11229
* 3015 17
* 3015 10584
+ 11231 11232
= 11233 1
+ 10560 11229
+ 10583 11232
= 11236 10607
= 11232 1
* 117 10561
* 1 11239
* 132 10584
* 5 11241
= 11242 59
= 11241 1
* 411 117
* 4097 132
= 11246 4408
refl 11245
law 11248
subst 11247 411 10561 10946 11249
= 1 11246
* 4097 1
* 132 316
= 11252 11253
spec 4423 17 4424
spec 11254 117 11255
subst 11251 11245 11239 11256 11249
subst 11244 11245 10798 11250 11257
subst 11244 10798 10564 10809 11258
refl 11240
law 11260
subst 11243 11239 10564 11259 11261
spec 4403 10561 4405
subst 11238 11240 10565 11262 11263
refl 11235
law 11265
subst 11237 11229 10565 11264 11266
+ 1 11232
= 11233 11268
= 11231 1
* 1 153
* 5 151
= 11272 59
refl 11271
law 11274
subst 11273 153 5924 5937 11275
spec 4403 5 4405
subst 11270 11271 10560 11276 11277
refl 11230
law 11279
subst 11269 11228 10560 11278 11280
subst 11234 11235 11193 11267 11281
* 3015 25
+ 11231 4401
= 11283 11284
* 2993 8
* 2993 5
* 2993 1
+ 11287 11288
= 11286 11289
all 11290
spec 74 1041 1486
spec 11291 5 11292
spec 11285 10561 11293
subst 11227 11230 11193 11282 11294
refl 11224
law 11296
subst 11226 11218 11193 11295 11297
+ 1 11221
= 11222 11299
refl 11219
law 11301
subst 11300 10937 10927 10942 11302
subst 11223 11224 11194 11298 11303
* 11044 1
+ 59 4401
= 11305 11306
spec 79 1041 10034
spec 11307 10624 11308
subst 11192 11219 11194 11304 11309
subst 11192 11194 11049 11217 11310
refl 11189
law 11312
subst 11191 11183 11049 11311 11313
+ 1 11186
= 11187 11315
= 11185 1
* 51 10561
+ 223 11318
* 51 10584
+ 3018 11320
= 11321 1
+ 5 11318
+ 17 11320
= 11324 25
spec 56 10561 1486
refl 11323
law 11327
subst 11325 11318 10561 11326 11328
+ 1 11320
= 11321 11330
refl 11319
law 11332
subst 11331 223 5 3076 11333
subst 11322 11323 10624 11329 11334
* 51 25
+ 3018 55
= 11336 11337
* 51 8
+ 223 55
= 11339 11340
all 11341
spec 74 51 1486
spec 11342 5 11343
spec 11338 10561 11344
subst 11317 11319 10624 11335 11345
refl 11184
law 11347
subst 11316 11182 10624 11346 11348
subst 11188 11189 11050 11314 11349
* 11045 1
+ 55 11305
= 11351 11352
spec 6098 11041 6099
spec 11353 10624 11354
subst 11047 11184 11050 11350 11355
subst 11047 11050 10972 11181 11356
* 11042 507
* 11045 10556
= 11359 11351
refl 11358
law 11361
subst 11360 507 10624 10950 11362
* 1 10556
= 10557 11364
= 728 1
+ 11041 51
+ 11044 51
= 11368 1
+ 51 1041
+ 1 11370
+ 5 294
+ 51 8
= 11372 11373
spec 34 1 1486
spec 33 51 11375
spec 11374 1041 11376
+ 1041 51
+ 1 11378
+ 3015 51
+ 5 11380
= 11381 8
+ 3015 1
+ 1 3015
= 11383 11384
spec 15 1041 1486
spec 11385 51 11386
refl 11379
law 11388
subst 11382 11378 11370 11387 11389
+ 11044 1
+ 5 11383
= 11391 11392
spec 22 1041 9904
spec 11393 51 11394
subst 11369 11379 11371 11390 11395
subst 11369 11371 11042 11377 11396
s 11041
= 1 11368
+ 11041 0
s 11400
+ 11044 0
s 11402
= 11403 198
add0 11041
law 11405
refl 11401
law 11407
subst 11404 11400 11041 11406 11408
addS 11041 0
law 11410
subst 11369 11401 11398 11409 11411
refl 11367
law 11413
subst 11399 11367 11398 11412 11414
= 728 198
= 630 1
* 4476 1
* 4530 5
= 11419 1
+ 55 316
+ 223 3123
= 11422 1
+ 1 316
+ 5 3123
= 11425 8
refl 11424
law 11427
subst 11426 316 1041 4411 11428
+ 1 3123
= 11422 11430
refl 11421
law 11432
subst 11431 55 1 10491 11433
subst 11423 11424 11041 11429 11434
spec 6094 1 6100
subst 11420 11421 11041 11435 11436
= 630 64
refl 366
law 11439
subst 11438 361 4476 6125 11440
subst 11417 11418 11041 11437 11441
refl 506
law 11443
subst 11416 366 11041 11442 11444
subst 11366 11398 11367 11415 11445
subst 11366 11367 11042 11397 11446
refl 508
law 11448
subst 11365 506 11042 11447 11449
subst 11040 11358 11043 11363 11450
subst 11040 11043 10972 11357 11451
refl 509
law 11453
subst 11039 508 10972 11452 11454
subst 10559 10973 10571 11038 11455
subst 10559 10571 513 10968 11456
gen 11457
gen 11458
gen 11459
gen 11460
mp 518 10555 11461
intro 11462
imp 485 9312
all 11464
imp 11465 89
all 11466
imp 11467 89
imp 209 11468
all 11469
spec 11469 1 1486
spec 97 1 1486
mp 97 11471 11472
intro 11473
imp 365 9312
all 11475
imp 11476 89
all 11477
imp 11478 89
imp 441 11479
imp 11469 11480
all 11481
= 7 0
imp 11483 89
all 11484
imp 11485 89
imp 11486 496
all 11487
imp 11488 89
all 11489
imp 11490 89
imp 102 11491
ind 11469
* 6 117
s 11494
* 11495 1
* 243 0
s 11497
= 11496 11498
imp 11499 89
all 11500
imp 11501 89
imp 11486 11502
all 11503
spec 11489 0 1486
spec 186 1 1486
imp 102 191
imp 241 11507
all 1584
spec 130 198 1486
spec 11509 0 11510
spec 11508 1 11511
mp 11486 11512 1486
mp 102 11513 5156
mp 185 11506 11514
intro 11515
dne 11516
intro 11517
gen 11518
mp 11504 11505 11519
intro 11520
intro 11521
mp 11492 11493 11522
spec 8518 5 8519
mp 107 11524 8521
mp 441 11525 1486
mp 209 1486 11526
= 7 623
imp 11528 89
all 11529
imp 11530 89
* 8017 17
s 11532
= 9322 11533
imp 11534 89
all 11535
imp 11536 89
imp 11531 11537
all 11538
imp 11539 89
all 11540
imp 11541 89
* 446 5
= 11543 9530
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
all 11548
= 118 117
imp 11550 89
all 11551
imp 11552 89
* 576 5
= 11554 9541
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 9303 11561
imp 9469 11562
imp 8015 11563
imp 1232 11564
imp 1910 1970
imp 307 11566
all 11567
* 747 5
s 9566
= 11569 11570
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 441 11577
imp 8134 11578
imp 11568 11579
imp 3247 11580
all 11581
imp 426 2055
imp 307 11583
all 11584
* 780 5
* 7299 1
s 11587
= 11586 11588
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 441 11595
imp 437 11596
imp 11585 11597
imp 3293 11598
all 11599
all 11600
spec 462 117 1486
spec 11601 17 11602
spec 11582 17 11603
spec 11565 5 11604
mp 422 11605 1486
mp 433 11606 1486
spec 97 17 1486
mp 11553 11607 11608
mp 802 11609 1486
= 7 625
imp 11611 89
all 11612
imp 11613 89
* 9671 17
s 11615
= 9703 11616
imp 11617 89
all 11618
imp 11619 89
imp 11614 11620
all 11621
imp 11622 89
all 11623
imp 11624 89
= 7 851
imp 11626 89
all 11627
imp 11628 89
* 8269 1
* 8300 17
s 11631
= 11630 11632
imp 11633 89
all 11634
imp 11635 89
imp 11629 11636
all 11637
imp 11638 89
all 11639
imp 11640 89
* 132 11616
+ 11642 17
* 9671 11643
s 11644
= 9703 11645
imp 11646 89
all 11647
imp 11648 89
imp 11614 11649
all 11650
* 17 9530
+ 11652 1
spec 11639 11653 1486
* 780 1
= 11655 5
imp 11656 89
all 11657
imp 11658 89
s 9779
* 9371 11660
* 117 11660
+ 11662 5
* 8017 11663
s 11664
= 1 11645
* 9671 1
s 11667
* 132 11668
+ 11669 1
* 9671 11670
s 11671
* 9673 11668
= 11672 11673
* 8300 1
s 11675
* 5 11676
+ 11677 1
* 8300 11678
s 11679
* 8300 5
s 11681
* 11682 11676
= 11680 11683
all 11684
spec 473 8017 1486
spec 11685 117 11686
spec 11674 5 11687
refl 11665
law 11689
subst 11666 11665 11661 11688 11690
imp 2238 89
* 9673 11616
= 9703 11693
imp 11694 89
all 11695
imp 11696 89
* 8300 257
s 11698
= 11655 11699
imp 11700 89
all 11701
imp 11702 89
* 11699 5
= 11655 11704
imp 11705 89
all 11706
imp 11707 89
imp 11703 11708
= 9623 17
imp 11710 89
all 11711
imp 11712 89
= 9623 69
imp 11714 89
all 11715
imp 11716 89
imp 11713 11717
all 11718
* 198 574
s 11720
spec 327 11721 1486
spec 11719 9371 11722
spec 11709 11660 11723
= 7 257
imp 11725 89
all 11726
imp 11727 89
= 11630 11699
imp 11729 89
all 11730
imp 11731 89
imp 9700 11732
spec 11733 1 1486
spec 214 132 9257
spec 330 1 1486
spec 329 132 11736
mp 11614 11737 1486
mp 1566 11735 11738
mp 11692 11739 1486
mp 11728 11734 11740
mp 9707 11724 11741
mp 11697 1486 11742
intro 11743
* 8300 117
s 11745
* 11699 11746
= 11630 11747
imp 11748 89
all 11749
imp 11750 89
subst 1487 1 132 1486 1518
* 851 752
s 11753
* 11754 1
= 11755 5
imp 11756 89
all 11757
imp 11758 89
* 11660 9371
= 1 11693
* 9673 1
* 1 9673
= 11762 11763
spec 66 9371 1486
spec 11764 11660 11765
refl 11661
law 11767
subst 11761 11661 11760 11766 11768
* 7269 1
= 11770 11616
imp 11771 89
all 11772
imp 11773 89
= 11755 11746
imp 11775 89
all 11776
imp 11777 89
* 11746 5
= 11755 11779
imp 11780 89
all 11781
imp 11782 89
imp 11778 11783
* 1614 785
s 11785
* 11786 1
= 11787 17
imp 11788 89
all 11789
imp 11790 89
= 11787 69
imp 11792 89
all 11793
imp 11794 89
imp 11791 11795
all 11796
spec 327 7240 1486
spec 11797 11660 11798
spec 11784 9371 11799
* 7240 17
= 11801 11660
spec 11772 17 1486
mp 11802 11803 1486
intro 11804
mp 11774 11800 11805
subst 11759 11760 11661 11769 11806
subst 11751 132 1 11752 11807
mp 11697 1486 11808
intro 11809
mp 11692 11744 11810
intro 11811
dne 11812
subst 11659 11661 11665 11691 11813
intro 11814
gen 11815
mp 11651 11654 11816
intro 11817
mp 11641 1486 11818
intro 11819
gen 11820
mp 11546 1486 11821
intro 11822
dne 11823
mp 11625 1486 11824
intro 11825
gen 11826
mp 11549 11610 11827
intro 11828
dne 11829
mp 11542 1486 11830
intro 11831
gen 11832
mp 11467 11527 11833
intro 11834
dne 11835
intro 11836
intro 11837
gen 11838
mp 11482 11523 11839
mp 11470 11474 11840
intro 11841
intro 11842
gen 11843
gen 11844
mp 505 11463 11845
intro 11846
* 17 5890
+ 11848 5
* 117 11849
s 11850
= 11851 1
* 17 17
* 5 11853
* 1 11854
+ 1308 2834
+ 11855 11856
+ 51 11857
s 411
* 11859 5890
= 1 11860
= 11860 1
+ 51 2834
+ 51 1308
* 11863 11864
+ 51 10561
* 11866 5925
= 11867 1
+ 11855 2834
+ 11864 11869
* 5 10564
+ 11871 10561
+ 5925 11872
= 11873 1
+ 1308 11869
+ 51 11875
+ 5924 11872
+ 51 11877
= 11878 294
+ 11871 1
+ 5924 11880
+ 5924 1
+ 11871 11882
= 11881 11883
+ 5929 8
+ 5 5930
= 11885 11886
all 11887
spec 34 1308 1486
spec 11888 11855 11889
spec 11884 2834 11890
refl 11876
law 11892
subst 11879 11875 11857 11891 11893
+ 5925 1
+ 51 11882
= 11895 11896
+ 3049 1
= 11898 11373
all 11899
spec 23 51 1486
spec 11900 1308 11901
spec 11897 11869 11902
subst 11874 11876 11858 11894 11903
* 51 11864
* 2834 11864
+ 11905 11906
* 51 5925
* 10561 5925
+ 11908 11909
= 11910 1
+ 11864 11906
+ 5925 11909
= 11913 11895
= 11909 1
+ 2834 11855
+ 10561 1
+ 1 10561
= 11917 11918
spec 15 2834 1486
spec 11919 11855 11920
* 2834 1308
+ 10867 11922
* 10561 51
* 10561 5924
+ 11924 11925
= 11926 1
+ 2834 11922
+ 10561 11925
= 11929 11917
= 11925 1
* 1 11853
* 5 11932
* 5 10563
* 17 11934
= 11935 1
* 64 11853
spec 10876 11853 10877
* 59 11853
* 69 10563
* 1 10563
= 11940 11941
= 70 1308
spec 66 5 1486
spec 11943 1 11944
refl 11939
law 11946
subst 11942 59 64 11945 11947
= 1 11940
* 153 1
* 117 59
= 11950 11951
all 11952
spec 86 5 1486
spec 11953 1 11954
spec 84 11853 11955
subst 11949 11939 11933 11956 11947
subst 11936 11939 11937 11948 11957
subst 11936 11937 11855 11938 11958
* 17 1308
* 5 11960
* 117 5924
* 17 11962
= 11963 70
= 11962 1
* 1308 17
* 5924 1
* 5 316
= 11967 11968
spec 85 17 4404
spec 11969 17 11970
* 70 17
* 153 117
= 11973 1041
= 316 1041
spec 66 17 1486
spec 11975 1 11976
refl 11972
law 11978
subst 11974 70 1308 11977 11979
= 1 11973
spec 10806 1 10807
spec 11952 17 11982
subst 11981 11972 11960 11983 11979
subst 11965 11972 11966 11980 11984
subst 11965 11966 11932 11971 11985
refl 11961
law 11987
subst 11964 11960 11932 11986 11988
* 17 316
= 10894 11990
spec 11953 17 11954
spec 11991 1308 11992
subst 11931 11961 11933 11989 11993
subst 11931 11933 11855 11959 11994
refl 11928
law 11996
subst 11930 11922 11855 11995 11997
+ 1 11925
= 11926 11999
spec 53 2834 1486
refl 11923
law 12002
subst 12000 10867 2834 12001 12003
subst 11927 11928 11916 11998 12004
* 10561 294
+ 11924 10894
= 12006 12007
* 10584 8
* 10584 5
+ 12010 10803
= 12009 12011
all 12012
spec 74 2834 1486
spec 12013 51 12014
spec 12008 1308 12015
subst 11915 11923 11916 12005 12016
subst 11915 11916 11869 11921 12017
refl 11912
law 12019
subst 11914 11906 11869 12018 12020
+ 1 11909
= 11910 12022
= 11908 1
* 51 51
* 51 1308
+ 12025 12026
* 51 5924
+ 12025 12028
= 12029 1
+ 51 12026
+ 51 12028
= 12032 294
spec 56 1308 1486
refl 12031
law 12035
subst 12033 12026 1308 12034 12036
+ 1 12028
= 12029 12038
spec 56 51 1486
refl 12027
law 12041
subst 12039 12025 51 12040 12042
subst 12030 12031 11864 12037 12043
* 51 294
+ 12025 55
= 12045 12046
spec 11342 51 11343
spec 12047 1308 12048
subst 12024 12027 11864 12044 12049
refl 11907
law 12051
subst 12023 11905 11864 12050 12052
subst 11911 11912 11870 12021 12053
* 11866 1
+ 55 10894
= 12055 12056
spec 6098 2834 6099
spec 12057 11864 12058
subst 11868 11907 11870 12054 12059
subst 11868 11870 11858 11904 12060
* 11863 464
* 11866 5890
= 12063 12055
= 5890 1
+ 1308 51
+ 1 5924
= 11882 12067
spec 15 1308 1486
spec 12068 51 12069
s 1308
= 1 5928
= 5928 1
+ 1308 0
s 12074
= 5948 198
add0 1308
law 12077
refl 12075
law 12079
subst 12076 12074 1308 12078 12080
addS 1308 0
law 12082
subst 12073 12075 12071 12081 12083
refl 12066
law 12085
subst 12072 12066 12071 12084 12086
= 5890 198
refl 464
law 12089
subst 12088 70 1308 11977 12090
subst 12065 12071 12066 12087 12091
subst 12065 12066 11864 12070 12092
refl 12062
law 12094
subst 12064 464 11864 12093 12095
* 1 5890
= 11860 12097
= 11859 1
+ 2834 51
spec 11919 51 11920
s 2834
+ 10561 51
= 1 12103
= 12103 1
+ 2834 0
s 12106
+ 10561 0
s 12108
= 12109 198
add0 2834
law 12111
refl 12107
law 12113
subst 12110 12106 2834 12112 12114
addS 2834 0
law 12116
subst 12105 12107 12102 12115 12117
refl 12100
law 12119
subst 12104 12100 12102 12118 12120
= 11859 198
spec 11975 5 11976
refl 469
law 12124
subst 12122 69 2834 12123 12125
subst 12099 12102 12100 12121 12126
subst 12099 12100 11863 12101 12127
refl 470
law 12129
subst 12098 469 11863 12128 12130
subst 11862 12062 11865 12096 12131
subst 11862 11865 11858 12061 12132
subst 11861 470 11858 12133 12130
+ 11857 51
+ 5924 10561
+ 11871 12136
+ 12137 51
= 12138 1
+ 51 11856
+ 11855 12140
+ 11871 294
+ 51 11880
= 12142 12143
* 17 10587
+ 12145 8
+ 12145 1
+ 5 12147
= 12146 12148
all 12149
spec 34 11855 1486
spec 12150 51 12151
spec 12144 11856 12152
+ 11856 51
+ 11855 12154
+ 12136 51
+ 11871 12156
= 12157 11880
= 12156 1
+ 1308 11863
+ 5924 294
= 12161 11896
spec 11888 51 11889
spec 12162 2834 12163
+ 1308 12100
+ 5924 12103
= 12166 11882
refl 12165
law 12168
subst 12167 12100 11863 12101 12169
+ 12136 1
+ 5924 11917
= 12171 12172
+ 5929 5
+ 12174 1
= 12175 11885
all 12176
spec 23 1308 1486
spec 12177 2834 12178
spec 12173 51 12179
subst 12159 12165 12160 12170 12180
subst 12159 12160 12140 12164 12181
refl 12155
law 12183
subst 12158 12154 12140 12182 12184
+ 12137 1
+ 11871 12171
= 12186 12187
+ 12145 5
+ 12189 1
= 12190 12146
all 12191
spec 23 11855 1486
spec 12192 11856 12193
spec 12188 51 12194
subst 12139 12155 12141 12185 12195
subst 12139 12141 11858 12153 12196
s 11857
= 1 12138
+ 11857 0
s 12200
+ 12137 0
s 12202
= 12203 198
add0 11857
law 12205
refl 12201
law 12207
subst 12204 12200 11857 12206 12208
addS 11857 0
law 12210
subst 12139 12201 12198 12209 12211
refl 12135
law 12213
subst 12199 12135 12198 12212 12214
= 11851 198
= 11850 1
* 1 2834
+ 12218 5
+ 1 12219
* 17 12220
* 5 10561
+ 12222 17
+ 5 12223
* 117 12224
= 12225 1
* 17 12219
+ 70 12227
* 117 12223
+ 153 12229
= 12230 1
+ 1308 12227
+ 5924 12229
= 12233 11882
= 12229 1
* 17 12218
+ 12236 69
* 117 12222
+ 12238 411
= 12239 1
+ 11855 69
+ 11871 411
= 12242 11880
refl 12241
law 12244
subst 12243 69 2834 12123 12245
+ 1 411
= 12239 12247
= 12238 1
* 17 2834
* 1 12250
* 5 11239
= 12252 59
= 11239 1
* 2834 17
spec 11991 17 11992
* 69 17
= 11245 1041
refl 12257
law 12259
subst 12258 69 2834 12123 12260
= 1 11245
* 411 1
* 117 70
= 12263 12264
spec 10806 5 10807
spec 12265 17 12266
subst 12262 12257 12250 12267 12260
subst 12254 12257 12255 12261 12268
subst 12254 12255 11854 12256 12269
refl 12251
law 12271
subst 12253 12250 11854 12270 12272
* 1308 2834
spec 11969 2834 11970
* 70 2834
* 153 10561
= 12277 10562
refl 12276
law 12279
subst 12278 70 1308 11977 12280
= 1 12277
spec 11952 2834 11982
subst 12282 12276 12236 12283 12280
subst 12249 12276 12274 12281 12284
subst 12249 12274 12251 12275 12285
subst 12249 12251 11855 12273 12286
refl 12237
law 12288
subst 12248 12236 11855 12287 12289
subst 12240 12241 11869 12246 12290
+ 12222 1
* 117 12292
+ 12238 316
= 12293 12294
spec 10776 12218 10777
spec 12295 5 12296
subst 12235 12237 11869 12291 12297
refl 12232
law 12299
subst 12234 12227 11869 12298 12300
+ 1 12229
= 12230 12302
refl 12228
law 12304
subst 12303 70 1308 11977 12305
subst 12231 12232 11875 12301 12306
spec 10776 1 10777
spec 9971 12219 12308
subst 12226 12228 11875 12307 12309
subst 12226 11875 11857 11891 12310
= 11850 316
= 11849 1
+ 12219 1
+ 12223 5
= 12315 1
+ 12218 13
+ 12222 8
+ 5 12292
= 12318 12319
* 17 10584
+ 12321 8
+ 12321 1
+ 5 12323
= 12322 12324
all 12325
spec 34 12218 1486
spec 12326 1 12327
spec 12320 5 12328
+ 12218 8
+ 12222 18
= 12331 12292
refl 12330
law 12333
subst 12332 8 13 10153 12334
+ 12223 1
+ 12222 25
= 12336 12337
+ 12321 5
+ 12339 1
= 12340 12322
all 12341
spec 23 12218 1486
spec 12342 5 12343
spec 12338 1 12344
subst 12316 12330 12317 12335 12345
subst 12316 12317 12220 12329 12346
= 11849 13
= 11848 1
* 5 11864
* 17 5925
= 12351 1
+ 5 12218
spec 3053 12218 3054
* 5 1308
+ 9955 12355
* 17 5924
+ 9958 12357
= 12358 1
+ 5 12355
+ 17 12357
= 12361 25
= 12357 1
* 64 17
spec 10876 17 10877
* 59 17
* 69 117
= 12367 1041
refl 12366
law 12369
subst 12368 59 64 11945 12370
= 1 12367
spec 84 17 11955
subst 12372 12366 12355 12373 12370
subst 12363 12366 12364 12371 12374
subst 12363 12364 12218 12365 12375
refl 12360
law 12377
subst 12362 12355 12218 12376 12378
+ 1 12357
= 12358 12380
refl 12356
law 12382
subst 12381 9955 5 4190 12383
subst 12359 12360 12353 12379 12384
spec 9987 1308 9988
subst 12352 12356 12353 12385 12386
subst 12352 12353 12219 12354 12387
= 11848 70
refl 465
law 12390
subst 12389 464 11864 12093 12391
subst 12349 12350 12219 12388 12392
refl 466
law 12394
subst 12348 465 12219 12393 12395
subst 12313 12314 12220 12347 12396
refl 467
law 12398
subst 12312 466 12220 12397 12399
subst 12217 12221 11857 12311 12400
refl 468
law 12402
subst 12216 467 11857 12401 12403
subst 11852 12198 12135 12215 12404
subst 11852 12135 11858 12197 12405
subst 11852 11858 470 12134 12406
gen 12407
gen 12408
gen 12409
mp 474 11847 12410
intro 12411
* 6616 5
* 7240 1
s 12414
= 12413 12415
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
= 58 257
imp 12423 89
all 12424
spec 8014 198 1486
spec 298 1 1486
mp 298 12426 12427
imp 697 191
imp 7880 12429
spec 11509 17 11510
spec 12430 117 12431
+ 198 5
= 12433 17
spec 483 5 1486
+ 6 17
= 12436 1
+ 51 13
+ 173 5
= 1 12439
= 12439 1
+ 4474 5
= 12442 1
+ 51 18
= 12444 294
refl 11373
law 12446
subst 12445 8 13 10153 12447
+ 4474 1
+ 51 25
= 12449 12450
spec 11900 5 11901
spec 12451 1 12452
subst 12443 11373 12438 12448 12453
= 12439 13
refl 7
law 12456
subst 12455 6 3049 3083 12457
subst 12441 11898 12438 12454 12458
subst 12440 7 12438 12459 12457
+ 294 5
spec 11900 1 11901
spec 11899 5 12462
= 12436 42
= 6 1
spec 15 1 1486
spec 14 51 12466
= 1 3052
= 3052 1
+ 1 0
s 12470
= 3060 198
add0 1
law 12473
refl 12471
law 12475
subst 12472 12470 1 12474 12476
addS 1 0
law 12478
subst 12469 12471 198 12477 12479
refl 5935
law 12481
subst 12468 5935 198 12480 12482
subst 12465 5935 294 12467 12483
refl 12433
law 12485
subst 12464 198 294 12484 12486
subst 12437 12461 12438 12463 12487
subst 12437 12438 7 12460 12488
subst 12437 7 17 1486 12489
mp 12434 12435 12490
intro 12491
mp 485 12432 12492
mp 1555 12493 1486
mp 9303 12428 12494
* 8155 5
s 11770
= 12496 12497
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
* 6616 1
* 6615 6615
* 6615 12506
s 12507
= 12505 12508
imp 12509 89
all 12510
= 294 6615
imp 12512 89
all 12513
imp 12514 89
spec 409 442 1486
= 294 630
imp 12517 89
all 12518
imp 12519 89
imp 307 12520
imp 9477 12521
spec 314 173 1486
spec 12522 257 12523
mp 9473 12524 9508
mp 3247 12525 1486
mp 12515 12516 12526
* 625 752
s 12528
* 12529 5
s 11755
= 12530 12531
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
* 623 8154
* 5853 12539
+ 12540 5
* 8155 12541
= 12542 12497
imp 12543 89
all 12544
imp 12545 89
* 361 6615
* 2612 12547
+ 12548 1
spec 12536 12549 1486
* 6616 12549
* 7240 12548
s 12552
= 12551 12553
spec 12544 12548 1486
= 12542 1
* 6616 12548
+ 12557 12505
* 8155 12540
+ 12559 12496
= 12560 1
+ 12557 12508
* 8154 8154
* 8154 12563
s 12564
+ 12559 12565
= 12566 1
* 575 12548
s 12568
+ 12557 12569
* 7178 12540
s 12571
+ 12559 12572
= 12573 1
+ 6616 575
* 12575 12548
s 12576
+ 8155 7178
* 12578 12540
s 12579
* 1 12540
s 12581
= 12580 12582
= 1 7269
= 7269 1
+ 361 173
* 12586 574
s 12587
+ 623 361
* 12589 581
s 12590
= 12591 1
+ 6615 575
s 12593
= 1 12578
+ 8155 1
+ 8154 1
s 12597
= 12596 12598
spec 11 6615 1486
spec 12599 575 12600
refl 12575
law 12602
subst 12595 12575 12594 12601 12603
= 12591 198
* 12589 1
+ 633 366
= 12606 12607
+ 625 5
* 12609 1
+ 8745 59
= 12610 12611
all 12612
spec 80 361 1486
spec 12613 173 12614
spec 12608 574 12615
refl 12588
law 12617
subst 12605 12587 12593 12616 12618
subst 12592 12594 12575 12604 12619
s 4295
= 7269 12621
+ 361 17
s 12623
= 1 12589
addS 361 17
law 12626
refl 12586
law 12628
subst 12625 12586 12624 12627 12629
= 625 198
+ 623 117
= 1 12632
refl 12623
law 12634
subst 12633 12623 132 1486 12635
refl 623
law 12637
subst 12631 132 12623 12636 12638
subst 10124 12624 12586 12630 12639
refl 7240
law 12641
subst 12622 623 12586 12640 12642
subst 12585 12588 12575 12620 12643
subst 12584 7240 12575 12644 12642
refl 12577
law 12646
subst 12583 12575 7240 12645 12647
+ 12557 12568
s 12649
+ 12559 12571
s 12651
= 12652 198
= 1 12579
* 12578 1
* 8155 1
* 7178 1
+ 12656 12657
= 12655 12658
+ 12529 5
* 12660 1
* 12529 1
+ 12662 59
= 12661 12663
all 12664
spec 80 6616 1486
spec 12665 575 12666
spec 12659 12548 12667
refl 12576
law 12669
subst 12654 12576 12649 12668 12670
refl 12650
law 12672
subst 12653 12649 12576 12671 12673
addS 12557 12568
law 12675
subst 12574 12650 12577 12674 12676
subst 12574 12577 12553 12648 12677
+ 12559 198
= 12566 12679
= 1 12571
= 12571 1
* 173 2612
* 574 12547
* 12683 12684
* 581 12539
* 1 12686
= 12687 12564
* 361 5853
= 1 12689
= 12689 1
* 173 5
* 361 12692
* 361 17
* 623 12694
= 12695 633
refl 12693
law 12697
subst 12696 12692 574 1486 12698
+ 12222 5924
+ 2834 12700
+ 5 12701
= 1 12695
= 12695 1
+ 5 2834
* 4476 12705
* 4530 10566
= 12707 1
+ 12705 12700
+ 10566 1
+ 17 11917
= 12710 12711
spec 9861 2834 9862
spec 12712 12700 12713
* 51 12705
* 117 12705
+ 12715 12716
* 51 10566
* 132 10566
+ 12718 12719
= 12720 1
+ 12705 12716
+ 10566 12719
= 12723 12710
= 12719 1
+ 5924 12222
spec 5932 12222 5933
* 117 2834
+ 153 12728
* 132 10561
+ 151 12730
= 12731 1
+ 5924 12728
+ 5929 12730
= 12734 5930
= 12730 1
* 5 411
* 17 4097
= 12738 70
refl 12737
law 12740
subst 12739 411 10561 10946 12741
* 5924 17
* 5929 1
* 17 1384
= 12744 12745
spec 11953 117 11954
spec 12746 17 12747
* 153 17
* 151 117
= 12750 1041
refl 12749
law 12752
subst 12751 153 5924 5937 12753
= 1 12750
* 151 1
* 132 70
= 12756 12757
spec 4423 5 4424
spec 12758 17 12759
subst 12755 12749 12728 12760 12753
subst 12736 12749 12743 12754 12761
subst 12736 12743 12737 12748 12762
subst 12736 12737 12222 12742 12763
refl 12733
law 12765
subst 12735 12728 12222 12764 12766
+ 1 12730
= 12731 12768
refl 12729
law 12770
subst 12769 153 5924 5937 12771
subst 12732 12733 12726 12767 12772
* 132 25
+ 151 1384
= 12774 12775
* 257 8
+ 4419 1317
= 12777 12778
all 12779
spec 74 117 1486
spec 12780 5 12781
spec 12776 2834 12782
subst 12725 12729 12726 12773 12783
subst 12725 12726 12700 12727 12784
refl 12722
law 12786
subst 12724 12716 12700 12785 12787
+ 1 12719
= 12720 12789
= 12718 1
* 51 2834
+ 223 12792
+ 3018 11318
= 12794 1
+ 5 12792
+ 17 11318
= 12797 25
spec 56 2834 1486
refl 12796
law 12800
subst 12798 12792 2834 12799 12801
+ 1 11318
= 12794 12803
refl 12793
law 12805
subst 12804 223 5 3076 12806
subst 12795 12796 12705 12802 12807
spec 11338 2834 11344
subst 12791 12793 12705 12808 12809
refl 12717
law 12811
subst 12790 12715 12705 12810 12812
subst 12721 12722 12709 12788 12813
spec 6094 12705 6100
subst 12708 12717 12709 12814 12815
subst 12708 12709 12702 12714 12816
* 4476 12692
* 4530 12694
= 12819 6092
= 12694 1
* 4474 5
* 4476 17
= 12823 1
+ 223 69
+ 3018 411
= 12826 1
+ 5 69
+ 17 411
= 12829 25
refl 12828
law 12831
subst 12830 69 2834 12123 12832
= 12826 12247
refl 12825
law 12835
subst 12834 223 5 3076 12836
subst 12827 12828 12705 12833 12837
= 11418 11421
spec 6098 17 6099
spec 12839 5 12840
subst 12824 12825 12705 12838 12841
= 12694 1308
refl 12692
law 12844
subst 12843 173 4474 4520 12845
subst 12821 12822 12705 12842 12846
refl 12818
law 12848
subst 12820 12692 12705 12847 12849
* 1 12694
= 12695 12851
subst 12852 361 4476 6125 12698
subst 12704 12818 12706 12850 12853
subst 12704 12706 12702 12817 12854
subst 12703 12693 12702 12855 12698
* 4474 6071
+ 17 5929
* 4476 12858
= 12859 1
+ 2834 12222
+ 6071 12861
+ 10561 12321
+ 12858 12863
= 12864 1
+ 5924 12861
+ 5 12866
+ 5929 12863
+ 17 12868
= 12869 25
= 12868 1
+ 2834 12726
+ 5929 12321
+ 10561 12873
= 12874 11917
refl 12872
law 12876
subst 12875 12726 12700 12727 12877
+ 5929 11917
+ 10561 5930
= 12879 12880
+ 859 8
+ 859 1
+ 5 12883
= 12882 12884
all 12885
spec 34 5924 1486
spec 12886 2834 12887
spec 12881 12222 12888
subst 12871 12872 12701 12878 12889
refl 12867
law 12891
subst 12870 12866 12701 12890 12892
+ 12858 1
+ 17 5930
= 12894 12895
spec 9861 5924 9862
spec 12896 12861 12897
subst 12865 12867 12702 12893 12898
* 51 6071
* 17 6071
+ 12900 12901
* 51 12858
* 117 12858
+ 12903 12904
= 12905 1
+ 6071 12901
+ 12858 12904
= 12908 12894
= 12904 1
+ 69 12357
* 117 5929
+ 411 12912
= 12913 1
+ 2834 12357
+ 10561 12912
= 12916 11917
= 12912 1
* 2834 117
spec 11991 117 11992
* 411 132
= 12921 4408
refl 12367
law 12923
subst 12922 69 2834 12123 12924
= 1 12921
spec 12265 117 12266
subst 12926 12367 12357 12927 12924
subst 12918 12367 12919 12925 12928
subst 12918 12919 12222 12920 12929
refl 12915
law 12931
subst 12917 12357 12222 12930 12932
+ 1 12912
= 12913 12934
refl 12911
law 12936
subst 12935 69 2834 12123 12937
subst 12914 12915 12861 12933 12938
* 117 25
+ 411 316
= 12940 12941
spec 10776 5 10777
spec 12942 5924 12943
subst 12910 12911 12861 12939 12944
refl 12907
law 12946
subst 12909 12901 12861 12945 12947
+ 1 12904
= 12905 12949
= 12903 1
+ 223 12028
* 51 5929
+ 3018 12953
= 12954 1
+ 5 12028
+ 17 12953
= 12957 25
spec 56 5924 1486
refl 12956
law 12960
subst 12958 12028 5924 12959 12961
+ 1 12953
= 12954 12963
refl 12952
law 12965
subst 12964 223 5 3076 12966
subst 12955 12956 6071 12962 12967
spec 11338 5924 11344
subst 12951 12952 6071 12968 12969
refl 12902
law 12971
subst 12950 12900 6071 12970 12972
subst 12906 12907 12862 12948 12973
spec 12839 6071 12840
subst 12860 12902 12862 12974 12975
subst 12860 12862 12702 12899 12976
* 4474 2612
* 4476 5853
= 12979 11418
refl 12978
law 12981
subst 12980 2612 6071 6129 12982
* 1 5853
= 12689 12984
refl 12683
law 12986
subst 12985 173 4474 4520 12987
subst 12691 12978 12857 12983 12988
subst 12691 12857 12702 12977 12989
subst 12691 12702 12693 12856 12990
subst 12691 12693 6615 12699 12991
subst 12690 12683 6615 12992 12987
* 8154 1
= 12994 12564
= 1 12686
= 12686 1
* 574 361
* 12998 6615
* 581 623
* 13000 8154
* 1 8154
= 13001 13002
= 2020 4295
spec 66 574 1486
spec 13004 361 13005
refl 12999
law 13007
subst 13003 12998 6615 13006 13008
= 1 13001
* 13000 1
* 581 633
= 13011 13012
* 752 5
* 13014 1
* 752 59
= 13015 13016
all 13017
spec 86 574 1486
spec 13018 361 13019
spec 13013 6615 13020
subst 13010 12999 12684 13021 13008
subst 12997 12999 12506 13009 13022
refl 12684
law 13024
subst 12996 12684 12506 13023 13025
refl 12507
law 13027
subst 12995 12506 12684 13026 13028
subst 12688 6615 12683 12993 13029
* 5853 1
* 7178 13031
* 12689 2020
= 13032 13033
* 7224 59
* 630 2090
= 13035 13036
all 13037
* 5273 59
* 1014 70
= 13039 13040
all 13041
all 13042
spec 417 173 1486
spec 13043 574 13044
spec 13038 2612 13045
spec 13034 12547 13046
subst 12682 12685 12507 13030 13047
refl 12568
law 13049
subst 12681 12568 12507 13048 13050
refl 12562
law 13052
subst 12680 12507 12568 13051 13053
subst 12567 12570 12553 12678 13054
+ 12559 1
= 12560 13056
refl 12558
law 13058
subst 13057 12505 12508 1486 13059
subst 12561 12562 12553 13055 13060
+ 12540 1
* 8155 13062
+ 12559 12656
= 13063 13064
* 12529 8
+ 12530 12662
= 13066 13067
all 13068
spec 74 6616 1486
spec 13069 12548 13070
spec 13065 1 13071
subst 12556 12558 12553 13061 13072
mp 12554 12555 13073
intro 13074
mp 12546 12550 13075
intro 13076
mp 12538 1486 13077
intro 13078
gen 13079
mp 12511 12527 13080
intro 13081
dne 13082
mp 12504 1486 13083
intro 13084
gen 13085
mp 12425 12495 13086
intro 13087
dne 13088
mp 12422 1486 13089
intro 13090
gen 13091
mp 440 1486 13092
intro 13093
dne 13094
intro 13095
intro 13096
intro 13097
intro 13098
gen 13099
gen 13100
gen 13101
gen 13102
mp 463 12412 13103
intro 13104
* 4097 69
= 13106 1
* 117 83
* 117 69
* 132 13109
= 13110 1
* 117 10875
* 151 153
= 1 13113
spec 12758 70 12759
refl 413
law 13116
subst 13114 413 13112 13115 13117
= 13110 1384
= 13109 1
* 17 153
= 1 13121
= 13121 1
= 13121 70
refl 10875
law 13125
subst 13124 70 1308 11977 13126
subst 13123 12355 12218 12376 13127
subst 13122 10875 12218 13128 13126
* 17 64
= 12728 1
* 1 69
= 12737 59
refl 13132
law 13134
subst 13133 69 2834 12123 13135
* 1308 5
spec 11969 5 11970
* 70 5
= 12749 1308
refl 13139
law 13141
subst 13140 70 1308 11977 13142
= 1 12749
spec 11952 5 11982
subst 13144 13139 13130 13145 13142
subst 13131 13139 13137 13143 13146
subst 13131 13137 13132 13138 13147
subst 13131 13132 12218 13136 13148
= 13109 316
refl 83
law 13151
subst 13150 59 64 11945 13152
subst 13120 13130 12218 13149 13153
subst 13120 12218 10875 13129 13154
refl 13108
law 13156
subst 13119 83 10875 13155 13157
subst 13111 13112 413 13118 13158
spec 11254 59 11255
subst 13107 13108 413 13159 13160
gen 13161
gen 13162
gen 13163
gen 13164
mp 418 13105 13165
intro 13166
spec 400 1 1486
mp 307 13168 1486
* 173 1
* 17 11853
s 13171
= 13170 13172
imp 13173 89
all 13174
imp 13175 89
s 59
* 6 13177
= 13178 404
spec 13174 13177 1486
s 64
* 198 13181
* 1 1
* 1 13183
s 13184
= 13182 13185
subst 1470 5 198 1486 4392
* 6 5
s 13188
* 6857 13189
= 13190 1
+ 13183 13184
+ 13183 13192
+ 13183 13193
+ 1 13194
+ 1 13195
+ 1 13196
+ 51 13197
+ 51 13198
* 198 198
* 198 13200
s 13201
* 6 6
* 6 13203
s 13204
= 1 13205
= 13205 1
+ 13198 51
+ 402 403
+ 402 13209
+ 402 13210
+ 5 13211
+ 5 13212
+ 5 13213
+ 51 13214
+ 13215 51
= 13216 1
+ 13197 51
+ 51 13218
+ 13214 51
+ 51 13220
= 13221 294
= 13220 1
+ 51 13196
+ 1 13224
spec 11374 13196 11376
+ 13196 51
+ 1 13227
+ 13213 51
+ 5 13229
= 13230 8
= 13229 1
+ 51 13195
+ 1 13233
spec 11374 13195 11376
+ 13195 51
+ 1 13236
+ 13212 51
+ 5 13238
= 13239 8
= 13238 1
+ 51 13194
+ 1 13242
spec 11374 13194 11376
+ 13194 51
+ 1 13245
+ 13211 51
+ 5 13247
= 13248 8
= 13247 1
+ 51 13193
+ 13183 13251
+ 402 294
+ 402 1
+ 51 13254
= 13253 13255
+ 11853 8
+ 11853 1
+ 5 13258
= 13257 13259
all 13260
spec 34 13183 1486
spec 13261 51 13262
spec 13256 13193 13263
+ 13193 51
+ 13183 13265
+ 13210 51
+ 402 13267
= 13268 13254
= 13267 1
+ 51 13192
+ 13183 13271
spec 13256 13192 13263
+ 13192 51
+ 13183 13274
+ 13209 51
+ 402 13276
= 13277 13254
= 13276 1
+ 51 13184
+ 13183 13280
spec 13256 13184 13263
+ 13184 51
+ 13183 13283
+ 403 51
+ 402 13285
= 13286 13254
+ 403 1
+ 1 403
= 13288 13289
spec 15 13184 1486
spec 13290 51 13291
refl 13284
law 13293
subst 13287 13283 13280 13292 13294
+ 13209 1
+ 402 13288
= 13296 13297
+ 11853 5
+ 13299 1
= 13300 13257
all 13301
spec 23 13183 1486
spec 13302 13184 13303
spec 13298 51 13304
subst 13279 13284 13281 13295 13305
subst 13279 13281 13271 13282 13306
refl 13275
law 13308
subst 13278 13274 13271 13307 13309
+ 13210 1
+ 402 13296
= 13311 13312
spec 13302 13192 13303
spec 13313 51 13314
subst 13270 13275 13272 13310 13315
subst 13270 13272 13251 13273 13316
refl 13266
law 13318
subst 13269 13265 13251 13317 13319
+ 13211 1
+ 402 13311
= 13321 13322
spec 13302 13193 13303
spec 13323 51 13324
subst 13250 13266 13252 13320 13325
subst 13250 13252 13242 13264 13326
refl 13246
law 13328
subst 13249 13245 13242 13327 13329
+ 13212 1
+ 5 13321
= 13331 13332
spec 22 13194 9904
spec 13333 51 13334
subst 13241 13246 13243 13330 13335
subst 13241 13243 13233 13244 13336
refl 13237
law 13338
subst 13240 13236 13233 13337 13339
+ 13213 1
+ 5 13331
= 13341 13342
spec 22 13195 9904
spec 13343 51 13344
subst 13232 13237 13234 13340 13345
subst 13232 13234 13224 13235 13346
refl 13228
law 13348
subst 13231 13227 13224 13347 13349
+ 13214 1
+ 5 13341
= 13351 13352
spec 22 13196 9904
spec 13353 51 13354
subst 13223 13228 13225 13350 13355
subst 13223 13225 13198 13226 13356
refl 13219
law 13358
subst 13222 13218 13198 13357 13359
+ 13215 1
+ 51 13351
= 13361 13362
spec 11900 13197 11901
spec 13363 51 13364
subst 13217 13219 13199 13360 13365
s 13198
= 1 13216
+ 13198 0
s 13369
+ 13215 0
s 13371
= 13372 198
add0 13198
law 13374
refl 13370
law 13376
subst 13373 13369 13198 13375 13377
addS 13198 0
law 13379
subst 13217 13370 13367 13378 13380
refl 13208
law 13382
subst 13368 13208 13367 13381 13383
= 13205 198
= 13204 1
+ 1 13183
+ 1 13387
+ 51 13388
* 294 13389
+ 5 402
+ 5 13391
+ 51 13392
* 3049 13393
= 13394 1
+ 1 13193
+ 13389 13396
+ 5 13210
+ 13393 13398
= 13399 1
+ 13388 13396
+ 51 13401
+ 13392 13398
+ 51 13403
= 13404 294
= 13403 1
+ 13387 13396
+ 1 13407
+ 13391 13398
+ 5 13409
= 13410 8
= 13409 1
+ 13183 13396
+ 1 13413
+ 402 13398
+ 5 13415
= 13416 8
+ 402 8
+ 5 13254
= 13418 13419
spec 13261 1 13262
spec 13420 13193 13421
refl 13414
law 13423
subst 13417 13413 13195 13422 13424
+ 13391 1
= 13426 13419
spec 22 13183 9904
spec 13427 13396 13428
subst 13412 13414 13196 13425 13429
refl 13408
law 13431
subst 13411 13407 13196 13430 13432
+ 13392 1
+ 5 13426
= 13434 13435
spec 22 13387 9904
spec 13436 13396 13437
subst 13406 13408 13197 13433 13438
refl 13402
law 13440
subst 13405 13401 13197 13439 13441
+ 13393 1
+ 51 13434
= 13443 13444
spec 11900 13388 11901
spec 13445 13396 13446
subst 13400 13402 13198 13442 13447
* 51 13389
* 1 13389
+ 13449 13450
* 51 13393
* 5 13393
+ 13452 13453
= 13454 1
+ 13389 13450
+ 13393 13453
= 13457 13443
= 13453 1
* 1 13388
+ 52 13460
* 5 13392
+ 9955 13462
= 13463 1
+ 1 13460
+ 5 13462
= 13466 8
= 13462 1
* 1 13387
+ 13183 13469
* 5 13391
+ 402 13471
= 13472 13254
* 5 8
+ 402 59
= 13474 13475
spec 73 1 10008
spec 13476 13183 13477
refl 13470
law 13479
subst 13473 13469 13192 13478 13480
spec 13476 13387 13477
subst 13468 13470 13193 13481 13482
refl 13465
law 13484
subst 13467 13460 13193 13483 13485
+ 1 13462
= 13463 13487
refl 13461
law 13489
subst 13488 52 1 10016 13490
subst 13464 13465 13396 13486 13491
spec 10023 13388 10024
subst 13459 13461 13396 13492 13493
refl 13456
law 13495
subst 13458 13450 13396 13494 13496
+ 1 13453
= 13454 13498
= 13452 1
* 51 13388
+ 12025 13501
* 51 13392
+ 12025 13503
= 13504 1
+ 51 13501
+ 51 13503
= 13507 294
= 13503 1
* 51 13387
+ 55 13510
* 51 13391
+ 223 13512
= 13513 1
+ 1 13510
+ 5 13512
= 13516 8
= 13512 1
* 51 13183
+ 55 13519
* 51 402
+ 223 13521
= 13522 1
+ 1 13519
+ 5 13521
= 13525 8
spec 56 13183 1486
refl 13524
law 13528
subst 13526 13519 13183 13527 13529
+ 1 13521
= 13522 13531
refl 13520
law 13533
subst 13532 55 1 10491 13534
subst 13523 13524 13387 13530 13535
spec 11342 1 11343
spec 11341 13183 13537
subst 13518 13520 13387 13536 13538
refl 13515
law 13540
subst 13517 13510 13387 13539 13541
+ 1 13512
= 13513 13543
refl 13511
law 13545
subst 13544 55 1 10491 13546
subst 13514 13515 13388 13542 13547
spec 11341 13387 13537
subst 13509 13511 13388 13548 13549
refl 13506
law 13551
subst 13508 13501 13388 13550 13552
+ 1 13503
= 13504 13554
refl 13502
law 13556
subst 13555 12025 51 12040 13557
subst 13505 13506 13389 13553 13558
spec 12047 13388 12048
subst 13500 13502 13389 13559 13560
refl 13451
law 13562
subst 13499 13449 13389 13561 13563
subst 13455 13456 13397 13497 13564
spec 6098 1 6099
spec 6097 13389 13566
subst 13395 13451 13397 13565 13567
subst 13395 13397 13198 13448 13568
* 294 13200
* 3049 13203
= 13571 6095
= 13203 1
* 294 294
* 3049 3049
= 13575 1
+ 294 13387
spec 11899 13387 12462
* 1 294
+ 12045 13579
* 51 3049
* 5 3049
+ 13581 13582
= 13583 1
+ 294 13579
+ 3049 13582
= 13586 11898
= 13582 1
+ 52 13183
+ 9955 402
+ 1 402
= 13590 13591
refl 13589
law 13593
subst 13592 52 1 10016 13594
spec 10023 1 10024
subst 13588 13589 13387 13595 13596
refl 13585
law 13598
subst 13587 13579 13387 13597 13599
+ 1 13582
= 13583 13601
= 13581 1
+ 12025 223
= 13604 1
+ 51 55
+ 51 223
= 13607 294
refl 13606
law 13609
subst 13608 55 1 10491 13610
+ 1 223
= 13604 13612
refl 12046
law 13614
subst 13613 12025 51 12040 13615
subst 13605 13606 294 13611 13616
spec 12047 1 12048
subst 13603 12046 294 13617 13618
refl 13580
law 13620
subst 13602 12045 294 13619 13621
subst 13584 13585 13577 13600 13622
spec 6097 294 13566
subst 13576 13580 13577 13623 13624
subst 13576 13577 13389 13578 13625
* 294 198
* 3049 6
= 13628 6095
refl 13627
law 13630
subst 13629 198 294 12484 13631
* 1 6
= 13203 13633
refl 13200
law 13635
subst 13634 198 294 12484 13636
subst 13573 13627 13574 13632 13637
subst 13573 13574 13389 13626 13638
refl 13570
law 13640
subst 13572 13200 13389 13639 13641
* 1 13203
= 13204 13643
refl 13201
law 13645
subst 13644 198 294 12484 13646
subst 13386 13570 13390 13642 13647
subst 13386 13390 13198 13569 13648
refl 13202
law 13650
subst 13385 13201 13198 13649 13651
subst 13207 13367 13208 13384 13652
subst 13207 13208 13199 13366 13653
subst 13206 13202 13199 13654 13651
+ 51 294
+ 51 13387
* 13656 13657
+ 51 3049
+ 51 13391
* 13659 13660
= 13661 1
+ 1 13396
+ 51 13663
+ 13657 13664
+ 5 13398
+ 51 13666
+ 13660 13667
= 13668 1
+ 13387 13664
+ 51 13670
+ 13391 13667
+ 51 13672
= 13673 294
= 13672 1
+ 13183 13664
+ 1 13676
+ 402 13667
+ 5 13678
= 13679 8
= 13678 1
+ 13183 13663
+ 51 13682
+ 402 13666
+ 51 13684
= 13685 294
= 13684 1
spec 13420 13396 13421
subst 13687 13414 13196 13425 13688
refl 13683
law 13690
subst 13686 13682 13196 13689 13691
spec 13256 13663 13263
subst 13681 13683 13224 13692 13693
refl 13677
law 13695
subst 13680 13676 13224 13694 13696
spec 13427 13664 13428
subst 13675 13677 13225 13697 13698
subst 13675 13225 13198 13226 13699
refl 13671
law 13701
subst 13674 13670 13198 13700 13702
+ 13660 1
+ 51 13426
= 13704 13705
spec 11900 13387 11901
spec 13706 13664 13707
subst 13669 13671 13199 13703 13708
* 51 13657
* 294 13657
+ 13710 13711
* 51 13660
* 3049 13660
+ 13713 13714
= 13715 1
+ 13657 13711
+ 13660 13714
= 13718 13704
= 13714 1
+ 1 13192
+ 13657 13721
+ 5 13209
+ 13660 13723
= 13724 1
+ 13387 13721
+ 51 13726
+ 13391 13723
+ 51 13728
= 13729 294
= 13728 1
+ 13183 13721
+ 1 13732
+ 402 13723
+ 5 13734
= 13735 8
spec 13420 13192 13421
refl 13733
law 13738
subst 13736 13732 13396 13737 13739
spec 13427 13721 13428
subst 13731 13733 13663 13740 13741
refl 13727
law 13743
subst 13730 13726 13663 13742 13744
spec 13706 13721 13707
subst 13725 13727 13664 13745 13746
* 1 13657
+ 13710 13748
* 5 13660
+ 13713 13750
= 13751 1
+ 13657 13748
+ 13660 13750
= 13754 13704
= 13750 1
+ 52 13469
+ 9955 13471
= 13758 1
+ 1 13469
+ 5 13471
= 13761 8
refl 13760
law 13763
subst 13762 13469 13192 13478 13764
+ 1 13471
= 13758 13766
refl 13757
law 13768
subst 13767 52 1 10016 13769
subst 13759 13760 13721 13765 13770
spec 10023 13387 10024
subst 13756 13757 13721 13771 13772
refl 13753
law 13774
subst 13755 13748 13721 13773 13775
+ 1 13750
= 13751 13777
= 13713 1
+ 12025 13510
+ 12025 13512
= 13781 1
+ 51 13510
+ 51 13512
= 13784 294
refl 13783
law 13786
subst 13785 13510 13387 13539 13787
= 13781 13543
refl 13780
law 13790
subst 13789 12025 51 12040 13791
subst 13782 13783 13657 13788 13792
spec 12047 13387 12048
subst 13779 13780 13657 13793 13794
refl 13749
law 13796
subst 13778 13710 13657 13795 13797
subst 13752 13753 13722 13776 13798
spec 6097 13657 13566
subst 13720 13749 13722 13799 13800
subst 13720 13722 13664 13747 13801
refl 13717
law 13803
subst 13719 13711 13664 13802 13804
+ 1 13714
= 13715 13806
refl 13712
law 13808
subst 13807 13710 13657 13795 13809
subst 13716 13717 13665 13805 13810
* 13659 1
+ 55 6095
= 13812 13813
spec 6098 294 6099
spec 13814 13657 13815
subst 13662 13712 13665 13811 13816
subst 13662 13665 13199 13709 13817
* 198 1
s 13819
* 13656 13820
* 13659 13189
= 13822 13812
= 13189 1
+ 13387 51
+ 13391 51
= 13826 1
+ 51 13183
+ 1 13828
spec 11374 13183 11376
+ 13183 51
+ 1 13831
+ 402 51
+ 5 13833
= 13834 8
= 13254 13591
spec 15 13183 1486
spec 13836 51 13837
refl 13832
law 13839
subst 13835 13831 13828 13838 13840
spec 13427 51 13428
subst 13827 13832 13829 13841 13842
subst 13827 13829 13657 13830 13843
s 13387
= 1 13826
+ 13387 0
s 13847
+ 13391 0
s 13849
= 13850 198
add0 13387
law 13852
refl 13848
law 13854
subst 13851 13847 13387 13853 13855
addS 13387 0
law 13857
subst 13827 13848 13845 13856 13858
refl 13825
law 13860
subst 13846 13825 13845 13859 13861
= 13189 198
= 13188 1
* 294 1
* 3049 5
= 13866 1
+ 55 13183
+ 223 402
= 13869 13591
refl 13868
law 13871
subst 13870 55 1 10491 13872
spec 6097 1 13566
subst 13867 13868 13387 13873 13874
= 13188 64
refl 13819
law 13877
subst 13876 198 294 12484 13878
subst 13864 13865 13387 13875 13879
refl 13820
law 13881
subst 13863 13819 13387 13880 13882
subst 13824 13845 13825 13862 13883
subst 13824 13825 13657 13844 13884
refl 13821
law 13886
subst 13823 13820 13657 13885 13887
* 1 13189
= 13190 13889
s 198
= 6857 1
+ 294 51
+ 3049 51
= 13894 1
+ 51 5935
+ 51 3052
= 13897 294
refl 13896
law 13899
subst 13898 5935 294 12467 13900
spec 11899 51 12462
subst 13895 13896 13656 13901 13902
s 294
= 1 13894
+ 294 0
s 13906
+ 3049 0
s 13908
= 13909 198
add0 294
law 13911
refl 13907
law 13913
subst 13910 13906 294 13912 13914
addS 294 0
law 13916
subst 13895 13907 13904 13915 13917
refl 13893
law 13919
subst 13905 13893 13904 13918 13920
= 6857 198
refl 13891
law 13923
subst 13922 198 294 12484 13924
subst 13892 13904 13893 13921 13925
subst 13892 13893 13656 13903 13926
* 13891 13820
refl 13928
law 13929
subst 13890 13891 13656 13927 13930
subst 13191 13821 13658 13888 13931
subst 13191 13658 13199 13818 13932
subst 13191 13199 13202 13655 13933
subst 13186 198 5 13187 13934
mp 13179 13180 13935
intro 13936
mp 13176 1486 13937
intro 13938
gen 13939
mp 201 13169 13940
intro 13941
dne 13942
intro 13943
gen 13944
mp 410 13167 13945
intro 13946
spec 203 1 1486
mp 307 3524 1486
mp 3520 13949 3531
intro 13950
mp 197 13948 13951
intro 13952
gen 13953
mp 401 13947 13954
intro 13955
imp 388 89
all 13957
= 8539 17
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 678 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
* 198 5
spec 378 13969 1486
spec 13968 17 13970
imp 686 89
all 13972
imp 13973 89
spec 13972 1 1486
imp 8546 686
* 443 1
+ 13977 5
= 13978 574
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
imp 6345 13983
imp 13984 89
imp 13985 6354
all 13986
= 381 581
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 247 13992
imp 13993 89
= 581 249
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 247 13999
imp 14000 89
imp 13994 14001
all 14002
all 14003
spec 392 117 1486
spec 14004 17 14005
spec 13987 5 14006
spec 13976 1 14007
mp 388 14008 1486
mp 256 13975 14009
intro 14010
mp 13974 1486 14011
intro 14012
gen 14013
mp 13958 13971 14014
intro 14015
dne 14016
gen 14017
gen 14018
gen 14019
mp 399 13956 14020
intro 14021
mp 387 1486 8685
intro 14023
dne 14024
mp 247 1486 14025
mp 385 1486 1486
intro 14027
intro 14028
mp 387 1486 14029
intro 14030
dne 14031
spec 526 1 1486
= 257 1
= 1 8698
subst 14035 381 132 1486 8708
subst 14034 381 249 8709 14036
mp 250 14033 14037
intro 14038
mp 528 1486 14039
intro 14040
gen 14041
mp 384 14032 14042
intro 14043
dne 14044
mp 253 14026 14045
intro 14046
intro 14047
gen 14048
gen 14049
gen 14050
gen 14051
mp 393 14022 14052
intro 14053
= 367 173
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
imp 365 14059
imp 14060 89
imp 14061 89
all 14062
imp 14063 89
imp 377 14064
all 14065
= 7 173
imp 14067 89
all 14068
imp 14069 89
+ 13170 5
= 14071 0
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 14070 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
ind 377
+ 58 0
= 14083 0
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
imp 298 14088
imp 14089 89
spec 14079 0 1486
mp 298 1486 12427
* 198 0
+ 14093 0
= 14094 0
spec 14085 0 1486
* 6 0
+ 14097 0
= 14098 1
mul0 198
law 14100
add0 14093
law 14102
subst 14099 14093 0 14101 14103
mp 14095 14096 14104
intro 14105
mp 14087 14092 14106
intro 14107
mp 14090 14091 14108
intro 14109
mp 14081 14082 14110
+ 633 5
= 14112 361
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
imp 11531 14117
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
mp 371 1486 1486
intro 14123
intro 14124
mp 373 1486 14125
intro 14126
dne 14127
+ 8745 5
= 14129 623
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 11614 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
= 6 361
imp 14140 89
= 6554 623
imp 14142 89
all 14143
imp 14144 89
+ 633 173
= 14146 361
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
imp 14145 14151
imp 14152 89
spec 14137 6 1486
imp 3045 89
= 6559 5
imp 14156 89
all 14157
imp 14158 89
imp 14155 14159
imp 1582 14160
spec 215 6 1486
spec 14161 361 14162
mp 7896 14163 1486
mp 14141 14164 1486
mp 14145 1486 14165
+ 366 6
= 14167 173
spec 14148 1 1486
+ 630 173
= 14170 1
s 367
s 8730
= 14173 198
refl 14172
law 14175
subst 14174 367 17 1486 14176
addS 366 5
law 14178
subst 14171 14172 173 14177 14179
mp 14168 14169 14180
intro 14181
mp 14150 14166 14182
intro 14183
mp 14153 14154 14184
intro 14185
mp 14139 1486 14186
intro 14187
+ 633 0
= 14189 361
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
imp 9477 14194
imp 14195 89
spec 14137 0 1486
spec 298 117 1486
mp 9477 1486 14198
* 361 198
+ 14200 0
= 14201 173
spec 14191 198 1486
+ 9166 0
= 14204 1
+ 366 361
= 9012 1
+ 64 1
+ 64 173
= 14208 14209
= 1 623
= 1 173
refl 6
law 14213
subst 14212 6 361 1486 14214
refl 361
law 14216
subst 14211 361 6 14215 14217
+ 58 6
refl 14219
law 14220
subst 14210 6 361 14218 14221
subst 14207 14167 173 14180 14222
mulS 361 1
law 14224
add0 14200
law 14226
subst 14205 14200 14206 14225 14227
subst 14205 14206 173 14223 14228
mp 14202 14203 14229
intro 14230
mp 14193 14199 14231
intro 14232
mp 14196 14197 14233
intro 14234
mp 14139 1486 14235
intro 14236
mp 14141 14188 14237
intro 14238
dne 14239
mp 14139 1486 14240
intro 14241
gen 14242
mp 370 14128 14243
intro 14244
dne 14245
intro 14246
mp 373 1486 8903
intro 14248
dne 14249
mp 365 14247 14250
mp 14122 1486 14251
intro 14252
gen 14253
mp 376 1486 14254
intro 14255
dne 14256
intro 14257
gen 14258
mp 14066 14111 14259
gen 14260
mp 379 14054 14261
intro 14262
= 8 361
imp 14264 89
all 14265
imp 14266 89
imp 14267 346
imp 307 14268
all 14269
imp 14270 350
imp 14271 89
imp 14272 89
imp 307 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 358 14278
all 14279
= 8 0
imp 14281 89
all 14282
imp 14283 89
imp 14284 346
imp 307 14285
all 14286
imp 14287 205
imp 14288 89
imp 14289 89
imp 307 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
ind 358
= 59 173
imp 14297 89
all 14298
imp 14299 89
imp 14284 14300
imp 307 14301
all 14302
imp 107 89
imp 14303 14304
imp 14305 89
imp 14306 89
imp 298 14307
imp 14308 89
spec 14293 198 1486
= 294 0
imp 14311 89
all 14312
imp 14313 89
spec 186 0 1486
spec 3178 1 3179
spec 3177 0 14316
mp 307 14317 1486
mp 14284 14318 1486
mp 14314 14315 14319
intro 14320
dne 14321
intro 14322
intro 14323
gen 14324
mp 14303 1486 14325
mp 107 14326 8521
intro 14327
mp 14306 14092 14328
intro 14329
mp 14309 14310 14330
intro 14331
mp 14295 14296 14332
= 8 623
imp 14334 89
all 14335
imp 14336 89
imp 14337 346
imp 307 14338
all 14339
imp 697 89
imp 14340 14341
imp 14342 89
imp 14343 89
imp 307 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
* 5 173
= 294 14350
imp 14351 89
all 14352
imp 14353 89
* 17 361
= 59 14355
imp 14356 89
all 14357
imp 14358 89
imp 14267 14359
imp 307 14360
all 14361
= 118 14350
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
imp 14362 14367
imp 14368 89
imp 14369 89
imp 14354 14370
imp 14371 89
spec 14347 13633 1486
= 294 173
imp 14374 89
all 14375
imp 14376 89
spec 313 6 5236
mp 307 14378 1486
spec 298 5 1486
mp 14377 14379 14380
mp 14354 1486 14381
imp 14212 89
= 70 117
imp 14384 89
all 14385
imp 14386 89
= 70 153
imp 14388 89
all 14389
imp 14390 89
imp 14387 14391
spec 327 1 1486
spec 326 5 14393
spec 14392 173 14394
imp 426 478
imp 307 14396
spec 14397 1 1486
mp 307 14398 1486
spec 329 17 11736
spec 214 173 9257
mp 14267 14401 1486
mp 14383 14402 1486
mp 365 14400 14403
mp 342 14399 14404
mp 346 14395 14405
mp 14359 1486 14406
intro 14407
= 64 14350
spec 14357 5 1486
= 1308 14355
subst 1487 1 173 1486 1518
* 1 361
= 366 14413
spec 66 173 1486
spec 14414 5 14415
subst 14411 173 1 14412 14416
mp 14409 14410 14417
intro 14418
mp 14359 1486 14419
intro 14420
mp 14383 14408 14421
intro 14422
dne 14423
intro 14424
intro 14425
gen 14426
mp 14362 1486 14427
= 8 14350
imp 14429 89
all 14430
imp 14431 89
spec 5141 1 5142
spec 9422 13633 14433
mp 126 14434 1486
spec 337 1 1486
spec 336 6 14436
mp 14377 14437 14380
mp 14432 14435 14438
mp 14366 14428 14439
intro 14440
mp 14369 14382 14441
intro 14442
mp 14372 14373 14443
intro 14444
intro 14445
mp 126 1486 1486
intro 14447
intro 14448
mp 351 1486 14449
intro 14450
dne 14451
mp 126 14446 14452
intro 14453
mp 349 1486 1486
intro 14455
intro 14456
mp 351 1486 14457
intro 14458
dne 14459
mp 349 14454 14460
intro 14461
mp 352 1486 1486
intro 14463
intro 14464
mp 354 1486 14465
intro 14466
dne 14467
mp 352 14462 14468
intro 14469
mp 354 1486 7858
intro 14471
dne 14472
mp 307 14470 14473
intro 14474
mp 355 14475 1486
mp 14349 1486 14476
intro 14477
gen 14478
mp 357 1486 14479
intro 14480
dne 14481
intro 14482
gen 14483
mp 14280 14333 14484
gen 14485
mp 360 14263 14486
intro 14487
+ 9958 1
= 14489 69
imp 14490 89
all 14491
imp 14492 89
= 25 9958
imp 14494 89
all 14495
imp 14496 89
= 118 10763
imp 14498 89
all 14499
imp 14500 89
+ 10763 1
= 14502 5
imp 14503 89
all 14504
imp 14505 89
imp 14506 126
imp 14501 14507
spec 9423 9955 9424
spec 14508 59 14509
= 5 9955
spec 9264 9955 9265
= 1 9958
refl 9955
law 14514
subst 14513 9955 5 4190 14515
mp 14511 14512 14516
mp 14497 14510 14517
= 14502 153
imp 14519 89
all 14520
imp 14521 89
imp 307 14522
imp 11553 14523
= 152 3123
imp 14525 89
all 14526
imp 14527 89
imp 113 14528
imp 9469 14529
all 14530
= 1255 117
imp 14532 89
all 14533
imp 14534 89
= 3088 153
imp 14536 89
all 14537
imp 14538 89
imp 113 14539
imp 14535 14540
all 14541
all 14542
spec 162 5 1486
spec 14543 5 14544
spec 14531 51 14545
spec 14524 1 14546
mp 3130 14547 3190
mp 307 14548 1486
mp 14493 14518 14549
intro 14550
gen 14551
gen 14552
mp 338 14488 14553
intro 14554
+ 3056 1
= 14556 3052
imp 14557 89
all 14558
imp 14559 89
= 4555 18
imp 14561 89
all 14562
imp 14563 89
imp 14564 9420
all 14565
spec 171 5 1486
spec 14566 1 14567
spec 169 51 14568
= 174 3052
imp 14570 89
all 14571
imp 14572 89
= 14556 173
imp 14574 89
all 14575
imp 14576 89
+ 4506 1
= 14578 361
imp 14579 89
all 14580
imp 14581 89
= 14578 5
imp 14583 89
all 14584
imp 14585 89
imp 1582 14586
imp 14582 14587
+ 4542 1
= 14589 17
imp 14590 89
all 14591
imp 14592 89
= 14589 5
imp 14594 89
all 14595
imp 14596 89
imp 113 14597
imp 14593 14598
all 14599
spec 130 3052 1486
spec 14600 6 14601
spec 14588 5935 14602
= 3052 6
imp 3058 14586
spec 115 3052 1486
spec 14605 6 14606
subst 14212 6 3049 3083 14214
subst 3058 3049 6 14608 3055
mp 14604 14607 14609
mp 14577 14603 14610
= 7 3052
imp 14612 89
all 14613
imp 14614 89
= 727 173
imp 14616 89
all 14617
imp 14618 89
imp 191 1582
imp 14619 14620
spec 1595 198 1596
spec 14621 5935 14622
mp 178 14623 1486
= 198 5935
imp 12465 191
spec 115 198 1486
spec 14626 5935 14627
subst 12468 5935 294 12467 12482
subst 12465 294 5935 14629 12484
mp 14625 14628 14630
mp 14615 14624 14631
mp 14573 14611 14632
mp 14560 14569 14633
intro 14634
gen 14635
gen 14636
mp 331 14555 14637
intro 14638
= 1384 411
imp 14640 89
all 14641
imp 14642 89
* 117 64
= 14644 69
spec 14641 64 1486
* 132 2834
= 14647 1
* 316 5
* 3123 17
= 14650 1308
refl 14649
law 14652
subst 14651 316 17 1486 14653
= 1 14650
spec 4418 5 4425
subst 14655 14649 14644 14656 14653
subst 14648 14649 69 14654 14657
mp 14645 14646 14658
intro 14659
mp 14643 1486 14660
intro 14661
gen 14662
mp 319 1486 14663
intro 14664
dne 14665
intro 14666
gen 14667
gen 14668
gen 14669
mp 328 14639 14670
intro 14671
+ 12025 1
= 14673 69
imp 14674 89
all 14675
imp 14676 89
= 294 12025
imp 14678 89
all 14679
imp 14680 89
= 14673 5
imp 14682 89
all 14683
imp 14684 89
imp 14685 307
imp 14681 14686
spec 3178 12025 3179
spec 14687 59 14688
= 51 12025
= 51 1
imp 14691 307
spec 115 51 1486
spec 14692 12025 14693
= 1 12025
refl 12025
law 14696
subst 14695 12025 51 12040 14697
mp 14690 14694 14698
mp 14681 14689 14699
= 14673 153
imp 14701 89
all 14702
imp 14703 89
imp 307 14704
imp 555 14705
= 9488 3123
imp 14707 89
all 14708
imp 14709 89
imp 113 14710
imp 422 14711
all 14712
spec 9503 5 9504
spec 14713 51 14714
spec 14706 1 14715
mp 303 14716 1486
mp 307 14717 1486
mp 14677 14700 14718
intro 14719
intro 14720
gen 14721
gen 14722
mp 315 14672 14723
intro 14724
imp 102 298
spec 180 0 1486
spec 14726 1 14727
mp 102 14728 5156
gen 14729
mp 299 14725 14730
intro 14731
= 51 230
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
imp 228 14737
imp 14738 89
= 51 249
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
imp 247 14744
imp 14745 89
s 3015
+ 14747 1
= 14748 263
imp 14749 89
all 14750
imp 14751 89
+ 268 3015
= 51 14753
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
imp 14752 14758
imp 14759 89
imp 14746 14760
imp 241 14761
all 14762
all 14763
imp 14739 89
imp 14764 14765
imp 14766 89
imp 14767 89
imp 14739 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
spec 290 51 1486
s 12025
= 222 14775
imp 14776 89
all 14777
imp 14778 89
* 1 14775
+ 14780 51
= 51 14781
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
imp 14779 14786
imp 14787 89
* 173 51
s 14789
= 7 14790
imp 14791 89
all 14792
imp 14793 89
* 1 14790
+ 14795 5
= 51 14796
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
imp 14794 14801
imp 14802 89
+ 5943 1
* 261 51
s 14805
= 14804 14806
imp 14807 89
all 14808
imp 14809 89
* 1 14806
+ 14811 5924
= 51 14812
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
imp 14810 14817
imp 14818 89
imp 14803 14819
imp 241 14820
all 14821
all 14822
imp 14788 89
imp 14823 14824
imp 14825 89
imp 14826 89
imp 14788 14827
imp 14828 89
spec 14771 51 1486
+ 221 0
= 14831 14775
spec 14777 0 1486
= 14831 1
+ 51 51
= 1 14775
= 14775 1
= 1 14835
= 14835 1
+ 51 0
s 14840
= 14841 198
add0 51
law 14843
refl 14841
law 14845
subst 14842 14840 51 14844 14846
addS 51 0
law 14848
subst 14839 14841 221 14847 14849
refl 14835
law 14851
subst 14838 14835 221 14850 14852
= 14775 198
refl 14775
law 14855
subst 14854 12025 51 12040 14856
subst 14837 221 14835 14853 14857
subst 14836 14775 14835 14858 14856
+ 14835 0
add0 14835
law 14861
= 14831 12470
refl 14831
law 14864
subst 14863 221 14835 14853 14865
subst 14834 14860 14835 14862 14866
subst 14834 14835 14775 14859 14867
mp 14832 14833 14868
intro 14869
mp 14779 1486 14870
* 0 14775
+ 14872 51
= 51 14873
spec 14783 0 1486
= 1 14873
= 14873 1
+ 0 51
spec 3 51 1486
= 14873 5935
= 14872 1
* 0 14835
spec 49 14835 1486
= 14872 48
refl 14872
law 14885
subst 14884 14775 14835 14858 14886
subst 14881 14882 0 14883 14887
refl 14873
law 14889
subst 14880 14872 0 14888 14890
subst 14877 14878 51 14879 14891
subst 14876 14873 51 14892 14890
mp 14874 14875 14893
intro 14894
mp 14785 14871 14895
intro 14896
mp 14788 1486 14897
mp 14823 1486 7946
mp 14788 14899 14897
intro 14900
mp 14826 14898 14901
intro 14902
mp 14829 14830 14903
intro 14904
mp 14773 14774 14905
intro 14906
gen 14907
mp 293 14732 14908
intro 14909
spec 6838 1 6839
mp 113 14911 1486
mp 192 14912 1486
mp 191 1598 14913
mp 209 14914 1486
mp 1573 1574 14915
intro 14916
dne 14917
intro 14918
intro 14919
gen 14920
gen 14921
mp 220 14910 14922
intro 14923
mp 197 13948 1486
spec 904 1 1486
+ 623 5
= 14927 1
= 1 138
refl 140
law 14930
subst 14929 140 17 1486 14931
subst 1347 17 140 14932 5017
= 14927 133
+ 51 4502
+ 117 198
+ 132 6
= 1 14937
= 14937 1
+ 132 3049
= 14940 1
+ 51 4554
= 14942 294
spec 6106 1 6107
refl 4533
law 14945
subst 14943 118 4502 14944 14946
+ 132 294
+ 51 133
= 14948 14949
spec 10351 51 10352
spec 14950 1 14951
subst 14941 4533 14935 14947 14952
= 14937 133
refl 14936
law 14955
subst 14954 198 294 12484 14956
subst 14939 4532 14935 14953 14957
subst 14938 14936 14935 14958 14956
+ 4476 1
+ 4530 5
= 14961 1
+ 4530 1
= 14963 14949
spec 11900 117 11901
spec 14964 1 14965
subst 14962 4533 14935 14947 14966
= 14927 13
refl 727
law 14969
subst 14968 361 4476 6125 14970
subst 14928 14960 14935 14967 14971
subst 14928 14935 14936 14959 14972
subst 14934 198 5 13187 14973
subst 14928 140 17 14933 14974
mp 1575 14926 14975
intro 14976
mp 906 1486 14977
intro 14978
gen 14979
mp 201 14925 14980
intro 14981
dne 14982
mp 1578 1486 14983
intro 14984
= 117 118
subst 14986 0 1 3531 4228
subst 5748 25 5 1486 14987
mp 37 1486 14988
intro 14989
dne 14990
mp 1578 1486 14991
intro 14992
mp 197 14985 14993
intro 14994
dne 14995
mp 1578 1486 14996
intro 14997
gen 14998
mp 112 1486 14999
intro 15000
dne 15001
intro 15002
intro 15003
gen 15004
gen 15005
mp 216 14924 15006
intro 15007
= 8 173
imp 15009 89
all 15010
imp 15011 89
imp 899 15012
all 15013
imp 211 15014
all 15015
imp 102 89
imp 15017 14284
all 15018
ind 211
mp 102 1486 5156
intro 15021
dne 15022
intro 15023
gen 15024
mp 15019 15020 15025
= 25 361
imp 15027 89
all 15028
imp 15029 89
spec 180 1 1486
spec 179 17 15031
imp 14341 426
spec 15033 1 1486
= 624 6
imp 15035 89
all 15036
imp 15037 89
imp 697 15038
spec 180 17 1486
spec 15039 1 15040
mp 126 15041 1486
subst 1592 198 5 13187 15042
mp 1578 1486 15043
intro 15044
mp 350 15034 15045
mp 342 15032 15046
subst 14337 198 5 13187 15047
mp 15030 1486 15048
intro 15049
gen 15050
mp 201 14925 15051
intro 15052
dne 15053
mp 15012 1486 15054
intro 15055
spec 102 6 1486
subst 14267 0 1 3531 15057
mp 15012 1486 15058
intro 15059
mp 197 15056 15060
intro 15061
dne 15062
intro 15063
gen 15064
intro 15065
gen 15066
mp 15016 15026 15067
mp 212 15008 15068
intro 15069
= 198 0
imp 15071 89
= 6 198
imp 15073 89
all 15074
imp 15075 89
imp 15072 15076
imp 203 15077
all 15078
= 0 198
imp 15080 89
all 15081
imp 15082 89
imp 1439 15083
ind 203
dne 2406
intro 15086
mp 15084 15085 15087
= 198 198
spec 15074 1 1486
refl 198
law 15091
mp 15089 15090 15092
intro 15093
intro 15094
intro 15095
gen 15096
mp 15079 15088 15097
mp 204 15070 15098
intro 15099
mp 191 1598 1486
spec 115 1 1486
spec 114 5 15102
subst 1470 5 1 1486 4392
mp 1487 15103 15104
mp 209 15101 15105
mp 1573 1574 15106
intro 15107
intro 15108
gen 15109
gen 15110
mp 195 15100 15111
intro 15112
nz 1
law 15114
+ 5 198
= 15116 3059
+ 1 6
= 15118 12470
= 6 0
imp 15119 15120
+ 1 173
= 15122 13
= 173 5
imp 15123 15124
all 15125
spec 46 198 1486
spec 15126 0 15127
spec 15121 5 15128
+ 17 6
= 15130 1
= 1 3061
refl 3059
law 15133
subst 15132 3059 5 3065 15134
subst 12441 5 3059 15135 1486
+ 17 3049
= 15137 1
+ 17 294
= 15139 12450
spec 10195 51 10196
spec 15140 1 15141
subst 15138 11373 12438 12448 15142
= 15130 25
refl 15116
law 15145
subst 15144 198 294 12484 15146
subst 15131 11372 12438 15143 15147
subst 15131 12438 7 12460 15148
subst 15131 7 3059 15136 15149
mp 15117 15129 15150
mp 15071 15115 15151
mp 89 1486 15152
intro 15153
gen 15154
mp 184 1486 15155
intro 15156
dne 15157
intro 15158
gen 15159
mp 187 15113 15160
intro 15161
spec 14617 1 1486
+ 361 5
= 15164 198
= 1 140
refl 25
law 15167
subst 15166 25 5 1486 15168
subst 1470 5 25 15169 4392
= 15164 1
+ 51 42
s 25
s 140
= 1 15174
= 15174 1
+ 42 51
+ 5 117
+ 15178 51
= 15179 1
+ 1 4474
spec 11374 17 11376
+ 1 3056
+ 5 4506
= 15184 8
refl 15183
law 15186
subst 15185 3056 4474 4505 15187
+ 15178 1
= 15189 10193
spec 22 17 9904
spec 15190 51 15191
subst 15180 15183 15181 15188 15192
subst 15180 15181 15172 15182 15193
s 42
= 1 15179
+ 42 0
s 15197
+ 15178 0
s 15199
= 15200 198
add0 42
law 15202
refl 15198
law 15204
subst 15201 15197 42 15203 15205
addS 42 0
law 15207
subst 15180 15198 15195 15206 15208
refl 15177
law 15210
subst 15196 15177 15195 15209 15211
= 15174 198
spec 4503 1 4504
refl 15173
law 15215
subst 15213 25 42 15214 15216
subst 15176 15195 15177 15212 15217
subst 15176 15177 15172 15194 15218
subst 15175 15173 15172 15219 15216
+ 4476 5
= 15221 1
+ 51 140
= 15223 294
refl 12450
law 15225
subst 15224 25 42 15214 15226
= 14960 4533
spec 11900 17 11901
spec 15228 1 15229
subst 15222 12450 15172 15227 15230
= 15164 13
refl 174
law 15233
subst 15232 173 4474 4520 15234
subst 15171 12449 15172 15231 15235
subst 15171 15172 15173 15220 15236
subst 15165 25 5 15170 15237
mp 175 15163 15238
intro 15239
mp 14619 1486 15240
intro 15241
gen 15242
mp 112 1486 15243
intro 15244
dne 15245
intro 15246
gen 15247
gen 15248
mp 181 15162 15249
intro 15250
spec 135 1 1486
+ 118 5
= 15253 18
= 4555 118
= 4554 117
imp 15255 15256
= 7394 8
= 7393 5
imp 15258 15259
all 15260
spec 40 118 1486
spec 15261 17 15262
spec 15257 5 15263
+ 4554 17
= 15265 1
+ 1 15178
+ 138 5
= 1 15268
= 15268 1
+ 4469 5
= 15271 1
+ 5 4502
spec 32 117 10211
+ 17 4554
= 15275 25
refl 10193
law 15277
subst 15276 118 4502 14944 15278
+ 4469 1
+ 17 133
= 15280 15281
spec 9861 117 9862
spec 15282 1 15283
subst 15272 10193 15273 15279 15284
subst 15272 15273 15267 15274 15285
= 15268 13
spec 6106 5 6107
refl 164
law 15289
subst 15287 140 15178 15288 15290
subst 15270 15189 15267 15286 15291
subst 15269 164 15267 15292 15290
+ 4502 5
+ 5 132
+ 15295 17
= 15296 1
+ 1 140
+ 5 138
= 15299 8
refl 15298
law 15301
subst 15300 140 15178 15288 15302
+ 15295 1
= 15304 4536
spec 22 117 9904
spec 15305 5 15306
subst 15297 15298 15267 15303 15307
= 15265 42
refl 15253
law 15310
subst 15309 118 4502 14944 15311
subst 15266 15294 15267 15308 15312
subst 15266 15267 164 15293 15313
subst 15266 164 18 1486 15314
mp 15254 15264 15315
mp 119 15252 15316
intro 15317
mp 137 1486 15318
intro 15319
gen 15320
mp 167 1486 15321
intro 15322
dne 15323
intro 15324
gen 15325
gen 15326
gen 15327
mp 172 15251 15328
intro 15329
= 6015 151
imp 15331 89
all 15332
imp 15333 89
= 6027 1134
imp 15335 89
all 15336
imp 15337 89
+ 5924 1384
+ 1134 15339
= 15340 151
spec 15336 15339 1486
+ 5929 64
+ 4317 15343
= 15344 1041
= 1 9749
refl 537
law 15347
subst 15346 537 132 1486 15348
subst 1885 132 537 15349 8701
* 9749 5
+ 5929 15351
+ 4317 15352
* 9749 1
= 15353 15354
= 1 4554
refl 118
law 15357
subst 15356 118 17 1486 15358
subst 1347 17 118 15359 5017
= 15353 1
+ 5924 859
+ 3198 15362
+ 64 15363
* 537 118
* 9749 4554
= 1 15366
= 15366 1
+ 5 257
* 15369 4502
+ 17 574
* 15371 15295
= 15372 1
+ 64 5924
+ 3198 859
+ 15374 15375
+ 2834 5929
+ 920 6288
+ 15377 15378
= 15379 1
+ 5924 15375
+ 64 15381
+ 5929 15378
+ 2834 15383
= 15384 10600
+ 5929 9831
+ 920 5930
= 15386 15387
spec 12886 3198 12887
spec 15388 859 15389
refl 15382
law 15391
subst 15385 15381 15363 15390 15392
+ 15377 1
+ 2834 5930
= 15394 15395
spec 10710 5924 10711
spec 15396 15375 15397
subst 15380 15382 15364 15393 15398
* 5 4502
* 257 4502
+ 15400 15401
* 17 15295
* 574 15295
+ 15403 15404
= 15405 1
+ 15374 15401
+ 15377 15404
= 15408 15394
= 15404 1
+ 1317 1134
+ 3131 4317
= 15412 1
+ 3198 1134
+ 920 4317
= 15415 9831
spec 10421 117 10422
refl 15414
law 15418
subst 15416 1134 859 15417 15419
+ 1 4317
= 15412 15421
refl 15411
law 15423
subst 15422 1317 3198 10423 15424
subst 15413 15414 15375 15420 15425
* 574 8
+ 3131 1941
= 15427 15428
* 581 8
+ 3139 2020
= 15430 15431
all 15432
spec 74 257 1486
spec 15433 1 15434
spec 15429 117 15435
subst 15410 15411 15375 15426 15436
refl 15407
law 15438
subst 15409 15401 15375 15437 15439
+ 1 15404
= 15405 15441
= 15403 1
+ 59 5924
+ 69 5929
= 15445 5931
refl 15444
law 15447
subst 15446 59 64 11945 15448
spec 9972 1 9973
spec 72 117 15450
subst 15443 15444 15374 15449 15451
refl 15402
law 15453
subst 15442 15400 15374 15452 15454
subst 15406 15407 15376 15440 15455
* 15371 1
+ 70 1941
= 15457 15458
* 140 1
+ 316 59
= 15460 15461
all 15462
spec 80 5 1486
spec 15463 257 15464
spec 15459 4502 15465
subst 15373 15402 15376 15456 15466
subst 15373 15376 15364 15399 15467
* 15369 118
* 15371 4554
= 15470 15457
refl 15469
law 15472
subst 15471 118 4502 14944 15473
* 1 4554
= 15366 15475
spec 10064 5 10065
refl 15365
law 15478
subst 15476 537 15369 15477 15479
subst 15368 15469 15370 15474 15480
subst 15368 15370 15364 15468 15481
subst 15367 15365 15364 15482 15479
+ 3198 5924
+ 64 15484
+ 859 15485
+ 920 5929
+ 2834 15487
+ 6288 15488
= 15489 1
+ 859 15484
+ 64 15491
+ 6288 15487
+ 2834 15493
= 15494 10600
= 15493 1
+ 859 5924
+ 3198 15497
+ 6288 5929
+ 920 15499
= 15500 9831
+ 6288 1
+ 1 6288
= 15502 15503
spec 15 859 1486
spec 15504 5924 15505
refl 15498
law 15507
subst 15501 15497 15362 15506 15508
+ 6288 9831
+ 920 15502
= 15510 15511
+ 6315 8
+ 6315 1
+ 5 15514
= 15513 15515
all 15516
spec 34 859 1486
spec 15517 3198 15518
spec 15512 5924 15519
subst 15496 15498 15363 15509 15520
refl 15492
law 15522
subst 15495 15491 15363 15521 15523
+ 6288 10600
+ 2834 15502
= 15525 15526
spec 15517 64 15518
spec 15527 15484 15528
subst 15490 15492 15364 15524 15529
* 537 1
+ 5924 15531
+ 859 15532
+ 6288 15352
= 15534 15502
= 15352 1
+ 64 3198
+ 5924 15537
+ 2834 920
+ 5929 15539
= 15540 1
+ 5924 3198
+ 64 15542
+ 5929 920
+ 2834 15544
= 15545 10600
spec 5932 3198 5933
refl 15543
law 15548
subst 15546 15542 15484 15547 15549
+ 5929 10600
= 15551 15395
spec 12886 64 12887
spec 15552 3198 15553
subst 15541 15543 15485 15550 15554
= 15352 5930
= 15351 1
* 15369 1
* 15371 5
= 15559 1
+ 59 1317
+ 69 3131
= 15562 1
+ 64 1317
+ 2834 3131
= 15565 10600
refl 15564
law 15567
subst 15566 1317 3198 10423 15568
= 15562 10427
refl 15561
law 15571
subst 15570 59 64 11945 15572
subst 15563 15564 15537 15569 15573
spec 15459 1 15465
subst 15560 15561 15537 15574 15575
= 15351 64
refl 15531
law 15578
subst 15577 537 15369 15477 15579
subst 15557 15558 15537 15576 15580
refl 15532
law 15582
subst 15556 15531 15537 15581 15583
subst 15536 15538 15485 15555 15584
refl 15533
law 15586
subst 15535 15532 15485 15585 15587
+ 1 15352
= 15353 15589
+ 1134 15532
refl 15591
law 15592
subst 15590 1134 859 15417 15593
subst 15361 15533 15486 15588 15594
subst 15361 15486 15364 15530 15595
subst 15361 15364 15365 15483 15596
subst 15355 118 17 15360 15597
subst 15345 537 132 15350 15598
mp 15341 15342 15599
intro 15600
mp 15338 1486 15601
intro 15602
gen 15603
mp 121 1486 15604
intro 15605
dne 15606
mp 15334 1486 15607
intro 15608
gen 15609
mp 136 1486 15610
intro 15611
dne 15612
intro 15613
intro 15614
gen 15615
gen 15616
gen 15617
gen 15618
mp 163 15330 15619
intro 15620
+ 4466 1
= 15622 138
imp 15623 89
all 15624
imp 15625 89
+ 1137 1
= 15627 4466
imp 15628 89
all 15629
imp 15630 89
+ 4466 8
= 15632 138
spec 15629 8 1486
+ 1137 18
= 15635 4502
+ 9749 1
= 15635 15637
= 15635 1
+ 5 4527
+ 1 15640
+ 537 118
+ 9749 4554
= 1 15643
= 15643 1
+ 15369 4502
+ 15371 15295
= 15647 1
+ 1 4527
+ 5 15649
spec 32 4527 10211
+ 257 4502
+ 5 15652
+ 574 15295
+ 17 15654
= 15655 25
= 15654 1
+ 1 4466
+ 5 1137
= 15659 8
spec 10064 117 10065
refl 15658
law 15662
subst 15660 4466 4527 15661 15663
+ 581 8
+ 5 1915
= 15665 15666
all 15667
spec 34 257 1486
spec 15668 1 15669
spec 4494 117 15670
subst 15657 15658 15649 15664 15671
refl 15653
law 15673
subst 15656 15652 15649 15672 15674
+ 15371 1
+ 17 1902
= 15676 15677
spec 9861 257 9862
spec 15678 4502 15679
subst 15648 15653 15650 15675 15680
subst 15648 15650 15641 15651 15681
+ 15369 118
+ 15371 4554
= 15684 15676
refl 15683
law 15686
subst 15685 118 4502 14944 15687
+ 1 4554
= 15643 15689
refl 15642
law 15691
subst 15690 537 15369 15477 15692
subst 15645 15683 15646 15688 15693
subst 15645 15646 15641 15682 15694
subst 15644 15642 15641 15695 15692
+ 4527 13
+ 132 574
+ 15698 9913
= 15699 1
+ 1 15369
+ 117 15701
+ 5 15371
+ 132 15703
= 15704 1
+ 117 15369
+ 1 15706
+ 132 15371
+ 5 15708
= 15709 8
+ 132 25
= 15711 15281
spec 10351 5 10352
spec 15712 257 15713
refl 15707
law 15715
subst 15710 15706 15640 15714 15716
spec 4537 15369 10359
subst 15705 15707 15641 15717 15718
+ 257 13
+ 117 15720
+ 574 9913
+ 132 15722
= 15723 133
= 15722 1
+ 1 537
+ 5 9749
= 15727 8
refl 15726
law 15729
subst 15728 537 15369 15477 15730
spec 4494 5 15670
subst 15725 15726 15701 15731 15732
refl 15721
law 15734
subst 15724 15720 15701 15733 15735
+ 15698 1
+ 132 1902
= 15737 15738
+ 537 1
= 15740 10348
all 15741
spec 23 117 1486
spec 15742 257 15743
spec 15739 13 15744
subst 15700 15721 15702 15736 15745
subst 15700 15702 15641 15719 15746
+ 4527 8
+ 15698 18
= 15749 15737
refl 15748
law 15751
subst 15750 8 13 10153 15752
+ 1 18
= 15635 15754
refl 15632
law 15756
subst 15755 4466 4527 15661 15757
subst 15639 15748 15697 15753 15758
subst 15639 15697 15641 15747 15759
subst 15639 15641 15642 15696 15760
subst 15638 118 17 15360 15761
subst 15636 537 132 15350 15762
mp 15633 15634 15763
intro 15764
mp 15631 1486 15765
intro 15766
gen 15767
mp 121 1486 15768
intro 15769
dne 15770
mp 15626 1486 15771
intro 15772
gen 15773
mp 136 1486 15774
intro 15775
dne 15776
intro 15777
intro 15778
gen 15779
gen 15780
gen 15781
gen 15782
mp 150 15621 15783
intro 15784
= 4535 17
spec 14533 8 1486
+ 257 18
= 15788 1
= 15788 13
= 1 7393
subst 15791 4554 117 1486 7519
refl 117
law 15793
subst 2238 117 4554 15792 15794
+ 1 15295
+ 7393 5
= 1 15797
= 15797 1
+ 7694 5
= 15800 1
+ 5 6105
spec 32 132 10211
+ 17 537
= 15804 25
spec 4483 1 4484
refl 4536
law 15807
subst 15805 133 6105 15806 15808
+ 7694 1
+ 17 1255
= 15810 15811
spec 9861 132 9862
spec 15812 1 15813
subst 15801 4536 15802 15809 15814
subst 15801 15802 15796 15803 15815
= 15797 13
spec 4483 5 4484
refl 4555
law 15819
subst 15817 4554 15295 15818 15820
subst 15799 15304 15796 15816 15821
subst 15798 4555 15796 15822 15820
+ 132 13
+ 257 9913
= 15825 1
+ 5 7393
= 15827 8
refl 15689
law 15829
subst 15828 4554 15295 15818 15830
spec 4495 1 4496
spec 10350 5 15832
subst 15826 15689 15796 15831 15833
= 15788 1255
refl 4535
law 15836
subst 15835 8 13 10153 15837
subst 15789 15824 15796 15834 15838
subst 15789 15796 4555 15823 15839
subst 15790 4554 117 15795 15840
subst 15789 118 17 15360 15841
mp 15786 15787 15842
intro 15843
mp 14535 1486 15844
intro 15845
gen 15846
mp 121 1486 15847
intro 15848
dne 15849
mp 9420 1486 15850
intro 15851
gen 15852
mp 121 1486 15853
intro 15854
dne 15855
intro 15856
intro 15857
gen 15858
gen 15859
gen 15860
mp 131 15785 15861
intro 15862
= 3059 1
spec 111 0 1486
= 3061 1
subst 15866 5 1 1486 3065
mp 15864 15865 15867
intro 15868
intro 15869
gen 15870
gen 15871
mp 116 15863 15872
intro 15873
= 5935 198
spec 105 51 1486
= 1 6
subst 15877 198 294 12484 15092
subst 12469 294 198 15878 12467
mp 15875 15876 15879
intro 15880
gen 15881
mp 108 15874 15882
intro 15883
spec 100 1 1486
spec 3 1 1486
mp 3 15885 15886
intro 15887
gen 15888
mp 103 15884 15889
intro 15890
= 12470 1
spec 95 0 1486
mp 15892 15893 12474
intro 15894
gen 15895
mp 98 15891 15896
intro 15897
spec 90 1 1486
mp 56 15899 10491
intro 15900
gen 15901
mp 93 15898 15902
intro 15903
* 69 198
* 5 198
* 17 15906
= 15905 15907
imp 84 15908
all 15909
* 59 0
* 1 0
* 5 15912
= 15911 15913
ind 84
* 69 0
= 15916 1
* 5 0
= 5171 70
= 1 15918
mul0 1
law 15921
refl 15912
law 15923
subst 15920 15912 0 15922 15924
refl 15918
law 15926
subst 15919 0 15912 15925 15927
= 1 5171
mul0 5
law 15930
subst 15929 15918 0 15931 15927
subst 3520 15918 15913 15928 15932
mul0 59
law 15934
subst 15917 0 15913 15933 15935
mp 15914 15915 15936
* 411 6
= 15938 1
+ 82 69
* 411 5
+ 15941 411
= 15942 1
+ 83 69
+ 13109 411
= 15945 1
+ 59 5
* 17 15947
+ 69 17
* 117 15949
= 15950 316
* 17 6
= 1 15952
mulS 5 1
law 15954
refl 15906
law 15956
subst 15953 15906 15947 15955 15957
refl 15948
law 15959
subst 15951 15947 15906 15958 15960
= 1 15950
+ 69 1
* 117 15963
+ 13109 316
= 15964 15965
spec 10776 59 10777
spec 15966 5 15967
subst 15962 15948 15944 15968 15960
subst 15946 15948 15907 15961 15969
= 15942 12247
refl 15940
law 15972
subst 15971 82 83 1486 15973
subst 15943 15944 15907 15970 15974
mulS 69 1
law 15976
subst 15939 15940 15907 15975 15977
intro 15978
gen 15979
mp 15910 15937 15980
gen 15981
gen 15982
mp 87 15904 15983
intro 15984
+ 117 17
* 15986 5
= 15987 1
* 1 18
* 5 15986
= 15990 1
+ 1308 64
+ 5924 2834
= 15993 1
+ 70 64
+ 153 2834
= 15996 5112
spec 66 1 1486
spec 65 5 15998
refl 15995
law 16000
subst 15997 64 59 15999 16001
+ 1 2834
= 15993 16003
spec 65 17 15998
refl 15992
law 16006
subst 16004 1308 70 16005 16007
subst 15994 15995 77 16002 16008
* 5 118
+ 5924 59
= 16010 16011
spec 73 17 10008
spec 16012 5 16013
subst 15991 15992 77 16009 16014
* 15986 1
* 1 15986
= 16016 16017
spec 66 18 1486
spec 16018 1 16019
subst 15988 15989 77 16015 16020
gen 16021
gen 16022
gen 16023
mp 81 15985 16024
intro 16025
* 17 15116
* 17 198
+ 69 16028
= 16027 16029
imp 72 16030
all 16031
* 5 12470
+ 59 15918
= 16033 16034
ind 72
* 17 3059
= 16037 1
= 69 1
+ 59 0
+ 69 0
= 16041 15963
refl 16040
law 16043
subst 16042 0 15918 15932 16044
= 1 16041
add0 59
law 16047
subst 16046 16040 59 16048 16044
subst 16039 16040 16034 16045 16049
= 16037 70
refl 16033
law 16052
subst 16051 12470 1 12474 16053
subst 16038 59 16034 16050 16054
mp 16035 16036 16055
* 117 15130
= 16057 1
* 17 9
s 18
* 117 16060
= 16061 1
+ 68 17
* 117 18
+ 16064 117
= 16065 1
+ 71 17
+ 411 153
+ 16068 117
= 16069 1
+ 70 17
+ 69 16071
+ 153 117
+ 411 16073
+ 411 1
= 16074 16075
* 117 6
= 1 16077
mulS 17 1
law 16079
refl 16028
law 16081
subst 16078 16028 16071 16080 16082
refl 16072
law 16084
subst 16076 16071 16028 16083 16085
+ 16068 1
+ 411 5112
= 16087 16088
+ 4097 5
+ 16090 1
+ 4097 8
= 16091 16092
all 16093
spec 23 69 1486
spec 16094 70 16095
spec 16089 17 16096
subst 16070 16072 16029 16086 16097
= 16065 4502
refl 16063
law 16100
subst 16099 68 71 1486 16101
subst 16066 16067 16029 16098 16102
mulS 17 8
law 16104
subst 16062 16063 16029 16103 16105
= 16057 316
addS 5 1
law 16108
refl 16027
law 16110
subst 16107 15116 9 16109 16111
subst 16058 16059 16029 16106 16112
intro 16113
gen 16114
mp 16032 16056 16115
gen 16116
gen 16117
mp 75 16026 16118
intro 16119
= 15906 13969
imp 65 16121
all 16122
= 15912 48
ind 65
= 15918 1
* 0 5
= 1 16127
spec 49 1 1486
refl 48
law 16130
subst 16128 48 0 16129 16131
subst 16126 0 48 16132 15922
mp 16124 16125 16133
= 15952 1
= 15949 1
+ 64 5
* 6 17
= 1 16138
spec 62 1 1486
spec 61 5 16140
refl 13969
law 16142
subst 16139 13969 16137 16141 16143
= 15949 42
refl 15947
law 16146
subst 16145 59 64 1486 16147
subst 16136 16137 13969 16144 16148
subst 16135 15947 13969 16149 15955
intro 16150
gen 16151
mp 16123 16134 16152
gen 16153
mp 67 16120 16154
intro 16155
* 6 198
+ 15906 198
= 16157 16158
imp 61 16159
all 16160
+ 15912 0
= 14093 16162
ind 61
= 14097 1
+ 15918 0
= 1 16166
add0 15912
law 16168
refl 16162
law 16170
subst 16167 16162 15912 16169 16171
subst 3520 15912 16162 16172 15925
subst 16165 0 16162 16173 14101
mp 16163 16164 16174
* 173 6
= 16176 1
+ 12692 173
= 16178 1
+ 60 6
+ 69 5
+ 16181 173
= 16182 1
+ 60 5
s 16184
+ 16181 17
s 16186
= 16187 1
+ 15947 1
s 16189
+ 15949 5
s 16191
= 16192 1
+ 15947 198
+ 15949 6
= 16195 15118
refl 16194
law 16197
subst 16196 15947 15906 15958 16198
= 1 16195
addS 15947 1
law 16201
subst 16200 16194 16190 16202 16198
subst 16193 16194 16158 16199 16203
= 16187 198
+ 16181 1
+ 15963 5
= 16206 16207
+ 507 1
+ 16075 5
= 16209 16210
all 16211
spec 29 59 1486
spec 16212 1 16213
spec 16208 5 16214
refl 16185
law 16216
subst 16205 16184 16189 16215 16217
subst 16188 16190 16158 16204 16218
addS 60 5
law 16220
subst 16183 16185 16158 16219 16221
= 16178 15122
subst 16223 58 60 1486 14221
subst 16179 16180 16158 16222 16224
mulS 6 1
law 16226
subst 16177 14219 16158 16225 16227
intro 16228
gen 16229
mp 16161 16175 16230
gen 16231
mp 63 16156 16232
intro 16233
* 51 198
= 16235 198
imp 56 16236
all 16237
* 51 0
= 16239 0
ind 56
mul0 51
law 16242
mp 16240 16241 16243
* 51 6
= 16245 1
+ 55 51
+ 223 51
= 16248 1
+ 55 0
s 16250
+ 223 0
s 16252
= 16253 1
s 55
= 224 198
refl 16255
law 16257
subst 16256 55 1 1486 16258
= 16253 198
add0 55
law 16261
refl 16251
law 16263
subst 16260 16250 55 16262 16264
subst 16254 16255 198 16259 16265
addS 55 0
law 16267
subst 16249 16251 198 16266 16268
mulS 51 1
law 16270
subst 16246 16247 198 16269 16271
intro 16272
gen 16273
mp 16238 16244 16274
mp 57 16234 16275
intro 16276
= 9955 1
+ 15912 1
+ 15918 5
= 16280 1
= 16280 13
refl 16279
law 16283
subst 16282 15912 0 15922 16284
subst 16281 2 1 15886 16285
mulS 1 0
law 16287
subst 16278 16279 1 16286 16288
gen 16289
mp 54 16277 16290
intro 16291
* 0 198
= 16293 0
imp 49 16294
all 16295
* 0 0
= 16297 0
ind 49
mul0 0
law 16300
mp 16298 16299 16301
* 0 6
= 16303 1
+ 48 0
+ 16127 0
= 16306 1
add0 48
law 16308
subst 16307 48 0 1486 16309
mulS 0 1
law 16311
subst 16304 16305 0 16310 16312
intro 16313
gen 16314
mp 16296 16302 16315
mp 50 16292 16316
intro 16317
= 118 25
imp 16319 5006
= 133 8
= 132 5
imp 16321 16322
all 16323
spec 40 17 1486
spec 16324 5 16325
spec 16320 1 16326
= 140 1
= 15178 1
spec 14 5 12466
subst 16329 13 8 16330 1486
subst 16328 42 8 16331 15214
mp 36 16327 16332
intro 16333
gen 16334
gen 16335
gen 16336
mp 47 16318 16337
intro 16338
+ 17 198
= 16340 15116
imp 16341 37
imp 38 16342
all 16343
= 3059 12470
imp 16345 109
ind 38
subst 15866 12470 1 12474 1486
subst 4871 3059 1 16348 15135
intro 16349
mp 16346 16347 16350
= 15173 9
inj 25 8
law 16353
+ 117 6
= 16355 1
subst 16356 15116 9 16109 1486
= 1 16355
addS 17 1
law 16359
refl 16340
law 16361
subst 16358 16340 15173 16360 16362
subst 15176 16340 9 16357 16363
mp 16352 16354 16364
mp 36 1486 16365
intro 16366
intro 16367
gen 16368
mp 16344 16351 16369
gen 16370
gen 16371
mp 41 16339 16372
intro 16373
+ 117 18
= 16375 1
+ 15986 5
= 16377 1
+ 9913 1
+ 17 117
+ 16380 1
= 16381 10627
spec 9861 17 9862
spec 16382 1 16383
= 16377 13
spec 4503 5 4504
refl 19
law 16387
subst 16385 18 9913 16386 16388
subst 16378 16379 31 16384 16389
= 1 16377
+ 15986 1
= 16392 10626
spec 4557 5 4558
spec 16393 1 16394
subst 16391 19 20 16395 16388
subst 16376 19 31 16390 16396
gen 16397
gen 16398
gen 16399
mp 35 16374 16400
intro 16401
+ 17 13
+ 140 17
= 1 16404
spec 4557 1 4558
spec 9860 5 16406
refl 26
law 16408
subst 16405 26 16403 16407 16409
= 16375 118
refl 20
law 16412
subst 16411 8 13 10153 16413
subst 16376 16403 26 16410 16414
subst 16378 20 26 16415 16395
gen 16416
gen 16417
gen 16418
mp 30 16402 16419
intro 16420
+ 18 198
+ 17 15116
= 16422 16423
imp 21 16424
all 16425
+ 8 0
+ 5 12470
= 16427 16428
ind 21
+ 18 0
= 16431 1
= 18 25
= 1 3059
refl 12470
law 16435
subst 16434 12470 1 12474 16436
refl 8
law 16438
subst 16433 1 12470 16437 16439
add0 8
law 16441
subst 16432 8 16428 16440 16442
mp 16429 16430 16443
+ 15986 6
= 16445 1
s 19
s 16377
= 16448 1
s 20
s 16375
= 16451 1
+ 17 9
+ 117 16060
= 16454 118
= 1 15130
subst 16456 15116 9 16109 15146
refl 16453
law 16458
subst 16455 9 15116 16457 16459
= 1 16454
addS 17 8
law 16462
subst 16461 16453 16450 16463 16459
subst 16452 16453 16423 16460 16464
= 16448 198
refl 16447
law 16467
subst 16466 19 20 1486 16468
subst 16449 16450 16423 16465 16469
addS 18 1
law 16471
subst 16446 16447 16423 16470 16472
intro 16473
gen 16474
mp 16426 16444 16475
gen 16476
gen 16477
mp 24 16421 16478
intro 16479
= 15116 12433
imp 14 16481
all 16482
= 12470 2
ind 14
+ 0 5
= 1 16486
refl 2
law 16488
subst 16487 2 1 15886 16489
subst 15864 1 2 16490 12474
mp 16484 16485 16491
= 16060 1
s 13
= 1 12436
spec 11 1 1486
spec 10 5 16496
subst 16495 12433 16494 16497 12486
= 16060 198
refl 9
law 16500
subst 16499 8 13 1486 16501
subst 16493 16494 12433 16498 16502
subst 15131 9 12433 16503 16109
intro 16504
gen 16505
mp 16483 16492 16506
gen 16507
mp 16 16480 16508
intro 16509
+ 6 198
s 15116
= 16511 16512
imp 10 16513
all 16514
+ 198 0
= 16516 12471
ind 10
+ 6 0
= 16519 1
subst 15073 1 12470 16437 15092
add0 198
law 16522
subst 16520 198 12471 16521 16523
mp 16517 16518 16524
+ 173 6
= 16526 1
s 7
s 12439
= 16529 1
s 9
s 16060
= 16532 198
refl 16531
law 16534
subst 16533 9 15116 16457 16535
= 16529 198
refl 16528
law 16538
subst 16537 7 9 1486 16539
subst 16530 16531 16512 16536 16540
addS 6 1
law 16542
subst 16527 16528 16512 16541 16543
intro 16544
gen 16545
mp 16515 16525 16546
gen 16547
mp 12 16510 16548
intro 16549
+ 0 198
= 16551 198
imp 3 16552
all 16553
+ 0 0
= 16555 0
ind 3
add0 0
law 16558
mp 16556 16557 16559
+ 0 6
= 16561 1
s 2
s 16486
= 16564 198
refl 16563
law 16566
subst 16565 2 1 1486 16567
addS 0 1
law 16569
subst 16562 16563 198 16568 16570
intro 16571
gen 16572
mp 16554 16560 16573
mp 4 16550 16574"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 + n4) = n3) → False)) → False))) → (∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n0) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n0 + n4) = n3)))) → (∀ n3 : Nat, (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((n0 = 0) → False) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → False) → (n3 = 0))) → (∃ n4 : Nat, ((n3 + n4) = n2)))))))) :=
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
