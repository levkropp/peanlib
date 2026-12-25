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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
v n1
z
= 17 18
imp 16 19
+ 4 2
= 21 10
imp 22 6
all 23
imp 24 6
v n6
+ 26 4
v n7
= 27 28
s 18
s 30
+ 31 2
* 30 17
s 33
= 32 34
imp 35 6
all 36
imp 37 6
* 2 34
+ 39 30
= 0 40
imp 41 6
all 42
imp 43 6
imp 44 6
imp 38 45
imp 46 6
v n12
= 3 48
imp 49 6
all 50
imp 51 6
s 17
+ 53 2
* 1 4
s 55
= 54 56
imp 57 6
all 58
imp 59 6
* 2 56
+ 61 17
= 10 62
imp 63 6
all 64
imp 65 6
imp 66 6
imp 60 67
imp 68 6
* 1 17
s 70
+ 71 2
s 1
* 73 4
s 74
= 72 75
imp 76 6
all 77
imp 78 6
* 2 75
+ 80 70
= 10 81
imp 82 6
all 83
imp 84 6
imp 85 6
imp 79 86
imp 87 6
imp 69 88
imp 52 89
all 90
all 91
v n5
s 93
+ 94 2
v n10
s 96
* 97 17
s 98
= 95 99
imp 100 6
all 101
imp 102 6
* 2 99
+ 104 93
= 0 105
imp 106 6
all 107
imp 108 6
imp 109 6
imp 103 110
imp 111 6
imp 112 6
imp 92 113
imp 114 6
imp 115 6
imp 47 116
imp 117 6
imp 118 6
all 119
imp 120 6
imp 121 6
all 122
imp 123 6
v n11
= 3 125
imp 126 6
all 127
imp 128 6
imp 129 89
all 130
all 131
v n9
s 133
* 134 17
s 135
= 12 136
imp 137 6
all 138
imp 139 6
* 2 136
+ 141 10
= 0 142
imp 143 6
all 144
imp 145 6
imp 146 6
imp 140 147
imp 148 6
imp 149 6
imp 132 150
imp 151 6
imp 152 6
imp 47 153
imp 154 6
imp 155 6
all 156
imp 157 6
imp 158 6
all 159
imp 160 6
v n8
= 3 162
imp 163 6
all 164
imp 165 6
imp 166 89
all 167
all 168
s 4
+ 170 2
s 26
* 172 17
s 173
= 171 174
imp 175 6
all 176
imp 177 6
* 2 174
+ 179 4
= 0 180
imp 181 6
all 182
imp 183 6
imp 184 6
imp 178 185
imp 186 6
imp 187 6
imp 169 188
imp 189 6
imp 190 6
imp 47 191
imp 192 6
imp 193 6
all 194
imp 195 6
imp 196 6
all 197
imp 198 6
* 17 2
* 200 93
= 201 0
imp 202 6
imp 199 203
imp 204 6
imp 205 6
imp 161 206
imp 207 6
imp 208 6
imp 124 209
imp 210 6
imp 211 6
imp 29 212
imp 213 6
imp 214 6
all 215
imp 216 6
imp 217 6
all 218
imp 219 6
imp 220 6
all 221
imp 222 6
imp 223 6
all 224
imp 225 6
imp 25 226
imp 227 6
imp 20 228
imp 229 6
= 32 93
imp 231 6
all 232
imp 233 6
= 200 26
imp 235 6
all 236
imp 237 6
= 2 30
imp 239 6
= 2 93
imp 240 241
imp 238 242
all 243
imp 244 6
imp 234 245
imp 246 6
+ 26 2
= 248 30
imp 249 6
all 250
imp 251 6
imp 252 19
= 0 18
imp 254 19
= 3 28
imp 256 6
all 257
imp 258 6
* 17 125
s 260
+ 261 2
= 262 75
imp 263 6
all 264
imp 265 6
+ 80 260
= 10 267
imp 268 6
all 269
imp 270 6
imp 271 6
imp 266 272
imp 273 6
imp 69 274
imp 259 275
all 276
all 277
* 94 17
s 279
= 171 280
imp 281 6
all 282
imp 283 6
* 2 280
+ 285 4
= 0 286
imp 287 6
all 288
imp 289 6
imp 290 6
imp 284 291
imp 292 6
imp 293 6
imp 278 294
imp 295 6
imp 296 6
imp 47 297
imp 298 6
imp 299 6
all 300
imp 301 6
imp 302 6
all 303
imp 304 6
* 2 17
= 306 4
imp 307 6
imp 305 308
imp 309 6
imp 310 6
all 311
imp 312 6
= 32 26
imp 314 6
all 315
imp 316 6
imp 254 6
* 26 2
= 319 17
imp 320 6
all 321
imp 322 6
imp 323 6
imp 318 324
imp 317 325
imp 326 6
imp 313 327
imp 328 6
imp 329 6
imp 255 330
imp 331 6
imp 332 6
imp 253 333
imp 334 6
imp 335 6
all 336
imp 337 6
imp 247 338
imp 247 6
= 2 18
imp 340 341
imp 342 6
imp 339 343
imp 344 6
imp 345 341
imp 230 346
all 347
all 348
imp 9 349
all 350
all 351
all 352"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
imp 201 89
imp 253 219
all 254
all 255
s 51
+ 257 1
* 51 5
s 259
= 258 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 51
= 17 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
= 184 0
imp 274 89
all 275
imp 276 89
* 183 127
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 142 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 183 5
s 293
+ 294 1
s 183
* 296 127
s 297
= 295 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 293
= 142 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 292 311
imp 277 312
all 313
all 314
imp 273 89
imp 315 316
imp 317 89
imp 318 89
imp 273 319
imp 320 89
imp 321 89
all 322
imp 323 89
imp 324 89
all 325
imp 326 89
+ 51 1
= 328 6
imp 329 89
all 330
imp 331 89
all 332
= 328 17
imp 334 89
all 335
imp 336 89
= 328 5
imp 338 89
all 339
imp 340 89
= 328 69
imp 342 89
all 343
imp 344 89
imp 341 345
imp 337 346
all 347
all 348
* 127 1
= 350 17
imp 351 89
all 352
imp 353 89
= 350 69
imp 355 89
all 356
imp 357 89
imp 354 358
all 359
all 360
all 361
imp 188 123
all 363
all 364
= 25 69
imp 366 89
all 367
imp 368 89
imp 341 369
all 370
all 371
= 8 127
imp 373 89
all 374
imp 375 89
= 59 17
imp 377 89
all 378
imp 379 89
imp 376 380
imp 341 381
all 382
imp 136 89
imp 383 384
imp 385 89
imp 386 89
imp 341 387
imp 388 89
imp 389 89
all 390
imp 391 89
all 392
all 393
s 127
= 7 395
imp 396 89
all 397
imp 398 89
* 395 1
+ 400 5
= 401 17
imp 402 89
all 403
imp 404 89
imp 405 89
imp 399 406
imp 407 89
imp 408 89
all 409
imp 410 89
all 411
all 412
* 279 1
+ 414 5
= 415 142
imp 416 89
all 417
imp 418 89
imp 419 89
imp 283 420
imp 421 89
imp 422 292
all 423
all 424
all 425
all 426
imp 292 89
all 428
imp 429 89
all 430
all 431
all 432
imp 341 212
all 434
* 5 5
* 5 436
s 437
= 58 438
imp 439 89
all 440
imp 441 89
imp 341 442
all 443
* 127 17
* 445 59
* 163 70
= 446 447
all 448
all 449
all 450
all 451
= 328 142
imp 453 89
all 454
imp 455 89
= 8 142
imp 457 89
all 458
imp 459 89
v n5
= 59 461
imp 462 89
all 463
imp 464 89
imp 460 465
imp 341 466
all 467
= 25 127
imp 469 89
all 470
imp 471 89
* 183 461
s 473
* 474 5
* 395 461
s 476
* 477 1
s 478
= 475 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 249 486
imp 472 487
imp 468 488
imp 456 489
all 490
all 491
all 492
all 493
s 70
* 5 495
+ 496 1
* 17 497
s 498
s 69
* 500 495
= 499 501
all 502
all 503
all 504
= 59 127
imp 506 89
all 507
imp 508 89
imp 219 509
imp 341 510
all 511
= 7 127
imp 513 89
all 514
imp 515 89
* 6 142
s 517
* 518 1
* 395 142
s 520
* 521 17
s 522
= 519 523
imp 524 89
all 525
imp 526 89
imp 516 527
all 528
imp 529 89
all 530
imp 531 89
imp 512 532
imp 337 533
all 534
all 535
s 400
+ 445 5
* 537 538
+ 17 539
* 1 538
+ 541 17
* 542 395
+ 543 5
= 540 544
all 545
all 546
all 547
all 548
= 184 521
imp 550 89
all 551
imp 552 89
* 1 521
+ 554 17
= 461 555
imp 556 89
all 557
imp 558 89
imp 559 89
imp 553 560
imp 561 89
* 521 1
= 563 5
imp 564 89
all 565
imp 566 89
+ 461 5
= 568 555
imp 569 89
all 570
imp 571 89
imp 572 89
imp 553 573
imp 574 89
imp 567 575
imp 562 576
all 577
all 578
all 579
all 580
all 581
= 328 127
imp 583 89
all 584
imp 585 89
= 59 142
imp 587 89
all 588
imp 589 89
imp 376 590
imp 341 591
all 592
= 5 555
imp 594 89
all 595
imp 596 89
imp 597 89
imp 553 598
imp 599 89
= 184 461
imp 601 89
all 602
imp 603 89
v n6
* 183 605
s 606
= 7 607
imp 608 89
all 609
imp 610 89
v n7
* 1 607
+ 613 5
= 612 614
imp 615 89
all 616
imp 617 89
imp 618 89
imp 611 619
imp 620 89
= 127 614
imp 622 89
all 623
imp 624 89
imp 625 89
imp 611 626
imp 627 89
imp 621 628
imp 604 629
all 630
all 631
imp 632 89
imp 600 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 376 638
imp 593 639
imp 586 640
all 641
all 642
all 643
all 644
imp 292 460
all 646
all 647
all 648
all 649
s 142
+ 651 1
s 461
= 652 653
imp 654 89
all 655
imp 656 89
* 651 5
+ 658 127
= 659 461
* 651 1
+ 661 17
= 662 461
imp 663 219
imp 660 664
imp 657 665
all 666
all 667
all 668
all 669
all 670
all 671
= 184 395
imp 673 89
all 674
imp 675 89
+ 400 17
= 677 142
imp 678 89
all 679
imp 680 89
imp 681 89
imp 676 682
imp 683 89
= 401 142
imp 685 89
all 686
imp 687 89
imp 688 89
imp 399 689
imp 690 89
imp 691 119
imp 684 692
all 693
all 694
all 695
all 696
imp 292 422
all 698
all 699
all 700
all 701
= 7 521
imp 703 89
all 704
imp 705 89
+ 554 5
= 461 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 706 712
imp 713 89
imp 714 119
imp 562 715
all 716
all 717
all 718
all 719
all 720
= 143 5
imp 722 89
all 723
imp 724 89
* 183 142
s 726
= 7 727
imp 728 89
all 729
imp 730 89
* 1 727
+ 732 5
= 127 733
imp 734 89
all 735
imp 736 89
imp 737 89
imp 731 738
imp 739 89
imp 621 740
imp 604 741
all 742
all 743
imp 744 89
all 745
imp 746 89
imp 725 747
imp 383 748
imp 341 749
all 750
all 751
all 752
all 753
+ 395 1
s 658
= 755 756
imp 757 89
all 758
imp 759 89
* 1 756
+ 761 127
= 17 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 760 767
imp 768 89
= 184 605
imp 770 89
all 771
imp 772 89
* 183 612
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n8
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 292
imp 773 790
all 791
all 792
imp 793 89
imp 769 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 799 89
all 800
imp 801 89
all 802
all 803
all 804
all 805
* 183 780
s 807
= 7 808
imp 809 89
all 810
imp 811 89
v n9
* 1 808
+ 814 5
= 813 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 812 820
imp 821 89
imp 822 621
imp 604 823
all 824
all 825
= 184 127
imp 827 89
all 828
imp 829 89
= 461 733
imp 831 89
all 832
imp 833 89
imp 834 89
imp 731 835
imp 836 89
imp 837 621
imp 830 838
imp 826 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
imp 773 312
all 848
all 849
imp 769 89
imp 850 851
imp 852 89
imp 853 89
imp 273 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
s 605
= 184 863
imp 864 89
all 865
imp 866 89
imp 867 312
all 868
all 869
* 651 127
s 871
+ 872 1
s 651
* 874 5
s 875
= 873 876
imp 877 89
all 878
imp 879 89
* 1 876
+ 881 871
= 17 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 880 887
imp 888 89
imp 889 89
imp 870 890
imp 891 89
imp 892 89
imp 273 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 862 901
all 902
all 903
imp 862 89
all 905
imp 906 89
all 907
* 5 461
s 909
+ 910 1
= 911 298
imp 912 89
all 913
imp 914 89
+ 303 909
= 142 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 292 923
imp 277 924
all 925
all 926
imp 927 316
imp 928 89
imp 929 89
imp 273 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
all 938
* 5 612
s 940
+ 941 1
= 942 298
imp 943 89
all 944
imp 945 89
+ 303 940
= 142 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 946 952
imp 953 89
imp 292 954
imp 773 955
all 956
all 957
imp 958 851
imp 959 89
imp 960 89
imp 273 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 867 955
all 970
all 971
* 127 461
s 973
+ 974 1
= 975 876
imp 976 89
all 977
imp 978 89
+ 881 973
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 979 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 273 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 969 999
all 1000
all 1001
all 1002
imp 969 89
all 1004
imp 1005 89
all 1006
all 1007
= 70 5
imp 1009 89
all 1010
imp 1011 89
= 350 5
imp 1013 89
all 1014
imp 1015 89
imp 1012 1016
imp 354 1017
all 1018
all 1019
all 1020
* 5 605
s 1022
+ 1023 1
= 1024 298
imp 1025 89
all 1026
imp 1027 89
+ 303 1022
= 142 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1028 1034
imp 1035 89
imp 292 1036
imp 277 1037
all 1038
all 1039
= 755 260
imp 1041 89
all 1042
imp 1043 89
+ 265 127
= 17 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1044 1050
imp 1051 89
imp 1052 89
imp 1040 1053
imp 1054 89
imp 1055 89
imp 273 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
= 1 51
imp 1064 1065
all 1066
all 1067
= 755 876
imp 1069 89
all 1070
imp 1071 89
+ 881 127
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 1080 89
imp 972 1081
imp 1082 89
imp 1083 89
imp 273 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
= 184 612
imp 1093 89
all 1094
imp 1095 89
* 5 780
s 1097
+ 1098 1
= 1099 298
imp 1100 89
all 1101
imp 1102 89
+ 303 1097
= 142 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
imp 1103 1109
imp 1110 89
imp 292 1111
imp 1096 1112
all 1113
all 1114
* 653 5
s 1116
= 755 1117
imp 1118 89
all 1119
imp 1120 89
* 1 1117
+ 1122 127
= 17 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1121 1128
imp 1129 89
imp 1130 89
imp 1115 1131
imp 1132 89
imp 1133 89
imp 273 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
* 1 127
= 5 1143
imp 1144 89
imp 1142 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1092 1150
all 1151
all 1152
all 1153
= 652 1117
imp 1155 89
all 1156
imp 1157 89
+ 1122 142
= 17 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 1158 1164
imp 1165 89
imp 1166 89
imp 1115 1167
imp 1168 89
imp 1169 89
imp 273 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1142 119
imp 1178 1179
all 1180
all 1181
all 1182
all 1183
* 5 813
s 1185
+ 1186 1
= 1187 298
imp 1188 89
all 1189
imp 1190 89
+ 303 1185
= 142 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1191 1197
imp 1198 89
imp 292 1199
imp 773 1200
all 1201
all 1202
imp 1203 851
imp 1204 89
imp 1205 89
imp 273 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
+ 780 605
= 184 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 1200
all 1220
all 1221
* 461 127
s 1223
+ 1224 1
+ 605 142
s 1226
* 1227 5
s 1228
= 1225 1229
imp 1230 89
all 1231
imp 1232 89
* 1 1229
+ 1234 1223
= 17 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1233 1240
imp 1241 89
imp 1242 89
imp 1222 1243
imp 1244 89
imp 1245 89
imp 273 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1214 1254
all 1255
all 1256
imp 969 1257
all 1258
all 1259
all 1260
= 184 780
imp 1262 89
all 1263
imp 1264 89
imp 1265 1200
all 1266
all 1267
* 863 5
s 1269
= 652 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 142
= 17 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
imp 1283 89
imp 1268 1284
imp 1285 89
imp 1286 89
imp 273 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1096 1200
all 1296
all 1297
imp 1298 1131
imp 1299 89
imp 1300 89
imp 273 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 1012
imp 1295 1310
imp 147 1311
all 1312
all 1313
all 1314
all 1315
all 1316
= 17 0
imp 1318 89
* 445 1
= 1320 163
imp 1321 89
all 1322
imp 1323 89
imp 1324 1012
imp 1319 1325
all 1326
all 1327
all 1328
= 258 461
imp 1330 89
all 1331
imp 1332 89
v n10
* 5 1334
s 1335
+ 1336 1
= 1337 298
imp 1338 89
all 1339
imp 1340 89
+ 303 1335
= 142 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 292 1349
imp 1096 1350
all 1351
all 1352
imp 1353 1131
imp 1354 89
imp 1355 89
imp 273 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
= 64 127
imp 1364 1365
all 1366
* 461 1
= 1368 5
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
= 184 813
imp 1374 89
all 1375
imp 1376 89
imp 1377 1350
all 1378
all 1379
s 612
* 1381 5
s 1382
= 755 1383
imp 1384 89
all 1385
imp 1386 89
* 1 1383
+ 1388 127
= 17 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1387 1394
imp 1395 89
imp 1396 89
imp 1380 1397
imp 1398 89
imp 1399 89
imp 273 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 590
all 1409
= 143 17
imp 1411 89
all 1412
imp 1413 89
imp 1410 1414
imp 1414 1410
imp 1416 89
imp 1415 1417
imp 1418 89
imp 1373 1419
imp 1367 1420
imp 1319 1421
imp 1333 1422
all 1423
all 1424
all 1425
all 1426
all 1427
+ 461 1
= 1429 51
imp 1430 89
all 1431
imp 1432 89
imp 1433 1318
= 127 0
imp 1435 1318
imp 1265 1350
all 1437
all 1438
= 755 1270
imp 1440 89
all 1441
imp 1442 89
+ 1275 127
= 17 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1443 1449
imp 1450 89
imp 1451 89
imp 1439 1452
imp 1453 89
imp 1454 89
imp 273 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
* 1 17
= 1464 142
imp 1465 89
imp 1463 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1435 89
= 1368 17
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1472 1477
imp 1333 1478
imp 1479 89
imp 1471 1480
imp 1481 89
imp 1482 89
imp 1436 1483
imp 1484 89
imp 1485 89
imp 1434 1486
imp 1487 89
imp 1309 1365
imp 1488 1489
all 1490
all 1491
all 1492
all 1493
all 1494
= 143 51
imp 1496 89
all 1497
imp 1498 89
= 5 0
imp 1499 1500
imp 1318 1500
imp 1365 89
imp 1309 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
= 258 142
imp 1509 89
all 1510
imp 1511 89
* 142 1
= 1513 5
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1319 1518
imp 1512 1519
imp 1520 89
imp 1508 1521
imp 1522 89
imp 1523 89
imp 1502 1524
imp 1525 89
imp 1526 89
imp 1501 1527
imp 1528 89
all 1489
imp 1529 1530
all 1531
all 1532
all 1533
all 1534
imp 1529 1520
all 1536
all 1537
all 1538
all 1539
imp 1309 590
all 1541
imp 1529 1542
all 1543
all 1544
all 1545
all 1546
= 128 51
imp 1548 89
all 1549
imp 1550 89
imp 1551 1500
= 0 0
imp 1553 1500
= 64 0
imp 1555 89
imp 1142 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
= 258 127
imp 1562 89
all 1563
imp 1564 89
imp 1553 89
imp 1016 89
imp 1566 1567
imp 1565 1568
imp 1569 89
imp 1561 1570
imp 1571 89
imp 1572 89
imp 1554 1573
imp 1574 89
imp 1575 89
imp 1552 1576
imp 1577 89
imp 1578 1500
all 1579
all 1580
all 1581
imp 1529 1501
all 1583
all 1584
all 1585
all 1586
+ 605 1
= 1588 51
imp 1589 89
all 1590
imp 1591 89
imp 1592 1435
= 142 0
imp 1594 1435
v n11
* 5 1596
s 1597
+ 1598 1
= 1599 298
imp 1600 89
all 1601
imp 1602 89
+ 303 1597
= 142 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1603 1609
imp 1610 89
imp 292 1611
imp 1377 1612
all 1613
all 1614
imp 1615 1397
imp 1616 89
imp 1617 89
imp 273 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
= 1143 461
imp 1627 89
imp 1626 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
= 258 605
imp 1634 89
all 1635
imp 1636 89
imp 1594 89
* 605 1
= 1639 127
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1637 1645
imp 1646 89
imp 1633 1647
imp 1648 89
imp 1649 89
imp 1595 1650
imp 1651 89
imp 1652 89
imp 1593 1653
imp 1654 89
imp 1592 1500
imp 1594 1500
imp 1096 1612
all 1658
all 1659
imp 1660 1131
imp 1661 89
imp 1662 89
imp 273 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
= 64 461
imp 1672 89
imp 1671 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
= 1639 5
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1638 1683
imp 1637 1684
imp 1685 89
imp 1678 1686
imp 1687 89
imp 1688 89
imp 1657 1689
imp 1690 89
imp 1691 89
imp 1656 1692
imp 1693 89
= 127 5
imp 1694 1695
imp 1655 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
imp 1012 89
imp 1529 89
all 1705
imp 1706 89
imp 1707 206
all 1708
imp 1704 1709
all 1710
all 1711
imp 380 89
= 258 17
imp 1714 89
all 1715
imp 1716 89
imp 1065 89
= 1 17
imp 1718 1719
imp 509 1720
all 1721
imp 1722 89
imp 1717 1723
imp 1724 89
imp 1435 1500
= 64 142
imp 1727 89
imp 1142 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1472 1567
imp 1565 1734
imp 1735 89
imp 1733 1736
imp 1737 89
imp 1738 89
imp 1726 1739
imp 1740 89
imp 1741 89
imp 1552 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1725 1747
imp 1725 89
imp 1749 206
imp 1750 89
imp 1748 1751
imp 1752 89
imp 1753 206
all 1754
imp 1713 1755
all 1756
all 1757
imp 207 123
imp 1012 1759
all 1760
all 1761
= 48 5
imp 1763 89
all 1764
imp 1765 89
imp 1766 206
all 1767
imp 380 119
imp 1012 1769
all 1770
all 1771
= 59 51
imp 1773 89
all 1774
imp 1775 89
imp 1776 1065
all 1777
= 258 5
imp 1779 89
all 1780
imp 1781 89
= 1 5
imp 1718 1783
imp 380 1784
all 1785
imp 1786 89
imp 1782 1787
imp 1788 89
imp 1776 89
imp 1789 1790
all 1791
imp 315 1053
imp 1793 89
imp 1794 89
imp 273 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 1065
all 1804
imp 870 1081
imp 1806 89
imp 1807 89
imp 273 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1096 312
all 1817
all 1818
imp 1819 1131
imp 1820 89
imp 1821 89
imp 273 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
* 183 1
= 5 1831
imp 1832 89
imp 1830 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1816 1838
all 1839
all 1840
imp 231 89
all 1842
imp 1843 89
imp 1844 206
all 1845
imp 380 380
imp 102 1847
all 1848
imp 1849 89
imp 92 1850
imp 1851 89
imp 1852 89
imp 102 1853
imp 1854 89
all 1855
+ 69 1
= 1857 127
imp 1858 89
imp 516 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 341 1867
all 1868
all 1869
= 1 127
imp 1318 1871
+ 350 5
= 1873 142
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 516 1878
imp 1879 89
imp 586 1880
imp 1881 89
imp 1872 1882
imp 1883 89
imp 1861 1884
all 1885
all 1886
all 1887
all 1888
imp 1500 1719
+ 70 5
= 1891 127
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 249 1896
imp 1897 89
imp 337 1898
imp 1899 89
imp 1890 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
all 1905
all 1906
imp 509 380
imp 590 1908
all 1909
imp 1910 89
imp 380 1911
imp 1912 89
imp 1913 89
imp 509 1914
imp 1915 89
imp 590 380
imp 509 1917
all 1918
imp 1919 89
imp 509 1920
imp 1921 89
imp 1922 89
imp 380 1923
imp 1924 89
imp 1916 1925
all 1926
all 1927
all 1928
= 350 18
imp 1930 89
all 1931
imp 1932 89
imp 1933 1016
imp 354 1934
all 1935
all 1936
all 1937
imp 1933 354
imp 1016 1939
all 1940
all 1941
all 1942
+ 17 163
+ 0 350
= 1944 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 1012
all 1953
all 1954
* 461 5
+ 142 1956
+ 127 1368
= 1957 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
+ 127 1956
+ 17 1368
= 1966 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
= 1957 1967
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1974 1981
imp 1965 1982
all 1983
all 1984
all 1985
all 1986
* 142 5
+ 127 1988
+ 17 1513
= 1989 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
+ 17 1988
+ 127 1513
= 1998 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 1997 2006
all 2007
all 2008
all 2009
= 1513 127
imp 2011 89
all 2012
imp 2013 89
imp 1997 1974
imp 2014 2015
all 2016
all 2017
all 2018
all 2019
imp 1012 1952
all 2021
all 2022
imp 465 380
imp 590 2024
all 2025
imp 2026 89
imp 590 2027
imp 2028 89
imp 2029 89
imp 509 2030
imp 2031 89
imp 509 2024
all 2033
imp 2034 89
imp 590 2035
imp 2036 89
imp 2037 89
imp 380 2038
imp 2039 89
imp 2032 2040
imp 1965 2041
all 2042
all 2043
all 2044
all 2045
= 7 142
imp 2047 89
all 2048
imp 2049 89
+ 445 1
= 2051 142
imp 2052 89
imp 2050 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 586 2058
imp 2059 89
imp 1502 2060
imp 2061 89
imp 1861 2062
all 2063
all 2064
all 2065
all 2066
imp 1500 206
imp 337 1864
imp 2069 89
imp 2068 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
all 2075
all 2076
= 755 461
imp 2078 89
all 2079
imp 2080 89
* 142 127
+ 2082 17
= 2083 461
imp 2084 89
imp 2081 2085
imp 2086 89
= 7 461
imp 2088 89
all 2089
imp 2090 89
+ 1988 1
= 2092 461
imp 2093 89
imp 2091 2094
imp 2095 89
= 17 1
imp 2097 89
imp 1695 2098
imp 2099 89
imp 2096 2100
imp 2087 2101
all 2102
all 2103
all 2104
all 2105
all 2106
all 2107
imp 1884 1861
imp 2062 2109
imp 586 2110
all 2111
all 2112
all 2113
all 2114
imp 1884 1858
imp 2062 2116
all 2117
all 2118
all 2119
all 2120
+ 142 350
= 1944 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 1902 2129
all 2130
all 2131
all 2132
= 5 17
imp 1435 2134
= 184 142
imp 2136 89
all 2137
imp 2138 89
+ 1513 17
= 2140 127
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2139 2145
imp 2146 89
imp 456 2147
imp 2148 89
imp 2135 2149
imp 2150 89
imp 465 1917
all 2152
imp 2153 89
imp 509 2154
imp 2155 89
imp 2156 89
imp 590 2157
imp 2158 89
imp 2040 2159
imp 2151 2160
all 2161
all 2162
all 2163
all 2164
imp 1916 89
all 2166
imp 2167 89
imp 472 2168
all 2169
all 2170
all 2171
all 2168
all 2173
imp 1012 1324
all 2175
all 2176
all 2177
= 350 461
imp 2179 89
all 2180
imp 2181 89
= 350 142
imp 2183 89
all 2184
imp 2185 89
= 59 605
imp 2187 89
all 2188
imp 2189 89
imp 465 590
imp 2190 2191
all 2192
imp 2193 89
imp 2186 2194
imp 2195 89
imp 2196 89
imp 2182 2197
imp 2198 89
* 17 461
= 59 2200
imp 2201 89
all 2202
imp 2203 89
* 17 142
= 59 2205
imp 2206 89
all 2207
imp 2208 89
* 17 127
= 59 2210
imp 2211 89
all 2212
imp 2213 89
imp 2209 2214
imp 2204 2215
imp 2199 2216
all 2217
all 2218
all 2219
all 2220
all 2221
imp 119 1012
all 2223
all 2224
imp 380 1065
imp 509 2226
all 2227
= 55 17
imp 2229 89
all 2230
imp 2231 89
imp 380 1776
imp 509 2233
all 2234
imp 2235 89
imp 97 2236
imp 2237 89
imp 2238 89
imp 2232 2239
imp 2240 89
imp 2228 2241
all 2242
all 2243
imp 509 1065
imp 380 2245
all 2246
= 59 445
imp 2248 89
all 2249
imp 2250 89
imp 2251 509
imp 509 2251
imp 2253 89
imp 2252 2254
imp 2255 89
imp 2247 2256
all 2257
all 2258
all 2259
imp 590 1065
imp 380 2261
all 2262
imp 2251 380
imp 380 2251
imp 2265 89
imp 2264 2266
imp 2267 89
imp 2263 2268
all 2269
all 2270
all 2271
imp 1016 132
imp 862 2273
all 2274
all 2275
imp 1789 2276
all 2277
imp 862 1012
imp 337 2279
all 2280
all 2281
imp 1819 1167
imp 2283 89
imp 2284 89
imp 273 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 1830 119
imp 2293 2294
all 2295
all 2296
all 2297
imp 1219 312
all 2299
all 2300
= 755 1229
imp 2302 89
all 2303
imp 2304 89
+ 1234 127
= 17 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2305 2311
imp 2312 89
imp 2313 89
imp 2301 2314
imp 2315 89
imp 2316 89
imp 273 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 1016
all 2326
all 2327
imp 862 2328
all 2329
all 2330
imp 1265 312
all 2332
all 2333
imp 2334 1284
imp 2335 89
imp 2336 89
imp 273 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 1830 1012
imp 2345 2346
all 2347
all 2348
imp 123 2349
all 2350
all 2351
imp 862 1016
all 2353
imp 123 2354
imp 337 2355
all 2356
all 2357
all 2346
imp 2359 219
imp 219 2359
imp 2361 89
imp 2360 2362
imp 2363 89
imp 1789 2364
all 2365
all 2366
+ 1381 1
= 2368 605
imp 2369 89
all 2370
imp 2371 89
imp 2372 1594
= 1588 612
imp 2374 89
all 2375
imp 2376 89
+ 813 127
= 2378 1334
v n15
= 184 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 312
all 2385
all 2386
+ 653 1
v n13
s 2389
* 2390 5
s 2391
= 2388 2392
imp 2393 89
all 2394
imp 2395 89
* 1 2392
+ 2397 461
= 17 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2396 2403
imp 2404 89
imp 2405 89
imp 2387 2406
imp 2407 89
imp 2408 89
imp 273 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
v n14
= 184 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 312
all 2423
all 2424
v n12
s 2426
* 2427 5
s 2428
= 652 2429
imp 2430 89
all 2431
imp 2432 89
* 1 2429
+ 2434 142
= 17 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2433 2440
imp 2441 89
imp 2442 89
imp 2425 2443
imp 2444 89
imp 2445 89
imp 273 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2334 1452
imp 2455 89
imp 2456 89
imp 273 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
* 59 780
= 2466 17
imp 2467 89
imp 2465 2468
imp 2469 89
imp 2470 89
imp 2454 2471
imp 2472 89
imp 2473 89
imp 2417 2474
imp 2475 89
imp 2476 89
imp 2379 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2377 2491
imp 2492 89
imp 2373 2493
imp 2494 89
+ 461 127
= 2496 605
= 184 1596
imp 2498 89
all 2499
imp 2500 89
imp 2501 312
all 2502
all 2503
s 813
* 2505 5
s 2506
= 2388 2507
imp 2508 89
all 2509
imp 2510 89
* 1 2507
+ 2512 461
= 17 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2511 2518
imp 2519 89
imp 2520 89
imp 2504 2521
imp 2522 89
imp 2523 89
imp 273 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
= 184 1334
imp 2533 89
all 2534
imp 2535 89
imp 2536 312
all 2537
all 2538
s 780
* 2540 5
s 2541
= 652 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 142
= 17 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
imp 2555 89
imp 2539 2556
imp 2557 89
imp 2558 89
imp 273 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
* 59 142
= 2568 17
imp 2465 2569
imp 2567 2570
imp 2532 2571
imp 2497 2572
imp 2495 2573
all 2574
all 2575
all 2576
all 2577
all 2578
all 2579
all 2580
imp 1578 89
all 2582
imp 2583 89
imp 2584 206
all 2585
all 2586
imp 1725 2584
imp 2588 1751
imp 2589 89
imp 2590 206
all 2591
all 2592
= 755 17
imp 2594 89
all 2595
imp 2596 89
imp 2597 206
imp 2569 89
imp 2465 2599
imp 2600 89
imp 2601 89
imp 2567 2602
imp 2603 89
imp 2604 89
imp 2532 2605
imp 2606 89
imp 2607 89
imp 2497 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 472 2622
imp 2623 89
imp 2598 2624
imp 2625 89
imp 2626 206
imp 2597 2627
all 2628
all 2629
all 2630
= 1 461
imp 1718 2632
imp 2190 2633
all 2634
imp 2635 89
imp 1333 2636
imp 2637 89
imp 2638 89
hyp
imp 1671 1503
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 1319 1683
imp 1637 2646
imp 2647 89
imp 2645 2648
imp 2649 89
imp 2650 89
imp 1502 2651
imp 2652 89
imp 2653 89
imp 1656 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2638 2659
imp 2639 206
imp 2661 89
imp 2660 2662
mp 2661 2640 2640
intro 2664
intro 2665
mp 2663 2640 2666
intro 2667
dne 2668
mp 2639 2669 2640
mp 206 2640 2670
intro 2671
= 652 127
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
= 128 142
imp 2678 89
all 2679
= 2388 5
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
= 8 461
imp 2686 89
all 2687
imp 2688 89
imp 2685 2689
spec 255 127 2640
spec 2690 17 2691
mp 2677 2692 2640
= 755 2542
imp 2694 89
all 2695
imp 2696 89
+ 2547 127
= 17 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2697 2703
imp 2704 89
imp 2705 89
imp 2539 2706
imp 2707 89
imp 2708 89
imp 273 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
spec 907 142 2640
imp 2465 89
all 2721
spec 907 17 2640
= 258 813
imp 2724 89
all 2725
imp 2726 89
= 59 1334
imp 2728 89
all 2729
imp 2730 89
= 1 813
imp 1718 2732
imp 2731 2733
all 2734
imp 2735 89
imp 2727 2736
imp 2737 89
+ 1334 1
= 2739 51
imp 2740 89
all 2741
imp 2742 89
= 461 0
imp 2743 2744
= 605 0
imp 2746 2744
* 5 2380
s 2748
+ 2749 1
= 2750 298
imp 2751 89
all 2752
imp 2753 89
+ 303 2748
= 142 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2754 2760
imp 2761 89
imp 292 2762
imp 2501 2763
all 2764
all 2765
= 755 2507
imp 2767 89
all 2768
imp 2769 89
+ 2512 127
= 17 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2770 2776
imp 2777 89
imp 2778 89
imp 2766 2779
imp 2780 89
imp 2781 89
imp 273 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
= 64 612
imp 2791 89
imp 2790 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
= 258 1334
imp 2798 89
all 2799
imp 2800 89
imp 2746 89
* 1334 1
= 2803 5
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2802 2808
imp 2801 2809
imp 2810 89
imp 2797 2811
imp 2812 89
imp 2813 89
imp 2747 2814
imp 2815 89
imp 2816 89
imp 2745 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2738 2822
imp 2738 89
imp 2824 1594
imp 2825 89
imp 2823 2826
imp 2827 89
= 59 1596
imp 2829 89
all 2830
imp 2831 89
= 1 1334
imp 1718 2833
imp 2832 2834
all 2835
imp 2836 89
imp 2801 2837
imp 2838 89
+ 1596 1
= 2840 51
imp 2841 89
all 2842
imp 2843 89
imp 2844 1500
= 612 0
imp 2846 1500
v n16
* 5 2848
s 2849
+ 2850 1
= 2851 298
imp 2852 89
all 2853
imp 2854 89
+ 303 2849
= 142 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2855 2861
imp 2862 89
imp 292 2863
imp 1096 2864
all 2865
all 2866
imp 2867 1131
imp 2868 89
imp 2869 89
imp 273 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
= 64 780
imp 2879 89
imp 2878 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
= 258 1596
imp 2886 89
all 2887
imp 2888 89
imp 2846 89
* 1596 1
= 2891 5
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2890 2896
imp 2889 2897
imp 2898 89
imp 2885 2899
imp 2900 89
imp 2901 89
imp 2847 2902
imp 2903 89
imp 2904 89
imp 2845 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2839 2910
imp 2839 89
imp 2912 206
imp 2913 89
imp 2911 2914
imp 2915 89
imp 2916 206
* 813 1
= 2918 605
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
= 59 612
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
= 780 0
imp 2929 1500
= 64 813
imp 2931 89
imp 1142 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2929 89
imp 2938 1567
imp 1565 2939
imp 2940 89
imp 2937 2941
imp 2942 89
imp 2943 89
imp 2930 2944
imp 2945 89
imp 2946 89
imp 1552 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 1725 2952
imp 2953 1751
imp 2954 89
imp 2955 206
all 2956
imp 2928 2957
spec 1757 461 2640
spec 2958 780 2959
= 2918 127
imp 2961 89
all 2962
imp 2963 89
+ 2540 1
= 2965 780
imp 2966 89
all 2967
imp 2968 89
spec 196 612 2640
+ 813 1
= 2971 780
imp 2972 89
all 2973
imp 2974 89
= 2965 813
imp 2976 89
all 2977
imp 2978 89
+ 2505 1
= 2980 1334
imp 2981 89
all 2982
imp 2983 89
= 2739 5
imp 2985 89
all 2986
imp 2987 89
= 2980 5
imp 2989 89
all 2990
imp 2991 89
imp 2988 2992
imp 2984 2993
s 1334
+ 2995 1
= 2996 17
imp 2997 89
all 2998
imp 2999 89
= 2996 5
imp 3001 89
all 3002
imp 3003 89
imp 123 3004
imp 3000 3005
all 3006
spec 140 1381 2640
spec 3007 780 3008
spec 2994 612 3009
mp 2979 3010 2640
= 184 2389
imp 3012 89
all 3013
imp 3014 89
imp 3015 312
all 3016
all 3017
s 1596
* 3019 5
s 3020
= 755 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 127
= 17 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
imp 3034 89
imp 3018 3035
imp 3036 89
imp 3037 89
imp 273 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 2807
all 3047
imp 3048 2975
imp 2975 3048
imp 3050 89
imp 3049 3051
= 755 2429
imp 3053 89
all 3054
imp 3055 89
+ 2434 127
= 17 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3056 3062
imp 3063 89
imp 3064 89
imp 2425 3065
imp 3066 89
imp 3067 89
imp 273 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 1012
all 3077
= 8 813
imp 3079 89
all 3080
imp 3081 89
imp 3078 3082
imp 3082 3078
imp 3084 89
imp 3083 3085
imp 3086 89
imp 1789 3087
spec 2366 612 2640
spec 3088 780 3089
mp 2738 3090 2640
mp 3049 2640 2640
intro 3092
intro 3093
mp 3052 3091 3094
intro 3095
dne 3096
+ 863 1
= 3098 3021
imp 3099 89
all 3100
imp 3101 89
+ 3026 605
= 17 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
imp 3110 89
imp 3018 3111
imp 3112 89
imp 3113 89
imp 273 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
= 2368 2429
imp 3123 89
all 3124
imp 3125 89
+ 2434 612
= 17 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3126 3132
imp 3133 89
imp 3134 89
imp 2425 3135
imp 3136 89
imp 3137 89
imp 273 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
= 142 1
imp 3076 3147
imp 3146 3148
= 652 2392
imp 3150 89
all 3151
imp 3152 89
+ 2397 142
= 17 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3153 3159
imp 3160 89
imp 3161 89
imp 2387 3162
imp 3163 89
imp 3164 89
imp 273 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
= 755 2392
imp 3174 89
all 3175
imp 3176 89
+ 2397 127
= 17 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3177 3183
imp 3184 89
imp 3185 89
imp 2387 3186
imp 3187 89
imp 3188 89
imp 273 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 119
imp 3173 3198
all 3199
spec 2297 780 2640
spec 3200 127 3201
spec 3149 1 3202
mp 3122 3203 2640
mp 3046 3204 2640
subst 2895 127 1 3205 2640
intro 3206
gen 3207
mp 3048 3097 3208
mp 2975 3011 3209
mp 2969 2970 3210
intro 3211
= 2803 612
imp 3213 89
all 3214
imp 3215 89
* 612 1
= 3217 5
imp 3218 89
all 3219
imp 3220 89
imp 3221 2807
imp 3216 3222
= 2891 17
imp 3224 89
all 3225
imp 3226 89
imp 1012 2895
imp 3227 3228
all 3229
spec 1020 780 2640
spec 3230 461 3231
spec 3223 17 3232
mp 2922 3233 2640
* 461 59
= 3235 17
spec 1641 59 2640
* 605 69
= 3238 1
* 59 461
= 652 2507
imp 3241 89
all 3242
imp 3243 89
+ 2512 142
= 17 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3244 3250
imp 3251 89
imp 3252 89
imp 2504 3253
imp 3254 89
imp 3255 89
imp 273 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
= 184 2426
imp 3265 89
all 3266
imp 3267 89
imp 3268 312
all 3269
all 3270
* 2995 5
s 3272
= 2388 3273
imp 3274 89
all 3275
imp 3276 89
* 1 3273
+ 3278 461
= 17 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
imp 3286 89
imp 3271 3287
imp 3288 89
imp 3289 89
imp 273 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
+ 605 127
= 3299 612
= 2965 612
imp 3301 89
all 3302
imp 3303 89
imp 3304 2744
+ 612 1
= 3306 780
imp 3307 89
all 3308
imp 3309 89
+ 1334 127
= 3311 1596
= 184 2848
imp 3313 89
all 3314
imp 3315 89
imp 3316 312
all 3317
all 3318
s 2418
* 3320 5
s 3321
= 2388 3322
imp 3323 89
all 3324
imp 3325 89
* 1 3322
+ 3327 461
= 17 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3326 3333
imp 3334 89
imp 3335 89
imp 3319 3336
imp 3337 89
imp 3338 89
imp 273 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
* 59 813
= 3348 17
imp 3349 89
imp 2465 3350
imp 3351 89
imp 3352 89
imp 3173 3353
imp 3354 89
imp 3355 89
imp 3347 3356
imp 3357 89
imp 3358 89
imp 3312 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3310 3373
imp 3374 89
imp 3305 3375
imp 3376 89
= 2980 780
imp 3378 89
all 3379
imp 3380 89
imp 3381 2746
+ 780 1
= 3383 813
imp 3384 89
all 3385
imp 3386 89
+ 1596 127
= 3388 2426
v n17
= 184 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 312
all 3395
all 3396
s 2380
* 3398 5
s 3399
= 2388 3400
imp 3401 89
all 3402
imp 3403 89
* 1 3400
+ 3405 461
= 17 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3404 3411
imp 3412 89
imp 3413 89
imp 3397 3414
imp 3415 89
imp 3416 89
imp 273 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
= 652 3322
imp 3426 89
all 3427
imp 3428 89
+ 3327 142
= 17 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3429 3435
imp 3436 89
imp 3437 89
imp 3319 3438
imp 3439 89
imp 3440 89
imp 273 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
* 59 1334
= 3450 17
imp 3451 89
imp 2465 3452
imp 3453 89
imp 3454 89
imp 3449 3455
imp 3456 89
imp 3457 89
imp 3425 3458
imp 3459 89
imp 3460 89
imp 3389 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3387 3475
imp 3476 89
imp 3382 3477
imp 3478 89
+ 612 142
= 3480 780
imp 1377 312
all 3482
all 3483
imp 3484 1397
imp 3485 89
imp 3486 89
imp 273 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
* 70 605
= 3496 127
imp 3495 3497
imp 3298 3498
imp 3122 3499
imp 3481 3500
imp 3479 3501
= 2996 813
imp 3503 89
all 3504
imp 3505 89
imp 3506 2846
= 2971 1334
imp 3508 89
all 3509
imp 3510 89
+ 2426 127
= 3512 2389
v n18
= 184 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 312
all 3519
all 3520
s 2848
* 3522 5
s 3523
= 2388 3524
imp 3525 89
all 3526
imp 3527 89
* 1 3524
+ 3529 461
= 17 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 3528 3535
imp 3536 89
imp 3537 89
imp 3521 3538
imp 3539 89
imp 3540 89
imp 273 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
= 652 3400
imp 3550 89
all 3551
imp 3552 89
+ 3405 142
= 17 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3553 3559
imp 3560 89
imp 3561 89
imp 3397 3562
imp 3563 89
imp 3564 89
imp 273 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
* 59 1596
= 3574 17
imp 3575 89
imp 2465 3576
imp 3577 89
imp 3578 89
imp 3573 3579
imp 3580 89
imp 3581 89
imp 3549 3582
imp 3583 89
imp 3584 89
imp 3513 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3511 3599
imp 3600 89
imp 3507 3601
imp 3602 89
+ 780 461
= 3604 813
= 652 3021
imp 3606 89
all 3607
imp 3608 89
+ 3026 142
= 17 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3609 3615
imp 3616 89
imp 3617 89
imp 3018 3618
imp 3619 89
imp 3620 89
imp 273 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
* 59 612
= 3630 142
imp 2717 3631
imp 3629 3632
imp 3146 3633
imp 3605 3634
imp 3603 3635
all 3636
+ 3019 1
= 3638 1334
imp 3639 89
all 3640
imp 3641 89
imp 3642 2929
= 2739 1596
imp 3644 89
all 3645
imp 3646 89
+ 2389 127
= 3648 2418
v n19
= 184 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 312
all 3655
all 3656
s 3390
* 3658 5
s 3659
= 2388 3660
imp 3661 89
all 3662
imp 3663 89
* 1 3660
+ 3665 461
= 17 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
imp 3673 89
imp 3657 3674
imp 3675 89
imp 3676 89
imp 273 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
= 652 3524
imp 3686 89
all 3687
imp 3688 89
+ 3529 142
= 17 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3689 3695
imp 3696 89
imp 3697 89
imp 3521 3698
imp 3699 89
imp 3700 89
imp 273 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
* 59 2426
= 3710 17
imp 3711 89
imp 2465 3712
imp 3713 89
imp 3714 89
imp 3709 3715
imp 3716 89
imp 3717 89
imp 3685 3718
imp 3719 89
imp 3720 89
imp 3649 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3647 3735
imp 3736 89
imp 3643 3737
imp 3738 89
+ 813 605
= 3740 1334
imp 2504 2779
imp 3742 89
imp 3743 89
imp 273 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 2467
imp 2454 3753
imp 2417 3754
imp 3741 3755
imp 3739 3756
all 3757
all 3758
+ 2427 1
= 3760 1596
imp 3761 89
all 3762
imp 3763 89
= 813 0
imp 3764 3765
= 2840 2426
imp 3767 89
all 3768
imp 3769 89
+ 2418 127
= 3771 2380
v n20
= 184 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 312
all 3778
all 3779
s 3514
* 3781 5
s 3782
= 2388 3783
imp 3784 89
all 3785
imp 3786 89
* 1 3783
+ 3788 461
= 17 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3787 3794
imp 3795 89
imp 3796 89
imp 3780 3797
imp 3798 89
imp 3799 89
imp 273 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
= 652 3660
imp 3809 89
all 3810
imp 3811 89
+ 3665 142
= 17 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3812 3818
imp 3819 89
imp 3820 89
imp 3657 3821
imp 3822 89
imp 3823 89
imp 273 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
* 59 2389
= 3833 17
imp 3834 89
imp 2465 3835
imp 3836 89
imp 3837 89
imp 3832 3838
imp 3839 89
imp 3840 89
imp 3808 3841
imp 3842 89
imp 3843 89
imp 3772 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3770 3858
imp 3859 89
imp 3766 3860
imp 3861 89
imp 2465 3349
imp 3173 3863
imp 3347 3864
imp 3312 3865
imp 3862 3866
all 3867
all 3868
all 3869
+ 2390 1
= 3871 2426
imp 3872 89
all 3873
imp 3874 89
imp 3875 1594
+ 2426 1
= 3877 2389
imp 3878 89
all 3879
imp 3880 89
+ 2380 127
= 3882 2848
v n21
= 184 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 312
all 3889
all 3890
s 3650
* 3892 5
s 3893
= 2388 3894
imp 3895 89
all 3896
imp 3897 89
* 1 3894
+ 3899 461
= 17 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3898 3905
imp 3906 89
imp 3907 89
imp 3891 3908
imp 3909 89
imp 3910 89
imp 273 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
= 652 3783
imp 3920 89
all 3921
imp 3922 89
+ 3788 142
= 17 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3923 3929
imp 3930 89
imp 3931 89
imp 3780 3932
imp 3933 89
imp 3934 89
imp 273 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 2471
imp 3944 89
imp 3945 89
imp 3919 3946
imp 3947 89
imp 3948 89
imp 3883 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3881 3963
imp 3964 89
imp 3876 3965
imp 3966 89
imp 3449 2570
imp 3425 3968
imp 3389 3969
imp 3967 3970
all 3971
all 3972
all 3973
all 3974
+ 3320 1
= 3976 605
imp 3977 89
all 3978
imp 3979 89
imp 3980 1594
= 1588 2418
imp 3982 89
all 3983
imp 3984 89
= 2378 3390
v n22
= 184 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 312
all 3992
all 3993
s 3773
* 3995 5
s 3996
= 2388 3997
imp 3998 89
all 3999
imp 4000 89
* 1 3997
+ 4002 461
= 17 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4001 4008
imp 4009 89
imp 4010 89
imp 3994 4011
imp 4012 89
imp 4013 89
imp 273 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 2474
imp 4023 89
imp 4024 89
imp 3986 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 3985 4039
imp 4040 89
imp 3981 4041
imp 4042 89
= 2496 2389
imp 3549 2571
imp 4044 4045
imp 4043 4046
all 4047
all 4048
all 4049
all 4050
all 4051
spec 2580 612 2640
spec 4052 605 4053
spec 3975 461 4054
spec 3870 127 4055
spec 3759 17 4056
spec 3637 5 4057
spec 3502 1 4058
mp 3377 4059 2640
mp 3300 4060 2640
mp 3298 4061 2640
mp 3264 4062 2640
mp 2465 4063 2640
* 1 909
* 69 605
= 1 4066
= 4066 1
* 64 461
* 5 17
* 4070 1
* 5 70
= 4071 4072
spec 86 1 2640
spec 85 5 4074
spec 4073 461 4075
* 1 605
= 4066 4077
= 70 1464
spec 66 5 2640
spec 4079 1 4080
refl 3240
law 4082
subst 4078 59 64 4081 4083
subst 4068 4069 4065 4076 4084
subst 4067 3240 4065 4085 4083
* 461 64
* 605 4070
= 4088 1
* 1 1956
* 605 17
* 5 4091
= 4092 59
= 1639 4077
spec 66 461 2640
spec 4094 5 4095
refl 4090
law 4097
subst 4093 1956 909 4096 4098
* 1 461
* 4100 5
* 1022 1
* 5 1639
= 4102 4103
spec 85 461 4074
spec 4104 5 4105
* 1368 5
* 605 5
* 4108 17
= 4109 1464
spec 4094 1 4095
refl 4107
law 4112
subst 4110 1368 4100 4111 4113
= 1 4109
* 4108 1
* 605 59
= 4116 4117
* 612 5
* 4119 1
* 612 59
= 4120 4121
all 4122
spec 86 461 2640
spec 4123 1 4124
spec 4118 5 4125
subst 4115 4107 4087 4126 4113
subst 4089 4107 4101 4114 4127
subst 4089 4101 4090 4106 4128
subst 4089 4090 4065 4099 4129
= 3238 1639
refl 3235
law 4132
subst 4131 59 64 4081 4133
subst 3239 4087 4065 4130 4134
subst 3239 4065 3240 4086 4135
subst 3239 3240 17 4064 4136
mp 3236 3237 4137
intro 4138
mp 1643 3234 4139
mp 2964 3212 4140
intro 4141
mp 2923 2960 4142
spec 2917 142 4143
mp 2828 4144 2640
mp 1594 2640 4145
intro 4146
gen 4147
mp 2722 2723 4148
intro 4149
dne 4150
mp 1435 2640 4151
intro 4152
gen 4153
mp 2719 2720 4154
intro 4155
dne 4156
mp 1318 2640 4157
intro 4158
gen 4159
mp 2719 2720 4160
intro 4161
dne 4162
mp 1500 2640 4163
intro 4164
gen 4165
mp 2680 2693 4166
intro 4167
dne 4168
mp 206 2640 4169
intro 4170
imp 1671 1556
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 1566 1683
imp 1637 4177
imp 4178 89
imp 4176 4179
imp 4180 89
imp 4181 89
imp 1554 4182
imp 4183 89
imp 4184 89
imp 1656 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 2638 4190
imp 4191 2662
imp 4192 89
= 1 605
imp 1718 4194
imp 2927 4195
all 4196
imp 4197 89
imp 1637 4198
imp 4199 89
= 3306 51
imp 4201 89
all 4202
imp 4203 89
imp 4204 1500
* 5 2426
s 4206
+ 4207 1
= 4208 298
imp 4209 89
all 4210
imp 4211 89
+ 303 4206
= 142 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4212 4218
imp 4219 89
imp 292 4220
imp 1096 4221
all 4222
all 4223
imp 4224 1131
imp 4225 89
imp 4226 89
imp 273 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 1556
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
= 258 612
imp 4241 89
all 4242
imp 4243 89
imp 3221 89
imp 1566 4245
imp 4244 4246
imp 4247 89
imp 4240 4248
imp 4249 89
imp 4250 89
imp 1554 4251
imp 4252 89
imp 4253 89
imp 4205 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4200 4259
imp 4200 89
imp 4261 206
imp 4262 89
imp 4260 4263
imp 4264 89
imp 4265 206
spec 2592 142 2640
spec 4266 1 4267
imp 4204 1318
imp 1500 1318
imp 1265 4221
all 4271
all 4272
imp 4273 1452
imp 4274 89
imp 4275 89
imp 273 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
= 64 17
imp 4285 89
imp 4284 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 1500 89
imp 4292 4245
imp 4244 4293
imp 4294 89
imp 4291 4295
imp 4296 89
imp 4297 89
imp 4270 4298
imp 4299 89
imp 4300 89
imp 4269 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4200 4306
imp 4261 1500
imp 4308 89
imp 4307 4309
imp 4310 89
imp 2676 1500
imp 2680 89
= 3240 17
imp 4314 89
imp 2465 4315
imp 4316 89
imp 4317 89
imp 3264 4318
imp 4319 89
imp 4320 89
imp 3298 4321
imp 4322 89
imp 4323 89
imp 3300 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4313 4338
imp 4339 89
imp 4312 4340
imp 4341 89
= 2388 142
imp 4343 89
all 4344
imp 4345 89
imp 4346 206
= 143 461
imp 4348 89
all 4349
imp 4350 89
+ 612 127
= 4352 780
= 2388 3021
imp 4354 89
all 4355
imp 4356 89
+ 3026 461
= 17 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4357 4363
imp 4364 89
imp 4365 89
imp 3018 4366
imp 4367 89
imp 4368 89
imp 273 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
= 652 3273
imp 4378 89
all 4379
imp 4380 89
+ 3278 142
= 17 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4381 4387
imp 4388 89
imp 4389 89
imp 3271 4390
imp 4391 89
imp 4392 89
imp 273 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 2602
imp 4402 89
imp 4403 89
imp 4377 4404
imp 4405 89
imp 4406 89
imp 4353 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4351 4421
imp 4422 89
imp 4347 4423
imp 4424 89
imp 4425 206
imp 4346 4426
= 3098 17
imp 4428 89
all 4429
imp 4430 89
imp 4431 206
= 25 605
imp 4433 89
all 4434
imp 4435 89
= 2496 813
= 2388 2429
imp 4438 89
all 4439
imp 4440 89
+ 2434 461
= 17 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4441 4447
imp 4448 89
imp 4449 89
imp 2425 4450
imp 4451 89
imp 4452 89
imp 273 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 2605
imp 4462 89
imp 4463 89
imp 4437 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4436 4478
imp 4479 89
imp 4432 4480
imp 4481 89
imp 4482 206
imp 4431 4483
all 4484
spec 2630 127 2640
spec 4485 17 4486
spec 4427 5 4487
mp 2676 4488 2640
mp 4342 4489 2640
subst 4311 5 0 4490 2640
mp 4193 4268 4491
mp 206 2640 4492
intro 4493
mp 2677 4171 4494
intro 4495
dne 4496
mp 206 2640 4497
intro 4498
mp 2639 2672 4499
intro 4500
dne 4501
intro 4502
intro 4503
gen 4504
gen 4505
intro 4506
gen 4507
gen 4508
gen 4509
intro 4510
mp 2598 2640 2640
intro 4512
intro 4513
mp 2625 2640 4514
intro 4515
dne 4516
mp 2597 4517 2640
intro 4518
intro 4519
gen 4520
gen 4521
gen 4522
mp 2631 4511 4523
intro 4524
mp 1750 2640 2640
intro 4526
intro 4527
mp 2589 2640 4528
intro 4529
dne 4530
mp 1749 4531 2640
mp 206 2640 4532
intro 4533
imp 1309 1556
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 1566 1518
imp 1512 4540
imp 4541 89
imp 4539 4542
imp 4543 89
imp 4544 89
imp 1554 4545
imp 4546 89
imp 4547 89
imp 1501 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 206
spec 2586 5 2640
spec 4554 1 4555
mp 2588 2640 2640
intro 4557
intro 4558
mp 2589 2640 4559
intro 4560
dne 4561
mp 1725 4562 2640
mp 2584 4556 4563
mp 206 2640 4564
intro 4565
mp 1749 4534 4566
intro 4567
dne 4568
intro 4569
gen 4570
gen 4571
mp 2593 4525 4572
intro 4573
imp 1499 1318
imp 1553 1318
imp 1268 1452
imp 4577 89
imp 4578 89
imp 273 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 1556
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 4542
imp 4593 89
imp 4594 89
imp 4576 4595
imp 4596 89
imp 4597 89
imp 4575 4598
imp 4599 89
imp 4600 1318
imp 1433 1500
imp 1364 1556
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 1566 1373
imp 1333 4608
imp 4609 89
imp 4607 4610
imp 4611 89
imp 4612 89
imp 1554 4613
imp 4614 89
imp 4615 89
imp 4602 4616
imp 4617 89
imp 4618 1500
all 4619
spec 1581 17 2640
spec 4620 5 4621
spec 4601 1 4622
mp 1578 4623 2640
mp 1500 2640 4624
intro 4625
gen 4626
mp 2583 2640 4627
intro 4628
dne 4629
intro 4630
gen 4631
gen 4632
mp 2587 4574 4633
intro 4634
mp 2492 2640 2640
intro 4636
intro 4637
mp 2494 2640 4638
intro 4639
dne 4640
spec 2375 127 2640
mp 2497 4642 2640
intro 4643
mp 2377 4641 4644
* 69 461
= 4646 127
* 445 605
= 4648 142
* 2082 612
= 4650 461
* 461 142
* 4652 780
= 4653 605
* 605 461
* 4655 813
= 4656 1
= 1 612
= 2980 2392
imp 4659 89
all 4660
imp 4661 89
+ 2397 813
= 17 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4662 4668
imp 4669 89
imp 4670 89
imp 2387 4671
imp 4672 89
imp 4673 89
imp 273 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
= 2996 3322
imp 4683 89
all 4684
imp 4685 89
+ 3327 1334
= 17 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4686 4692
imp 4693 89
imp 4694 89
imp 3319 4695
imp 4696 89
imp 4697 89
imp 273 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
= 755 3322
imp 4707 89
all 4708
imp 4709 89
+ 3327 127
= 17 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4710 4716
imp 4717 89
imp 4718 89
imp 3319 4719
imp 4720 89
imp 4721 89
imp 273 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
= 612 1
imp 4730 4731
imp 4706 4732
= 755 3400
imp 4734 89
all 4735
imp 4736 89
+ 3405 127
= 17 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4737 4743
imp 4744 89
imp 4745 89
imp 3397 4746
imp 4747 89
imp 4748 89
imp 273 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 119
imp 3573 4758
all 4759
spec 2297 1334 2640
spec 4760 605 4761
spec 4733 17 4762
mp 4682 4763 2640
mp 2417 4764 2640
refl 605
law 4766
subst 4658 605 17 4765 4767
* 4100 813
= 4769 127
= 2965 2429
imp 4771 89
all 4772
imp 4773 89
+ 2434 780
= 17 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4774 4780
imp 4781 89
imp 4782 89
imp 2425 4783
imp 4784 89
imp 4785 89
imp 273 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
= 605 1
imp 3197 4795
imp 4682 4796
imp 4730 119
imp 3449 4798
all 4799
spec 2297 813 2640
spec 4800 461 4801
spec 4797 5 4802
mp 4794 4803 2640
mp 2454 4804 2640
refl 461
law 4806
subst 4194 461 5 4805 4807
* 70 813
= 4809 127
= 755 3273
imp 4811 89
all 4812
imp 4813 89
+ 3278 127
= 17 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4814 4820
imp 4821 89
imp 4822 89
imp 3271 4823
imp 4824 89
imp 4825 89
imp 273 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
= 2368 3273
imp 4835 89
all 4836
imp 4837 89
+ 3278 612
= 17 4839
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 4838 4844
imp 4845 89
imp 4846 89
imp 3271 4847
imp 4848 89
imp 4849 89
imp 273 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
= 2965 3021
imp 4859 89
all 4860
imp 4861 89
+ 3026 780
= 17 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4862 4868
imp 4869 89
imp 4870 89
imp 3018 4871
imp 4872 89
imp 4873 89
imp 273 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
= 461 1
imp 3046 4883
imp 4882 4884
imp 3076 119
imp 2454 4886
all 4887
spec 2297 612 2640
spec 4888 142 4889
spec 4885 1 4890
mp 4858 4891 2640
imp 604 312
all 4893
all 4894
* 395 5
s 4896
= 652 4897
imp 4898 89
all 4899
imp 4900 89
* 1 4897
+ 4902 142
= 17 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4901 4908
imp 4909 89
imp 4910 89
imp 4895 4911
imp 4912 89
imp 4913 89
imp 273 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
+ 813 612
= 2378 4923
+ 1 142
+ 1 780
= 4925 4926
= 142 780
imp 4927 4928
+ 1 461
= 4930 13
= 461 5
imp 4931 4932
all 4933
spec 46 127 2640
spec 4934 612 4935
spec 4929 813 4936
+ 1334 142
= 4938 1
+ 1334 780
= 1 4940
refl 4923
law 4942
subst 4941 4923 1334 2640 4943
subst 4939 1334 4923 4944 2640
mp 4924 4937 4945
subst 4922 127 612 4946 2640
mp 4834 4892 4947
refl 142
law 4949
subst 2632 142 1 4948 4950
subst 4810 1 142 4951 2640
subst 4770 5 461 4808 4952
subst 4657 17 605 4768 4953
intro 4954
mp 2467 2640 2640
intro 4956
intro 4957
mp 2469 2640 4958
intro 4959
dne 4960
mp 2467 4955 4961
intro 4962
mp 2465 2640 2640
intro 4964
intro 4965
mp 2469 2640 4966
intro 4967
dne 4968
mp 2465 4963 4969
intro 4970
mp 2470 2640 2640
intro 4972
intro 4973
mp 2472 2640 4974
intro 4975
dne 4976
mp 2470 4971 4977
intro 4978
mp 2454 2640 2640
intro 4980
intro 4981
mp 2472 2640 4982
intro 4983
dne 4984
mp 2454 4979 4985
intro 4986
mp 2473 2640 2640
intro 4988
intro 4989
mp 2475 2640 4990
intro 4991
dne 4992
mp 2473 4987 4993
intro 4994
mp 2417 2640 2640
intro 4996
intro 4997
mp 2475 2640 4998
intro 4999
dne 5000
mp 2417 4995 5001
intro 5002
mp 2476 2640 2640
intro 5004
intro 5005
mp 2478 2640 5006
intro 5007
dne 5008
mp 2476 5003 5009
intro 5010
mp 2379 2640 2640
intro 5012
intro 5013
mp 2478 2640 5014
intro 5015
dne 5016
mp 2379 5011 5017
intro 5018
mp 2479 5019 2640
mp 4654 2640 5020
intro 5021
gen 5022
mp 2481 2640 5023
intro 5024
dne 5025
mp 4651 2640 5026
intro 5027
gen 5028
mp 2484 2640 5029
intro 5030
dne 5031
mp 4649 2640 5032
intro 5033
gen 5034
mp 2487 2640 5035
intro 5036
dne 5037
mp 4647 2640 5038
intro 5039
gen 5040
mp 2490 4645 5041
intro 5042
dne 5043
intro 5044
intro 5045
intro 5046
intro 5047
intro 5048
gen 5049
gen 5050
gen 5051
gen 5052
gen 5053
gen 5054
gen 5055
mp 2581 4635 5056
intro 5057
imp 1830 89
all 5059
spec 907 5 2640
imp 1016 4313
imp 2465 5062
imp 1517 1414
imp 862 5064
all 5065
spec 2277 5 2640
mp 1725 5067 2640
spec 5066 17 5068
spec 5063 1 5069
mp 1830 5070 2640
imp 2465 1016
spec 5072 1 2640
mp 1830 5073 2640
mp 1012 5071 5074
mp 472 2640 5075
intro 5076
gen 5077
mp 5060 5061 5078
intro 5079
dne 5080
intro 5081
mp 2360 2640 5082
imp 862 1517
all 5084
imp 136 5085
imp 586 5086
spec 2357 5 2640
spec 5087 17 5088
= 328 257
imp 5090 89
all 5091
imp 5092 89
imp 1782 341
imp 5093 5094
imp 123 341
imp 337 5096
all 5097
spec 140 51 2640
spec 5098 257 5099
spec 5095 5 5100
spec 117 51 2640
mp 5093 5101 5102
mp 1717 2640 2640
intro 5104
intro 5105
mp 1724 2640 5106
intro 5107
dne 5108
mp 1717 5103 5109
mp 337 5089 5110
mp 472 5111 2640
spec 5072 1 5112
mp 1830 5113 2640
intro 5114
gen 5115
intro 5116
mp 2361 5083 5117
intro 5118
intro 5119
gen 5120
gen 5121
mp 2367 5058 5122
intro 5123
= 1513 17
imp 5125 89
all 5126
imp 5127 89
imp 1012 1372
imp 1476 5129
= 1639 17
imp 5131 89
all 5132
imp 5133 89
imp 1012 1682
imp 5134 5135
all 5136
spec 1020 127 2640
spec 5137 1 5138
spec 5130 5 5139
= 328 461
imp 5141 89
all 5142
imp 5143 89
imp 3495 1372
imp 5144 5145
spec 2281 127 2640
spec 5146 1 5147
mp 456 5148 2640
mp 2465 5149 2640
mp 1517 5140 5150
= 652 1383
imp 5152 89
all 5153
imp 5154 89
+ 1388 142
= 17 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5155 5161
imp 5162 89
imp 5163 89
imp 3484 5164
imp 5165 89
imp 5166 89
imp 273 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 2465 1012
imp 5175 5176
imp 3495 1012
imp 2567 5178
all 5179
= 1429 5
imp 5181 89
all 5182
imp 5183 89
imp 3264 2346
all 5185
all 5186
imp 5184 5187
spec 2351 127 2640
spec 5188 17 5189
mp 147 5190 2640
spec 5180 1 5191
spec 5177 5 5192
mp 2465 5193 2640
mp 2293 5194 2640
mp 380 5151 5195
mp 5128 2640 5196
intro 5197
gen 5198
mp 2722 2723 5199
intro 5200
dne 5201
intro 5202
gen 5203
intro 5204
intro 5205
gen 5206
gen 5207
mp 2358 5124 5208
intro 5209
+ 813 461
= 184 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 312
all 5216
all 5217
s 4352
* 5219 5
s 5220
= 652 5221
imp 5222 89
all 5223
imp 5224 89
* 1 5221
+ 5226 142
= 17 5227
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
imp 5225 5232
imp 5233 89
imp 5234 89
imp 5218 5235
imp 5236 89
imp 5237 89
imp 273 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
+ 1334 605
= 184 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 312
all 5252
all 5253
+ 780 142
s 5255
* 5256 5
s 5257
= 755 5258
imp 5259 89
all 5260
imp 5261 89
* 1 5258
+ 5263 127
= 17 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5262 5269
imp 5270 89
imp 5271 89
imp 5254 5272
imp 5273 89
imp 5274 89
imp 273 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 1517
+ 1596 605
= 184 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 312
all 5290
all 5291
+ 813 142
s 5293
* 5294 5
s 5295
= 755 5296
imp 5297 89
all 5298
imp 5299 89
* 1 5296
+ 5301 127
= 17 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5300 5307
imp 5308 89
imp 5309 89
imp 5292 5310
imp 5311 89
imp 5312 89
imp 273 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 1372
all 5322
= 2388 1383
imp 5324 89
all 5325
imp 5326 89
+ 1388 461
= 17 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5327 5333
imp 5334 89
imp 5335 89
imp 3484 5336
imp 5337 89
imp 5338 89
imp 273 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
+ 2426 605
= 184 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 312
all 5353
all 5354
s 4938
* 5356 5
s 5357
= 755 5358
imp 5359 89
all 5360
imp 5361 89
* 1 5358
+ 5363 127
= 17 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5362 5369
imp 5370 89
imp 5371 89
imp 5355 5372
imp 5373 89
imp 5374 89
imp 273 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 1016
all 5384
all 5385
imp 2717 5386
spec 2330 142 2640
spec 5387 17 5388
mp 5347 5389 2640
spec 5323 1 5390
spec 5284 5 5391
= 2388 4897
imp 5393 89
all 5394
imp 5395 89
+ 4902 461
= 17 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5396 5402
imp 5403 89
imp 5404 89
imp 4895 5405
imp 5406 89
imp 5407 89
imp 273 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
= 1 568
refl 143
law 5418
subst 5417 143 127 2640 5419
subst 5416 127 143 5420 2640
mp 5246 5392 5421
mp 354 2640 5422
intro 5423
gen 5424
mp 146 2640 5425
intro 5426
dne 5427
intro 5428
intro 5429
gen 5430
gen 5431
intro 5432
gen 5433
gen 5434
mp 2352 5210 5435
intro 5436
+ 780 863
= 184 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 312
all 5443
all 5444
+ 605 651
s 5446
* 5447 5
s 5448
= 755 5449
imp 5450 89
all 5451
imp 5452 89
* 1 5449
+ 5454 127
= 17 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5453 5460
imp 5461 89
imp 5462 89
imp 5445 5463
imp 5464 89
imp 5465 89
imp 273 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 1016
all 5475
imp 2327 5476
all 5477
+ 612 0
= 184 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 312
all 5484
all 5485
+ 461 0
s 5487
* 5488 5
s 5489
= 755 5490
imp 5491 89
all 5492
imp 5493 89
* 1 5490
+ 5495 127
= 17 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5494 5501
imp 5502 89
imp 5503 89
imp 5486 5504
imp 5505 89
imp 5506 89
imp 273 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 1012
all 5516
ind 2327
imp 2097 1016
spec 2224 5 2640
spec 5519 1 5520
= 2388 1270
imp 5522 89
all 5523
imp 5524 89
+ 1275 461
= 17 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 5525 5531
imp 5532 89
imp 5533 89
imp 2334 5534
imp 5535 89
imp 5536 89
imp 273 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 2465 2097
imp 5545 5546
imp 3495 119
imp 5175 5548
all 5549
spec 2297 17 2640
spec 5550 5 5551
spec 5547 1 5552
mp 2293 5553 2640
+ 17 0
add0 17
law 5556
subst 4922 5555 17 5557 2640
mp 1830 5554 5558
mp 119 5521 5559
intro 5560
gen 5561
mp 5517 5518 5562
= 184 4923
imp 5564 89
all 5565
imp 5566 89
imp 5567 312
all 5568
all 5569
+ 612 461
s 5571
* 5572 5
s 5573
= 755 5574
imp 5575 89
all 5576
imp 5577 89
* 1 5574
+ 5579 127
= 17 5580
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 5578 5585
imp 5586 89
imp 5587 89
imp 5570 5588
imp 5589 89
imp 5590 89
imp 273 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
s 148
* 5600 1
= 5 5601
imp 5602 89
imp 5599 5603
imp 5604 89
imp 5605 89
all 5606
s 1215
= 184 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 312
all 5613
all 5614
s 1227
* 5616 5
s 5617
= 755 5618
imp 5619 89
all 5620
imp 5621 89
* 1 5618
+ 5623 127
= 17 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5622 5629
imp 5630 89
imp 5631 89
imp 5615 5632
imp 5633 89
imp 5634 89
imp 273 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
s 4923
= 184 5644
imp 5645 89
all 5646
imp 5647 89
imp 5648 312
all 5649
all 5650
s 5572
* 5652 5
s 5653
= 755 5654
imp 5655 89
all 5656
imp 5657 89
* 1 5654
+ 5659 127
= 17 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5658 5665
imp 5666 89
imp 5667 89
imp 5651 5668
imp 5669 89
imp 5670 89
imp 273 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
= 184 4940
imp 5680 89
all 5681
imp 5682 89
imp 5683 312
all 5684
all 5685
* 5608 5
s 5687
= 755 5688
imp 5689 89
all 5690
imp 5691 89
* 1 5688
+ 5693 127
= 17 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 5692 5699
imp 5700 89
imp 5701 89
imp 5686 5702
imp 5703 89
imp 5704 89
imp 273 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
s 2496
* 5714 1
= 5 5715
imp 5716 89
imp 5713 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5679 5722
spec 1840 150 2640
spec 5723 1 5724
+ 127 6
s 150
+ 142 183
= 5728 1
+ 5 127
+ 51 5730
= 1 5600
= 5600 1
+ 5730 51
+ 17 142
+ 5735 51
= 5736 1
+ 51 127
+ 5 5738
+ 17 328
+ 51 25
= 5740 5741
+ 127 8
+ 5 128
= 5743 5744
all 5745
spec 34 5 2640
spec 5746 51 5747
spec 5742 127 5748
+ 127 51
+ 5 5750
+ 142 51
+ 17 5752
= 5753 25
= 143 4925
spec 15 127 2640
spec 5755 51 5756
refl 5751
law 5758
subst 5754 5750 5738 5757 5759
+ 5735 1
+ 17 143
= 5761 5762
= 174 5743
all 5764
spec 23 5 2640
spec 5765 127 5766
spec 5763 51 5767
subst 5737 5751 5739 5760 5768
subst 5737 5739 5731 5749 5769
s 5730
= 1 5736
+ 5730 0
s 5773
+ 5735 0
s 5775
= 5776 208
add0 5730
law 5778
refl 5774
law 5780
subst 5777 5773 5730 5779 5781
addS 5730 0
law 5783
subst 5737 5774 5771 5782 5784
refl 5734
law 5786
subst 5772 5734 5771 5785 5787
= 5600 208
spec 5755 5 5756
refl 5727
law 5791
subst 5789 150 5730 5790 5792
subst 5733 5771 5734 5788 5793
subst 5733 5734 5731 5770 5794
subst 5732 5727 5731 5795 5792
+ 51 5
+ 127 5797
+ 51 17
+ 142 5799
= 5800 1
+ 51 150
+ 51 148
= 5803 328
refl 5802
law 5805
subst 5804 150 5730 5790 5806
+ 142 328
+ 51 143
= 5808 5809
+ 461 8
+ 5 1429
= 5811 5812
all 5813
spec 34 127 2640
spec 5814 51 5815
spec 5810 5 5816
subst 5801 5802 5731 5807 5817
= 5728 143
= 183 1
+ 5 51
= 25 42
spec 15 5 2640
spec 5822 51 5823
+ 17 51
= 1 5825
= 5825 1
+ 5 0
s 5828
s 5555
= 5830 208
add0 5
law 5832
refl 5829
law 5834
subst 5831 5828 5 5833 5835
addS 5 0
law 5837
subst 5827 5829 6 5836 5838
refl 5821
law 5840
subst 5826 5821 6 5839 5841
subst 5820 5821 5797 5824 5842
refl 5726
law 5844
subst 5819 6 5797 5843 5845
subst 5729 5798 5731 5818 5846
subst 5729 5731 5727 5796 5847
subst 4922 5726 5727 5848 2640
mp 5643 5725 5849
refl 5
law 5851
subst 1719 5 5601 2640 5852
* 1 5600
* 5 5714
= 5855 1
* 1 142
+ 1464 5857
+ 1 5858
* 5714 5
= 1 5860
= 5860 1
+ 51 5735
* 5863 1
+ 127 461
+ 51 5865
* 5866 5
= 5867 1
* 5735 1
+ 55 5869
* 5865 5
+ 259 5871
= 5872 1
+ 1 5869
+ 5 5871
= 5875 8
= 5871 1
+ 70 1513
+ 163 1956
= 5879 1
+ 1464 1513
* 5 127
+ 5882 1956
+ 5882 1
= 5883 5884
= 1368 4100
spec 66 142 2640
spec 5886 1 5887
refl 5881
law 5889
subst 5885 1513 5857 5888 5890
+ 1 1956
= 5879 5892
= 350 1143
spec 66 17 2640
spec 5894 1 5895
refl 5878
law 5897
subst 5893 70 1464 5896 5898
subst 5880 5881 5858 5891 5899
* 5865 1
+ 350 1368
= 5901 5902
+ 142 5
* 5904 1
+ 1513 59
= 5905 5906
all 5907
spec 80 17 2640
spec 5908 142 5909
spec 5903 1 5910
subst 5877 5878 5858 5900 5911
refl 5874
law 5913
subst 5876 5869 5858 5912 5914
+ 1 5871
= 5872 5916
spec 56 1 2640
refl 5870
law 5919
subst 5917 55 1 5918 5920
subst 5873 5874 5859 5915 5921
* 5866 1
+ 55 5901
= 5923 5924
* 5797 1
+ 55 59
= 5926 5927
all 5928
spec 80 51 2640
spec 5929 5735 5930
spec 5925 1 5931
subst 5868 5870 5859 5922 5932
= 5860 64
= 5714 1
+ 5865 51
= 5936 1
+ 51 142
+ 17 5938
+ 127 328
+ 51 128
= 5940 5941
+ 142 8
+ 5 143
= 5943 5944
all 5945
spec 34 17 2640
spec 5946 51 5947
spec 5942 142 5948
+ 461 51
+ 127 5950
= 5951 128
= 1429 4930
spec 15 142 2640
spec 5953 51 5954
refl 5753
law 5956
subst 5952 5752 5938 5955 5957
+ 5865 1
+ 127 1429
= 5959 5960
+ 5904 1
= 5962 5943
all 5963
spec 23 17 2640
spec 5964 142 5965
spec 5961 51 5966
subst 5937 5753 5939 5958 5967
subst 5937 5939 5863 5949 5968
s 5735
= 1 5936
+ 5865 0
s 5972
= 5973 208
add0 5735
law 5975
refl 5776
law 5977
subst 5974 5775 5735 5976 5978
addS 5735 0
law 5980
subst 5937 5776 5970 5979 5981
refl 5736
law 5983
subst 5971 5736 5970 5982 5984
= 5714 208
spec 5953 17 5954
refl 5600
law 5988
subst 5986 148 5735 5987 5989
subst 5935 5970 5736 5985 5990
subst 5935 5736 5863 5969 5991
refl 5601
law 5993
subst 5934 5600 5863 5992 5994
subst 5862 5864 5859 5933 5995
subst 5861 5601 5859 5996 5994
* 1 5863
* 5 5866
= 5999 1
* 1 5735
+ 52 6001
* 5 51
* 5 5865
+ 6003 6004
= 6005 1
+ 1 6001
+ 5 6004
= 6008 8
* 5 128
+ 5882 59
= 6010 6011
spec 74 1 2640
spec 73 17 6013
spec 6012 142 6014
refl 6007
law 6016
subst 6009 6001 5858 6015 6017
+ 1 6004
= 6005 6019
spec 53 1 2640
refl 6002
law 6022
subst 6020 52 1 6021 6023
subst 6006 6007 5859 6018 6024
* 5 328
+ 6003 59
= 6026 6027
spec 73 51 6013
spec 6028 5735 6029
subst 6000 6002 5859 6025 6030
= 5855 59
refl 5854
law 6033
subst 6032 5600 5863 5992 6034
subst 5856 5998 5859 6031 6035
subst 5856 5859 5601 5997 6036
= 1368 69
imp 6038 89
all 6039
imp 6040 89
imp 1476 6041
= 1639 69
imp 6043 89
all 6044
imp 6045 89
imp 5134 6046
all 6047
spec 361 127 2640
spec 6048 1 6049
spec 6042 5600 6050
imp 5713 1372
spec 6052 1 2640
mp 5599 6053 2640
mp 1517 6051 6054
subst 1372 5854 5601 6037 6055
subst 1372 5601 5 5853 6056
intro 6057
mp 5602 2640 2640
intro 6059
intro 6060
mp 5604 2640 6061
intro 6062
dne 6063
mp 5602 6058 6064
intro 6065
mp 5599 2640 2640
intro 6067
intro 6068
mp 5604 2640 6069
intro 6070
dne 6071
mp 5599 6066 6072
intro 6073
mp 5605 6074 2640
mp 5128 2640 6075
intro 6076
gen 6077
mp 5607 5850 6078
intro 6079
dne 6080
intro 6081
gen 6082
intro 6083
gen 6084
mp 5478 5563 6085
intro 6086
gen 6087
gen 6088
mp 2331 5437 6089
intro 6090
= 184 1381
imp 6092 89
all 6093
imp 6094 89
imp 6095 312
all 6096
all 6097
s 653
* 6099 5
s 6100
= 652 6101
imp 6102 89
all 6103
imp 6104 89
* 1 6101
+ 6106 142
= 17 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6105 6112
imp 6113 89
imp 6114 89
imp 6098 6115
imp 6116 89
imp 6117 89
imp 273 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
= 755 6101
imp 6127 89
all 6128
imp 6129 89
+ 6106 127
= 17 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6130 6136
imp 6137 89
imp 6138 89
imp 6098 6139
imp 6140 89
imp 6141 89
imp 273 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 119
imp 6126 6151
all 6152
all 6153
imp 2297 6154
all 6155
= 652 260
imp 6157 89
all 6158
imp 6159 89
+ 265 142
= 17 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 6160 6166
imp 6167 89
imp 6168 89
imp 315 6169
imp 6170 89
imp 6171 89
imp 273 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 1803 119
imp 6180 6181
all 6182
all 6183
ind 2297
spec 1804 1 2640
mp 1803 6186 2640
refl 1
law 6188
subst 1783 1 51 6187 6189
spec 1804 5 2640
mp 6180 6191 2640
subst 2097 51 1 6190 6192
intro 6193
intro 6194
gen 6195
gen 6196
mp 6184 6185 6197
= 17 400
imp 6199 89
imp 2465 6200
imp 6201 89
imp 6202 89
all 6203
= 184 2540
imp 6205 89
all 6206
imp 6207 89
imp 6208 312
all 6209
all 6210
s 863
* 6212 5
s 6213
= 755 6214
imp 6215 89
all 6216
imp 6217 89
* 1 6214
+ 6219 127
= 17 6220
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 6218 6225
imp 6226 89
imp 6227 89
imp 6211 6228
imp 6229 89
imp 6230 89
imp 273 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
= 5 661
imp 6240 89
imp 3495 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6239 6246
spec 1840 17 2640
spec 6247 5 6248
mp 6126 6249 2640
= 17 661
imp 6251 89
imp 3495 6252
imp 6253 89
imp 6254 89
all 6255
= 652 6214
imp 6257 89
all 6258
imp 6259 89
+ 6219 142
= 17 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 6260 6266
imp 6267 89
imp 6268 89
imp 6211 6269
imp 6270 89
imp 6271 89
imp 273 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
= 184 2505
imp 6281 89
all 6282
imp 6283 89
imp 6284 312
all 6285
all 6286
s 1381
* 6288 5
s 6289
= 755 6290
imp 6291 89
all 6292
imp 6293 89
* 1 6290
+ 6295 127
= 17 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6294 6301
imp 6302 89
imp 6303 89
imp 6287 6304
imp 6305 89
imp 6306 89
imp 273 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
* 653 1
= 5 6316
imp 6317 89
imp 2717 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6315 6323
spec 1840 127 2640
spec 6324 5 6325
mp 6280 6326 2640
= 127 17
* 653 17
= 6329 1
mp 6251 2640 2640
intro 6331
intro 6332
mp 6253 2640 6333
intro 6334
dne 6335
refl 17
law 6337
subst 1871 17 661 6336 6338
= 6329 6316
= 2388 2542
imp 6341 89
all 6342
imp 6343 89
+ 2547 461
= 17 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6344 6350
imp 6351 89
imp 6352 89
imp 2539 6353
imp 6354 89
imp 6355 89
imp 273 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 2717 2097
imp 6364 6365
imp 3752 119
imp 3264 6367
all 6368
spec 6369 5 2640
spec 6366 1 6370
= 127 658
imp 6372 89
imp 5175 6373
mp 5175 2640 2640
intro 6375
intro 6376
mp 6374 2640 6377
intro 6378
dne 6379
mp 5175 6371 6380
mp 3495 2640 2640
intro 6382
intro 6383
mp 6253 2640 6384
intro 6385
dne 6386
mp 3495 6381 6387
refl 658
law 6389
subst 6340 5 1 6388 6390
subst 6330 661 17 6339 6391
mp 6372 2640 2640
intro 6393
intro 6394
mp 6374 2640 6395
intro 6396
dne 6397
subst 3147 658 17 6392 6398
mp 6328 2640 6399
intro 6400
gen 6401
mp 6256 6327 6402
intro 6403
dne 6404
mp 37 2640 6405
intro 6406
gen 6407
mp 6204 6250 6408
intro 6409
dne 6410
intro 6411
intro 6412
gen 6413
gen 6414
intro 6415
gen 6416
mp 6156 6198 6417
mp 2298 6091 6418
intro 6419
= 17 208
imp 6421 89
all 6422
spec 434 5 2640
mp 337 6424 2640
= 17 58
imp 6426 89
imp 862 6427
imp 6428 89
imp 6429 89
all 6430
= 184 653
imp 6432 89
all 6433
imp 6434 89
imp 6435 312
all 6436
all 6437
s 395
* 6439 5
s 6440
= 652 6441
imp 6442 89
all 6443
imp 6444 89
* 1 6441
+ 6446 142
= 17 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
imp 6445 6452
imp 6453 89
imp 6454 89
imp 6438 6455
imp 6456 89
imp 6457 89
imp 273 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
spec 1840 1 2640
spec 1839 5 6467
subst 5416 17 208 2640 2640
mp 6466 6468 6469
spec 2012 1 2640
= 1988 1
subst 1871 17 58 2640 6338
= 1988 64
refl 350
law 6475
subst 6474 127 6 2640 6476
subst 6472 58 17 6473 6477
mp 351 6471 6478
intro 6479
intro 6480
mp 6426 2640 2640
intro 6482
intro 6483
mp 6428 2640 6484
intro 6485
dne 6486
mp 6426 6481 6487
intro 6488
mp 862 2640 2640
intro 6490
intro 6491
mp 6428 2640 6492
intro 6493
dne 6494
mp 862 6489 6495
intro 6496
mp 6429 6497 2640
mp 2014 2640 6498
intro 6499
gen 6500
mp 6431 6470 6501
intro 6502
dne 6503
mp 354 2640 6504
intro 6505
gen 6506
mp 6423 6425 6507
intro 6508
dne 6509
intro 6510
intro 6511
gen 6512
gen 6513
mp 2282 6420 6514
intro 6515
= 128 183
imp 6517 89
all 6518
imp 6519 89
imp 1016 6520
imp 1816 6521
all 6522
imp 2275 6523
all 6524
= 25 0
imp 6526 89
all 6527
imp 6528 89
imp 1012 6529
imp 1803 6530
all 6531
ind 2275
= 70 51
imp 6534 89
all 6535
imp 6536 89
spec 1791 5 2640
mp 1725 6538 2640
subst 1016 1 51 6187 2640
mp 6537 6539 6540
intro 6541
dne 6542
intro 6543
intro 6544
gen 6545
mp 6532 6533 6546
= 5 400
imp 6548 89
imp 2465 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6150 6554
spec 1840 5 2640
spec 6555 1 6556
mp 1816 6557 2640
= 143 395
imp 6559 89
all 6560
imp 6561 89
= 1513 395
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
= 128 395
imp 6568 89
all 6569
imp 6570 89
= 1429 142
imp 6572 89
all 6573
imp 6574 89
imp 725 5184
imp 6575 6576
= 1588 17
imp 6578 89
all 6579
imp 6580 89
= 1588 5
imp 6582 89
all 6583
imp 6584 89
imp 123 6585
imp 6581 6586
all 6587
spec 140 127 2640
spec 6588 17 6589
spec 6577 183 6590
imp 1372 6575
imp 2465 6592
spec 6593 1 2640
mp 1830 6594 2640
= 1513 4896
imp 6596 89
all 6597
imp 6598 89
imp 6599 1517
imp 1517 6599
imp 6601 89
imp 6600 6602
= 59 651
imp 6604 89
all 6605
imp 6606 89
imp 6607 1065
imp 465 6608
all 6609
= 59 653
imp 6611 89
all 6612
imp 6613 89
imp 6614 1065
imp 380 6615
all 6616
* 651 17
= 59 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 380
imp 380 6622
imp 6624 89
imp 6623 6625
imp 6626 89
imp 6617 6627
= 59 863
imp 6629 89
all 6630
imp 6631 89
imp 6632 1065
imp 380 6633
all 6634
= 59 6329
imp 6636 89
all 6637
imp 6638 89
imp 6639 380
imp 380 6639
imp 6641 89
imp 6640 6642
imp 6643 89
imp 6635 6644
all 6645
spec 2271 183 2640
spec 6646 1 6647
spec 6628 127 6648
= 1368 651
imp 6650 89
all 6651
imp 6652 89
mp 2635 2640 2640
intro 6654
intro 6655
mp 2637 2640 6656
intro 6657
dne 6658
spec 2634 1 6659
mp 465 6660 2640
mp 1718 6661 2640
subst 6614 1 142 6662 2640
mp 6653 2640 6663
intro 6664
dne 6665
intro 6666
intro 6667
gen 6668
mp 6610 6649 6669
mp 6600 2640 2640
intro 6671
intro 6672
mp 6603 6670 6673
intro 6674
dne 6675
subst 1372 5 1831 2640 2640
mp 6599 6676 6677
mp 1517 6595 6678
mp 147 6591 6679
spec 117 17 2640
mp 6571 6680 6681
mp 6562 2640 6682
intro 6683
= 183 0
imp 6685 89
imp 207 5184
imp 1372 6687
spec 1761 127 2640
spec 6688 183 6689
mp 6566 6690 2640
nz 17
law 6692
mp 6686 6691 6693
mp 6562 2640 6694
intro 6695
mp 6567 6684 6696
intro 6697
dne 6698
intro 6699
mp 1832 2640 2640
intro 6701
intro 6702
mp 1834 2640 6703
intro 6704
dne 6705
mp 1832 6700 6706
intro 6707
mp 1830 2640 2640
intro 6709
intro 6710
mp 1834 2640 6711
intro 6712
dne 6713
mp 1830 6708 6714
intro 6715
mp 1835 6716 2640
mp 6562 2640 6717
intro 6718
gen 6719
mp 1837 6558 6720
intro 6721
dne 6722
intro 6723
intro 6724
gen 6725
intro 6726
gen 6727
mp 6525 6547 6728
intro 6729
gen 6730
mp 2278 6516 6731
intro 6732
imp 2214 380
imp 380 2214
imp 6735 89
imp 6734 6736
imp 465 1065
imp 380 6738
all 6739
* 127 142
= 59 6741
imp 6742 89
all 6743
imp 6744 89
imp 6745 509
imp 509 6745
imp 6747 89
imp 6746 6748
imp 6749 89
imp 6740 6750
= 59 161
imp 6752 89
all 6753
imp 6754 89
imp 6755 590
imp 590 6755
imp 6757 89
imp 6756 6758
imp 6759 89
imp 2247 6760
all 6761
spec 2259 5 2640
spec 6762 17 6763
spec 6751 1 6764
mp 2263 6765 2640
mp 6734 2640 2640
intro 6767
intro 6768
mp 6737 6766 6769
intro 6770
dne 6771
spec 5894 5 5895
subst 1012 69 4070 6773 2640
mp 2214 6772 6774
intro 6775
mp 2264 2640 6776
= 1 445
refl 69
law 6779
subst 6778 69 4070 6773 6780
= 70 127
imp 6782 89
all 6783
imp 6784 89
= 70 163
imp 6786 89
all 6787
imp 6788 89
imp 6785 6789
spec 361 1 2640
spec 360 5 6791
spec 6790 17 6792
mp 380 6793 2640
subst 1012 4070 69 6781 6794
intro 6795
mp 2265 6777 6796
intro 6797
intro 6798
gen 6799
gen 6800
gen 6801
mp 2272 6733 6802
intro 6803
* 17 51
spec 53 17 2640
= 59 163
imp 6807 89
all 6808
imp 6809 89
imp 509 1776
imp 380 6811
all 6812
imp 6813 89
imp 2232 6814
imp 6815 89
imp 6816 89
imp 97 6817
imp 6818 89
= 55 127
imp 6820 89
all 6821
imp 6822 89
imp 590 1776
imp 509 6824
all 6825
imp 6826 89
imp 6823 6827
imp 6828 89
imp 6829 89
imp 2232 6830
imp 6831 89
= 59 2082
imp 6833 89
all 6834
imp 6835 89
* 142 51
= 59 6837
imp 6838 89
all 6839
imp 6840 89
imp 6836 6841
imp 6755 6842
imp 6832 6843
= 55 142
imp 6845 89
all 6846
imp 6847 89
imp 465 1776
imp 590 6849
all 6850
imp 6851 89
imp 6848 6852
imp 6853 89
imp 6854 89
imp 6823 6855
imp 6856 89
= 59 6805
imp 6858 89
all 6859
imp 6860 89
imp 2209 6861
imp 2214 6862
imp 6857 6863
all 6864
imp 2190 590
imp 465 6866
all 6867
imp 6868 89
imp 2182 6869
imp 6870 89
imp 6871 89
imp 2186 6872
imp 6873 89
imp 2204 2214
imp 2209 6875
imp 6874 6876
all 6877
all 6878
spec 2221 1 2640
spec 2220 5 6880
spec 6879 51 6881
spec 6865 17 6882
spec 6844 1 6883
spec 2243 1 2640
spec 2242 5 6885
mp 2247 6886 2640
mp 6819 6884 6887
= 1464 70
spec 6808 17 2640
= 1 163
refl 70
law 6892
subst 6891 70 1464 5896 6893
mp 6889 6890 6894
intro 6895
mp 6810 6888 6896
mp 2251 6897 2640
subst 1012 6805 17 6806 6898
intro 6899
mp 2252 2640 6900
= 70 142
imp 6902 89
all 6903
imp 6904 89
= 70 1988
imp 6906 89
all 6907
imp 6908 89
imp 6905 6909
spec 360 17 6791
spec 6910 5 6911
mp 509 6912 2640
intro 6913
mp 2253 6901 6914
intro 6915
intro 6916
gen 6917
gen 6918
gen 6919
mp 2260 6804 6920
intro 6921
spec 97 5 2640
mp 2232 2640 6923
spec 97 1 2640
mp 97 2640 6925
spec 2224 1 2640
spec 2223 51 6927
imp 590 2245
spec 6929 1 2640
mp 509 6930 2640
mp 380 6931 2640
mp 1065 6928 6932
intro 6933
intro 6934
gen 6935
mp 2235 6926 6936
intro 6937
mp 2238 6924 6938
intro 6939
intro 6940
gen 6941
gen 6942
mp 2244 6922 6943
intro 6944
spec 92 5 2640
subst 1016 5 1 2640 6946
intro 6947
gen 6948
gen 6949
mp 2225 6945 6950
intro 6951
* 127 605
= 59 6953
imp 6954 89
all 6955
imp 6956 89
= 59 973
imp 6958 89
all 6959
imp 6960 89
* 142 612
= 59 6962
imp 6963 89
all 6964
imp 6965 89
* 142 605
= 59 6967
imp 6968 89
all 6969
imp 6970 89
imp 6971 380
imp 6966 6972
all 6973
imp 6974 89
imp 6961 6975
imp 6976 89
imp 6977 89
imp 6957 6978
imp 6979 89
imp 6980 89
all 6981
* 461 780
= 59 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 1908
all 6988
imp 6989 89
imp 380 6990
imp 6991 89
imp 6992 89
imp 6966 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
* 5 142
spec 2173 6999 2640
spec 6998 5882 7000
= 70 6741
imp 7002 89
all 7003
imp 7004 89
= 350 973
imp 7006 89
all 7007
imp 7008 89
= 350 6953
imp 7010 89
all 7011
imp 7012 89
mp 6977 2640 2640
intro 7014
intro 7015
mp 6979 2640 7016
intro 7017
dne 7018
mp 6974 2640 2640
intro 7020
intro 7021
mp 6976 7019 7022
intro 7023
dne 7024
spec 6973 17 7025
= 2200 2200
spec 7011 461 2640
refl 2200
law 7029
mp 7027 7028 7030
intro 7031
mp 7013 7026 7032
= 2205 2205
spec 7007 142 2640
refl 2205
law 7036
mp 7034 7035 7037
intro 7038
mp 7009 7033 7039
* 142 461
= 350 7041
imp 7042 89
all 7043
imp 7044 89
= 70 7041
imp 7046 89
all 7047
imp 7048 89
imp 1016 1517
imp 2014 7050
all 5130
spec 1020 17 2640
spec 7052 5 7053
spec 7051 6741 7054
= 350 6967
imp 7056 89
all 7057
imp 7058 89
= 350 6962
imp 7060 89
all 7061
imp 7062 89
* 461 612
= 59 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 509
imp 6987 7069
= 70 6967
imp 7071 89
all 7072
imp 7073 89
all 7070
imp 7075 89
imp 7074 7076
= 70 6962
imp 7078 89
all 7079
imp 7080 89
imp 7077 89
imp 7082 89
imp 7081 7083
mp 7082 2640 2640
intro 7085
intro 7086
mp 7084 2640 7087
intro 7088
dne 7089
mp 7075 2640 2640
intro 7091
intro 7092
mp 7077 7090 7093
intro 7094
dne 7095
spec 7070 17 7096
mp 7063 7097 2640
mp 7059 7098 2640
mp 354 7055 7099
* 461 605
= 59 7101
imp 7102 89
all 7103
imp 7104 89
* 461 17
* 7106 1
= 7107 1956
imp 7108 89
all 7109
imp 7110 89
imp 1012 7111
* 4091 1
= 7113 4108
imp 7114 89
all 7115
imp 7116 89
imp 1012 7117
all 7118
spec 2177 127 2640
spec 7119 1 7120
spec 7112 142 7121
= 59 780
imp 7123 89
all 7124
imp 7125 89
imp 2927 2190
imp 7126 7127
= 1368 605
imp 7129 89
all 7130
imp 7131 89
all 7128
imp 7133 89
imp 7132 7134
= 1368 612
imp 7136 89
all 7137
imp 7138 89
imp 7135 89
imp 7140 89
imp 7139 7141
mp 7140 2640 2640
intro 7143
intro 7144
mp 7142 2640 7145
intro 7146
dne 7147
mp 7133 2640 2640
intro 7149
intro 7150
mp 7135 7148 7151
intro 7152
dne 7153
spec 7128 1 7154
* 1988 1
= 7156 6962
imp 7157 89
all 7158
imp 7159 89
imp 7111 1012
imp 1638 7161
imp 2744 89
imp 7117 1012
imp 7163 7164
all 7165
spec 1328 127 2640
spec 7166 1 7167
spec 7162 605 7168
mp 1472 7169 2640
= 1 1988
subst 7171 350 5 2640 6476
mp 7081 2640 2640
intro 7173
intro 7174
mp 7084 2640 7175
intro 7176
dne 7177
subst 6987 5 350 7172 7178
mp 7160 7170 7179
mp 2927 7155 7180
= 7156 6967
imp 7182 89
all 7183
imp 7184 89
spec 7162 461 7168
mp 1472 7186 2640
mp 7074 2640 2640
intro 7188
intro 7189
mp 7077 7090 7190
intro 7191
dne 7192
subst 7068 5 350 7172 7193
mp 7185 7187 7194
mp 2190 7181 7195
mp 465 7122 7196
subst 7105 350 5 2640 7197
mp 7049 7100 7198
mp 7045 2640 7199
intro 7200
gen 7201
mp 1015 7040 7202
intro 7203
dne 7204
mp 7005 2640 7205
intro 7206
gen 7207
mp 6982 7001 7208
intro 7209
dne 7210
mp 2214 2640 7211
intro 7212
= 1 2210
= 1143 0
subst 1719 5 0 2640 5852
spec 49 17 2640
subst 7215 0 5 7216 7217
refl 4070
law 7219
subst 7214 4070 0 7218 7220
spec 102 1 2640
subst 1012 0 4070 7221 7222
mp 2214 2640 7223
intro 7224
mp 4292 7213 7225
intro 7226
dne 7227
intro 7228
intro 7229
intro 7230
gen 7231
gen 7232
gen 7233
gen 7234
gen 7235
mp 2222 6952 7236
intro 7237
* 2082 1
= 7239 161
imp 7240 89
all 7241
imp 7242 89
spec 7241 1 2640
* 2082 5
= 7245 1
* 127 70
* 142 163
= 7248 1513
refl 7247
law 7250
subst 7249 70 5 2640 7251
* 1 2210
= 1 7248
= 7248 1
* 127 1464
* 142 5882
= 7257 1
* 1 445
* 5 2082
= 7260 59
= 1513 5857
spec 66 127 2640
spec 7262 17 7263
refl 7259
law 7265
subst 7261 445 2210 7264 7266
* 1143 17
* 6999 1
* 5 1513
= 7269 7270
spec 85 127 4074
spec 7271 17 7272
* 350 17
* 1988 127
= 7275 1143
spec 7262 1 7263
refl 7274
law 7278
subst 7276 350 1143 7277 7279
= 1 7275
* 142 59
= 7156 7282
* 1956 1
= 7284 3235
all 7285
spec 86 127 2640
spec 7286 1 7287
spec 7283 17 7288
subst 7281 7274 7256 7289 7279
subst 7258 7274 7268 7280 7290
subst 7258 7268 7259 7273 7291
subst 7258 7259 7253 7267 7292
subst 7249 70 1464 5896 7251
subst 7255 7256 7253 7293 7294
subst 7254 7247 7253 7295 7251
* 2210 1
* 6741 5
= 7298 1
* 17 1143
* 127 6999
= 7301 1
* 1464 127
* 5882 1
* 5 350
= 7304 7305
spec 85 17 4074
spec 7306 127 7307
* 70 127
* 163 142
= 7310 5857
refl 7309
law 7312
subst 7311 70 1464 5896 7313
= 1 7310
* 163 1
* 127 59
= 7316 7317
all 7283
spec 86 17 2640
spec 7319 1 7320
spec 7318 127 7321
subst 7315 7309 7300 7322 7313
subst 7302 7309 7303 7314 7323
subst 7302 7303 7253 7308 7324
* 17 350
* 127 1988
= 7327 350
refl 7326
law 7329
subst 7328 350 1143 7277 7330
* 6741 1
* 127 1513
= 7332 7333
spec 7319 127 7320
spec 7334 1 7335
subst 7299 7326 7300 7331 7336
subst 7299 7300 7253 7325 7337
= 7245 64
refl 1320
law 7340
subst 7339 445 2210 7264 7341
subst 7246 7297 7253 7338 7342
subst 7246 7253 7247 7296 7343
subst 7246 7247 163 7252 7344
mp 1321 7244 7345
intro 7346
mp 7243 2640 7347
intro 7348
gen 7349
mp 1011 2640 7350
intro 7351
dne 7352
intro 7353
gen 7354
gen 7355
gen 7356
mp 2178 7238 7357
intro 7358
= 25 17
imp 7360 89
all 7361
imp 7362 89
= 128 127
imp 7364 89
all 7365
imp 7366 89
imp 465 1908
all 7368
imp 7369 89
imp 380 7370
imp 7371 89
imp 7372 89
imp 590 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7367 7378
= 25 142
imp 7380 89
all 7381
imp 7382 89
imp 7383 2168
all 7384
spec 2171 5 2640
spec 7385 5 7386
spec 7379 1 7387
spec 107 5 2640
mp 7363 7388 7389
gen 7390
gen 7391
mp 2174 7359 7392
intro 7393
= 25 395
imp 7395 89
all 7396
imp 7397 89
imp 7398 2168
all 7399
all 7400
imp 2171 7401
all 7402
imp 6529 2168
all 7404
all 7405
ind 2171
imp 509 1847
all 7408
imp 7409 89
imp 92 7410
imp 7411 89
imp 7412 89
imp 380 7413
imp 7414 89
spec 2166 1 2640
= 70 17
imp 7417 89
all 7418
imp 7419 89
imp 509 509
imp 380 7421
all 7422
imp 7423 89
imp 7420 7424
imp 7425 89
imp 7426 89
imp 1012 7427
imp 7428 89
spec 1845 5 2640
mp 6529 7430 2640
subst 1719 5 0 7431 5852
spec 1855 1 2640
subst 7429 0 5 7432 7433
mp 7415 7416 7434
intro 7435
intro 7436
gen 7437
gen 7438
mp 7406 7407 7439
imp 1318 1783
= 1873 17
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 516 7446
imp 7447 89
imp 586 7448
imp 7449 89
imp 7441 7450
imp 7451 89
imp 7452 89
all 7453
spec 1906 1 2640
spec 1905 5 7455
imp 2159 89
all 7457
imp 7458 89
imp 2040 89
all 7460
= 25 461
imp 7462 89
all 7463
imp 7464 89
imp 7465 2168
imp 4436 2168
all 7467
spec 7468 1 2640
spec 7466 17 7469
= 7 651
imp 7471 89
all 7472
imp 7473 89
spec 364 1 2640
spec 363 127 7475
= 128 651
imp 7477 89
all 7478
imp 7479 89
imp 725 201
imp 2139 7481
= 755 5
imp 7483 89
all 7484
imp 7485 89
imp 123 7486
imp 2597 7487
all 7488
spec 140 208 2640
spec 7489 17 7490
spec 7482 395 7491
mp 7449 2640 2640
intro 7493
intro 7494
mp 7451 2640 7495
intro 7496
dne 7497
= 0 17
imp 7499 89
= 2 127
imp 7501 89
all 7502
imp 7503 89
= 0 1
imp 7505 89
imp 7506 341
imp 112 7507
spec 225 0 2640
spec 7508 17 7509
spec 112 17 2640
mp 7504 7510 7511
refl 0
law 7513
subst 206 0 17 2640 7514
mp 1318 2640 7515
intro 7516
mp 7500 7512 7517
mp 586 7498 7518
mp 516 2640 2640
intro 7520
intro 7521
mp 7447 7519 7522
intro 7523
dne 7524
mp 516 7492 7525
mp 7480 7526 2640
mp 7474 7476 7527
mp 460 7470 7528
imp 2190 2024
all 7530
imp 7531 89
imp 590 7532
imp 7533 89
imp 7534 89
imp 465 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
spec 7538 1 2640
= 17 127
imp 1594 7542
+ 1368 127
= 7544 142
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 2081 7549
imp 7550 89
imp 5144 7551
imp 7552 89
imp 7543 7553
imp 7554 89
imp 2190 380
imp 590 7556
all 7557
imp 7558 89
imp 465 7559
imp 7560 89
imp 7561 89
imp 509 7562
imp 7563 89
imp 7564 7537
imp 7555 7565
= 5 142
imp 2744 7567
= 328 605
imp 7569 89
all 7570
imp 7571 89
+ 1639 17
= 7573 461
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 773 7578
imp 7579 89
imp 7572 7580
imp 7581 89
imp 7568 7582
imp 7583 89
imp 2927 380
imp 509 7585
all 7586
imp 7587 89
imp 2190 7588
imp 7589 89
imp 7590 89
imp 380 7591
imp 7592 89
imp 2927 7556
all 7594
imp 7595 89
imp 465 7596
imp 7597 89
imp 7598 89
imp 2190 7599
imp 7600 89
imp 7593 7601
imp 7584 7602
all 7603
imp 2746 2134
= 328 612
imp 7606 89
all 7607
imp 7608 89
+ 3217 17
= 7610 127
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 1096 7615
imp 7616 89
imp 7609 7617
imp 7618 89
imp 7605 7619
imp 7620 89
imp 7126 380
imp 509 7622
all 7623
imp 7624 89
imp 2927 7625
imp 7626 89
imp 7627 89
imp 380 7628
imp 7629 89
imp 7126 1917
all 7631
imp 7632 89
imp 509 7633
imp 7634 89
imp 7635 89
imp 2927 7636
imp 7637 89
imp 7630 7638
imp 7621 7639
all 7640
all 7641
spec 2164 127 2640
spec 7642 17 7643
spec 7604 5 7644
spec 7566 1 7645
mp 2151 7646 2640
mp 2040 7647 2640
mp 2159 7541 7648
intro 7649
mp 7540 2640 7650
intro 7651
gen 7652
mp 7461 7529 7653
intro 7654
dne 7655
mp 7459 2640 7656
intro 7657
gen 7658
mp 7454 7456 7659
intro 7660
dne 7661
mp 2168 2640 7662
intro 7663
subst 7429 0 5 7216 7433
mp 7415 7416 7665
intro 7666
mp 2168 2640 7667
intro 7668
mp 4292 7664 7669
intro 7670
dne 7671
intro 7672
gen 7673
gen 7674
intro 7675
gen 7676
mp 7403 7440 7677
mp 2172 7394 7678
intro 7679
imp 465 7556
all 7681
imp 7682 89
imp 465 7683
imp 7684 89
imp 7685 89
imp 590 7686
imp 7687 89
imp 7688 7537
imp 2190 1908
all 7690
imp 7691 89
imp 380 7692
imp 7693 89
imp 7694 89
imp 465 7695
imp 7696 89
imp 509 7556
all 7698
imp 7699 89
imp 465 7700
imp 7701 89
imp 7702 89
imp 380 7703
imp 7704 89
imp 7697 7705
all 7706
spec 1928 17 2640
spec 7707 127 7708
spec 7689 1 7709
+ 142 1368
= 1966 7711
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
+ 142 4108
+ 461 1639
= 7719 7720
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7564 7688
imp 7727 7728
+ 461 4119
+ 127 3217
= 7730 7731
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 465 7585
all 7739
imp 7740 89
imp 2190 7741
imp 7742 89
imp 7743 89
imp 590 7744
imp 7745 89
imp 7746 7593
imp 7738 7747
all 7748
* 780 5
+ 142 7750
* 780 1
+ 127 7752
= 7751 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 590 7622
all 7761
imp 7762 89
imp 2927 7763
imp 7764 89
imp 7765 89
imp 509 7766
imp 7767 89
imp 7768 7630
imp 7760 7769
all 7770
all 7771
spec 2045 127 2640
spec 7772 5 7773
spec 7749 17 7774
spec 7729 1 7775
imp 1594 1871
+ 1368 5
= 7778 142
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 2091 7783
imp 7784 89
imp 5144 7785
imp 7786 89
imp 7777 7787
imp 7788 89
+ 17 4108
= 7790 7720
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7789 7797
= 1 142
imp 1500 7799
= 1891 461
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 249 7805
imp 7806 89
imp 337 7807
imp 7808 89
imp 7800 7809
imp 7810 89
+ 605 350
= 1944 7812
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7811 7819
all 7820
spec 2132 17 2640
spec 7821 127 7822
spec 7798 5 7823
mp 2151 7824 2640
mp 7718 7776 7825
mp 2040 7826 2640
mp 2032 7710 7827
intro 7828
intro 7829
gen 7830
gen 7831
gen 7832
gen 7833
mp 2165 7680 7834
intro 7835
imp 1318 206
+ 163 1
= 7838 142
imp 7839 89
imp 2050 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 586 7845
imp 7846 89
imp 7837 7847
imp 7848 89
imp 7849 89
all 7850
= 1857 461
imp 7852 89
imp 516 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 337 7858
imp 7859 89
imp 2068 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
spec 2076 17 2640
spec 7865 5 7866
+ 461 1513
= 1989 7868
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
spec 7873 1 2640
+ 5 70
* 17 0
+ 127 7878
= 7877 7879
spec 2124 0 2640
= 1944 1
+ 163 17
= 7883 1
* 127 0
+ 142 7885
= 1 7886
= 7886 1
+ 127 0
add0 127
law 7890
= 7886 143
mul0 17
law 7893
refl 7879
law 7895
subst 7892 7878 0 7894 7896
subst 7888 7889 127 7891 7897
subst 7887 7879 127 7898 7896
= 5 127
imp 1318 7900
+ 350 17
= 7902 142
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 830 7907
imp 7908 89
imp 586 7909
imp 7910 89
imp 7901 7911
imp 7912 89
= 162 461
imp 7914 89
imp 2091 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 456 7920
imp 7921 89
imp 1726 7922
imp 7923 89
imp 1435 7799
+ 1513 5
= 7926 461
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 2050 7931
imp 7932 89
imp 456 7933
imp 7934 89
imp 7925 7935
imp 7936 89
imp 7937 7839
imp 7924 7938
= 7 605
imp 7940 89
all 7941
imp 7942 89
+ 7106 1
= 7944 605
imp 7945 89
imp 7943 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 5144 7951
imp 7952 89
imp 1657 7953
imp 7954 89
imp 1594 2632
= 7778 605
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 2091 7961
imp 7962 89
imp 5144 7963
imp 7964 89
imp 7956 7965
imp 7966 89
imp 7967 2093
imp 7955 7968
all 7969
= 2051 612
imp 7971 89
imp 2050 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 586 7977
imp 7978 89
imp 1502 7979
imp 7980 89
imp 1318 4194
= 1873 612
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 516 7987
imp 7988 89
imp 586 7989
imp 7990 89
imp 7982 7991
imp 7992 89
= 1857 605
imp 7993 7994
imp 7981 7995
all 7996
all 7997
spec 2120 127 2640
spec 7998 17 7999
spec 7970 1 8000
spec 7939 5 8001
mp 7849 8002 2640
mp 7913 8003 2640
subst 7884 127 7879 7899 8004
+ 1464 5
= 1 7883
= 7883 42
refl 1891
law 8009
subst 8008 70 1464 5896 8010
subst 8007 1891 8006 8011 8010
+ 5 1464
spec 5822 1464 5823
= 1944 25
refl 7877
law 8016
subst 8015 70 1464 5896 8017
subst 7882 8013 8006 8014 8018
subst 7882 8006 1891 8012 8019
subst 7882 1891 7879 8005 8020
mp 7880 7881 8021
intro 8022
mp 2126 7876 8023
intro 8024
mp 7875 2640 8025
intro 8026
gen 8027
mp 7851 7867 8028
intro 8029
dne 8030
intro 8031
gen 8032
gen 8033
gen 8034
mp 2133 7836 8035
intro 8036
+ 2082 1
= 8038 461
imp 8039 89
imp 2091 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 456 8045
imp 8046 89
imp 1436 8047
imp 8048 89
imp 7937 2055
imp 8049 8050
imp 456 8051
imp 7967 2096
imp 7955 8053
imp 5144 8054
all 8055
imp 7994 89
imp 516 8057
imp 8058 89
imp 7993 8059
imp 7981 8060
imp 586 8061
all 8062
all 8063
spec 2114 127 2640
spec 8064 17 8065
spec 8056 5 8066
spec 8052 1 8067
mp 586 8068 7518
mp 2062 8069 2640
mp 1884 8070 2640
mp 1858 2640 2640
intro 8072
intro 8073
mp 1860 8071 8074
intro 8075
dne 8076
mp 1858 2640 8077
intro 8078
= 538 1
mp 1872 2640 2640
intro 8081
intro 8082
mp 1883 2640 8083
intro 8084
dne 8085
mp 1318 8086 2640
spec 3 1 2640
= 538 13
= 445 1
* 0 5
spec 49 5 2640
= 445 1464
subst 8093 17 0 2640 6780
subst 8090 8091 0 8092 8094
refl 1857
law 8096
subst 8089 69 0 8095 8097
subst 8080 2 1 8088 8098
subst 8080 1 127 8087 8099
mp 1858 2640 8100
intro 8101
mp 1319 8079 8102
intro 8103
dne 8104
intro 8105
intro 8106
gen 8107
gen 8108
gen 8109
gen 8110
mp 2121 8037 8111
intro 8112
mp 2059 2640 2640
intro 8114
intro 8115
mp 2061 2640 8116
intro 8117
dne 8118
mp 586 8119 2640
= 538 142
imp 8121 89
imp 2139 8122
imp 8123 89
= 2140 461
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 2139 8129
imp 8130 89
imp 2081 8126
imp 8132 89
+ 4652 1
= 8134 605
imp 8135 89
imp 7943 8136
imp 8137 89
= 127 1
imp 2134 89
imp 8139 8140
+ 2082 5
= 8142 461
imp 8143 89
imp 604 8144
imp 8145 89
= 755 605
imp 8147 89
all 8148
imp 8149 89
+ 4652 17
= 8151 605
imp 8152 89
imp 8150 8153
imp 8154 89
+ 1956 1
= 8156 605
imp 8157 89
imp 7943 8158
imp 8159 89
= 142 5
imp 8161 2098
imp 8162 89
imp 8160 8163
imp 8155 8164
= 652 612
imp 8166 89
all 8167
imp 8168 89
+ 4655 127
= 8170 612
imp 8171 89
imp 8169 8172
imp 8173 89
= 7 612
imp 8175 89
all 8176
imp 8177 89
+ 4108 1
= 8179 612
imp 8180 89
imp 8178 8181
imp 8182 89
imp 8139 89
imp 4932 8184
imp 8185 89
imp 8183 8186
imp 8174 8187
all 8188
= 755 780
imp 8190 89
all 8191
imp 8192 89
* 612 605
+ 8194 17
= 8195 780
imp 8196 89
imp 8193 8197
imp 8198 89
= 7 780
imp 8200 89
all 8201
imp 8202 89
+ 4119 1
= 8204 780
imp 8205 89
imp 8203 8206
imp 8207 89
= 605 5
imp 8209 2098
imp 8210 89
imp 8208 8211
imp 8199 8212
all 8213
all 8214
= 755 813
imp 8216 89
all 8217
imp 8218 89
* 780 127
+ 8220 17
= 8221 813
imp 8222 89
imp 8219 8223
imp 8224 89
= 7 813
imp 8226 89
all 8227
imp 8228 89
+ 7750 1
= 8230 813
imp 8231 89
imp 8229 8232
imp 8233 89
imp 8234 2100
imp 8225 8235
all 8236
all 8237
all 8238
= 2083 1334
imp 8240 89
imp 2081 8241
imp 8242 89
= 2092 1334
imp 8244 89
imp 2091 8245
imp 8246 89
imp 8247 2100
imp 8243 8248
all 8249
all 8250
all 8251
all 8252
spec 2107 461 2640
spec 8253 142 8254
spec 8239 127 8255
spec 8215 5 8256
spec 8189 1 8257
spec 8165 17 8258
mp 8146 8259 2640
mp 8133 8260 2640
mp 2134 2640 2640
intro 8262
intro 8263
mp 8141 8261 8264
intro 8265
dne 8266
subst 8138 5 17 8267 2640
intro 8268
mp 2081 2640 2640
mp 8125 8270 2640
intro 8271
mp 8133 8269 8272
mp 2087 2640 8273
intro 8274
gen 8275
mp 8127 2640 8276
intro 8277
dne 8278
intro 8279
mp 8128 2640 2640
intro 8281
intro 8282
mp 8130 2640 8283
intro 8284
dne 8285
mp 8128 8280 8286
intro 8287
mp 2139 2640 2640
intro 8289
intro 8290
mp 8130 2640 8291
intro 8292
dne 8293
mp 2139 8288 8294
intro 8295
imp 1435 7567
imp 456 8131
imp 8298 89
imp 8297 8299
mp 8298 2640 2640
intro 8301
intro 8302
mp 8300 2640 8303
intro 8304
dne 8305
mp 456 8306 2640
mp 8131 8296 8307
intro 8308
mp 2052 2640 2640
intro 8310
intro 8311
mp 2054 2640 8312
intro 8313
dne 8314
mp 2052 8309 8315
intro 8316
mp 2050 2640 2640
intro 8318
intro 8319
mp 2054 2640 8320
intro 8321
dne 8322
mp 2050 8317 8323
intro 8324
mp 2055 8325 2640
mp 8124 2640 8326
intro 8327
gen 8328
mp 2057 8120 8329
intro 8330
dne 8331
intro 8332
intro 8333
intro 8334
gen 8335
gen 8336
gen 8337
gen 8338
mp 2115 8113 8339
intro 8340
= 461 208
imp 8342 89
all 8343
spec 434 142 2640
= 328 395
imp 8346 89
all 8347
imp 8348 89
= 328 651
imp 8350 89
all 8351
imp 8352 89
= 652 5
imp 8354 89
all 8355
imp 8356 89
imp 8357 341
imp 8353 8358
spec 5098 183 5099
spec 8359 142 8360
imp 112 332
spec 190 0 2640
spec 8362 17 8363
mp 7504 8364 7511
mp 8349 8361 8365
intro 8270
intro 8367
mp 2086 2640 8368
intro 8369
dne 8370
mp 2081 8366 8371
mp 5144 8345 8372
= 142 17
imp 1695 89
imp 8374 8375
imp 8376 89
= 652 6
imp 8378 89
all 8379
imp 8380 89
* 208 142
+ 8382 127
= 8383 605
imp 8384 89
imp 8381 8385
imp 8386 89
* 208 17
+ 8388 5
= 8389 605
imp 8390 89
imp 188 8391
imp 8392 89
= 128 461
imp 8394 89
all 8395
imp 8396 89
= 1429 127
imp 8398 89
all 8399
imp 8400 89
= 8 605
imp 8402 89
all 8403
imp 8404 89
imp 8405 4883
imp 6585 8406
spec 229 142 2640
spec 8407 17 8408
= 755 183
imp 8410 89
all 8411
imp 8412 89
* 6 127
+ 8414 17
= 8415 612
+ 58 142
= 8417 612
imp 8418 460
imp 8416 8419
imp 8413 8420
= 652 395
imp 8422 89
all 8423
imp 8424 89
+ 293 127
= 8426 780
+ 1831 461
= 8428 780
imp 8429 219
imp 8427 8430
imp 8425 8431
all 8432
= 2388 651
imp 8434 89
all 8435
imp 8436 89
+ 4896 142
= 8438 813
= 677 813
imp 8440 219
imp 8439 8441
imp 8437 8442
all 8443
all 8444
= 659 1334
= 662 1334
imp 8447 219
imp 8446 8448
imp 657 8449
all 8450
all 8451
all 8452
= 659 1596
= 662 1596
imp 8455 219
imp 8454 8456
imp 657 8457
all 8458
all 8459
all 8460
all 8461
spec 671 605 2640
spec 8462 1 8463
spec 8453 5 8464
spec 8445 127 8465
spec 8433 17 8466
spec 8421 142 8467
mp 188 8468 2640
mp 8390 8469 2640
mp 8384 8470 2640
mp 8401 8409 8471
= 2388 183
imp 8473 89
all 8474
imp 8475 89
* 6 461
+ 8477 142
= 8478 612
+ 58 17
= 8480 612
imp 8481 8405
imp 8479 8482
imp 8476 8483
= 3098 395
imp 8485 89
all 8486
imp 8487 89
+ 293 461
= 8489 780
+ 1831 127
= 8491 780
imp 8492 219
imp 8490 8493
imp 8488 8494
all 8495
= 2368 651
imp 8497 89
all 8498
imp 8499 89
+ 4896 605
= 8501 813
imp 8502 8441
imp 8500 8503
all 8504
all 8505
spec 8453 127 8464
spec 8506 5 8507
spec 8496 142 8508
spec 8484 17 8509
mp 8381 8510 2640
mp 8384 8511 2640
mp 8390 8512 2640
mp 8397 8472 8513
mp 8374 2640 8514
+ 8382 5
= 8383 8516
= 4925 42
imp 8518 8374
spec 4934 5 4935
spec 8519 8382 8520
= 8478 1
= 8415 8480
subst 2632 142 17 8514 4950
refl 8389
law 8525
subst 8523 17 142 8524 8526
= 1 8415
subst 8528 8389 605 2640 8526
subst 4731 8389 8516 8527 8529
subst 8522 605 8516 8530 2640
mp 8517 8521 8531
mp 1695 8515 8532
intro 8533
intro 8534
mp 8390 2640 2640
intro 8536
intro 8537
mp 8392 2640 8538
intro 8539
dne 8540
mp 8390 8535 8541
intro 8542
mp 188 2640 2640
intro 8544
intro 8545
mp 8392 2640 8546
intro 8547
dne 8548
mp 188 8543 8549
intro 8550
+ 1143 17
= 8552 612
imp 8553 89
imp 7486 8554
imp 8555 89
subst 8556 461 208 2640 2640
mp 8393 8551 8557
intro 8558
mp 8384 2640 2640
intro 8560
intro 8561
mp 8386 2640 8562
intro 8563
dne 8564
mp 8384 8559 8565
intro 8566
mp 8381 2640 2640
intro 8568
intro 8569
mp 8386 2640 8570
intro 8571
dne 8572
mp 8381 8567 8573
intro 8574
+ 4100 142
= 8576 612
imp 8577 89
imp 2684 8578
imp 8579 89
subst 8580 461 208 2640 2640
mp 8387 8575 8581
mp 8377 2640 8582
intro 8583
gen 8584
mp 8344 8373 8585
intro 8586
dne 8587
intro 8588
intro 8589
gen 8590
gen 8591
gen 8592
gen 8593
gen 8594
gen 8595
mp 2108 8341 8596
intro 8597
= 1857 142
imp 8599 89
imp 516 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 341 8608
spec 1869 5 2640
spec 8609 1 8610
spec 7508 1 7509
spec 112 1 2640
mp 112 8612 8613
subst 206 0 1 2640 7514
mp 206 2640 8615
intro 8616
mp 7506 8614 8617
mp 341 8611 8618
imp 7851 89
imp 1435 206
imp 2096 89
all 8622
imp 8623 89
imp 456 8624
imp 8625 89
imp 8621 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
spec 8629 5 2640
imp 2055 8049
imp 2096 7955
all 8634
imp 8059 7981
all 8636
all 8637
spec 2066 127 2640
spec 8638 17 8639
spec 8635 5 8640
spec 8633 1 8641
mp 1861 8642 2640
mp 2062 8632 8643
intro 8644
mp 8631 2640 8645
intro 8646
gen 8647
mp 1863 2640 8648
intro 8649
dne 8650
mp 8620 2640 8651
intro 8652
gen 8653
mp 1866 8619 8654
intro 8655
dne 8656
mp 2075 2640 8657
intro 8658
imp 206 1553
* 5 0
+ 8661 1
= 8662 17
imp 8663 89
imp 249 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 341 8669
imp 8670 89
imp 8660 8671
imp 8672 89
spec 2073 0 2640
intro 7514
mp 8660 2640 8675
imp 341 7506
spec 204 0 2640
spec 8677 1 8678
mp 341 8679 2640
subst 1783 1 0 2640 6189
mp 7505 8680 8681
intro 8682
dne 8683
intro 8684
mp 8670 8676 8685
intro 8686
mp 8673 8674 8687
intro 8688
mp 2075 2640 8689
intro 8690
mp 207 8659 8691
intro 8692
dne 8693
gen 8694
gen 8695
mp 2077 8598 8696
intro 8697
spec 8677 17 8678
= 328 183
imp 8700 89
all 8701
imp 8702 89
imp 201 341
imp 8703 8704
spec 5098 208 5099
spec 8705 17 8706
spec 8362 1 8363
mp 112 8708 8613
mp 332 8707 8709
mp 1860 2640 7522
intro 8711
dne 8712
mp 516 8710 8713
mp 586 8699 8714
subst 1871 17 0 2640 6338
mp 7499 8715 8716
intro 8717
dne 8718
intro 8719
mp 1502 2640 8720
spec 2056 1 2640
mp 1861 8722 2640
intro 8723
intro 8724
mp 2059 8721 8725
intro 8726
intro 8727
gen 8728
gen 8729
gen 8730
gen 8731
mp 2067 8698 8732
intro 8733
+ 127 69
+ 0 70
= 8735 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
spec 1954 1 2640
spec 1953 5 8744
+ 142 69
= 8746 8736
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
+ 142 70
= 8735 8754
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
+ 142 163
+ 461 350
= 8762 8763
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
+ 461 163
+ 17 350
= 8771 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
= 8762 8772
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8779 8786
imp 8770 8787
+ 461 1988
= 8789 1999
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
= 8789 1990
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 1997 8803
imp 8796 8804
all 8805
spec 1986 1 2640
spec 1985 5 8807
spec 8806 17 8808
spec 8788 0 8809
+ 127 70
= 8746 8811
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
= 1944 8763
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8779 8825
spec 2009 1 2640
spec 2008 17 8827
spec 8826 5 8828
= 70 461
imp 8830 89
all 8831
imp 8832 89
+ 461 4108
+ 17 1639
= 8834 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 8779
imp 8833 8843
= 350 605
imp 8845 89
all 8846
imp 8847 89
+ 127 4119
+ 17 3217
= 8849 8850
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 1997
imp 8848 8858
all 8859
spec 2019 1 2640
spec 2018 127 8861
spec 8860 17 8862
spec 8844 5 8863
mp 2029 2640 2640
intro 8865
intro 8866
mp 2031 2640 8867
intro 8868
dne 8869
mp 590 2640 2640
intro 8871
intro 8872
mp 2028 8870 8873
intro 8874
dne 8875
mp 590 8864 8876
mp 1965 8877 2640
mp 8818 8829 8878
mp 8761 8810 8879
spec 2022 1 2640
spec 2021 17 8881
mp 509 2640 2640
intro 8883
intro 8884
mp 2031 2640 8885
intro 8886
dne 8887
mp 509 8882 8888
mp 8753 8880 8889
mp 8743 8745 8890
mp 380 2640 8891
mp 590 2640 8876
imp 2190 509
imp 465 8894
all 8895
imp 8896 89
imp 8833 8897
imp 8898 89
imp 8899 89
imp 6905 8900
mp 8899 2640 2640
intro 8902
intro 8903
mp 8901 2640 8904
intro 8905
dne 8906
mp 8896 2640 2640
intro 8908
intro 8909
mp 8898 8907 8910
intro 8911
dne 8912
spec 8895 1 8913
+ 461 69
= 8915 8736
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
spec 1953 127 8744
= 8915 8754
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
+ 605 163
= 8931 8763
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
= 8931 8772
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8779 8945
imp 8938 8946
+ 612 1988
= 8948 1999
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
= 8948 1990
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 1997 8962
imp 8955 8963
all 8964
spec 1985 127 8807
spec 8965 17 8966
spec 8947 0 8967
+ 461 70
= 8746 8969
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
spec 8826 127 8828
= 70 605
imp 8978 89
all 8979
imp 8980 89
= 7730 8850
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 8779
imp 8981 8989
= 350 612
imp 8991 89
all 8992
imp 8993 89
+ 127 7750
+ 17 7752
= 8995 8996
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 9003 1997
imp 8994 9004
all 9005
spec 2018 142 8861
spec 9006 17 9007
spec 8990 127 9008
mp 465 9009 2640
+ 142 1639
= 8834 9011
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
+ 605 4119
= 9019 8850
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
+ 17 4119
+ 605 3217
= 9027 9028
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9026 9035
+ 17 7750
= 9037 7753
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 9003 9044
all 9045
spec 2009 142 2640
spec 9046 127 9047
spec 9036 17 9048
mp 9018 9049 2640
mp 7727 9010 9050
mp 8976 8977 9051
mp 8930 8968 9052
mp 509 8882 2640
mp 8753 9053 9054
mp 8922 8923 9055
mp 590 8914 9056
mp 465 9057 2640
intro 9058
intro 9059
gen 9060
mp 2034 8893 9061
intro 9062
mp 2037 8892 9063
intro 9064
intro 9065
intro 9066
gen 9067
gen 9068
gen 9069
gen 9070
mp 2046 8734 9071
intro 9072
+ 0 1513
= 1989 9074
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
+ 17 7885
= 9082 1945
imp 9083 89
all 9084
imp 9085 89
spec 9079 0 2640
+ 5 7878
= 9088 8736
spec 9084 1 2640
= 9082 1
= 163 1
+ 0 163
= 1 9093
= 9093 1
+ 0 1464
spec 3 1464 2640
= 9093 2
refl 8736
law 9099
subst 9098 70 1464 5896 9100
subst 9095 9096 1464 9097 9101
subst 9094 8736 1464 9102 9100
subst 9092 1464 8736 9103 5896
subst 6891 70 5 2640 6893
subst 2097 70 8736 9104 9105
= 9082 25
refl 9088
law 9108
subst 9107 7878 0 7894 9109
subst 9091 5828 5 5833 9110
subst 9091 5 8736 9106 9111
mp 9089 9090 9112
intro 9113
mp 9086 9087 9114
intro 9115
mp 9081 2640 9116
intro 9117
gen 9118
mp 1011 2640 9119
intro 9120
dne 9121
intro 9122
gen 9123
gen 9124
mp 2023 9073 9125
intro 9126
+ 127 1639
= 7719 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
+ 142 3217
= 7730 9136
imp 9137 89
all 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
+ 605 7750
+ 461 7752
= 9144 9145
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
* 612 445
+ 461 9153
= 9154 9136
imp 9155 89
all 9156
imp 9157 89
spec 9150 69 2640
+ 142 3238
* 605 70
+ 127 9161
= 9160 9162
spec 9156 70 2640
= 9154 1
* 4091 5
+ 142 9166
* 612 127
* 9168 17
+ 461 9169
= 9170 1
+ 461 4091
= 9172 1
= 7719 1
+ 127 7113
* 9168 5
+ 142 9176
= 9177 1
* 17 605
* 1 9179
+ 9180 127
* 612 163
+ 142 9182
= 1 9183
= 9183 1
+ 127 9180
spec 5755 9180 5756
= 9183 143
= 9182 1
* 605 1464
* 612 5882
= 9191 1
* 1 4091
* 5 9168
= 9194 59
* 1 612
= 3217 9196
spec 66 605 2640
spec 9197 17 9198
refl 9193
law 9200
subst 9195 4091 9179 9199 9201
* 4077 17
* 940 1
* 5 3217
= 9204 9205
spec 85 605 4074
spec 9206 17 9207
* 1639 17
* 4119 127
= 9210 1143
spec 9197 1 9198
refl 9209
law 9213
subst 9211 1639 4077 9212 9214
= 1 9210
* 7750 1
* 780 59
= 9217 9218
all 9219
spec 86 605 2640
spec 9220 1 9221
spec 4122 17 9222
subst 9216 9209 9190 9223 9214
subst 9192 9209 9203 9215 9224
subst 9192 9203 9193 9208 9225
subst 9192 9193 9180 9202 9226
= 9182 3217
refl 9161
law 9229
subst 9228 70 1464 5896 9230
subst 9189 9190 9180 9227 9231
refl 9162
law 9233
subst 9188 9161 9180 9232 9234
subst 9185 9186 9181 9187 9235
subst 9184 9162 9181 9236 9234
= 9177 143
= 9176 1
* 9179 1
* 127 612
* 9241 5
= 9242 1
* 17 4077
* 127 940
= 9245 1
* 1464 605
spec 7306 605 7307
* 163 612
= 9249 9196
refl 3496
law 9251
subst 9250 70 1464 5896 9252
= 1 9249
spec 7318 605 7321
subst 9254 3496 9244 9255 9252
subst 9246 3496 9247 9253 9256
subst 9246 9247 9180 9248 9257
* 17 1639
* 127 4119
= 9260 350
refl 9259
law 9262
subst 9261 1639 4077 9212 9263
* 9241 1
* 127 3217
= 9265 9266
spec 7319 605 7320
spec 9267 1 9268
subst 9243 9259 9244 9264 9269
subst 9243 9244 9180 9258 9270
= 9176 64
refl 7113
law 9273
subst 9272 4091 9179 9199 9274
subst 9239 9240 9180 9271 9275
refl 9175
law 9277
subst 9238 7113 9180 9276 9278
subst 9178 9186 9181 9187 9279
subst 9178 9181 9162 9237 9280
+ 142 64
= 7719 9282
= 1 9168
refl 4091
law 9285
subst 9284 4091 461 2640 9286
refl 1958
law 9288
subst 9283 461 4091 9287 9289
subst 9174 9175 9162 9281 9290
subst 9173 1958 9162 9291 2640
+ 461 1464
= 9170 9293
refl 9167
law 9295
subst 9294 4091 461 2640 9296
subst 9171 1957 9162 9292 9297
* 5 9179
+ 9299 142
= 1 9170
+ 142 9299
spec 5953 9299 5954
= 9170 1429
= 9169 1
* 9179 5
* 9241 17
= 9307 1
* 17 1022
* 17 612
* 127 9310
= 9311 1
* 4070 605
= 7297 7326
all 7318
spec 86 5 2640
spec 9315 17 9316
spec 9314 605 9317
* 445 612
= 9319 9196
refl 4066
law 9321
subst 9320 69 4070 6773 9322
= 1 9319
= 1320 7247
spec 7319 5 7320
spec 9325 605 9326
subst 9324 4066 9309 9327 9322
subst 9312 4066 9313 9323 9328
subst 9312 9313 9299 9318 9329
* 17 4108
* 612 17
* 127 9332
= 9333 350
spec 9197 5 9198
refl 9331
law 9336
subst 9334 4108 1022 9335 9337
spec 9267 5 9268
subst 9308 9331 9309 9338 9339
subst 9308 9309 9299 9330 9340
= 9169 1464
refl 9166
law 9343
subst 9342 4091 9179 9199 9344
subst 9305 9306 9299 9341 9345
subst 9304 9166 9299 9346 9296
subst 9171 9302 9300 9303 9347
subst 9301 9167 9300 9348 9296
= 9154 1429
= 9153 1
* 612 2210
= 9352 1
* 17 9168
= 9354 70
refl 4092
law 9356
subst 9355 4091 9179 9199 9357
* 1022 17
* 9310 1
* 17 3217
= 9360 9361
spec 9315 605 9316
spec 9362 17 9363
* 9332 127
= 9365 1143
refl 4109
law 9367
subst 9366 4108 1022 9335 9368
= 1 9365
* 9332 1
* 612 70
= 9371 9372
spec 9220 5 9221
spec 9373 17 9374
subst 9370 4109 4088 9375 9368
subst 9353 4109 9359 9369 9376
subst 9353 9359 4092 9364 9377
subst 9353 4092 9299 9358 9378
= 9153 3217
refl 3238
law 9381
subst 9380 69 4070 6773 9382
subst 9351 4088 9299 9379 9383
refl 9160
law 9385
subst 9350 3238 9299 9384 9386
subst 9165 9302 9300 9303 9387
subst 9165 9300 9167 9349 9388
subst 9165 9167 9162 9298 9389
mp 9163 9164 9390
intro 9391
mp 9158 9159 9392
intro 9393
mp 9152 2640 9394
intro 9395
gen 9396
mp 1961 2640 9397
intro 9398
dne 9399
mp 9143 2640 9400
intro 9401
gen 9402
mp 1964 2640 9403
intro 9404
dne 9405
mp 9135 2640 9406
intro 9407
gen 9408
mp 2013 2640 9409
intro 9410
dne 9411
intro 9412
intro 9413
gen 9414
gen 9415
gen 9416
gen 9417
mp 2020 9127 9418
intro 9419
spec 7725 1 2640
= 1990 1989
spec 7713 5 2640
+ 142 7106
= 1 9424
refl 1989
law 9426
subst 9425 1989 1990 2640 9427
mp 9422 9423 9428
intro 9429
mp 7715 9421 9430
intro 9431
mp 7727 2640 9432
intro 9433
gen 9434
mp 1993 2640 9435
intro 9436
dne 9437
mp 7718 2640 9438
intro 9439
gen 9440
mp 1996 2640 9441
intro 9442
dne 9443
intro 9444
gen 9445
gen 9446
gen 9447
mp 2010 9420 9448
intro 9449
= 8834 9128
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
= 9019 9136
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
+ 612 7750
= 9465 9145
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
* 813 5
+ 780 9473
+ 605 2918
= 9474 9475
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
* 780 148
+ 612 9483
= 9484 9145
imp 9485 89
all 9486
imp 9487 89
spec 9480 150 2640
* 612 150
+ 605 9490
* 612 25
+ 142 9492
= 9491 9493
spec 9486 25 2640
= 9484 1
+ 605 9168
+ 9497 4119
* 780 142
+ 612 9499
* 780 17
+ 9500 9501
= 9502 1
+ 461 9332
+ 9504 4119
+ 605 8220
+ 9506 9501
= 9507 1
+ 7730 9332
+ 605 9501
+ 9510 8220
= 9511 1
+ 9136 9332
+ 461 7750
+ 9514 8220
= 9515 1
+ 9310 142
+ 9196 9517
* 780 150
+ 461 9519
= 1 9520
= 9520 1
+ 9196 9310
+ 142 9523
* 127 780
+ 1097 9525
+ 461 9526
= 9527 1
+ 142 9310
+ 9196 9529
+ 461 9525
+ 1097 9531
+ 1097 1
= 9532 9533
spec 5953 9310 5954
refl 9530
law 9536
subst 9534 9529 9517 9535 9537
+ 461 9533
+ 1097 1429
= 9539 9540
+ 605 8
+ 5 1588
= 9542 9543
all 9544
spec 34 142 2640
spec 9545 9196 9546
spec 9541 9310 9547
subst 9528 9530 9518 9538 9548
= 9520 1429
= 9519 1
* 612 42
* 780 5730
= 9553 1
+ 3217 9332
+ 7750 8220
= 9556 1
+ 9196 9332
+ 1097 8220
= 9559 9533
* 1 780
= 7752 9561
spec 66 612 2640
spec 9562 17 9563
refl 9558
law 9565
subst 9560 9332 9310 9564 9566
+ 1 8220
= 9556 9568
spec 9562 1 9563
refl 9555
law 9571
subst 9569 3217 9196 9570 9572
subst 9557 9558 9523 9567 9573
* 780 8
+ 7750 7752
= 9575 9576
* 813 8
+ 9473 2918
= 9578 9579
all 9580
spec 74 612 2640
spec 9581 1 9582
spec 9577 17 9583
subst 9554 9555 9523 9574 9584
= 9519 7752
+ 1 127
= 128 9587
spec 15 17 2640
spec 9588 1 9589
refl 9492
law 9591
subst 9586 25 42 9590 9592
subst 9551 9552 9523 9585 9593
refl 9493
law 9595
subst 9550 9492 9523 9594 9596
subst 9522 9524 9518 9549 9597
subst 9521 9493 9518 9598 9596
+ 9196 142
+ 9600 9310
+ 1097 461
+ 9602 9525
= 9603 1
+ 9602 1
= 9605 9540
* 17 813
+ 9607 5
+ 9608 1
+ 9607 8
= 9609 9610
all 9611
spec 23 9196 2640
spec 9612 142 9613
spec 9606 9310 9614
subst 9604 9530 9518 9538 9615
+ 9600 9332
+ 9602 8220
= 9618 9605
refl 9617
law 9620
subst 9619 9332 9310 9564 9621
= 9515 9568
= 9514 1
+ 142 9196
spec 5953 9196 5954
= 9514 1429
refl 9136
law 9628
subst 9627 3217 9196 9570 9629
subst 9624 9625 9600 9626 9630
refl 9513
law 9632
subst 9623 9136 9600 9631 9633
subst 9516 9617 9601 9622 9634
subst 9516 9601 9518 9616 9635
subst 9516 9518 9493 9599 9636
= 9511 9568
refl 9509
law 9639
subst 9638 7730 9136 2640 9640
subst 9512 9513 9493 9637 9641
+ 9310 461
+ 940 9643
= 1 9511
+ 940 461
+ 9646 9310
* 17 780
+ 9648 605
+ 9649 9525
= 9650 1
+ 461 9310
+ 940 9652
+ 605 9525
+ 9648 9654
+ 9648 1
= 9655 9656
+ 1 605
= 1588 9658
spec 15 461 2640
spec 9659 9310 9660
refl 9653
law 9662
subst 9657 9652 9643 9661 9663
+ 9649 1
+ 9648 1588
= 9665 9666
* 127 813
+ 9668 5
+ 9669 1
+ 9668 8
= 9670 9671
all 9672
spec 23 940 2640
spec 9673 461 9674
spec 9667 9310 9675
subst 9651 9653 9644 9664 9676
+ 9646 9332
+ 9649 8220
= 9679 9665
refl 9678
law 9681
subst 9680 9332 9310 9564 9682
= 9510 1
+ 461 940
spec 9659 940 9660
= 9510 1588
spec 9562 5 9563
refl 7730
law 9689
subst 9687 4119 940 9688 9690
subst 9684 9685 9646 9686 9691
subst 9638 7730 9646 9692 9640
subst 9512 9678 9647 9683 9693
subst 9512 9647 9644 9677 9694
subst 9645 9509 9644 9695 9640
+ 9643 940
+ 9525 605
+ 9698 9648
= 9699 1
+ 9310 9646
+ 9525 9656
+ 9525 1
+ 9648 9703
= 9702 9704
* 142 813
+ 9706 8
+ 9706 1
+ 5 9708
= 9707 9709
all 9710
spec 34 9310 2640
spec 9711 940 9712
spec 9705 461 9713
+ 9310 9685
+ 605 9648
+ 9525 9716
= 9717 9703
refl 9715
law 9719
subst 9718 9685 9646 9686 9720
+ 9698 1
+ 9525 1588
= 9722 9723
+ 9706 5
+ 9725 1
= 9726 9707
all 9727
spec 23 9310 2640
spec 9728 461 9729
spec 9724 940 9730
subst 9700 9715 9701 9721 9731
subst 9700 9701 9644 9714 9732
+ 9643 4119
+ 9698 9501
= 9735 9722
refl 9734
law 9737
subst 9736 4119 940 9688 9738
+ 1 9501
= 9507 9740
= 9506 1
= 9506 1588
refl 9504
law 9744
subst 9743 9332 9310 9564 9745
subst 9742 9652 9643 9661 9746
refl 9505
law 9748
subst 9741 9504 9643 9747 9749
subst 9508 9734 9697 9739 9750
subst 9508 9697 9644 9733 9751
subst 9508 9644 9509 9696 9752
subst 9508 9509 9493 9642 9753
= 9502 9740
refl 9498
law 9756
subst 9755 9497 9504 2640 9757
subst 9503 9505 9493 9754 9758
+ 9241 605
+ 940 9760
= 1 9502
+ 9760 940
* 142 780
+ 9764 612
+ 9765 9648
= 9766 1
+ 940 605
+ 9241 9768
+ 9764 9656
+ 9764 1
+ 9648 9771
= 9770 9772
* 461 813
+ 9774 8
+ 9774 1
+ 5 9776
= 9775 9777
all 9778
spec 34 9241 2640
spec 9779 940 9780
spec 9773 605 9781
+ 605 940
+ 9241 9783
+ 612 9648
+ 9764 9785
= 9786 9771
+ 1 612
= 3306 9788
spec 15 605 2640
spec 9789 940 9790
refl 9784
law 9792
subst 9787 9783 9768 9791 9793
+ 9765 1
+ 9764 3306
= 9795 9796
+ 9774 5
+ 9798 1
= 9799 9775
all 9800
spec 23 9241 2640
spec 9801 605 9802
spec 9797 940 9803
subst 9767 9784 9769 9794 9804
subst 9767 9769 9761 9782 9805
+ 9760 4119
+ 9765 9501
= 9808 9795
refl 9807
law 9810
subst 9809 4119 940 9688 9811
= 9500 1
+ 605 9241
spec 9789 9241 9790
= 9500 3306
spec 9562 127 9563
refl 9497
law 9818
subst 9816 9168 9241 9817 9819
subst 9813 9814 9760 9815 9820
subst 9755 9497 9760 9821 9757
subst 9503 9807 9763 9812 9822
subst 9503 9763 9761 9806 9823
subst 9762 9498 9761 9824 9757
+ 940 9241
+ 605 9826
+ 9648 9764
+ 612 9828
= 9829 1
+ 940 9814
+ 612 9764
+ 9648 9832
= 9833 9656
refl 9831
law 9835
subst 9834 9814 9760 9815 9836
+ 612 9656
+ 9648 3306
= 9838 9839
+ 780 8
+ 5 3383
= 9841 9842
all 9843
spec 34 605 2640
spec 9844 940 9845
spec 9840 9241 9846
subst 9830 9831 9761 9837 9847
= 9484 3306
= 9483 1
* 612 5730
* 780 5735
= 9852 1
+ 4119 9168
+ 9501 9499
= 9855 1
+ 940 9168
+ 9648 9499
= 9858 9656
refl 9857
law 9860
subst 9859 9168 9241 9817 9861
+ 1 9499
= 9855 9863
refl 9854
law 9865
subst 9864 4119 940 9688 9866
subst 9856 9857 9826 9862 9867
* 780 25
+ 9501 7752
= 9869 9870
spec 9581 5 9582
spec 9871 127 9872
subst 9853 9854 9826 9868 9873
= 9483 7752
refl 9490
law 9876
subst 9875 150 5730 5790 9877
subst 9850 9851 9826 9874 9878
refl 9491
law 9880
subst 9849 9490 9826 9879 9881
subst 9496 9827 9761 9848 9882
subst 9496 9761 9498 9825 9883
subst 9496 9498 9493 9759 9884
mp 9494 9495 9885
intro 9886
mp 9488 9489 9887
intro 9888
mp 9482 2640 9889
intro 9890
gen 9891
mp 9139 2640 9892
intro 9893
dne 9894
mp 9472 2640 9895
intro 9896
gen 9897
mp 9142 2640 9898
intro 9899
dne 9900
mp 9464 2640 9901
intro 9902
gen 9903
mp 1961 2640 9904
intro 9905
dne 9906
mp 9457 2640 9907
intro 9908
gen 9909
mp 1964 2640 9910
intro 9911
dne 9912
intro 9913
intro 9914
gen 9915
gen 9916
gen 9917
gen 9918
mp 1987 9450 9919
intro 9920
+ 127 161
= 1513 9922
imp 9923 89
all 9924
imp 9925 89
= 1513 161
imp 9927 89
all 9928
imp 9929 89
= 1368 5904
imp 9931 89
all 9932
imp 9933 89
= 1368 142
imp 9935 89
all 9936
imp 9937 89
imp 9934 9938
imp 1372 9939
= 1639 18
imp 9941 89
all 9942
imp 9943 89
imp 9944 5134
imp 1682 9945
all 9946
spec 1942 127 2640
spec 9947 17 9948
spec 9940 163 9949
= 163 163
spec 9928 5 2640
refl 163
law 9953
mp 9951 9952 9954
intro 9955
mp 9930 9950 9956
= 350 1944
spec 9924 1 2640
= 1 9922
refl 1944
law 9961
subst 9960 1944 1945 2640 9962
+ 0 1988
= 1 9964
= 9964 1
+ 0 1143
spec 3 1143 2640
= 9964 2
refl 1945
law 9970
subst 9969 350 1143 7277 9971
subst 9966 9967 1143 9968 9972
subst 9965 1945 1143 9973 9971
subst 6472 1143 1945 9974 7277
subst 6472 1945 1944 9963 9975
mp 9958 9959 9976
intro 9977
mp 9926 9957 9978
mp 2014 2640 9979
intro 9980
gen 9981
mp 1948 2640 9982
intro 9983
dne 9984
mp 354 2640 9985
intro 9986
gen 9987
mp 1951 2640 9988
intro 9989
dne 9990
intro 9991
gen 9992
gen 9993
mp 1955 9921 9994
intro 9995
+ 5 17
= 350 9997
imp 9998 89
all 9999
imp 10000 89
= 1513 18
imp 10002 89
all 10003
imp 10004 89
imp 10005 1517
imp 5128 10006
= 1368 18
imp 10008 89
all 10009
imp 10010 89
imp 10011 1372
imp 1476 10012
all 10013
spec 1937 17 2640
spec 10014 1 10015
spec 10007 5 10016
mp 1016 10017 2640
spec 5822 1 5823
subst 1517 8 13 10019 2640
mp 10001 10018 10020
intro 10021
intro 10022
gen 10023
gen 10024
gen 10025
mp 1943 9996 10026
intro 10027
+ 127 17
= 1513 10029
imp 10030 89
all 10031
= 1368 127
imp 10033 89
all 10034
imp 10035 89
+ 142 127
+ 10037 1
= 10038 142
imp 10039 89
all 10040
imp 10041 89
spec 102 142 2640
subst 1682 0 17 8716 10043
intro 10044
= 128 0
imp 10046 89
all 10047
imp 10048 89
spec 1845 17 2640
+ 127 142
+ 10051 1
+ 0 142
= 10052 10053
imp 10054 89
all 10055
imp 10056 89
+ 0 5
= 5962 10058
imp 10059 89
all 10060
imp 10061 89
= 143 0
imp 10063 89
all 10064
imp 10065 89
imp 10062 10066
+ 568 1
= 10068 18
imp 10069 89
all 10070
imp 10071 89
= 1429 17
imp 10073 89
all 10074
imp 10075 89
imp 10072 10076
all 10077
spec 181 17 2640
spec 10078 0 10079
spec 10067 127 10080
= 10038 10053
imp 10082 89
all 10083
imp 10084 89
= 10052 10037
imp 10086 89
all 10087
imp 10088 89
+ 142 461
+ 10090 1
+ 461 142
= 10091 10092
imp 10093 89
all 10094
imp 10095 89
+ 10092 1
= 10097 5
imp 10098 89
all 10099
imp 10100 89
= 10091 5
imp 10102 89
all 10103
imp 10104 89
imp 10101 10105
imp 10096 10106
+ 0 127
+ 461 605
+ 10109 1
= 10110 17
imp 10111 89
all 10112
imp 10113 89
= 10110 5
imp 10115 89
all 10116
imp 10117 89
imp 123 10118
imp 10114 10119
all 10120
+ 17 127
spec 140 10122 2640
spec 10121 10029 10123
spec 10107 10108 10124
= 10122 10029
= 10051 1
imp 10127 10105
spec 125 10122 2640
spec 10128 10029 10129
= 1 10037
spec 5755 17 5756
refl 10029
law 10133
subst 10131 10029 10122 10132 10134
mp 10126 10130 10135
mp 10089 10125 10136
= 143 10053
imp 10138 89
all 10139
imp 10140 89
= 10097 461
imp 10142 89
all 10143
imp 10144 89
imp 5184 10101
imp 10145 10146
+ 605 461
+ 10148 1
= 10149 17
imp 10150 89
all 10151
imp 10152 89
= 10149 5
imp 10154 89
all 10155
imp 10156 89
imp 123 10157
imp 10153 10158
all 10159
spec 140 10029 2640
spec 10160 127 10161
spec 10147 10108 10162
mp 10042 10163 2640
= 127 10108
imp 3147 5184
spec 125 127 2640
spec 10166 10108 10167
= 1 10053
spec 3 127 2640
refl 10108
law 10171
subst 10169 10108 127 10170 10172
mp 10165 10168 10173
mp 10141 10164 10174
mp 10085 10137 10175
mp 10057 10081 10176
mp 10049 10050 10177
mp 1318 10045 10178
intro 10179
= 8156 142
imp 10181 89
all 10182
imp 10183 89
= 10038 1956
imp 10185 89
all 10186
imp 10187 89
= 10097 4091
imp 10189 89
all 10190
imp 10191 89
+ 4091 1
= 10193 5
imp 10194 89
all 10195
imp 10196 89
imp 10197 10101
imp 10192 10198
spec 10160 1513 10161
spec 10199 127 10200
= 10029 1513
= 10037 1
imp 10203 10101
spec 125 10029 2640
spec 10204 1513 10205
= 1 1956
refl 1513
law 10208
subst 10207 1513 10029 2640 10209
mp 10202 10206 10210
mp 10188 10201 10211
= 7944 142
imp 10213 89
all 10214
imp 10215 89
= 8156 7106
imp 10217 89
all 10218
imp 10219 89
* 605 127
= 10193 10221
imp 10222 89
all 10223
imp 10224 89
+ 10221 1
= 10226 5
imp 10227 89
all 10228
imp 10229 89
imp 10230 10197
imp 10225 10231
+ 9168 1
= 10233 17
imp 10234 89
all 10235
imp 10236 89
= 10233 5
imp 10238 89
all 10239
imp 10240 89
imp 123 10241
imp 10237 10242
all 10243
spec 140 1513 2640
spec 10244 1988 10245
spec 10232 127 10246
= 1429 461
imp 10248 89
all 10249
imp 10250 89
= 1588 605
imp 10252 89
all 10253
imp 10254 89
= 10193 4108
imp 10256 89
all 10257
imp 10258 89
imp 123 10259
imp 10255 10260
= 3306 612
imp 10262 89
all 10263
imp 10264 89
+ 9332 1
= 10266 4119
imp 10267 89
all 10268
imp 10269 89
imp 123 10270
imp 10265 10271
all 10272
= 3383 127
imp 10274 89
all 10275
imp 10276 89
+ 9501 1
= 10278 163
imp 10279 89
all 10280
imp 10281 89
imp 123 10282
imp 10277 10283
all 10284
all 10285
spec 172 142 2640
spec 10286 142 10287
spec 10273 1 10288
spec 10261 5 10289
spec 107 142 2640
mp 10251 10290 10291
imp 384 376
spec 221 5 2640
spec 10293 1 10294
mp 215 10295 2640
mp 219 10292 10296
mp 10220 10247 10297
= 1988 127
= 7106 1
imp 10300 10230
spec 125 1988 2640
spec 10301 127 10302
mp 10299 10303 2640
mp 10216 10298 10304
mp 10184 10212 10305
mp 10042 10180 10306
mp 10036 2640 10307
intro 10308
= 1639 142
imp 10310 89
all 10311
imp 10312 89
spec 10311 1 2640
= 7711 10037
+ 1 4108
= 10316 4925
= 4108 142
imp 10317 10318
+ 1 9332
= 10320 13
= 9332 5
imp 10321 10322
all 10323
spec 46 1368 2640
spec 10324 127 10325
spec 10319 142 10326
= 8834 1
+ 7106 1368
+ 10221 4108
= 10330 1
* 461 25
* 605 150
= 10333 1
= 10333 1639
refl 10332
law 10336
subst 10335 25 5 2640 10337
subst 10334 1956 10037 2640 10338
= 1 10333
* 605 128
+ 10221 1639
= 10341 10342
* 612 8
+ 4119 3217
= 10344 10345
all 10346
spec 74 461 2640
spec 10347 17 10348
spec 10343 1 10349
subst 10340 10332 10329 10350 10337
subst 10331 10332 10037 10339 10351
= 8834 10316
= 1 10221
refl 7106
law 10355
subst 10354 7106 142 2640 10356
refl 7711
law 10358
subst 10353 142 7106 10357 10359
subst 10328 10329 10037 10352 10360
mp 10315 10327 10361
mp 10033 10314 10362
intro 10363
mp 10313 2640 10364
intro 10365
gen 10366
mp 122 2640 10367
intro 10368
dne 10369
mp 10036 2640 10370
intro 10371
mp 215 10309 10372
intro 10373
dne 10374
mp 10036 2640 10375
intro 10376
gen 10377
mp 10032 2640 10378
intro 10379
dne 10380
mp 5128 2640 10381
intro 10382
gen 10383
mp 353 2640 10384
intro 10385
dne 10386
intro 10387
intro 10388
gen 10389
gen 10390
gen 10391
mp 1938 10028 10392
intro 10393
mp 1913 2640 2640
intro 10395
intro 10396
mp 1915 2640 10397
intro 10398
dne 10399
mp 380 2640 2640
intro 10401
intro 10402
mp 1912 10400 10403
intro 10404
dne 10405
mp 380 2640 10406
mp 1915 2640 8885
intro 10408
dne 10409
mp 509 2640 10410
imp 590 509
imp 465 10412
all 10413
imp 10414 89
imp 6785 10415
imp 10416 89
imp 10417 89
imp 6905 10418
mp 10417 2640 2640
intro 10420
intro 10421
mp 10419 2640 10422
intro 10423
dne 10424
mp 10414 2640 2640
intro 10426
intro 10427
mp 10416 10425 10428
intro 10429
dne 10430
spec 10413 1 10431
mp 590 10432 2640
mp 509 10433 2640
intro 10434
intro 10435
gen 10436
mp 1919 10411 10437
intro 10438
mp 1922 10407 10439
intro 10440
intro 10441
gen 10442
gen 10443
gen 10444
mp 1929 10394 10445
intro 10446
imp 1884 89
all 10448
imp 10449 89
imp 7937 89
all 10451
imp 10452 89
spec 10451 1 2640
imp 2055 7937
imp 2096 7967
all 10456
imp 8059 7993
all 10458
all 10459
spec 1888 127 2640
spec 10460 17 10461
spec 10457 5 10462
spec 10455 1 10463
mp 1861 10464 2640
mp 1884 10454 10465
intro 10466
mp 10453 2640 10467
intro 10468
gen 10469
mp 1863 2640 10470
intro 10471
dne 10472
mp 10450 2640 10473
intro 10474
gen 10475
mp 1866 8619 10476
intro 10477
dne 10478
mp 1905 2640 10479
intro 10480
= 5 5
imp 206 10482
+ 59 17
= 10484 17
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 201 10489
imp 10490 89
imp 341 10491
imp 10492 89
imp 10483 10493
imp 10494 89
spec 1903 5 2640
intro 5852
mp 10483 2640 10497
mp 10492 10498 8685
intro 10499
mp 10495 10496 10500
intro 10501
mp 1905 2640 10502
intro 10503
mp 207 10481 10504
intro 10505
dne 10506
gen 10507
gen 10508
mp 1907 10447 10509
intro 10510
mp 1872 2640 8720
mp 516 2640 8713
spec 1875 5 2640
mp 1860 2640 8074
intro 10515
dne 10516
mp 1858 10514 10517
intro 10518
mp 1877 10513 10519
intro 10520
intro 10521
mp 1881 10512 10522
intro 10523
intro 10524
gen 10525
gen 10526
gen 10527
gen 10528
mp 1889 10511 10529
intro 10530
spec 434 1 2640
mp 341 10532 2640
imp 7845 89
all 10534
imp 10535 89
imp 7858 89
all 10537
imp 10538 89
subst 1719 5 208 2640 5852
= 7 183
imp 10541 89
all 10542
imp 10543 89
+ 1831 5
= 10545 142
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 10544 10550
imp 10551 89
imp 10552 89
all 10553
spec 412 1 2640
spec 411 17 10555
+ 4896 1
= 10557 461
imp 10558 89
imp 7474 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
= 7 653
imp 10568 89
all 10569
imp 10570 89
+ 658 1
= 10572 605
imp 10573 89
imp 10571 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
spec 10580 1 2640
imp 676 10547
imp 10584 89
spec 10562 5 2640
mp 676 2640 2640
mp 10546 10587 2640
intro 10588
mp 10585 10586 10589
intro 10590
mp 10564 10583 10591
intro 10592
mp 10582 2640 10593
intro 10594
gen 10595
mp 10548 2640 10596
intro 10597
dne 10598
intro 10599
mp 10549 2640 2640
intro 10601
intro 10602
mp 10551 2640 10603
intro 10604
dne 10605
mp 10549 10600 10606
intro 10607
mp 10544 2640 2640
intro 10609
intro 10610
mp 10551 2640 10611
intro 10612
dne 10613
mp 10544 10608 10614
intro 10615
mp 10552 10616 2640
mp 10567 2640 10617
intro 10618
gen 10619
mp 10554 10556 10620
intro 10621
dne 10622
subst 10539 208 5 10540 10623
mp 10536 2640 10624
intro 10625
gen 10626
mp 211 10533 10627
intro 10628
dne 10629
intro 10630
gen 10631
gen 10632
mp 1870 10531 10633
intro 10634
mp 102 2640 7222
spec 92 1 2640
mp 92 2640 10637
intro 2640
intro 10639
gen 10640
mp 1849 10638 10641
intro 10642
mp 1852 10636 10643
intro 10644
gen 10645
mp 1856 10635 10646
intro 10647
spec 229 1 2640
spec 228 0 10649
mp 1844 10650 2640
mp 112 10651 8613
intro 10652
gen 10653
mp 1846 10648 10654
intro 10655
imp 6204 89
= 127 661
imp 10658 89
imp 3495 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
s 6329
= 7 10665
imp 10666 89
all 10667
imp 10668 89
* 1 10665
+ 10670 5
= 127 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10669 10676
imp 10677 89
imp 10678 89
all 10679
= 461 285
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 283 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
all 10690
spec 432 5 2640
spec 10691 1 10692
spec 430 127 10693
= 142 6316
imp 10695 89
imp 2717 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
spec 10699 1 2640
= 142 266
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 264 10707
imp 10708 89
= 605 285
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
imp 283 10714
imp 10715 89
= 605 304
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
imp 302 10721
imp 10722 89
imp 10716 10723
imp 1265 10724
all 10725
all 10726
= 184 1270
imp 10728 89
all 10729
imp 10730 89
+ 1275 17
= 142 10732
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 10731 10737
imp 10738 89
imp 10739 89
imp 10727 10740
imp 10741 89
imp 10742 89
imp 10709 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
spec 3493 17 2640
* 51 17
s 10750
= 258 10751
imp 10752 89
all 10753
imp 10754 89
* 1 10751
+ 10756 51
= 127 10757
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
imp 10755 10762
imp 10763 89
* 296 142
s 10765
= 295 10766
imp 10767 89
all 10768
imp 10769 89
* 1 10766
+ 10771 293
= 461 10772
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
imp 10770 10777
imp 10778 89
imp 837 10779
imp 1096 10780
all 10781
all 10782
imp 10783 10679
imp 10784 89
imp 10785 89
imp 10764 10786
imp 10787 89
spec 10746 5 2640
mp 10764 2640 2640
= 755 2540
imp 10791 89
all 10792
imp 10793 89
= 7 477
imp 10795 89
all 10796
imp 10797 89
* 1 477
+ 10799 5
= 605 10800
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
imp 10798 10805
imp 10806 89
+ 4897 1
* 6439 461
s 10809
= 10808 10810
imp 10811 89
all 10812
imp 10813 89
* 1 10810
+ 10815 4896
= 605 10816
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 10814 10821
imp 10822 89
imp 10807 10823
imp 10794 10824
* 296 605
s 10826
= 295 10827
imp 10828 89
all 10829
imp 10830 89
* 1 10827
+ 10832 293
= 612 10833
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 10831 10838
imp 10839 89
imp 621 10840
imp 6284 10841
all 10842
spec 10843 5 2640
spec 10825 1 10844
= 3306 1381
imp 10846 89
all 10847
imp 10848 89
= 3383 5
imp 10850 89
all 10851
imp 10852 89
imp 10853 7486
imp 8193 10854
= 652 17
imp 10856 89
all 10857
imp 10858 89
imp 123 8357
imp 10859 10860
all 10861
spec 140 6 2640
spec 10862 605 10863
spec 10855 863 10864
mp 1096 10865 2640
spec 117 605 2640
mp 10849 10866 10867
mp 6095 10845 10868
mp 837 10869 2640
intro 10870
intro 10871
gen 10872
gen 10873
mp 10783 2640 10874
mp 10678 10875 2640
intro 10876
mp 10785 10790 10877
intro 10878
mp 10788 10789 10879
intro 10880
mp 10748 10749 10881
intro 10882
mp 3495 2640 10883
+ 1117 1
* 6099 17
s 10886
= 10885 10887
imp 10888 89
all 10889
imp 10890 89
* 1 10887
+ 10892 1116
= 127 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
imp 10891 10898
imp 10899 89
= 652 10887
imp 10901 89
all 10902
imp 10903 89
+ 10892 142
= 127 10905
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 10904 10910
imp 10911 89
* 6212 127
s 10913
= 2388 10914
imp 10915 89
all 10916
imp 10917 89
* 1 10914
+ 10919 461
= 142 10920
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
imp 10918 10925
imp 10926 89
= 7 10914
imp 10928 89
all 10929
imp 10930 89
+ 10919 5
= 142 10932
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
imp 10931 10937
imp 10938 89
imp 10939 3147
imp 10927 10940
* 6288 142
s 10942
= 184 10943
imp 10944 89
all 10945
imp 10946 89
* 1 10943
+ 10948 17
= 461 10949
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 10947 10954
imp 10955 89
= 7 10943
imp 10957 89
all 10958
imp 10959 89
+ 10948 5
= 461 10961
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 10960 10966
imp 10967 89
imp 10968 119
imp 10956 10969
all 10970
= 184 477
imp 10972 89
all 10973
imp 10974 89
+ 10799 17
= 605 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10975 10981
imp 10982 89
imp 10807 119
imp 10983 10984
all 10985
all 10986
= 612 555
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
imp 553 10992
imp 10993 89
= 612 707
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
imp 706 10999
imp 11000 89
imp 11001 119
imp 10994 11002
all 11003
all 11004
all 11005
spec 720 17 2640
spec 11006 5 11007
spec 10987 651 11008
spec 10971 127 11009
spec 10941 661 11010
mp 10912 11011 2640
= 2388 653
imp 11013 89
all 11014
imp 11015 89
= 3098 863
imp 11017 89
all 11018
imp 11019 89
* 863 127
s 11021
= 7 11022
imp 11023 89
all 11024
imp 11025 89
* 1 11022
+ 11027 5
= 142 11028
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
imp 11026 11033
imp 11034 89
+ 1270 1
= 11036 10914
imp 11037 89
all 11038
imp 11039 89
+ 10919 1269
= 142 11041
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
imp 11040 11046
imp 11047 89
imp 11035 11048
imp 11020 11049
imp 6095 10780
all 11051
spec 11052 142 2640
spec 11050 1 11053
spec 107 651 2640
mp 11016 11054 11055
mp 10678 11056 2640
mp 10900 11012 11057
mp 10658 10884 11058
intro 11059
mp 10661 10702 11060
intro 11061
mp 10701 2640 11062
intro 11063
gen 11064
mp 10680 10694 11065
intro 11066
dne 11067
intro 11068
mp 1080 2640 2640
intro 11070
intro 11071
mp 1806 2640 11072
intro 11073
dne 11074
mp 1080 11069 11075
intro 11076
mp 870 2640 2640
intro 11078
intro 11079
mp 1806 2640 11080
intro 11081
dne 11082
mp 870 11077 11083
intro 11084
mp 1807 2640 2640
intro 11086
intro 11087
mp 1809 2640 11088
intro 11089
dne 11090
mp 1807 11085 11091
intro 11092
mp 273 2640 2640
intro 11094
intro 11095
mp 1809 2640 11096
intro 11097
dne 11098
mp 273 11093 11099
intro 11100
mp 1810 11101 2640
mp 10664 2640 11102
intro 11103
gen 11104
mp 1812 2640 11105
intro 11106
dne 11107
mp 10657 2640 11108
intro 11109
gen 11110
mp 1815 2640 11111
intro 11112
dne 11113
intro 11114
gen 11115
gen 11116
mp 1841 10656 11117
intro 11118
= 5 51
= 17 51
= 652 10751
imp 11122 89
all 11123
imp 11124 89
+ 10756 142
= 127 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 11125 11131
imp 11132 89
= 7 10751
imp 11134 89
all 11135
imp 11136 89
+ 10756 5
= 127 11138
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
imp 11137 11143
imp 11144 89
imp 11145 8139
imp 11133 11146
* 51 127
s 11148
= 184 11149
imp 11150 89
all 11151
imp 11152 89
* 1 11149
+ 11154 17
= 142 11155
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 11153 11160
imp 11161 89
= 7 11149
imp 11163 89
all 11164
imp 11165 89
+ 11154 5
= 142 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 11166 11172
imp 11173 89
imp 11174 119
imp 11162 11175
all 11176
= 605 555
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
imp 553 11182
imp 11183 89
= 605 707
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 706 11189
imp 11190 89
imp 11191 119
imp 11184 11192
all 11193
all 11194
all 11195
spec 720 5 2640
spec 11196 1 11197
spec 718 0 11198
spec 11177 17 11199
spec 11147 51 11200
mp 1052 11201 2640
mp 273 11202 2640
intro 11203
mp 1052 2640 2640
intro 11205
intro 11206
mp 1793 2640 11207
intro 11208
dne 11209
mp 1052 11204 11210
intro 11211
mp 315 2640 2640
intro 11213
intro 11214
mp 1793 2640 11215
intro 11216
dne 11217
mp 315 11212 11218
intro 11219
mp 1794 2640 2640
intro 11221
intro 11222
mp 1796 2640 11223
intro 11224
dne 11225
mp 1794 11220 11226
intro 11227
mp 1796 2640 11096
intro 11229
dne 11230
mp 273 11228 11231
intro 11232
mp 1797 11233 2640
mp 11121 2640 11234
intro 11235
gen 11236
mp 1799 2640 11237
intro 11238
dne 11239
mp 11120 2640 11240
intro 11241
gen 11242
mp 1802 2640 11243
intro 11244
dne 11245
intro 11246
gen 11247
mp 1805 11119 11248
intro 11249
= 51 1
imp 11251 89
imp 1782 11252
spec 204 51 2640
spec 11253 1 11254
mp 1782 2640 2640
intro 11256
intro 11257
mp 1788 2640 11258
intro 11259
dne 11260
mp 1782 11255 11261
subst 1783 1 51 2640 6189
mp 11251 11262 11263
intro 11264
spec 1777 1 2640
mp 1776 11266 2640
mp 1065 11265 11267
intro 11268
intro 11269
gen 11270
mp 1792 11250 11271
intro 11272
spec 1771 1 2640
spec 1770 51 11274
mp 1776 11275 2640
mp 97 11276 6925
intro 11277
gen 11278
mp 1778 11273 11279
intro 11280
imp 376 2097
imp 136 11282
spec 229 5 2640
spec 11283 1 11284
imp 207 136
imp 1016 11286
spec 1761 5 2640
spec 11287 1 11288
mp 1012 11289 2640
mp 207 11290 2640
mp 123 11285 11291
spec 1761 1 2640
spec 1760 5 11293
mp 380 11294 2640
mp 4292 11295 2640
mp 219 11292 11296
mp 119 2640 11297
intro 11298
subst 119 0 5 7216 2640
intro 11300
= 48 17
imp 11302 89
all 11303
imp 11304 89
spec 1767 5 2640
subst 509 1 0 2640 2640
mp 11305 11306 11307
mp 1500 11301 11308
subst 1783 1 5 11309 6189
mp 119 2640 11310
intro 11311
mp 207 11299 11312
intro 11313
dne 11314
mp 119 2640 11315
intro 11316
subst 2097 0 1 8681 2640
intro 11318
spec 1767 1 2640
subst 380 5 0 2640 2640
mp 1766 11320 11321
mp 206 11319 11322
mp 119 2640 11323
intro 11324
mp 4292 11317 11325
intro 11326
dne 11327
intro 11328
intro 11329
gen 11330
gen 11331
mp 1772 11281 11332
intro 11333
spec 49 1 2640
= 1 8091
refl 48
law 11337
subst 11336 48 5 2640 11338
subst 2097 48 0 11335 11339
mp 1500 2640 11340
intro 11341
gen 11342
mp 1765 2640 11343
intro 11344
dne 11345
intro 11346
gen 11347
mp 1768 11334 11348
intro 11349
= 7838 17
imp 11351 89
all 11352
imp 11353 89
= 128 163
imp 11355 89
all 11356
imp 11357 89
= 143 161
imp 11359 89
all 11360
imp 11361 89
= 162 5
imp 11363 89
all 11364
imp 11365 89
imp 11366 725
imp 11362 11367
imp 123 5184
imp 10076 11369
all 11370
spec 140 17 2640
spec 11371 70 11372
spec 11368 5 11373
= 143 1988
imp 11375 89
all 11376
imp 11377 89
imp 341 11378
spec 371 17 2640
spec 11379 1 11380
mp 341 11381 8618
mp 11358 11374 11382
imp 9092 11366
spec 125 70 2640
spec 11384 5 11385
mp 1009 11386 2640
mp 11354 11383 11387
intro 11388
= 163 350
subst 11390 1 0 2640 6893
subst 9092 7878 0 7894 11391
subst 2097 70 0 11392 9105
mp 1500 2640 11393
intro 11394
mp 207 11389 11395
mp 132 2640 11396
intro 11397
gen 11398
mp 1011 2640 11399
intro 11400
dne 11401
intro 11402
intro 11403
gen 11404
gen 11405
mp 1762 11350 11406
intro 11407
mp 1752 2640 4528
intro 11409
dne 11410
mp 1749 11411 2640
mp 206 2640 11412
intro 11413
imp 1309 1673
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 1638 1518
imp 1512 11420
imp 11421 89
imp 11419 11422
imp 11423 89
imp 11424 89
imp 1657 11425
imp 11426 89
imp 11427 89
imp 1501 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 206
imp 6785 89
imp 1364 1503
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 1319 1373
imp 1333 11441
imp 11442 89
imp 11440 11443
imp 11444 89
imp 11445 89
imp 1502 11446
imp 11447 89
imp 11448 89
imp 4602 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 206
all 11455
imp 1567 11456
spec 1711 5 2640
spec 11457 17 11458
mp 11435 11459 2640
spec 11434 1 11460
mp 1748 2640 2640
intro 11462
intro 11463
mp 1752 2640 11464
intro 11465
dne 11466
mp 1725 11467 2640
mp 1747 11461 11468
mp 206 2640 11469
intro 11470
mp 1749 11414 11471
intro 11472
dne 11473
intro 11474
gen 11475
intro 11476
gen 11477
gen 11478
mp 1758 11408 11479
intro 11480
imp 1499 1553
imp 1318 1553
imp 277 1200
all 11484
all 11485
imp 11486 1053
imp 11487 89
imp 11488 89
imp 273 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
= 1143 127
imp 11498 89
imp 11497 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 2014 89
imp 1319 11505
imp 1512 11506
imp 11507 89
imp 11504 11508
imp 11509 89
imp 11510 89
imp 11483 11511
imp 11512 89
imp 11513 89
imp 11482 11514
imp 11515 89
imp 1433 1553
imp 1435 1553
imp 277 1350
all 11519
all 11520
imp 11521 1053
imp 11522 89
imp 11523 89
imp 273 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 11532 1728
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 1472 1373
imp 1333 11538
imp 11539 89
imp 11537 11540
imp 11541 89
imp 11542 89
imp 11518 11543
imp 11544 89
imp 11545 89
imp 11517 11546
imp 11547 89
imp 11548 1318
imp 1488 11549
imp 4204 1594
imp 2744 1594
imp 2536 4221
all 11553
all 11554
imp 11555 2706
imp 11556 89
imp 11557 89
imp 273 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
= 1143 605
imp 11567 89
imp 11566 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
= 3217 127
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
imp 7163 11578
imp 4244 11579
imp 11580 89
imp 11573 11581
imp 11582 89
imp 11583 89
imp 11552 11584
imp 11585 89
imp 11586 89
imp 11551 11587
imp 11588 89
imp 2744 1500
= 64 605
imp 11591 89
imp 4235 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 7163 4245
imp 4244 11598
imp 11599 89
imp 11597 11600
imp 11601 89
imp 11602 89
imp 11590 11603
imp 11604 89
imp 11605 89
imp 4205 11606
imp 11607 89
imp 11608 8161
imp 11589 11609
all 11610
all 11611
= 3383 51
imp 11613 89
all 11614
imp 11615 89
imp 11616 1435
imp 2746 1435
* 5 2389
s 11619
+ 11620 1
= 11621 298
imp 11622 89
all 11623
imp 11624 89
+ 303 11619
= 142 11626
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
imp 11625 11631
imp 11632 89
imp 292 11633
imp 1377 11634
all 11635
all 11636
imp 11637 1397
imp 11638 89
imp 11639 89
imp 273 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
= 1143 612
imp 11649 89
imp 11648 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
= 258 780
imp 11656 89
all 11657
imp 11658 89
= 7752 127
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
imp 2802 11664
imp 11659 11665
imp 11666 89
imp 11655 11667
imp 11668 89
imp 11669 89
imp 11618 11670
imp 11671 89
imp 11672 89
imp 11617 11673
imp 11674 89
imp 11616 1500
imp 2746 1500
imp 1096 11634
all 11678
all 11679
imp 11680 1131
imp 11681 89
imp 11682 89
imp 273 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 11691 2792
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
= 7752 5
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 2802 11701
imp 11659 11702
imp 11703 89
imp 11696 11704
imp 11705 89
imp 11706 89
imp 11677 11707
imp 11708 89
imp 11709 89
imp 11676 11710
imp 11711 89
imp 11712 1695
imp 11675 11713
all 11714
all 11715
all 11716
= 2971 51
imp 11718 89
all 11719
imp 11720 89
imp 11721 1435
* 5 2418
s 11723
+ 11724 1
= 11725 298
imp 11726 89
all 11727
imp 11728 89
+ 303 11723
= 142 11730
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
imp 11729 11735
imp 11736 89
imp 292 11737
imp 1377 11738
all 11739
all 11740
imp 11741 1397
imp 11742 89
imp 11743 89
imp 273 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
imp 11752 1628
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 2964 89
imp 1638 11758
imp 2727 11759
imp 11760 89
imp 11757 11761
imp 11762 89
imp 11763 89
imp 1595 11764
imp 11765 89
imp 11766 89
imp 11722 11767
imp 11768 89
imp 11721 1500
imp 1096 11738
all 11771
all 11772
imp 11773 1131
imp 11774 89
imp 11775 89
imp 273 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 1673
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
= 2918 5
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 1638 11794
imp 2727 11795
imp 11796 89
imp 11789 11797
imp 11798 89
imp 11799 89
imp 1657 11800
imp 11801 89
imp 11802 89
imp 11770 11803
imp 11804 89
imp 11805 1695
imp 11769 11806
all 11807
all 11808
all 11809
all 11810
spec 1702 127 2640
spec 11811 17 11812
spec 11717 5 11813
spec 11612 1 11814
spec 1698 0 11815
spec 11550 17 11816
mp 1529 11817 2640
mp 11482 2640 8675
mp 11483 2640 8675
imp 277 1112
all 11821
all 11822
imp 11823 316
imp 11824 89
imp 11825 89
imp 273 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
= 10750 17
imp 11835 89
imp 11834 11836
imp 11837 89
spec 11502 51 2640
spec 938 127 2640
mp 11834 2640 11840
spec 56 17 2640
mp 11835 11841 11842
intro 11843
mp 11838 11839 11844
intro 11845
mp 11504 2640 11846
mp 11507 11847 10640
intro 11848
mp 11510 11820 11849
intro 11850
mp 11513 11819 11851
intro 11852
mp 11516 11818 11853
mp 1500 2640 11854
intro 11855
gen 11856
mp 1706 2640 11857
intro 11858
dne 11859
intro 11860
gen 11861
intro 11862
gen 11863
gen 11864
mp 1712 11481 11865
intro 11866
imp 1592 89
imp 2689 3147
imp 5184 11869
spec 229 127 2640
spec 11870 5 11871
imp 1626 2190
all 11873
imp 11874 1414
imp 1414 11874
imp 11876 89
imp 11875 11877
imp 1671 1672
all 11879
imp 4284 11591
all 11881
imp 11566 2927
all 11883
imp 11884 8401
imp 8401 11884
imp 11886 89
imp 11885 11887
imp 11888 89
imp 4245 11889
imp 11882 11890
imp 7163 11891
imp 4244 11892
imp 11691 2791
all 11894
imp 2501 11634
all 11896
all 11897
imp 11898 2779
imp 11899 89
imp 11900 89
imp 273 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11909 7126
all 11910
imp 11911 6581
imp 6581 11911
imp 11913 89
imp 11912 11914
imp 11915 89
imp 11701 11916
imp 11895 11917
imp 2802 11918
imp 11659 11919
all 11920
imp 11784 1365
all 11922
imp 3268 11738
all 11924
all 11925
imp 11926 4823
imp 11927 89
imp 11928 89
imp 273 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 11937 590
all 11938
= 3306 17
imp 11940 89
all 11941
imp 11942 89
imp 11939 11943
imp 11943 11939
imp 11945 89
imp 11944 11946
imp 11947 89
imp 11794 11948
imp 11923 11949
imp 1319 11950
imp 2727 11951
all 11952
all 11953
imp 1096 2763
all 11955
all 11956
imp 11957 1131
imp 11958 89
imp 11959 89
imp 273 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
imp 11968 1365
all 11969
imp 1377 2763
all 11971
all 11972
imp 11973 1397
imp 11974 89
imp 11975 89
imp 273 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 11984 590
all 11985
imp 11986 1414
imp 1414 11986
imp 11988 89
imp 11987 11989
imp 11990 89
imp 2808 11991
imp 11970 11992
imp 1319 11993
imp 2801 11994
all 11995
all 11996
all 11997
spec 1427 461 2640
spec 11998 127 11999
spec 11954 142 12000
spec 11921 5 12001
spec 11893 1 12002
= 3306 5
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
imp 12008 8178
spec 251 461 2640
spec 12009 51 12010
mp 11868 12011 2640
mp 1637 12003 12012
mp 1638 12013 2640
imp 2744 1318
imp 4284 11592
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 11600
imp 12021 89
imp 12022 89
imp 12015 12023
imp 12024 89
imp 12025 89
imp 4269 12026
imp 12027 89
imp 12028 11882
imp 11712 11895
all 12030
imp 11784 1503
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 1319 11794
imp 2727 12037
imp 12038 89
imp 12036 12039
imp 12040 89
imp 12041 89
imp 1502 12042
imp 12043 89
imp 12044 89
imp 11770 12045
imp 12046 89
imp 12047 11923
all 12048
all 12049
spec 1534 461 2640
spec 12050 142 12051
spec 12031 5 12052
spec 12029 1 12053
mp 1694 12054 2640
mp 11880 12014 12055
imp 12028 11599
imp 11712 11703
all 12058
imp 12047 12038
all 12060
all 12061
spec 1539 461 2640
spec 12062 142 12063
spec 12059 5 12064
spec 12057 1 12065
mp 1694 12066 2640
mp 1637 12067 12012
mp 1638 12068 2640
mp 1683 12056 12069
mp 11875 2640 2640
intro 12071
intro 12072
mp 11878 12070 12073
intro 12074
dne 12075
imp 11566 11592
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 12081 11600
imp 12082 89
imp 12083 89
imp 11552 12084
imp 12085 89
imp 12086 89
imp 11551 12087
imp 12088 89
imp 12089 11884
imp 11691 7126
all 12091
imp 11712 12092
all 12093
imp 11784 590
all 12095
imp 12047 12096
all 12097
all 12098
spec 1546 461 2640
spec 12099 142 12100
spec 12094 127 12101
spec 12090 17 12102
mp 1655 12103 2640
mp 11874 12076 12104
mp 1414 11872 12105
imp 1671 2190
all 12107
imp 12108 7383
imp 7383 12108
imp 12110 89
imp 12109 12111
imp 1626 1627
all 12113
imp 11566 11591
all 12115
imp 4284 2927
all 12117
imp 12118 8397
imp 8397 12118
imp 12120 89
imp 12119 12121
imp 12122 89
imp 4245 12123
imp 12116 12124
imp 7163 12125
imp 4244 12126
imp 11648 7126
all 12128
imp 12129 1414
imp 1414 12129
imp 12131 89
imp 12130 12132
imp 12133 89
imp 11701 12134
imp 11895 12135
imp 2802 12136
imp 11659 12137
all 12138
imp 2536 11738
all 12140
all 12141
imp 12142 2706
imp 12143 89
imp 12144 89
imp 273 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
imp 12153 590
all 12154
imp 12155 10076
imp 10076 12155
imp 12157 89
imp 12156 12158
imp 12159 89
imp 11794 12160
imp 11923 12161
imp 1319 12162
imp 2727 12163
all 12164
all 12165
spec 11998 5 11999
spec 12166 142 12167
spec 12139 127 12168
spec 12127 17 12169
mp 1637 12170 12012
mp 1638 12171 2640
imp 12089 12116
spec 12031 127 12052
spec 12173 17 12174
mp 1655 12175 2640
mp 12114 12172 12176
imp 12089 11599
spec 12059 127 12064
spec 12178 17 12179
mp 1655 12180 2640
mp 1637 12181 12012
mp 1638 12182 2640
mp 1644 12177 12183
mp 12109 2640 2640
intro 12185
intro 12186
mp 12112 12184 12187
intro 12188
dne 12189
imp 12028 12118
spec 12094 5 12101
spec 12191 1 12192
mp 1694 12193 2640
mp 12108 12190 12194
mp 7383 12106 12195
mp 1695 2640 12196
intro 12197
imp 4284 1556
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 12203 4248
imp 12204 89
imp 12205 89
imp 4576 12206
imp 12207 89
imp 12208 89
imp 4269 12209
imp 12210 89
imp 12211 1318
imp 11691 1556
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 1566 11701
imp 11659 12218
imp 12219 89
imp 12217 12220
imp 12221 89
imp 12222 89
imp 1554 12223
imp 12224 89
imp 12225 89
imp 11676 12226
imp 12227 89
imp 12228 1500
all 12229
spec 1581 461 2640
spec 12230 5 12231
spec 12212 1 12232
imp 206 1318
= 1464 5
imp 12235 89
imp 4284 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
= 3217 17
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
imp 207 12246
imp 4244 12247
imp 12248 89
imp 12241 12249
imp 12250 89
imp 12251 89
imp 12234 12252
imp 12253 89
imp 12254 89
imp 4269 12255
imp 12256 89
subst 12257 142 0 2640 2640
mp 4187 12233 12258
subst 1719 5 0 12259 5852
imp 1553 1435
imp 7215 89
imp 1626 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 1566 1644
imp 1637 12268
imp 12269 89
imp 12267 12270
imp 12271 89
imp 12272 89
imp 12261 12273
imp 12274 89
imp 12275 89
imp 1593 12276
imp 12277 89
imp 1553 1594
imp 11566 1556
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 4248
imp 12285 89
imp 12286 89
imp 12279 12287
imp 12288 89
imp 12289 89
imp 11551 12290
imp 12291 89
imp 12292 1594
spec 12230 127 12231
spec 12293 17 12294
imp 206 1594
= 5857 5
imp 12297 89
imp 11566 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
= 3217 142
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
imp 207 12308
imp 4244 12309
imp 12310 89
imp 12303 12311
imp 12312 89
imp 12313 89
imp 12296 12314
imp 12315 89
imp 12316 89
imp 11551 12317
imp 12318 89
subst 12319 142 0 2640 2640
mp 12278 12295 12320
subst 3147 0 5 12260 12321
mp 1695 2640 12322
intro 12323
mp 1638 12198 12324
intro 12325
dne 12326
mp 1695 2640 12327
intro 12328
imp 12028 4269
imp 11712 11676
all 12331
imp 12047 11770
all 12333
all 12334
spec 1586 461 2640
spec 12335 142 12336
spec 12332 5 12337
spec 12330 1 12338
mp 1694 12339 2640
mp 1592 12340 2640
subst 1719 5 0 12341 5852
imp 12089 11551
spec 12332 127 12337
spec 12343 17 12344
mp 1655 12345 2640
mp 1592 12346 2640
subst 3147 0 5 12342 12347
mp 1695 2640 12348
intro 12349
mp 11868 12329 12350
intro 12351
dne 12352
intro 12353
intro 12354
gen 12355
gen 12356
gen 12357
gen 12358
gen 12359
gen 12360
mp 1703 11867 12361
intro 12362
mp 1499 2640 2640
intro 12364
mp 1520 2640 2640
intro 12366
intro 12367
mp 1522 2640 12368
intro 12369
dne 12370
mp 1520 12365 12371
intro 12372
mp 1508 2640 2640
intro 12374
intro 12375
mp 1522 2640 12376
intro 12377
dne 12378
mp 1508 12373 12379
intro 12380
mp 1523 2640 2640
intro 12382
intro 12383
mp 1525 2640 12384
intro 12385
dne 12386
mp 1523 12381 12387
intro 12388
mp 1502 2640 2640
intro 12390
intro 12391
mp 1525 2640 12392
intro 12393
dne 12394
mp 1502 12389 12395
intro 12396
mp 1526 2640 2640
intro 12398
intro 12399
mp 1528 2640 12400
intro 12401
dne 12402
mp 1526 12397 12403
intro 12404
mp 1501 2640 2640
intro 12406
intro 12407
mp 1528 2640 12408
intro 12409
dne 12410
mp 1501 12405 12411
intro 12412
mp 1529 12413 2640
intro 12414
intro 12415
gen 12416
gen 12417
gen 12418
gen 12419
mp 1587 12363 12420
intro 12421
mp 1553 2640 7514
intro 12423
mp 1569 2640 2640
intro 12425
intro 12426
mp 1571 2640 12427
intro 12428
dne 12429
mp 1569 12424 12430
intro 12431
mp 1561 2640 2640
intro 12433
intro 12434
mp 1571 2640 12435
intro 12436
dne 12437
mp 1561 12432 12438
intro 12439
mp 1572 2640 2640
intro 12441
intro 12442
mp 1574 2640 12443
intro 12444
dne 12445
mp 1572 12440 12446
intro 12447
mp 1554 2640 2640
intro 12449
intro 12450
mp 1574 2640 12451
intro 12452
dne 12453
mp 1554 12448 12454
intro 12455
mp 1575 2640 2640
intro 12457
intro 12458
mp 1577 2640 12459
intro 12460
dne 12461
mp 1575 12456 12462
intro 12463
mp 1552 2640 2640
intro 12465
intro 12466
mp 1577 2640 12467
intro 12468
dne 12469
mp 1552 12464 12470
intro 12471
mp 1578 12472 2640
intro 12473
gen 12474
gen 12475
gen 12476
mp 1582 12422 12477
intro 12478
spec 588 5 2640
imp 1463 1465
imp 1655 12481
= 1464 605
imp 12483 89
imp 11566 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
imp 7163 12246
imp 4244 12490
imp 12491 89
imp 12489 12492
imp 12493 89
imp 12494 89
imp 11552 12495
imp 12496 89
imp 12497 89
imp 11551 12498
imp 12499 89
imp 1626 1672
imp 12500 12501
all 12502
imp 11616 1318
imp 2746 1318
imp 1265 11634
all 12506
all 12507
imp 12508 1452
imp 12509 89
imp 12510 89
imp 273 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
= 1464 612
imp 12520 89
imp 12519 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
= 7752 17
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 2802 12531
imp 11659 12532
imp 12533 89
imp 12526 12534
imp 12535 89
imp 12536 89
imp 12505 12537
imp 12538 89
imp 12539 89
imp 12504 12540
imp 12541 89
imp 4235 11591
imp 12542 12543
all 12544
all 12545
imp 11721 1318
imp 1265 11738
all 12548
all 12549
imp 12550 1452
imp 12551 89
imp 12552 89
imp 273 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 12561 1466
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
= 2918 17
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 1472 12571
imp 2727 12572
imp 12573 89
imp 12566 12574
imp 12575 89
imp 12576 89
imp 1436 12577
imp 12578 89
imp 12579 89
imp 12547 12580
imp 12581 89
imp 11691 1365
imp 12582 12583
all 12584
all 12585
all 12586
spec 1494 142 2640
spec 12587 127 12588
spec 12546 17 12589
spec 12503 5 12590
spec 12482 1 12591
mp 1488 12592 2640
mp 1309 12593 2640
mp 1365 12480 12594
intro 12595
intro 12596
gen 12597
intro 12598
gen 12599
gen 12600
gen 12601
gen 12602
mp 1547 12479 12603
intro 12604
mp 1512 2640 2640
mp 1319 12606 2640
intro 12607
mp 1520 12608 12371
intro 12609
mp 1508 12610 12379
intro 12611
mp 1523 12612 12387
intro 12613
mp 1502 12614 12395
intro 12615
mp 1526 12616 12403
intro 12617
mp 1501 12618 12411
intro 12619
mp 1529 12620 2640
intro 12621
intro 12622
intro 12623
gen 12624
gen 12625
gen 12626
gen 12627
mp 1540 12605 12628
intro 12629
intro 12594
gen 12631
intro 12632
gen 12633
gen 12634
gen 12635
gen 12636
mp 1535 12630 12637
intro 12638
= 4070 142
imp 1439 1284
imp 12641 89
imp 12642 89
imp 273 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 1615 5164
imp 12652 89
imp 12653 89
imp 273 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
imp 1626 119
imp 12662 12663
imp 11555 2556
imp 12665 89
imp 12666 89
imp 273 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 11566 119
imp 12675 12676
all 12677
imp 11680 1167
imp 12679 89
imp 12680 89
imp 273 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 11691 119
imp 12689 12690
all 12691
all 12692
spec 1183 461 2640
spec 12693 127 12694
spec 12678 1 12695
spec 12664 5 12696
mp 1463 12697 2640
mp 12651 12698 2640
subst 1627 1 5 12699 2640
intro 12700
mp 1465 2640 2640
intro 12702
intro 12703
mp 1467 2640 12704
intro 12705
dne 12706
mp 1465 12701 12707
intro 12708
mp 1463 2640 2640
intro 12710
intro 12711
mp 1467 2640 12712
intro 12713
dne 12714
mp 1463 12709 12715
intro 12716
mp 1468 12717 2640
mp 12640 2640 12718
intro 12719
gen 12720
mp 1470 2640 12721
intro 12722
dne 12723
intro 12724
mp 1479 2640 2640
intro 12726
intro 12727
mp 1481 2640 12728
intro 12729
dne 12730
mp 1479 12725 12731
intro 12732
mp 1471 2640 2640
intro 12734
intro 12735
mp 1481 2640 12736
intro 12737
dne 12738
mp 1471 12733 12739
intro 12740
mp 1482 2640 2640
intro 12742
intro 12743
mp 1484 2640 12744
intro 12745
dne 12746
mp 1482 12741 12747
intro 12748
mp 1436 2640 2640
intro 12750
intro 12751
mp 1484 2640 12752
intro 12753
dne 12754
mp 1436 12749 12755
intro 12756
mp 1485 2640 2640
intro 12758
intro 12759
mp 1487 2640 12760
intro 12761
dne 12762
mp 1485 12757 12763
intro 12764
mp 1434 2640 2640
intro 12766
intro 12767
mp 1487 2640 12768
intro 12769
dne 12770
mp 1434 12765 12771
intro 12772
mp 1488 12773 2640
intro 12774
intro 12775
gen 12776
gen 12777
gen 12778
gen 12779
gen 12780
mp 1495 12639 12781
intro 12782
imp 1364 89
all 12784
imp 773 1612
all 12786
all 12787
imp 12788 851
imp 12789 89
imp 12790 89
imp 273 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
spec 1007 142 2640
spec 12802 5 12803
imp 2536 1612
all 12805
all 12806
imp 12807 2706
imp 12808 89
imp 12809 89
imp 273 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
all 12819
imp 773 4221
all 12821
all 12822
imp 12823 851
imp 12824 89
imp 12825 89
imp 273 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
spec 1007 461 2640
spec 12837 142 12838
= 9360 461
imp 12840 89
all 12841
imp 12842 89
= 9360 2210
imp 12844 89
all 12845
imp 12846 89
* 9525 1
= 12848 163
imp 12849 89
all 12850
imp 12851 89
imp 12852 11700
imp 1319 12853
* 161 1
= 12855 1988
imp 12856 89
all 12857
imp 12858 89
imp 12859 1012
imp 1472 12860
all 12861
spec 1328 5 2640
spec 12862 605 12863
spec 12854 17 12864
subst 7214 4070 142 2640 7220
subst 4883 4070 0 7218 12866
mp 1594 2640 12867
intro 12868
mp 4292 12865 12869
= 12848 5
imp 12871 89
all 12872
imp 12873 89
subst 12874 142 4070 12866 2640
mp 12847 12870 12875
mp 11577 2640 12876
intro 12877
= 9360 5
imp 12879 89
all 12880
imp 12881 89
= 12848 17
imp 12883 89
all 12884
imp 12885 89
imp 1012 12874
imp 12886 12887
* 9706 1
= 12889 17
imp 12890 89
all 12891
imp 12892 89
= 12889 5
imp 12894 89
all 12895
imp 12896 89
imp 1012 12897
imp 12893 12898
all 12899
spec 1020 1022 2640
spec 12900 1 12901
spec 12888 142 12902
imp 6208 1612
all 12904
all 12905
s 9706
+ 12907 1
= 12908 6214
imp 12909 89
all 12910
imp 12911 89
+ 6219 9706
= 17 12913
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
imp 12912 12918
imp 12919 89
imp 12920 89
imp 12906 12921
imp 12922 89
imp 12923 89
imp 273 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
= 652 605
imp 12933 89
all 12934
imp 12935 89
= 2388 612
imp 12937 89
all 12938
imp 12939 89
imp 6284 4221
all 12941
all 12942
* 461 1334
s 12944
+ 12945 1
= 12946 6290
imp 12947 89
all 12948
imp 12949 89
+ 6295 12944
= 17 12951
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
imp 12950 12956
imp 12957 89
imp 12958 89
imp 12943 12959
imp 12960 89
imp 12961 89
imp 273 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 2501 4221
all 12971
all 12972
imp 12973 2779
imp 12974 89
imp 12975 89
imp 273 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
imp 12984 12874
imp 12970 12985
imp 12940 12986
= 3098 780
imp 12988 89
all 12989
imp 12990 89
= 184 2995
imp 12992 89
all 12993
imp 12994 89
imp 12995 11634
all 12996
all 12997
s 2540
* 12999 5
s 13000
= 652 13001
imp 13002 89
all 13003
imp 13004 89
* 1 13001
+ 13006 142
= 17 13007
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
imp 13005 13012
imp 13013 89
imp 13014 89
imp 12998 13015
imp 13016 89
imp 13017 89
imp 273 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 3268 11634
all 13027
all 13028
imp 13029 4823
imp 13030 89
imp 13031 89
imp 273 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 13040 1012
imp 13026 13041
imp 12991 13042
all 13043
= 2368 127
imp 13045 89
all 13046
imp 13047 89
= 184 3019
imp 13049 89
all 13050
imp 13051 89
imp 13052 11738
all 13053
all 13054
s 2505
* 13056 5
s 13057
= 652 13058
imp 13059 89
all 13060
imp 13061 89
* 1 13058
+ 13063 142
= 17 13064
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
imp 13062 13069
imp 13070 89
imp 13071 89
imp 13055 13072
imp 13073 89
imp 13074 89
imp 273 13075
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
imp 11784 1012
imp 13083 13084
imp 13048 13085
all 13086
all 13087
imp 1265 2763
all 13089
all 13090
imp 13091 1284
imp 13092 89
imp 13093 89
imp 273 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 11968 1012
imp 13102 13103
imp 147 13104
all 13105
all 13106
all 13107
spec 1316 605 2640
spec 13108 395 13109
spec 13088 461 13110
spec 13044 1022 13111
spec 12987 1 13112
= 1588 142
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
spec 12009 127 12010
mp 13118 13119 2640
mp 12936 13113 13120
imp 1265 1612
all 13122
all 13123
imp 13124 1284
imp 13125 89
imp 13126 89
imp 273 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
imp 1377 4221
all 13136
all 13137
imp 13138 1397
imp 13139 89
imp 13140 89
imp 273 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
* 127 1334
s 13150
+ 13151 1
= 13152 6290
imp 13153 89
all 13154
imp 13155 89
+ 6295 13150
= 17 13157
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
imp 13156 13162
imp 13163 89
imp 13164 89
imp 12943 13165
imp 13166 89
imp 13167 89
imp 273 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
imp 13149 13176
imp 773 11634
all 13178
all 13179
imp 13180 851
imp 13181 89
imp 13182 89
imp 273 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
imp 867 11634
all 13192
all 13193
* 127 1596
s 13195
+ 13196 1
= 13197 876
imp 13198 89
all 13199
imp 13200 89
+ 881 13195
= 17 13202
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
imp 13201 13207
imp 13208 89
imp 13209 89
imp 13194 13210
imp 13211 89
imp 13212 89
imp 273 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 13191 13221
all 13222
spec 1002 605 2640
spec 13223 127 13224
spec 13177 5 13225
mp 13135 13226 2640
mp 12932 13121 13227
mp 12818 13228 2640
mp 12882 12903 13229
imp 12984 2190
spec 13231 1 2640
mp 12818 13232 2640
mp 465 13230 13233
mp 12843 12878 13234
intro 13235
imp 13149 1627
spec 13237 5 2640
mp 13135 13238 2640
mp 12640 13236 13239
mp 89 2640 13240
intro 13241
gen 13242
mp 12820 12839 13243
intro 13244
dne 13245
mp 89 2640 13246
intro 13247
gen 13248
mp 12785 12804 13249
intro 13250
dne 13251
intro 13252
dne 13253
intro 13254
mp 1415 2640 13255
imp 13124 1452
imp 13257 89
imp 13258 89
imp 273 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
all 13268
spec 12837 17 12838
imp 1012 1517
imp 5128 13271
all 13272
spec 1020 5 2640
spec 13273 1 13274
spec 1018 142 13275
imp 12807 2556
imp 13277 89
imp 13278 89
imp 273 13279
imp 13280 89
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
= 3306 461
imp 13288 89
all 13289
imp 13290 89
imp 12973 2521
imp 13292 89
imp 13293 89
imp 273 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13149 1016
imp 13302 13303
imp 13291 13304
= 3383 605
imp 13306 89
all 13307
imp 13308 89
imp 13029 4390
imp 13310 89
imp 13311 89
imp 273 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 2536 11634
all 13321
all 13322
imp 13323 2706
imp 13324 89
imp 13325 89
imp 273 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
imp 13334 1012
imp 13320 13335
imp 13309 13336
all 13337
= 2971 127
imp 13339 89
all 13340
imp 13341 89
imp 3015 11738
all 13343
all 13344
imp 13345 3618
imp 13346 89
imp 13347 89
imp 273 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
imp 13356 13084
imp 13342 13357
all 13358
all 13359
spec 13108 461 13109
spec 13360 127 13361
spec 13338 5 13362
spec 13305 1 13363
mp 13117 13364 2640
mp 13287 13365 2640
mp 13267 13366 2640
mp 1012 13276 13367
spec 463 17 2640
spec 13237 1 2640
mp 13267 13370 2640
mp 1465 13369 13371
intro 13372
mp 465 13368 13373
mp 8833 2640 13374
intro 13375
gen 13376
mp 13269 13270 13377
intro 13378
dne 13379
intro 13380
gen 13381
intro 13382
mp 1416 13256 13383
intro 13384
intro 13385
intro 13386
intro 13387
intro 13388
gen 13389
gen 13390
gen 13391
gen 13392
gen 13393
mp 1428 12783 13394
intro 13395
spec 352 1 2640
= 142 208
imp 13398 89
all 13399
spec 213 127 2640
mp 1472 13401 2640
= 163 17
* 163 208
= 13404 235
* 161 208
* 127 208
= 13406 13407
= 161 127
imp 13408 13409
* 1223 208
= 13411 236
= 1223 5
imp 13412 13413
all 13414
spec 244 163 2640
spec 13415 17 13416
spec 13410 1 13417
= 12855 350
* 161 461
= 13420 1
* 4652 17
= 13422 1
spec 5886 17 5887
subst 13423 161 2205 13424 2640
* 5 6741
= 1 13422
* 7041 17
= 13428 1
* 142 2200
= 13430 1
* 5882 142
* 2205 1
* 17 1513
= 13433 13434
spec 9315 127 9316
spec 13435 142 13436
= 13420 4100
spec 7262 5 7263
refl 7310
law 13440
subst 13438 163 5882 13439 13441
= 1 13420
* 142 70
= 12855 13444
spec 7286 5 7287
spec 13445 142 13446
subst 13443 7310 7301 13447 13441
subst 13431 7310 13432 13442 13448
subst 13431 13432 13426 13437 13449
* 142 7106
= 13451 1513
spec 5886 5 5887
refl 7327
law 13454
subst 13452 1988 6999 13453 13455
* 7041 1
* 142 1368
= 13457 13458
spec 7286 142 7287
spec 13459 5 13460
subst 13429 7327 7301 13456 13461
subst 13429 7301 13426 13450 13462
= 13422 1464
spec 5886 127 5887
refl 7245
law 13466
subst 13464 2082 6741 13465 13467
subst 13423 7298 13426 13463 13468
subst 13427 7245 13426 13469 13467
subst 13421 13432 13426 13437 13442
subst 13421 13426 7245 13470 13471
subst 13421 7245 2205 13425 13472
subst 13419 142 208 2640 13473
mp 13405 13418 13474
mp 13403 2640 13475
intro 13476
gen 13477
mp 13400 13402 13478
intro 13479
dne 13480
mp 1009 13397 13481
intro 13482
mp 354 2640 13483
intro 13484
gen 13485
mp 1323 2640 13486
intro 13487
dne 13488
intro 13489
intro 13490
gen 13491
gen 13492
gen 13493
mp 1329 13396 13494
intro 13495
spec 12837 1 12838
imp 1615 5336
imp 13498 89
imp 13499 89
imp 273 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
s 10221
+ 13509 1
= 13510 1383
imp 13511 89
all 13512
imp 13513 89
+ 1388 10221
= 17 13515
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
imp 13514 13520
imp 13521 89
imp 13522 89
imp 1615 13523
imp 13524 89
imp 13525 89
imp 273 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
* 612 142
s 13535
+ 13536 1
= 13537 2542
imp 13538 89
all 13539
imp 13540 89
+ 2547 13535
= 17 13542
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
imp 13541 13547
imp 13548 89
imp 13549 89
imp 11555 13550
imp 13551 89
imp 13552 89
imp 273 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 11566 6472
imp 13561 13562
imp 11898 3253
imp 13564 89
imp 13565 89
imp 273 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 11909 119
imp 13574 13575
all 13576
imp 11773 1167
imp 13578 89
imp 13579 89
imp 273 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 11784 119
imp 13588 13589
all 13590
all 13591
spec 1183 605 2640
spec 13592 142 13593
spec 13577 350 13594
spec 13563 17 13595
imp 604 4221
all 13597
all 13598
= 13537 4897
imp 13600 89
all 13601
imp 13602 89
+ 4902 13535
= 17 13604
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
imp 13603 13609
imp 13610 89
imp 13611 89
imp 13599 13612
imp 13613 89
imp 13614 89
imp 273 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
+ 1596 612
= 184 13624
imp 13625 89
all 13626
imp 13627 89
imp 13628 4221
all 13629
all 13630
s 9168
+ 13632 1
s 5211
* 13634 5
s 13635
= 13633 13636
imp 13637 89
all 13638
imp 13639 89
* 1 13636
+ 13641 9168
= 17 13642
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
imp 13640 13647
imp 13648 89
imp 13649 89
imp 13631 13650
imp 13651 89
imp 13652 89
imp 273 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 4235 13661
imp 5352 11634
all 13663
all 13664
s 8220
+ 13666 1
= 13667 5358
imp 13668 89
all 13669
imp 13670 89
+ 5363 8220
= 17 13672
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 13671 13677
imp 13678 89
imp 13679 89
imp 13665 13680
imp 13681 89
imp 13682 89
imp 273 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
imp 13191 13691
all 13692
= 3098 2542
imp 13694 89
all 13695
imp 13696 89
+ 2547 605
= 17 13698
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
imp 13697 13703
imp 13704 89
imp 13705 89
imp 12807 13706
imp 13707 89
imp 13708 89
imp 273 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
imp 773 11738
all 13718
all 13719
imp 13720 851
imp 13721 89
imp 13722 89
imp 273 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
+ 2389 605
= 184 13732
imp 13733 89
all 13734
imp 13735 89
imp 13736 11738
all 13737
all 13738
+ 1596 142
s 13740
* 13741 5
s 13742
= 1225 13743
imp 13744 89
all 13745
imp 13746 89
* 1 13743
+ 13748 1223
= 17 13749
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 13747 13754
imp 13755 89
imp 13756 89
imp 13739 13757
imp 13758 89
imp 13759 89
imp 273 13760
imp 13761 89
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
imp 13731 13768
all 13769
all 13770
imp 12984 13771
imp 773 2763
all 13773
all 13774
imp 13775 851
imp 13776 89
imp 13777 89
imp 273 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 1219 2763
all 13787
all 13788
imp 13789 1243
imp 13790 89
imp 13791 89
imp 273 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13786 13800
all 13801
all 13802
imp 13191 13803
all 13804
spec 1260 605 2640
spec 13805 461 13806
spec 13772 127 13807
mp 13717 13808 2640
spec 13693 5 13809
spec 13662 1 13810
mp 12799 13811 2640
subst 13623 568 142 2640 13812
mp 13534 13596 13813
mp 13508 13814 2640
= 350 350
= 1513 1988
imp 13817 89
spec 13818 1 2640
mp 13816 13819 6476
intro 13820
subst 1372 350 17 13815 13821
mp 2014 2640 13822
intro 13823
gen 13824
mp 12801 13497 13825
intro 13826
dne 13827
mp 354 2640 13828
intro 13829
gen 13830
mp 146 2640 13831
intro 13832
dne 13833
intro 13834
intro 13835
intro 13836
gen 13837
gen 13838
gen 13839
gen 13840
gen 13841
mp 1317 13496 13842
intro 13843
imp 867 1200
all 13845
all 13846
imp 13847 1081
imp 13848 89
imp 13849 89
imp 273 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
imp 5442 1200
all 13859
all 13860
= 1225 5449
imp 13862 89
all 13863
imp 13864 89
+ 5454 1223
= 17 13866
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
imp 13865 13871
imp 13872 89
imp 13873 89
imp 13861 13874
imp 13875 89
imp 13876 89
imp 273 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
all 13883
imp 13884 89
imp 13858 13885
all 13886
imp 1256 13887
all 13888
imp 11823 1053
imp 13890 89
imp 13891 89
imp 273 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
imp 5483 1112
all 13901
all 13902
s 2082
+ 13904 1
= 13905 5490
imp 13906 89
all 13907
imp 13908 89
+ 5495 2082
= 17 13910
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13909 13915
imp 13916 89
imp 13917 89
imp 13903 13918
imp 13919 89
imp 13920 89
imp 273 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 13900 13929
all 13930
ind 1256
+ 780 0
= 184 13933
imp 13934 89
all 13935
imp 13936 89
imp 13937 1200
all 13938
all 13939
+ 605 0
s 13941
* 13942 5
s 13943
= 755 13944
imp 13945 89
all 13946
imp 13947 89
* 1 13944
+ 13949 127
= 17 13950
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 13948 13955
imp 13956 89
imp 13957 89
imp 13940 13958
imp 13959 89
imp 13960 89
imp 273 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
= 1 69
imp 11497 1065
spec 1067 127 2640
spec 13971 1 13972
mp 13900 13973 2640
subst 1783 1 51 13974 6189
spec 53 5 2640
subst 7417 51 1 13975 13976
refl 59
law 13978
subst 13970 59 5 13977 13979
imp 604 1200
all 13981
all 13982
imp 13983 5405
imp 13984 89
imp 13985 89
imp 273 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
= 1 7889
refl 5555
law 13996
subst 13995 5555 17 5557 13997
subst 13994 17 5555 13998 2640
subst 13969 5 59 13980 13999
intro 14000
gen 14001
mp 13931 13932 14002
= 5 4100
imp 14004 89
imp 1364 14005
imp 14006 89
imp 14007 89
all 14008
imp 6095 1350
all 14010
all 14011
imp 14012 6139
imp 14013 89
imp 14014 89
imp 273 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
= 5 4077
imp 14024 89
imp 13267 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 14023 14030
imp 867 1612
all 14032
all 14033
imp 14034 1081
imp 14035 89
imp 14036 89
imp 273 14037
imp 14038 89
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
= 5 9196
imp 14046 89
imp 4235 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14045 14052
all 14053
spec 1153 142 2640
spec 14054 5 14055
spec 14031 1 14056
mp 13858 14057 2640
+ 813 1381
= 184 14059
imp 14060 89
all 14061
imp 14062 89
imp 14063 1350
all 14064
all 14065
* 605 142
s 14067
+ 14068 1
+ 612 653
s 14070
* 14071 5
s 14072
= 14069 14073
imp 14074 89
all 14075
imp 14076 89
* 1 14073
+ 14078 14067
= 17 14079
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
imp 14077 14084
imp 14085 89
imp 14086 89
imp 14066 14087
imp 14088 89
imp 14089 89
imp 273 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
+ 1334 2540
= 184 14099
imp 14100 89
all 14101
imp 14102 89
imp 14103 1612
all 14104
all 14105
s 5438
* 14107 5
s 14108
= 755 14109
imp 14110 89
all 14111
imp 14112 89
* 1 14109
+ 14114 127
= 17 14115
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
imp 14113 14120
imp 14121 89
imp 14122 89
imp 14106 14123
imp 14124 89
imp 14125 89
imp 273 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
* 350 461
* 1988 605
= 14136 1
* 127 4100
* 142 1022
= 14139 1513
subst 1719 5 4100 2640 5852
refl 14138
law 14142
subst 14140 4100 5 14141 14143
* 1 973
= 1 14139
= 14139 1
* 1143 461
spec 7271 461 7272
= 14136 4077
refl 14135
law 14151
subst 14150 350 1143 7277 14152
= 1 14136
spec 7283 461 7288
subst 14154 14135 14138 14155 14152
subst 14147 14135 14148 14153 14156
subst 14147 14148 14145 14149 14157
subst 14146 14138 14145 14158 14143
subst 14137 14148 14145 14149 14153
subst 14137 14145 14138 14159 14160
subst 14137 14138 163 14144 14161
imp 604 1612
all 14163
all 14164
* 13535 813
s 14166
+ 14167 1
= 14168 4897
imp 14169 89
all 14170
imp 14171 89
+ 4902 14166
= 17 14173
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
imp 14172 14178
imp 14179 89
imp 14180 89
imp 14165 14181
imp 14182 89
imp 14183 89
imp 273 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
+ 461 395
= 1 14193
= 14193 1
+ 461 5738
= 14196 1
+ 51 2496
= 14198 328
refl 5803
law 14200
subst 14199 148 5735 5987 14201
+ 461 328
+ 51 1429
= 14203 14204
spec 9545 51 9546
spec 14205 17 14206
subst 14197 5803 5863 14202 14207
= 14193 1429
= 395 1
spec 9588 51 9589
= 1 5750
= 5750 1
s 7889
= 14214 208
refl 5830
law 14216
subst 14215 5555 17 5557 14217
addS 17 0
law 14219
subst 14213 5830 183 14218 14220
refl 5825
law 14222
subst 14212 5825 183 14221 14223
subst 14210 5825 5799 14211 14224
refl 5728
law 14226
subst 14209 183 5799 14225 14227
subst 14195 5800 5863 14208 14228
subst 14194 5728 5863 14229 14227
subst 5935 5863 5728 14230 5992
imp 5567 1350
all 14232
all 14233
= 13510 5574
imp 14235 89
all 14236
imp 14237 89
+ 5579 10221
= 17 14239
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
imp 14238 14244
imp 14245 89
imp 14246 89
imp 14234 14247
imp 14248 89
imp 14249 89
imp 273 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 5683 1612
all 14259
all 14260
imp 14261 5702
imp 14262 89
imp 14263 89
imp 273 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
all 14270
imp 14271 89
s 4940
= 184 14273
imp 14274 89
all 14275
imp 14276 89
imp 14277 1612
all 14278
all 14279
s 9668
+ 14281 1
s 5608
* 14283 5
s 14284
= 14282 14285
imp 14286 89
all 14287
imp 14288 89
* 1 14285
+ 14290 9668
= 17 14291
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 14289 14296
imp 14297 89
imp 14298 89
imp 14280 14299
imp 14300 89
imp 14301 89
imp 273 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
imp 14272 14310
imp 867 4221
all 14312
all 14313
= 13152 876
imp 14315 89
all 14316
imp 14317 89
+ 881 13150
= 17 14319
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
imp 14318 14324
imp 14325 89
imp 14326 89
imp 14314 14327
imp 14328 89
imp 14329 89
imp 273 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 12834 14338
all 14339
spec 1002 461 2640
spec 14340 148 14341
spec 14311 350 14342
= 13633 5688
imp 14344 89
all 14345
imp 14346 89
+ 5693 9168
= 17 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 14347 14353
imp 14354 89
imp 14355 89
imp 14261 14356
imp 14357 89
imp 14358 89
imp 273 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 13267 14367
spec 14368 1 2640
mp 1364 14369 2640
mp 14258 14343 14370
subst 14192 5600 5728 14231 14371
subst 14134 14135 163 14162 14372
intro 14373
mp 14004 2640 2640
intro 14375
intro 14376
mp 14006 2640 14377
intro 14378
dne 14379
mp 14004 14374 14380
intro 14381
mp 1364 2640 2640
intro 14383
intro 14384
mp 14006 2640 14385
intro 14386
dne 14387
mp 1364 14382 14388
intro 14389
mp 14007 14390 2640
mp 14098 2640 14391
intro 14392
gen 14393
mp 14009 14058 14394
intro 14395
dne 14396
intro 14397
gen 14398
intro 14399
gen 14400
mp 13889 14003 14401
intro 14402
gen 14403
gen 14404
gen 14405
mp 1261 13844 14406
intro 14407
imp 6095 1112
all 14409
all 14410
imp 14411 6115
imp 14412 89
imp 14413 89
imp 273 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
imp 14411 6139
imp 14423 89
imp 14424 89
imp 273 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14433 119
imp 14422 14434
all 14435
all 14436
imp 1182 14437
all 14438
imp 277 955
all 14440
all 14441
imp 14442 6169
imp 14443 89
imp 14444 89
imp 273 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14442 1053
imp 14454 89
imp 14455 89
imp 273 14456
imp 14457 89
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
imp 14464 119
imp 14453 14465
all 14466
all 14467
ind 1182
imp 13900 1065
spec 1067 17 2640
spec 14470 1 14471
mp 14464 14472 2640
subst 1783 1 51 14473 6189
spec 14470 5 14471
mp 14453 14475 2640
subst 2097 51 1 14474 14476
intro 14477
intro 14478
gen 14479
gen 14480
mp 14468 14469 14481
= 17 5857
imp 14483 89
imp 4587 14484
imp 14485 89
imp 14486 89
all 14487
imp 6208 1200
all 14489
all 14490
imp 14491 6228
imp 14492 89
imp 14493 89
imp 273 14494
imp 14495 89
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 1408 14005
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 14502 14507
imp 867 1350
all 14509
all 14510
imp 14511 1081
imp 14512 89
imp 14513 89
imp 273 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 1671 14025
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
imp 14522 14527
all 14528
spec 1153 127 2640
spec 14529 17 14530
spec 14508 5 14531
mp 14422 14532 2640
= 17 4100
imp 14534 89
imp 1408 14535
imp 14536 89
imp 14537 89
all 14538
imp 14491 6269
imp 14540 89
imp 14541 89
imp 273 14542
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
all 14548
imp 14549 89
imp 6284 1350
all 14551
all 14552
imp 14553 6304
imp 14554 89
imp 14555 89
imp 273 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 12818 14025
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14564 14569
spec 14054 127 14055
spec 14570 5 14571
mp 14550 14572 2640
= 9179 1
mp 14534 2640 2640
intro 14575
intro 14576
mp 14536 2640 14577
intro 14578
dne 14579
subst 1871 17 4100 14580 6338
= 9179 4077
imp 1380 5164
imp 14583 89
imp 14584 89
imp 273 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 12807 6353
imp 14594 89
imp 14595 89
imp 273 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
all 14602
imp 14603 89
imp 12818 2097
imp 14604 14605
imp 12973 3253
imp 14607 89
imp 14608 89
imp 273 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 12984 119
imp 14617 14618
all 14619
spec 14620 5 2640
spec 14606 1 14621
= 127 909
imp 14623 89
imp 14593 14624
mp 14593 2640 2640
intro 14626
intro 14627
mp 14625 2640 14628
intro 14629
dne 14630
mp 14593 14622 14631
mp 1408 2640 2640
intro 14633
intro 14634
mp 14536 2640 14635
intro 14636
dne 14637
mp 1408 14632 14638
refl 909
law 14640
subst 14582 5 1 14639 14641
subst 14574 4100 17 14581 14642
mp 14623 2640 2640
intro 14644
intro 14645
mp 14625 2640 14646
intro 14647
dne 14648
subst 3147 909 17 14643 14649
mp 6328 2640 14650
intro 14651
gen 14652
mp 14539 14573 14653
intro 14654
dne 14655
mp 37 2640 14656
intro 14657
gen 14658
mp 14488 14533 14659
intro 14660
dne 14661
intro 14662
intro 14663
gen 14664
gen 14665
intro 14666
gen 14667
mp 14439 14482 14668
gen 14669
mp 1184 14408 14670
intro 14671
imp 14488 89
= 127 4100
imp 14674 89
imp 1408 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
= 142 4077
imp 14681 89
imp 12818 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
spec 14685 1 2640
= 605 1192
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
imp 1191 14693
imp 14694 89
imp 10716 14695
imp 1265 14696
all 14697
all 14698
imp 14699 10740
imp 14700 89
imp 14701 89
imp 10709 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
spec 1406 17 2640
= 1099 10766
imp 14709 89
all 14710
imp 14711 89
+ 10771 1097
= 461 14713
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
imp 14712 14718
imp 14719 89
imp 837 14720
imp 1096 14721
all 14722
all 14723
imp 14724 10679
imp 14725 89
imp 14726 89
imp 10764 14727
imp 14728 89
spec 14705 5 2640
= 1187 10810
imp 14731 89
all 14732
imp 14733 89
+ 10815 1185
= 605 14735
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
imp 14734 14740
imp 14741 89
imp 10807 14742
imp 10794 14743
= 1337 10827
imp 14745 89
all 14746
imp 14747 89
+ 10832 1335
= 612 14749
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
imp 14748 14754
imp 14755 89
imp 621 14756
imp 6284 14757
all 14758
spec 14759 5 2640
spec 14744 1 14760
mp 6095 14761 10868
mp 837 14762 2640
intro 14763
intro 14764
gen 14765
gen 14766
mp 14724 2640 14767
mp 10678 14768 2640
intro 14769
mp 14726 10790 14770
intro 14771
mp 14729 14730 14772
intro 14773
mp 14707 14708 14774
intro 14775
mp 1408 2640 14776
= 1024 10887
imp 14778 89
all 14779
imp 14780 89
+ 10892 1022
= 127 14782
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
imp 14781 14787
imp 14788 89
spec 10941 4100 11010
mp 10912 14790 2640
= 942 10914
imp 14792 89
all 14793
imp 14794 89
+ 10919 940
= 142 14796
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
imp 14795 14801
imp 14802 89
imp 11035 14803
imp 11020 14804
imp 6095 14721
all 14806
spec 14807 142 2640
spec 14805 1 14808
mp 11016 14809 11055
mp 10678 14810 2640
mp 14789 14791 14811
mp 14674 14777 14812
intro 14813
mp 14677 14688 14814
intro 14815
mp 14687 2640 14816
intro 14817
gen 14818
mp 10680 10694 14819
intro 14820
dne 14821
intro 14822
mp 1082 2640 11072
intro 14824
dne 14825
mp 1080 14823 14826
intro 14827
mp 972 2640 2640
intro 14829
intro 14830
mp 1082 2640 14831
intro 14832
dne 14833
mp 972 14828 14834
intro 14835
mp 1083 2640 2640
intro 14837
intro 14838
mp 1085 2640 14839
intro 14840
dne 14841
mp 1083 14836 14842
intro 14843
mp 1085 2640 11096
intro 14845
dne 14846
mp 273 14844 14847
intro 14848
mp 1086 14849 2640
mp 14680 2640 14850
intro 14851
gen 14852
mp 1088 2640 14853
intro 14854
dne 14855
mp 14673 2640 14856
intro 14857
gen 14858
mp 1091 2640 14859
intro 14860
dne 14861
intro 14862
gen 14863
gen 14864
gen 14865
mp 1154 14672 14866
intro 14867
mp 1054 2640 11207
intro 14869
dne 14870
mp 1052 11204 14871
intro 14872
mp 1040 2640 2640
intro 14874
intro 14875
mp 1054 2640 14876
intro 14877
dne 14878
mp 1040 14873 14879
intro 14880
mp 1055 2640 2640
intro 14882
intro 14883
mp 1057 2640 14884
intro 14885
dne 14886
mp 1055 14881 14887
intro 14888
mp 1057 2640 11096
intro 14890
dne 14891
mp 273 14889 14892
intro 14893
mp 1058 14894 2640
mp 11121 2640 14895
intro 14896
gen 14897
mp 1060 2640 14898
intro 14899
dne 14900
mp 11120 2640 14901
intro 14902
gen 14903
mp 1063 2640 14904
intro 14905
dne 14906
intro 14907
gen 14908
gen 14909
mp 1068 14868 14910
intro 14911
= 7282 17
spec 10034 59 2640
* 461 69
= 14915 1
* 7106 5
= 14917 1
= 14917 64
refl 7156
law 14920
subst 14919 1988 127 2640 14921
subst 14918 350 17 2640 14922
= 1 14917
* 461 70
= 7107 14925
all 4118
spec 86 142 2640
spec 14927 5 14928
spec 14926 1 14929
subst 14924 7156 7282 14930 14921
subst 14916 7156 17 14923 14931
mp 14913 14914 14932
intro 14933
mp 10036 2640 14934
intro 14935
gen 14936
mp 353 2640 14937
intro 14938
dne 14939
mp 5128 2640 14940
intro 14941
gen 14942
mp 353 2640 14943
intro 14944
dne 14945
intro 14946
intro 14947
gen 14948
gen 14949
gen 14950
mp 1021 14912 14951
intro 14952
imp 1092 89
all 14954
imp 14955 89
imp 1006 14956
all 14957
imp 1064 89
all 14959
imp 14960 89
ind 1006
spec 14959 51 2640
spec 938 1 2640
mp 938 14963 14964
intro 14965
mp 14961 14962 14966
imp 14433 89
all 14968
imp 14969 89
spec 14968 1464 2640
s 6953
+ 14972 1
= 14973 6101
imp 14974 89
all 14975
imp 14976 89
+ 6106 6953
= 17 14978
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
imp 14977 14983
imp 14984 89
imp 14985 89
imp 14411 14986
imp 14987 89
imp 14988 89
imp 273 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 1142 14997
s 9241
+ 14999 1
= 15000 876
imp 15001 89
all 15002
imp 15003 89
+ 881 9241
= 17 15005
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
imp 15004 15010
imp 15011 89
imp 15012 89
imp 13847 15013
imp 15014 89
imp 15015 89
imp 273 15016
imp 15017 89
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 1214 15024
all 15025
spec 1002 17 2640
spec 15026 5 15027
spec 14998 1 15028
mp 969 15029 2640
mp 999 14971 15030
intro 15031
mp 14970 2640 15032
intro 15033
gen 15034
mp 1005 2640 15035
intro 15036
dne 15037
intro 15038
gen 15039
mp 14958 14967 15040
gen 15041
mp 1008 14953 15042
intro 15043
s 6967
+ 15045 1
= 15046 6101
imp 15047 89
all 15048
imp 15049 89
+ 6106 6967
= 17 15051
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
imp 15050 15056
imp 15057 89
imp 15058 89
imp 14411 15059
imp 15060 89
imp 15061 89
imp 273 15062
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
all 15068
imp 15069 89
s 7064
+ 15071 1
= 15072 6214
imp 15073 89
all 15074
imp 15075 89
+ 6219 7064
= 17 15077
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
imp 15076 15082
imp 15083 89
imp 15084 89
imp 14491 15085
imp 15086 89
imp 15087 89
imp 273 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
= 7 474
imp 15097 89
all 15098
imp 15099 89
* 1 474
+ 15101 5
= 605 15102
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 15100 15107
imp 15108 89
imp 15109 292
imp 6208 15110
all 15111
all 15112
imp 15113 89
imp 15084 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
all 15120
imp 621 292
imp 6284 15122
all 15123
all 15124
imp 15125 89
imp 6303 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
all 15132
imp 15133 89
= 813 782
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
imp 779 15139
imp 15140 89
imp 15141 292
imp 773 15142
all 15143
all 15144
imp 15145 89
imp 769 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
all 15154
all 15155
spec 805 5 2640
spec 15156 1 15157
spec 803 395 15158
spec 15134 2205 15159
* 605 780
s 15161
+ 15162 1
= 15163 6290
imp 15164 89
all 15165
imp 15166 89
+ 6295 15161
= 17 15168
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
imp 15167 15173
imp 15174 89
imp 15175 89
imp 14553 15176
imp 15177 89
imp 15178 89
imp 273 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
imp 12995 1612
all 15188
all 15189
* 612 813
s 15191
+ 15192 1
= 15193 13001
imp 15194 89
all 15195
imp 15196 89
+ 13006 15191
= 17 15198
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
imp 15197 15203
imp 15204 89
imp 15205 89
imp 15190 15206
imp 15207 89
imp 15208 89
imp 273 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
= 127 266
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
imp 264 15222
imp 15223 89
= 461 1342
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
imp 1341 15229
imp 15230 89
imp 10687 15231
imp 6284 15232
all 15233
all 15234
= 127 15168
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
imp 15167 15240
imp 15241 89
imp 15242 89
imp 15235 15243
imp 15244 89
imp 15245 89
imp 15224 15246
imp 15247 89
imp 15248 89
all 15249
imp 15250 89
spec 15215 5 2640
spec 15249 1 2640
= 258 11149
imp 15254 89
all 15255
imp 15256 89
+ 11154 51
= 142 15258
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
imp 15257 15263
imp 15264 89
= 328 863
imp 15266 89
all 15267
imp 15268 89
= 328 1381
imp 15270 89
all 15271
imp 15272 89
* 51 142
s 15274
= 7 15275
imp 15276 89
all 15277
imp 15278 89
* 1 15275
+ 15280 5
= 461 15281
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
imp 15279 15286
imp 15287 89
imp 15288 11145
imp 15273 15289
spec 15112 0 2640
spec 15290 51 15291
spec 332 461 2640
mp 15269 15292 15293
mp 15265 15294 2640
mp 273 2640 15295
= 5 612
imp 15297 89
* 296 461
s 15299
= 1187 15300
imp 15301 89
all 15302
imp 15303 89
* 1 15300
+ 15305 1185
= 605 15306
imp 15307 89
all 15308
imp 15309 89
imp 15310 89
imp 15304 15311
imp 15312 89
+ 296 1
= 15314 2540
imp 15315 89
all 15316
imp 15317 89
+ 6439 1
= 15319 2505
imp 15320 89
all 15321
imp 15322 89
* 6439 605
s 15324
= 7 15325
imp 15326 89
all 15327
imp 15328 89
* 1 15325
+ 15330 5
= 612 15331
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
imp 15329 15336
imp 15337 89
* 6439 142
s 15339
= 7 15340
imp 15341 89
all 15342
imp 15343 89
* 1 15340
+ 15345 5
= 461 15346
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
imp 15344 15351
imp 15352 89
imp 15338 15353
imp 15323 15354
imp 789 15109
imp 12995 15356
all 15357
spec 15358 6 2640
spec 15355 9561 15359
= 15319 6
imp 15361 89
all 15362
imp 15363 89
imp 7486 15364
spec 190 6 2640
spec 15365 612 15366
mp 1265 15367 2640
mp 15318 15360 15368
* 395 605
s 15370
= 7 15371
imp 15372 89
all 15373
imp 15374 89
* 1 15371
+ 15376 5
= 612 15377
imp 15378 89
all 15379
imp 15380 89
imp 15381 89
imp 15375 15382
imp 15383 89
= 1337 15325
imp 15385 89
all 15386
imp 15387 89
+ 15330 1335
= 612 15389
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
imp 15388 15394
imp 15395 89
imp 15384 15396
imp 8219 15397
* 296 612
s 15399
= 1599 15400
imp 15401 89
all 15402
imp 15403 89
* 1 15400
+ 15405 1597
= 780 15406
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
imp 15404 15411
imp 15412 89
imp 789 15413
imp 2536 15414
all 15415
spec 15416 5 2640
spec 15398 1 15417
mp 1265 15418 2640
all 15358
imp 13052 823
all 15421
all 15422
= 755 2505
imp 15424 89
all 15425
imp 15426 89
imp 714 15384
imp 15427 15428
imp 15423 15429
= 184 2427
imp 15431 89
all 15432
imp 15433 89
* 183 813
s 15435
= 7 15436
imp 15437 89
all 15438
imp 15439 89
* 1 15436
+ 15441 5
= 1334 15442
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
imp 15440 15447
imp 15448 89
imp 15449 789
imp 15434 15450
all 15451
all 15452
imp 15109 789
imp 12995 15454
imp 15453 15455
all 15456
* 183 1334
s 15458
= 7 15459
imp 15460 89
all 15461
imp 15462 89
* 1 15459
+ 15464 5
= 1596 15465
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
imp 15463 15470
imp 15471 89
imp 15472 822
imp 604 15473
all 15474
all 15475
imp 621 822
imp 830 15477
imp 15476 15478
all 15479
all 15480
* 183 1596
s 15482
= 7 15483
imp 15484 89
all 15485
imp 15486 89
* 1 15483
+ 15488 5
= 2426 15489
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
imp 15487 15494
imp 15495 89
= 1334 614
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
imp 611 15501
imp 15502 89
imp 15496 15503
imp 604 15504
all 15505
all 15506
= 780 733
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
imp 731 15512
imp 15513 89
imp 15514 15449
imp 830 15515
imp 15507 15516
all 15517
all 15518
all 15519
* 183 2426
s 15521
= 7 15522
imp 15523 89
all 15524
imp 15525 89
* 1 15522
+ 15527 5
= 2389 15528
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 15526 15533
imp 15534 89
imp 15535 621
imp 604 15536
all 15537
all 15538
imp 837 15472
imp 830 15540
imp 15539 15541
all 15542
all 15543
all 15544
all 15545
= 2418 815
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
imp 812 15551
imp 15552 89
imp 15553 621
imp 604 15554
all 15555
all 15556
= 2426 614
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
imp 611 15562
imp 15563 89
imp 837 15564
imp 830 15565
imp 15557 15566
all 15567
all 15568
all 15569
all 15570
all 15571
spec 846 461 2640
spec 15572 142 15573
spec 15546 127 15574
spec 15520 17 15575
spec 15481 1381 15576
spec 15457 5 15577
spec 15430 1 15578
mp 15420 15579 2640
mp 6208 15580 2640
mp 292 15581 2640
mp 15109 15419 15582
mp 15313 15369 15583
intro 15584
= 25 780
imp 15586 89
all 15587
imp 15588 89
imp 2098 7486
imp 136 15590
spec 225 5 2640
spec 15591 612 15592
= 755 6
imp 15594 89
all 15595
imp 15596 89
imp 15597 136
spec 364 5 2640
spec 15598 612 15599
mp 6208 15600 2640
mp 15589 15593 15601
mp 15298 15602 2640
mp 1265 15585 15603
mp 1199 2640 15604
intro 15605
* 17 1334
s 15607
+ 15608 1
s 6
* 15610 142
s 15611
= 15609 15612
imp 15613 89
all 15614
imp 15615 89
* 1 15612
+ 15617 15607
= 461 15618
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
imp 15616 15623
imp 15624 89
subst 1719 5 612 2640 5852
* 13056 142
s 15627
= 1337 15628
imp 15629 89
all 15630
imp 15631 89
* 1 15628
+ 15633 1335
= 461 15634
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
imp 15632 15639
imp 15640 89
* 2540 127
s 15642
= 7 15643
imp 15644 89
all 15645
imp 15646 89
* 1 15643
+ 15648 5
= 142 15649
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 15647 15654
imp 15655 89
= 2368 15643
imp 15657 89
all 15658
imp 15659 89
+ 15648 612
= 142 15661
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
imp 15660 15666
imp 15667 89
* 2505 142
s 15669
= 2965 15670
imp 15671 89
all 15672
imp 15673 89
* 1 15670
+ 15675 780
= 461 15676
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
imp 15674 15681
imp 15682 89
= 7 15670
imp 15684 89
all 15685
imp 15686 89
+ 15675 5
= 461 15688
imp 15689 89
all 15690
imp 15691 89
imp 15692 89
imp 15687 15693
imp 15694 89
imp 15695 4731
imp 15683 15696
* 2995 461
s 15698
= 184 15699
imp 15700 89
all 15701
imp 15702 89
* 1 15699
+ 15704 17
= 605 15705
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
imp 15703 15710
imp 15711 89
= 7 15699
imp 15713 89
all 15714
imp 15715 89
+ 15704 5
= 605 15717
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
imp 15716 15722
imp 15723 89
imp 15724 119
imp 15712 15725
all 15726
= 184 15371
imp 15728 89
all 15729
imp 15730 89
+ 15376 17
= 612 15732
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
imp 15731 15737
imp 15738 89
imp 15384 119
imp 15739 15740
all 15741
all 15742
= 780 555
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
imp 553 15748
imp 15749 89
= 780 707
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
imp 706 15755
imp 15756 89
imp 15757 119
imp 15750 15758
all 15759
all 15760
all 15761
spec 720 127 2640
spec 15762 17 15763
spec 15743 612 15764
spec 15727 605 15765
spec 15697 1 15766
* 2540 461
s 15768
= 2368 15769
imp 15770 89
all 15771
imp 15772 89
* 1 15769
+ 15774 612
= 605 15775
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
imp 15773 15780
imp 15781 89
= 2965 2540
imp 15783 89
all 15784
imp 15785 89
= 2980 2505
imp 15787 89
all 15788
imp 15789 89
* 2505 605
s 15791
= 7 15792
imp 15793 89
all 15794
imp 15795 89
* 1 15792
+ 15797 5
= 612 15798
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 15796 15803
imp 15804 89
imp 15805 15695
imp 15790 15806
spec 15358 612 2640
spec 15807 605 15808
spec 107 1381 2640
mp 15786 15809 15810
mp 15782 15811 2640
mp 15668 15767 15812
= 184 518
imp 15814 89
all 15815
imp 15816 89
* 1 518
+ 15818 17
= 461 15819
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
imp 15817 15824
imp 15825 89
subst 15826 5 612 2640 2640
mp 15656 15813 15827
subst 15641 605 1 15828 2640
subst 15625 612 5 15626 15829
mp 1199 2640 15830
intro 15831
mp 15298 15606 15832
intro 15833
dne 15834
intro 15835
intro 15836
gen 15837
gen 15838
mp 14491 2640 15839
mp 15084 15840 2640
intro 15841
mp 15087 15296 15842
intro 15843
mp 15090 15253 15844
intro 15845
mp 15251 15252 15846
intro 15847
intro 15848
mp 15113 2640 2640
intro 15850
intro 15851
mp 15115 2640 15852
intro 15853
dne 15854
mp 15113 15849 15855
intro 15856
mp 15084 2640 2640
intro 15858
intro 15859
mp 15115 2640 15860
intro 15861
dne 15862
mp 15084 15857 15863
intro 15864
mp 15116 15865 2640
mp 15217 2640 15866
intro 15867
gen 15868
mp 15118 2640 15869
intro 15870
dne 15871
mp 15187 2640 15872
intro 15873
gen 15874
mp 15121 15160 15875
intro 15876
dne 15877
intro 15878
mp 769 2640 2640
intro 15880
intro 15881
mp 959 2640 15882
intro 15883
dne 15884
mp 769 15879 15885
intro 15886
mp 958 2640 2640
intro 15888
intro 15889
mp 959 2640 15890
intro 15891
dne 15892
mp 958 15887 15893
intro 15894
mp 960 2640 2640
intro 15896
intro 15897
mp 962 2640 15898
intro 15899
dne 15900
mp 960 15895 15901
intro 15902
mp 962 2640 11096
intro 15904
dne 15905
mp 273 15903 15906
intro 15907
mp 963 15908 2640
mp 15096 2640 15909
intro 15910
gen 15911
mp 965 2640 15912
intro 15913
dne 15914
mp 15070 2640 15915
intro 15916
gen 15917
mp 968 2640 15918
intro 15919
dne 15920
intro 15921
gen 15922
gen 15923
gen 15924
mp 1003 15044 15925
intro 15926
= 51 266
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
imp 264 15932
imp 15933 89
= 51 285
imp 15935 89
all 15936
imp 15937 89
imp 15938 89
imp 283 15939
imp 15940 89
s 6999
+ 15942 1
= 15943 298
imp 15944 89
all 15945
imp 15946 89
+ 303 6999
= 51 15948
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
imp 15947 15953
imp 15954 89
imp 15941 15955
imp 277 15956
all 15957
all 15958
imp 15934 89
imp 15959 15960
imp 15961 89
imp 15962 89
imp 15934 15963
imp 15964 89
imp 15965 89
all 15966
imp 15967 89
spec 936 51 2640
* 51 51
s 15970
= 258 15971
imp 15972 89
all 15973
imp 15974 89
* 1 15971
+ 15976 51
= 51 15977
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
imp 15975 15982
imp 15983 89
* 183 51
s 15985
= 7 15986
imp 15987 89
all 15988
imp 15989 89
* 1 15986
+ 15991 5
= 51 15992
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
imp 15990 15997
imp 15998 89
s 5882
+ 16000 1
* 296 51
s 16002
= 16001 16003
imp 16004 89
all 16005
imp 16006 89
* 1 16003
+ 16008 5882
= 51 16009
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
imp 16007 16014
imp 16015 89
imp 15999 16016
imp 277 16017
all 16018
all 16019
imp 15984 89
imp 16020 16021
imp 16022 89
imp 16023 89
imp 15984 16024
imp 16025 89
spec 15966 51 2640
+ 257 0
= 16028 15971
spec 15973 0 2640
= 16028 1
+ 51 51
= 1 15971
= 15971 1
= 1 16032
= 16032 1
+ 51 0
s 16037
= 16038 208
add0 51
law 16040
refl 16038
law 16042
subst 16039 16037 51 16041 16043
addS 51 0
law 16045
subst 16036 16038 257 16044 16046
refl 16032
law 16048
subst 16035 16032 257 16047 16049
= 15971 208
spec 56 51 2640
refl 15971
law 16053
subst 16051 15970 51 16052 16054
subst 16034 257 16032 16050 16055
subst 16033 15971 16032 16056 16054
+ 16032 0
add0 16032
law 16059
+ 1 0
= 16028 16061
refl 16028
law 16063
subst 16062 257 16032 16050 16064
subst 16031 16058 16032 16060 16065
subst 16031 16032 15971 16057 16066
mp 16029 16030 16067
intro 16068
mp 15975 2640 16069
* 0 15971
+ 16071 51
= 51 16072
spec 15979 0 2640
= 1 16072
= 16072 1
+ 0 51
spec 3 51 2640
+ 1 51
= 16072 16079
= 16071 1
* 0 16032
spec 49 16032 2640
= 16071 48
refl 16071
law 16085
subst 16084 15971 16032 16056 16086
subst 16081 16082 0 16083 16087
refl 16072
law 16089
subst 16080 16071 0 16088 16090
subst 16076 16077 51 16078 16091
subst 16075 16072 51 16092 16090
mp 16073 16074 16093
intro 16094
mp 15981 16070 16095
intro 16096
mp 15984 2640 16097
= 184 17
imp 16099 89
all 16100
imp 16101 89
spec 196 5 2640
= 2 17
imp 16104 89
all 16105
imp 16106 89
= 755 0
imp 16108 89
all 16109
imp 16110 89
imp 112 7486
imp 16111 16112
spec 10862 0 10863
spec 16113 5 16114
mp 277 16115 2640
spec 112 5 2640
mp 16107 16116 16117
mp 16102 16103 16118
intro 16119
dne 16120
intro 16121
intro 16122
gen 16123
gen 16124
mp 16020 2640 16125
mp 15984 16126 16097
intro 16127
mp 16023 16098 16128
intro 16129
mp 16026 16027 16130
intro 16131
mp 15968 15969 16132
intro 16133
gen 16134
mp 939 15927 16135
intro 16136
imp 1816 89
all 16138
imp 16139 89
imp 907 16140
all 16141
imp 1803 89
all 16143
imp 16144 89
ind 907
spec 16143 51 2640
mp 327 16147 2640
intro 16148
mp 16145 16146 16149
imp 6150 89
all 16151
imp 16152 89
spec 16151 58 2640
* 653 127
s 16155
+ 16156 1
= 16157 6101
imp 16158 89
all 16159
imp 16160 89
+ 6106 16155
= 17 16162
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 16161 16167
imp 16168 89
imp 16169 89
imp 6098 16170
imp 16171 89
imp 16172 89
imp 273 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 1830 16181
spec 903 5 2640
spec 16182 1 16183
mp 862 16184 2640
mp 901 16154 16185
intro 16186
mp 16153 2640 16187
intro 16188
gen 16189
mp 906 2640 16190
intro 16191
dne 16192
intro 16193
gen 16194
mp 16142 16150 16195
mp 908 16137 16196
intro 16197
* 653 142
s 16199
+ 16200 1
= 16201 6101
imp 16202 89
all 16203
imp 16204 89
+ 6106 16199
= 17 16206
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
imp 16205 16211
imp 16212 89
imp 16213 89
imp 6098 16214
imp 16215 89
imp 16216 89
imp 273 16217
imp 16218 89
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
all 16223
imp 16224 89
* 863 461
s 16226
+ 16227 1
= 16228 6214
imp 16229 89
all 16230
imp 16231 89
+ 6219 16226
= 17 16233
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
imp 16232 16238
imp 16239 89
imp 16240 89
imp 6211 16241
imp 16242 89
imp 16243 89
imp 273 16244
imp 16245 89
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 16240 15114
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
* 395 17
spec 15134 16260 15159
* 1381 605
s 16262
+ 16263 1
= 16264 6290
imp 16265 89
all 16266
imp 16267 89
+ 6295 16262
= 17 16269
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
imp 16268 16274
imp 16275 89
imp 16276 89
imp 6287 16277
imp 16278 89
imp 16279 89
imp 273 16280
imp 16281 89
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
imp 12995 312
all 16289
all 16290
* 2540 612
s 16292
+ 16293 1
= 16294 13001
imp 16295 89
all 16296
imp 16297 89
+ 13006 16292
= 17 16299
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
imp 16298 16304
imp 16305 89
imp 16306 89
imp 16291 16307
imp 16308 89
imp 16309 89
imp 273 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
= 461 304
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
imp 302 16323
imp 16324 89
imp 10687 16325
imp 6284 16326
all 16327
all 16328
= 127 16269
imp 16330 89
all 16331
imp 16332 89
imp 16333 89
imp 16268 16334
imp 16335 89
imp 16336 89
imp 16329 16337
imp 16338 89
imp 16339 89
imp 15224 16340
imp 16341 89
imp 16342 89
all 16343
imp 16344 89
spec 16316 5 2640
spec 16343 1 2640
= 295 15300
imp 16348 89
all 16349
imp 16350 89
+ 15305 293
= 605 16352
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
imp 16351 16357
imp 16358 89
spec 15355 58 15359
mp 15318 16360 15368
= 10808 15325
imp 16362 89
all 16363
imp 16364 89
+ 15330 4896
= 612 16366
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
imp 16365 16371
imp 16372 89
imp 15384 16373
imp 8219 16374
= 295 15400
imp 16376 89
all 16377
imp 16378 89
+ 15405 293
= 780 16380
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
imp 16379 16385
imp 16386 89
imp 789 16387
imp 2536 16388
all 16389
spec 16390 5 2640
spec 16375 1 16391
mp 1265 16392 2640
mp 15109 16393 15582
mp 16359 16361 16394
intro 16395
mp 1265 16396 15603
mp 311 2640 16397
intro 16398
* 6 17
s 16400
+ 16401 1
= 16402 15612
imp 16403 89
all 16404
imp 16405 89
+ 15617 16400
= 461 16407
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
imp 16406 16412
imp 16413 89
+ 2507 1
= 16415 15628
imp 16416 89
all 16417
imp 16418 89
+ 15633 2506
= 461 16420
imp 16421 89
all 16422
imp 16423 89
imp 16424 89
imp 16419 16425
imp 16426 89
subst 16427 605 1 15828 2640
subst 16414 612 5 15626 16428
mp 311 2640 16429
intro 16430
mp 15298 16399 16431
intro 16432
dne 16433
intro 16434
intro 16435
gen 16436
gen 16437
mp 6211 2640 16438
mp 16240 16439 2640
intro 16440
mp 16243 15296 16441
intro 16442
mp 16246 16347 16443
intro 16444
mp 16345 16346 16445
intro 16446
intro 16447
mp 16253 2640 15852
intro 16449
dne 16450
mp 15113 16448 16451
intro 16452
mp 16240 2640 2640
intro 16454
intro 16455
mp 16253 2640 16456
intro 16457
dne 16458
mp 16240 16453 16459
intro 16460
mp 16254 16461 2640
mp 16318 2640 16462
intro 16463
gen 16464
mp 16256 2640 16465
intro 16466
dne 16467
mp 16288 2640 16468
intro 16469
gen 16470
mp 16259 16261 16471
intro 16472
dne 16473
intro 16474
mp 852 2640 15882
intro 16476
dne 16477
mp 769 16475 16478
intro 16479
mp 850 2640 2640
intro 16481
intro 16482
mp 852 2640 16483
intro 16484
dne 16485
mp 850 16480 16486
intro 16487
mp 853 2640 2640
intro 16489
intro 16490
mp 855 2640 16491
intro 16492
dne 16493
mp 853 16488 16494
intro 16495
mp 855 2640 11096
intro 16497
dne 16498
mp 273 16496 16499
intro 16500
mp 856 16501 2640
mp 16252 2640 16502
intro 16503
gen 16504
mp 858 2640 16505
intro 16506
dne 16507
mp 16225 2640 16508
intro 16509
gen 16510
mp 861 2640 16511
intro 16512
dne 16513
intro 16514
gen 16515
gen 16516
mp 904 16198 16517
intro 16518
* 395 612
s 16520
= 7 16521
imp 16522 89
all 16523
imp 16524 89
* 1 16521
+ 16526 5
= 780 16527
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
imp 16525 16532
imp 16533 89
imp 16534 89
all 16535
imp 822 89
all 16537
imp 16538 89
= 1334 285
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 283 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
all 16549
spec 432 605 2640
spec 16550 461 16551
spec 16539 5 16552
= 184 16521
imp 16554 89
all 16555
imp 16556 89
+ 16526 17
= 780 16558
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
imp 16557 16563
imp 16564 89
* 651 780
s 16566
= 7 16567
imp 16568 89
all 16569
imp 16570 89
* 1 16567
+ 16572 5
= 813 16573
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
imp 16571 16578
imp 16579 89
* 651 605
s 16581
= 184 16582
imp 16583 89
all 16584
imp 16585 89
* 1 16582
+ 16587 17
= 612 16588
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
imp 16586 16593
imp 16594 89
= 7 16582
imp 16596 89
all 16597
imp 16598 89
+ 16587 5
= 612 16600
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
imp 16599 16605
imp 16606 89
imp 16607 119
imp 16595 16608
* 653 612
s 16610
= 184 16611
imp 16612 89
all 16613
imp 16614 89
* 1 16611
+ 16616 17
= 780 16617
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
imp 16615 16622
imp 16623 89
= 7 16611
imp 16625 89
all 16626
imp 16627 89
+ 16616 5
= 780 16629
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
imp 16628 16634
imp 16635 89
imp 16636 119
imp 16624 16637
all 16638
* 395 780
s 16640
= 184 16641
imp 16642 89
all 16643
imp 16644 89
* 1 16641
+ 16646 17
= 813 16647
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
imp 16645 16652
imp 16653 89
= 7 16641
imp 16655 89
all 16656
imp 16657 89
+ 16646 5
= 813 16659
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
imp 16658 16664
imp 16665 89
imp 16666 119
imp 16654 16667
all 16668
all 16669
= 1334 555
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
imp 553 16675
imp 16676 89
= 1334 707
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
imp 706 16682
imp 16683 89
imp 16684 119
imp 16677 16685
all 16686
all 16687
all 16688
spec 720 461 2640
spec 16689 142 16690
spec 16670 17 16691
spec 16639 1 16692
spec 16609 5 16693
= 755 142
imp 16695 89
all 16696
imp 16697 89
= 652 461
imp 16699 89
all 16700
imp 16701 89
imp 16580 16607
imp 16702 16703
imp 773 15450
all 16705
spec 16706 17 2640
spec 16704 1 16707
mp 16698 16708 2640
mp 16534 16709 2640
mp 10807 16694 16710
mp 10983 16711 2640
subst 16580 1 5 16712 2640
mp 16565 2640 16713
intro 16714
gen 16715
mp 16536 16553 16716
intro 16717
dne 16718
intro 16719
intro 16720
intro 16721
gen 16722
gen 16723
gen 16724
gen 16725
gen 16726
gen 16727
gen 16728
mp 847 16519 16729
intro 16730
imp 460 380
imp 341 16732
all 16733
+ 461 17
+ 16735 1
= 16736 5
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
imp 16734 16741
imp 16742 89
imp 16743 89
imp 341 16744
imp 16745 89
imp 16746 89
all 16747
+ 3299 1
= 16749 5
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
imp 383 16754
imp 16755 89
imp 16756 89
imp 341 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
spec 393 128 2640
spec 16762 5 16763
imp 822 292
imp 1096 16765
all 16766
all 16767
imp 16768 89
imp 1166 16769
imp 16770 89
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 789 740
imp 773 16778
all 16779
all 16780
imp 16781 89
all 16782
imp 2689 380
imp 341 16784
all 16785
imp 822 740
imp 1096 16787
all 16788
all 16789
imp 16790 89
all 16791
imp 16792 89
imp 6585 16793
imp 16786 16794
imp 341 16795
imp 15449 740
imp 604 16797
all 16798
all 16799
imp 16800 89
all 16801
imp 16802 89
imp 12007 16803
imp 383 16804
imp 341 16805
all 16806
= 1596 614
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
imp 611 16812
imp 16813 89
imp 16814 740
imp 604 16815
all 16816
all 16817
imp 16818 89
all 16819
imp 16820 89
imp 10853 16821
imp 383 16822
imp 341 16823
all 16824
all 16825
spec 753 142 2640
spec 16826 127 16827
spec 16807 17 16828
spec 16796 1 16829
mp 341 16830 2640
mp 16734 16831 2640
= 1429 16735
imp 16833 89
all 16834
imp 16835 89
= 1588 3299
imp 16837 89
all 16838
imp 16839 89
imp 16753 6585
imp 16840 16841
imp 123 12007
imp 11943 16843
all 16844
spec 140 142 2640
spec 16845 5904 16846
spec 16842 1 16847
= 5904 5904
spec 16834 5 2640
refl 5904
law 16851
mp 16849 16850 16852
intro 16853
mp 16836 16848 16854
mp 16740 16855 2640
mp 5184 16832 16856
imp 15449 292
imp 1265 16858
all 16859
all 16860
imp 16861 89
imp 5533 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
= 652 16156
imp 16871 89
all 16872
imp 16873 89
* 1 16156
+ 16875 142
= 5 16876
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
imp 16874 16881
imp 16882 89
= 142 15102
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
imp 15100 16888
imp 16889 89
= 127 15102
imp 16891 89
all 16892
imp 16893 89
imp 16894 89
imp 15100 16895
imp 16896 89
imp 16890 16897
imp 1096 16898
all 16899
all 16900
imp 16901 89
imp 16883 16902
imp 16903 89
imp 16904 89
all 16905
imp 2689 509
imp 341 16907
all 16908
imp 8405 590
imp 341 16910
all 16911
* 863 142
s 16913
= 184 16914
imp 16915 89
all 16916
imp 16917 89
* 1 16914
+ 16919 17
= 5 16920
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
imp 16918 16925
imp 16926 89
= 461 614
imp 16928 89
all 16929
imp 16930 89
imp 16931 89
imp 611 16932
imp 16933 89
imp 16934 628
imp 1265 16935
all 16936
all 16937
imp 16938 89
imp 16927 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 376 16944
imp 16912 16945
imp 586 16946
imp 376 465
imp 341 16948
all 16949
= 5 10976
imp 16951 89
all 16952
imp 16953 89
imp 16954 89
imp 10975 16955
imp 16956 89
= 605 782
imp 16958 89
all 16959
imp 16960 89
imp 16961 89
imp 779 16962
imp 16963 89
= 127 782
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
imp 779 16969
imp 16970 89
imp 16964 16971
imp 604 16972
all 16973
all 16974
imp 16975 89
imp 16957 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 460 16981
imp 16950 16982
imp 456 16983
all 16984
spec 644 1 2640
spec 643 5 16986
spec 16985 127 16987
spec 16947 17 16988
mp 337 16989 2640
mp 16909 16990 2640
= 16749 17
imp 16992 89
all 16993
imp 16994 89
= 128 3299
imp 16996 89
all 16997
imp 16998 89
= 143 3480
imp 17000 89
all 17001
imp 17002 89
+ 3480 1
= 17004 5
imp 17005 89
all 17006
imp 17007 89
imp 17008 725
imp 17003 17009
spec 11371 16735 11372
spec 17010 5 17011
+ 17 461
= 17013 16735
spec 16997 461 2640
spec 9588 461 9589
mp 17014 17015 17016
intro 17017
mp 16999 17012 17018
mp 16995 17019 2640
mp 132 16991 17020
= 3098 1383
imp 17022 89
all 17023
imp 17024 89
+ 1388 605
= 17 17026
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
imp 17025 17031
imp 17032 89
imp 15472 292
imp 1377 17034
all 17035
all 17036
imp 17037 89
imp 17033 17038
imp 17039 89
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
all 17044
imp 17045 89
spec 17044 1 2640
imp 822 16897
imp 1096 17048
all 17049
all 17050
imp 17051 89
imp 16883 17052
imp 17053 89
spec 16865 17 2640
mp 16883 2640 2640
= 461 15377
imp 17057 89
all 17058
imp 17059 89
imp 17060 89
imp 15375 17061
imp 17062 89
= 142 15377
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
imp 15375 17068
imp 17069 89
imp 17063 17070
imp 8193 17071
= 461 782
imp 17073 89
all 17074
imp 17075 89
imp 17076 89
imp 779 17077
imp 17078 89
imp 16964 17079
imp 1377 17080
all 17081
spec 17082 5 2640
spec 17072 1 17083
mp 1096 17084 2640
* 395 813
s 17086
= 7 17087
imp 17088 89
all 17089
imp 17090 89
* 1 17087
+ 17092 5
= 1334 17093
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
imp 17091 17098
imp 17099 89
imp 17100 17063
imp 8193 17101
imp 15472 16964
imp 1377 17103
all 17104
spec 17105 5 2640
spec 17102 1 17106
mp 1096 17107 2640
mp 822 17108 2640
mp 16890 17085 17109
intro 17110
intro 17111
gen 17112
gen 17113
mp 17051 17056 17114
intro 17115
mp 17054 17055 17116
intro 17117
mp 16867 17047 17118
intro 17119
intro 17120
mp 16901 2640 2640
intro 17122
intro 17123
mp 16903 2640 17124
intro 17125
dne 17126
mp 16901 17121 17127
intro 17128
intro 17056
intro 17130
mp 16903 2640 17131
intro 17132
dne 17133
mp 16883 17129 17134
intro 17135
mp 16904 17136 2640
mp 17046 2640 17137
intro 17138
gen 17139
mp 16906 17021 17140
intro 17141
dne 17142
mp 16870 2640 17143
intro 17144
gen 17145
mp 16783 16857 17146
intro 17147
dne 17148
intro 17149
mp 16740 2640 2640
intro 17151
intro 17152
mp 16742 2640 17153
intro 17154
dne 17155
mp 16740 17150 17156
intro 17157
mp 16734 2640 2640
intro 17159
intro 17160
mp 16742 2640 17161
intro 17162
dne 17163
mp 16734 17158 17164
intro 17165
mp 16743 2640 2640
intro 17167
intro 17168
mp 16745 2640 17169
intro 17170
dne 17171
mp 16743 17166 17172
intro 17173
mp 341 2640 2640
intro 17175
intro 17176
mp 16745 2640 17177
intro 17178
dne 17179
mp 341 17174 17180
intro 17181
mp 16746 17182 2640
mp 16777 2640 17183
intro 17184
gen 17185
mp 16748 16764 17186
intro 17187
dne 17188
gen 17189
gen 17190
gen 17191
gen 17192
mp 806 16731 17193
intro 17194
imp 789 16897
imp 2139 17196
all 17197
all 17198
imp 17199 89
all 17200
imp 17201 89
imp 376 17202
all 17203
spec 17203 5 2640
mp 7363 17205 7389
intro 17206
= 184 651
imp 17208 89
all 17209
imp 17210 89
imp 17211 17196
all 17212
all 17213
imp 17214 89
all 17215
imp 17216 89
imp 516 17217
imp 17203 17218
all 17219
imp 277 741
all 17221
all 17222
imp 17223 89
all 17224
imp 17225 89
imp 16107 17226
ind 17203
= 0 285
imp 17229 89
all 17230
imp 17231 89
imp 17232 89
imp 283 17233
imp 17234 89
imp 15109 17235
imp 277 17236
all 17237
all 17238
spec 17224 0 2640
mp 17239 17240 16125
intro 17241
intro 17242
mp 17227 17228 17243
mp 376 2640 2640
imp 822 628
imp 6435 17246
all 17247
all 17248
imp 17249 89
all 17250
imp 17251 89
imp 15384 89
all 17253
imp 789 89
all 17255
imp 17256 89
= 813 285
imp 17258 89
all 17259
imp 17260 89
imp 17261 89
imp 283 17262
imp 17263 89
imp 17264 89
all 17265
imp 17266 89
all 17267
spec 432 461 2640
spec 17268 142 17269
spec 17257 5 17270
imp 15449 16971
imp 867 17272
all 17273
all 17274
imp 17275 89
all 17276
imp 17277 89
* 651 461
s 17279
= 184 17280
imp 17281 89
all 17282
imp 17283 89
* 1 17280
+ 17285 17
= 5 17286
imp 17287 89
all 17288
imp 17289 89
imp 17290 89
imp 17284 17291
imp 17292 89
imp 17079 16971
imp 773 17294
all 17295
all 17296
imp 17297 89
imp 17293 17298
imp 17299 89
imp 17300 89
all 17301
imp 2689 2190
imp 341 17303
all 17304
* 653 605
s 17306
= 184 17307
imp 17308 89
all 17309
imp 17310 89
* 1 17307
+ 17312 17
= 5 17313
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
imp 17311 17318
imp 17319 89
= 605 815
imp 17321 89
all 17322
imp 17323 89
imp 17324 89
imp 812 17325
imp 17326 89
= 127 815
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
imp 812 17332
imp 17333 89
imp 17327 17334
imp 1096 17335
all 17336
all 17337
imp 17338 89
imp 17320 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 2689 17344
imp 17305 17345
imp 5144 17346
imp 376 2927
imp 341 17348
all 17349
= 5 16558
imp 17351 89
all 17352
imp 17353 89
imp 17354 89
imp 16557 17355
imp 17356 89
= 612 15442
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
imp 15440 17362
imp 17363 89
= 127 15442
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
imp 15440 17369
imp 17370 89
imp 17364 17371
imp 604 17372
all 17373
all 17374
imp 17375 89
imp 17357 17376
imp 17377 89
imp 17378 89
all 17379
imp 17380 89
imp 8405 17381
imp 17350 17382
imp 7572 17383
all 17384
= 780 614
imp 17386 89
all 17387
imp 17388 89
imp 17389 89
imp 611 17390
imp 17391 89
imp 17392 628
imp 604 17393
all 17394
all 17395
imp 17396 89
imp 600 17397
imp 17398 89
imp 17399 89
all 17400
imp 17401 89
imp 376 17402
imp 593 17403
imp 586 17404
all 17405
all 17406
spec 644 5 2640
spec 17407 127 17408
spec 17385 17 17409
spec 17347 1 17410
mp 456 17411 2640
= 8 612
imp 17413 89
all 17414
imp 17415 89
imp 17416 2190
imp 341 17417
spec 17418 1 2640
mp 341 17419 2640
= 143 605
imp 17421 89
all 17422
imp 17423 89
imp 5184 123
imp 7465 17425
spec 140 1 2640
spec 139 127 17427
spec 17426 461 17428
mp 460 17429 2640
mp 17424 17430 2640
mp 8405 17420 17431
intro 17432
intro 17433
gen 17434
mp 468 17412 17435
= 3306 142
imp 17437 89
all 17438
imp 17439 89
imp 10853 123
imp 15589 17441
spec 139 605 17427
spec 17442 127 17443
* 651 612
s 17445
= 7 17446
imp 17447 89
all 17448
imp 17449 89
* 1 17446
+ 17451 5
= 780 17452
imp 17453 89
all 17454
imp 17455 89
imp 17456 89
imp 17450 17457
imp 17458 89
= 8 780
imp 17460 89
all 17461
imp 17462 89
imp 17459 17463
imp 822 3082
all 17465
= 8 1334
imp 17467 89
all 17468
imp 17469 89
imp 16546 17470
all 17471
all 17472
spec 649 605 2640
spec 17473 461 17474
spec 17466 17 17475
spec 17464 1 17476
mp 15384 17477 2640
mp 17416 17444 17478
mp 17440 17479 2640
mp 460 17436 17480
imp 15472 17334
imp 6095 17482
all 17483
all 17484
imp 17485 89
all 17486
imp 17487 89
spec 17486 1 2640
= 5 461
imp 17490 89
= 755 612
imp 17492 89
all 17493
imp 17494 89
= 605 16659
imp 17496 89
all 17497
imp 17498 89
imp 17499 89
imp 16658 17500
imp 17501 89
= 142 16659
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
imp 16658 17507
imp 17508 89
imp 17502 17509
imp 17495 17510
= 461 15442
imp 17512 89
all 17513
imp 17514 89
imp 17515 89
imp 15440 17516
imp 17517 89
imp 17364 17518
imp 1265 17519
all 17520
spec 17521 5 2640
spec 17511 1 17522
mp 773 17523 2640
* 395 1334
s 17525
= 7 17526
imp 17527 89
all 17528
imp 17529 89
* 1 17526
+ 17531 5
= 1596 17532
imp 17533 89
all 17534
imp 17535 89
imp 17536 89
imp 17530 17537
imp 17538 89
imp 17539 17502
imp 17495 17540
imp 15496 17364
imp 1265 17542
all 17543
spec 17544 5 2640
spec 17541 1 17545
mp 773 17546 2640
mp 15449 17547 2640
mp 17079 17524 17548
intro 17549
spec 15591 461 15592
spec 15598 461 15599
mp 867 17552 2640
mp 4436 17551 17553
mp 17491 17554 2640
mp 773 17550 17555
mp 16971 2640 17556
intro 17557
* 6 780
s 17559
= 184 17560
imp 17561 89
all 17562
imp 17563 89
* 1 17560
+ 17565 17
= 142 17566
imp 17567 89
all 17568
imp 17569 89
imp 17570 89
imp 17564 17571
imp 17572 89
subst 1719 5 461 2640 5852
* 863 813
s 17575
= 7 17576
imp 17577 89
all 17578
imp 17579 89
* 1 17576
+ 17581 5
= 1334 17582
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
imp 17580 17587
imp 17588 89
* 1381 780
s 17590
= 7 17591
imp 17592 89
all 17593
imp 17594 89
* 1 17591
+ 17596 5
= 142 17597
imp 17598 89
all 17599
imp 17600 89
imp 17601 89
imp 17595 17602
imp 17603 89
= 652 17576
imp 17605 89
all 17606
imp 17607 89
+ 17581 142
= 1334 17609
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
imp 17608 17614
imp 17615 89
* 1381 1334
s 17617
= 2388 17618
imp 17619 89
all 17620
imp 17621 89
* 1 17618
+ 17623 461
= 1596 17624
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
imp 17622 17629
imp 17630 89
= 7 17618
imp 17632 89
all 17633
imp 17634 89
+ 17623 5
= 1596 17636
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
imp 17635 17641
imp 17642 89
imp 17643 3147
imp 17631 17644
* 2540 1596
s 17646
= 184 17647
imp 17648 89
all 17649
imp 17650 89
* 1 17647
+ 17652 17
= 2426 17653
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 17651 17658
imp 17659 89
= 7 17647
imp 17661 89
all 17662
imp 17663 89
+ 17652 5
= 2426 17665
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
imp 17664 17670
imp 17671 89
imp 17672 119
imp 17660 17673
all 17674
* 395 2426
s 17676
= 184 17677
imp 17678 89
all 17679
imp 17680 89
* 1 17677
+ 17682 17
= 2389 17683
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
imp 17681 17688
imp 17689 89
= 7 17677
imp 17691 89
all 17692
imp 17693 89
+ 17682 5
= 2389 17695
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
imp 17694 17700
imp 17701 89
imp 17702 119
imp 17690 17703
all 17704
all 17705
= 2418 555
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
imp 553 17711
imp 17712 89
= 2418 707
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
imp 706 17718
imp 17719 89
imp 17720 119
imp 17713 17721
all 17722
all 17723
all 17724
spec 720 813 2640
spec 17725 780 17726
spec 17706 461 17727
spec 17675 127 17728
spec 17645 1 17729
mp 17616 17730 2640
mp 17589 17731 2640
subst 17604 127 1 17732 2640
intro 17733
* 6 1334
s 17735
= 184 17736
imp 17737 89
all 17738
imp 17739 89
* 1 17736
+ 17741 17
= 1596 17742
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
imp 17740 17747
imp 17748 89
subst 4194 461 5 17574 4807
subst 17749 5 461 17750 2640
mp 17589 17734 17751
subst 17573 461 5 17574 17752
mp 16971 2640 17753
intro 17754
mp 17491 17558 17755
intro 17756
dne 17757
intro 17758
intro 17759
gen 17760
gen 17761
mp 17275 17489 17762
intro 17763
intro 17764
mp 17297 2640 2640
intro 17766
intro 17767
mp 17299 2640 17768
intro 17769
dne 17770
mp 17297 17765 17771
intro 17772
mp 17293 2640 2640
intro 17774
intro 17775
mp 17299 2640 17776
intro 17777
dne 17778
mp 17293 17773 17779
intro 17780
mp 17300 17781 2640
mp 17488 2640 17782
intro 17783
gen 17784
mp 17302 17481 17785
intro 17786
dne 17787
mp 17278 2640 17788
intro 17789
gen 17790
mp 17254 17271 17791
intro 17792
dne 17793
mp 17252 2640 17794
intro 17795
gen 17796
mp 17201 17245 17797
intro 17798
dne 17799
intro 17800
= 25 183
imp 17802 89
all 17803
imp 17804 89
imp 201 123
imp 17805 17806
spec 139 208 17427
spec 17807 17 17808
spec 117 1 2640
mp 117 17809 17810
mp 516 17811 2640
mp 376 17801 17812
intro 17813
intro 17814
gen 17815
mp 17220 17244 17816
mp 17204 17207 17817
intro 17818
intro 17819
intro 17820
gen 17821
gen 17822
gen 17823
gen 17824
mp 754 17195 17825
intro 17826
+ 563 5
= 17828 461
imp 17829 89
all 17830
imp 17831 89
imp 17832 89
imp 706 17833
imp 17834 89
+ 563 17
= 17836 461
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
imp 553 17841
imp 17842 89
= 755 17280
imp 17844 89
all 17845
imp 17846 89
* 17280 1
+ 17848 127
= 17849 605
imp 17850 89
all 17851
imp 17852 89
imp 17853 89
imp 17847 17854
imp 17855 89
= 7 17280
imp 17857 89
all 17858
imp 17859 89
+ 17848 5
= 17861 605
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
imp 17860 17866
imp 17867 89
imp 17868 2097
imp 17856 17869
* 17307 1
+ 17871 17
= 17872 612
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
imp 17311 17877
imp 17878 89
= 7 17307
imp 17880 89
all 17881
imp 17882 89
+ 17871 5
= 17884 612
imp 17885 89
all 17886
imp 17887 89
imp 17888 89
imp 17883 17889
imp 17890 89
imp 17891 119
imp 17879 17892
all 17893
= 677 780
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
imp 676 17899
imp 17900 89
= 401 780
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
imp 399 17906
imp 17907 89
imp 17908 119
imp 17901 17909
all 17910
all 17911
spec 696 142 2640
spec 17912 278 17913
spec 17894 5 17914
spec 17870 1 17915
+ 17285 5
= 605 17917
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
imp 17860 17922
imp 17923 89
imp 17924 17868
* 607 1
+ 17926 5
= 17927 612
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
imp 611 17932
imp 17933 89
imp 621 17934
all 17935
= 780 285
imp 17937 89
all 17938
imp 17939 89
imp 17940 89
imp 283 17941
imp 17942 89
= 415 780
imp 17944 89
all 17945
imp 17946 89
imp 17947 89
imp 283 17948
imp 17949 89
imp 17943 17950
all 17951
all 17952
spec 701 142 2640
spec 17953 127 17954
spec 17936 17 17955
spec 17925 5 17956
mp 562 17957 2640
mp 17843 17916 17958
spec 17925 1 17956
mp 714 17960 2640
mp 17835 17959 17961
intro 17962
intro 17963
gen 17964
gen 17965
gen 17966
gen 17967
gen 17968
mp 721 17827 17969
intro 17970
mp 283 2640 2640
intro 17972
intro 17973
mp 291 2640 17974
intro 17975
dne 17976
mp 283 2640 17977
mp 289 2640 2640
intro 17979
intro 17980
mp 291 2640 17981
intro 17982
dne 17983
spec 17838 1 2640
* 521 5
+ 17986 17
= 17987 1
subst 2632 142 285 2640 4950
= 17987 42
= 563 554
spec 66 279 2640
spec 17991 1 17992
refl 415
law 17994
subst 17990 414 284 17993 17995
subst 17988 285 142 17989 17996
mp 416 17985 17997
intro 17998
mp 17840 2640 17999
intro 18000
gen 18001
mp 288 17984 18002
intro 18003
dne 18004
mp 419 17978 18005
intro 18006
intro 18007
gen 18008
gen 18009
gen 18010
gen 18011
mp 702 17971 18012
intro 18013
imp 663 89
all 18015
+ 658 17
= 659 18017
= 4925 9587
= 142 127
imp 18019 18020
spec 4934 17 4935
spec 18021 658 18022
+ 6329 142
= 18024 1
+ 6316 127
+ 6329 127
= 18026 18027
= 755 653
imp 18029 89
all 18030
imp 18031 89
= 652 863
imp 18033 89
all 18034
imp 18035 89
+ 1116 127
= 18037 605
+ 6316 142
= 18039 605
imp 18040 219
imp 18038 18041
imp 18036 18042
= 2388 1381
imp 18044 89
all 18045
imp 18046 89
+ 1269 142
= 18048 612
* 863 1
+ 18050 461
= 18051 612
imp 18052 219
imp 18049 18053
imp 18047 18054
all 18055
= 3098 2540
imp 18057 89
all 18058
imp 18059 89
+ 1382 461
= 18061 780
* 1381 1
+ 18063 17
= 18064 780
imp 18065 219
imp 18062 18066
imp 18060 18067
all 18068
all 18069
= 652 2505
imp 18071 89
all 18072
imp 18073 89
+ 2541 127
= 18075 813
* 2540 1
+ 18077 17
= 18078 813
imp 18079 219
imp 18076 18080
imp 18074 18081
all 18082
all 18083
all 18084
all 8453
spec 671 461 2640
spec 18086 142 18087
spec 18085 17 18088
spec 18070 127 18089
spec 18056 1 18090
spec 18043 5 18091
mp 18032 18092 2640
mp 663 18093 2640
mp 660 18094 2640
mp 123 11285 18095
= 2388 863
imp 18097 89
all 18098
imp 18099 89
= 18024 605
= 18026 605
imp 18102 376
imp 18101 18103
imp 18100 18104
= 3098 1381
imp 18106 89
all 18107
imp 18108 89
+ 1269 461
= 18110 612
+ 18050 142
= 18112 612
imp 18113 219
imp 18111 18114
imp 18109 18115
all 18116
= 2368 2540
imp 18118 89
all 18119
imp 18120 89
+ 1382 605
= 18122 780
imp 18123 18066
imp 18121 18124
all 18125
all 18126
spec 18085 127 18088
spec 18127 17 18128
spec 18117 5 18129
spec 18105 1 18130
mp 657 18131 2640
mp 660 18132 2640
mp 663 18133 2640
mp 219 18096 18134
subst 1719 5 1 18135 5852
subst 1783 1 5 18136 6189
refl 18017
law 18138
subst 18028 5 1 18137 18139
= 1 18037
refl 662
law 18142
subst 18141 662 461 2640 18143
subst 4795 662 18017 18140 18144
subst 18025 461 18017 18145 2640
mp 18018 18023 18146
mp 6328 2640 18147
intro 18148
gen 18149
mp 18016 2640 18150
intro 18151
dne 18152
mp 37 2640 18153
intro 18154
gen 18155
mp 680 2640 18156
intro 18157
dne 18158
intro 18159
mp 688 2640 2640
intro 18161
intro 18162
mp 690 2640 18163
intro 18164
dne 18165
mp 688 18160 18166
intro 18167
mp 399 2640 2640
intro 18169
intro 18170
mp 690 2640 18171
intro 18172
dne 18173
mp 399 18168 18174
intro 18175
mp 691 18176 2640
intro 18177
mp 681 2640 2640
intro 18179
intro 18180
mp 683 2640 18181
intro 18182
dne 18183
mp 681 18178 18184
intro 18185
intro 10587
intro 18187
mp 683 2640 18188
intro 18189
dne 18190
mp 676 18186 18191
intro 18192
mp 684 18193 2640
intro 18194
intro 18195
gen 18196
gen 18197
gen 18198
gen 18199
mp 697 18014 18200
intro 18201
s 18024
+ 18203 1
= 18204 18024
imp 18205 89
all 18206
imp 18207 89
spec 196 659 2640
+ 18037 1
= 18210 18024
imp 18211 89
all 18212
imp 18213 89
= 18204 18037
imp 18215 89
all 18216
imp 18217 89
+ 11021 461
s 18219
+ 18220 1
* 863 17
+ 18222 142
= 18221 18223
imp 18224 89
all 18225
imp 18226 89
+ 18223 1
= 18228 5
imp 18229 89
all 18230
imp 18231 89
= 18221 5
imp 18233 89
all 18234
imp 18235 89
imp 18232 18236
imp 18227 18237
* 1381 142
+ 18239 605
s 18240
+ 18241 1
= 18242 17
imp 18243 89
all 18244
imp 18245 89
= 18242 5
imp 18247 89
all 18248
imp 18249 89
imp 123 18250
imp 18246 18251
all 18252
s 659
spec 140 18254 2640
spec 18253 662 18255
spec 18238 659 18256
+ 6329 653
+ 18258 1
= 18259 18037
imp 18260 89
all 18261
imp 18262 89
= 18204 18258
imp 18264 89
all 18265
imp 18266 89
+ 11021 863
= 18221 18268
imp 18269 89
all 18270
imp 18271 89
+ 18268 1
= 18273 5
imp 18274 89
all 18275
imp 18276 89
imp 18277 18236
imp 18272 18278
+ 658 651
spec 18253 18280 18255
spec 18279 662 18281
+ 6329 651
+ 18283 1
= 18284 18258
imp 18285 89
all 18286
imp 18287 89
= 18204 18283
imp 18289 89
all 18290
imp 18291 89
+ 11021 653
= 18221 18293
imp 18294 89
all 18295
imp 18296 89
+ 18293 1
= 18298 5
imp 18299 89
all 18300
imp 18301 89
imp 18302 18236
imp 18297 18303
+ 658 395
spec 18253 18305 18255
spec 18304 18280 18306
= 18254 18305
= 18203 1
imp 18309 18236
spec 125 18254 2640
spec 18310 18305 18311
= 1 18283
addS 658 127
law 18314
refl 18305
law 18316
subst 18313 18305 18254 18315 18317
mp 18308 18312 18318
mp 18292 18307 18319
+ 6329 1
= 18321 6329
imp 18322 89
all 18323
imp 18324 89
+ 11021 1
= 18326 11021
imp 18327 89
all 18328
imp 18329 89
+ 11021 5
= 18298 18331
imp 18332 89
all 18333
imp 18334 89
imp 2684 18335
imp 18330 18336
+ 18239 1
= 18338 18239
imp 18339 89
all 18340
imp 18341 89
+ 18239 17
+ 18343 1
+ 18239 5
= 18344 18345
imp 18346 89
all 18347
imp 18348 89
imp 123 18349
imp 18342 18350
all 18351
+ 15768 1
= 18353 127
imp 18354 89
all 18355
imp 18356 89
+ 15768 17
+ 18358 1
= 18359 150
imp 18360 89
all 18361
imp 18362 89
imp 123 18363
imp 18357 18364
all 18365
all 18366
spec 159 658 2640
spec 18367 658 18368
spec 18352 395 18369
spec 18337 651 18370
spec 107 658 2640
mp 18325 18371 18372
mp 657 18373 2640
mp 18288 18320 18374
mp 18267 18282 18375
+ 1116 1
= 18377 18037
imp 18378 89
all 18379
imp 18380 89
= 18259 1116
imp 18382 89
all 18383
imp 18384 89
= 18273 18222
imp 18386 89
all 18387
imp 18388 89
+ 18222 1
= 18390 5
imp 18391 89
all 18392
imp 18393 89
imp 18394 18277
imp 18389 18395
+ 18239 1381
+ 18397 1
= 18398 17
imp 18399 89
all 18400
imp 18401 89
= 18398 5
imp 18403 89
all 18404
imp 18405 89
imp 123 18406
imp 18402 18407
all 18408
spec 140 18280 2640
spec 18409 661 18410
spec 18396 662 18411
* 653 183
+ 18413 1
= 18414 1116
imp 18415 89
all 18416
imp 18417 89
= 18259 18413
imp 18419 89
all 18420
imp 18421 89
* 863 395
= 18273 18423
imp 18424 89
all 18425
imp 18426 89
+ 18423 1
= 18428 5
imp 18429 89
all 18430
imp 18431 89
imp 18432 18277
imp 18427 18433
* 651 6
spec 18409 18435 18410
spec 18434 661 18436
= 18280 18435
= 18258 1
imp 18439 18277
spec 125 18280 2640
spec 18440 18435 18441
= 1 18413
mulS 651 5
law 18444
refl 18435
law 18446
subst 18443 18435 18280 18445 18447
mp 18438 18442 18448
mp 18422 18437 18449
= 18428 1269
imp 18451 89
all 18452
imp 18453 89
imp 7486 18454
imp 11020 18455
= 2368 1381
imp 18457 89
all 18458
imp 18459 89
* 1381 17
+ 18461 1
= 18462 1382
imp 18463 89
all 18464
imp 18465 89
imp 123 18466
imp 18460 18467
all 18468
= 2965 127
imp 18470 89
all 18471
imp 18472 89
* 2540 17
+ 18474 1
= 18475 163
imp 18476 89
all 18477
imp 18478 89
imp 123 18479
imp 18473 18480
all 18481
all 18482
spec 172 651 2640
spec 18483 651 18484
spec 18469 6 18485
spec 18456 1 18486
mp 11016 18487 11055
mp 201 18488 2640
mp 18418 18450 18489
mp 18385 18412 18490
= 662 662
spec 18379 17 2640
mp 18492 18493 18143
intro 18494
mp 18381 18491 18495
mp 18263 18376 18496
mp 18218 18257 18497
= 662 659
= 18037 1
imp 18500 18232
spec 125 662 2640
spec 18501 659 18502
= 1 18024
refl 659
law 18505
subst 18504 659 461 2640 18506
subst 18500 461 659 18507 2640
mp 18499 18503 18508
mp 18214 18498 18509
mp 18208 18209 18510
intro 18511
imp 219 89
spec 251 1 2640
spec 250 5 18514
mp 18513 18515 2640
mp 201 18512 18516
intro 18517
dne 18518
intro 18519
intro 18520
intro 18521
gen 18522
gen 18523
gen 18524
gen 18525
gen 18526
gen 18527
mp 672 18202 18528
intro 18529
+ 5 284
= 18531 142
spec 7463 284 2640
* 5 521
+ 17 18534
= 18535 1
spec 5822 284 5823
subst 18536 285 142 17989 18537
mp 18532 18533 18538
intro 18539
mp 7465 2640 18540
intro 18541
gen 18542
mp 288 17984 18543
intro 18544
dne 18545
intro 18546
gen 18547
gen 18548
gen 18549
gen 18550
mp 650 18530 18551
intro 18552
s 8477
* 18554 1
* 17280 17
s 18556
= 18555 18557
imp 18558 89
all 18559
imp 18560 89
imp 2050 18561
all 18562
imp 18563 89
all 18564
imp 219 465
imp 341 18566
all 18567
* 6 605
s 18569
* 18570 1
* 15371 17
s 18572
= 18571 18573
imp 18574 89
all 18575
imp 18576 89
imp 516 18577
all 18578
imp 18579 89
all 18580
imp 18581 89
imp 18568 18582
imp 456 18583
spec 535 17 2640
spec 18584 5 18585
mp 586 18586 2640
mp 593 18587 2640
+ 17285 127
= 5 18589
imp 18590 89
all 18591
imp 18592 89
imp 18593 89
imp 17847 18594
imp 18595 89
imp 789 16971
imp 773 18597
all 18598
all 18599
imp 18600 89
imp 18596 18601
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
s 17986
* 520 461
+ 18608 17
* 18607 18609
+ 461 18610
= 18611 555
imp 18612 89
all 18613
imp 18614 89
imp 18615 89
imp 553 18616
imp 18617 89
* 17307 127
s 18619
* 17306 612
+ 18621 142
* 18620 18622
+ 612 18623
= 18624 614
imp 18625 89
all 18626
imp 18627 89
imp 18628 89
imp 611 18629
imp 18630 89
imp 621 18631
imp 604 18632
all 18633
all 18634
imp 18635 89
imp 18618 18636
imp 18637 89
s 414
* 278 142
+ 18640 5
* 18639 18641
+ 142 18642
spec 18604 18643 2640
= 25 520
imp 18645 89
all 18646
imp 18647 89
imp 136 15597
spec 190 5 2640
spec 18649 278 18650
= 143 520
imp 18652 89
all 18653
imp 18654 89
imp 5184 136
imp 8397 18656
imp 123 725
imp 1414 18658
all 18659
spec 140 5 2640
spec 18660 127 18661
spec 18657 278 18662
mp 7383 18663 2640
+ 15274 1
= 18665 520
imp 18666 89
all 18667
imp 18668 89
= 143 15274
imp 18670 89
all 18671
imp 18672 89
* 51 461
= 1429 18674
imp 18675 89
all 18676
imp 18677 89
+ 18674 1
= 18679 5
imp 18680 89
all 18681
imp 18682 89
imp 18683 5184
imp 18678 18684
spec 6588 11148 6589
spec 18685 278 18686
= 127 11148
spec 10166 11148 10167
= 1 15274
spec 56 127 2640
refl 11148
law 18692
subst 18690 11148 127 18691 18693
mp 18688 18689 18694
mp 18673 18687 18695
= 143 142
imp 18697 89
all 18698
imp 18699 89
= 18679 658
imp 18701 89
all 18702
imp 18703 89
imp 5184 18704
imp 8353 18705
= 328 653
imp 18707 89
all 18708
imp 18709 89
+ 10750 1
= 18711 1116
imp 18712 89
all 18713
imp 18714 89
imp 123 18715
imp 18710 18716
all 18717
= 18711 163
imp 18719 89
all 18720
imp 18721 89
imp 123 18722
imp 586 18723
all 18724
all 18725
spec 172 51 2640
spec 18726 183 18727
spec 18718 127 18728
spec 18706 127 18729
spec 332 17 2640
mp 8349 18730 18731
spec 107 127 2640
mp 18700 18732 18733
mp 18669 18696 18734
mp 18655 18664 18735
mp 18648 18651 18736
mp 553 2640 18737
* 1 18641
+ 18739 142
* 18740 279
+ 18741 5
= 18643 18742
spec 18613 18740 2640
s 563
* 18745 18609
+ 461 18746
* 1 18609
+ 18748 461
* 18749 521
+ 18750 17
= 18747 18751
s 17848
* 17279 605
+ 18754 5
* 18753 18755
+ 605 18756
* 1 18755
+ 18758 605
* 18759 17280
+ 18760 5
= 18757 18761
all 18762
s 17871
* 17306 17
+ 18765 5
* 18764 18766
+ 17 18767
* 1 18766
+ 18769 17
* 18770 17307
+ 18771 5
= 18768 18772
all 18773
all 18774
spec 548 278 2640
spec 18775 142 18776
spec 18763 5 18777
spec 18752 1 18778
mp 18743 18744 18779
intro 18780
mp 18615 18738 18781
intro 18782
mp 18618 2640 18783
= 17926 18623
imp 18785 89
all 18786
imp 18787 89
* 16521 1
= 18789 5
imp 18790 89
all 18791
imp 18792 89
+ 780 5
= 18794 16558
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
imp 16557 18799
imp 18800 89
imp 18793 18801
imp 16565 18802
+ 18754 127
* 18557 18804
= 184 16567
imp 18806 89
all 18807
imp 18808 89
+ 16572 17
= 813 18810
imp 18811 89
all 18812
imp 18813 89
imp 18814 89
imp 18809 18815
imp 18816 89
* 16567 1
= 18818 5
imp 18819 89
all 18820
imp 18821 89
+ 813 5
= 18823 18810
imp 18824 89
all 18825
imp 18826 89
imp 18827 89
imp 18809 18828
imp 18829 89
imp 18822 18830
imp 18817 18831
all 18832
= 184 17087
imp 18834 89
all 18835
imp 18836 89
+ 17092 17
= 1334 18838
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
imp 18837 18843
imp 18844 89
* 17087 1
= 18846 5
imp 18847 89
all 18848
imp 18849 89
+ 1334 5
= 18851 18838
imp 18852 89
all 18853
imp 18854 89
imp 18855 89
imp 18837 18856
imp 18857 89
imp 18850 18858
imp 18845 18859
all 18860
all 18861
= 1596 555
imp 18863 89
all 18864
imp 18865 89
imp 18866 89
imp 553 18867
imp 18868 89
+ 1596 5
= 18870 555
imp 18871 89
all 18872
imp 18873 89
imp 18874 89
imp 553 18875
imp 18876 89
imp 567 18877
imp 18869 18878
all 18879
all 18880
all 18881
spec 581 605 2640
spec 18882 461 18883
spec 18862 5 18884
spec 18833 1 18885
spec 18803 18805 18886
mp 621 18887 2640
= 17926 18620
imp 18889 89
all 18890
imp 18891 89
* 863 612
s 18893
* 18894 142
s 18895
= 18789 18896
imp 18897 89
all 18898
imp 18899 89
* 18896 5
= 18789 18901
imp 18902 89
all 18903
imp 18904 89
imp 18900 18905
= 18818 17
imp 18907 89
all 18908
imp 18909 89
= 18818 69
imp 18911 89
all 18912
imp 18913 89
imp 18910 18914
all 18915
spec 361 18554 2640
spec 18916 18557 18917
spec 18906 18804 18918
* 6 612
s 18920
* 18921 1
= 18922 18896
imp 18923 89
all 18924
imp 18925 89
imp 7943 18926
spec 18927 5 2640
mp 604 18928 2640
mp 18892 18919 18929
mp 18788 18888 18930
intro 18931
intro 18932
gen 18933
gen 18934
mp 18635 18784 18935
intro 18936
mp 18638 18644 18937
intro 18938
mp 18606 2640 18939
intro 18940
gen 18941
mp 18565 18588 18942
intro 18943
dne 18944
intro 18945
intro 18946
intro 18947
gen 18948
gen 18949
gen 18950
gen 18951
mp 645 18553 18952
intro 18953
mp 553 2640 2640
intro 18955
intro 18956
mp 561 2640 18957
intro 18958
dne 18959
mp 553 2640 18960
mp 559 2640 2640
intro 18962
intro 18963
mp 561 2640 18964
intro 18965
dne 18966
+ 605 17
= 18968 18589
imp 18969 89
all 18970
imp 18971 89
= 17848 17
imp 18973 89
all 18974
+ 17312 142
= 4352 18976
imp 18977 89
all 18978
imp 18979 89
* 8 17280
+ 18981 127
= 18968 18982
spec 18978 8 2640
* 18 17307
+ 18985 142
= 9587 18986
* 5 17280
+ 18988 127
subst 4658 605 18989 2640 4767
* 17 17307
+ 18991 142
+ 18992 1
= 18993 18986
* 17307 5
= 1 18995
refl 17848
law 18997
subst 18996 17848 17 2640 18998
subst 1871 17 17848 18999 6338
+ 18992 18995
= 19001 1
* 1 7041
* 5 7041
+ 909 127
+ 19004 19005
+ 5 19006
+ 4100 19007
+ 19003 19008
+ 1 19009
= 1 18986
= 18986 1
+ 19004 909
+ 5 19013
+ 4100 19014
+ 19003 19015
+ 1 19016
+ 19017 127
* 5 7101
* 17 7101
+ 19020 9179
+ 17 19021
+ 1022 19022
+ 19019 19023
+ 5 19024
+ 19025 142
= 19026 1
+ 19016 127
+ 1 19028
+ 19024 142
+ 5 19030
= 19031 8
= 19030 1
+ 19015 127
+ 19003 19034
+ 19023 142
+ 19019 19036
+ 19019 1
= 19037 19038
= 19036 1
+ 19014 127
+ 4100 19041
+ 19022 142
+ 1022 19043
+ 1022 1
= 19044 19045
= 19043 1
+ 19013 127
+ 5 19048
+ 19021 142
+ 17 19050
= 19051 25
+ 19021 1
+ 9179 1
+ 19020 19054
= 19053 19055
* 605 612
* 127 19057
+ 19058 5
+ 19059 1
+ 19058 8
= 19060 19061
all 19062
spec 23 19004 2640
spec 19063 909 19064
spec 19056 127 19065
refl 19049
law 19067
subst 19052 19048 19006 19066 19068
+ 19022 1
+ 17 19053
= 19070 19071
spec 5765 19013 5766
spec 19072 127 19073
subst 19047 19049 19007 19069 19074
refl 19042
law 19076
subst 19046 19041 19007 19075 19077
+ 19023 1
+ 1022 19070
= 19079 19080
+ 9310 5
+ 19082 1
+ 9310 8
= 19083 19084
all 19085
spec 23 4100 2640
spec 19086 19014 19087
spec 19081 127 19088
subst 19040 19042 19008 19078 19089
refl 19035
law 19091
subst 19039 19034 19008 19090 19092
+ 19024 1
+ 19019 19079
= 19094 19095
* 17 19057
+ 19097 5
+ 19098 1
+ 19097 8
= 19099 19100
all 19101
spec 23 19003 2640
spec 19102 19015 19103
spec 19096 127 19104
subst 19033 19035 19009 19093 19105
refl 19029
law 19107
subst 19032 19028 19009 19106 19108
+ 19025 1
+ 5 19094
= 19110 19111
spec 23 1 2640
spec 22 19016 19113
spec 19112 127 19114
subst 19027 19029 19010 19109 19115
= 18986 4925
= 18985 1
+ 7041 461
+ 51 19119
* 13 19120
+ 7101 605
+ 51 19122
* 9997 19123
= 19124 1
+ 19003 4100
+ 1 19126
+ 19127 19014
+ 19019 1022
+ 5 19129
+ 19130 19022
= 19131 1
+ 19126 19014
+ 1 19133
+ 19129 19022
+ 5 19135
= 19136 8
+ 19129 1
+ 19019 19045
= 19138 19139
spec 19102 4100 19103
spec 19140 19014 19141
refl 19134
law 19143
subst 19137 19133 19016 19142 19144
+ 19130 1
+ 5 19138
= 19146 19147
spec 22 19126 19113
spec 19148 19014 19149
subst 19132 19134 19017 19145 19150
* 1 19120
* 5 19120
+ 19152 19153
* 5 19123
* 17 19123
+ 19155 19156
= 19157 1
+ 19127 19153
+ 19130 19156
= 19160 19146
= 19156 1
* 5 19119
+ 6003 19163
* 17 19122
+ 6805 19165
= 19166 1
+ 5 19163
+ 17 19165
= 19169 25
+ 7101 1
* 17 19171
+ 19020 70
= 19172 19173
* 127 8
+ 163 350
= 19175 19176
all 19177
spec 74 5 2640
spec 19178 7041 19179
spec 19174 461 19180
refl 19168
law 19182
subst 19170 19163 19013 19181 19183
+ 1 19165
= 19166 19185
refl 19164
law 19187
subst 19186 6003 5 13976 19188
subst 19167 19168 19014 19184 19189
* 17 328
+ 6805 70
= 19191 19192
spec 19178 51 19179
spec 19193 19119 19194
subst 19162 19164 19014 19190 19195
refl 19159
law 19197
subst 19161 19153 19014 19196 19198
+ 1 19156
= 19157 19200
= 19155 1
* 1 19119
+ 52 19203
* 5 19122
+ 6003 19205
= 19206 1
+ 1 19203
+ 5 19205
= 19209 8
* 5 19171
+ 19019 59
= 19211 19212
spec 73 7041 6013
spec 19213 461 19214
refl 19208
law 19216
subst 19210 19203 19126 19215 19217
+ 1 19205
= 19206 19219
refl 19204
law 19221
subst 19220 52 1 6021 19222
subst 19207 19208 19127 19218 19223
spec 6028 19119 6029
subst 19202 19204 19127 19224 19225
refl 19154
law 19227
subst 19201 19152 19127 19226 19228
subst 19158 19159 19128 19199 19229
* 9997 1
+ 59 70
= 19231 19232
spec 80 1 2640
spec 79 5 19234
spec 19233 19120 19235
subst 19125 19154 19128 19230 19236
subst 19125 19128 19017 19151 19237
* 13 17280
* 9997 17307
= 19240 19231
= 17307 1
+ 19119 51
+ 19122 51
= 19244 1
+ 51 461
+ 7041 19246
+ 7101 328
+ 51 19171
= 19248 19249
+ 19057 8
+ 19057 1
+ 5 19252
= 19251 19253
all 19254
spec 34 7041 2640
spec 19255 51 19256
spec 19250 461 19257
+ 7041 5950
+ 605 51
+ 7101 19260
= 19261 19171
spec 9659 51 9660
refl 19259
law 19264
subst 19262 5950 19246 19263 19265
+ 19122 1
+ 7101 1588
= 19267 19268
+ 19057 5
+ 19270 1
= 19271 19251
all 19272
spec 23 7041 2640
spec 19273 461 19274
spec 19269 51 19275
subst 19245 19259 19247 19266 19276
subst 19245 19247 19120 19258 19277
s 19119
= 1 19244
+ 19119 0
s 19281
+ 19122 0
s 19283
= 19284 208
add0 19119
law 19286
refl 19282
law 19288
subst 19285 19281 19119 19287 19289
addS 19119 0
law 19291
subst 19245 19282 19279 19290 19292
refl 19243
law 19294
subst 19280 19243 19279 19293 19295
= 17307 208
= 17306 1
* 5938 461
* 19246 605
= 19300 1
+ 461 7041
spec 9659 7041 9660
+ 18674 7041
* 51 605
+ 19305 7101
+ 1 7101
= 19306 19307
spec 56 461 2640
refl 19304
law 19310
subst 19308 18674 461 19309 19311
* 19246 1
+ 55 1368
= 19313 19314
spec 5929 142 5930
spec 19315 461 19316
subst 19301 19304 19302 19312 19317
subst 19301 19302 19119 19303 19318
= 17306 4077
= 653 1
= 1 5950
= 5950 1
+ 142 0
s 19324
= 5488 208
add0 142
law 19327
refl 19325
law 19329
subst 19326 19324 142 19328 19330
addS 142 0
law 19332
subst 19323 19325 651 19331 19333
refl 5752
law 19335
subst 19322 5752 651 19334 19336
subst 19321 5752 5938 5955 19337
refl 17279
law 19339
subst 19320 651 5938 19338 19340
subst 19298 19299 19119 19319 19341
refl 17280
law 19343
subst 19297 17279 19119 19342 19344
subst 19242 19279 19243 19296 19345
subst 19242 19243 19120 19278 19346
refl 19239
law 19348
subst 19241 17280 19120 19347 19349
= 18985 17312
refl 18981
law 19352
subst 19351 8 13 10019 19353
subst 19118 19239 19121 19350 19354
subst 19118 19121 19017 19238 19355
refl 18982
law 19357
subst 19117 18981 19017 19356 19358
subst 19012 19018 19010 19116 19359
subst 19011 18982 19010 19360 19358
+ 19007 19127
+ 9179 142
+ 19020 19363
+ 17 19364
+ 19365 19130
= 19366 1
+ 4100 19006
+ 19003 19368
+ 1 19369
+ 5 19370
+ 1022 19364
+ 19019 19372
+ 5 19373
+ 17 19374
= 19375 1
+ 5 19369
+ 1 19377
+ 17 19373
+ 5 19379
= 19380 8
= 19379 1
+ 5 19368
+ 19003 19383
+ 17 19372
+ 19019 19385
= 19386 19038
+ 17 19045
+ 1022 25
= 19388 19389
spec 5746 4100 5747
spec 19390 19006 19391
refl 19384
law 19393
subst 19387 19383 19008 19392 19394
+ 17 19038
+ 19019 25
= 19396 19397
spec 5746 19003 5747
spec 19398 19368 19399
subst 19382 19384 19009 19395 19400
refl 19378
law 19402
subst 19381 19377 19009 19401 19403
spec 5746 1 5747
spec 32 19369 19405
subst 19376 19378 19010 19404 19406
+ 19006 19127
+ 5 19408
+ 19364 19130
+ 17 19410
= 19411 25
= 19410 1
+ 4100 19005
+ 19003 19414
+ 1 19415
+ 19004 19416
+ 1022 19363
+ 19019 19418
+ 5 19419
+ 19020 19420
= 19421 1
+ 19004 19415
+ 1 19423
+ 19020 19419
+ 5 19425
= 19426 8
= 19425 1
+ 19004 19414
+ 19003 19429
+ 19020 19418
+ 19019 19431
= 19432 19038
+ 19020 19045
+ 19020 1
+ 1022 19435
= 19434 19436
+ 19058 1
+ 5 19438
= 19061 19439
all 19440
spec 34 19004 2640
spec 19441 4100 19442
spec 19437 19005 19443
refl 19430
law 19445
subst 19433 19429 19368 19444 19446
+ 19020 19038
+ 19019 19435
= 19448 19449
spec 19441 19003 19442
spec 19450 19414 19451
subst 19428 19430 19369 19447 19452
refl 19424
law 19454
subst 19427 19423 19369 19453 19455
+ 19020 8
+ 5 19435
= 19457 19458
spec 19441 1 19442
spec 19459 19415 19460
subst 19422 19424 19370 19456 19461
+ 19005 19127
+ 19004 19463
+ 19363 19130
+ 19020 19465
= 19466 19435
= 19465 1
+ 4100 127
+ 19003 19469
+ 1 19470
+ 909 19471
+ 1022 142
+ 19019 19473
+ 5 19474
+ 9179 19475
= 19476 1
+ 909 19470
+ 1 19478
+ 9179 19474
+ 5 19480
= 19481 8
= 19480 1
+ 909 19469
+ 19003 19484
+ 9179 19473
+ 19019 19486
= 19487 19038
+ 9179 19045
+ 1022 19054
= 19489 19490
+ 9241 8
+ 9241 1
+ 5 19493
= 19492 19494
all 19495
spec 34 909 2640
spec 19496 4100 19497
spec 19491 127 19498
refl 19485
law 19500
subst 19488 19484 19414 19499 19501
+ 9179 19038
+ 19019 19054
= 19503 19504
spec 19496 19003 19497
spec 19505 19469 19506
subst 19483 19485 19415 19502 19507
refl 19479
law 19509
subst 19482 19478 19415 19508 19510
+ 9179 8
+ 5 19054
= 19512 19513
spec 19496 1 19497
spec 19514 19470 19515
subst 19477 19479 19416 19511 19516
+ 127 19127
+ 909 19518
+ 142 19130
+ 9179 19520
= 19521 19054
= 19520 1
+ 127 19126
+ 1 19524
+ 142 19129
+ 5 19526
= 19527 8
= 19526 1
+ 127 4100
+ 19003 19530
+ 142 1022
+ 19019 19532
= 19533 19038
spec 5755 4100 5756
refl 19531
law 19536
subst 19534 19530 19469 19535 19537
+ 142 19038
+ 19019 143
= 19539 19540
spec 5814 19003 5815
spec 19541 4100 19542
subst 19529 19531 19470 19538 19543
refl 19525
law 19545
subst 19528 19524 19470 19544 19546
spec 5814 1 5815
spec 5945 19126 19548
subst 19523 19525 19471 19547 19549
refl 19519
law 19551
subst 19522 19518 19471 19550 19552
+ 19363 1
+ 9179 143
= 19554 19555
+ 9241 5
+ 19557 1
= 19558 19492
all 19559
spec 23 909 2640
spec 19560 127 19561
spec 19556 19127 19562
subst 19468 19519 19472 19553 19563
subst 19468 19472 19416 19517 19564
refl 19464
law 19566
subst 19467 19463 19416 19565 19567
+ 19364 1
+ 19020 19554
= 19569 19570
spec 19063 19005 19064
spec 19571 19127 19572
subst 19413 19464 19417 19568 19573
subst 19413 19417 19370 19462 19574
refl 19409
law 19576
subst 19412 19408 19370 19575 19577
+ 19365 1
+ 17 19569
= 19579 19580
spec 5765 19006 5766
spec 19581 19127 19582
subst 19367 19409 19371 19578 19583
subst 19367 19371 19010 19407 19584
+ 19007 17848
+ 19365 18995
= 19587 19579
= 18995 1
* 19120 1
* 19123 5
= 19591 1
* 19119 1
+ 55 19593
* 19122 5
+ 259 19595
= 19596 1
+ 1 19593
+ 5 19595
= 19599 8
= 19595 1
+ 13457 1368
* 7101 5
+ 19603 4108
= 19604 1
+ 19003 1368
+ 19019 4108
= 19607 19038
refl 19606
law 19609
subst 19608 1368 4100 4111 19610
= 19604 10316
= 19603 1
* 142 4100
* 461 1022
= 19615 1
* 5857 461
* 909 1
* 5 1368
= 19618 19619
spec 85 142 4074
spec 19620 461 19621
* 1513 461
* 1956 605
= 19624 4077
refl 19623
law 19626
subst 19625 1513 5857 5888 19627
= 1 19624
spec 14927 1 14928
spec 7285 461 19630
subst 19629 19623 19614 19631 19627
subst 19616 19623 19617 19628 19632
subst 19616 19617 19003 19622 19633
* 461 4108
= 19635 1368
refl 13458
law 19637
subst 19636 1368 4100 4111 19638
* 7101 1
* 461 1639
= 19640 19641
spec 14927 461 14928
spec 19642 1 19643
subst 19613 13458 19614 19639 19644
subst 19613 19614 19003 19634 19645
refl 19602
law 19647
subst 19612 13457 19003 19646 19648
subst 19605 19606 19126 19611 19649
* 19122 1
+ 19640 1639
= 19651 19652
* 19270 1
* 19057 1
+ 19655 59
= 19654 19656
all 19657
spec 80 7041 2640
spec 19658 461 19659
spec 19653 1 19660
subst 19601 19602 19126 19650 19661
refl 19598
law 19663
subst 19600 19593 19126 19662 19664
+ 1 19595
= 19596 19666
refl 19594
law 19668
subst 19667 55 1 5918 19669
subst 19597 19598 19127 19665 19670
* 19123 1
+ 55 19651
= 19672 19673
spec 5929 19119 5930
spec 19674 1 19675
subst 19592 19594 19127 19671 19676
= 18995 64
subst 19678 17280 19120 19347 18998
subst 19589 19590 19127 19677 19679
refl 19586
law 19681
subst 19588 17848 19127 19680 19682
+ 1 18995
= 19001 19684
= 18992 1
= 18992 4925
= 18991 1
= 18991 70
refl 18988
law 19690
subst 19689 17280 19120 19347 19691
subst 19688 19153 19014 19196 19692
refl 18989
law 19694
subst 19687 18988 19014 19693 19695
subst 19686 19041 19007 19075 19696
+ 18989 17848
refl 19698
law 19699
subst 19685 18989 19007 19697 19700
subst 19002 19586 19362 19683 19701
subst 19002 19362 19010 19585 19702
subst 19002 19010 18982 19361 19703
subst 18994 17848 17 19000 19704
subst 18987 18989 605 18990 19705
mp 18983 18984 19706
intro 19707
mp 18980 2640 19708
intro 19709
gen 19710
mp 18975 2640 19711
intro 19712
dne 19713
mp 18972 2640 19714
intro 19715
gen 19716
mp 558 18967 19717
intro 19718
dne 19719
mp 572 18961 19720
intro 19721
intro 19722
intro 19723
gen 19724
gen 19725
gen 19726
gen 19727
gen 19728
mp 582 18954 19729
intro 19730
* 756 2083
+ 127 19732
= 19733 1
* 1 5882
* 127 127
* 17 19736
* 1 19737
+ 17 2210
+ 5 19739
+ 19738 19740
+ 7253 19741
+ 19735 19742
+ 64 19743
* 5 2083
+ 19745 127
* 19746 651
+ 19747 17
= 1 19748
= 19748 1
+ 19738 19739
+ 7253 19751
+ 19735 19752
+ 64 19753
+ 19754 5
* 5 2205
* 142 142
* 127 19757
* 5 19758
+ 127 6741
+ 19759 19760
+ 13426 19761
+ 19756 19762
+ 4070 19763
+ 19764 17
= 19765 1
+ 19753 5
+ 64 19767
+ 19763 17
+ 4070 19769
+ 4070 1
= 19770 19771
= 19769 1
+ 19752 5
+ 19735 19774
+ 19762 17
+ 19756 19776
+ 19756 1
= 19777 19778
= 19776 1
+ 19751 5
+ 7253 19781
+ 19761 17
+ 13426 19783
+ 13426 1
= 19784 19785
= 19783 1
+ 19739 5
+ 19738 19788
+ 19760 17
+ 19759 19790
+ 19759 1
= 19791 19792
= 19790 1
+ 5 2210
+ 17 19795
+ 127 25
+ 17 128
= 19797 19798
spec 5946 5 5947
spec 19799 2210 19800
+ 2210 5
+ 17 19802
+ 6741 17
+ 127 19804
= 19805 128
+ 6741 1
+ 1 6741
= 19807 19808
spec 15 2210 2640
spec 19809 5 19810
refl 19803
law 19812
subst 19806 19802 19795 19811 19813
+ 19760 1
+ 127 19807
= 19815 19816
spec 5964 2210 5965
spec 19817 5 19818
subst 19794 19803 19796 19814 19819
subst 19794 19796 19740 19801 19820
refl 19789
law 19822
subst 19793 19788 19740 19821 19823
+ 19761 1
+ 19759 19815
= 19825 19826
* 461 461
* 142 19828
* 17 19829
+ 19830 5
+ 19831 1
+ 19830 8
= 19832 19833
all 19834
spec 23 19738 2640
spec 19835 19739 19836
spec 19827 5 19837
subst 19787 19789 19741 19824 19838
refl 19782
law 19840
subst 19786 19781 19741 19839 19841
+ 19762 1
+ 13426 19825
= 19843 19844
* 17 7041
+ 19846 5
+ 19847 1
+ 19846 8
= 19848 19849
all 19850
spec 23 7253 2640
spec 19851 19751 19852
spec 19845 5 19853
subst 19780 19782 19742 19842 19854
refl 19775
law 19856
subst 19779 19774 19742 19855 19857
+ 19763 1
+ 19756 19843
= 19859 19860
* 17 973
+ 19862 5
+ 19863 1
+ 19862 8
= 19864 19865
all 19866
spec 23 19735 2640
spec 19867 19752 19868
spec 19861 5 19869
subst 19773 19775 19743 19858 19870
refl 19768
law 19872
subst 19772 19767 19743 19871 19873
+ 19764 1
+ 4070 19859
= 19875 19876
+ 19802 1
+ 2210 8
= 19878 19879
all 19880
spec 23 64 2640
spec 19881 19753 19882
spec 19877 5 19883
subst 19766 19768 19744 19874 19884
= 19748 42
= 19747 1
+ 7253 17
+ 64 19888
* 19889 5738
+ 13426 127
+ 4070 19891
* 19892 5938
= 19893 1
+ 64 19735
+ 19895 19752
+ 4070 19756
+ 19897 1
+ 4070 19778
= 19898 19899
spec 19881 19735 19882
spec 19900 19752 19901
* 64 5738
* 19888 5738
+ 19903 19904
* 4070 5938
* 19891 5938
+ 19906 19907
= 19908 1
+ 19895 19904
+ 19897 19907
= 19911 19898
= 19907 1
+ 7253 19738
+ 19914 19739
+ 13426 19759
+ 19916 1
+ 13426 19792
= 19917 19918
spec 19851 19738 19852
spec 19919 19739 19920
* 7253 5738
* 17 5738
+ 19922 19923
* 13426 5938
* 127 5938
+ 19925 19926
= 19927 1
+ 19914 19923
+ 19916 19926
= 19930 19917
= 19926 1
+ 6805 2210
* 127 51
+ 19934 6741
= 19935 19808
refl 19933
law 19937
subst 19936 6805 17 6806 19938
* 127 328
+ 19934 350
= 19940 19941
* 142 8
+ 1988 1513
= 19943 19944
all 19945
spec 74 17 2640
spec 19946 51 19947
spec 19942 127 19948
subst 19932 19933 19739 19939 19949
refl 19929
law 19951
subst 19931 19923 19739 19950 19952
+ 1 19926
= 19927 19954
= 19925 1
* 7253 51
* 7253 127
+ 19957 19958
* 13426 51
* 13426 142
+ 19960 19961
= 19962 1
+ 7253 19958
+ 13426 19961
= 19965 19785
= 19961 1
* 2210 127
* 1 19968
* 6741 142
* 5 19970
= 19971 59
spec 7334 127 7335
refl 19969
law 19974
subst 19972 19968 19737 19973 19975
* 13426 1
* 5 7332
= 19977 19978
spec 85 2210 4074
spec 19979 127 19980
subst 19967 19969 19738 19976 19981
refl 19964
law 19983
subst 19966 19958 19738 19982 19984
+ 1 19961
= 19962 19986
spec 53 7253 2640
refl 19959
law 19989
subst 19987 19957 7253 19988 19990
subst 19963 19964 19914 19985 19991
* 13426 328
+ 19960 19977
= 19993 19994
* 19846 8
* 19846 5
* 19846 1
+ 19997 19998
= 19996 19999
all 20000
spec 74 7253 2640
spec 20001 51 20002
spec 19995 127 20003
subst 19956 19959 19914 19992 20004
refl 19924
law 20006
subst 19955 19922 19914 20005 20007
subst 19928 19929 19915 19953 20008
* 19891 1
+ 19977 350
= 20010 20011
* 19847 1
+ 19998 59
= 20013 20014
all 20015
spec 80 7253 2640
spec 20016 17 20017
spec 20012 5738 20018
subst 19913 19924 19915 20009 20019
subst 19913 19915 19752 19921 20020
refl 19910
law 20022
subst 19912 19904 19752 20021 20023
+ 1 19907
= 19908 20025
= 19906 1
* 64 51
* 64 127
+ 20028 20029
* 4070 51
* 4070 142
+ 20031 20032
= 20033 1
+ 64 20029
+ 4070 20032
= 20036 19771
spec 4073 127 4075
refl 20035
law 20039
subst 20037 20029 19735 20038 20040
+ 1 20032
= 20033 20042
spec 53 64 2640
refl 20030
law 20045
subst 20043 20028 64 20044 20046
subst 20034 20035 19895 20041 20047
* 4070 328
+ 20031 4071
= 20049 20050
* 2210 8
* 2210 5
+ 20053 7297
= 20052 20054
all 20055
spec 74 64 2640
spec 20056 51 20057
spec 20051 127 20058
subst 20027 20030 19895 20048 20059
refl 19905
law 20061
subst 20026 19903 19895 20060 20062
subst 19909 19910 19896 20024 20063
* 19892 1
+ 4071 20010
= 20065 20066
* 19802 1
+ 7297 59
= 20068 20069
all 20070
spec 80 64 2640
spec 20071 19888 20072
spec 20067 5738 20073
subst 19894 19905 19896 20064 20074
subst 19894 19896 19754 19902 20075
* 19889 395
* 19892 651
= 20078 20065
= 651 1
= 1 5752
= 5752 1
= 19325 208
refl 14214
law 20084
subst 20083 7889 127 7891 20085
addS 127 0
law 20087
subst 20082 14214 395 20086 20088
refl 5750
law 20090
subst 20081 5750 395 20089 20091
subst 20080 5750 5738 5757 20092
refl 20077
law 20094
subst 20079 395 5738 20093 20095
* 1 651
= 19747 20097
= 19746 1
+ 64 7253
+ 20100 17
+ 4070 13426
+ 20102 1
+ 4070 19785
= 20103 20104
spec 19881 7253 19882
spec 20105 17 20106
= 19746 9587
= 19745 1
* 1 19795
* 5 25
+ 4070 59
= 20111 20112
spec 73 5 6013
spec 20113 2210 20114
= 19745 59
= 2083 1
= 2083 42
refl 538
law 20119
subst 20118 445 2210 7264 20120
subst 20117 19802 19795 19811 20121
refl 541
law 20123
subst 20116 538 19795 20122 20124
subst 20109 20110 20100 20115 20125
refl 542
law 20127
subst 20108 541 20100 20126 20128
subst 20099 20101 19889 20107 20129
refl 543
law 20131
subst 20098 542 19889 20130 20132
subst 19887 20077 19890 20096 20133
subst 19887 19890 19754 20076 20134
refl 544
law 20136
subst 19886 543 19754 20135 20137
subst 19750 19755 19744 19885 20138
subst 19749 544 19744 20139 20137
+ 19738 19795
+ 7253 20141
+ 19735 20142
+ 64 20143
+ 17 20144
+ 17 6741
+ 19759 20146
+ 13426 20147
+ 19756 20148
+ 4070 20149
+ 127 20150
= 20151 1
+ 17 20143
+ 64 20153
+ 127 20149
+ 4070 20155
= 20156 19771
= 20155 1
+ 17 20142
+ 19735 20159
+ 127 20148
+ 19756 20161
= 20162 19778
= 20161 1
+ 17 20141
+ 7253 20165
+ 127 20147
+ 13426 20167
= 20168 19785
= 20167 1
+ 19738 19796
+ 127 20146
+ 19759 20172
= 20173 19792
refl 20171
law 20175
subst 20174 19796 19740 19801 20176
+ 127 19792
+ 19759 128
= 20178 20179
spec 5946 19738 5947
spec 20180 19795 20181
subst 20170 20171 19741 20177 20182
refl 20166
law 20184
subst 20169 20165 19741 20183 20185
+ 127 19785
+ 13426 128
= 20187 20188
spec 5946 7253 5947
spec 20189 20141 20190
subst 20164 20166 19742 20186 20191
refl 20160
law 20193
subst 20163 20159 19742 20192 20194
+ 127 19778
+ 19756 128
= 20196 20197
spec 5946 19735 5947
spec 20198 20142 20199
subst 20158 20160 19743 20195 20200
refl 20154
law 20202
subst 20157 20153 19743 20201 20203
+ 127 19771
+ 4070 128
= 20205 20206
spec 5946 64 5947
spec 20207 20143 20208
subst 20152 20154 19744 20204 20209
= 19733 128
= 19732 1
+ 1 1143
+ 51 20213
* 20214 19795
+ 5 6999
+ 51 20216
* 20217 20146
= 20218 1
+ 19735 19914
+ 64 20220
+ 19795 20221
+ 19756 19916
+ 4070 20223
+ 20146 20224
= 20225 1
+ 19738 2210
+ 7253 20227
+ 19735 20228
+ 64 20229
+ 5 20230
+ 19759 6741
+ 13426 20232
+ 19756 20233
+ 4070 20234
+ 17 20235
= 20236 1
+ 5 20229
+ 64 20238
+ 17 20234
+ 4070 20240
= 20241 19771
= 20240 1
+ 5 20228
+ 19735 20244
+ 17 20233
+ 19756 20246
= 20247 19778
= 20246 1
+ 5 20227
+ 7253 20250
+ 17 20232
+ 13426 20252
= 20253 19785
+ 17 19792
+ 19759 25
= 20255 20256
spec 5746 19738 5747
spec 20257 2210 20258
refl 20251
law 20260
subst 20254 20250 20141 20259 20261
+ 17 19785
+ 13426 25
= 20263 20264
spec 5746 7253 5747
spec 20265 20227 20266
subst 20249 20251 20142 20262 20267
refl 20245
law 20269
subst 20248 20244 20142 20268 20270
+ 17 19778
+ 19756 25
= 20272 20273
spec 5746 19735 5747
spec 20274 20228 20275
subst 20243 20245 20143 20271 20276
refl 20239
law 20278
subst 20242 20238 20143 20277 20279
+ 17 19771
+ 4070 25
= 20281 20282
spec 5746 64 5747
spec 20283 20229 20284
subst 20237 20239 20144 20280 20285
+ 2210 20221
+ 5 20287
+ 6741 20224
+ 17 20289
= 20290 25
= 20289 1
+ 2210 20220
+ 64 20293
+ 6741 20223
+ 4070 20295
= 20296 19771
= 20295 1
+ 2210 19914
+ 19735 20299
+ 6741 19916
+ 19756 20301
= 20302 19778
= 20301 1
+ 2210 19738
+ 7253 20305
+ 6741 19759
+ 13426 20307
= 20308 19785
spec 19809 19738 19810
refl 20306
law 20311
subst 20309 20305 20227 20310 20312
+ 6741 19785
+ 13426 19807
= 20314 20315
+ 7041 8
+ 7041 1
+ 5 20318
= 20317 20319
all 20320
spec 34 2210 2640
spec 20321 7253 20322
spec 20316 19738 20323
subst 20304 20306 20228 20313 20324
refl 20300
law 20326
subst 20303 20299 20228 20325 20327
+ 6741 19778
+ 19756 19807
= 20329 20330
spec 20321 19735 20322
spec 20331 19914 20332
subst 20298 20300 20229 20328 20333
refl 20294
law 20335
subst 20297 20293 20229 20334 20336
+ 6741 19771
+ 4070 19807
= 20338 20339
spec 20321 64 20322
spec 20340 20220 20341
subst 20292 20294 20230 20337 20342
refl 20288
law 20344
subst 20291 20287 20230 20343 20345
+ 20146 1
+ 17 19807
= 20347 20348
spec 5765 2210 5766
spec 20349 20221 20350
subst 20226 20288 20231 20346 20351
subst 20226 20231 20144 20286 20352
* 51 19795
* 20213 19795
+ 20354 20355
* 51 20146
* 20216 20146
+ 20357 20358
= 20359 1
+ 19795 20355
+ 20146 20358
= 20362 20347
= 20358 1
+ 19735 19738
+ 20100 20365
+ 19756 19759
+ 20102 20367
= 20368 1
+ 7253 20365
+ 64 20370
+ 13426 20367
+ 4070 20372
= 20373 19771
+ 13426 19778
+ 19756 19785
= 20375 20376
+ 19846 1
+ 5 20378
= 19849 20379
all 20380
spec 34 7253 2640
spec 20381 19735 20382
spec 20377 19738 20383
refl 20371
law 20385
subst 20374 20370 20220 20384 20386
spec 20105 20365 20106
subst 20369 20371 20221 20387 20388
* 1143 19795
+ 20110 20390
* 5 20146
* 6999 20146
+ 20392 20393
= 20394 1
+ 20100 20390
+ 20102 20393
= 20397 20103
= 20393 1
* 1143 5
* 1143 2210
+ 20400 20401
* 6999 17
* 6999 6741
+ 20403 20404
= 20405 1
+ 19735 20401
+ 19756 20404
= 20408 19778
= 20404 1
* 127 2210
* 1 20411
* 142 6741
* 5 20413
= 20414 59
= 20413 1
* 445 127
* 2082 142
= 20418 5857
refl 20417
law 20420
subst 20419 445 2210 7264 20421
= 1 20418
* 142 350
= 7239 20424
spec 7286 17 7287
spec 20425 127 20426
subst 20423 20417 20411 20427 20421
subst 20416 20417 19968 20422 20428
subst 20416 19968 19737 19973 20429
refl 20412
law 20431
subst 20415 20411 19737 20430 20432
spec 7271 2210 7272
subst 20410 20412 19738 20433 20434
refl 20407
law 20436
subst 20409 20401 19738 20435 20437
+ 1 20404
= 20405 20439
= 20403 1
* 1 163
* 5 161
= 20443 59
refl 20442
law 20445
subst 20444 163 5882 13439 20446
spec 7271 5 7272
subst 20441 20442 19735 20447 20448
refl 20402
law 20450
subst 20440 20400 19735 20449 20451
subst 20406 20407 20365 20438 20452
* 6999 25
+ 20403 7269
= 20454 20455
* 2200 8
* 2200 5
* 2200 1
+ 20458 20459
= 20457 20460
all 20461
spec 74 1143 2640
spec 20462 5 20463
spec 20456 2210 20464
subst 20399 20402 20365 20453 20465
refl 20396
law 20467
subst 20398 20390 20365 20466 20468
+ 1 20393
= 20394 20470
refl 20391
law 20472
subst 20471 20110 20100 20115 20473
subst 20395 20396 20366 20469 20474
* 20216 1
+ 59 7269
= 20476 20477
spec 79 1143 19234
spec 20478 19795 20479
subst 20364 20391 20366 20475 20480
subst 20364 20366 20221 20389 20481
refl 20361
law 20483
subst 20363 20355 20221 20482 20484
+ 1 20358
= 20359 20486
= 20357 1
* 51 2210
+ 259 20489
* 51 6741
+ 10750 20491
= 20492 1
+ 5 20489
+ 17 20491
= 20495 25
spec 56 2210 2640
refl 20494
law 20498
subst 20496 20489 2210 20497 20499
+ 1 20491
= 20492 20501
spec 56 5 2640
refl 20490
law 20504
subst 20502 259 5 20503 20505
subst 20493 20494 19795 20500 20506
* 51 25
+ 10750 55
= 20508 20509
* 51 8
+ 259 55
= 20511 20512
all 20513
spec 74 51 2640
spec 20514 5 20515
spec 20510 2210 20516
subst 20488 20490 19795 20507 20517
refl 20356
law 20519
subst 20487 20354 19795 20518 20520
subst 20360 20361 20222 20485 20521
* 20217 1
+ 55 20476
= 20523 20524
spec 5929 20213 5930
spec 20525 19795 20526
subst 20219 20356 20222 20522 20527
subst 20219 20222 20144 20353 20528
* 20214 538
* 20217 2083
= 20531 20523
refl 20530
law 20533
subst 20532 538 19795 20122 20534
* 1 2083
= 19732 20536
= 756 1
+ 20213 51
+ 20216 51
= 20540 1
+ 51 1143
+ 1 20542
+ 5 328
+ 51 8
= 20544 20545
spec 34 1 2640
spec 33 51 20547
spec 20546 1143 20548
+ 1143 51
+ 1 20550
+ 6999 51
+ 5 20552
= 20553 8
+ 6999 1
+ 1 6999
= 20555 20556
spec 15 1143 2640
spec 20557 51 20558
refl 20551
law 20560
subst 20554 20550 20542 20559 20561
+ 20216 1
+ 5 20555
= 20563 20564
spec 22 1143 19113
spec 20565 51 20566
subst 20541 20551 20543 20562 20567
subst 20541 20543 20214 20549 20568
s 20213
= 1 20540
+ 20213 0
s 20572
+ 20216 0
s 20574
= 20575 208
add0 20213
law 20577
refl 20573
law 20579
subst 20576 20572 20213 20578 20580
addS 20213 0
law 20582
subst 20541 20573 20570 20581 20583
refl 20539
law 20585
subst 20571 20539 20570 20584 20586
= 756 208
= 658 1
* 5738 1
* 5938 5
= 20591 1
+ 55 350
+ 259 1988
= 20594 1
+ 1 350
+ 5 1988
= 20597 8
refl 20596
law 20599
subst 20598 350 1143 7277 20600
+ 1 1988
= 20594 20602
refl 20593
law 20604
subst 20603 55 1 5918 20605
subst 20595 20596 20213 20601 20606
* 5938 1
+ 55 1513
= 20608 20609
spec 5929 127 5930
spec 20610 1 20611
subst 20592 20593 20213 20607 20612
= 658 64
refl 400
law 20615
subst 20614 395 5738 20093 20616
subst 20589 20590 20213 20613 20617
refl 537
law 20619
subst 20588 400 20213 20618 20620
subst 20538 20570 20539 20587 20621
subst 20538 20539 20214 20569 20622
refl 539
law 20624
subst 20537 537 20214 20623 20625
subst 20212 20530 20215 20535 20626
subst 20212 20215 20144 20529 20627
refl 540
law 20629
subst 20211 539 20144 20628 20630
subst 19734 20145 19744 20210 20631
subst 19734 19744 544 20140 20632
gen 20633
gen 20634
gen 20635
gen 20636
mp 549 19731 20637
intro 20638
imp 516 18561
all 20640
imp 20641 89
all 20642
imp 20643 89
imp 219 20644
all 20645
spec 20645 1 2640
spec 107 1 2640
mp 107 20647 20648
intro 20649
imp 399 18561
all 20651
imp 20652 89
all 20653
imp 20654 89
imp 249 20655
imp 20645 20656
all 20657
= 7 0
imp 20659 89
all 20660
imp 20661 89
imp 20662 527
all 20663
imp 20664 89
all 20665
imp 20666 89
imp 112 20667
ind 20645
s 8414
* 20670 1
* 279 0
s 20672
= 20671 20673
imp 20674 89
all 20675
imp 20676 89
imp 20662 20677
all 20678
spec 20665 0 2640
spec 196 1 2640
imp 112 201
imp 277 20682
spec 7489 0 7490
spec 20683 1 20684
mp 20662 20685 2640
mp 112 20686 8613
mp 195 20681 20687
intro 20688
dne 20689
intro 20690
gen 20691
mp 20679 20680 20692
intro 20693
intro 20694
mp 20668 20669 20695
spec 17807 5 17808
mp 117 20697 17810
mp 249 20698 2640
mp 219 2640 20699
* 17307 17
s 20701
= 18571 20702
imp 20703 89
all 20704
imp 20705 89
imp 7474 20706
all 20707
imp 20708 89
all 20709
imp 20710 89
* 477 5
= 20712 18753
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
all 20717
* 607 5
= 20719 18764
imp 20720 89
all 20721
imp 20722 89
imp 20723 89
all 20724
imp 20725 89
imp 2050 20726
imp 18700 20727
imp 17305 20728
imp 5144 20729
imp 8405 2927
imp 341 20731
all 20732
* 775 5
s 18789
= 20734 20735
imp 20736 89
all 20737
imp 20738 89
imp 20739 89
all 20740
imp 20741 89
imp 249 20742
imp 7465 20743
imp 20733 20744
imp 7572 20745
all 20746
imp 460 7126
imp 341 20748
all 20749
* 808 5
* 16641 1
s 20752
= 20751 20753
imp 20754 89
all 20755
imp 20756 89
imp 20757 89
all 20758
imp 20759 89
imp 249 20760
imp 472 20761
imp 20750 20762
imp 7609 20763
all 20764
all 20765
spec 493 127 2640
spec 20766 17 20767
spec 20747 17 20768
spec 20730 5 20769
mp 456 20770 2640
mp 468 20771 2640
spec 107 17 2640
mp 7367 20772 20773
mp 830 20774 2640
* 18894 17
s 20776
= 18922 20777
imp 20778 89
all 20779
imp 20780 89
imp 10571 20781
all 20782
imp 20783 89
all 20784
imp 20785 89
= 7 863
imp 20787 89
all 20788
imp 20789 89
* 17560 1
* 17591 17
s 20792
= 20791 20793
imp 20794 89
all 20795
imp 20796 89
imp 20790 20797
all 20798
imp 20799 89
all 20800
imp 20801 89
* 142 20777
+ 20803 17
* 18894 20804
s 20805
= 18922 20806
imp 20807 89
all 20808
imp 20809 89
imp 10571 20810
all 20811
* 17 18753
+ 20813 1
spec 20800 20814 2640
* 808 1
= 20816 5
imp 20817 89
all 20818
imp 20819 89
s 18995
* 18620 20821
* 127 20821
+ 20823 5
* 17307 20824
s 20825
= 1 20806
* 18894 1
s 20828
* 142 20829
+ 20830 1
* 18894 20831
s 20832
* 18896 20829
= 20833 20834
* 17591 1
s 20836
* 5 20837
+ 20838 1
* 17591 20839
s 20840
* 17591 5
s 20842
* 20843 20837
= 20841 20844
all 20845
spec 504 17307 2640
spec 20846 127 20847
spec 20835 5 20848
refl 20826
law 20850
subst 20827 20826 20822 20849 20851
imp 7799 89
* 18896 20777
= 18922 20854
imp 20855 89
all 20856
imp 20857 89
* 17591 461
s 20859
= 20816 20860
imp 20861 89
all 20862
imp 20863 89
* 20860 5
= 20816 20865
imp 20866 89
all 20867
imp 20868 89
imp 20864 20869
= 18846 17
imp 20871 89
all 20872
imp 20873 89
= 18846 69
imp 20875 89
all 20876
imp 20877 89
imp 20874 20878
all 20879
* 208 605
s 20881
spec 361 20882 2640
spec 20880 18620 20883
spec 20870 20821 20884
= 20791 20860
imp 20886 89
all 20887
imp 20888 89
imp 7943 20889
spec 20890 1 2640
spec 225 1 2640
spec 224 142 20892
spec 363 142 7475
mp 10571 20894 2640
mp 2689 20893 20895
mp 20853 20896 2640
mp 2091 20891 20897
mp 18926 20885 20898
mp 20858 2640 20899
intro 20900
* 17591 127
s 20902
* 20860 20903
= 20791 20904
imp 20905 89
all 20906
imp 20907 89
subst 1783 1 142 2640 6189
* 863 780
s 20910
* 20911 1
= 20912 5
imp 20913 89
all 20914
imp 20915 89
* 20821 18620
= 1 20854
* 18896 1
* 1 18896
= 20919 20920
spec 66 18620 2640
spec 20921 20821 20922
refl 20822
law 20924
subst 20918 20822 20917 20923 20925
* 16611 1
= 20927 20777
imp 20928 89
all 20929
imp 20930 89
= 20912 20903
imp 20932 89
all 20933
imp 20934 89
* 20903 5
= 20912 20936
imp 20937 89
all 20938
imp 20939 89
imp 20935 20940
* 1381 813
s 20942
* 20943 1
= 20944 17
imp 20945 89
all 20946
imp 20947 89
= 20944 69
imp 20949 89
all 20950
imp 20951 89
imp 20948 20952
all 20953
spec 361 16582 2640
spec 20954 20821 20955
spec 20941 18620 20956
* 16582 17
= 20958 20821
spec 20929 17 2640
mp 20959 20960 2640
intro 20961
mp 20931 20957 20962
subst 20916 20917 20822 20926 20963
subst 20908 142 1 20909 20964
mp 20858 2640 20965
intro 20966
mp 20853 20901 20967
intro 20968
dne 20969
subst 20820 20822 20826 20852 20970
intro 20971
gen 20972
mp 20812 20815 20973
intro 20974
mp 20802 2640 20975
intro 20976
gen 20977
mp 20715 2640 20978
intro 20979
dne 20980
mp 20786 2640 20981
intro 20982
gen 20983
mp 20718 20775 20984
intro 20985
dne 20986
mp 20711 2640 20987
intro 20988
gen 20989
mp 20643 20700 20990
intro 20991
dne 20992
intro 20993
intro 20994
gen 20995
mp 20658 20696 20996
mp 20646 20650 20997
intro 20998
intro 20999
gen 21000
gen 21001
mp 536 20639 21002
intro 21003
s 163
* 17 21005
+ 21006 5
* 127 21007
s 21008
= 21009 1
* 17 17
* 5 21011
* 1 21012
+ 1464 4070
+ 21013 21014
+ 51 21015
s 445
* 21017 21005
= 1 21018
= 21018 1
+ 51 4070
+ 51 1464
* 21021 21022
+ 51 2210
+ 51 5882
* 21024 21025
= 21026 1
+ 21013 4070
+ 21022 21028
* 5 19737
+ 21030 2210
+ 21025 21031
= 21032 1
+ 1464 21028
+ 51 21034
+ 5882 21031
+ 51 21036
= 21037 328
+ 21030 1
+ 5882 21039
+ 21030 5884
= 21040 21041
+ 2205 8
+ 2205 1
+ 5 21044
= 21043 21045
all 21046
spec 34 1464 2640
spec 21047 21013 21048
spec 21042 4070 21049
refl 21035
law 21051
subst 21038 21034 21015 21050 21052
+ 21025 1
+ 51 5884
= 21054 21055
+ 5797 1
= 21057 20545
all 21058
spec 23 51 2640
spec 21059 1464 21060
spec 21056 21028 21061
subst 21033 21035 21016 21053 21062
* 51 21022
* 4070 21022
+ 21064 21065
* 51 21025
* 2210 21025
+ 21067 21068
= 21069 1
+ 21022 21065
+ 21025 21068
= 21072 21054
= 21068 1
+ 4070 21013
+ 2210 1
+ 1 2210
= 21076 21077
spec 15 4070 2640
spec 21078 21013 21079
* 4070 1464
+ 20031 21081
* 2210 51
* 2210 5882
+ 21083 21084
= 21085 1
+ 4070 21081
+ 2210 21084
= 21088 21076
= 21084 1
* 1 21011
* 5 21091
* 5 19736
* 17 21093
= 21094 1
* 64 21011
spec 4073 21011 4075
* 59 21011
* 69 19736
* 1 19736
= 21099 21100
refl 21098
law 21102
subst 21101 59 64 4081 21103
= 1 21099
spec 9315 1 9316
spec 84 21011 21106
subst 21105 21098 21092 21107 21103
subst 21095 21098 21096 21104 21108
subst 21095 21096 21013 21097 21109
* 17 1464
* 5 21111
* 127 5882
* 17 21113
= 21114 70
= 21113 1
* 1464 17
spec 7306 17 7307
* 70 17
* 163 127
= 21120 1143
refl 21119
law 21122
subst 21121 70 1464 5896 21123
= 1 21120
spec 7318 17 7321
subst 21125 21119 21111 21126 21123
subst 21116 21119 21117 21124 21127
subst 21116 21117 21091 21118 21128
refl 21112
law 21130
subst 21115 21111 21091 21129 21131
spec 9314 1464 9317
subst 21090 21112 21092 21132 21133
subst 21090 21092 21013 21110 21134
refl 21087
law 21136
subst 21089 21081 21013 21135 21137
+ 1 21084
= 21085 21139
spec 53 4070 2640
refl 21082
law 21142
subst 21140 20031 4070 21141 21143
subst 21086 21087 21075 21138 21144
* 2210 328
+ 21083 7297
= 21146 21147
* 6741 8
+ 7298 7332
= 21149 21150
all 21151
spec 74 4070 2640
spec 21152 51 21153
spec 21148 1464 21154
subst 21074 21082 21075 21145 21155
subst 21074 21075 21028 21080 21156
refl 21071
law 21158
subst 21073 21065 21028 21157 21159
+ 1 21068
= 21069 21161
= 21067 1
* 51 1464
+ 15970 21164
* 51 5882
+ 15970 21166
= 21167 1
+ 51 21164
+ 51 21166
= 21170 328
spec 56 1464 2640
refl 21169
law 21173
subst 21171 21164 1464 21172 21174
+ 1 21166
= 21167 21176
refl 21165
law 21178
subst 21177 15970 51 16052 21179
subst 21168 21169 21022 21175 21180
* 51 328
+ 15970 55
= 21182 21183
spec 20514 51 20515
spec 21184 1464 21185
subst 21163 21165 21022 21181 21186
refl 21066
law 21188
subst 21162 21064 21022 21187 21189
subst 21070 21071 21029 21160 21190
* 21024 1
+ 55 7297
= 21192 21193
spec 5929 4070 5930
spec 21194 21022 21195
subst 21027 21066 21029 21191 21196
subst 21027 21029 21016 21063 21197
* 21021 495
* 21024 21005
= 21200 21192
= 21005 1
+ 1464 51
+ 1 5882
= 5884 21204
spec 15 1464 2640
spec 21205 51 21206
s 1464
+ 5882 51
= 1 21209
= 21209 1
+ 1464 0
s 21212
+ 5882 0
s 21214
= 21215 208
add0 1464
law 21217
refl 21213
law 21219
subst 21216 21212 1464 21218 21220
addS 1464 0
law 21222
subst 21211 21213 21208 21221 21223
refl 21203
law 21225
subst 21210 21203 21208 21224 21226
= 21005 208
refl 495
law 21229
subst 21228 70 1464 5896 21230
subst 21202 21208 21203 21227 21231
subst 21202 21203 21022 21207 21232
refl 21199
law 21234
subst 21201 495 21022 21233 21235
* 1 21005
= 21018 21237
= 21017 1
+ 4070 51
spec 21078 51 21079
s 4070
+ 2210 51
= 1 21243
= 21243 1
+ 4070 0
s 21246
+ 2210 0
s 21248
= 21249 208
add0 4070
law 21251
refl 21247
law 21253
subst 21250 21246 4070 21252 21254
addS 4070 0
law 21256
subst 21245 21247 21242 21255 21257
refl 21240
law 21259
subst 21244 21240 21242 21258 21260
= 21017 208
refl 500
law 21263
subst 21262 69 4070 6773 21264
subst 21239 21242 21240 21261 21265
subst 21239 21240 21021 21241 21266
refl 501
law 21268
subst 21238 500 21021 21267 21269
subst 21020 21199 21023 21236 21270
subst 21020 21023 21016 21198 21271
subst 21019 501 21016 21272 21269
+ 21015 51
+ 5882 2210
+ 21030 21275
+ 21276 51
= 21277 1
+ 51 21014
+ 21013 21279
+ 21030 328
+ 51 21039
= 21281 21282
* 17 19758
+ 21284 8
+ 21284 1
+ 5 21286
= 21285 21287
all 21288
spec 34 21013 2640
spec 21289 51 21290
spec 21283 21014 21291
+ 21014 51
+ 21013 21293
+ 21275 51
+ 21030 21295
= 21296 21039
= 21295 1
+ 1464 21021
+ 5882 328
= 21300 21055
spec 21047 51 21048
spec 21301 4070 21302
+ 1464 21240
+ 5882 21243
= 21305 5884
refl 21304
law 21307
subst 21306 21240 21021 21241 21308
+ 21275 1
+ 5882 21076
= 21310 21311
+ 2205 5
+ 21313 1
= 21314 21043
all 21315
spec 23 1464 2640
spec 21316 4070 21317
spec 21312 51 21318
subst 21298 21304 21299 21309 21319
subst 21298 21299 21279 21303 21320
refl 21294
law 21322
subst 21297 21293 21279 21321 21323
+ 21276 1
+ 21030 21310
= 21325 21326
+ 21284 5
+ 21328 1
= 21329 21285
all 21330
spec 23 21013 2640
spec 21331 21014 21332
spec 21327 51 21333
subst 21278 21294 21280 21324 21334
subst 21278 21280 21016 21292 21335
s 21015
= 1 21277
+ 21015 0
s 21339
+ 21276 0
s 21341
= 21342 208
add0 21015
law 21344
refl 21340
law 21346
subst 21343 21339 21015 21345 21347
addS 21015 0
law 21349
subst 21278 21340 21337 21348 21350
refl 21274
law 21352
subst 21338 21274 21337 21351 21353
= 21009 208
= 21008 1
* 1 4070
+ 21357 5
+ 1 21358
* 17 21359
* 5 2210
+ 21361 17
+ 5 21362
* 127 21363
= 21364 1
* 17 21358
+ 70 21366
* 127 21362
+ 163 21368
= 21369 1
+ 1464 21366
+ 5882 21368
= 21372 5884
= 21368 1
* 17 21357
+ 21375 69
* 127 21361
+ 21377 445
= 21378 1
+ 21013 69
+ 21030 445
= 21381 21039
refl 21380
law 21383
subst 21382 69 4070 6773 21384
+ 1 445
= 21378 21386
= 21377 1
* 17 4070
* 1 21389
* 5 20411
= 21391 59
= 20411 1
* 4070 17
spec 9314 17 9317
* 69 17
= 20417 1143
refl 21396
law 21398
subst 21397 69 4070 6773 21399
= 1 20417
spec 9325 17 9326
subst 21401 21396 21389 21402 21399
subst 21393 21396 21394 21400 21403
subst 21393 21394 21012 21395 21404
refl 21390
law 21406
subst 21392 21389 21012 21405 21407
* 1464 4070
spec 7306 4070 7307
* 70 4070
* 163 2210
= 21412 7253
refl 21411
law 21414
subst 21413 70 1464 5896 21415
= 1 21412
spec 7318 4070 7321
subst 21417 21411 21375 21418 21415
subst 21388 21411 21409 21416 21419
subst 21388 21409 21390 21410 21420
subst 21388 21390 21013 21408 21421
refl 21376
law 21423
subst 21387 21375 21013 21422 21424
subst 21379 21380 21028 21385 21425
+ 21361 1
* 127 21427
+ 21377 350
= 21428 21429
spec 19946 21357 19947
spec 21430 5 21431
subst 21374 21376 21028 21426 21432
refl 21371
law 21434
subst 21373 21366 21028 21433 21435
+ 1 21368
= 21369 21437
refl 21367
law 21439
subst 21438 70 1464 5896 21440
subst 21370 21371 21034 21436 21441
spec 19946 1 19947
spec 19177 21358 21443
subst 21365 21367 21034 21442 21444
subst 21365 21034 21015 21050 21445
= 21008 350
= 21007 1
+ 21358 1
+ 21362 5
= 21450 1
+ 21357 13
+ 21361 8
+ 5 21427
= 21453 21454
* 17 6741
+ 21456 8
+ 21456 1
+ 5 21458
= 21457 21459
all 21460
spec 34 21357 2640
spec 21461 1 21462
spec 21455 5 21463
+ 21357 8
+ 21361 18
= 21466 21427
refl 21465
law 21468
subst 21467 8 13 10019 21469
+ 21362 1
+ 21361 25
= 21471 21472
+ 21456 5
+ 21474 1
= 21475 21457
all 21476
spec 23 21357 2640
spec 21477 5 21478
spec 21473 1 21479
subst 21451 21465 21452 21470 21480
subst 21451 21452 21359 21464 21481
= 21007 13
= 21006 1
* 5 21022
* 17 21025
= 21486 1
+ 5 21357
spec 5822 21357 5823
* 5 1464
+ 6003 21490
* 17 5882
+ 6805 21492
= 21493 1
+ 5 21490
+ 17 21492
= 21496 25
= 21492 1
* 64 17
spec 4073 17 4075
* 59 17
* 69 127
= 21502 1143
refl 21501
law 21504
subst 21503 59 64 4081 21505
= 1 21502
spec 84 17 21106
subst 21507 21501 21490 21508 21505
subst 21498 21501 21499 21506 21509
subst 21498 21499 21357 21500 21510
refl 21495
law 21512
subst 21497 21490 21357 21511 21513
+ 1 21492
= 21493 21515
refl 21491
law 21517
subst 21516 6003 5 13976 21518
subst 21494 21495 21488 21514 21519
spec 19193 1464 19194
subst 21487 21491 21488 21520 21521
subst 21487 21488 21358 21489 21522
= 21006 70
refl 496
law 21525
subst 21524 495 21022 21233 21526
subst 21484 21485 21358 21523 21527
refl 497
law 21529
subst 21483 496 21358 21528 21530
subst 21448 21449 21359 21482 21531
refl 498
law 21533
subst 21447 497 21359 21532 21534
subst 21356 21360 21015 21446 21535
refl 499
law 21537
subst 21355 498 21015 21536 21538
subst 21010 21337 21274 21354 21539
subst 21010 21274 21016 21336 21540
subst 21010 21016 501 21273 21541
gen 21542
gen 21543
gen 21544
mp 505 21004 21545
intro 21546
* 15371 5
* 16582 1
s 21549
= 21548 21550
imp 21551 89
all 21552
imp 21553 89
imp 21554 89
all 21555
imp 21556 89
= 58 461
imp 21558 89
all 21559
spec 17304 208 2640
spec 332 1 2640
mp 332 21561 21562
spec 7482 127 7491
+ 208 5
= 21565 17
spec 514 5 2640
+ 6 17
= 21568 1
+ 51 13
+ 183 5
= 1 21571
= 21571 1
+ 5799 5
= 21574 1
+ 51 18
= 21576 328
refl 20545
law 21578
subst 21577 8 13 10019 21579
+ 5799 1
= 21581 5741
spec 21059 5 21060
spec 21582 1 21583
subst 21575 20545 21570 21580 21584
= 21571 13
refl 7
law 21587
subst 21586 6 5797 5843 21588
subst 21573 21057 21570 21585 21589
subst 21572 7 21570 21590 21588
+ 328 5
spec 21059 1 21060
spec 21058 5 21593
= 21568 42
= 6 1
spec 15 1 2640
spec 14 51 21597
= 1 5821
= 5821 1
s 16061
= 5829 208
add0 1
law 21603
refl 21601
law 21605
subst 21602 16061 1 21604 21606
addS 1 0
law 21608
subst 21600 21601 208 21607 21609
refl 16079
law 21611
subst 21599 16079 208 21610 21612
subst 21596 16079 328 21598 21613
refl 21565
law 21615
subst 21595 208 328 21614 21616
subst 21569 21592 21570 21594 21617
subst 21569 21570 7 21591 21618
subst 21569 7 17 2640 21619
mp 21566 21567 21620
intro 21621
mp 516 21564 21622
mp 4313 21623 2640
mp 2050 21563 21624
* 17446 5
s 20927
= 21626 21627
imp 21628 89
all 21629
imp 21630 89
imp 21631 89
all 21632
imp 21633 89
* 15371 1
* 15370 15370
* 15370 21636
s 21637
= 21635 21638
imp 21639 89
all 21640
= 328 15370
imp 21642 89
all 21643
imp 21644 89
spec 443 473 2640
= 328 658
imp 21647 89
all 21648
imp 21649 89
imp 341 21650
imp 8353 21651
spec 348 183 2640
spec 21652 461 21653
mp 8349 21654 18731
mp 7572 21655 2640
mp 21645 21646 21656
* 653 780
s 21658
* 21659 5
s 20912
= 21660 21661
imp 21662 89
all 21663
imp 21664 89
imp 21665 89
all 21666
imp 21667 89
* 651 17445
* 6618 21669
+ 21670 5
* 17446 21671
= 21672 21627
imp 21673 89
all 21674
imp 21675 89
* 395 15370
* 4896 21677
+ 21678 1
spec 21666 21679 2640
* 15371 21679
* 16582 21678
s 21682
= 21681 21683
spec 21674 21678 2640
= 21672 1
* 15371 21678
+ 21687 21635
* 17446 21670
+ 21689 21626
= 21690 1
+ 21687 21638
* 17445 17445
* 17445 21693
s 21694
+ 21689 21695
= 21696 1
* 606 21678
s 21698
+ 21687 21699
* 16520 21670
s 21701
+ 21689 21702
= 21703 1
+ 15371 606
* 21705 21678
s 21706
+ 17446 16520
* 21708 21670
s 21709
* 1 21670
s 21711
= 21710 21712
= 1 16611
= 16611 1
+ 395 183
* 21716 605
s 21717
+ 651 395
* 21719 612
s 21720
= 21721 1
+ 15370 606
s 21723
= 1 21708
+ 17446 1
+ 17445 1
s 21727
= 21726 21728
spec 11 15370 2640
spec 21729 606 21730
refl 21705
law 21732
subst 21725 21705 21724 21731 21733
= 21721 208
* 21719 1
+ 661 400
= 21736 21737
+ 653 5
* 21739 1
+ 6316 59
= 21740 21741
all 21742
spec 80 395 2640
spec 21743 183 21744
spec 21738 605 21745
refl 21718
law 21747
subst 21735 21717 21723 21746 21748
subst 21722 21724 21705 21734 21749
s 9196
= 16611 21751
+ 395 17
s 21753
= 1 21719
addS 395 17
law 21756
refl 21716
law 21758
subst 21755 21716 21754 21757 21759
= 653 208
+ 651 127
= 1 21762
refl 21753
law 21764
subst 21763 21753 142 2640 21765
refl 651
law 21767
subst 21761 142 21753 21766 21768
subst 19321 21754 21716 21760 21769
refl 16582
law 21771
subst 21752 651 21716 21770 21772
subst 21715 21718 21705 21750 21773
subst 21714 16582 21705 21774 21772
refl 21707
law 21776
subst 21713 21705 16582 21775 21777
+ 21687 21698
s 21779
+ 21689 21701
s 21781
= 21782 208
= 1 21709
* 21708 1
* 17446 1
* 16520 1
+ 21786 21787
= 21785 21788
+ 21659 5
* 21790 1
* 21659 1
+ 21792 59
= 21791 21793
all 21794
spec 80 15371 2640
spec 21795 606 21796
spec 21789 21678 21797
refl 21706
law 21799
subst 21784 21706 21779 21798 21800
refl 21780
law 21802
subst 21783 21779 21706 21801 21803
addS 21687 21698
law 21805
subst 21704 21780 21707 21804 21806
subst 21704 21707 21683 21778 21807
+ 21689 208
= 21696 21809
= 1 21701
= 21701 1
* 183 4896
* 605 21677
* 21813 21814
* 612 21669
* 1 21816
= 21817 21694
* 395 6618
= 1 21819
= 21819 1
* 395 293
* 651 16260
= 21823 661
refl 21822
law 21825
subst 21824 293 605 2640 21826
+ 21361 5882
+ 4070 21828
+ 5 21829
= 1 21823
= 21823 1
+ 5 4070
* 5738 21833
* 5938 19739
= 21835 1
+ 21833 21828
+ 19739 1
+ 17 21076
= 21838 21839
spec 5765 4070 5766
spec 21840 21828 21841
* 51 21833
* 127 21833
+ 21843 21844
* 51 19739
* 142 19739
+ 21846 21847
= 21848 1
+ 21833 21844
+ 19739 21847
= 21851 21838
= 21847 1
+ 5882 21361
+ 1 2205
= 21044 21855
spec 15 5882 2640
spec 21856 21361 21857
* 127 4070
+ 163 21859
* 142 2210
+ 161 21861
= 21862 1
+ 5882 21859
+ 2205 21861
= 21865 21044
= 21861 1
* 5 445
* 17 2082
= 21869 70
refl 21868
law 21871
subst 21870 445 2210 7264 21872
* 5882 17
spec 13435 17 13436
* 163 17
* 161 127
= 21877 1143
refl 21876
law 21879
subst 21878 163 5882 13439 21880
= 1 21877
spec 13445 17 13446
subst 21882 21876 21859 21883 21880
subst 21867 21876 21874 21881 21884
subst 21867 21874 21868 21875 21885
subst 21867 21868 21361 21873 21886
refl 21864
law 21888
subst 21866 21859 21361 21887 21889
+ 1 21861
= 21862 21891
refl 21860
law 21893
subst 21892 163 5882 13439 21894
subst 21863 21864 21854 21890 21895
* 142 25
+ 161 1513
= 21897 21898
* 461 8
+ 1956 1368
= 21900 21901
all 21902
spec 74 127 2640
spec 21903 5 21904
spec 21899 4070 21905
subst 21853 21860 21854 21896 21906
subst 21853 21854 21828 21858 21907
refl 21850
law 21909
subst 21852 21844 21828 21908 21910
+ 1 21847
= 21848 21912
= 21846 1
* 51 4070
+ 259 21915
+ 10750 20489
= 21917 1
+ 5 21915
+ 17 20489
= 21920 25
spec 56 4070 2640
refl 21919
law 21923
subst 21921 21915 4070 21922 21924
+ 1 20489
= 21917 21926
refl 21916
law 21928
subst 21927 259 5 20503 21929
subst 21918 21919 21833 21925 21930
spec 20510 4070 20516
subst 21914 21916 21833 21931 21932
refl 21845
law 21934
subst 21913 21843 21833 21933 21935
subst 21849 21850 21837 21911 21936
spec 20610 21833 20611
subst 21836 21845 21837 21937 21938
subst 21836 21837 21830 21842 21939
* 5738 293
* 5938 16260
= 21942 20608
= 16260 1
* 5799 5
* 5738 17
= 21946 1
+ 259 69
+ 10750 445
= 21949 1
+ 5 69
+ 17 445
= 21952 25
refl 21951
law 21954
subst 21953 69 4070 6773 21955
= 21949 21386
refl 21948
law 21958
subst 21957 259 5 20503 21959
subst 21950 21951 21833 21956 21960
= 20590 20593
spec 5929 17 5930
spec 21962 5 21963
subst 21947 21948 21833 21961 21964
= 16260 1464
refl 293
law 21967
subst 21966 183 5799 14225 21968
subst 21944 21945 21833 21965 21969
refl 21941
law 21971
subst 21943 293 21833 21970 21972
* 1 16260
= 21823 21974
subst 21975 395 5738 20093 21826
subst 21832 21941 21834 21973 21976
subst 21832 21834 21830 21940 21977
subst 21831 21822 21830 21978 21826
+ 5 5882
* 5799 21980
+ 17 2205
* 5738 21982
= 21983 1
+ 4070 21361
+ 21980 21985
+ 2210 21456
+ 21982 21987
= 21988 1
+ 5882 21985
+ 5 21990
+ 2205 21987
+ 17 21992
= 21993 25
= 21992 1
+ 4070 21854
+ 2205 21456
+ 2210 21997
= 21998 21076
refl 21996
law 22000
subst 21999 21854 21828 21858 22001
+ 2205 21076
+ 2210 21044
= 22003 22004
+ 973 8
+ 973 1
+ 5 22007
= 22006 22008
all 22009
spec 34 5882 2640
spec 22010 4070 22011
spec 22005 21361 22012
subst 21995 21996 21829 22002 22013
refl 21991
law 22015
subst 21994 21990 21829 22014 22016
+ 21982 1
+ 17 21044
= 22018 22019
spec 5765 5882 5766
spec 22020 21985 22021
subst 21989 21991 21830 22017 22022
* 51 21980
* 17 21980
+ 22024 22025
* 51 21982
* 127 21982
+ 22027 22028
= 22029 1
+ 21980 22025
+ 21982 22028
= 22032 22018
= 22028 1
+ 69 21492
* 127 2205
+ 445 22036
= 22037 1
+ 4070 21492
+ 2210 22036
= 22040 21076
= 22036 1
* 4070 127
spec 9314 127 9317
* 445 142
= 22045 5857
refl 21502
law 22047
subst 22046 69 4070 6773 22048
= 1 22045
spec 9325 127 9326
subst 22050 21502 21492 22051 22048
subst 22042 21502 22043 22049 22052
subst 22042 22043 21361 22044 22053
refl 22039
law 22055
subst 22041 21492 21361 22054 22056
+ 1 22036
= 22037 22058
refl 22035
law 22060
subst 22059 69 4070 6773 22061
subst 22038 22039 21985 22057 22062
* 127 25
+ 445 350
= 22064 22065
spec 19946 5 19947
spec 22066 5882 22067
subst 22034 22035 21985 22063 22068
refl 22031
law 22070
subst 22033 22025 21985 22069 22071
+ 1 22028
= 22029 22073
= 22027 1
+ 259 21166
* 51 2205
+ 10750 22077
= 22078 1
+ 5 21166
+ 17 22077
= 22081 25
spec 56 5882 2640
refl 22080
law 22084
subst 22082 21166 5882 22083 22085
+ 1 22077
= 22078 22087
refl 22076
law 22089
subst 22088 259 5 20503 22090
subst 22079 22080 21980 22086 22091
spec 20510 5882 20516
subst 22075 22076 21980 22092 22093
refl 22026
law 22095
subst 22074 22024 21980 22094 22096
subst 22030 22031 21986 22072 22097
spec 21962 21980 21963
subst 21984 22026 21986 22098 22099
subst 21984 21986 21830 22023 22100
* 5799 4896
* 5738 6618
= 22103 20590
= 6618 1
* 5738 5
* 5938 17
= 22107 1
+ 259 163
+ 10750 161
= 22110 1
+ 5 163
+ 17 161
= 22113 25
refl 22112
law 22115
subst 22114 163 5882 13439 22116
+ 1 161
= 22110 22118
refl 22109
law 22120
subst 22119 259 5 20503 22121
subst 22111 22112 21980 22117 22122
spec 20610 5 20611
subst 22108 22109 21980 22123 22124
= 6618 1464
refl 4896
law 22127
subst 22126 395 5738 20093 22128
subst 22105 22106 21980 22125 22129
refl 22102
law 22131
subst 22104 4896 21980 22130 22132
* 1 6618
= 21819 22134
refl 21813
law 22136
subst 22135 183 5799 14225 22137
subst 21821 22102 21981 22133 22138
subst 21821 21981 21830 22101 22139
subst 21821 21830 21822 21979 22140
subst 21821 21822 15370 21827 22141
subst 21820 21813 15370 22142 22137
* 17445 1
= 22144 21694
= 1 21816
= 21816 1
* 605 395
* 22148 15370
* 612 651
* 22150 17445
* 1 17445
= 22151 22152
spec 9197 395 9198
refl 22149
law 22155
subst 22153 22148 15370 22154 22156
= 1 22151
* 22150 1
* 612 661
= 22159 22160
spec 9220 395 9221
spec 22161 15370 22162
subst 22158 22149 21814 22163 22156
subst 22147 22149 21636 22157 22164
refl 21814
law 22166
subst 22146 21814 21636 22165 22167
refl 21637
law 22169
subst 22145 21636 21814 22168 22170
subst 21818 15370 21813 22143 22171
* 6618 1
* 16520 22173
* 21819 3217
= 22174 22175
* 16566 59
* 658 7752
= 22177 22178
all 22179
* 6329 59
* 1116 70
= 22181 22182
all 22183
all 22184
spec 451 183 2640
spec 22185 605 22186
spec 22180 4896 22187
spec 22176 21677 22188
subst 21812 21815 21637 22172 22189
refl 21698
law 22191
subst 21811 21698 21637 22190 22192
refl 21692
law 22194
subst 21810 21637 21698 22193 22195
subst 21697 21700 21683 21808 22196
+ 21689 1
= 21690 22198
refl 21688
law 22200
subst 22199 21635 21638 2640 22201
subst 21691 21692 21683 22197 22202
+ 21670 1
* 17446 22204
+ 21689 21786
= 22205 22206
* 21659 8
+ 21660 21792
= 22208 22209
all 22210
spec 74 15371 2640
spec 22211 21678 22212
spec 22207 1 22213
subst 21686 21688 21683 22203 22214
mp 21684 21685 22215
intro 22216
mp 21676 21680 22217
intro 22218
mp 21668 2640 22219
intro 22220
gen 22221
mp 21641 21657 22222
intro 22223
dne 22224
mp 21634 2640 22225
intro 22226
gen 22227
mp 21560 21625 22228
intro 22229
dne 22230
mp 21557 2640 22231
intro 22232
gen 22233
mp 248 2640 22234
intro 22235
dne 22236
intro 22237
intro 22238
intro 22239
intro 22240
gen 22241
gen 22242
gen 22243
gen 22244
mp 494 21547 22245
intro 22246
* 2082 69
= 22248 1
* 127 83
* 127 69
* 142 22251
= 22252 1
* 127 4072
* 161 163
= 1 22255
spec 13445 70 13446
refl 447
law 22258
subst 22256 447 22254 22257 22259
= 22252 1513
= 22251 1
* 17 163
= 1 22263
= 22263 1
= 22263 70
refl 4072
law 22267
subst 22266 70 1464 5896 22268
subst 22265 21490 21357 21511 22269
subst 22264 4072 21357 22270 22268
* 17 64
= 21859 1
* 1 69
= 21868 59
refl 22274
law 22276
subst 22275 69 4070 6773 22277
* 1464 5
spec 7306 5 7307
* 70 5
= 21876 1464
refl 22281
law 22283
subst 22282 70 1464 5896 22284
= 1 21876
spec 7318 5 7321
subst 22286 22281 22272 22287 22284
subst 22273 22281 22279 22285 22288
subst 22273 22279 22274 22280 22289
subst 22273 22274 21357 22278 22290
= 22251 350
refl 83
law 22293
subst 22292 59 64 4081 22294
subst 22262 22272 21357 22291 22295
subst 22262 21357 4072 22271 22296
refl 22250
law 22298
subst 22261 83 4072 22297 22299
subst 22253 22254 447 22260 22300
spec 20425 59 20426
subst 22249 22250 447 22301 22302
gen 22303
gen 22304
gen 22305
gen 22306
mp 452 22247 22307
intro 22308
* 17 21011
s 22310
= 1831 22311
imp 22312 89
all 22313
imp 22314 89
s 59
* 6 22316
= 22317 438
spec 22313 22316 2640
s 64
* 208 22320
* 1 1
* 1 22322
s 22323
= 22321 22324
* 6 5
s 22326
* 15610 22327
= 22328 1
+ 22322 22323
+ 22322 22330
+ 22322 22331
+ 1 22332
+ 1 22333
+ 1 22334
+ 51 22335
+ 51 22336
* 208 208
* 208 22338
s 22339
* 6 6
* 6 22341
s 22342
= 1 22343
= 22343 1
+ 22336 51
+ 436 437
+ 436 22347
+ 436 22348
+ 5 22349
+ 5 22350
+ 5 22351
+ 51 22352
+ 22353 51
= 22354 1
+ 22335 51
+ 51 22356
+ 22352 51
+ 51 22358
= 22359 328
= 22358 1
+ 51 22334
+ 1 22362
spec 20546 22334 20548
+ 22334 51
+ 1 22365
+ 22351 51
+ 5 22367
= 22368 8
= 22367 1
+ 51 22333
+ 1 22371
spec 20546 22333 20548
+ 22333 51
+ 1 22374
+ 22350 51
+ 5 22376
= 22377 8
= 22376 1
+ 51 22332
+ 1 22380
spec 20546 22332 20548
+ 22332 51
+ 1 22383
+ 22349 51
+ 5 22385
= 22386 8
= 22385 1
+ 51 22331
+ 22322 22389
+ 436 328
+ 436 1
+ 51 22392
= 22391 22393
+ 21011 8
+ 21011 1
+ 5 22396
= 22395 22397
all 22398
spec 34 22322 2640
spec 22399 51 22400
spec 22394 22331 22401
+ 22331 51
+ 22322 22403
+ 22348 51
+ 436 22405
= 22406 22392
= 22405 1
+ 51 22330
+ 22322 22409
spec 22394 22330 22401
+ 22330 51
+ 22322 22412
+ 22347 51
+ 436 22414
= 22415 22392
= 22414 1
+ 51 22323
+ 22322 22418
spec 22394 22323 22401
+ 22323 51
+ 22322 22421
+ 437 51
+ 436 22423
= 22424 22392
+ 437 1
+ 1 437
= 22426 22427
spec 15 22323 2640
spec 22428 51 22429
refl 22422
law 22431
subst 22425 22421 22418 22430 22432
+ 22347 1
+ 436 22426
= 22434 22435
+ 21011 5
+ 22437 1
= 22438 22395
all 22439
spec 23 22322 2640
spec 22440 22323 22441
spec 22436 51 22442
subst 22417 22422 22419 22433 22443
subst 22417 22419 22409 22420 22444
refl 22413
law 22446
subst 22416 22412 22409 22445 22447
+ 22348 1
+ 436 22434
= 22449 22450
spec 22440 22330 22441
spec 22451 51 22452
subst 22408 22413 22410 22448 22453
subst 22408 22410 22389 22411 22454
refl 22404
law 22456
subst 22407 22403 22389 22455 22457
+ 22349 1
+ 436 22449
= 22459 22460
spec 22440 22331 22441
spec 22461 51 22462
subst 22388 22404 22390 22458 22463
subst 22388 22390 22380 22402 22464
refl 22384
law 22466
subst 22387 22383 22380 22465 22467
+ 22350 1
+ 5 22459
= 22469 22470
spec 22 22332 19113
spec 22471 51 22472
subst 22379 22384 22381 22468 22473
subst 22379 22381 22371 22382 22474
refl 22375
law 22476
subst 22378 22374 22371 22475 22477
+ 22351 1
+ 5 22469
= 22479 22480
spec 22 22333 19113
spec 22481 51 22482
subst 22370 22375 22372 22478 22483
subst 22370 22372 22362 22373 22484
refl 22366
law 22486
subst 22369 22365 22362 22485 22487
+ 22352 1
+ 5 22479
= 22489 22490
spec 22 22334 19113
spec 22491 51 22492
subst 22361 22366 22363 22488 22493
subst 22361 22363 22336 22364 22494
refl 22357
law 22496
subst 22360 22356 22336 22495 22497
+ 22353 1
+ 51 22489
= 22499 22500
spec 21059 22335 21060
spec 22501 51 22502
subst 22355 22357 22337 22498 22503
s 22336
= 1 22354
+ 22336 0
s 22507
+ 22353 0
s 22509
= 22510 208
add0 22336
law 22512
refl 22508
law 22514
subst 22511 22507 22336 22513 22515
addS 22336 0
law 22517
subst 22355 22508 22505 22516 22518
refl 22346
law 22520
subst 22506 22346 22505 22519 22521
= 22343 208
= 22342 1
+ 1 22322
+ 1 22525
+ 51 22526
* 328 22527
+ 5 436
+ 5 22529
+ 51 22530
* 5797 22531
= 22532 1
+ 1 22331
+ 22527 22534
+ 5 22348
+ 22531 22536
= 22537 1
+ 22526 22534
+ 51 22539
+ 22530 22536
+ 51 22541
= 22542 328
= 22541 1
+ 22525 22534
+ 1 22545
+ 22529 22536
+ 5 22547
= 22548 8
= 22547 1
+ 22322 22534
+ 1 22551
+ 436 22536
+ 5 22553
= 22554 8
+ 436 8
+ 5 22392
= 22556 22557
spec 22399 1 22400
spec 22558 22331 22559
refl 22552
law 22561
subst 22555 22551 22333 22560 22562
+ 22529 1
= 22564 22557
spec 22 22322 19113
spec 22565 22534 22566
subst 22550 22552 22334 22563 22567
refl 22546
law 22569
subst 22549 22545 22334 22568 22570
+ 22530 1
+ 5 22564
= 22572 22573
spec 22 22525 19113
spec 22574 22534 22575
subst 22544 22546 22335 22571 22576
refl 22540
law 22578
subst 22543 22539 22335 22577 22579
+ 22531 1
+ 51 22572
= 22581 22582
spec 21059 22526 21060
spec 22583 22534 22584
subst 22538 22540 22336 22580 22585
* 51 22527
* 1 22527
+ 22587 22588
* 51 22531
* 5 22531
+ 22590 22591
= 22592 1
+ 22527 22588
+ 22531 22591
= 22595 22581
= 22591 1
* 1 22526
+ 52 22598
* 5 22530
+ 6003 22600
= 22601 1
+ 1 22598
+ 5 22600
= 22604 8
= 22600 1
* 1 22525
+ 22322 22607
* 5 22529
+ 436 22609
= 22610 22392
* 5 8
+ 436 59
= 22612 22613
spec 73 1 6013
spec 22614 22322 22615
refl 22608
law 22617
subst 22611 22607 22330 22616 22618
spec 22614 22525 22615
subst 22606 22608 22331 22619 22620
refl 22603
law 22622
subst 22605 22598 22331 22621 22623
+ 1 22600
= 22601 22625
refl 22599
law 22627
subst 22626 52 1 6021 22628
subst 22602 22603 22534 22624 22629
spec 6028 22526 6029
subst 22597 22599 22534 22630 22631
refl 22594
law 22633
subst 22596 22588 22534 22632 22634
+ 1 22591
= 22592 22636
= 22590 1
* 51 22526
+ 15970 22639
* 51 22530
+ 15970 22641
= 22642 1
+ 51 22639
+ 51 22641
= 22645 328
= 22641 1
* 51 22525
+ 55 22648
* 51 22529
+ 259 22650
= 22651 1
+ 1 22648
+ 5 22650
= 22654 8
= 22650 1
* 51 22322
+ 55 22657
* 51 436
+ 259 22659
= 22660 1
+ 1 22657
+ 5 22659
= 22663 8
spec 56 22322 2640
refl 22662
law 22666
subst 22664 22657 22322 22665 22667
+ 1 22659
= 22660 22669
refl 22658
law 22671
subst 22670 55 1 5918 22672
subst 22661 22662 22525 22668 22673
spec 20514 1 20515
spec 20513 22322 22675
subst 22656 22658 22525 22674 22676
refl 22653
law 22678
subst 22655 22648 22525 22677 22679
+ 1 22650
= 22651 22681
refl 22649
law 22683
subst 22682 55 1 5918 22684
subst 22652 22653 22526 22680 22685
spec 20513 22525 22675
subst 22647 22649 22526 22686 22687
refl 22644
law 22689
subst 22646 22639 22526 22688 22690
+ 1 22641
= 22642 22692
refl 22640
law 22694
subst 22693 15970 51 16052 22695
subst 22643 22644 22527 22691 22696
spec 21184 22526 21185
subst 22638 22640 22527 22697 22698
refl 22589
law 22700
subst 22637 22587 22527 22699 22701
subst 22593 22594 22535 22635 22702
spec 5929 1 5930
spec 5928 22527 22704
subst 22533 22589 22535 22703 22705
subst 22533 22535 22336 22586 22706
* 328 22338
* 5797 22341
= 22709 5926
= 22341 1
* 328 328
* 5797 5797
= 22713 1
+ 328 22525
spec 21058 22525 21593
* 1 328
+ 21182 22717
* 51 5797
* 5 5797
+ 22719 22720
= 22721 1
+ 328 22717
+ 5797 22720
= 22724 21057
= 22720 1
+ 52 22322
+ 6003 436
+ 1 436
= 22728 22729
refl 22727
law 22731
subst 22730 52 1 6021 22732
spec 6028 1 6029
subst 22726 22727 22525 22733 22734
refl 22723
law 22736
subst 22725 22717 22525 22735 22737
+ 1 22720
= 22721 22739
= 22719 1
+ 15970 259
= 22742 1
+ 51 55
+ 51 259
= 22745 328
refl 22744
law 22747
subst 22746 55 1 5918 22748
+ 1 259
= 22742 22750
refl 21183
law 22752
subst 22751 15970 51 16052 22753
subst 22743 22744 328 22749 22754
spec 21184 1 21185
subst 22741 21183 328 22755 22756
refl 22718
law 22758
subst 22740 21182 328 22757 22759
subst 22722 22723 22715 22738 22760
spec 5928 328 22704
subst 22714 22718 22715 22761 22762
subst 22714 22715 22527 22716 22763
* 328 208
* 5797 6
= 22766 5926
refl 22765
law 22768
subst 22767 208 328 21614 22769
* 1 6
= 22341 22771
refl 22338
law 22773
subst 22772 208 328 21614 22774
subst 22711 22765 22712 22770 22775
subst 22711 22712 22527 22764 22776
refl 22708
law 22778
subst 22710 22338 22527 22777 22779
* 1 22341
= 22342 22781
refl 22339
law 22783
subst 22782 208 328 21614 22784
subst 22524 22708 22528 22780 22785
subst 22524 22528 22336 22707 22786
refl 22340
law 22788
subst 22523 22339 22336 22787 22789
subst 22345 22505 22346 22522 22790
subst 22345 22346 22337 22504 22791
subst 22344 22340 22337 22792 22789
+ 51 328
+ 51 22525
* 22794 22795
+ 51 5797
+ 51 22529
* 22797 22798
= 22799 1
+ 1 22534
+ 51 22801
+ 22795 22802
+ 5 22536
+ 51 22804
+ 22798 22805
= 22806 1
+ 22525 22802
+ 51 22808
+ 22529 22805
+ 51 22810
= 22811 328
= 22810 1
+ 22322 22802
+ 1 22814
+ 436 22805
+ 5 22816
= 22817 8
= 22816 1
+ 22322 22801
+ 51 22820
+ 436 22804
+ 51 22822
= 22823 328
= 22822 1
spec 22558 22534 22559
subst 22825 22552 22334 22563 22826
refl 22821
law 22828
subst 22824 22820 22334 22827 22829
spec 22394 22801 22401
subst 22819 22821 22362 22830 22831
refl 22815
law 22833
subst 22818 22814 22362 22832 22834
spec 22565 22802 22566
subst 22813 22815 22363 22835 22836
subst 22813 22363 22336 22364 22837
refl 22809
law 22839
subst 22812 22808 22336 22838 22840
+ 22798 1
+ 51 22564
= 22842 22843
spec 21059 22525 21060
spec 22844 22802 22845
subst 22807 22809 22337 22841 22846
* 51 22795
* 328 22795
+ 22848 22849
* 51 22798
* 5797 22798
+ 22851 22852
= 22853 1
+ 22795 22849
+ 22798 22852
= 22856 22842
= 22852 1
+ 1 22330
+ 22795 22859
+ 5 22347
+ 22798 22861
= 22862 1
+ 22525 22859
+ 51 22864
+ 22529 22861
+ 51 22866
= 22867 328
= 22866 1
+ 22322 22859
+ 1 22870
+ 436 22861
+ 5 22872
= 22873 8
spec 22558 22330 22559
refl 22871
law 22876
subst 22874 22870 22534 22875 22877
spec 22565 22859 22566
subst 22869 22871 22801 22878 22879
refl 22865
law 22881
subst 22868 22864 22801 22880 22882
spec 22844 22859 22845
subst 22863 22865 22802 22883 22884
* 1 22795
+ 22848 22886
* 5 22798
+ 22851 22888
= 22889 1
+ 22795 22886
+ 22798 22888
= 22892 22842
= 22888 1
+ 52 22607
+ 6003 22609
= 22896 1
+ 1 22607
+ 5 22609
= 22899 8
refl 22898
law 22901
subst 22900 22607 22330 22616 22902
+ 1 22609
= 22896 22904
refl 22895
law 22906
subst 22905 52 1 6021 22907
subst 22897 22898 22859 22903 22908
spec 6028 22525 6029
subst 22894 22895 22859 22909 22910
refl 22891
law 22912
subst 22893 22886 22859 22911 22913
+ 1 22888
= 22889 22915
= 22851 1
+ 15970 22648
+ 15970 22650
= 22919 1
+ 51 22648
+ 51 22650
= 22922 328
refl 22921
law 22924
subst 22923 22648 22525 22677 22925
= 22919 22681
refl 22918
law 22928
subst 22927 15970 51 16052 22929
subst 22920 22921 22795 22926 22930
spec 21184 22525 21185
subst 22917 22918 22795 22931 22932
refl 22887
law 22934
subst 22916 22848 22795 22933 22935
subst 22890 22891 22860 22914 22936
spec 5928 22795 22704
subst 22858 22887 22860 22937 22938
subst 22858 22860 22802 22885 22939
refl 22855
law 22941
subst 22857 22849 22802 22940 22942
+ 1 22852
= 22853 22944
refl 22850
law 22946
subst 22945 22848 22795 22933 22947
subst 22854 22855 22803 22943 22948
* 22797 1
+ 55 5926
= 22950 22951
spec 5929 328 5930
spec 22952 22795 22953
subst 22800 22850 22803 22949 22954
subst 22800 22803 22337 22847 22955
* 208 1
s 22957
* 22794 22958
* 22797 22327
= 22960 22950
= 22327 1
+ 22525 51
+ 22529 51
= 22964 1
+ 51 22322
+ 1 22966
spec 20546 22322 20548
+ 22322 51
+ 1 22969
+ 436 51
+ 5 22971
= 22972 8
= 22392 22729
spec 15 22322 2640
spec 22974 51 22975
refl 22970
law 22977
subst 22973 22969 22966 22976 22978
spec 22565 51 22566
subst 22965 22970 22967 22979 22980
subst 22965 22967 22795 22968 22981
s 22525
= 1 22964
+ 22525 0
s 22985
+ 22529 0
s 22987
= 22988 208
add0 22525
law 22990
refl 22986
law 22992
subst 22989 22985 22525 22991 22993
addS 22525 0
law 22995
subst 22965 22986 22983 22994 22996
refl 22963
law 22998
subst 22984 22963 22983 22997 22999
= 22327 208
= 22326 1
* 328 1
* 5797 5
= 23004 1
+ 55 22322
+ 259 436
= 23007 22729
refl 23006
law 23009
subst 23008 55 1 5918 23010
spec 5928 1 22704
subst 23005 23006 22525 23011 23012
= 22326 64
refl 22957
law 23015
subst 23014 208 328 21614 23016
subst 23002 23003 22525 23013 23017
refl 22958
law 23019
subst 23001 22957 22525 23018 23020
subst 22962 22983 22963 23000 23021
subst 22962 22963 22795 22982 23022
refl 22959
law 23024
subst 22961 22958 22795 23023 23025
* 1 22327
= 22328 23027
s 208
= 15610 1
+ 328 51
+ 5797 51
= 23032 1
+ 51 16079
+ 51 5821
= 23035 328
refl 23034
law 23037
subst 23036 16079 328 21598 23038
spec 21058 51 21593
subst 23033 23034 22794 23039 23040
s 328
= 1 23032
+ 328 0
s 23044
+ 5797 0
s 23046
= 23047 208
add0 328
law 23049
refl 23045
law 23051
subst 23048 23044 328 23050 23052
addS 328 0
law 23054
subst 23033 23045 23042 23053 23055
refl 23031
law 23057
subst 23043 23031 23042 23056 23058
= 15610 208
refl 23029
law 23061
subst 23060 208 328 21614 23062
subst 23030 23042 23031 23059 23063
subst 23030 23031 22794 23041 23064
* 23029 22958
refl 23066
law 23067
subst 23028 23029 22794 23065 23068
subst 22329 22959 22796 23026 23069
subst 22329 22796 22337 22956 23070
subst 22329 22337 22340 22793 23071
subst 22325 208 5 10540 23072
mp 22318 22319 23073
intro 23074
mp 22315 2640 23075
intro 23076
gen 23077
mp 211 10533 23078
intro 23079
dne 23080
intro 23081
gen 23082
mp 444 22309 23083
intro 23084
spec 213 1 2640
mp 207 23086 8683
intro 23087
gen 23088
mp 435 23085 23089
intro 23090
imp 422 89
all 23092
= 17828 17
imp 23094 89
all 23095
imp 23096 89
imp 23097 89
imp 706 23098
imp 23099 89
imp 23100 89
all 23101
imp 23102 89
* 208 5
spec 412 23104 2640
spec 23103 17 23105
imp 714 89
all 23107
imp 23108 89
spec 23107 1 2640
imp 17835 714
* 474 1
+ 23112 5
= 23113 605
imp 23114 89
all 23115
imp 23116 89
imp 23117 89
imp 15100 23118
imp 23119 89
imp 23120 15109
all 23121
= 415 612
imp 23123 89
all 23124
imp 23125 89
imp 23126 89
imp 283 23127
imp 23128 89
= 612 285
imp 23130 89
all 23131
imp 23132 89
imp 23133 89
imp 283 23134
imp 23135 89
imp 23129 23136
all 23137
all 23138
spec 426 127 2640
spec 23139 17 23140
spec 23122 5 23141
spec 23111 1 23142
mp 422 23143 2640
mp 292 23110 23144
intro 23145
mp 23109 2640 23146
intro 23147
gen 23148
mp 23093 23106 23149
intro 23150
dne 23151
gen 23152
gen 23153
gen 23154
mp 433 23091 23155
intro 23156
mp 421 2640 17974
intro 23158
dne 23159
mp 283 2640 23160
mp 419 2640 2640
intro 23162
intro 23163
mp 421 2640 23164
intro 23165
dne 23166
spec 557 1 2640
= 1 17987
subst 23169 415 142 2640 17995
subst 4883 415 285 17996 23170
mp 286 23168 23171
intro 23172
mp 559 2640 23173
intro 23174
gen 23175
mp 418 23167 23176
intro 23177
dne 23178
mp 289 23161 23179
intro 23180
intro 23181
gen 23182
gen 23183
gen 23184
gen 23185
mp 427 23157 23186
intro 23187
= 401 183
imp 23189 89
all 23190
imp 23191 89
imp 23192 89
imp 399 23193
imp 23194 89
imp 23195 89
all 23196
imp 23197 89
imp 411 23198
all 23199
= 10545 0
imp 23201 89
all 23202
imp 23203 89
imp 23204 89
imp 10544 23205
imp 23206 89
imp 23207 89
all 23208
imp 23209 89
ind 411
+ 58 0
= 23212 0
imp 23213 89
all 23214
imp 23215 89
imp 23216 89
imp 332 23217
imp 23218 89
spec 23208 0 2640
mp 332 2640 21562
* 208 0
+ 23222 0
= 23223 0
spec 23214 0 2640
* 6 0
+ 23226 0
= 23227 1
mul0 208
law 23229
add0 23222
law 23231
subst 23228 23222 0 23230 23232
mp 23224 23225 23233
intro 23234
mp 23216 23221 23235
intro 23236
mp 23219 23220 23237
intro 23238
mp 23210 23211 23239
+ 661 5
= 23241 395
imp 23242 89
all 23243
imp 23244 89
imp 23245 89
imp 7474 23246
imp 23247 89
imp 23248 89
all 23249
imp 23250 89
mp 405 2640 2640
intro 23252
intro 23253
mp 407 2640 23254
intro 23255
dne 23256
+ 6316 5
= 23258 651
imp 23259 89
all 23260
imp 23261 89
imp 23262 89
imp 10571 23263
imp 23264 89
imp 23265 89
all 23266
imp 23267 89
= 6 395
imp 23269 89
= 15314 651
imp 23271 89
all 23272
imp 23273 89
+ 661 183
= 23275 395
imp 23276 89
all 23277
imp 23278 89
imp 23279 89
imp 23274 23280
imp 23281 89
spec 23266 6 2640
imp 5820 89
= 15319 5
imp 23285 89
all 23286
imp 23287 89
imp 23284 23288
imp 7486 23289
spec 225 6 2640
spec 23290 395 23291
mp 17211 23292 2640
mp 23270 23293 2640
mp 23274 2640 23294
+ 400 6
= 23296 183
spec 23277 1 2640
+ 658 183
= 23299 1
s 401
s 18017
= 23302 208
refl 23301
law 23304
subst 23303 401 17 2640 23305
addS 400 5
law 23307
subst 23300 23301 183 23306 23308
mp 23297 23298 23309
intro 23310
mp 23279 23295 23311
intro 23312
mp 23282 23283 23313
intro 23314
mp 23268 2640 23315
intro 23316
+ 661 0
= 23318 395
imp 23319 89
all 23320
imp 23321 89
imp 23322 89
imp 8353 23323
imp 23324 89
spec 23266 0 2640
spec 332 127 2640
mp 8353 2640 23327
* 395 208
+ 23329 0
= 23330 183
spec 23320 208 2640
+ 18435 0
= 23333 1
+ 400 395
= 18280 1
+ 64 1
+ 64 183
= 23337 23338
= 1 651
= 1 183
refl 6
law 23342
subst 23341 6 395 2640 23343
refl 395
law 23345
subst 23340 395 6 23344 23346
+ 58 6
refl 23348
law 23349
subst 23339 6 395 23347 23350
subst 23336 23296 183 23309 23351
mulS 395 1
law 23353
add0 23329
law 23355
subst 23334 23329 23335 23354 23356
subst 23334 23335 183 23352 23357
mp 23331 23332 23358
intro 23359
mp 23322 23328 23360
intro 23361
mp 23325 23326 23362
intro 23363
mp 23268 2640 23364
intro 23365
mp 23270 23317 23366
intro 23367
dne 23368
mp 23268 2640 23369
intro 23370
gen 23371
mp 404 23257 23372
intro 23373
dne 23374
intro 23375
mp 407 2640 18171
intro 23377
dne 23378
mp 399 23376 23379
mp 23251 2640 23380
intro 23381
gen 23382
mp 410 2640 23383
intro 23384
dne 23385
intro 23386
gen 23387
mp 23200 23240 23388
gen 23389
mp 413 23188 23390
intro 23391
= 8 395
imp 23393 89
all 23394
imp 23395 89
imp 23396 380
imp 341 23397
all 23398
imp 23399 384
imp 23400 89
imp 23401 89
imp 341 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
imp 392 23407
all 23408
imp 1844 380
imp 341 23410
all 23411
imp 23412 215
imp 23413 89
imp 23414 89
imp 341 23415
imp 23416 89
imp 23417 89
all 23418
imp 23419 89
ind 392
= 59 183
imp 23422 89
all 23423
imp 23424 89
imp 1844 23425
imp 341 23426
all 23427
imp 117 89
imp 23428 23429
imp 23430 89
imp 23431 89
imp 332 23432
imp 23433 89
spec 23418 208 2640
= 328 0
imp 23436 89
all 23437
imp 23438 89
spec 196 0 2640
spec 5098 1 5099
spec 5097 0 23441
mp 341 23442 2640
mp 1844 23443 2640
mp 23439 23440 23444
intro 23445
dne 23446
intro 23447
intro 23448
gen 23449
mp 23428 2640 23450
mp 117 23451 17810
intro 23452
mp 23431 23221 23453
intro 23454
mp 23434 23435 23455
intro 23456
mp 23420 23421 23457
= 8 651
imp 23459 89
all 23460
imp 23461 89
imp 23462 380
imp 341 23463
all 23464
imp 725 89
imp 23465 23466
imp 23467 89
imp 23468 89
imp 341 23469
imp 23470 89
imp 23471 89
all 23472
imp 23473 89
* 5 183
= 328 23475
imp 23476 89
all 23477
imp 23478 89
* 17 395
= 59 23480
imp 23481 89
all 23482
imp 23483 89
imp 23396 23484
imp 341 23485
all 23486
= 128 23475
imp 23488 89
all 23489
imp 23490 89
imp 23491 89
imp 23487 23492
imp 23493 89
imp 23494 89
imp 23479 23495
imp 23496 89
spec 23472 22771 2640
spec 348 1 2640
spec 347 6 23499
mp 341 23500 2640
spec 332 5 2640
mp 8703 23501 23502
mp 23479 2640 23503
imp 23341 89
spec 6790 183 6792
imp 460 509
imp 341 23507
spec 23508 1 2640
mp 341 23509 2640
spec 363 17 7475
spec 224 183 20892
mp 23396 23512 2640
mp 23505 23513 2640
mp 399 23511 23514
mp 376 23510 23515
mp 380 23506 23516
mp 23484 2640 23517
intro 23518
= 64 23475
spec 23482 5 2640
= 1464 23480
subst 1783 1 183 2640 6189
* 1 395
= 400 23524
spec 66 183 2640
spec 23525 5 23526
subst 23522 183 1 23523 23527
mp 23520 23521 23528
intro 23529
mp 23484 2640 23530
intro 23531
mp 23505 23519 23532
intro 23533
dne 23534
intro 23535
intro 23536
gen 23537
mp 23487 2640 23538
= 8 23475
imp 23540 89
all 23541
imp 23542 89
spec 11371 1 11372
spec 18659 22771 23544
mp 136 23545 2640
spec 371 1 2640
spec 370 6 23547
mp 8703 23548 23502
mp 23543 23546 23549
mp 23491 23539 23550
intro 23551
mp 23494 23504 23552
intro 23553
mp 23497 23498 23554
intro 23555
intro 23556
mp 136 2640 2640
intro 23558
intro 23559
mp 385 2640 23560
intro 23561
dne 23562
mp 136 23557 23563
intro 23564
mp 383 2640 2640
intro 23566
intro 23567
mp 385 2640 23568
intro 23569
dne 23570
mp 383 23565 23571
intro 23572
mp 386 2640 2640
intro 23574
intro 23575
mp 388 2640 23576
intro 23577
dne 23578
mp 386 23573 23579
intro 23580
mp 388 2640 17177
intro 23582
dne 23583
mp 341 23581 23584
intro 23585
mp 389 23586 2640
mp 23474 2640 23587
intro 23588
gen 23589
mp 391 2640 23590
intro 23591
dne 23592
intro 23593
gen 23594
mp 23409 23458 23595
gen 23596
mp 394 23392 23597
intro 23598
+ 6805 1
= 23600 69
imp 23601 89
all 23602
imp 23603 89
= 25 6805
imp 23605 89
all 23606
imp 23607 89
= 128 19934
imp 23609 89
all 23610
imp 23611 89
+ 19934 1
= 23613 5
imp 23614 89
all 23615
imp 23616 89
imp 23617 136
imp 23612 23618
spec 18660 6003 18661
spec 23619 59 23620
= 5 6003
imp 2097 136
spec 125 5 2640
spec 23623 6003 23624
= 1 6805
refl 6003
law 23627
subst 23626 6003 5 13976 23628
mp 23622 23625 23629
mp 23608 23621 23630
= 23613 163
imp 23632 89
all 23633
imp 23634 89
imp 341 23635
imp 7367 23636
= 162 1988
imp 23638 89
all 23639
imp 23640 89
imp 123 23641
imp 18700 23642
all 23643
= 7944 163
imp 23645 89
all 23646
imp 23647 89
imp 123 23648
imp 8401 23649
all 23650
all 23651
spec 172 5 2640
spec 23652 5 23653
spec 23644 51 23654
spec 23637 1 23655
mp 7363 23656 7389
mp 341 23657 2640
mp 23604 23631 23658
intro 23659
gen 23660
gen 23661
mp 372 23599 23662
intro 23663
+ 5825 1
= 23665 5821
imp 23666 89
all 23667
imp 23668 89
= 5962 18
imp 23670 89
all 23671
imp 23672 89
imp 23673 1414
all 23674
spec 181 5 2640
spec 23675 1 23676
spec 179 51 23677
= 184 5821
imp 23679 89
all 23680
imp 23681 89
= 23665 183
imp 23683 89
all 23684
imp 23685 89
+ 5750 1
= 23687 395
imp 23688 89
all 23689
imp 23690 89
= 23687 5
imp 23692 89
all 23693
imp 23694 89
imp 7486 23695
imp 23691 23696
+ 5752 1
= 23698 17
imp 23699 89
all 23700
imp 23701 89
= 23698 5
imp 23703 89
all 23704
imp 23705 89
imp 123 23706
imp 23702 23707
all 23708
spec 140 5821 2640
spec 23709 6 23710
spec 23697 16079 23711
= 5821 6
imp 5827 23695
spec 125 5821 2640
spec 23714 6 23715
subst 23341 6 5797 5843 23343
subst 5827 5797 6 23717 5824
mp 23713 23716 23718
mp 23686 23712 23719
= 7 5821
imp 23721 89
all 23722
imp 23723 89
imp 201 7486
imp 8413 23725
spec 10862 208 10863
spec 23726 16079 23727
mp 188 23728 2640
= 208 16079
imp 21596 201
spec 125 208 2640
spec 23731 16079 23732
subst 21599 16079 328 21598 21612
subst 21596 328 16079 23734 21614
mp 23730 23733 23735
mp 23724 23729 23736
mp 23682 23720 23737
mp 23669 23678 23738
intro 23739
gen 23740
gen 23741
mp 365 23664 23742
intro 23743
= 1513 445
imp 23745 89
all 23746
imp 23747 89
* 127 64
= 23749 69
spec 23746 64 2640
* 142 4070
= 23752 1
* 350 5
* 1988 17
= 23755 1464
refl 23754
law 23757
subst 23756 350 17 2640 23758
= 1 23755
spec 7283 5 7288
subst 23760 23754 23749 23761 23758
subst 23753 23754 69 23759 23762
mp 23750 23751 23763
intro 23764
mp 23748 2640 23765
intro 23766
gen 23767
mp 353 2640 23768
intro 23769
dne 23770
intro 23771
gen 23772
gen 23773
gen 23774
mp 362 23744 23775
intro 23776
+ 15970 1
= 23778 69
imp 23779 89
all 23780
imp 23781 89
= 328 15970
imp 23783 89
all 23784
imp 23785 89
= 23778 5
imp 23787 89
all 23788
imp 23789 89
imp 23790 341
imp 23786 23791
spec 5098 15970 5099
spec 23792 59 23793
= 51 15970
imp 11251 341
spec 125 51 2640
spec 23796 15970 23797
= 1 15970
refl 15970
law 23800
subst 23799 15970 51 16052 23801
mp 23795 23798 23802
mp 23786 23794 23803
= 23778 163
imp 23805 89
all 23806
imp 23807 89
imp 341 23808
imp 586 23809
= 18711 1988
imp 23811 89
all 23812
imp 23813 89
imp 123 23814
imp 456 23815
all 23816
spec 18726 5 18727
spec 23817 51 23818
spec 23810 1 23819
mp 337 23820 2640
mp 341 23821 2640
mp 23782 23804 23822
intro 23823
intro 23824
gen 23825
gen 23826
mp 349 23777 23827
intro 23828
gen 8709
mp 333 23829 23830
intro 23831
= 51 304
imp 23833 89
all 23834
imp 23835 89
imp 23836 89
imp 302 23837
imp 23838 89
imp 15941 23839
imp 277 23840
all 23841
all 23842
imp 23843 15960
imp 23844 89
imp 23845 89
imp 15934 23846
imp 23847 89
imp 23848 89
all 23849
imp 23850 89
spec 325 51 2640
= 295 16003
imp 23853 89
all 23854
imp 23855 89
+ 16008 293
= 51 23857
imp 23858 89
all 23859
imp 23860 89
imp 23861 89
imp 23856 23862
imp 23863 89
imp 15999 23864
imp 277 23865
all 23866
all 23867
imp 23868 16021
imp 23869 89
imp 23870 89
imp 15984 23871
imp 23872 89
spec 23849 51 2640
mp 23868 2640 16125
mp 15984 23875 16097
intro 23876
mp 23870 16098 23877
intro 23878
mp 23873 23874 23879
intro 23880
mp 23851 23852 23881
intro 23882
mp 327 23832 23883
intro 23884
mp 201 2640 18516
intro 23886
dne 23887
intro 23888
gen 23889
gen 23890
mp 256 23885 23891
intro 23892
imp 1783 89
spec 224 5 20892
mp 219 23895 10296
spec 23623 1 23624
subst 1783 1 5 2640 6189
mp 119 23897 23898
mp 123 2640 23899
intro 23900
mp 23894 23896 23901
intro 23902
gen 23903
gen 23904
mp 252 23893 23905
intro 23906
imp 132 89
= 236 235
= 235 13407
imp 23910 7542
imp 4313 23911
= 13407 236
imp 23913 1695
imp 1414 23914
all 23915
spec 241 5 2640
spec 23916 17 23917
spec 23912 1 23918
imp 23466 460
spec 221 17 2640
spec 23920 5 23921
mp 23908 23922 2640
mp 472 23919 23923
* 127 6
= 1 23925
refl 235
law 23927
subst 23926 235 236 2640 23928
mp 23909 23924 23929
subst 1719 5 17 23930 5852
mp 37 2640 23931
intro 23932
= 13407 235
imp 23934 6328
imp 147 23935
* 142 208
= 23937 236
imp 23938 8161
imp 10076 23939
all 23940
spec 241 17 2640
spec 23941 5 23942
spec 23936 1 23943
mp 132 23944 2640
mp 237 23945 2640
mp 37 2640 23946
intro 23947
mp 23908 23933 23948
intro 23949
dne 23950
intro 23951
gen 23952
gen 23953
gen 23954
mp 245 23907 23955
intro 23956
= 22771 0
= 142 143
= 1 19324
refl 7889
law 23961
subst 23960 7889 127 7891 23962
subst 23959 0 1 8681 23963
subst 3147 128 17 2640 23964
intro 23965
= 23337 0
= 19771 0
imp 23968 206
spec 233 64 2640
spec 23969 1 23970
+ 4070 5
= 23972 1
= 1 23475
mulS 1 5
law 23975
refl 22771
law 23977
subst 23974 22771 23337 23976 23978
subst 23973 22771 0 2640 23979
mp 23967 23971 23980
mp 206 23966 23981
intro 23982
+ 23925 22771
+ 23925 0
= 23984 23985
+ 1 23475
= 23987 16061
= 23475 0
imp 23988 23989
+ 1 23480
= 23991 13
= 23480 5
imp 23992 23993
all 23994
spec 46 22771 2640
spec 23995 0 23996
spec 23990 23925 23997
* 142 183
+ 23999 23475
= 24000 1
* 128 6
* 5904 183
= 24003 1
* 17 6
* 127 183
= 24006 1
+ 23999 0
= 1 24008
add0 23925
law 24010
refl 23985
law 24012
subst 24009 23985 23925 24011 24013
= 1 23999
refl 23925
law 24016
subst 24015 23925 24005 2640 24017
subst 24007 23925 23985 24014 24018
* 1 183
= 24003 24020
refl 24002
law 24022
subst 24021 128 17 2640 24023
subst 24004 24005 23985 24019 24024
+ 5882 127
+ 64 24026
+ 1 24027
= 1 24003
* 9587 5797
+ 5 142
* 24031 5799
= 24032 1
+ 1 64
+ 24034 24026
+ 21833 1
+ 5 19771
= 24036 24037
spec 22 64 19113
spec 24038 24026 24039
* 1 5797
* 127 5797
+ 24041 24042
* 5 5799
* 142 5799
+ 24044 24045
= 24046 1
+ 24034 24042
+ 21833 24045
= 24049 24036
= 24045 1
+ 127 5882
spec 5755 5882 5756
+ 19934 163
+ 6837 161
= 24055 1
+ 127 163
+ 142 161
= 24058 143
refl 24057
law 24060
subst 24059 163 5882 13439 24061
= 24055 22118
spec 53 127 2640
refl 24054
law 24065
subst 24063 19934 127 24064 24066
subst 24056 24057 24052 24062 24067
* 142 328
+ 6837 1513
= 24069 24070
spec 21903 51 21904
spec 24071 5 24072
subst 24051 24054 24052 24068 24073
subst 24051 24052 24026 24053 24074
refl 24048
law 24076
subst 24050 24042 24026 24075 24077
+ 1 24045
= 24046 24079
= 24044 1
+ 52 64
+ 6003 4070
+ 1 4070
= 24083 24084
refl 24082
law 24086
subst 24085 52 1 6021 24087
spec 6028 5 6029
subst 24081 24082 24034 24088 24089
refl 24043
law 24091
subst 24080 24041 24034 24090 24092
subst 24047 24048 24035 24078 24093
* 24031 1
+ 59 1513
= 24095 24096
spec 79 127 19234
spec 24097 5797 24098
subst 24033 24043 24035 24094 24099
subst 24033 24035 24028 24040 24100
* 9587 6
* 24031 183
= 24103 24095
refl 24102
law 24105
subst 24104 6 5797 5843 24106
spec 5755 1 5756
subst 24021 128 9587 24108 24023
subst 24004 24102 24030 24107 24109
subst 24004 24030 24028 24101 24110
subst 24029 24002 24028 24111 24023
+ 24026 24034
+ 2205 142
+ 24114 21833
= 24115 1
+ 64 127
+ 1 24117
+ 5882 24118
+ 4070 142
+ 5 24120
+ 2205 24121
= 24122 1
+ 5882 24117
+ 1 24124
+ 2205 24120
+ 5 24126
= 24127 8
+ 2205 19771
+ 4070 21044
= 24129 24130
spec 22010 64 22011
spec 24131 127 24132
refl 24125
law 24134
subst 24128 24124 24027 24133 24135
spec 22010 1 22011
spec 21046 24117 24137
subst 24123 24125 24028 24136 24138
+ 127 24034
+ 5882 24140
+ 142 21833
+ 2205 24142
= 24143 21044
= 24142 1
+ 127 64
+ 1 24146
+ 142 4070
+ 5 24148
= 24149 8
spec 5755 64 5756
refl 24147
law 24152
subst 24150 24146 24117 24151 24153
spec 5945 64 19548
subst 24145 24147 24118 24154 24155
refl 24141
law 24157
subst 24144 24140 24118 24156 24158
+ 24114 1
+ 2205 143
= 24160 24161
+ 973 5
+ 24163 1
= 24164 22006
all 24165
spec 23 5882 2640
spec 24166 127 24167
spec 24162 24034 24168
subst 24116 24141 24119 24159 24169
subst 24116 24119 24028 24139 24170
+ 24026 22771
+ 24114 23475
= 24173 24160
= 23475 1
= 23475 59
subst 24176 6 5797 5843 23978
subst 24175 24041 24034 24090 24177
refl 24172
law 24179
subst 24174 22771 24034 24178 24180
= 24000 23987
= 23999 1
= 23999 1513
subst 24184 6 5797 5843 24017
subst 24183 24042 24026 24075 24185
refl 23984
law 24187
subst 24182 23925 24026 24186 24188
subst 24001 24172 24113 24181 24189
subst 24001 24113 24028 24171 24190
subst 24001 24028 24002 24112 24191
subst 24001 24002 23985 24025 24192
mp 23986 23998 24193
mp 23958 23983 24194
mp 6328 2640 24195
intro 24196
gen 24197
mp 131 2640 24198
intro 24199
dne 24200
intro 24201
intro 24202
gen 24203
gen 24204
gen 24205
mp 242 23957 24206
intro 24207
+ 5 208
= 24209 0
= 208 0
imp 24210 24211
imp 232 24212
all 24213
= 16061 0
imp 24215 1553
ind 232
mp 24216 24217 8675
= 9 0
nz 8
law 24220
s 18
= 24222 1
+ 17 6
= 1 24224
addS 5 1
law 24226
refl 24209
law 24228
subst 24225 24209 9 24227 24229
subst 24223 24209 0 2640 24230
mp 24219 24221 24231
intro 24232
dne 24233
intro 24234
intro 24235
gen 24236
mp 24214 24218 24237
gen 24238
mp 234 24208 24239
intro 24240
spec 10862 1 10863
spec 7488 5 24242
spec 15591 1 15592
mp 123 24244 2640
mp 202 24245 2640
mp 201 24243 24246
mp 219 24247 2640
mp 16102 16103 24248
intro 24249
dne 24250
intro 24251
intro 24252
gen 24253
gen 24254
mp 230 24241 24255
intro 24256
mp 207 23086 2640
spec 2674 1 2640
+ 651 5
= 24260 1
= 1 148
refl 150
law 24263
subst 24262 150 17 2640 24264
subst 1871 17 150 24265 6338
= 24260 143
+ 51 9587
+ 127 208
+ 142 6
= 1 24270
= 24270 1
+ 142 5797
= 24273 1
+ 51 5904
= 24275 328
refl 5941
law 24277
subst 24276 128 9587 24108 24278
spec 5810 1 5816
subst 24274 5941 24268 24279 24280
= 24270 143
refl 24269
law 24283
subst 24282 208 328 21614 24284
subst 24272 5940 24268 24281 24285
subst 24271 24269 24268 24286 24284
+ 5738 1
+ 5938 5
= 24289 1
+ 5938 1
= 24291 5809
spec 21059 127 21060
spec 24292 1 24293
subst 24290 5941 24268 24279 24294
= 24260 13
refl 755
law 24297
subst 24296 395 5738 20093 24298
subst 24261 24288 24268 24295 24299
subst 24261 24268 24269 24287 24300
subst 24267 208 5 10540 24301
subst 24261 150 17 24266 24302
mp 2594 24259 24303
intro 24304
mp 2676 2640 24305
intro 24306
gen 24307
mp 211 24258 24308
intro 24309
dne 24310
mp 2597 2640 24311
intro 24312
= 127 128
subst 24314 0 1 8681 13998
subst 8139 25 5 2640 24315
mp 37 2640 24316
intro 24317
dne 24318
mp 2597 2640 24319
intro 24320
mp 207 24313 24321
intro 24322
dne 24323
mp 2597 2640 24324
intro 24325
gen 24326
mp 122 2640 24327
intro 24328
dne 24329
intro 24330
intro 24331
gen 24332
gen 24333
mp 226 24257 24334
intro 24335
= 8 183
imp 24337 89
all 24338
imp 24339 89
imp 253 24340
all 24341
imp 221 24342
all 24343
imp 112 89
imp 24345 1844
all 24346
ind 221
mp 112 2640 8613
intro 24349
dne 24350
intro 24351
gen 24352
mp 24347 24348 24353
spec 190 1 2640
spec 189 17 24355
spec 23920 1 2640
imp 725 8381
spec 190 17 2640
spec 24358 1 24359
mp 136 24360 2640
subst 8357 208 5 10540 24361
mp 2597 2640 24362
intro 24363
mp 384 24357 24364
mp 376 24356 24365
subst 23462 208 5 10540 24366
mp 7398 2640 24367
intro 24368
gen 24369
mp 211 24258 24370
intro 24371
dne 24372
mp 24340 2640 24373
intro 24374
spec 112 6 2640
subst 23396 0 1 8681 24376
mp 24340 2640 24377
intro 24378
mp 207 24375 24379
intro 24380
dne 24381
intro 24382
gen 24383
intro 24384
gen 24385
mp 24344 24354 24386
mp 222 24336 24387
intro 24388
imp 24211 89
= 6 208
imp 24391 89
all 24392
imp 24393 89
imp 24390 24394
imp 213 24395
all 24396
= 0 208
imp 24398 89
all 24399
imp 24400 89
imp 1566 24401
ind 213
dne 12424
intro 24404
mp 24402 24403 24405
= 208 208
spec 24392 1 2640
refl 208
law 24409
mp 24407 24408 24410
intro 24411
intro 24412
intro 24413
gen 24414
mp 24397 24406 24415
mp 214 24389 24416
intro 24417
mp 201 24243 2640
spec 125 1 2640
spec 124 5 24420
subst 1719 5 1 2640 5852
mp 1783 24421 24422
mp 219 24419 24423
mp 16102 16103 24424
intro 24425
intro 24426
gen 24427
gen 24428
mp 205 24418 24429
intro 24430
nz 1
law 24432
= 24209 5828
+ 1 6
= 24435 16061
= 6 0
imp 24436 24437
+ 1 183
= 24439 13
= 183 5
imp 24440 24441
all 24442
spec 46 208 2640
spec 24443 0 24444
spec 24438 5 24445
= 24224 1
= 1 5555
refl 5828
law 24449
subst 24448 5828 5 5833 24450
subst 21573 5 5828 24451 2640
+ 17 5797
= 24453 1
spec 5742 1 5748
subst 24454 20545 21570 21580 24455
= 24224 25
subst 24457 208 328 21614 24229
subst 24447 20544 21570 24456 24458
subst 24447 21570 7 21591 24459
subst 24447 7 5828 24452 24460
mp 24434 24446 24461
mp 24211 24433 24462
mp 89 2640 24463
intro 24464
gen 24465
mp 194 2640 24466
intro 24467
dne 24468
intro 24469
gen 24470
mp 197 24431 24471
intro 24472
spec 8411 1 2640
+ 395 5
= 24475 208
= 1 150
refl 25
law 24478
subst 24477 25 5 2640 24479
subst 1719 5 25 24480 5852
= 24475 1
+ 51 42
s 25
= 1 5727
= 5727 1
+ 42 51
= 5734 1
+ 1 5799
spec 20546 17 20548
+ 1 5825
= 5751 8
refl 24491
law 24493
subst 24492 5825 5799 14211 24494
+ 5730 1
= 24496 5744
spec 22 17 19113
spec 24497 51 24498
subst 24488 24491 24489 24495 24499
subst 24488 24489 24483 24490 24500
s 42
= 1 5734
+ 42 0
s 24504
= 5774 208
add0 42
law 24507
refl 24505
law 24509
subst 24506 24504 42 24508 24510
addS 42 0
law 24512
subst 24488 24505 24502 24511 24513
refl 24487
law 24515
subst 24503 24487 24502 24514 24516
= 5727 208
refl 24484
law 24519
subst 24518 25 42 9590 24520
subst 24486 24502 24487 24517 24521
subst 24486 24487 24483 24501 24522
subst 24485 24484 24483 24523 24520
+ 5738 5
= 24525 1
= 5802 328
refl 5741
law 24528
subst 24527 25 42 9590 24529
= 24288 5941
spec 21059 17 21060
spec 24531 1 24532
subst 24526 5741 24483 24530 24533
= 24475 13
refl 184
law 24536
subst 24535 183 5799 14225 24537
subst 24482 21581 24483 24534 24538
subst 24482 24483 24484 24524 24539
subst 24476 25 5 24481 24540
mp 185 24474 24541
intro 24542
mp 8413 2640 24543
intro 24544
gen 24545
mp 122 2640 24546
intro 24547
dne 24548
intro 24549
gen 24550
gen 24551
mp 191 24473 24552
intro 24553
spec 145 1 2640
+ 128 5
= 24556 18
= 5962 128
= 5904 127
imp 24558 24559
= 16736 8
= 16735 5
imp 24561 24562
all 24563
spec 40 128 2640
spec 24564 17 24565
spec 24560 5 24566
+ 5904 17
= 24568 1
+ 1 5730
+ 148 5
= 1 24571
= 24571 1
+ 5735 5
= 24574 1
+ 5 9587
spec 32 127 19405
+ 17 5904
= 24578 25
refl 5744
law 24580
subst 24579 128 9587 24108 24581
spec 5763 1 5767
subst 24575 5744 24576 24582 24583
subst 24575 24576 24570 24577 24584
= 24571 13
refl 174
law 24587
subst 24586 150 5730 5790 24588
subst 24573 24496 24570 24585 24589
subst 24572 174 24570 24590 24588
+ 9587 5
+ 24031 17
= 24593 1
+ 1 150
+ 5 148
= 24596 8
refl 24595
law 24598
subst 24597 150 5730 5790 24599
+ 24031 1
= 24601 5944
spec 22 127 19113
spec 24602 5 24603
subst 24594 24595 24570 24600 24604
= 24568 42
refl 24556
law 24607
subst 24606 128 9587 24108 24608
subst 24569 24592 24570 24605 24609
subst 24569 24570 174 24591 24610
subst 24569 174 18 2640 24611
mp 24557 24567 24612
mp 129 24555 24613
intro 24614
mp 147 2640 24615
intro 24616
gen 24617
mp 177 2640 24618
intro 24619
dne 24620
intro 24621
gen 24622
gen 24623
gen 24624
mp 182 24554 24625
intro 24626
+ 1223 1
= 24628 161
imp 24629 89
all 24630
imp 24631 89
+ 14067 1
= 24633 1223
imp 24634 89
all 24635
imp 24636 89
+ 5882 1513
+ 1223 24638
= 24639 161
spec 24635 24638 2640
+ 2205 64
+ 14067 24642
= 24643 1143
= 1 18968
refl 568
law 24646
subst 24645 568 142 2640 24647
subst 2632 142 568 24648 4950
* 18968 5
+ 2205 24650
+ 14067 24651
* 18968 1
= 24652 24653
= 1 5904
refl 128
law 24656
subst 24655 128 17 2640 24657
subst 1871 17 128 24658 6338
= 24652 1
+ 5882 973
+ 4100 24661
+ 64 24662
* 568 128
* 18968 5904
= 1 24665
= 24665 1
+ 5 461
* 24668 9587
+ 17 605
* 24670 24031
= 24671 1
+ 64 5882
+ 4100 973
+ 24673 24674
+ 4070 2205
+ 1022 6967
+ 24676 24677
= 24678 1
+ 5882 24674
+ 64 24680
+ 2205 24677
+ 4070 24682
= 24683 19771
+ 2205 19045
+ 1022 21044
= 24685 24686
spec 22010 4100 22011
spec 24687 973 24688
refl 24681
law 24690
subst 24684 24680 24662 24689 24691
+ 24676 1
= 24693 24130
spec 19881 5882 19882
spec 24694 24674 24695
subst 24679 24681 24663 24692 24696
* 5 9587
* 461 9587
+ 24698 24699
* 17 24031
* 605 24031
+ 24701 24702
= 24703 1
+ 24673 24699
+ 24676 24702
= 24706 24693
= 24702 1
+ 1368 1223
+ 4108 14067
= 24710 1
+ 4100 1223
+ 1022 14067
= 24713 19045
spec 4094 127 4095
refl 24712
law 24716
subst 24714 1223 973 24715 24717
+ 1 14067
= 24710 24719
refl 24709
law 24721
subst 24720 1368 4100 4111 24722
subst 24711 24712 24674 24718 24723
* 605 8
+ 4108 1639
= 24725 24726
spec 10347 1 10348
spec 24727 127 24728
subst 24708 24709 24674 24724 24729
refl 24705
law 24731
subst 24707 24699 24674 24730 24732
+ 1 24702
= 24703 24734
= 24701 1
+ 59 5882
+ 69 2205
= 24738 21855
refl 24737
law 24740
subst 24739 59 64 4081 24741
spec 19178 1 19179
spec 72 127 24743
subst 24736 24737 24673 24742 24744
refl 24700
law 24746
subst 24735 24698 24673 24745 24747
subst 24704 24705 24675 24733 24748
* 24670 1
+ 70 1639
= 24750 24751
* 150 1
+ 350 59
= 24753 24754
all 24755
spec 80 5 2640
spec 24756 461 24757
spec 24752 9587 24758
subst 24672 24700 24675 24749 24759
subst 24672 24675 24663 24697 24760
* 24668 128
* 24670 5904
= 24763 24750
refl 24762
law 24765
subst 24764 128 9587 24108 24766
* 1 5904
= 24665 24768
spec 9659 5 9660
refl 24664
law 24771
subst 24769 568 24668 24770 24772
subst 24667 24762 24669 24767 24773
subst 24667 24669 24663 24761 24774
subst 24666 24664 24663 24775 24772
+ 4100 5882
+ 64 24777
+ 973 24778
+ 1022 2205
+ 4070 24780
+ 6967 24781
= 24782 1
+ 973 24777
+ 64 24784
+ 6967 24780
+ 4070 24786
= 24787 19771
= 24786 1
+ 973 5882
+ 4100 24790
+ 6967 2205
+ 1022 24792
= 24793 19045
+ 6967 1
+ 1 6967
= 24795 24796
spec 15 973 2640
spec 24797 5882 24798
refl 24791
law 24800
subst 24794 24790 24661 24799 24801
+ 6967 19045
+ 1022 24795
= 24803 24804
+ 7064 8
+ 7064 1
+ 5 24807
= 24806 24808
all 24809
spec 34 973 2640
spec 24810 4100 24811
spec 24805 5882 24812
subst 24789 24791 24662 24802 24813
refl 24785
law 24815
subst 24788 24784 24662 24814 24816
+ 6967 19771
+ 4070 24795
= 24818 24819
spec 24810 64 24811
spec 24820 24777 24821
subst 24783 24785 24663 24817 24822
* 568 1
+ 5882 24824
+ 973 24825
+ 6967 24651
= 24827 24795
= 24651 1
+ 64 4100
+ 5882 24830
+ 4070 1022
+ 2205 24832
= 24833 1
+ 5882 4100
+ 64 24835
+ 2205 1022
+ 4070 24837
= 24838 19771
spec 21856 4100 21857
refl 24836
law 24841
subst 24839 24835 24777 24840 24842
spec 24131 4100 24132
subst 24834 24836 24778 24843 24844
= 24651 21044
= 24650 1
* 24668 1
* 24670 5
= 24849 1
+ 59 1368
+ 69 4108
= 24852 1
+ 64 1368
+ 4070 4108
= 24855 19771
refl 24854
law 24857
subst 24856 1368 4100 4111 24858
= 24852 10316
refl 24851
law 24861
subst 24860 59 64 4081 24862
subst 24853 24854 24830 24859 24863
spec 24752 1 24758
subst 24850 24851 24830 24864 24865
= 24650 64
refl 24824
law 24868
subst 24867 568 24668 24770 24869
subst 24847 24848 24830 24866 24870
refl 24825
law 24872
subst 24846 24824 24830 24871 24873
subst 24829 24831 24778 24845 24874
refl 24826
law 24876
subst 24828 24825 24778 24875 24877
+ 1 24651
= 24652 24879
+ 1223 24825
refl 24881
law 24882
subst 24880 1223 973 24715 24883
subst 24660 24826 24779 24878 24884
subst 24660 24779 24663 24823 24885
subst 24660 24663 24664 24776 24886
subst 24654 128 17 24659 24887
subst 24644 568 142 24649 24888
mp 24640 24641 24889
intro 24890
mp 24637 2640 24891
intro 24892
gen 24893
mp 131 2640 24894
intro 24895
dne 24896
mp 24632 2640 24897
intro 24898
gen 24899
mp 146 2640 24900
intro 24901
dne 24902
intro 24903
intro 24904
gen 24905
gen 24906
gen 24907
gen 24908
mp 173 24627 24909
intro 24910
+ 2496 1
= 24912 148
imp 24913 89
all 24914
imp 24915 89
+ 1226 1
= 24917 2496
imp 24918 89
all 24919
imp 24920 89
+ 2496 8
= 24922 148
spec 24919 8 2640
+ 1226 18
= 24925 9587
+ 18968 1
= 24925 24927
= 24925 1
+ 5 5865
+ 1 24930
+ 568 128
+ 18968 5904
= 1 24933
= 24933 1
+ 24668 9587
+ 24670 24031
= 24937 1
+ 1 5865
+ 5 24939
spec 32 5865 19405
+ 461 9587
+ 5 24942
+ 605 24031
+ 17 24944
= 24945 25
= 24944 1
+ 1 2496
+ 5 1226
= 24949 8
spec 9659 127 9660
refl 24948
law 24952
subst 24950 2496 5865 24951 24953
+ 612 8
+ 5 3306
= 24955 24956
all 24957
spec 34 461 2640
spec 24958 1 24959
spec 9544 127 24960
subst 24947 24948 24939 24954 24961
refl 24943
law 24963
subst 24946 24942 24939 24962 24964
+ 24670 1
+ 17 1588
= 24966 24967
spec 5765 461 5766
spec 24968 9587 24969
subst 24938 24943 24940 24965 24970
subst 24938 24940 24931 24941 24971
+ 24668 128
+ 24670 5904
= 24974 24966
refl 24973
law 24976
subst 24975 128 9587 24108 24977
+ 1 5904
= 24933 24979
refl 24932
law 24981
subst 24980 568 24668 24770 24982
subst 24935 24973 24936 24978 24983
subst 24935 24936 24931 24972 24984
subst 24934 24932 24931 24985 24982
+ 5865 13
+ 142 605
+ 24988 9997
= 24989 1
+ 1 24668
+ 127 24991
+ 5 24670
+ 142 24993
= 24994 1
+ 127 24668
+ 1 24996
+ 142 24670
+ 5 24998
= 24999 8
+ 142 25
= 25001 5762
spec 5814 5 5815
spec 25002 461 25003
refl 24997
law 25005
subst 25000 24996 24930 25004 25006
spec 5945 24668 19548
subst 24995 24997 24931 25007 25008
+ 461 13
+ 127 25010
+ 605 9997
+ 142 25012
= 25013 143
= 25012 1
+ 1 568
+ 5 18968
= 25017 8
refl 25016
law 25019
subst 25018 568 24668 24770 25020
spec 9544 5 24960
subst 25015 25016 24991 25021 25022
refl 25011
law 25024
subst 25014 25010 24991 25023 25025
+ 24988 1
+ 142 1588
= 25027 25028
= 10068 5811
all 25030
spec 23 127 2640
spec 25031 461 25032
spec 25029 13 25033
subst 24990 25011 24992 25026 25034
subst 24990 24992 24931 25009 25035
+ 5865 8
+ 24988 18
= 25038 25027
refl 25037
law 25040
subst 25039 8 13 10019 25041
+ 1 18
= 24925 25043
refl 24922
law 25045
subst 25044 2496 5865 24951 25046
subst 24929 25037 24987 25042 25047
subst 24929 24987 24931 25036 25048
subst 24929 24931 24932 24986 25049
subst 24928 128 17 24659 25050
subst 24926 568 142 24649 25051
mp 24923 24924 25052
intro 25053
mp 24921 2640 25054
intro 25055
gen 25056
mp 131 2640 25057
intro 25058
dne 25059
mp 24916 2640 25060
intro 25061
gen 25062
mp 146 2640 25063
intro 25064
dne 25065
intro 25066
intro 25067
gen 25068
gen 25069
gen 25070
gen 25071
mp 160 24911 25072
intro 25073
= 5943 17
spec 8399 8 2640
+ 461 18
= 25077 1
= 25077 13
= 1 16735
subst 25080 5904 127 2640 16852
refl 127
law 25082
subst 7799 127 5904 25081 25083
+ 1 24031
+ 16735 5
= 1 25086
= 25086 1
+ 17013 5
= 25089 1
+ 5 4925
spec 32 142 19405
+ 17 568
= 25093 25
spec 5953 1 5954
refl 5944
law 25096
subst 25094 143 4925 25095 25097
+ 17013 1
+ 17 1429
= 25099 25100
spec 5765 142 5766
spec 25101 1 25102
subst 25090 5944 25091 25098 25103
subst 25090 25091 25085 25092 25104
= 25086 13
spec 5953 5 5954
refl 5962
law 25108
subst 25106 5904 24031 25107 25109
subst 25088 24601 25085 25105 25110
subst 25087 5962 25085 25111 25109
+ 142 13
+ 461 9997
= 25114 1
+ 5 16735
= 25116 8
refl 24979
law 25118
subst 25117 5904 24031 25107 25119
spec 9545 1 9546
spec 5813 5 25121
subst 25115 24979 25085 25120 25122
= 25077 1429
refl 5943
law 25125
subst 25124 8 13 10019 25126
subst 25078 25113 25085 25123 25127
subst 25078 25085 5962 25112 25128
subst 25079 5904 127 25084 25129
subst 25078 128 17 24659 25130
mp 25075 25076 25131
intro 25132
mp 8401 2640 25133
intro 25134
gen 25135
mp 131 2640 25136
intro 25137
dne 25138
mp 1414 2640 25139
intro 25140
gen 25141
mp 131 2640 25142
intro 25143
dne 25144
intro 25145
intro 25146
gen 25147
gen 25148
gen 25149
mp 141 25074 25150
intro 25151
= 5828 1
spec 121 0 2640
= 5555 1
subst 25155 5 1 2640 5833
mp 25153 25154 25156
intro 25157
intro 25158
gen 25159
gen 25160
mp 126 25152 25161
intro 25162
= 16079 208
spec 115 51 2640
= 1 6
subst 25166 208 328 21614 24410
subst 21600 328 208 25167 21598
mp 25164 25165 25168
intro 25169
gen 25170
mp 118 25163 25171
intro 25172
spec 110 1 2640
mp 3 25174 8088
intro 25175
gen 25176
mp 113 25173 25177
intro 25178
= 16061 1
spec 105 0 2640
mp 25180 25181 21604
intro 25182
gen 25183
mp 108 25179 25184
intro 25185
* 1 0
= 25187 0
spec 100 0 2640
mul0 1
law 25190
mp 25188 25189 25191
intro 25192
gen 25193
mp 103 25186 25194
intro 25195
spec 95 1 2640
mp 56 25197 5918
intro 25198
gen 25199
mp 98 25196 25200
intro 25201
spec 90 51 2640
mp 53 25203 6021
intro 25204
gen 25205
mp 93 25202 25206
intro 25207
* 69 208
* 17 236
= 25209 25210
imp 84 25211
all 25212
* 59 0
* 5 25187
= 25214 25215
ind 84
* 69 0
= 25218 1
= 7878 70
= 1 8661
refl 25187
law 25222
subst 25221 25187 0 25191 25223
refl 8661
law 25225
subst 25220 0 25187 25224 25226
= 1 7878
mul0 5
law 25229
subst 25228 8661 0 25230 25226
subst 7505 8661 25215 25227 25231
mul0 59
law 25233
subst 25219 0 25215 25232 25234
mp 25216 25217 25235
* 445 6
= 25237 1
+ 82 69
* 445 5
+ 25240 445
= 25241 1
+ 83 69
+ 22251 445
= 25244 1
+ 59 5
* 17 25246
+ 69 17
* 127 25248
= 25249 350
= 1 24005
mulS 5 1
law 25252
refl 236
law 25254
subst 25251 236 25246 25253 25255
refl 25247
law 25257
subst 25250 25246 236 25256 25258
= 1 25249
* 127 1857
+ 22251 350
= 25261 25262
spec 19946 59 19947
spec 25263 5 25264
subst 25260 25247 25243 25265 25258
subst 25245 25247 25210 25259 25266
= 25241 21386
refl 25239
law 25269
subst 25268 82 83 2640 25270
subst 25242 25243 25210 25267 25271
mulS 69 1
law 25273
subst 25238 25239 25210 25272 25274
intro 25275
gen 25276
mp 25213 25236 25277
gen 25278
gen 25279
mp 87 25208 25280
intro 25281
* 10029 5
= 25283 1
* 1 18
* 5 10029
= 25286 1
+ 1464 64
+ 5882 4070
= 25289 1
+ 70 64
+ 163 4070
= 25292 7838
spec 66 1 2640
spec 65 5 25294
refl 25291
law 25296
subst 25293 64 59 25295 25297
= 25289 24084
spec 65 17 25294
refl 25288
law 25301
subst 25299 1464 70 25300 25302
subst 25290 25291 77 25298 25303
spec 6012 5 6014
subst 25287 25288 77 25304 25305
* 10029 1
* 1 10029
= 25307 25308
spec 66 18 2640
spec 25309 1 25310
subst 25284 25285 77 25306 25311
gen 25312
gen 25313
gen 25314
mp 81 25282 25315
intro 25316
* 17 24209
+ 69 235
= 25318 25319
imp 72 25320
all 25321
* 5 16061
+ 59 8661
= 25323 25324
ind 72
* 17 5828
= 25327 1
= 69 1
+ 59 0
+ 69 0
= 25331 1857
refl 25330
law 25333
subst 25332 0 8661 25231 25334
= 1 25331
add0 59
law 25337
subst 25336 25330 59 25338 25334
subst 25329 25330 25324 25335 25339
= 25327 70
refl 25323
law 25342
subst 25341 16061 1 21604 25343
subst 25328 59 25324 25340 25344
mp 25325 25326 25345
* 127 24224
= 25347 1
* 17 9
* 127 24222
= 25350 1
+ 68 17
* 127 18
+ 25353 127
= 25354 1
+ 71 17
+ 445 163
+ 25357 127
= 25358 1
+ 70 17
+ 69 25360
+ 163 127
+ 445 25362
= 25363 2051
mulS 17 1
law 25365
subst 23926 235 25360 25366 23928
refl 25361
law 25368
subst 25364 25360 235 25367 25369
+ 25357 1
+ 445 7838
= 25371 25372
+ 8142 1
+ 2082 8
= 25374 25375
all 25376
spec 23 69 2640
spec 25377 70 25378
spec 25373 17 25379
subst 25359 25361 25319 25370 25380
= 25354 9587
refl 25352
law 25383
subst 25382 68 71 2640 25384
subst 25355 25356 25319 25381 25385
mulS 17 8
law 25387
subst 25351 25352 25319 25386 25388
= 25347 350
refl 25318
law 25391
subst 25390 24209 9 24227 25392
subst 25348 25349 25319 25389 25393
intro 25394
gen 25395
mp 25322 25346 25396
gen 25397
gen 25398
mp 75 25317 25399
intro 25400
= 236 23104
imp 65 25402
all 25403
= 25187 48
ind 65
= 8661 1
subst 11336 48 0 11335 11338
subst 25407 0 48 25408 25191
mp 25405 25406 25409
= 24005 1
= 25248 1
+ 64 5
= 1 16400
spec 62 1 2640
spec 61 5 25415
refl 23104
law 25417
subst 25414 23104 25413 25416 25418
= 25248 42
refl 25246
law 25421
subst 25420 59 64 2640 25422
subst 25412 25413 23104 25419 25423
subst 25411 25246 23104 25424 25253
intro 25425
gen 25426
mp 25404 25410 25427
gen 25428
mp 67 25401 25429
intro 25430
* 6 208
+ 236 208
= 25432 25433
imp 61 25434
all 25435
+ 25187 0
= 23222 25437
ind 61
= 23226 1
+ 8661 0
= 1 25441
add0 25187
law 25443
refl 25437
law 25445
subst 25442 25437 25187 25444 25446
subst 7505 25187 25437 25447 25224
subst 25440 0 25437 25448 23230
mp 25438 25439 25449
* 183 6
= 25451 1
+ 293 183
= 25453 1
+ 60 6
+ 69 5
+ 25456 183
= 25457 1
+ 60 5
s 25459
+ 25456 17
s 25461
= 25462 1
+ 25246 1
s 25464
+ 25248 5
s 25466
= 25467 1
+ 25246 208
+ 25248 6
= 25470 24435
refl 25469
law 25472
subst 25471 25246 236 25256 25473
= 1 25470
addS 25246 1
law 25476
subst 25475 25469 25465 25477 25473
subst 25468 25469 25433 25474 25478
= 25462 208
+ 25456 1
+ 1857 5
= 25481 25482
+ 538 1
+ 2051 5
= 25484 25485
all 25486
spec 29 59 2640
spec 25487 1 25488
spec 25483 5 25489
refl 25460
law 25491
subst 25480 25459 25464 25490 25492
subst 25463 25465 25433 25479 25493
addS 60 5
law 25495
subst 25458 25460 25433 25494 25496
= 25453 24439
subst 25498 58 60 2640 23350
subst 25454 25455 25433 25497 25499
mulS 6 1
law 25501
subst 25452 23348 25433 25500 25502
intro 25503
gen 25504
mp 25436 25450 25505
gen 25506
mp 63 25431 25507
intro 25508
* 51 208
= 25510 208
imp 56 25511
all 25512
* 51 0
= 25514 0
ind 56
mul0 51
law 25517
mp 25515 25516 25518
* 51 6
= 25520 1
+ 55 51
+ 259 51
= 25523 1
+ 55 0
s 25525
+ 259 0
s 25527
= 25528 1
s 55
= 260 208
refl 25530
law 25532
subst 25531 55 1 2640 25533
= 25528 208
add0 55
law 25536
refl 25526
law 25538
subst 25535 25525 55 25537 25539
subst 25529 25530 208 25534 25540
addS 55 0
law 25542
subst 25524 25526 208 25541 25543
mulS 51 1
law 25545
subst 25521 25522 208 25544 25546
intro 25547
gen 25548
mp 25513 25519 25549
mp 57 25509 25550
intro 25551
= 6003 1
+ 25187 1
+ 8661 5
= 25555 1
= 25555 13
refl 25554
law 25558
subst 25557 25187 0 25191 25559
subst 25556 2 1 8088 25560
mulS 1 0
law 25562
subst 25553 25554 1 25561 25563
gen 25564
mp 54 25552 25565
intro 25566
* 0 208
= 25568 0
imp 49 25569
all 25570
* 0 0
= 25572 0
ind 49
mul0 0
law 25575
mp 25573 25574 25576
* 0 6
= 25578 1
+ 48 0
+ 8091 0
= 25581 1
add0 48
law 25583
subst 25582 48 0 2640 25584
mulS 0 1
law 25586
subst 25579 25580 0 25585 25587
intro 25588
gen 25589
mp 25571 25577 25590
mp 50 25567 25591
intro 25592
= 128 25
imp 25594 6328
= 143 8
imp 25596 8161
all 25597
spec 40 17 2640
spec 25598 5 25599
spec 25595 1 25600
= 150 1
= 5730 1
spec 14 5 21597
subst 25603 13 8 25604 2640
subst 25602 42 8 25605 9590
mp 36 25601 25606
intro 25607
gen 25608
gen 25609
gen 25610
mp 47 25593 25611
intro 25612
+ 17 208
= 25614 24209
imp 25615 37
imp 38 25616
all 25617
= 5828 16061
imp 25619 119
ind 38
subst 25155 16061 1 21604 2640
subst 2097 5828 1 25622 24451
intro 25623
mp 25620 25621 25624
= 24484 9
inj 25 8
law 25627
= 5726 1
subst 25629 24209 9 24227 2640
= 1 5726
addS 17 1
law 25632
refl 25614
law 25634
subst 25631 25614 24484 25633 25635
subst 24486 25614 9 25630 25636
mp 25626 25628 25637
mp 36 2640 25638
intro 25639
intro 25640
gen 25641
mp 25618 25625 25642
gen 25643
gen 25644
mp 41 25613 25645
intro 25646
+ 127 18
= 25648 1
+ 10029 5
= 25650 1
+ 9997 1
+ 10122 1
= 25653 19798
spec 5765 17 5766
spec 25654 1 25655
= 25650 13
spec 9588 5 9589
refl 19
law 25659
subst 25657 18 9997 25658 25660
subst 25651 25652 31 25656 25661
= 1 25650
+ 10029 1
= 25664 19797
spec 5964 5 5965
spec 25665 1 25666
subst 25663 19 20 25667 25660
subst 25649 19 31 25662 25668
gen 25669
gen 25670
gen 25671
mp 35 25647 25672
intro 25673
+ 17 13
+ 150 17
= 1 25676
spec 5964 1 5965
spec 5764 5 25678
refl 26
law 25680
subst 25677 26 25675 25679 25681
= 25648 128
refl 20
law 25684
subst 25683 8 13 10019 25685
subst 25649 25675 26 25682 25686
subst 25651 20 26 25687 25667
gen 25688
gen 25689
gen 25690
mp 30 25674 25691
intro 25692
+ 18 208
+ 17 24209
= 25694 25695
imp 21 25696
all 25697
+ 8 0
+ 5 16061
= 25699 25700
ind 21
+ 18 0
= 25703 1
= 18 25
= 1 5828
refl 16061
law 25707
subst 25706 16061 1 21604 25708
refl 8
law 25710
subst 25705 1 16061 25709 25711
add0 8
law 25713
subst 25704 8 25700 25712 25714
mp 25701 25702 25715
+ 10029 6
= 25717 1
s 19
s 25650
= 25720 1
s 20
s 25648
= 25723 1
+ 17 9
+ 127 24222
= 25726 128
refl 25725
law 25728
subst 25727 9 24209 24230 25729
= 1 25726
addS 17 8
law 25732
subst 25731 25725 25722 25733 25729
subst 25724 25725 25695 25730 25734
= 25720 208
refl 25719
law 25737
subst 25736 19 20 2640 25738
subst 25721 25722 25695 25735 25739
addS 18 1
law 25741
subst 25718 25719 25695 25740 25742
intro 25743
gen 25744
mp 25698 25716 25745
gen 25746
gen 25747
mp 24 25693 25748
intro 25749
= 24209 21565
imp 14 25751
all 25752
= 16061 2
ind 14
= 1 10058
refl 2
law 25757
subst 25756 2 1 8088 25758
subst 25153 1 2 25759 21604
mp 25754 25755 25760
s 13
= 1 21568
spec 11 1 2640
spec 10 5 25764
subst 25763 21565 25762 25765 21616
= 24222 208
refl 9
law 25768
subst 25767 8 13 2640 25769
subst 24223 25762 21565 25766 25770
subst 24447 9 21565 25771 24227
intro 25772
gen 25773
mp 25753 25761 25774
gen 25775
mp 16 25750 25776
intro 25777
+ 6 208
s 24209
= 25779 25780
imp 10 25781
all 25782
+ 208 0
= 25784 21601
ind 10
+ 6 0
= 25787 1
subst 24391 1 16061 25709 24410
add0 208
law 25790
subst 25788 208 21601 25789 25791
mp 25785 25786 25792
+ 183 6
= 25794 1
s 7
s 21571
= 25797 1
s 9
s 24222
= 25800 208
refl 25799
law 25802
subst 25801 9 24209 24230 25803
= 25797 208
refl 25796
law 25806
subst 25805 7 9 2640 25807
subst 25798 25799 25780 25804 25808
addS 6 1
law 25810
subst 25795 25796 25780 25809 25811
intro 25812
gen 25813
mp 25783 25793 25814
gen 25815
mp 12 25778 25816
intro 25817
+ 0 208
= 25819 208
imp 3 25820
all 25821
+ 0 0
= 25823 0
ind 3
add0 0
law 25826
mp 25824 25825 25827
+ 0 6
= 25829 1
s 2
s 10058
= 25832 208
refl 25831
law 25834
subst 25833 2 1 2640 25835
addS 0 1
law 25837
subst 25830 25831 208 25836 25838
intro 25839
gen 25840
mp 25822 25828 25841
mp 4 25818 25842"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 8
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 8
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 8 result15
    (link Peanis.Theory.pa target part15.rest 8 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n2 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n2 + n5) = n1) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n3) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → (n4 = 0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n2 + n5) = n1) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n3))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n3 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → False) → (n4 = 0))) → (n4 = 0))))))))) :=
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
