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
v n3
* 2 3
s 4
v n0
+ 5 6
= 7 3
bot
imp 8 9
all 10
imp 11 9
v n1
= 13 0
imp 12 14
+ 3 6
= 16 4
imp 17 9
all 18
imp 19 9
v n6
+ 21 3
* 2 21
= 22 23
+ 2 6
* 1 13
s 26
= 25 27
imp 28 9
all 29
imp 30 9
v n2
* 6 27
+ 33 1
= 32 34
imp 35 9
all 36
imp 37 9
imp 38 9
imp 31 39
imp 40 9
s 32
+ 42 6
v n11
* 2 44
= 43 45
imp 46 9
all 47
imp 48 9
s 13
+ 50 6
* 42 3
s 52
= 51 53
imp 54 9
all 55
imp 56 9
v n4
* 6 53
+ 59 13
= 58 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 57 65
imp 66 9
* 42 13
s 68
+ 69 6
s 42
* 71 3
s 72
= 70 73
imp 74 9
all 75
imp 76 9
* 6 73
+ 78 68
= 58 79
imp 80 9
all 81
imp 82 9
imp 83 9
imp 77 84
imp 85 9
imp 67 86
imp 49 87
all 88
all 89
v n5
s 91
+ 92 6
v n9
* 2 94
s 95
* 96 13
s 97
= 93 98
imp 99 9
all 100
imp 101 9
* 6 98
+ 103 91
= 32 104
imp 105 9
all 106
imp 107 9
imp 108 9
imp 102 109
imp 110 9
imp 111 9
imp 90 112
imp 113 9
imp 114 9
imp 41 115
imp 116 9
imp 117 9
all 118
imp 119 9
imp 120 9
all 121
imp 122 9
= 43 44
imp 124 9
all 125
imp 126 9
imp 127 87
all 128
all 129
s 58
+ 131 6
s 94
* 133 13
s 134
= 132 135
imp 136 9
all 137
imp 138 9
* 6 135
+ 140 58
= 32 141
imp 142 9
all 143
imp 144 9
imp 145 9
imp 139 146
imp 147 9
imp 148 9
imp 130 149
imp 150 9
imp 151 9
imp 41 152
imp 153 9
imp 154 9
all 155
imp 156 9
imp 157 9
all 158
imp 159 9
v n8
= 43 161
imp 162 9
all 163
imp 164 9
imp 165 87
all 166
all 167
s 3
+ 169 6
s 21
* 171 13
s 172
= 170 173
imp 174 9
all 175
imp 176 9
* 6 173
+ 178 3
= 32 179
imp 180 9
all 181
imp 182 9
imp 183 9
imp 177 184
imp 185 9
imp 186 9
imp 168 187
imp 188 9
imp 189 9
imp 41 190
imp 191 9
imp 192 9
all 193
imp 194 9
imp 195 9
all 196
imp 197 9
* 13 6
* 199 91
= 200 32
imp 201 9
imp 198 202
imp 203 9
imp 204 9
imp 160 205
imp 206 9
imp 207 9
imp 123 208
imp 209 9
imp 210 9
imp 24 211
imp 212 9
imp 213 9
all 214
imp 215 9
imp 216 9
all 217
imp 218 9
imp 219 9
all 220
imp 221 9
imp 222 9
all 223
imp 224 9
imp 20 225
imp 226 9
imp 15 227
imp 228 9
= 25 58
imp 230 9
all 231
imp 232 9
= 199 91
imp 234 9
all 235
imp 236 9
= 6 1
imp 238 9
= 6 58
imp 239 240
imp 237 241
all 242
imp 243 9
imp 233 244
imp 245 9
+ 91 6
= 247 1
imp 248 9
all 249
imp 250 9
imp 251 14
= 32 0
imp 253 14
v n7
= 43 255
imp 256 9
all 257
imp 258 9
v n10
* 13 260
s 261
+ 262 6
= 263 73
imp 264 9
all 265
imp 266 9
+ 78 261
= 58 268
imp 269 9
all 270
imp 271 9
imp 272 9
imp 267 273
imp 274 9
imp 67 275
imp 259 276
all 277
all 278
* 92 13
s 280
= 170 281
imp 282 9
all 283
imp 284 9
* 6 281
+ 286 3
= 32 287
imp 288 9
all 289
imp 290 9
imp 291 9
imp 285 292
imp 293 9
imp 294 9
imp 279 295
imp 296 9
imp 297 9
imp 41 298
imp 299 9
imp 300 9
all 301
imp 302 9
imp 303 9
all 304
imp 305 9
* 6 13
= 307 3
imp 308 9
imp 306 309
imp 310 9
imp 311 9
all 312
imp 313 9
= 25 91
imp 315 9
all 316
imp 317 9
imp 253 9
* 91 6
= 320 13
imp 321 9
all 322
imp 323 9
imp 324 9
imp 319 325
imp 318 326
imp 327 9
imp 314 328
imp 329 9
imp 330 9
imp 254 331
imp 332 9
imp 333 9
imp 252 334
imp 335 9
imp 336 9
all 337
imp 338 9
imp 246 339
imp 246 9
= 6 0
imp 341 342
imp 343 9
imp 340 344
imp 345 9
+ 1 6
= 347 13
imp 348 9
all 349
imp 350 9
imp 346 351
imp 229 352
all 353
all 354
+ 32 6
* 2 13
= 356 357
imp 358 9
all 359
imp 360 9
imp 355 361
all 362
all 363"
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
= 0 0
imp 201 257
+ 142 127
v n5
= 259 260
s 51
+ 262 1
* 51 5
s 264
= 263 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 51
= 17 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
v n10
= 184 279
imp 280 89
all 281
imp 282 89
* 183 127
s 284
= 7 285
imp 286 89
all 287
imp 288 89
* 1 285
+ 290 5
= 142 291
imp 292 89
all 293
imp 294 89
imp 295 89
imp 289 296
imp 297 89
* 183 5
s 299
+ 300 1
s 183
* 302 127
s 303
= 301 304
imp 305 89
all 306
imp 307 89
* 1 304
+ 309 299
= 142 310
imp 311 89
all 312
imp 313 89
imp 314 89
imp 308 315
imp 316 89
imp 298 317
imp 283 318
all 319
all 320
s 260
+ 322 1
v n8
s 324
* 325 5
s 326
= 323 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 260
= 17 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
imp 340 89
imp 321 341
imp 342 89
imp 343 89
imp 278 344
imp 345 89
imp 346 89
all 347
imp 348 89
imp 349 89
all 350
imp 351 89
v n9
= 184 353
imp 354 89
all 355
imp 356 89
imp 357 318
all 358
all 359
s 142
+ 361 1
v n7
s 363
* 364 5
s 365
= 362 366
imp 367 89
all 368
imp 369 89
* 1 366
+ 371 142
= 17 372
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
imp 379 89
imp 360 380
imp 381 89
imp 382 89
imp 278 383
imp 384 89
imp 385 89
all 386
imp 387 89
imp 388 89
all 389
imp 390 89
= 184 324
imp 392 89
all 393
imp 394 89
imp 395 318
all 396
all 397
s 127
+ 399 1
v n6
s 401
* 402 5
s 403
= 400 404
imp 405 89
all 406
imp 407 89
* 1 404
+ 409 127
= 17 410
imp 411 89
all 412
imp 413 89
imp 414 89
imp 408 415
imp 416 89
imp 417 89
imp 398 418
imp 419 89
imp 420 89
imp 278 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
* 59 0
= 430 17
imp 431 89
imp 429 432
imp 433 89
imp 434 89
imp 391 435
imp 436 89
imp 437 89
imp 352 438
imp 439 89
imp 440 89
imp 261 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 219 455
imp 456 89
imp 258 457
imp 458 89
imp 201 459
all 460
all 461
= 184 0
imp 463 89
all 464
imp 465 89
imp 466 318
all 467
all 468
imp 278 89
imp 469 470
imp 471 89
imp 472 89
imp 278 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
+ 51 1
= 482 6
imp 483 89
all 484
imp 485 89
all 486
= 482 17
imp 488 89
all 489
imp 490 89
= 482 5
imp 492 89
all 493
imp 494 89
= 482 69
imp 496 89
all 497
imp 498 89
imp 495 499
imp 491 500
all 501
all 502
* 127 1
= 504 17
imp 505 89
all 506
imp 507 89
= 504 69
imp 509 89
all 510
imp 511 89
imp 508 512
all 513
all 514
all 515
imp 188 123
all 517
all 518
= 25 69
imp 520 89
all 521
imp 522 89
imp 495 523
all 524
all 525
= 8 127
imp 527 89
all 528
imp 529 89
= 59 17
imp 531 89
all 532
imp 533 89
imp 530 534
imp 495 535
all 536
imp 136 89
imp 537 538
imp 539 89
imp 540 89
imp 495 541
imp 542 89
imp 543 89
all 544
imp 545 89
all 546
all 547
= 7 399
imp 549 89
all 550
imp 551 89
* 399 1
+ 553 5
= 554 17
imp 555 89
all 556
imp 557 89
imp 558 89
imp 552 559
imp 560 89
imp 561 89
all 562
imp 563 89
all 564
all 565
* 285 1
+ 567 5
= 568 142
imp 569 89
all 570
imp 571 89
imp 572 89
imp 289 573
imp 574 89
imp 575 298
all 576
all 577
all 578
all 579
imp 298 89
all 581
imp 582 89
all 583
all 584
all 585
imp 495 212
all 587
* 5 5
* 5 589
s 590
= 58 591
imp 592 89
all 593
imp 594 89
imp 495 595
all 596
* 127 17
* 598 59
* 163 70
= 599 600
all 601
all 602
all 603
all 604
= 482 142
imp 606 89
all 607
imp 608 89
= 8 142
imp 610 89
all 611
imp 612 89
= 59 260
imp 614 89
all 615
imp 616 89
imp 613 617
imp 495 618
all 619
= 25 127
imp 621 89
all 622
imp 623 89
* 183 260
s 625
* 626 5
* 399 260
s 628
* 629 1
s 630
= 627 631
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 249 638
imp 624 639
imp 620 640
imp 609 641
all 642
all 643
all 644
all 645
s 70
* 5 647
+ 648 1
* 17 649
s 650
s 69
* 652 647
= 651 653
all 654
all 655
all 656
= 59 127
imp 658 89
all 659
imp 660 89
imp 219 661
imp 495 662
all 663
= 7 127
imp 665 89
all 666
imp 667 89
* 6 142
s 669
* 670 1
* 399 142
s 672
* 673 17
s 674
= 671 675
imp 676 89
all 677
imp 678 89
imp 668 679
all 680
imp 681 89
all 682
imp 683 89
imp 664 684
imp 491 685
all 686
all 687
s 553
+ 598 5
* 689 690
+ 17 691
* 1 690
+ 693 17
* 694 399
+ 695 5
= 692 696
all 697
all 698
all 699
all 700
= 184 673
imp 702 89
all 703
imp 704 89
* 1 673
+ 706 17
= 260 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 705 712
imp 713 89
* 673 1
= 715 5
imp 716 89
all 717
imp 718 89
+ 260 5
= 720 707
imp 721 89
all 722
imp 723 89
imp 724 89
imp 705 725
imp 726 89
imp 719 727
imp 714 728
all 729
all 730
all 731
all 732
all 733
= 482 127
imp 735 89
all 736
imp 737 89
= 59 142
imp 739 89
all 740
imp 741 89
imp 530 742
imp 495 743
all 744
= 5 707
imp 746 89
all 747
imp 748 89
imp 749 89
imp 705 750
imp 751 89
= 184 260
imp 753 89
all 754
imp 755 89
* 183 401
s 757
= 7 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 5
= 363 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
= 127 764
imp 772 89
all 773
imp 774 89
imp 775 89
imp 762 776
imp 777 89
imp 771 778
imp 756 779
all 780
all 781
imp 782 89
imp 752 783
imp 784 89
imp 785 89
all 786
imp 787 89
imp 530 788
imp 745 789
imp 738 790
all 791
all 792
all 793
all 794
imp 298 613
all 796
all 797
all 798
all 799
= 362 322
imp 801 89
all 802
imp 803 89
* 361 5
+ 805 127
= 806 260
* 361 1
+ 808 17
= 809 260
imp 810 219
imp 807 811
imp 804 812
all 813
all 814
all 815
all 816
all 817
all 818
= 184 399
imp 820 89
all 821
imp 822 89
+ 553 17
= 824 142
imp 825 89
all 826
imp 827 89
imp 828 89
imp 823 829
imp 830 89
= 554 142
imp 832 89
all 833
imp 834 89
imp 835 89
imp 552 836
imp 837 89
imp 838 119
imp 831 839
all 840
all 841
all 842
all 843
imp 298 575
all 845
all 846
all 847
all 848
= 7 673
imp 850 89
all 851
imp 852 89
+ 706 5
= 260 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 853 859
imp 860 89
imp 861 119
imp 714 862
all 863
all 864
all 865
all 866
all 867
= 143 5
imp 869 89
all 870
imp 871 89
* 183 142
s 873
= 7 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 5
= 127 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 771 887
imp 756 888
all 889
all 890
imp 891 89
all 892
imp 893 89
imp 872 894
imp 537 895
imp 495 896
all 897
all 898
all 899
all 900
s 805
= 400 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 127
= 17 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
= 184 401
imp 916 89
all 917
imp 918 89
* 183 363
s 920
= 7 921
imp 922 89
all 923
imp 924 89
* 1 921
+ 926 5
= 324 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
imp 934 298
imp 919 935
all 936
all 937
imp 938 89
imp 915 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
all 947
all 948
all 949
all 950
* 183 324
s 952
= 7 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 5
= 353 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 771
imp 756 967
all 968
all 969
= 184 127
imp 971 89
all 972
imp 973 89
= 260 880
imp 975 89
all 976
imp 977 89
imp 978 89
imp 878 979
imp 980 89
imp 981 771
imp 974 982
imp 970 983
all 984
all 985
all 986
all 987
all 988
all 989
all 990
imp 919 318
all 992
all 993
imp 915 89
imp 994 995
imp 996 89
imp 997 89
imp 278 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
= 184 402
imp 1007 89
all 1008
imp 1009 89
imp 1010 318
all 1011
all 1012
* 361 127
s 1014
+ 1015 1
s 361
* 1017 5
s 1018
= 1016 1019
imp 1020 89
all 1021
imp 1022 89
* 1 1019
+ 1024 1014
= 17 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1023 1030
imp 1031 89
imp 1032 89
imp 1013 1033
imp 1034 89
imp 1035 89
imp 278 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1006 1044
all 1045
all 1046
imp 1006 89
all 1048
imp 1049 89
all 1050
+ 260 127
= 1052 401
v n11
= 184 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 318
all 1059
all 1060
s 353
* 1062 5
s 1063
= 323 1064
imp 1065 89
all 1066
imp 1067 89
* 1 1064
+ 1069 260
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1068 1075
imp 1076 89
imp 1077 89
imp 1061 1078
imp 1079 89
imp 1080 89
imp 278 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
= 362 327
imp 1090 89
all 1091
imp 1092 89
+ 332 142
= 17 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 1101 89
imp 321 1102
imp 1103 89
imp 1104 89
imp 278 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
* 59 142
= 1114 17
+ 364 1
= 1116 401
imp 1117 89
all 1118
imp 1119 89
= 142 0
imp 1120 1121
+ 401 1
= 1123 363
imp 1124 89
all 1125
imp 1126 89
+ 353 127
= 1128 279
v n15
= 184 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 318
all 1135
all 1136
v n13
s 1138
* 1139 5
s 1140
= 323 1141
imp 1142 89
all 1143
imp 1144 89
* 1 1141
+ 1146 260
= 17 1147
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
imp 1145 1152
imp 1153 89
imp 1154 89
imp 1137 1155
imp 1156 89
imp 1157 89
imp 278 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
v n14
= 184 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 318
all 1172
all 1173
v n12
s 1175
* 1176 5
s 1177
= 362 1178
imp 1179 89
all 1180
imp 1181 89
* 1 1178
+ 1183 142
= 17 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1182 1189
imp 1190 89
imp 1191 89
imp 1174 1192
imp 1193 89
imp 1194 89
imp 278 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
* 59 324
= 1204 17
imp 1205 89
imp 429 1206
imp 1207 89
imp 1208 89
imp 1203 1209
imp 1210 89
imp 1211 89
imp 1166 1212
imp 1213 89
imp 1214 89
imp 1129 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1127 1229
imp 1230 89
imp 1122 1231
imp 1232 89
imp 1115 1233
imp 429 1234
imp 1113 1235
imp 1089 1236
imp 1053 1237
all 1238
all 1239
all 1240
all 1241
all 1242
all 1243
all 1244
= 7 0
imp 1246 89
all 1247
imp 1248 89
= 51 0
imp 1249 1250
+ 0 127
= 1252 142
= 323 366
imp 1254 89
all 1255
imp 1256 89
+ 371 260
= 17 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1257 1263
imp 1264 89
imp 1265 89
imp 360 1266
imp 1267 89
imp 1268 89
imp 278 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
= 362 265
imp 1278 89
all 1279
imp 1280 89
+ 270 142
= 17 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1281 1287
imp 1288 89
imp 1289 89
imp 469 1290
imp 1291 89
imp 1292 89
imp 278 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
* 59 51
= 1302 17
imp 1303 89
imp 429 1304
imp 1305 89
imp 1306 89
imp 1301 1307
imp 1308 89
imp 1309 89
imp 1277 1310
imp 1311 89
imp 1312 89
imp 1253 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 112 1327
imp 1328 89
imp 1251 1329
imp 1330 89
all 1331
= 400 265
imp 1333 89
all 1334
imp 1335 89
+ 270 127
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1336 1342
imp 1343 89
imp 1344 89
imp 469 1345
imp 1346 89
imp 1347 89
imp 278 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
= 1 51
imp 1356 1357
all 1358
= 400 1019
imp 1360 89
all 1361
imp 1362 89
+ 1024 127
= 17 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1363 1369
imp 1370 89
imp 1371 89
imp 1013 1372
imp 1373 89
imp 1374 89
imp 278 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
= 184 363
imp 1384 89
all 1385
imp 1386 89
imp 1387 318
all 1388
all 1389
* 322 5
s 1391
= 400 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 127
= 17 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
imp 1405 89
imp 1390 1406
imp 1407 89
imp 1408 89
imp 278 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
* 183 1
= 5 1418
imp 1419 89
imp 1417 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1383 1425
all 1426
all 1427
= 362 1392
imp 1429 89
all 1430
imp 1431 89
+ 1397 142
= 17 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1432 1438
imp 1439 89
imp 1440 89
imp 1390 1441
imp 1442 89
imp 1443 89
imp 278 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1417 119
imp 1452 1453
all 1454
all 1455
all 1456
imp 429 1115
imp 1113 1458
imp 1089 1459
imp 1053 1460
imp 1233 1461
all 1462
all 1463
all 1464
all 1465
all 1466
all 1467
all 1468
+ 399 17
= 1470 142
= 323 142
imp 1472 89
all 1473
imp 1474 89
= 5 0
imp 1475 1476
= 143 260
imp 1478 89
all 1479
imp 1480 89
+ 363 127
= 1482 324
= 184 1138
imp 1484 89
all 1485
imp 1486 89
imp 1487 318
all 1488
all 1489
s 1054
* 1491 5
s 1492
= 323 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 260
= 17 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 89
imp 1490 1507
imp 1508 89
imp 1509 89
imp 278 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
= 184 1175
imp 1519 89
all 1520
imp 1521 89
imp 1522 318
all 1523
all 1524
s 279
* 1526 5
s 1527
= 362 1528
imp 1529 89
all 1530
imp 1531 89
* 1 1528
+ 1533 142
= 17 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1532 1539
imp 1540 89
imp 1541 89
imp 1525 1542
imp 1543 89
imp 1544 89
imp 278 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
* 59 260
= 1554 17
imp 1555 89
imp 429 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1560 89
imp 1561 89
imp 1518 1562
imp 1563 89
imp 1564 89
imp 1483 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1481 1579
imp 1580 89
imp 1477 1581
imp 1582 89
= 323 361
imp 1584 89
all 1585
imp 1586 89
imp 1587 206
= 362 260
imp 1589 89
all 1590
imp 1591 89
+ 364 127
= 1593 324
= 184 1176
imp 1595 89
all 1596
imp 1597 89
imp 1598 318
all 1599
all 1600
s 1526
* 1602 5
s 1603
= 362 1604
imp 1605 89
all 1606
imp 1607 89
* 1 1604
+ 1609 142
= 17 1610
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 1608 1615
imp 1616 89
imp 1617 89
imp 1601 1618
imp 1619 89
imp 1620 89
imp 278 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1115 89
imp 429 1630
imp 1631 89
imp 1632 89
imp 1629 1633
imp 1634 89
imp 1635 89
imp 1518 1636
imp 1637 89
imp 1638 89
imp 1594 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1592 1653
imp 1654 89
imp 1588 1655
imp 1656 89
s 322
+ 1658 1
= 1659 361
imp 1660 89
all 1661
imp 1662 89
imp 1663 231
= 1593 325
= 184 1139
imp 1666 89
all 1667
imp 1668 89
imp 1669 318
all 1670
all 1671
s 1491
* 1673 5
s 1674
= 323 1675
imp 1676 89
all 1677
imp 1678 89
* 1 1675
+ 1680 260
= 17 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1679 1686
imp 1687 89
imp 1688 89
imp 1672 1689
imp 1690 89
imp 1691 89
imp 278 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
+ 260 142
* 59 1701
= 1702 17
imp 1703 89
imp 429 1704
imp 1705 89
imp 1706 89
imp 1629 1707
imp 1708 89
imp 1709 89
imp 1700 1710
imp 1711 89
imp 1712 89
imp 1665 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 804 1727
imp 1728 89
imp 1664 1729
imp 1730 89
imp 1657 1731
imp 1583 1732
imp 1471 1733
all 1734
all 1735
all 1736
all 1737
all 1738
imp 1006 495
all 1740
all 1741
= 400 17
imp 1743 89
all 1744
imp 1745 89
imp 1746 206
imp 1113 1633
imp 1748 89
imp 1749 89
imp 1089 1750
imp 1751 89
imp 1752 89
imp 1053 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 624 1767
imp 1768 89
imp 1747 1769
imp 1770 89
imp 1771 206
imp 1746 1772
all 1773
all 1774
all 1775
= 362 127
imp 1777 89
all 1778
imp 1779 89
imp 1780 1476
= 128 142
imp 1782 89
all 1783
imp 1784 89
+ 401 127
= 1786 363
= 323 1528
imp 1788 89
all 1789
imp 1790 89
+ 1533 260
= 17 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
imp 1799 89
imp 1525 1800
imp 1801 89
imp 1802 89
imp 278 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
= 362 1064
imp 1812 89
all 1813
imp 1814 89
+ 1069 142
= 17 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1815 1821
imp 1822 89
imp 1823 89
imp 1061 1824
imp 1825 89
imp 1826 89
imp 278 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 1559
imp 1836 89
imp 1837 89
imp 1811 1838
imp 1839 89
imp 1840 89
imp 1787 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1785 1855
imp 1856 89
imp 1781 1857
imp 1858 89
imp 1780 206
imp 1835 1633
imp 1861 89
imp 1862 89
imp 1811 1863
imp 1864 89
imp 1865 89
imp 1787 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1785 1880
imp 1881 89
imp 1860 1882
imp 1883 89
imp 1884 119
imp 1859 1885
all 1886
all 1887
all 1888
all 1889
imp 195 1250
= 259 142
imp 391 1307
imp 1893 89
imp 1894 89
imp 1277 1895
imp 1896 89
imp 1897 89
imp 1892 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 107 1912
imp 1913 89
imp 1891 1914
imp 1915 89
all 1916
= 362 399
imp 1918 89
all 1919
imp 1920 89
imp 1921 206
= 400 142
imp 1923 89
all 1924
imp 1925 89
+ 402 127
= 1927 363
= 184 1491
imp 1929 89
all 1930
imp 1931 89
imp 1932 318
all 1933
all 1934
s 1062
* 1936 5
s 1937
= 362 1938
imp 1939 89
all 1940
imp 1941 89
* 1 1938
+ 1943 142
= 17 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
imp 1951 89
imp 1935 1952
imp 1953 89
imp 1954 89
imp 278 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 1633
imp 1964 89
imp 1965 89
imp 1811 1966
imp 1967 89
imp 1968 89
imp 1928 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1926 1983
imp 1984 89
imp 1922 1985
imp 1986 89
+ 1017 1
= 1988 399
imp 1989 89
all 1990
imp 1991 89
imp 1992 231
= 400 361
imp 1994 89
all 1995
imp 1996 89
= 1927 364
= 323 1604
imp 1999 89
all 2000
imp 2001 89
+ 1609 260
= 17 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
imp 2010 89
imp 1601 2011
imp 2012 89
imp 2013 89
imp 278 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 1963 1707
imp 2023 89
imp 2024 89
imp 2022 2025
imp 2026 89
imp 2027 89
imp 1998 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 1997 2042
imp 2043 89
imp 1993 2044
imp 2045 89
imp 1987 2046
imp 1859 2047
all 2048
all 2049
all 2050
all 2051
imp 1771 89
all 2053
imp 2054 89
all 2055
all 2056
* 262 17
s 2058
+ 2059 1
= 2060 17
imp 2061 89
all 2062
imp 2063 89
imp 2064 206
= 25 2058
imp 2066 89
all 2067
imp 2068 89
* 262 260
= 1052 2070
* 262 279
= 184 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 318
all 2077
all 2078
* 262 324
s 2080
* 2081 5
s 2082
= 323 2083
imp 2084 89
all 2085
imp 2086 89
* 1 2083
+ 2088 260
= 17 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2087 2094
imp 2095 89
imp 2096 89
imp 2079 2097
imp 2098 89
imp 2099 89
imp 278 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 1750
imp 2109 89
imp 2110 89
imp 2071 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2069 2125
imp 2126 89
imp 2065 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
all 2132
* 5 260
s 2134
+ 2135 1
= 2136 304
imp 2137 89
all 2138
imp 2139 89
+ 309 2134
= 142 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2140 2146
imp 2147 89
imp 298 2148
imp 466 2149
all 2150
all 2151
imp 2152 470
imp 2153 89
imp 2154 89
imp 278 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
all 2163
s 161
+ 2165 1
= 2166 163
imp 2167 89
all 2168
imp 2169 89
imp 123 2170
imp 491 2171
imp 1780 2172
all 2173
all 2174
all 2175
all 2176
* 5 363
s 2178
+ 2179 1
= 2180 304
imp 2181 89
all 2182
imp 2183 89
+ 309 2178
= 142 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 298 2192
imp 919 2193
all 2194
all 2195
imp 2196 995
imp 2197 89
imp 2198 89
imp 278 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 1010 2193
all 2208
all 2209
* 127 260
s 2211
+ 2212 1
= 2213 1019
imp 2214 89
all 2215
imp 2216 89
+ 1024 2211
= 17 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2217 2223
imp 2224 89
imp 2225 89
imp 2210 2226
imp 2227 89
imp 2228 89
imp 278 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2207 2237
all 2238
all 2239
all 2240
= 143 51
imp 2242 89
all 2243
imp 2244 89
imp 2245 1476
= 17 0
imp 2247 1476
* 5 353
s 2249
+ 2250 1
= 2251 304
imp 2252 89
all 2253
imp 2254 89
+ 309 2249
= 142 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2255 2261
imp 2262 89
imp 298 2263
imp 1387 2264
all 2265
all 2266
imp 2267 1406
imp 2268 89
imp 2269 89
imp 278 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
= 64 127
imp 2279 89
imp 2278 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
= 263 142
imp 2286 89
all 2287
imp 2288 89
imp 2247 89
* 142 1
= 2291 5
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2290 2296
imp 2289 2297
imp 2298 89
imp 2285 2299
imp 2300 89
imp 2301 89
imp 2248 2302
imp 2303 89
imp 2304 89
imp 2246 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
all 2313
all 2314
= 263 17
imp 2316 89
all 2317
imp 2318 89
imp 1357 89
= 1 17
imp 2320 2321
imp 661 2322
all 2323
imp 2324 89
imp 2319 2325
imp 2326 89
= 128 51
imp 2328 89
all 2329
imp 2330 89
imp 2331 1476
= 127 0
imp 2333 1476
* 5 324
s 2335
+ 2336 1
= 2337 304
imp 2338 89
all 2339
imp 2340 89
+ 309 2335
= 142 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2341 2347
imp 2348 89
imp 298 2349
imp 1387 2350
all 2351
all 2352
imp 2353 1406
imp 2354 89
imp 2355 89
imp 278 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
= 64 142
imp 2365 89
imp 2364 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
= 263 127
imp 2372 89
all 2373
imp 2374 89
imp 2333 89
= 504 5
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2376 2381
imp 2375 2382
imp 2383 89
imp 2371 2384
imp 2385 89
imp 2386 89
imp 2334 2387
imp 2388 89
imp 2389 89
imp 2332 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2327 2395
imp 2327 89
imp 2397 206
imp 2398 89
imp 2396 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
all 2404
all 2405
imp 2207 89
all 2407
imp 2408 89
all 2409
all 2410
= 70 5
imp 2412 89
all 2413
imp 2414 89
imp 2415 2380
imp 508 2416
all 2417
all 2418
all 2419
* 5 401
s 2421
+ 2422 1
= 2423 304
imp 2424 89
all 2425
imp 2426 89
+ 309 2421
= 142 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
imp 298 2435
imp 466 2436
all 2437
all 2438
imp 2439 1345
imp 2440 89
imp 2441 89
imp 278 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 1357
all 2451
all 2452
imp 2210 1372
imp 2454 89
imp 2455 89
imp 278 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
* 1 127
= 5 2465
imp 2466 89
imp 2364 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2464 2472
all 2473
all 2474
all 2475
imp 2353 1441
imp 2477 89
imp 2478 89
imp 278 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2364 119
imp 2487 2488
all 2489
all 2490
all 2491
all 2492
imp 919 2264
all 2494
all 2495
imp 2496 995
imp 2497 89
imp 2498 89
imp 278 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
+ 324 401
= 184 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 2264
all 2513
all 2514
* 260 127
s 2516
+ 2517 1
+ 401 142
s 2519
* 2520 5
s 2521
= 2518 2522
imp 2523 89
all 2524
imp 2525 89
* 1 2522
+ 2527 2516
= 17 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2526 2533
imp 2534 89
imp 2535 89
imp 2515 2536
imp 2537 89
imp 2538 89
imp 278 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2507 2547
all 2548
all 2549
imp 2207 2550
all 2551
all 2552
all 2553
imp 395 2264
all 2555
all 2556
= 362 404
imp 2558 89
all 2559
imp 2560 89
+ 409 142
= 17 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2561 2567
imp 2568 89
imp 2569 89
imp 2557 2570
imp 2571 89
imp 2572 89
imp 278 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2278 2415
imp 2581 2582
imp 147 2583
all 2584
all 2585
all 2586
all 2587
all 2588
* 598 1
= 2590 163
imp 2591 89
all 2592
imp 2593 89
imp 2594 2415
imp 2290 2595
all 2596
all 2597
all 2598
= 263 260
imp 2600 89
all 2601
imp 2602 89
* 5 279
s 2604
+ 2605 1
= 2606 304
imp 2607 89
all 2608
imp 2609 89
+ 309 2604
= 142 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2610 2616
imp 2617 89
imp 298 2618
imp 1387 2619
all 2620
all 2621
imp 2622 1406
imp 2623 89
imp 2624 89
imp 278 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 2279
all 2634
* 260 1
= 2636 5
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 357 2619
all 2642
all 2643
= 400 366
imp 2645 89
all 2646
imp 2647 89
+ 371 127
= 17 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2648 2654
imp 2655 89
imp 2656 89
imp 2644 2657
imp 2658 89
imp 2659 89
imp 278 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 742
all 2669
= 143 17
imp 2671 89
all 2672
imp 2673 89
imp 2670 2674
imp 2674 2670
imp 2676 89
imp 2675 2677
imp 2678 89
imp 2641 2679
imp 2635 2680
imp 2290 2681
imp 2603 2682
all 2683
all 2684
all 2685
all 2686
all 2687
+ 260 1
= 2689 51
imp 2690 89
all 2691
imp 2692 89
imp 2693 2247
imp 2333 2247
imp 395 2619
all 2696
all 2697
imp 2698 418
imp 2699 89
imp 2700 89
imp 278 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
* 1 17
= 2710 142
imp 2711 89
imp 2709 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
= 2636 17
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2376 2722
imp 2603 2723
imp 2724 89
imp 2717 2725
imp 2726 89
imp 2727 89
imp 2695 2728
imp 2729 89
imp 2730 89
imp 2694 2731
imp 2732 89
imp 2278 2279
imp 2733 2734
all 2735
all 2736
all 2737
all 2738
all 2739
all 2734
imp 2307 2741
all 2742
all 2743
all 2744
all 2745
imp 2307 2298
all 2747
all 2748
all 2749
all 2750
imp 2278 742
all 2752
imp 2307 2753
all 2754
all 2755
all 2756
all 2757
imp 257 1476
= 64 0
imp 2760 89
imp 2364 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 257 89
imp 2767 2381
imp 2375 2768
imp 2769 89
imp 2766 2770
imp 2771 89
imp 2772 89
imp 2759 2773
imp 2774 89
imp 2775 89
imp 2332 2776
imp 2777 89
imp 2778 1476
all 2779
all 2780
all 2781
imp 2307 2246
all 2783
all 2784
all 2785
all 2786
= 1123 51
imp 2788 89
all 2789
imp 2790 89
imp 2791 2333
imp 1121 2333
* 5 1054
s 2794
+ 2795 1
= 2796 304
imp 2797 89
all 2798
imp 2799 89
+ 309 2794
= 142 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2800 2806
imp 2807 89
imp 298 2808
imp 357 2809
all 2810
all 2811
imp 2812 2657
imp 2813 89
imp 2814 89
imp 278 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
= 2465 260
imp 2824 89
imp 2823 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
= 263 401
imp 2831 89
all 2832
imp 2833 89
imp 1121 89
* 401 1
= 2836 127
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2835 2841
imp 2834 2842
imp 2843 89
imp 2830 2844
imp 2845 89
imp 2846 89
imp 2793 2847
imp 2848 89
imp 2849 89
imp 2792 2850
imp 2851 89
imp 2791 1476
imp 1121 1476
imp 1387 2809
all 2855
all 2856
imp 2857 1406
imp 2858 89
imp 2859 89
imp 278 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
= 64 260
imp 2869 89
imp 2868 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
= 2836 5
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2835 2880
imp 2834 2881
imp 2882 89
imp 2875 2883
imp 2884 89
imp 2885 89
imp 2854 2886
imp 2887 89
imp 2888 89
imp 2853 2889
imp 2890 89
= 127 5
imp 2891 2892
imp 2852 2893
all 2894
all 2895
all 2896
all 2897
all 2898
all 2899
imp 2415 89
imp 2310 206
all 2902
imp 2901 2903
all 2904
all 2905
imp 534 89
imp 2401 206
all 2908
imp 2907 2909
all 2910
all 2911
imp 207 123
imp 2415 2913
all 2914
all 2915
= 48 5
imp 2917 89
all 2918
imp 2919 89
imp 2920 206
all 2921
imp 534 119
imp 2415 2923
all 2924
all 2925
= 59 51
imp 2927 89
all 2928
imp 2929 89
imp 2930 1357
all 2931
= 263 5
imp 2933 89
all 2934
imp 2935 89
= 1 5
imp 2320 2937
imp 534 2938
all 2939
imp 2940 89
imp 2936 2941
imp 2942 89
imp 2930 89
imp 2943 2944
all 2945
imp 231 89
all 2947
imp 2948 89
imp 2949 206
all 2950
imp 534 534
imp 102 2952
all 2953
imp 2954 89
imp 92 2955
imp 2956 89
imp 2957 89
imp 102 2958
imp 2959 89
all 2960
+ 69 1
= 2962 127
imp 2963 89
imp 668 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 495 2972
all 2973
all 2974
= 1 127
imp 2247 2976
+ 504 5
= 2978 142
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 668 2983
imp 2984 89
imp 738 2985
imp 2986 89
imp 2977 2987
imp 2988 89
imp 2966 2989
all 2990
all 2991
all 2992
all 2993
imp 1476 2321
+ 70 5
= 2996 127
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 249 3001
imp 3002 89
imp 491 3003
imp 3004 89
imp 2995 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
all 3010
all 3011
imp 661 534
imp 742 3013
all 3014
imp 3015 89
imp 534 3016
imp 3017 89
imp 3018 89
imp 661 3019
imp 3020 89
imp 742 534
imp 661 3022
all 3023
imp 3024 89
imp 661 3025
imp 3026 89
imp 3027 89
imp 534 3028
imp 3029 89
imp 3021 3030
all 3031
all 3032
all 3033
= 504 18
imp 3035 89
all 3036
imp 3037 89
imp 3038 2380
imp 508 3039
all 3040
all 3041
all 3042
imp 3038 508
imp 2380 3044
all 3045
all 3046
all 3047
+ 17 163
+ 0 504
= 3049 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 2415
all 3058
all 3059
* 260 5
+ 142 3061
+ 127 2636
= 3062 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
+ 127 3061
+ 17 2636
= 3071 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
= 3062 3072
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3079 3086
imp 3070 3087
all 3088
all 3089
all 3090
all 3091
* 142 5
+ 127 3093
+ 17 2291
= 3094 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
+ 17 3093
+ 127 2291
= 3103 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3102 3111
all 3112
all 3113
all 3114
= 2291 127
imp 3116 89
all 3117
imp 3118 89
imp 3102 3079
imp 3119 3120
all 3121
all 3122
all 3123
all 3124
imp 2415 3057
all 3126
all 3127
imp 617 534
imp 742 3129
all 3130
imp 3131 89
imp 742 3132
imp 3133 89
imp 3134 89
imp 661 3135
imp 3136 89
imp 661 3129
all 3138
imp 3139 89
imp 742 3140
imp 3141 89
imp 3142 89
imp 534 3143
imp 3144 89
imp 3137 3145
imp 3070 3146
all 3147
all 3148
all 3149
all 3150
= 7 142
imp 3152 89
all 3153
imp 3154 89
+ 598 1
= 3156 142
imp 3157 89
imp 3155 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 738 3163
imp 3164 89
imp 2248 3165
imp 3166 89
imp 2966 3167
all 3168
all 3169
all 3170
all 3171
imp 1476 206
imp 491 2969
imp 3174 89
imp 3173 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
all 3180
all 3181
= 400 260
imp 3183 89
all 3184
imp 3185 89
* 142 127
+ 3187 17
= 3188 260
imp 3189 89
imp 3186 3190
imp 3191 89
= 7 260
imp 3193 89
all 3194
imp 3195 89
+ 3093 1
= 3197 260
imp 3198 89
imp 3196 3199
imp 3200 89
= 17 1
imp 3202 89
imp 2892 3203
imp 3204 89
imp 3201 3205
imp 3192 3206
all 3207
all 3208
all 3209
all 3210
all 3211
all 3212
imp 2989 2966
imp 3167 3214
imp 738 3215
all 3216
all 3217
all 3218
all 3219
imp 2989 2963
imp 3167 3221
all 3222
all 3223
all 3224
all 3225
+ 142 504
= 3049 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3007 3234
all 3235
all 3236
all 3237
= 5 17
imp 2333 3239
= 184 142
imp 3241 89
all 3242
imp 3243 89
+ 2291 17
= 3245 127
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3244 3250
imp 3251 89
imp 609 3252
imp 3253 89
imp 3240 3254
imp 3255 89
imp 617 3022
all 3257
imp 3258 89
imp 661 3259
imp 3260 89
imp 3261 89
imp 742 3262
imp 3263 89
imp 3145 3264
imp 3256 3265
all 3266
all 3267
all 3268
all 3269
imp 3021 89
all 3271
imp 3272 89
imp 624 3273
all 3274
all 3275
all 3276
all 3273
all 3278
imp 2415 2594
all 3280
all 3281
all 3282
= 504 260
imp 3284 89
all 3285
imp 3286 89
= 504 142
imp 3288 89
all 3289
imp 3290 89
= 59 401
imp 3292 89
all 3293
imp 3294 89
imp 617 742
imp 3295 3296
all 3297
imp 3298 89
imp 3291 3299
imp 3300 89
imp 3301 89
imp 3287 3302
imp 3303 89
* 17 260
= 59 3305
imp 3306 89
all 3307
imp 3308 89
* 17 142
= 59 3310
imp 3311 89
all 3312
imp 3313 89
* 17 127
= 59 3315
imp 3316 89
all 3317
imp 3318 89
imp 3314 3319
imp 3309 3320
imp 3304 3321
all 3322
all 3323
all 3324
all 3325
all 3326
imp 119 2415
all 3328
all 3329
imp 534 1357
imp 661 3331
all 3332
= 55 17
imp 3334 89
all 3335
imp 3336 89
imp 534 2930
imp 661 3338
all 3339
imp 3340 89
imp 97 3341
imp 3342 89
imp 3343 89
imp 3337 3344
imp 3345 89
imp 3333 3346
all 3347
all 3348
imp 661 1357
imp 534 3350
all 3351
= 59 598
imp 3353 89
all 3354
imp 3355 89
imp 3356 661
imp 661 3356
imp 3358 89
imp 3357 3359
imp 3360 89
imp 3352 3361
all 3362
all 3363
all 3364
imp 742 1357
imp 534 3366
all 3367
imp 3356 534
imp 534 3356
imp 3370 89
imp 3369 3371
imp 3372 89
imp 3368 3373
all 3374
all 3375
all 3376
imp 2380 132
imp 1006 3378
all 3379
all 3380
imp 2943 3381
all 3382
imp 1006 2415
imp 491 3384
all 3385
all 3386
imp 2512 318
all 3388
all 3389
= 400 2522
imp 3391 89
all 3392
imp 3393 89
+ 2527 127
= 17 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3394 3400
imp 3401 89
imp 3402 89
imp 3390 3403
imp 3404 89
imp 3405 89
imp 278 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 2380
all 3415
all 3416
imp 1006 3417
all 3418
all 3419
imp 398 2570
imp 3421 89
imp 3422 89
imp 278 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 1417 2415
imp 3431 3432
all 3433
all 3434
imp 123 3435
all 3436
all 3437
imp 1006 2380
all 3439
imp 123 3440
imp 491 3441
all 3442
all 3443
all 3432
imp 3445 219
imp 219 3445
imp 3447 89
imp 3446 3448
imp 3449 89
imp 2943 3450
all 3451
all 3452
imp 2778 89
all 3454
imp 3455 89
imp 3456 206
all 3457
all 3458
imp 2327 3456
imp 3460 2399
imp 3461 89
imp 3462 206
all 3463
all 3464
= 1 260
imp 2320 3466
imp 3295 3467
all 3468
imp 3469 89
imp 2603 3470
imp 3471 89
imp 2868 2280
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 2290 2880
imp 2834 3478
imp 3479 89
imp 3477 3480
imp 3481 89
imp 3482 89
imp 2248 3483
imp 3484 89
imp 3485 89
imp 2853 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3472 3491
imp 3472 89
imp 3493 206
imp 3494 89
imp 3492 3495
imp 3496 89
imp 3497 206
imp 1859 3498
all 3499
all 3500
imp 974 3501
all 3502
all 3503
all 3504
* 262 5
s 3506
+ 3507 1
= 3508 17
imp 3509 89
all 3510
imp 3511 89
* 262 127
s 3513
+ 3514 1
= 3515 127
imp 3516 89
all 3517
imp 3518 89
imp 3519 1476
= 128 3513
imp 3521 89
all 3522
imp 3523 89
* 262 401
= 1786 3525
* 262 1054
= 184 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 318
all 3532
all 3533
* 262 353
s 3535
* 3536 5
s 3537
= 323 3538
imp 3539 89
all 3540
imp 3541 89
* 1 3538
+ 3543 260
= 17 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3542 3549
imp 3550 89
imp 3551 89
imp 3534 3552
imp 3553 89
imp 3554 89
imp 278 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 1838
imp 3564 89
imp 3565 89
imp 3526 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3524 3580
imp 3581 89
imp 3520 3582
imp 3583 89
= 1 142
imp 2320 3585
imp 617 3586
all 3587
imp 3588 89
imp 2289 3589
imp 3590 89
imp 2693 1476
imp 2633 2280
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 2290 2641
imp 2603 3598
imp 3599 89
imp 3597 3600
imp 3601 89
imp 3602 89
imp 2248 3603
imp 3604 89
imp 3605 89
imp 3592 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3591 3611
imp 3591 89
imp 3613 206
imp 3614 89
imp 3612 3615
imp 3616 89
imp 3617 206
imp 3584 3618
all 3619
all 3620
imp 3512 3621
all 3622
all 3623
imp 3512 89
= 2060 5
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
= 8 2058
imp 3631 89
all 3632
imp 3633 89
imp 3630 3634
* 262 1
hyp
spec 255 3636 3637
spec 3635 5 3638
spec 2132 1 3637
imp 3617 89
all 3641
spec 2405 1 3637
spec 2404 17 3643
= 0 1
imp 3645 89
imp 495 3646
spec 204 0 3637
spec 3647 1 3648
* 262 142
s 3650
+ 3651 1
= 3652 142
imp 3653 89
all 3654
imp 3655 89
imp 3656 2247
= 143 3650
imp 3658 89
all 3659
imp 3660 89
* 262 363
= 1482 3662
* 262 1175
= 184 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 318
all 3669
all 3670
s 2072
* 3672 5
s 3673
= 323 3674
imp 3675 89
all 3676
imp 3677 89
* 1 3674
+ 3679 260
= 17 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3678 3685
imp 3686 89
imp 3687 89
imp 3671 3688
imp 3689 89
imp 3690 89
imp 278 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
* 59 401
= 3700 17
imp 3701 89
imp 429 3702
imp 3703 89
imp 3704 89
imp 1553 3705
imp 3706 89
imp 3707 89
imp 3699 3708
imp 3709 89
imp 3710 89
imp 3663 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3661 3725
imp 3726 89
imp 3657 3727
imp 3728 89
imp 2868 2366
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 2376 2880
imp 2834 3735
imp 3736 89
imp 3734 3737
imp 3738 89
imp 3739 89
imp 2334 3740
imp 3741 89
imp 3742 89
imp 2853 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3472 3748
imp 3749 3495
imp 3750 89
imp 3751 495
imp 3729 3752
s 2070
+ 3754 1
= 3755 260
imp 3756 89
all 3757
imp 3758 89
imp 3759 1476
= 2689 2070
imp 3761 89
all 3762
imp 3763 89
+ 324 127
= 3765 2080
* 262 1138
= 184 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 318
all 3772
all 3773
s 3527
* 3775 5
s 3776
= 323 3777
imp 3778 89
all 3779
imp 3780 89
* 1 3777
+ 3782 260
= 17 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3781 3788
imp 3789 89
imp 3790 89
imp 3774 3791
imp 3792 89
imp 3793 89
imp 278 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
= 362 1493
imp 3803 89
all 3804
imp 3805 89
+ 1498 142
= 17 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3806 3812
imp 3813 89
imp 3814 89
imp 1490 3815
imp 3816 89
imp 3817 89
imp 278 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 1559
imp 3827 89
imp 3828 89
imp 3802 3829
imp 3830 89
imp 3831 89
imp 3766 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3764 3846
imp 3847 89
imp 3760 3848
imp 3849 89
= 59 363
imp 3851 89
all 3852
imp 3853 89
= 1 401
imp 2320 3855
imp 3854 3856
all 3857
imp 3858 89
imp 2834 3859
imp 3860 89
+ 363 1
= 3862 51
imp 3863 89
all 3864
imp 3865 89
imp 3866 1476
* 5 1175
s 3868
+ 3869 1
= 3870 304
imp 3871 89
all 3872
imp 3873 89
+ 309 3868
= 142 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3874 3880
imp 3881 89
imp 298 3882
imp 1387 3883
all 3884
all 3885
imp 3886 1406
imp 3887 89
imp 3888 89
imp 278 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 2280
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
= 263 363
imp 3903 89
all 3904
imp 3905 89
* 363 1
= 3907 5
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 2290 3912
imp 3906 3913
imp 3914 89
imp 3902 3915
imp 3916 89
imp 3917 89
imp 2248 3918
imp 3919 89
imp 3920 89
imp 3867 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3861 3926
imp 3861 89
imp 3928 206
imp 3929 89
imp 3927 3930
imp 3931 89
imp 3932 495
imp 3850 3933
all 3934
spec 3935 5 3637
spec 3753 1 3936
mp 3584 3937 3637
mp 3617 3938 3637
mp 495 3649 3939
imp 3751 206
imp 3729 3941
imp 3932 206
imp 3850 3943
all 3944
= 3515 142
imp 3946 89
all 3947
imp 3948 89
= 3508 260
imp 3950 89
all 3951
imp 3952 89
= 59 324
imp 3954 89
all 3955
imp 3956 89
= 1 363
imp 2320 3958
imp 3957 3959
all 3960
imp 3961 89
imp 3906 3962
imp 3963 89
+ 324 1
= 3965 51
imp 3966 89
all 3967
imp 3968 89
imp 3969 1476
* 5 1138
s 3971
+ 3972 1
= 3973 304
imp 3974 89
all 3975
imp 3976 89
+ 309 3971
= 142 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3977 3983
imp 3984 89
imp 298 3985
imp 1387 3986
all 3987
all 3988
imp 3989 1406
imp 3990 89
imp 3991 89
imp 278 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 2280
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
= 263 324
imp 4006 89
all 4007
imp 4008 89
* 324 1
= 4010 5
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 2290 4015
imp 4009 4016
imp 4017 89
imp 4005 4018
imp 4019 89
imp 4020 89
imp 2248 4021
imp 4022 89
imp 4023 89
imp 3970 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 3964 4029
imp 3964 89
imp 4031 206
imp 4032 89
imp 4030 4033
imp 4034 89
imp 4035 206
imp 3584 4036
all 4037
all 4038
imp 3953 4039
spec 3623 127 3637
spec 4040 17 4041
mp 3949 4042 3637
spec 3945 5 4043
spec 3942 1 4044
mp 3584 4045 3637
mp 3617 4046 3637
refl 1
law 4048
subst 2937 1 0 4047 4049
mp 3645 3940 4050
mp 89 3637 4051
intro 4052
gen 4053
mp 3642 3644 4054
intro 4055
dne 4056
mp 89 3637 4057
intro 4058
gen 4059
mp 2131 3640 4060
intro 4061
dne 4062
intro 4063
mp 3625 3639 4064
intro 4065
gen 4066
gen 4067
intro 4068
= 3652 260
imp 4070 89
all 4071
imp 4072 89
s 3525
+ 4074 1
= 4075 127
imp 4076 89
all 4077
imp 4078 89
imp 4079 1476
= 128 3525
imp 4081 89
all 4082
imp 4083 89
= 1786 3535
* 262 1167
= 184 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 318
all 4091
all 4092
s 3664
* 4094 5
s 4095
= 323 4096
imp 4097 89
all 4098
imp 4099 89
* 1 4096
+ 4101 260
= 17 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4100 4107
imp 4108 89
imp 4109 89
imp 4093 4110
imp 4111 89
imp 4112 89
imp 278 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 1838
imp 4122 89
imp 4123 89
imp 4085 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4084 4138
imp 4139 89
imp 4080 4140
imp 4141 89
imp 4142 4036
all 4143
all 4144
imp 4073 4145
= 59 353
imp 4147 89
all 4148
imp 4149 89
= 1 324
imp 2320 4151
imp 4150 4152
all 4153
imp 4154 89
imp 4009 4155
imp 4156 89
+ 353 1
= 4158 51
imp 4159 89
all 4160
imp 4161 89
imp 4162 1476
* 5 1167
s 4164
+ 4165 1
= 4166 304
imp 4167 89
all 4168
imp 4169 89
+ 309 4164
= 142 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 4170 4176
imp 4177 89
imp 298 4178
imp 1387 4179
all 4180
all 4181
imp 4182 1406
imp 4183 89
imp 4184 89
imp 278 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 2280
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
= 263 353
imp 4199 89
all 4200
imp 4201 89
* 353 1
= 4203 5
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 2290 4208
imp 4202 4209
imp 4210 89
imp 4198 4211
imp 4212 89
imp 4213 89
imp 2248 4214
imp 4215 89
imp 4216 89
imp 4163 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4157 4222
imp 4157 89
imp 4224 206
imp 4225 89
imp 4223 4226
imp 4227 89
imp 4228 206
imp 1859 4229
all 4230
all 4231
imp 919 4232
all 4233
spec 3504 127 3637
spec 4234 2058 4235
spec 4146 17 4236
mp 3949 4237 3637
spec 3945 5 4238
spec 3942 1 4239
mp 3584 4240 3637
mp 3617 4241 3637
intro 4242
intro 4243
gen 4244
gen 4245
intro 4246
gen 4247
gen 4248
mp 3624 4069 4249
intro 4250
mp 3494 3637 3637
intro 4252
intro 4253
mp 3496 3637 4254
intro 4255
dne 4256
mp 3493 4257 3637
mp 206 3637 4258
intro 4259
imp 1780 89
= 323 5
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
= 8 260
imp 4267 89
all 4268
imp 4269 89
imp 4266 4270
spec 255 127 3637
spec 4271 17 4272
mp 4261 4273 3637
= 400 327
imp 4275 89
all 4276
imp 4277 89
+ 332 127
= 17 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4278 4284
imp 4285 89
imp 4286 89
imp 321 4287
imp 4288 89
imp 4289 89
imp 278 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
spec 1050 142 3637
imp 429 89
all 4302
spec 1050 17 3637
= 59 279
imp 4305 89
all 4306
imp 4307 89
= 1 353
imp 2320 4309
imp 4308 4310
all 4311
imp 4312 89
imp 4202 4313
imp 4314 89
+ 279 1
= 4316 51
imp 4317 89
all 4318
imp 4319 89
= 260 0
imp 4320 4321
= 401 0
imp 4323 4321
* 5 1130
s 4325
+ 4326 1
= 4327 304
imp 4328 89
all 4329
imp 4330 89
+ 309 4325
= 142 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4331 4337
imp 4338 89
imp 298 4339
imp 1058 4340
all 4341
all 4342
= 400 1064
imp 4344 89
all 4345
imp 4346 89
+ 1069 127
= 17 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4347 4353
imp 4354 89
imp 4355 89
imp 4343 4356
imp 4357 89
imp 4358 89
imp 278 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
= 64 363
imp 4368 89
imp 4367 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
= 263 279
imp 4375 89
all 4376
imp 4377 89
imp 4323 89
* 279 1
= 4380 5
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4379 4385
imp 4378 4386
imp 4387 89
imp 4374 4388
imp 4389 89
imp 4390 89
imp 4324 4391
imp 4392 89
imp 4393 89
imp 4322 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4315 4399
imp 4315 89
imp 4401 1121
imp 4402 89
imp 4400 4403
imp 4404 89
= 59 1054
imp 4406 89
all 4407
imp 4408 89
= 1 279
imp 2320 4410
imp 4409 4411
all 4412
imp 4413 89
imp 4378 4414
imp 4415 89
+ 1054 1
= 4417 51
imp 4418 89
all 4419
imp 4420 89
imp 4421 1476
= 363 0
imp 4423 1476
v n16
* 5 4425
s 4426
+ 4427 1
= 4428 304
imp 4429 89
all 4430
imp 4431 89
+ 309 4426
= 142 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4432 4438
imp 4439 89
imp 298 4440
imp 1387 4441
all 4442
all 4443
imp 4444 1406
imp 4445 89
imp 4446 89
imp 278 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
= 64 324
imp 4456 89
imp 4455 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
= 263 1054
imp 4463 89
all 4464
imp 4465 89
imp 4423 89
* 1054 1
= 4468 5
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4467 4473
imp 4466 4474
imp 4475 89
imp 4462 4476
imp 4477 89
imp 4478 89
imp 4424 4479
imp 4480 89
imp 4481 89
imp 4422 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4416 4487
imp 4416 89
imp 4489 206
imp 4490 89
imp 4488 4491
imp 4492 89
imp 4493 206
= 4203 401
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 3854 89
= 324 0
imp 4501 1476
= 64 353
imp 4503 89
imp 2364 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4501 89
imp 4510 2381
imp 2375 4511
imp 4512 89
imp 4509 4513
imp 4514 89
imp 4515 89
imp 4502 4516
imp 4517 89
imp 4518 89
imp 2332 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 2327 4524
imp 4525 2399
imp 4526 89
imp 4527 206
all 4528
imp 4500 4529
spec 2911 260 3637
spec 4530 324 4531
= 4203 127
imp 4533 89
all 4534
imp 4535 89
+ 325 1
= 4537 324
imp 4538 89
all 4539
imp 4540 89
spec 196 363 3637
= 4158 324
imp 4543 89
all 4544
imp 4545 89
= 4537 353
imp 4547 89
all 4548
imp 4549 89
+ 1062 1
= 4551 279
imp 4552 89
all 4553
imp 4554 89
= 4316 5
imp 4556 89
all 4557
imp 4558 89
= 4551 5
imp 4560 89
all 4561
imp 4562 89
imp 4559 4563
imp 4555 4564
+ 1526 1
= 4566 17
imp 4567 89
all 4568
imp 4569 89
= 4566 5
imp 4571 89
all 4572
imp 4573 89
imp 123 4574
imp 4570 4575
all 4576
spec 140 364 3637
spec 4577 324 4578
spec 4565 363 4579
mp 4550 4580 3637
= 400 1493
imp 4582 89
all 4583
imp 4584 89
+ 1498 127
= 17 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4585 4591
imp 4592 89
imp 4593 89
imp 1490 4594
imp 4595 89
imp 4596 89
imp 278 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 4384
all 4606
imp 4607 4546
imp 4546 4607
imp 4609 89
imp 4608 4610
= 400 1178
imp 4612 89
all 4613
imp 4614 89
+ 1183 127
= 17 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4615 4621
imp 4622 89
imp 4623 89
imp 1174 4624
imp 4625 89
imp 4626 89
imp 278 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 2415
all 4636
= 8 353
imp 4638 89
all 4639
imp 4640 89
imp 4637 4641
imp 4641 4637
imp 4643 89
imp 4642 4644
imp 4645 89
imp 2943 4646
spec 3452 363 3637
spec 4647 324 4648
mp 4315 4649 3637
mp 4608 3637 3637
intro 4651
intro 4652
mp 4611 4650 4653
intro 4654
dne 4655
+ 402 1
= 4657 1493
imp 4658 89
all 4659
imp 4660 89
+ 1498 401
= 17 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4661 4667
imp 4668 89
imp 4669 89
imp 1490 4670
imp 4671 89
imp 4672 89
imp 278 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
= 1116 1178
imp 4682 89
all 4683
imp 4684 89
+ 1183 363
= 17 4686
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 4685 4691
imp 4692 89
imp 4693 89
imp 1174 4694
imp 4695 89
imp 4696 89
imp 278 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
= 142 1
imp 4635 4706
imp 4705 4707
= 362 1141
imp 4709 89
all 4710
imp 4711 89
+ 1146 142
= 17 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4712 4718
imp 4719 89
imp 4720 89
imp 1137 4721
imp 4722 89
imp 4723 89
imp 278 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
= 400 1141
imp 4733 89
all 4734
imp 4735 89
+ 1146 127
= 17 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4736 4742
imp 4743 89
imp 4744 89
imp 1137 4745
imp 4746 89
imp 4747 89
imp 278 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 119
imp 4732 4757
all 4758
spec 1456 324 3637
spec 4759 127 4760
spec 4708 1 4761
mp 4681 4762 3637
mp 4605 4763 3637
subst 4472 127 1 4764 3637
intro 4765
gen 4766
mp 4607 4656 4767
mp 4546 4581 4768
mp 4541 4542 4769
intro 4770
= 4380 363
imp 4772 89
all 4773
imp 4774 89
imp 3911 4384
imp 4775 4776
= 4468 17
imp 4778 89
all 4779
imp 4780 89
imp 2415 4472
imp 4781 4782
all 4783
spec 2419 324 3637
spec 4784 260 4785
spec 4777 17 4786
mp 4498 4787 3637
* 260 59
= 4789 17
spec 2838 59 3637
* 401 69
= 4792 1
= 4537 363
imp 4794 89
all 4795
imp 4796 89
imp 4797 4321
= 3862 324
imp 4799 89
all 4800
imp 4801 89
+ 279 127
= 4803 1054
= 184 4425
imp 4805 89
all 4806
imp 4807 89
imp 4808 318
all 4809
all 4810
s 1167
* 4812 5
s 4813
= 323 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 260
= 17 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
imp 4827 89
imp 4811 4828
imp 4829 89
imp 4830 89
imp 278 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
* 59 353
= 4840 17
imp 4841 89
imp 429 4842
imp 4843 89
imp 4844 89
imp 4732 4845
imp 4846 89
imp 4847 89
imp 4839 4848
imp 4849 89
imp 4850 89
imp 4804 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4802 4865
imp 4866 89
imp 4798 4867
imp 4868 89
= 4551 324
imp 4870 89
all 4871
imp 4872 89
imp 4873 4323
= 3965 353
imp 4875 89
all 4876
imp 4877 89
+ 1054 127
= 4879 1175
v n17
= 184 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 318
all 4886
all 4887
s 1130
* 4889 5
s 4890
= 323 4891
imp 4892 89
all 4893
imp 4894 89
* 1 4891
+ 4896 260
= 17 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4895 4902
imp 4903 89
imp 4904 89
imp 4888 4905
imp 4906 89
imp 4907 89
imp 278 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
= 362 4814
imp 4917 89
all 4918
imp 4919 89
+ 4819 142
= 17 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4920 4926
imp 4927 89
imp 4928 89
imp 4811 4929
imp 4930 89
imp 4931 89
imp 278 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
* 59 279
= 4941 17
imp 4942 89
imp 429 4943
imp 4944 89
imp 4945 89
imp 4940 4946
imp 4947 89
imp 4948 89
imp 4916 4949
imp 4950 89
imp 4951 89
imp 4880 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4878 4966
imp 4967 89
imp 4874 4968
imp 4969 89
+ 363 142
= 4971 324
imp 360 2657
imp 4973 89
imp 4974 89
imp 278 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
* 70 401
= 4984 127
imp 4983 4985
imp 1811 4986
imp 4681 4987
imp 4972 4988
imp 4970 4989
= 4566 353
imp 4991 89
all 4992
imp 4993 89
imp 4994 4423
= 4158 279
imp 4996 89
all 4997
imp 4998 89
+ 1175 127
= 5000 1138
v n18
= 184 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 318
all 5007
all 5008
s 4425
* 5010 5
s 5011
= 323 5012
imp 5013 89
all 5014
imp 5015 89
* 1 5012
+ 5017 260
= 17 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5016 5023
imp 5024 89
imp 5025 89
imp 5009 5026
imp 5027 89
imp 5028 89
imp 278 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
= 362 4891
imp 5038 89
all 5039
imp 5040 89
+ 4896 142
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 89
imp 4888 5050
imp 5051 89
imp 5052 89
imp 278 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
* 59 1054
= 5062 17
imp 5063 89
imp 429 5064
imp 5065 89
imp 5066 89
imp 5061 5067
imp 5068 89
imp 5069 89
imp 5037 5070
imp 5071 89
imp 5072 89
imp 5001 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 4999 5087
imp 5088 89
imp 4995 5089
imp 5090 89
+ 324 260
= 5092 353
* 59 363
= 5094 142
imp 4298 5095
imp 3826 5096
imp 4705 5097
imp 5093 5098
imp 5091 5099
all 5100
+ 1491 1
= 5102 279
imp 5103 89
all 5104
imp 5105 89
imp 5106 4501
= 4316 1054
imp 5108 89
all 5109
imp 5110 89
+ 1138 127
= 5112 1167
v n19
= 184 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 318
all 5119
all 5120
s 4881
* 5122 5
s 5123
= 323 5124
imp 5125 89
all 5126
imp 5127 89
* 1 5124
+ 5129 260
= 17 5130
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 5128 5135
imp 5136 89
imp 5137 89
imp 5121 5138
imp 5139 89
imp 5140 89
imp 278 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
= 362 5012
imp 5150 89
all 5151
imp 5152 89
+ 5017 142
= 17 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5153 5159
imp 5160 89
imp 5161 89
imp 5009 5162
imp 5163 89
imp 5164 89
imp 278 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
* 59 1175
= 5174 17
imp 5175 89
imp 429 5176
imp 5177 89
imp 5178 89
imp 5173 5179
imp 5180 89
imp 5181 89
imp 5149 5182
imp 5183 89
imp 5184 89
imp 5113 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5111 5199
imp 5200 89
imp 5107 5201
imp 5202 89
+ 353 401
= 5204 279
imp 1061 4356
imp 5206 89
imp 5207 89
imp 278 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 1205
imp 1203 5217
imp 1166 5218
imp 5205 5219
imp 5203 5220
all 5221
all 5222
+ 1176 1
= 5224 1054
imp 5225 89
all 5226
imp 5227 89
= 353 0
imp 5228 5229
= 4417 1175
imp 5231 89
all 5232
imp 5233 89
+ 1167 127
= 5235 1130
v n20
= 184 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 318
all 5242
all 5243
s 5002
* 5245 5
s 5246
= 323 5247
imp 5248 89
all 5249
imp 5250 89
* 1 5247
+ 5252 260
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
imp 278 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
= 362 5124
imp 5273 89
all 5274
imp 5275 89
+ 5129 142
= 17 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5276 5282
imp 5283 89
imp 5284 89
imp 5121 5285
imp 5286 89
imp 5287 89
imp 278 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
* 59 1138
= 5297 17
imp 5298 89
imp 429 5299
imp 5300 89
imp 5301 89
imp 5296 5302
imp 5303 89
imp 5304 89
imp 5272 5305
imp 5306 89
imp 5307 89
imp 5236 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5234 5322
imp 5323 89
imp 5230 5324
imp 5325 89
imp 429 4841
imp 4732 5327
imp 4839 5328
imp 4804 5329
imp 5326 5330
all 5331
all 5332
all 5333
+ 1139 1
= 5335 1175
imp 5336 89
all 5337
imp 5338 89
imp 5339 1121
+ 1175 1
= 5341 1138
imp 5342 89
all 5343
imp 5344 89
+ 1130 127
= 5346 4425
v n21
= 184 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 318
all 5353
all 5354
s 5114
* 5356 5
s 5357
= 323 5358
imp 5359 89
all 5360
imp 5361 89
* 1 5358
+ 5363 260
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
imp 278 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
= 362 5247
imp 5384 89
all 5385
imp 5386 89
+ 5252 142
= 17 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
imp 5387 5393
imp 5394 89
imp 5395 89
imp 5244 5396
imp 5397 89
imp 5398 89
imp 278 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 1209
imp 5408 89
imp 5409 89
imp 5383 5410
imp 5411 89
imp 5412 89
imp 5347 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5345 5427
imp 5428 89
imp 5340 5429
imp 5430 89
imp 4940 1458
imp 4916 5432
imp 4880 5433
imp 5431 5434
all 5435
all 5436
all 5437
all 5438
+ 4812 1
= 5440 401
imp 5441 89
all 5442
imp 5443 89
imp 5444 1121
= 1123 1167
imp 5446 89
all 5447
imp 5448 89
= 1128 4881
v n22
= 184 5451
imp 5452 89
all 5453
imp 5454 89
imp 5455 318
all 5456
all 5457
s 5237
* 5459 5
s 5460
= 323 5461
imp 5462 89
all 5463
imp 5464 89
* 1 5461
+ 5466 260
= 17 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5465 5472
imp 5473 89
imp 5474 89
imp 5458 5475
imp 5476 89
imp 5477 89
imp 278 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 1212
imp 5487 89
imp 5488 89
imp 5450 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5449 5503
imp 5504 89
imp 5445 5505
imp 5506 89
= 1052 1138
imp 5037 1459
imp 5508 5509
imp 5507 5510
all 5511
all 5512
all 5513
all 5514
all 5515
spec 1468 363 3637
spec 5516 401 5517
spec 5439 260 5518
spec 5334 127 5519
spec 5223 17 5520
spec 5101 5 5521
spec 4990 1 5522
mp 4869 5523 3637
mp 1787 5524 3637
mp 1811 5525 3637
mp 1835 5526 3637
mp 429 5527 3637
* 1 2134
* 69 401
= 1 5530
= 5530 1
* 64 260
* 5 17
* 5534 1
* 5 70
= 5535 5536
spec 86 1 3637
spec 85 5 5538
spec 5537 260 5539
* 1 401
= 5530 5541
= 70 2710
spec 66 5 3637
spec 5543 1 5544
refl 1554
law 5546
subst 5542 59 64 5545 5547
subst 5532 5533 5529 5540 5548
subst 5531 1554 5529 5549 5547
* 260 64
* 401 5534
= 5552 1
* 1 3061
* 401 17
* 5 5555
= 5556 59
= 2836 5541
spec 66 260 3637
spec 5558 5 5559
refl 5554
law 5561
subst 5557 3061 2134 5560 5562
* 1 260
* 5564 5
* 2421 1
* 5 2836
= 5566 5567
spec 85 260 5538
spec 5568 5 5569
* 2636 5
* 401 5
* 5572 17
= 5573 2710
spec 5558 1 5559
refl 5571
law 5576
subst 5574 2636 5564 5575 5577
= 1 5573
* 5572 1
* 401 59
= 5580 5581
* 363 5
* 5583 1
* 363 59
= 5584 5585
all 5586
spec 86 260 3637
spec 5587 1 5588
spec 5582 5 5589
subst 5579 5571 5551 5590 5577
subst 5553 5571 5565 5578 5591
subst 5553 5565 5554 5570 5592
subst 5553 5554 5529 5563 5593
= 4792 2836
refl 4789
law 5596
subst 5595 59 64 5545 5597
subst 4793 5551 5529 5594 5598
subst 4793 5529 1554 5550 5599
subst 4793 1554 17 5528 5600
mp 4790 4791 5601
intro 5602
mp 2840 4788 5603
mp 4536 4771 5604
intro 5605
mp 4499 4532 5606
spec 4494 142 5607
mp 4405 5608 3637
mp 1121 3637 5609
intro 5610
gen 5611
mp 4303 4304 5612
intro 5613
dne 5614
mp 2333 3637 5615
intro 5616
gen 5617
mp 4300 4301 5618
intro 5619
dne 5620
mp 2247 3637 5621
intro 5622
gen 5623
mp 4300 4301 5624
intro 5625
dne 5626
mp 1476 3637 5627
intro 5628
gen 5629
mp 1784 4274 5630
intro 5631
dne 5632
mp 206 3637 5633
intro 5634
imp 2868 2761
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 2767 2880
imp 2834 5641
imp 5642 89
imp 5640 5643
imp 5644 89
imp 5645 89
imp 2759 5646
imp 5647 89
imp 5648 89
imp 2853 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 3472 5654
imp 5655 3495
imp 5656 89
imp 3897 2761
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 2767 3912
imp 3906 5663
imp 5664 89
imp 5662 5665
imp 5666 89
imp 5667 89
imp 2759 5668
imp 5669 89
imp 5670 89
imp 3867 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 3861 5676
imp 5677 3930
imp 5678 89
imp 5679 206
spec 3464 142 3637
spec 5680 1 5681
imp 3866 2247
imp 1476 2247
imp 395 3883
all 5685
all 5686
imp 5687 418
imp 5688 89
imp 5689 89
imp 278 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
= 64 17
imp 5699 89
imp 5698 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 1476 89
imp 5706 3912
imp 3906 5707
imp 5708 89
imp 5705 5709
imp 5710 89
imp 5711 89
imp 5684 5712
imp 5713 89
imp 5714 89
imp 5683 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 3861 5720
imp 3928 1476
imp 5722 89
imp 5721 5723
imp 5724 89
imp 1475 206
imp 1553 1633
imp 5727 89
imp 5728 89
imp 1518 5729
imp 5730 89
imp 5731 89
imp 1483 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 1481 5746
imp 5747 89
imp 5726 5748
imp 5749 89
imp 5750 206
imp 1475 5751
= 4657 17
imp 5753 89
all 5754
imp 5755 89
imp 5756 206
= 25 401
imp 5758 89
all 5759
imp 5760 89
= 1052 353
= 323 1178
imp 5763 89
all 5764
imp 5765 89
+ 1183 260
= 17 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5766 5772
imp 5773 89
imp 5774 89
imp 1174 5775
imp 5776 89
imp 5777 89
imp 278 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 1750
imp 5787 89
imp 5788 89
imp 5762 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5761 5803
imp 5804 89
imp 5757 5805
imp 5806 89
imp 5807 206
imp 5756 5808
all 5809
spec 1775 127 3637
spec 5810 17 5811
spec 5752 5 5812
mp 1780 5813 3637
mp 1859 5814 3637
subst 5725 5 0 5815 3637
mp 5657 5682 5816
mp 206 3637 5817
intro 5818
mp 4261 5635 5819
intro 5820
dne 5821
mp 206 3637 5822
intro 5823
mp 3493 4260 5824
intro 5825
dne 5826
intro 5827
intro 5828
gen 5829
gen 5830
intro 5831
gen 5832
gen 5833
gen 5834
mp 3505 4251 5835
intro 5836
mp 2398 3637 3637
intro 5838
intro 5839
mp 3461 3637 5840
intro 5841
dne 5842
mp 2397 5843 3637
mp 206 3637 5844
intro 5845
imp 2278 2761
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 2767 2296
imp 2289 5852
imp 5853 89
imp 5851 5854
imp 5855 89
imp 5856 89
imp 2759 5857
imp 5858 89
imp 5859 89
imp 2246 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 206
spec 3458 5 3637
spec 5866 1 5867
mp 3460 3637 3637
intro 5869
intro 5870
mp 3461 3637 5871
intro 5872
dne 5873
mp 2327 5874 3637
mp 3456 5868 5875
mp 206 3637 5876
intro 5877
mp 2397 5846 5878
intro 5879
dne 5880
intro 5881
gen 5882
gen 5883
mp 3465 5837 5884
intro 5885
imp 2245 2247
imp 257 2247
imp 2557 418
imp 5889 89
imp 5890 89
imp 278 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 2761
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 5854
imp 5905 89
imp 5906 89
imp 5888 5907
imp 5908 89
imp 5909 89
imp 5887 5910
imp 5911 89
imp 5912 2247
imp 2633 2761
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 2767 2641
imp 2603 5919
imp 5920 89
imp 5918 5921
imp 5922 89
imp 5923 89
imp 2759 5924
imp 5925 89
imp 5926 89
imp 3592 5927
imp 5928 89
imp 5929 1476
all 5930
spec 2781 17 3637
spec 5931 5 5932
spec 5913 1 5933
mp 2778 5934 3637
mp 1476 3637 5935
intro 5936
gen 5937
mp 3455 3637 5938
intro 5939
dne 5940
intro 5941
gen 5942
gen 5943
mp 3459 5886 5944
intro 5945
imp 1417 89
all 5947
spec 1050 5 3637
imp 2380 1785
imp 429 5950
imp 2295 2674
imp 1006 5952
all 5953
spec 3382 5 3637
mp 2327 5955 3637
spec 5954 17 5956
spec 5951 1 5957
mp 1417 5958 3637
imp 429 2380
spec 5960 1 3637
mp 1417 5961 3637
mp 2415 5959 5962
mp 624 3637 5963
intro 5964
gen 5965
mp 5948 5949 5966
intro 5967
dne 5968
intro 5969
mp 3446 3637 5970
imp 1006 2295
all 5972
imp 136 5973
imp 738 5974
spec 3443 5 3637
spec 5975 17 5976
= 482 262
imp 5978 89
all 5979
imp 5980 89
imp 2936 495
imp 5981 5982
imp 123 495
imp 491 5984
all 5985
spec 140 51 3637
spec 5986 262 5987
spec 5983 5 5988
spec 117 51 3637
mp 5981 5989 5990
mp 2319 3637 3637
intro 5992
intro 5993
mp 2326 3637 5994
intro 5995
dne 5996
mp 2319 5991 5997
mp 491 5977 5998
mp 624 5999 3637
spec 5960 1 6000
mp 1417 6001 3637
intro 6002
gen 6003
intro 6004
mp 3447 5971 6005
intro 6006
intro 6007
gen 6008
gen 6009
mp 3453 5946 6010
intro 6011
= 2291 17
imp 6013 89
all 6014
imp 6015 89
imp 2415 2640
imp 2721 6017
= 2836 17
imp 6019 89
all 6020
imp 6021 89
imp 2415 2879
imp 6022 6023
all 6024
spec 2419 127 3637
spec 6025 1 6026
spec 6018 5 6027
= 482 260
imp 6029 89
all 6030
imp 6031 89
imp 4983 2640
imp 6032 6033
spec 3386 127 3637
spec 6034 1 6035
mp 609 6036 3637
mp 429 6037 3637
mp 2295 6028 6038
imp 429 2415
imp 391 6040
imp 4983 2415
imp 1113 6042
all 6043
= 2689 5
imp 6045 89
all 6046
imp 6047 89
imp 1835 3432
all 6049
all 6050
imp 6048 6051
spec 3437 127 3637
spec 6052 17 6053
mp 147 6054 3637
spec 6044 1 6055
spec 6041 5 6056
mp 429 6057 3637
mp 1452 6058 3637
mp 534 6039 6059
mp 6016 3637 6060
intro 6061
gen 6062
mp 4303 4304 6063
intro 6064
dne 6065
intro 6066
gen 6067
intro 6068
intro 6069
gen 6070
gen 6071
mp 3444 6012 6072
intro 6073
+ 353 260
= 184 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 318
all 6080
all 6081
s 1482
* 6083 5
s 6084
= 362 6085
imp 6086 89
all 6087
imp 6088 89
* 1 6085
+ 6090 142
= 17 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6089 6096
imp 6097 89
imp 6098 89
imp 6082 6099
imp 6100 89
imp 6101 89
imp 278 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
+ 279 401
= 184 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 318
all 6116
all 6117
+ 324 142
s 6119
* 6120 5
s 6121
= 400 6122
imp 6123 89
all 6124
imp 6125 89
* 1 6122
+ 6127 127
= 17 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6126 6133
imp 6134 89
imp 6135 89
imp 6118 6136
imp 6137 89
imp 6138 89
imp 278 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 2295
+ 1054 401
= 184 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 318
all 6154
all 6155
+ 353 142
s 6157
* 6158 5
s 6159
= 400 6160
imp 6161 89
all 6162
imp 6163 89
* 1 6160
+ 6165 127
= 17 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6164 6171
imp 6172 89
imp 6173 89
imp 6156 6174
imp 6175 89
imp 6176 89
imp 278 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 2640
all 6186
+ 1175 401
= 184 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 318
all 6193
all 6194
+ 279 142
s 6196
* 6197 5
s 6198
= 400 6199
imp 6200 89
all 6201
imp 6202 89
* 1 6199
+ 6204 127
= 17 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6203 6210
imp 6211 89
imp 6212 89
imp 6195 6213
imp 6214 89
imp 6215 89
imp 278 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 2380
all 6225
all 6226
imp 4298 6227
spec 3419 142 3637
spec 6228 17 6229
mp 1277 6230 3637
spec 6187 1 6231
spec 6148 5 6232
imp 756 318
all 6234
all 6235
* 399 5
s 6237
= 323 6238
imp 6239 89
all 6240
imp 6241 89
* 1 6238
+ 6243 260
= 17 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6242 6249
imp 6250 89
imp 6251 89
imp 6236 6252
imp 6253 89
imp 6254 89
imp 278 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
= 1 720
refl 143
law 6265
subst 6264 143 127 3637 6266
subst 6263 127 143 6267 3637
mp 6110 6233 6268
mp 508 3637 6269
intro 6270
gen 6271
mp 146 3637 6272
intro 6273
dne 6274
intro 6275
intro 6276
gen 6277
gen 6278
intro 6279
gen 6280
gen 6281
mp 3438 6074 6282
intro 6283
+ 324 402
= 184 6285
imp 6286 89
all 6287
imp 6288 89
imp 6289 318
all 6290
all 6291
+ 401 361
s 6293
* 6294 5
s 6295
= 400 6296
imp 6297 89
all 6298
imp 6299 89
* 1 6296
+ 6301 127
= 17 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6300 6307
imp 6308 89
imp 6309 89
imp 6292 6310
imp 6311 89
imp 6312 89
imp 278 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 2380
all 6322
imp 3416 6323
all 6324
+ 363 0
= 184 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 318
all 6331
all 6332
+ 260 0
s 6334
* 6335 5
s 6336
= 400 6337
imp 6338 89
all 6339
imp 6340 89
* 1 6337
+ 6342 127
= 17 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6341 6348
imp 6349 89
imp 6350 89
imp 6333 6351
imp 6352 89
imp 6353 89
imp 278 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 2415
all 6363
ind 3416
imp 3202 2380
spec 3329 5 3637
spec 6366 1 6367
= 323 404
imp 6369 89
all 6370
imp 6371 89
+ 409 260
= 17 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 6372 6378
imp 6379 89
imp 6380 89
imp 398 6381
imp 6382 89
imp 6383 89
imp 278 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 429 3202
imp 6392 6393
imp 4983 119
imp 391 6395
all 6396
spec 1456 17 3637
spec 6397 5 6398
spec 6394 1 6399
mp 1452 6400 3637
= 362 6238
imp 6402 89
all 6403
imp 6404 89
+ 6243 142
= 17 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 6405 6411
imp 6412 89
imp 6413 89
imp 6236 6414
imp 6415 89
imp 6416 89
imp 278 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
+ 17 0
add0 17
law 6427
subst 6425 6426 17 6428 3637
mp 1417 6401 6429
mp 119 6368 6430
intro 6431
gen 6432
mp 6364 6365 6433
+ 353 363
= 184 6435
imp 6436 89
all 6437
imp 6438 89
imp 6439 318
all 6440
all 6441
+ 363 260
s 6443
* 6444 5
s 6445
= 400 6446
imp 6447 89
all 6448
imp 6449 89
* 1 6446
+ 6451 127
= 17 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6450 6457
imp 6458 89
imp 6459 89
imp 6442 6460
imp 6461 89
imp 6462 89
imp 278 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
s 148
* 6472 1
= 5 6473
imp 6474 89
imp 6471 6475
imp 6476 89
imp 6477 89
all 6478
s 2508
= 184 6480
imp 6481 89
all 6482
imp 6483 89
imp 6484 318
all 6485
all 6486
s 2520
* 6488 5
s 6489
= 400 6490
imp 6491 89
all 6492
imp 6493 89
* 1 6490
+ 6495 127
= 17 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 6494 6501
imp 6502 89
imp 6503 89
imp 6487 6504
imp 6505 89
imp 6506 89
imp 278 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
s 6435
= 184 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 318
all 6521
all 6522
s 6444
* 6524 5
s 6525
= 400 6526
imp 6527 89
all 6528
imp 6529 89
* 1 6526
+ 6531 127
= 17 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6530 6537
imp 6538 89
imp 6539 89
imp 6523 6540
imp 6541 89
imp 6542 89
imp 278 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
+ 279 324
= 184 6552
imp 6553 89
all 6554
imp 6555 89
imp 6556 318
all 6557
all 6558
* 6480 5
s 6560
= 400 6561
imp 6562 89
all 6563
imp 6564 89
* 1 6561
+ 6566 127
= 17 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6565 6572
imp 6573 89
imp 6574 89
imp 6559 6575
imp 6576 89
imp 6577 89
imp 278 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
s 1052
* 6587 1
= 5 6588
imp 6589 89
imp 6586 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6551 6595
spec 1427 150 3637
spec 6596 1 6597
+ 127 6
s 150
+ 142 183
= 6601 1
+ 5 127
+ 51 6603
= 1 6472
= 6472 1
+ 6603 51
+ 17 142
+ 6608 51
= 6609 1
+ 51 127
+ 5 6611
+ 17 482
+ 51 25
= 6613 6614
+ 127 8
+ 5 128
= 6616 6617
all 6618
spec 34 5 3637
spec 6619 51 6620
spec 6615 127 6621
+ 127 51
+ 5 6623
+ 142 51
+ 17 6625
= 6626 25
+ 1 142
= 143 6628
spec 15 127 3637
spec 6629 51 6630
refl 6624
law 6632
subst 6627 6623 6611 6631 6633
+ 6608 1
+ 17 143
= 6635 6636
= 174 6616
all 6638
spec 23 5 3637
spec 6639 127 6640
spec 6637 51 6641
subst 6610 6624 6612 6634 6642
subst 6610 6612 6604 6622 6643
s 6603
= 1 6609
+ 6603 0
s 6647
+ 6608 0
s 6649
= 6650 208
add0 6603
law 6652
refl 6648
law 6654
subst 6651 6647 6603 6653 6655
addS 6603 0
law 6657
subst 6610 6648 6645 6656 6658
refl 6607
law 6660
subst 6646 6607 6645 6659 6661
= 6472 208
spec 6629 5 6630
refl 6600
law 6665
subst 6663 150 6603 6664 6666
subst 6606 6645 6607 6662 6667
subst 6606 6607 6604 6644 6668
subst 6605 6600 6604 6669 6666
+ 51 5
+ 127 6671
+ 51 17
+ 142 6673
= 6674 1
+ 51 150
+ 51 148
= 6677 482
refl 6676
law 6679
subst 6678 150 6603 6664 6680
+ 142 482
+ 51 143
= 6682 6683
+ 260 8
+ 5 2689
= 6685 6686
all 6687
spec 34 127 3637
spec 6688 51 6689
spec 6684 5 6690
subst 6675 6676 6604 6681 6691
= 6601 143
= 183 1
+ 5 51
= 25 42
spec 15 5 3637
spec 6696 51 6697
+ 17 51
= 1 6699
= 6699 1
+ 5 0
s 6702
s 6426
= 6704 208
add0 5
law 6706
refl 6703
law 6708
subst 6705 6702 5 6707 6709
addS 5 0
law 6711
subst 6701 6703 6 6710 6712
refl 6695
law 6714
subst 6700 6695 6 6713 6715
subst 6694 6695 6671 6698 6716
refl 6599
law 6718
subst 6693 6 6671 6717 6719
subst 6602 6672 6604 6692 6720
subst 6602 6604 6600 6670 6721
subst 6425 6599 6600 6722 3637
mp 6515 6598 6723
refl 5
law 6725
subst 2321 5 6473 3637 6726
* 1 6472
* 5 6587
= 6729 1
* 1 142
+ 2710 6731
+ 1 6732
* 6587 5
= 1 6734
= 6734 1
+ 51 6608
* 6737 1
+ 127 260
+ 51 6739
* 6740 5
= 6741 1
* 6608 1
+ 55 6743
* 6739 5
+ 264 6745
= 6746 1
+ 1 6743
+ 5 6745
= 6749 8
= 6745 1
+ 70 2291
+ 163 3061
= 6753 1
+ 2710 2291
* 5 127
+ 6756 3061
+ 6756 1
= 6757 6758
= 2636 5564
spec 66 142 3637
spec 6760 1 6761
refl 6755
law 6763
subst 6759 2291 6731 6762 6764
+ 1 3061
= 6753 6766
= 504 2465
spec 66 17 3637
spec 6768 1 6769
refl 6752
law 6771
subst 6767 70 2710 6770 6772
subst 6754 6755 6732 6765 6773
* 6739 1
+ 504 2636
= 6775 6776
+ 142 5
* 6778 1
+ 2291 59
= 6779 6780
all 6781
spec 80 17 3637
spec 6782 142 6783
spec 6777 1 6784
subst 6751 6752 6732 6774 6785
refl 6748
law 6787
subst 6750 6743 6732 6786 6788
+ 1 6745
= 6746 6790
spec 56 1 3637
refl 6744
law 6793
subst 6791 55 1 6792 6794
subst 6747 6748 6733 6789 6795
* 6740 1
+ 55 6775
= 6797 6798
* 6671 1
+ 55 59
= 6800 6801
all 6802
spec 80 51 3637
spec 6803 6608 6804
spec 6799 1 6805
subst 6742 6744 6733 6796 6806
= 6734 64
= 6587 1
+ 6739 51
= 6810 1
+ 51 142
+ 17 6812
+ 127 482
+ 51 128
= 6814 6815
+ 142 8
+ 5 143
= 6817 6818
all 6819
spec 34 17 3637
spec 6820 51 6821
spec 6816 142 6822
+ 260 51
+ 127 6824
= 6825 128
+ 1 260
= 2689 6827
spec 15 142 3637
spec 6828 51 6829
refl 6626
law 6831
subst 6826 6625 6812 6830 6832
+ 6739 1
+ 127 2689
= 6834 6835
+ 6778 1
= 6837 6817
all 6838
spec 23 17 3637
spec 6839 142 6840
spec 6836 51 6841
subst 6811 6626 6813 6833 6842
subst 6811 6813 6737 6823 6843
s 6608
= 1 6810
+ 6739 0
s 6847
= 6848 208
add0 6608
law 6850
refl 6650
law 6852
subst 6849 6649 6608 6851 6853
addS 6608 0
law 6855
subst 6811 6650 6845 6854 6856
refl 6609
law 6858
subst 6846 6609 6845 6857 6859
= 6587 208
spec 6828 17 6829
refl 6472
law 6863
subst 6861 148 6608 6862 6864
subst 6809 6845 6609 6860 6865
subst 6809 6609 6737 6844 6866
refl 6473
law 6868
subst 6808 6472 6737 6867 6869
subst 6736 6738 6733 6807 6870
subst 6735 6473 6733 6871 6869
* 1 6737
* 5 6740
= 6874 1
* 1 6608
+ 52 6876
* 5 51
* 5 6739
+ 6878 6879
= 6880 1
+ 1 6876
+ 5 6879
= 6883 8
* 5 128
+ 6756 59
= 6885 6886
spec 74 1 3637
spec 73 17 6888
spec 6887 142 6889
refl 6882
law 6891
subst 6884 6876 6732 6890 6892
+ 1 6879
= 6880 6894
spec 53 1 3637
refl 6877
law 6897
subst 6895 52 1 6896 6898
subst 6881 6882 6733 6893 6899
* 5 482
+ 6878 59
= 6901 6902
spec 73 51 6888
spec 6903 6608 6904
subst 6875 6877 6733 6900 6905
= 6729 59
refl 6728
law 6908
subst 6907 6472 6737 6867 6909
subst 6730 6873 6733 6906 6910
subst 6730 6733 6473 6872 6911
= 2636 69
imp 6913 89
all 6914
imp 6915 89
imp 2721 6916
= 2836 69
imp 6918 89
all 6919
imp 6920 89
imp 6022 6921
all 6922
spec 515 127 3637
spec 6923 1 6924
spec 6917 6472 6925
imp 6586 2640
spec 6927 1 3637
mp 6471 6928 3637
mp 2295 6926 6929
subst 2640 6728 6473 6912 6930
subst 2640 6473 5 6727 6931
intro 6932
mp 6474 3637 3637
intro 6934
intro 6935
mp 6476 3637 6936
intro 6937
dne 6938
mp 6474 6933 6939
intro 6940
mp 6471 3637 3637
intro 6942
intro 6943
mp 6476 3637 6944
intro 6945
dne 6946
mp 6471 6941 6947
intro 6948
mp 6477 6949 3637
mp 6016 3637 6950
intro 6951
gen 6952
mp 6479 6724 6953
intro 6954
dne 6955
intro 6956
gen 6957
intro 6958
gen 6959
mp 6325 6434 6960
intro 6961
gen 6962
gen 6963
mp 3420 6284 6964
intro 6965
= 17 208
imp 6967 89
all 6968
spec 587 5 3637
mp 491 6970 3637
= 17 58
imp 6972 89
imp 1006 6973
imp 6974 89
imp 6975 89
all 6976
= 184 322
imp 6978 89
all 6979
imp 6980 89
imp 6981 318
all 6982
all 6983
s 399
* 6985 5
s 6986
= 362 6987
imp 6988 89
all 6989
imp 6990 89
* 1 6987
+ 6992 142
= 17 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 6991 6998
imp 6999 89
imp 7000 89
imp 6984 7001
imp 7002 89
imp 7003 89
imp 278 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
spec 1427 1 3637
spec 1426 5 7013
subst 6263 17 208 3637 3637
mp 7012 7014 7015
spec 3117 1 3637
= 3093 1
refl 17
law 7019
subst 2976 17 58 3637 7020
= 3093 64
refl 504
law 7023
subst 7022 127 6 3637 7024
subst 7018 58 17 7021 7025
mp 505 7017 7026
intro 7027
intro 7028
mp 6972 3637 3637
intro 7030
intro 7031
mp 6974 3637 7032
intro 7033
dne 7034
mp 6972 7029 7035
intro 7036
mp 1006 3637 3637
intro 7038
intro 7039
mp 6974 3637 7040
intro 7041
dne 7042
mp 1006 7037 7043
intro 7044
mp 6975 7045 3637
mp 3119 3637 7046
intro 7047
gen 7048
mp 6977 7016 7049
intro 7050
dne 7051
mp 508 3637 7052
intro 7053
gen 7054
mp 6969 6971 7055
intro 7056
dne 7057
intro 7058
intro 7059
gen 7060
gen 7061
mp 3387 6966 7062
intro 7063
= 128 183
imp 7065 89
all 7066
imp 7067 89
imp 2380 7068
imp 1383 7069
all 7070
imp 3380 7071
all 7072
= 25 0
imp 7074 89
all 7075
imp 7076 89
imp 2415 7077
imp 1356 7078
all 7079
ind 3380
= 70 51
imp 7082 89
all 7083
imp 7084 89
spec 2945 5 3637
mp 2327 7086 3637
spec 1358 1 3637
mp 1356 7088 3637
subst 2380 1 51 7089 3637
mp 7085 7087 7090
intro 7091
dne 7092
intro 7093
intro 7094
gen 7095
mp 7080 7081 7096
= 184 364
imp 7098 89
all 7099
imp 7100 89
imp 7101 318
all 7102
all 7103
* 1658 5
s 7105
= 400 7106
imp 7107 89
all 7108
imp 7109 89
* 1 7106
+ 7111 127
= 17 7112
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 7110 7117
imp 7118 89
imp 7119 89
imp 7104 7120
imp 7121 89
imp 7122 89
imp 278 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
= 5 553
imp 7132 89
imp 429 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7131 7138
spec 1427 5 3637
spec 7139 1 7140
mp 1383 7141 3637
= 143 399
imp 7143 89
all 7144
imp 7145 89
= 2291 399
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
= 128 399
imp 7152 89
all 7153
imp 7154 89
= 2689 142
imp 7156 89
all 7157
imp 7158 89
imp 872 6048
imp 7159 7160
= 1123 17
imp 7162 89
all 7163
imp 7164 89
= 1123 5
imp 7166 89
all 7167
imp 7168 89
imp 123 7169
imp 7165 7170
all 7171
spec 140 127 3637
spec 7172 17 7173
spec 7161 183 7174
imp 2640 7159
imp 429 7176
spec 7177 1 3637
mp 1417 7178 3637
= 2291 6237
imp 7180 89
all 7181
imp 7182 89
imp 7183 2295
imp 2295 7183
imp 7185 89
imp 7184 7186
= 59 361
imp 7188 89
all 7189
imp 7190 89
imp 7191 1357
imp 617 7192
all 7193
= 59 322
imp 7195 89
all 7196
imp 7197 89
imp 7198 1357
imp 534 7199
all 7200
* 361 17
= 59 7202
imp 7203 89
all 7204
imp 7205 89
imp 7206 534
imp 534 7206
imp 7208 89
imp 7207 7209
imp 7210 89
imp 7201 7211
= 59 402
imp 7213 89
all 7214
imp 7215 89
imp 7216 1357
imp 534 7217
all 7218
* 322 17
= 59 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 534
imp 534 7224
imp 7226 89
imp 7225 7227
imp 7228 89
imp 7219 7229
all 7230
spec 3376 183 3637
spec 7231 1 7232
spec 7212 127 7233
= 2636 361
imp 7235 89
all 7236
imp 7237 89
mp 3469 3637 3637
intro 7239
intro 7240
mp 3471 3637 7241
intro 7242
dne 7243
spec 3468 1 7244
mp 617 7245 3637
mp 2320 7246 3637
subst 7198 1 142 7247 3637
mp 7238 3637 7248
intro 7249
dne 7250
intro 7251
intro 7252
gen 7253
mp 7194 7234 7254
mp 7184 3637 3637
intro 7256
intro 7257
mp 7187 7255 7258
intro 7259
dne 7260
subst 2640 5 1418 3637 3637
mp 7183 7261 7262
mp 2295 7179 7263
mp 147 7175 7264
spec 117 17 3637
mp 7155 7265 7266
mp 7146 3637 7267
intro 7268
= 183 0
imp 7270 89
imp 207 6048
imp 2640 7272
spec 2915 127 3637
spec 7273 183 7274
mp 7150 7275 3637
nz 17
law 7277
mp 7271 7276 7278
mp 7146 3637 7279
intro 7280
mp 7151 7269 7281
intro 7282
dne 7283
intro 7284
mp 1419 3637 3637
intro 7286
intro 7287
mp 1421 3637 7288
intro 7289
dne 7290
mp 1419 7285 7291
intro 7292
mp 1417 3637 3637
intro 7294
intro 7295
mp 1421 3637 7296
intro 7297
dne 7298
mp 1417 7293 7299
intro 7300
mp 1422 7301 3637
mp 7146 3637 7302
intro 7303
gen 7304
mp 1424 7142 7305
intro 7306
dne 7307
intro 7308
intro 7309
gen 7310
intro 7311
gen 7312
mp 7073 7097 7313
intro 7314
gen 7315
mp 3383 7064 7316
intro 7317
imp 3319 534
imp 534 3319
imp 7320 89
imp 7319 7321
imp 617 1357
imp 534 7323
all 7324
* 127 142
= 59 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 661
imp 661 7330
imp 7332 89
imp 7331 7333
imp 7334 89
imp 7325 7335
= 59 161
imp 7337 89
all 7338
imp 7339 89
imp 7340 742
imp 742 7340
imp 7342 89
imp 7341 7343
imp 7344 89
imp 3352 7345
all 7346
spec 3364 5 3637
spec 7347 17 7348
spec 7336 1 7349
mp 3368 7350 3637
mp 7319 3637 3637
intro 7352
intro 7353
mp 7322 7351 7354
intro 7355
dne 7356
spec 6768 5 6769
subst 2415 69 5534 7358 3637
mp 3319 7357 7359
intro 7360
mp 3369 3637 7361
= 1 598
refl 69
law 7364
subst 7363 69 5534 7358 7365
= 70 127
imp 7367 89
all 7368
imp 7369 89
= 70 163
imp 7371 89
all 7372
imp 7373 89
imp 7370 7374
spec 515 1 3637
spec 514 5 7376
spec 7375 17 7377
mp 534 7378 3637
subst 2415 5534 69 7366 7379
intro 7380
mp 3370 7362 7381
intro 7382
intro 7383
gen 7384
gen 7385
gen 7386
mp 3377 7318 7387
intro 7388
* 17 51
spec 53 17 3637
= 59 163
imp 7392 89
all 7393
imp 7394 89
imp 661 2930
imp 534 7396
all 7397
imp 7398 89
imp 3337 7399
imp 7400 89
imp 7401 89
imp 97 7402
imp 7403 89
= 55 127
imp 7405 89
all 7406
imp 7407 89
imp 742 2930
imp 661 7409
all 7410
imp 7411 89
imp 7408 7412
imp 7413 89
imp 7414 89
imp 3337 7415
imp 7416 89
= 59 3187
imp 7418 89
all 7419
imp 7420 89
* 142 51
= 59 7422
imp 7423 89
all 7424
imp 7425 89
imp 7421 7426
imp 7340 7427
imp 7417 7428
= 55 142
imp 7430 89
all 7431
imp 7432 89
imp 617 2930
imp 742 7434
all 7435
imp 7436 89
imp 7433 7437
imp 7438 89
imp 7439 89
imp 7408 7440
imp 7441 89
= 59 7390
imp 7443 89
all 7444
imp 7445 89
imp 3314 7446
imp 3319 7447
imp 7442 7448
all 7449
imp 3295 742
imp 617 7451
all 7452
imp 7453 89
imp 3287 7454
imp 7455 89
imp 7456 89
imp 3291 7457
imp 7458 89
imp 3309 3319
imp 3314 7460
imp 7459 7461
all 7462
all 7463
spec 3326 1 3637
spec 3325 5 7465
spec 7464 51 7466
spec 7450 17 7467
spec 7429 1 7468
spec 3348 1 3637
spec 3347 5 7470
mp 3352 7471 3637
mp 7404 7469 7472
= 2710 70
spec 7393 17 3637
= 1 163
refl 70
law 7477
subst 7476 70 2710 6770 7478
mp 7474 7475 7479
intro 7480
mp 7395 7473 7481
mp 3356 7482 3637
subst 2415 7390 17 7391 7483
intro 7484
mp 3357 3637 7485
= 70 142
imp 7487 89
all 7488
imp 7489 89
= 70 3093
imp 7491 89
all 7492
imp 7493 89
imp 7490 7494
spec 514 17 7376
spec 7495 5 7496
mp 661 7497 3637
intro 7498
mp 3358 7486 7499
intro 7500
intro 7501
gen 7502
gen 7503
gen 7504
mp 3365 7389 7505
intro 7506
spec 97 5 3637
mp 3337 3637 7508
spec 97 1 3637
mp 97 3637 7510
spec 3329 1 3637
spec 3328 51 7512
imp 742 3350
spec 7514 1 3637
mp 661 7515 3637
mp 534 7516 3637
mp 1357 7513 7517
intro 7518
intro 7519
gen 7520
mp 3340 7511 7521
intro 7522
mp 3343 7509 7523
intro 7524
intro 7525
gen 7526
gen 7527
mp 3349 7507 7528
intro 7529
spec 92 5 3637
subst 2380 5 1 3637 7531
intro 7532
gen 7533
gen 7534
mp 3330 7530 7535
intro 7536
* 127 401
= 59 7538
imp 7539 89
all 7540
imp 7541 89
= 59 2211
imp 7543 89
all 7544
imp 7545 89
* 142 363
= 59 7547
imp 7548 89
all 7549
imp 7550 89
* 142 401
= 59 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 534
imp 7551 7557
all 7558
imp 7559 89
imp 7546 7560
imp 7561 89
imp 7562 89
imp 7542 7563
imp 7564 89
imp 7565 89
all 7566
* 260 324
= 59 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 3013
all 7573
imp 7574 89
imp 534 7575
imp 7576 89
imp 7577 89
imp 7551 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
* 5 142
spec 3278 7584 3637
spec 7583 6756 7585
= 70 7326
imp 7587 89
all 7588
imp 7589 89
= 504 2211
imp 7591 89
all 7592
imp 7593 89
= 504 7538
imp 7595 89
all 7596
imp 7597 89
mp 7562 3637 3637
intro 7599
intro 7600
mp 7564 3637 7601
intro 7602
dne 7603
mp 7559 3637 3637
intro 7605
intro 7606
mp 7561 7604 7607
intro 7608
dne 7609
spec 7558 17 7610
= 3305 3305
spec 7596 260 3637
refl 3305
law 7614
mp 7612 7613 7615
intro 7616
mp 7598 7611 7617
= 3310 3310
spec 7592 142 3637
refl 3310
law 7621
mp 7619 7620 7622
intro 7623
mp 7594 7618 7624
* 142 260
= 504 7626
imp 7627 89
all 7628
imp 7629 89
= 70 7626
imp 7631 89
all 7632
imp 7633 89
imp 2380 2295
imp 3119 7635
all 6018
spec 2419 17 3637
spec 7637 5 7638
spec 7636 7326 7639
= 504 7552
imp 7641 89
all 7642
imp 7643 89
= 504 7547
imp 7645 89
all 7646
imp 7647 89
* 260 363
= 59 7649
imp 7650 89
all 7651
imp 7652 89
imp 7653 661
imp 7572 7654
= 70 7552
imp 7656 89
all 7657
imp 7658 89
all 7655
imp 7660 89
imp 7659 7661
= 70 7547
imp 7663 89
all 7664
imp 7665 89
imp 7662 89
imp 7667 89
imp 7666 7668
mp 7667 3637 3637
intro 7670
intro 7671
mp 7669 3637 7672
intro 7673
dne 7674
mp 7660 3637 3637
intro 7676
intro 7677
mp 7662 7675 7678
intro 7679
dne 7680
spec 7655 17 7681
mp 7648 7682 3637
mp 7644 7683 3637
mp 508 7640 7684
* 260 401
= 59 7686
imp 7687 89
all 7688
imp 7689 89
* 260 17
* 7691 1
= 7692 3061
imp 7693 89
all 7694
imp 7695 89
imp 2415 7696
* 5555 1
= 7698 5572
imp 7699 89
all 7700
imp 7701 89
imp 2415 7702
all 7703
spec 3282 127 3637
spec 7704 1 7705
spec 7697 142 7706
imp 3854 3295
imp 3957 7708
= 2636 401
imp 7710 89
all 7711
imp 7712 89
all 7709
imp 7714 89
imp 7713 7715
= 2636 363
imp 7717 89
all 7718
imp 7719 89
imp 7716 89
imp 7721 89
imp 7720 7722
mp 7721 3637 3637
intro 7724
intro 7725
mp 7723 3637 7726
intro 7727
dne 7728
mp 7714 3637 3637
intro 7730
intro 7731
mp 7716 7729 7732
intro 7733
dne 7734
spec 7709 1 7735
* 3093 1
= 7737 7547
imp 7738 89
all 7739
imp 7740 89
imp 7696 2415
imp 2835 7742
imp 4321 89
imp 7702 2415
imp 7744 7745
all 7746
spec 2598 127 3637
spec 7747 1 7748
spec 7743 401 7749
mp 2376 7750 3637
= 1 3093
subst 7752 504 5 3637 7024
mp 7666 3637 3637
intro 7754
intro 7755
mp 7669 3637 7756
intro 7757
dne 7758
subst 7572 5 504 7753 7759
mp 7741 7751 7760
mp 3854 7736 7761
= 7737 7552
imp 7763 89
all 7764
imp 7765 89
spec 7743 260 7749
mp 2376 7767 3637
mp 7659 3637 3637
intro 7769
intro 7770
mp 7662 7675 7771
intro 7772
dne 7773
subst 7653 5 504 7753 7774
mp 7766 7768 7775
mp 3295 7762 7776
mp 617 7707 7777
subst 7690 504 5 3637 7778
mp 7634 7685 7779
mp 7630 3637 7780
intro 7781
gen 7782
mp 2379 7625 7783
intro 7784
dne 7785
mp 7590 3637 7786
intro 7787
gen 7788
mp 7567 7586 7789
intro 7790
dne 7791
mp 3319 3637 7792
intro 7793
= 1 3315
= 2465 0
subst 2321 5 0 3637 6726
spec 49 17 3637
subst 7796 0 5 7797 7798
refl 5534
law 7800
subst 7795 5534 0 7799 7801
spec 102 1 3637
subst 2415 0 5534 7802 7803
mp 3319 3637 7804
intro 7805
mp 5706 7794 7806
intro 7807
dne 7808
intro 7809
intro 7810
intro 7811
gen 7812
gen 7813
gen 7814
gen 7815
gen 7816
mp 3327 7537 7817
intro 7818
* 3187 1
= 7820 161
imp 7821 89
all 7822
imp 7823 89
spec 7822 1 3637
* 3187 5
= 7826 1
* 127 70
* 142 163
= 7829 2291
refl 7828
law 7831
subst 7830 70 5 3637 7832
* 1 3315
= 1 7829
= 7829 1
* 127 2710
* 142 6756
= 7838 1
* 1 598
* 5 3187
= 7841 59
= 2291 6731
spec 66 127 3637
spec 7843 17 7844
refl 7840
law 7846
subst 7842 598 3315 7845 7847
* 2465 17
* 7584 1
* 5 2291
= 7850 7851
spec 85 127 5538
spec 7852 17 7853
* 504 17
* 3093 127
= 7856 2465
spec 7843 1 7844
refl 7855
law 7859
subst 7857 504 2465 7858 7860
= 1 7856
* 142 59
= 7737 7863
* 3061 1
= 7865 4789
all 7866
spec 86 127 3637
spec 7867 1 7868
spec 7864 17 7869
subst 7862 7855 7837 7870 7860
subst 7839 7855 7849 7861 7871
subst 7839 7849 7840 7854 7872
subst 7839 7840 7834 7848 7873
subst 7830 70 2710 6770 7832
subst 7836 7837 7834 7874 7875
subst 7835 7828 7834 7876 7832
* 3315 1
* 7326 5
= 7879 1
* 17 2465
* 127 7584
= 7882 1
* 2710 127
* 6756 1
* 5 504
= 7885 7886
spec 85 17 5538
spec 7887 127 7888
* 70 127
* 163 142
= 7891 6731
refl 7890
law 7893
subst 7892 70 2710 6770 7894
= 1 7891
* 163 1
* 127 59
= 7897 7898
all 7864
spec 86 17 3637
spec 7900 1 7901
spec 7899 127 7902
subst 7896 7890 7881 7903 7894
subst 7883 7890 7884 7895 7904
subst 7883 7884 7834 7889 7905
* 17 504
* 127 3093
= 7908 504
refl 7907
law 7910
subst 7909 504 2465 7858 7911
* 7326 1
* 127 2291
= 7913 7914
spec 7900 127 7901
spec 7915 1 7916
subst 7880 7907 7881 7912 7917
subst 7880 7881 7834 7906 7918
= 7826 64
refl 2590
law 7921
subst 7920 598 3315 7845 7922
subst 7827 7878 7834 7919 7923
subst 7827 7834 7828 7877 7924
subst 7827 7828 163 7833 7925
mp 2591 7825 7926
intro 7927
mp 7824 3637 7928
intro 7929
gen 7930
mp 2414 3637 7931
intro 7932
dne 7933
intro 7934
gen 7935
gen 7936
gen 7937
mp 3283 7819 7938
intro 7939
= 25 17
imp 7941 89
all 7942
imp 7943 89
= 128 127
imp 7945 89
all 7946
imp 7947 89
imp 617 3013
all 7949
imp 7950 89
imp 534 7951
imp 7952 89
imp 7953 89
imp 742 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7948 7959
= 25 142
imp 7961 89
all 7962
imp 7963 89
imp 7964 3273
all 7965
spec 3276 5 3637
spec 7966 5 7967
spec 7960 1 7968
spec 107 5 3637
mp 7944 7969 7970
gen 7971
gen 7972
mp 3279 7940 7973
intro 7974
= 25 399
imp 7976 89
all 7977
imp 7978 89
imp 7979 3273
all 7980
all 7981
imp 3276 7982
all 7983
imp 7077 3273
all 7985
all 7986
ind 3276
imp 661 2952
all 7989
imp 7990 89
imp 92 7991
imp 7992 89
imp 7993 89
imp 534 7994
imp 7995 89
spec 3271 1 3637
= 70 17
imp 7998 89
all 7999
imp 8000 89
imp 661 661
imp 534 8002
all 8003
imp 8004 89
imp 8001 8005
imp 8006 89
imp 8007 89
imp 2415 8008
imp 8009 89
spec 2950 5 3637
mp 7077 8011 3637
subst 2321 5 0 8012 6726
spec 2960 1 3637
subst 8010 0 5 8013 8014
mp 7996 7997 8015
intro 8016
intro 8017
gen 8018
gen 8019
mp 7987 7988 8020
imp 2247 2937
= 2978 17
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
imp 668 8027
imp 8028 89
imp 738 8029
imp 8030 89
imp 8022 8031
imp 8032 89
imp 8033 89
all 8034
spec 3011 1 3637
spec 3010 5 8036
imp 3264 89
all 8038
imp 8039 89
imp 3145 89
all 8041
= 25 260
imp 8043 89
all 8044
imp 8045 89
imp 8046 3273
imp 5761 3273
all 8048
spec 8049 1 3637
spec 8047 17 8050
= 7 361
imp 8052 89
all 8053
imp 8054 89
spec 518 1 3637
spec 517 127 8056
= 128 361
imp 8058 89
all 8059
imp 8060 89
imp 872 201
imp 3244 8062
= 400 5
imp 8064 89
all 8065
imp 8066 89
imp 123 8067
imp 1746 8068
all 8069
spec 140 208 3637
spec 8070 17 8071
spec 8063 399 8072
mp 8030 3637 3637
intro 8074
intro 8075
mp 8032 3637 8076
intro 8077
dne 8078
= 0 17
imp 8080 89
= 2 127
imp 8082 89
all 8083
imp 8084 89
imp 3646 495
imp 112 8086
spec 225 0 3637
spec 8087 17 8088
spec 112 17 3637
mp 8085 8089 8090
refl 0
law 8092
subst 206 0 17 3637 8093
mp 2247 3637 8094
intro 8095
mp 8081 8091 8096
mp 738 8079 8097
mp 668 3637 3637
intro 8099
intro 8100
mp 8028 8098 8101
intro 8102
dne 8103
mp 668 8073 8104
mp 8061 8105 3637
mp 8055 8057 8106
mp 613 8051 8107
imp 3295 3129
all 8109
imp 8110 89
imp 742 8111
imp 8112 89
imp 8113 89
imp 617 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
spec 8117 1 3637
= 17 127
imp 1121 8121
+ 2636 127
= 8123 142
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 3186 8128
imp 8129 89
imp 6032 8130
imp 8131 89
imp 8122 8132
imp 8133 89
imp 3295 534
imp 742 8135
all 8136
imp 8137 89
imp 617 8138
imp 8139 89
imp 8140 89
imp 661 8141
imp 8142 89
imp 8143 8116
imp 8134 8144
= 5 142
imp 4321 8146
= 482 401
imp 8148 89
all 8149
imp 8150 89
+ 2836 17
= 8152 260
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
imp 919 8157
imp 8158 89
imp 8151 8159
imp 8160 89
imp 8147 8161
imp 8162 89
imp 3854 534
imp 661 8164
all 8165
imp 8166 89
imp 3295 8167
imp 8168 89
imp 8169 89
imp 534 8170
imp 8171 89
imp 3854 8135
all 8173
imp 8174 89
imp 617 8175
imp 8176 89
imp 8177 89
imp 3295 8178
imp 8179 89
imp 8172 8180
imp 8163 8181
all 8182
imp 4323 3239
= 482 363
imp 8185 89
all 8186
imp 8187 89
+ 3907 17
= 8189 127
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 1387 8194
imp 8195 89
imp 8188 8196
imp 8197 89
imp 8184 8198
imp 8199 89
imp 3957 534
imp 661 8201
all 8202
imp 8203 89
imp 3854 8204
imp 8205 89
imp 8206 89
imp 534 8207
imp 8208 89
imp 3957 3022
all 8210
imp 8211 89
imp 661 8212
imp 8213 89
imp 8214 89
imp 3854 8215
imp 8216 89
imp 8209 8217
imp 8200 8218
all 8219
all 8220
spec 3269 127 3637
spec 8221 17 8222
spec 8183 5 8223
spec 8145 1 8224
mp 3256 8225 3637
mp 3145 8226 3637
mp 3264 8120 8227
intro 8228
mp 8119 3637 8229
intro 8230
gen 8231
mp 8042 8108 8232
intro 8233
dne 8234
mp 8040 3637 8235
intro 8236
gen 8237
mp 8035 8037 8238
intro 8239
dne 8240
mp 3273 3637 8241
intro 8242
subst 8010 0 5 7797 8014
mp 7996 7997 8244
intro 8245
mp 3273 3637 8246
intro 8247
mp 5706 8243 8248
intro 8249
dne 8250
intro 8251
gen 8252
gen 8253
intro 8254
gen 8255
mp 7984 8021 8256
mp 3277 7975 8257
intro 8258
imp 617 8135
all 8260
imp 8261 89
imp 617 8262
imp 8263 89
imp 8264 89
imp 742 8265
imp 8266 89
imp 8267 8116
imp 3295 3013
all 8269
imp 8270 89
imp 534 8271
imp 8272 89
imp 8273 89
imp 617 8274
imp 8275 89
imp 661 8135
all 8277
imp 8278 89
imp 617 8279
imp 8280 89
imp 8281 89
imp 534 8282
imp 8283 89
imp 8276 8284
all 8285
spec 3033 17 3637
spec 8286 127 8287
spec 8268 1 8288
+ 142 2636
= 3071 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
+ 142 5572
+ 260 2836
= 8298 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8143 8267
imp 8306 8307
+ 260 5583
+ 127 3907
= 8309 8310
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 617 8164
all 8318
imp 8319 89
imp 3295 8320
imp 8321 89
imp 8322 89
imp 742 8323
imp 8324 89
imp 8325 8172
imp 8317 8326
all 8327
* 324 5
+ 142 8329
+ 127 4010
= 8330 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 742 8201
all 8339
imp 8340 89
imp 3854 8341
imp 8342 89
imp 8343 89
imp 661 8344
imp 8345 89
imp 8346 8209
imp 8338 8347
all 8348
all 8349
spec 3150 127 3637
spec 8350 5 8351
spec 8328 17 8352
spec 8308 1 8353
imp 1121 2976
+ 2636 5
= 8356 142
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
imp 3196 8361
imp 8362 89
imp 6032 8363
imp 8364 89
imp 8355 8365
imp 8366 89
+ 17 5572
= 8368 8299
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 8367 8375
imp 1476 3585
= 2996 260
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 249 8382
imp 8383 89
imp 491 8384
imp 8385 89
imp 8377 8386
imp 8387 89
+ 401 504
= 3049 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8388 8396
all 8397
spec 3237 17 3637
spec 8398 127 8399
spec 8376 5 8400
mp 3256 8401 3637
mp 8297 8354 8402
mp 3145 8403 3637
mp 3137 8289 8404
intro 8405
intro 8406
gen 8407
gen 8408
gen 8409
gen 8410
mp 3270 8259 8411
intro 8412
imp 2247 206
+ 163 1
= 8415 142
imp 8416 89
imp 3155 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 738 8422
imp 8423 89
imp 8414 8424
imp 8425 89
imp 8426 89
all 8427
= 2962 260
imp 8429 89
imp 668 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 491 8435
imp 8436 89
imp 3173 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
spec 3181 17 3637
spec 8442 5 8443
+ 260 2291
= 3094 8445
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
spec 8450 1 3637
+ 5 70
* 17 0
+ 127 8455
= 8454 8456
spec 3229 0 3637
= 3049 1
+ 163 17
= 8460 1
* 127 0
+ 142 8462
= 1 8463
= 8463 1
+ 127 0
add0 127
law 8467
= 8463 143
mul0 17
law 8470
refl 8456
law 8472
subst 8469 8455 0 8471 8473
subst 8465 8466 127 8468 8474
subst 8464 8456 127 8475 8473
= 5 127
imp 2247 8477
+ 504 17
= 8479 142
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 974 8484
imp 8485 89
imp 738 8486
imp 8487 89
imp 8478 8488
imp 8489 89
= 162 260
imp 8491 89
imp 3196 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 609 8497
imp 8498 89
imp 2334 8499
imp 8500 89
imp 2333 3585
+ 2291 5
= 8503 260
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 3155 8508
imp 8509 89
imp 609 8510
imp 8511 89
imp 8502 8512
imp 8513 89
imp 8514 8416
imp 8501 8515
= 7 401
imp 8517 89
all 8518
imp 8519 89
+ 7691 1
= 8521 401
imp 8522 89
imp 8520 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 6032 8528
imp 8529 89
imp 2854 8530
imp 8531 89
imp 1121 3466
= 8356 401
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 3196 8538
imp 8539 89
imp 6032 8540
imp 8541 89
imp 8533 8542
imp 8543 89
imp 8544 3198
imp 8532 8545
all 8546
= 3156 363
imp 8548 89
imp 3155 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 738 8554
imp 8555 89
imp 2248 8556
imp 8557 89
imp 2247 3855
= 2978 363
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 668 8564
imp 8565 89
imp 738 8566
imp 8567 89
imp 8559 8568
imp 8569 89
= 2962 401
imp 8570 8571
imp 8558 8572
all 8573
all 8574
spec 3225 127 3637
spec 8575 17 8576
spec 8547 1 8577
spec 8516 5 8578
mp 8426 8579 3637
mp 8490 8580 3637
subst 8461 127 8456 8476 8581
+ 2710 5
= 1 8460
= 8460 42
refl 2996
law 8586
subst 8585 70 2710 6770 8587
subst 8584 2996 8583 8588 8587
+ 5 2710
spec 6696 2710 6697
= 3049 25
refl 8454
law 8593
subst 8592 70 2710 6770 8594
subst 8459 8590 8583 8591 8595
subst 8459 8583 2996 8589 8596
subst 8459 2996 8456 8582 8597
mp 8457 8458 8598
intro 8599
mp 3231 8453 8600
intro 8601
mp 8452 3637 8602
intro 8603
gen 8604
mp 8428 8444 8605
intro 8606
dne 8607
intro 8608
gen 8609
gen 8610
gen 8611
mp 3238 8413 8612
intro 8613
+ 3187 1
= 8615 260
imp 8616 89
imp 3196 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 609 8622
imp 8623 89
imp 2695 8624
imp 8625 89
imp 8514 3160
imp 8626 8627
imp 609 8628
imp 8544 3201
imp 8532 8630
imp 6032 8631
all 8632
imp 8571 89
imp 668 8634
imp 8635 89
imp 8570 8636
imp 8558 8637
imp 738 8638
all 8639
all 8640
spec 3219 127 3637
spec 8641 17 8642
spec 8633 5 8643
spec 8629 1 8644
mp 738 8645 8097
mp 3167 8646 3637
mp 2989 8647 3637
mp 2963 3637 3637
intro 8649
intro 8650
mp 2965 8648 8651
intro 8652
dne 8653
mp 2963 3637 8654
intro 8655
= 690 1
mp 2977 3637 3637
intro 8658
intro 8659
mp 2988 3637 8660
intro 8661
dne 8662
mp 2247 8663 3637
spec 3 1 3637
= 690 13
= 598 1
* 0 5
spec 49 5 3637
= 598 2710
subst 8670 17 0 3637 7365
subst 8667 8668 0 8669 8671
refl 2962
law 8673
subst 8666 69 0 8672 8674
subst 8657 2 1 8665 8675
subst 8657 1 127 8664 8676
mp 2963 3637 8677
intro 8678
mp 2290 8656 8679
intro 8680
dne 8681
intro 8682
intro 8683
gen 8684
gen 8685
gen 8686
gen 8687
mp 3226 8614 8688
intro 8689
mp 3164 3637 3637
intro 8691
intro 8692
mp 3166 3637 8693
intro 8694
dne 8695
mp 738 8696 3637
= 690 142
imp 8698 89
imp 3244 8699
imp 8700 89
= 3245 260
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 3244 8706
imp 8707 89
imp 3186 8703
imp 8709 89
* 260 142
+ 8711 1
= 8712 401
imp 8713 89
imp 8520 8714
imp 8715 89
= 127 1
imp 3239 89
imp 8717 8718
+ 3187 5
= 8720 260
imp 8721 89
imp 756 8722
imp 8723 89
= 400 401
imp 8725 89
all 8726
imp 8727 89
+ 8711 17
= 8729 401
imp 8730 89
imp 8728 8731
imp 8732 89
+ 3061 1
= 8734 401
imp 8735 89
imp 8520 8736
imp 8737 89
= 142 5
imp 8739 3203
imp 8740 89
imp 8738 8741
imp 8733 8742
= 362 363
imp 8744 89
all 8745
imp 8746 89
* 401 260
+ 8748 127
= 8749 363
imp 8750 89
imp 8747 8751
imp 8752 89
= 7 363
imp 8754 89
all 8755
imp 8756 89
+ 5572 1
= 8758 363
imp 8759 89
imp 8757 8760
imp 8761 89
= 260 5
imp 8717 89
imp 8763 8764
imp 8765 89
imp 8762 8766
imp 8753 8767
all 8768
= 400 324
imp 8770 89
all 8771
imp 8772 89
* 363 401
+ 8774 17
= 8775 324
imp 8776 89
imp 8773 8777
imp 8778 89
= 7 324
imp 8780 89
all 8781
imp 8782 89
+ 5583 1
= 8784 324
imp 8785 89
imp 8783 8786
imp 8787 89
= 401 5
imp 8789 3203
imp 8790 89
imp 8788 8791
imp 8779 8792
all 8793
all 8794
= 400 353
imp 8796 89
all 8797
imp 8798 89
* 324 127
+ 8800 17
= 8801 353
imp 8802 89
imp 8799 8803
imp 8804 89
= 7 353
imp 8806 89
all 8807
imp 8808 89
+ 8329 1
= 8810 353
imp 8811 89
imp 8809 8812
imp 8813 89
imp 8814 3205
imp 8805 8815
all 8816
all 8817
all 8818
= 3188 279
imp 8820 89
imp 3186 8821
imp 8822 89
= 3197 279
imp 8824 89
imp 3196 8825
imp 8826 89
imp 8827 3205
imp 8823 8828
all 8829
all 8830
all 8831
all 8832
spec 3212 260 3637
spec 8833 142 8834
spec 8819 127 8835
spec 8795 5 8836
spec 8769 1 8837
spec 8743 17 8838
mp 8724 8839 3637
mp 8710 8840 3637
mp 3239 3637 3637
intro 8842
intro 8843
mp 8719 8841 8844
intro 8845
dne 8846
subst 8716 5 17 8847 3637
intro 8848
mp 3186 3637 3637
mp 8702 8850 3637
intro 8851
mp 8710 8849 8852
mp 3192 3637 8853
intro 8854
gen 8855
mp 8704 3637 8856
intro 8857
dne 8858
intro 8859
mp 8705 3637 3637
intro 8861
intro 8862
mp 8707 3637 8863
intro 8864
dne 8865
mp 8705 8860 8866
intro 8867
mp 3244 3637 3637
intro 8869
intro 8870
mp 8707 3637 8871
intro 8872
dne 8873
mp 3244 8868 8874
intro 8875
imp 2333 8146
imp 609 8708
imp 8878 89
imp 8877 8879
mp 8878 3637 3637
intro 8881
intro 8882
mp 8880 3637 8883
intro 8884
dne 8885
mp 609 8886 3637
mp 8708 8876 8887
intro 8888
mp 3157 3637 3637
intro 8890
intro 8891
mp 3159 3637 8892
intro 8893
dne 8894
mp 3157 8889 8895
intro 8896
mp 3155 3637 3637
intro 8898
intro 8899
mp 3159 3637 8900
intro 8901
dne 8902
mp 3155 8897 8903
intro 8904
mp 3160 8905 3637
mp 8701 3637 8906
intro 8907
gen 8908
mp 3162 8697 8909
intro 8910
dne 8911
intro 8912
intro 8913
intro 8914
gen 8915
gen 8916
gen 8917
gen 8918
mp 3220 8690 8919
intro 8920
= 260 208
imp 8922 89
all 8923
spec 587 142 3637
= 482 399
imp 8926 89
all 8927
imp 8928 89
= 482 361
imp 8930 89
all 8931
imp 8932 89
= 362 5
imp 8934 89
all 8935
imp 8936 89
imp 8937 495
imp 8933 8938
spec 5986 183 5987
spec 8939 142 8940
imp 112 486
spec 190 0 3637
spec 8942 17 8943
mp 8085 8944 8090
mp 8929 8941 8945
intro 8850
intro 8947
mp 3191 3637 8948
intro 8949
dne 8950
mp 3186 8946 8951
mp 6032 8925 8952
= 142 17
imp 2892 89
imp 8954 8955
imp 8956 89
= 362 6
imp 8958 89
all 8959
imp 8960 89
* 208 142
+ 8962 127
= 8963 401
imp 8964 89
imp 8961 8965
imp 8966 89
* 208 17
+ 8968 5
= 8969 401
imp 8970 89
imp 188 8971
imp 8972 89
= 128 260
imp 8974 89
all 8975
imp 8976 89
= 2689 127
imp 8978 89
all 8979
imp 8980 89
= 8 401
imp 8982 89
all 8983
imp 8984 89
= 260 1
imp 8985 8986
imp 7169 8987
spec 229 142 3637
spec 8988 17 8989
= 400 183
imp 8991 89
all 8992
imp 8993 89
* 6 127
+ 8995 17
= 8996 363
+ 58 142
= 8998 363
imp 8999 613
imp 8997 9000
imp 8994 9001
+ 299 127
= 9003 324
+ 1418 260
= 9005 324
imp 9006 219
imp 9004 9007
imp 1921 9008
all 9009
+ 6237 142
= 9011 353
= 824 353
imp 9013 219
imp 9012 9014
imp 1587 9015
all 9016
all 9017
= 806 279
= 809 279
imp 9020 219
imp 9019 9021
imp 804 9022
all 9023
all 9024
all 9025
= 806 1054
= 809 1054
imp 9028 219
imp 9027 9029
imp 804 9030
all 9031
all 9032
all 9033
all 9034
spec 818 401 3637
spec 9035 1 9036
spec 9026 5 9037
spec 9018 127 9038
spec 9010 17 9039
spec 9002 142 9040
mp 188 9041 3637
mp 8970 9042 3637
mp 8964 9043 3637
mp 8981 8990 9044
= 323 183
imp 9046 89
all 9047
imp 9048 89
* 6 260
+ 9050 142
= 9051 363
+ 58 17
= 9053 363
imp 9054 8985
imp 9052 9055
imp 9049 9056
= 4657 399
imp 9058 89
all 9059
imp 9060 89
+ 299 260
= 9062 324
+ 1418 127
= 9064 324
imp 9065 219
imp 9063 9066
imp 9061 9067
all 9068
= 1116 361
imp 9070 89
all 9071
imp 9072 89
+ 6237 401
= 9074 353
imp 9075 9014
imp 9073 9076
all 9077
all 9078
spec 9026 127 9037
spec 9079 5 9080
spec 9069 142 9081
spec 9057 17 9082
mp 8961 9083 3637
mp 8964 9084 3637
mp 8970 9085 3637
mp 8977 9045 9086
mp 8954 3637 9087
+ 8962 5
= 8963 9089
= 6628 42
imp 9091 8954
= 6827 13
imp 9093 8763
all 9094
spec 46 127 3637
spec 9095 5 9096
spec 9092 8962 9097
= 9051 1
= 363 1
= 8996 9053
refl 142
law 9102
subst 3466 142 17 9087 9103
refl 8969
law 9105
subst 9101 17 142 9104 9106
= 1 8996
subst 9108 8969 401 3637 9106
subst 9100 8969 9089 9107 9109
subst 9099 401 9089 9110 3637
mp 9090 9098 9111
mp 2892 9088 9112
intro 9113
intro 9114
mp 8970 3637 3637
intro 9116
intro 9117
mp 8972 3637 9118
intro 9119
dne 9120
mp 8970 9115 9121
intro 9122
mp 188 3637 3637
intro 9124
intro 9125
mp 8972 3637 9126
intro 9127
dne 9128
mp 188 9123 9129
intro 9130
+ 2465 17
= 9132 363
imp 9133 89
imp 8067 9134
imp 9135 89
subst 9136 260 208 3637 3637
mp 8973 9131 9137
intro 9138
mp 8964 3637 3637
intro 9140
intro 9141
mp 8966 3637 9142
intro 9143
dne 9144
mp 8964 9139 9145
intro 9146
mp 8961 3637 3637
intro 9148
intro 9149
mp 8966 3637 9150
intro 9151
dne 9152
mp 8961 9147 9153
intro 9154
+ 5564 142
= 9156 363
imp 9157 89
imp 4265 9158
imp 9159 89
subst 9160 260 208 3637 3637
mp 8967 9155 9161
mp 8957 3637 9162
intro 9163
gen 9164
mp 8924 8953 9165
intro 9166
dne 9167
intro 9168
intro 9169
gen 9170
gen 9171
gen 9172
gen 9173
gen 9174
gen 9175
mp 3213 8921 9176
intro 9177
= 2962 142
imp 9179 89
imp 668 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 495 9188
spec 2974 5 3637
spec 9189 1 9190
spec 8087 1 8088
spec 112 1 3637
mp 112 9192 9193
subst 206 0 1 3637 8093
mp 206 3637 9195
intro 9196
mp 3646 9194 9197
mp 495 9191 9198
imp 8428 89
imp 2333 206
imp 3201 89
all 9202
imp 9203 89
imp 609 9204
imp 9205 89
imp 9201 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
spec 9209 5 3637
imp 3160 8626
imp 3201 8532
all 9214
imp 8636 8558
all 9216
all 9217
spec 3171 127 3637
spec 9218 17 9219
spec 9215 5 9220
spec 9213 1 9221
mp 2966 9222 3637
mp 3167 9212 9223
intro 9224
mp 9211 3637 9225
intro 9226
gen 9227
mp 2968 3637 9228
intro 9229
dne 9230
mp 9200 3637 9231
intro 9232
gen 9233
mp 2971 9199 9234
intro 9235
dne 9236
mp 3180 3637 9237
intro 9238
imp 206 257
* 5 0
+ 9241 1
= 9242 17
imp 9243 89
imp 249 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 495 9249
imp 9250 89
imp 9240 9251
imp 9252 89
spec 3178 0 3637
intro 8093
mp 9240 3637 9255
mp 495 3649 3637
subst 2937 1 0 3637 4049
mp 3645 9257 9258
intro 9259
dne 9260
intro 9261
mp 9250 9256 9262
intro 9263
mp 9253 9254 9264
intro 9265
mp 3180 3637 9266
intro 9267
mp 207 9239 9268
intro 9269
dne 9270
gen 9271
gen 9272
mp 3182 9178 9273
intro 9274
spec 3647 17 3648
= 482 183
imp 9277 89
all 9278
imp 9279 89
imp 201 495
imp 9280 9281
spec 5986 208 5987
spec 9282 17 9283
spec 8942 1 8943
mp 112 9285 9193
mp 486 9284 9286
mp 2965 3637 8101
intro 9288
dne 9289
mp 668 9287 9290
mp 738 9276 9291
subst 2976 17 0 3637 7020
mp 8080 9292 9293
intro 9294
dne 9295
intro 9296
mp 2248 3637 9297
spec 3161 1 3637
mp 2966 9299 3637
intro 9300
intro 9301
mp 3164 9298 9302
intro 9303
intro 9304
gen 9305
gen 9306
gen 9307
gen 9308
mp 3172 9275 9309
intro 9310
+ 127 69
+ 0 70
= 9312 9313
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
spec 3059 1 3637
spec 3058 5 9321
+ 142 69
= 9323 9313
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
+ 142 70
= 9312 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
+ 142 163
+ 260 504
= 9339 9340
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
+ 260 163
+ 17 504
= 9348 9349
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
= 9339 9349
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9356 9363
imp 9347 9364
+ 260 3093
= 9366 3104
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
= 9366 3095
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 3102 9380
imp 9373 9381
all 9382
spec 3091 1 3637
spec 3090 5 9384
spec 9383 17 9385
spec 9365 0 9386
+ 127 70
= 9323 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
= 3049 9340
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9356 9402
spec 3114 1 3637
spec 3113 17 9404
spec 9403 5 9405
= 70 260
imp 9407 89
all 9408
imp 9409 89
+ 260 5572
+ 17 2836
= 9411 9412
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 9419 9356
imp 9410 9420
= 504 401
imp 9422 89
all 9423
imp 9424 89
+ 127 5583
+ 17 3907
= 9426 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 3102
imp 9425 9435
all 9436
spec 3124 1 3637
spec 3123 127 9438
spec 9437 17 9439
spec 9421 5 9440
mp 3134 3637 3637
intro 9442
intro 9443
mp 3136 3637 9444
intro 9445
dne 9446
mp 742 3637 3637
intro 9448
intro 9449
mp 3133 9447 9450
intro 9451
dne 9452
mp 742 9441 9453
mp 3070 9454 3637
mp 9395 9406 9455
mp 9338 9387 9456
spec 3127 1 3637
spec 3126 17 9458
mp 661 3637 3637
intro 9460
intro 9461
mp 3136 3637 9462
intro 9463
dne 9464
mp 661 9459 9465
mp 9330 9457 9466
mp 9320 9322 9467
mp 534 3637 9468
mp 742 3637 9453
imp 3295 661
imp 617 9471
all 9472
imp 9473 89
imp 9410 9474
imp 9475 89
imp 9476 89
imp 7490 9477
mp 9476 3637 3637
intro 9479
intro 9480
mp 9478 3637 9481
intro 9482
dne 9483
mp 9473 3637 3637
intro 9485
intro 9486
mp 9475 9484 9487
intro 9488
dne 9489
spec 9472 1 9490
+ 260 69
= 9492 9313
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
spec 3058 127 9321
= 9492 9331
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
+ 401 163
= 9508 9340
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
= 9508 9349
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 9356 9522
imp 9515 9523
+ 363 3093
= 9525 3104
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
= 9525 3095
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 3102 9539
imp 9532 9540
all 9541
spec 3090 127 9384
spec 9542 17 9543
spec 9524 0 9544
+ 260 70
= 9323 9546
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
spec 9403 127 9405
= 70 401
imp 9555 89
all 9556
imp 9557 89
= 8309 9427
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 9565 9356
imp 9558 9566
= 504 363
imp 9568 89
all 9569
imp 9570 89
+ 127 8329
+ 17 4010
= 9572 9573
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 3102
imp 9571 9581
all 9582
spec 3123 142 9438
spec 9583 17 9584
spec 9567 127 9585
mp 617 9586 3637
+ 142 2836
= 9411 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
+ 401 5583
= 9596 9427
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
+ 17 5583
+ 401 3907
= 9604 9605
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 9603 9612
+ 17 8329
= 9614 8331
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9580 9621
all 9622
spec 3114 142 3637
spec 9623 127 9624
spec 9613 17 9625
mp 9595 9626 3637
mp 8306 9587 9627
mp 9553 9554 9628
mp 9507 9545 9629
mp 661 9459 3637
mp 9330 9630 9631
mp 9499 9500 9632
mp 742 9491 9633
mp 617 9634 3637
intro 9635
intro 9636
gen 9637
mp 3139 9470 9638
intro 9639
mp 3142 9469 9640
intro 9641
intro 9642
intro 9643
gen 9644
gen 9645
gen 9646
gen 9647
mp 3151 9311 9648
intro 9649
+ 0 2291
= 3094 9651
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
+ 17 8462
= 9659 3050
imp 9660 89
all 9661
imp 9662 89
spec 9656 0 3637
+ 5 8455
= 9665 9313
spec 9661 1 3637
= 9659 1
= 163 1
+ 0 163
= 1 9670
= 9670 1
+ 0 2710
spec 3 2710 3637
= 9670 2
refl 9313
law 9676
subst 9675 70 2710 6770 9677
subst 9672 9673 2710 9674 9678
subst 9671 9313 2710 9679 9677
subst 9669 2710 9313 9680 6770
subst 7476 70 5 3637 7478
subst 3202 70 9313 9681 9682
= 9659 25
refl 9665
law 9685
subst 9684 8455 0 8471 9686
subst 9668 6702 5 6707 9687
subst 9668 5 9313 9683 9688
mp 9666 9667 9689
intro 9690
mp 9663 9664 9691
intro 9692
mp 9658 3637 9693
intro 9694
gen 9695
mp 2414 3637 9696
intro 9697
dne 9698
intro 9699
gen 9700
gen 9701
mp 3128 9650 9702
intro 9703
+ 127 2836
= 8298 9705
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
+ 142 3907
= 8309 9713
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
+ 401 8329
+ 260 4010
= 9721 9722
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
* 363 598
+ 260 9730
= 9731 9713
imp 9732 89
all 9733
imp 9734 89
spec 9727 69 3637
+ 142 4792
* 401 70
+ 127 9738
= 9737 9739
spec 9733 70 3637
= 9731 1
* 5555 5
+ 142 9743
* 363 127
* 9745 17
+ 260 9746
= 9747 1
+ 260 5555
= 9749 1
= 8298 1
+ 127 7698
* 9745 5
+ 142 9753
= 9754 1
* 17 401
* 1 9756
+ 9757 127
* 363 163
+ 142 9759
= 1 9760
= 9760 1
+ 127 9757
spec 6629 9757 6630
= 9760 143
= 9759 1
* 401 2710
* 363 6756
= 9768 1
* 1 5555
* 5 9745
= 9771 59
* 1 363
= 3907 9773
spec 66 401 3637
spec 9774 17 9775
refl 9770
law 9777
subst 9772 5555 9756 9776 9778
* 5541 17
* 2178 1
* 5 3907
= 9781 9782
spec 85 401 5538
spec 9783 17 9784
* 2836 17
* 5583 127
= 9787 2465
spec 9774 1 9775
refl 9786
law 9790
subst 9788 2836 5541 9789 9791
= 1 9787
* 8329 1
* 324 59
= 9794 9795
all 9796
spec 86 401 3637
spec 9797 1 9798
spec 5586 17 9799
subst 9793 9786 9767 9800 9791
subst 9769 9786 9780 9792 9801
subst 9769 9780 9770 9785 9802
subst 9769 9770 9757 9779 9803
= 9759 3907
refl 9738
law 9806
subst 9805 70 2710 6770 9807
subst 9766 9767 9757 9804 9808
refl 9739
law 9810
subst 9765 9738 9757 9809 9811
subst 9762 9763 9758 9764 9812
subst 9761 9739 9758 9813 9811
= 9754 143
= 9753 1
* 9756 1
* 127 363
* 9818 5
= 9819 1
* 17 5541
* 127 2178
= 9822 1
* 2710 401
spec 7887 401 7888
* 163 363
= 9826 9773
refl 4984
law 9828
subst 9827 70 2710 6770 9829
= 1 9826
spec 7899 401 7902
subst 9831 4984 9821 9832 9829
subst 9823 4984 9824 9830 9833
subst 9823 9824 9757 9825 9834
* 17 2836
* 127 5583
= 9837 504
refl 9836
law 9839
subst 9838 2836 5541 9789 9840
* 9818 1
* 127 3907
= 9842 9843
spec 7900 401 7901
spec 9844 1 9845
subst 9820 9836 9821 9841 9846
subst 9820 9821 9757 9835 9847
= 9753 64
refl 7698
law 9850
subst 9849 5555 9756 9776 9851
subst 9816 9817 9757 9848 9852
refl 9752
law 9854
subst 9815 7698 9757 9853 9855
subst 9755 9763 9758 9764 9856
subst 9755 9758 9739 9814 9857
+ 142 64
= 8298 9859
= 1 9745
refl 5555
law 9862
subst 9861 5555 260 3637 9863
refl 3063
law 9865
subst 9860 260 5555 9864 9866
subst 9751 9752 9739 9858 9867
subst 9750 3063 9739 9868 3637
+ 260 2710
= 9747 9870
refl 9744
law 9872
subst 9871 5555 260 3637 9873
subst 9748 3062 9739 9869 9874
* 5 9756
+ 9876 142
= 1 9747
+ 142 9876
spec 6828 9876 6829
= 9747 2689
= 9746 1
* 9756 5
* 9818 17
= 9884 1
* 17 2421
* 17 363
* 127 9887
= 9888 1
* 5534 401
= 7878 7907
all 7899
spec 86 5 3637
spec 9892 17 9893
spec 9891 401 9894
* 598 363
= 9896 9773
refl 5530
law 9898
subst 9897 69 5534 7358 9899
= 1 9896
= 2590 7828
spec 7900 5 7901
spec 9902 401 9903
subst 9901 5530 9886 9904 9899
subst 9889 5530 9890 9900 9905
subst 9889 9890 9876 9895 9906
* 17 5572
* 363 17
* 127 9909
= 9910 504
spec 9774 5 9775
refl 9908
law 9913
subst 9911 5572 2421 9912 9914
spec 9844 5 9845
subst 9885 9908 9886 9915 9916
subst 9885 9886 9876 9907 9917
= 9746 2710
refl 9743
law 9920
subst 9919 5555 9756 9776 9921
subst 9882 9883 9876 9918 9922
subst 9881 9743 9876 9923 9873
subst 9748 9879 9877 9880 9924
subst 9878 9744 9877 9925 9873
= 9731 2689
= 9730 1
* 363 3315
= 9929 1
* 17 9745
= 9931 70
refl 5556
law 9933
subst 9932 5555 9756 9776 9934
* 2421 17
* 9887 1
* 17 3907
= 9937 9938
spec 9892 401 9893
spec 9939 17 9940
* 9909 127
= 9942 2465
refl 5573
law 9944
subst 9943 5572 2421 9912 9945
= 1 9942
* 9909 1
* 363 70
= 9948 9949
spec 9797 5 9798
spec 9950 17 9951
subst 9947 5573 5552 9952 9945
subst 9930 5573 9936 9946 9953
subst 9930 9936 5556 9941 9954
subst 9930 5556 9876 9935 9955
= 9730 3907
refl 4792
law 9958
subst 9957 69 5534 7358 9959
subst 9928 5552 9876 9956 9960
refl 9737
law 9962
subst 9927 4792 9876 9961 9963
subst 9742 9879 9877 9880 9964
subst 9742 9877 9744 9926 9965
subst 9742 9744 9739 9875 9966
mp 9740 9741 9967
intro 9968
mp 9735 9736 9969
intro 9970
mp 9729 3637 9971
intro 9972
gen 9973
mp 3066 3637 9974
intro 9975
dne 9976
mp 9720 3637 9977
intro 9978
gen 9979
mp 3069 3637 9980
intro 9981
dne 9982
mp 9712 3637 9983
intro 9984
gen 9985
mp 3118 3637 9986
intro 9987
dne 9988
intro 9989
intro 9990
gen 9991
gen 9992
gen 9993
gen 9994
mp 3125 9704 9995
intro 9996
spec 8304 1 3637
= 3095 3094
spec 8292 5 3637
+ 142 7691
= 1 10001
refl 3094
law 10003
subst 10002 3094 3095 3637 10004
mp 9999 10000 10005
intro 10006
mp 8294 9998 10007
intro 10008
mp 8306 3637 10009
intro 10010
gen 10011
mp 3098 3637 10012
intro 10013
dne 10014
mp 8297 3637 10015
intro 10016
gen 10017
mp 3101 3637 10018
intro 10019
dne 10020
intro 10021
gen 10022
gen 10023
gen 10024
mp 3115 9997 10025
intro 10026
= 9411 9705
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
= 9596 9713
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
+ 363 8329
= 10042 9722
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
* 353 5
+ 324 10050
+ 401 4203
= 10051 10052
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
* 324 148
+ 363 10060
= 10061 9722
imp 10062 89
all 10063
imp 10064 89
spec 10057 150 3637
* 363 150
+ 401 10067
* 363 25
+ 142 10069
= 10068 10070
spec 10063 25 3637
= 10061 1
+ 401 9745
+ 10074 5583
* 324 142
+ 363 10076
* 324 17
+ 10077 10078
= 10079 1
+ 260 9909
+ 10081 5583
+ 401 8800
+ 10083 10078
= 10084 1
+ 8309 9909
+ 401 10078
+ 10087 8800
= 10088 1
+ 9713 9909
+ 260 8329
+ 10091 8800
= 10092 1
+ 9887 142
+ 9773 10094
* 324 150
+ 260 10096
= 1 10097
= 10097 1
+ 9773 9887
+ 142 10100
* 127 324
+ 2335 10102
+ 260 10103
= 10104 1
+ 142 9887
+ 9773 10106
+ 260 10102
+ 2335 10108
+ 2335 1
= 10109 10110
spec 6828 9887 6829
refl 10107
law 10113
subst 10111 10106 10094 10112 10114
+ 260 10110
+ 2335 2689
= 10116 10117
+ 401 8
+ 5 1123
= 10119 10120
all 10121
spec 34 142 3637
spec 10122 9773 10123
spec 10118 9887 10124
subst 10105 10107 10095 10115 10125
= 10097 2689
= 10096 1
* 363 42
* 324 6603
= 10130 1
+ 3907 9909
+ 8329 8800
= 10133 1
+ 9773 9909
+ 2335 8800
= 10136 10110
* 1 324
= 4010 10138
spec 66 363 3637
spec 10139 17 10140
refl 10135
law 10142
subst 10137 9909 9887 10141 10143
+ 1 8800
= 10133 10145
spec 10139 1 10140
refl 10132
law 10148
subst 10146 3907 9773 10147 10149
subst 10134 10135 10100 10144 10150
* 324 8
+ 8329 4010
= 10152 10153
* 353 8
+ 10050 4203
= 10155 10156
all 10157
spec 74 363 3637
spec 10158 1 10159
spec 10154 17 10160
subst 10131 10132 10100 10151 10161
= 10096 4010
+ 1 127
= 128 10164
spec 15 17 3637
spec 10165 1 10166
refl 10069
law 10168
subst 10163 25 42 10167 10169
subst 10128 10129 10100 10162 10170
refl 10070
law 10172
subst 10127 10069 10100 10171 10173
subst 10099 10101 10095 10126 10174
subst 10098 10070 10095 10175 10173
+ 9773 142
+ 10177 9887
+ 2335 260
+ 10179 10102
= 10180 1
+ 10179 1
= 10182 10117
* 17 353
+ 10184 5
+ 10185 1
+ 10184 8
= 10186 10187
all 10188
spec 23 9773 3637
spec 10189 142 10190
spec 10183 9887 10191
subst 10181 10107 10095 10115 10192
+ 10177 9909
+ 10179 8800
= 10195 10182
refl 10194
law 10197
subst 10196 9909 9887 10141 10198
= 10092 10145
= 10091 1
+ 142 9773
spec 6828 9773 6829
= 10091 2689
refl 9713
law 10205
subst 10204 3907 9773 10147 10206
subst 10201 10202 10177 10203 10207
refl 10090
law 10209
subst 10200 9713 10177 10208 10210
subst 10093 10194 10178 10199 10211
subst 10093 10178 10095 10193 10212
subst 10093 10095 10070 10176 10213
= 10088 10145
refl 10086
law 10216
subst 10215 8309 9713 3637 10217
subst 10089 10090 10070 10214 10218
+ 9887 260
+ 2178 10220
= 1 10088
+ 2178 260
+ 10223 9887
* 17 324
+ 10225 401
+ 10226 10102
= 10227 1
+ 260 9887
+ 2178 10229
+ 401 10102
+ 10225 10231
+ 10225 1
= 10232 10233
+ 1 401
= 1123 10235
spec 15 260 3637
spec 10236 9887 10237
refl 10230
law 10239
subst 10234 10229 10220 10238 10240
+ 10226 1
+ 10225 1123
= 10242 10243
* 127 353
+ 10245 5
+ 10246 1
+ 10245 8
= 10247 10248
all 10249
spec 23 2178 3637
spec 10250 260 10251
spec 10244 9887 10252
subst 10228 10230 10221 10241 10253
+ 10223 9909
+ 10226 8800
= 10256 10242
refl 10255
law 10258
subst 10257 9909 9887 10141 10259
= 10087 1
+ 260 2178
spec 10236 2178 10237
= 10087 1123
spec 10139 5 10140
refl 8309
law 10266
subst 10264 5583 2178 10265 10267
subst 10261 10262 10223 10263 10268
subst 10215 8309 10223 10269 10217
subst 10089 10255 10224 10260 10270
subst 10089 10224 10221 10254 10271
subst 10222 10086 10221 10272 10217
+ 10220 2178
+ 10102 401
+ 10275 10225
= 10276 1
+ 9887 10223
+ 10102 10233
+ 10102 1
+ 10225 10280
= 10279 10281
* 142 353
+ 10283 8
+ 10283 1
+ 5 10285
= 10284 10286
all 10287
spec 34 9887 3637
spec 10288 2178 10289
spec 10282 260 10290
+ 9887 10262
+ 401 10225
+ 10102 10293
= 10294 10280
refl 10292
law 10296
subst 10295 10262 10223 10263 10297
+ 10275 1
+ 10102 1123
= 10299 10300
+ 10283 5
+ 10302 1
= 10303 10284
all 10304
spec 23 9887 3637
spec 10305 260 10306
spec 10301 2178 10307
subst 10277 10292 10278 10298 10308
subst 10277 10278 10221 10291 10309
+ 10220 5583
+ 10275 10078
= 10312 10299
refl 10311
law 10314
subst 10313 5583 2178 10265 10315
+ 1 10078
= 10084 10317
= 10083 1
= 10083 1123
refl 10081
law 10321
subst 10320 9909 9887 10141 10322
subst 10319 10229 10220 10238 10323
refl 10082
law 10325
subst 10318 10081 10220 10324 10326
subst 10085 10311 10274 10316 10327
subst 10085 10274 10221 10310 10328
subst 10085 10221 10086 10273 10329
subst 10085 10086 10070 10219 10330
= 10079 10317
refl 10075
law 10333
subst 10332 10074 10081 3637 10334
subst 10080 10082 10070 10331 10335
+ 9818 401
+ 2178 10337
= 1 10079
+ 10337 2178
* 142 324
+ 10341 363
+ 10342 10225
= 10343 1
+ 2178 401
+ 9818 10345
+ 10341 10233
+ 10341 1
+ 10225 10348
= 10347 10349
* 260 353
+ 10351 8
+ 10351 1
+ 5 10353
= 10352 10354
all 10355
spec 34 9818 3637
spec 10356 2178 10357
spec 10350 401 10358
+ 401 2178
+ 9818 10360
+ 363 10225
+ 10341 10362
= 10363 10348
+ 1 363
= 3862 10365
spec 15 401 3637
spec 10366 2178 10367
refl 10361
law 10369
subst 10364 10360 10345 10368 10370
+ 10342 1
+ 10341 3862
= 10372 10373
+ 10351 5
+ 10375 1
= 10376 10352
all 10377
spec 23 9818 3637
spec 10378 401 10379
spec 10374 2178 10380
subst 10344 10361 10346 10371 10381
subst 10344 10346 10338 10359 10382
+ 10337 5583
+ 10342 10078
= 10385 10372
refl 10384
law 10387
subst 10386 5583 2178 10265 10388
= 10077 1
+ 401 9818
spec 10366 9818 10367
= 10077 3862
spec 10139 127 10140
refl 10074
law 10395
subst 10393 9745 9818 10394 10396
subst 10390 10391 10337 10392 10397
subst 10332 10074 10337 10398 10334
subst 10080 10384 10340 10389 10399
subst 10080 10340 10338 10383 10400
subst 10339 10075 10338 10401 10334
+ 2178 9818
+ 401 10403
+ 10225 10341
+ 363 10405
= 10406 1
+ 2178 10391
+ 363 10341
+ 10225 10409
= 10410 10233
refl 10408
law 10412
subst 10411 10391 10337 10392 10413
+ 363 10233
+ 10225 3862
= 10415 10416
+ 324 8
+ 5 3965
= 10418 10419
all 10420
spec 34 401 3637
spec 10421 2178 10422
spec 10417 9818 10423
subst 10407 10408 10338 10414 10424
= 10061 3862
= 10060 1
* 363 6603
* 324 6608
= 10429 1
+ 5583 9745
+ 10078 10076
= 10432 1
+ 2178 9745
+ 10225 10076
= 10435 10233
refl 10434
law 10437
subst 10436 9745 9818 10394 10438
+ 1 10076
= 10432 10440
refl 10431
law 10442
subst 10441 5583 2178 10265 10443
subst 10433 10434 10403 10439 10444
* 324 25
+ 10078 4010
= 10446 10447
spec 10158 5 10159
spec 10448 127 10449
subst 10430 10431 10403 10445 10450
= 10060 4010
refl 10067
law 10453
subst 10452 150 6603 6664 10454
subst 10427 10428 10403 10451 10455
refl 10068
law 10457
subst 10426 10067 10403 10456 10458
subst 10073 10404 10338 10425 10459
subst 10073 10338 10075 10402 10460
subst 10073 10075 10070 10336 10461
mp 10071 10072 10462
intro 10463
mp 10065 10066 10464
intro 10465
mp 10059 3637 10466
intro 10467
gen 10468
mp 9716 3637 10469
intro 10470
dne 10471
mp 10049 3637 10472
intro 10473
gen 10474
mp 9719 3637 10475
intro 10476
dne 10477
mp 10041 3637 10478
intro 10479
gen 10480
mp 3066 3637 10481
intro 10482
dne 10483
mp 10034 3637 10484
intro 10485
gen 10486
mp 3069 3637 10487
intro 10488
dne 10489
intro 10490
intro 10491
gen 10492
gen 10493
gen 10494
gen 10495
mp 3092 10027 10496
intro 10497
+ 127 161
= 2291 10499
imp 10500 89
all 10501
imp 10502 89
= 2291 161
imp 10504 89
all 10505
imp 10506 89
= 2636 6778
imp 10508 89
all 10509
imp 10510 89
= 2636 142
imp 10512 89
all 10513
imp 10514 89
imp 10511 10515
imp 2640 10516
= 2836 18
imp 10518 89
all 10519
imp 10520 89
imp 10521 6022
imp 2879 10522
all 10523
spec 3047 127 3637
spec 10524 17 10525
spec 10517 163 10526
= 163 163
spec 10505 5 3637
refl 163
law 10530
mp 10528 10529 10531
intro 10532
mp 10507 10527 10533
= 504 3049
spec 10501 1 3637
= 1 10499
refl 3049
law 10538
subst 10537 3049 3050 3637 10539
+ 0 3093
= 1 10541
= 10541 1
+ 0 2465
spec 3 2465 3637
= 10541 2
refl 3050
law 10547
subst 10546 504 2465 7858 10548
subst 10543 10544 2465 10545 10549
subst 10542 3050 2465 10550 10548
subst 7018 2465 3050 10551 7858
subst 7018 3050 3049 10540 10552
mp 10535 10536 10553
intro 10554
mp 10503 10534 10555
mp 3119 3637 10556
intro 10557
gen 10558
mp 3053 3637 10559
intro 10560
dne 10561
mp 508 3637 10562
intro 10563
gen 10564
mp 3056 3637 10565
intro 10566
dne 10567
intro 10568
gen 10569
gen 10570
mp 3060 10498 10571
intro 10572
+ 5 17
= 504 10574
imp 10575 89
all 10576
imp 10577 89
= 2291 18
imp 10579 89
all 10580
imp 10581 89
imp 10582 2295
imp 6016 10583
= 2636 18
imp 10585 89
all 10586
imp 10587 89
imp 10588 2640
imp 2721 10589
all 10590
spec 3042 17 3637
spec 10591 1 10592
spec 10584 5 10593
mp 2380 10594 3637
spec 6696 1 6697
subst 2295 8 13 10596 3637
mp 10578 10595 10597
intro 10598
intro 10599
gen 10600
gen 10601
gen 10602
mp 3048 10573 10603
intro 10604
+ 127 17
= 2291 10606
imp 10607 89
all 10608
= 2636 127
imp 10610 89
all 10611
imp 10612 89
+ 259 1
= 10614 142
imp 10615 89
all 10616
imp 10617 89
spec 102 142 3637
subst 2879 0 17 9293 10619
intro 10620
= 128 0
imp 10622 89
all 10623
imp 10624 89
spec 2950 17 3637
+ 127 142
+ 10627 1
+ 0 142
= 10628 10629
imp 10630 89
all 10631
imp 10632 89
+ 0 5
= 6837 10634
imp 10635 89
all 10636
imp 10637 89
= 143 0
imp 10639 89
all 10640
imp 10641 89
imp 10638 10642
+ 720 1
= 10644 18
imp 10645 89
all 10646
imp 10647 89
= 2689 17
imp 10649 89
all 10650
imp 10651 89
imp 10648 10652
all 10653
spec 181 17 3637
spec 10654 0 10655
spec 10643 127 10656
= 10614 10629
imp 10658 89
all 10659
imp 10660 89
= 10628 259
imp 10662 89
all 10663
imp 10664 89
+ 142 260
+ 10666 1
= 10667 1701
imp 10668 89
all 10669
imp 10670 89
+ 1701 1
= 10672 5
imp 10673 89
all 10674
imp 10675 89
= 10667 5
imp 10677 89
all 10678
imp 10679 89
imp 10676 10680
imp 10671 10681
+ 260 401
+ 10683 1
= 10684 17
imp 10685 89
all 10686
imp 10687 89
= 10684 5
imp 10689 89
all 10690
imp 10691 89
imp 123 10692
imp 10688 10693
all 10694
+ 17 127
spec 140 10696 3637
spec 10695 10606 10697
spec 10682 1252 10698
= 10696 10606
= 10627 1
imp 10701 10680
spec 125 10696 3637
spec 10702 10606 10703
= 1 259
spec 6629 17 6630
refl 10606
law 10707
subst 10705 10606 10696 10706 10708
mp 10700 10704 10709
mp 10665 10699 10710
= 143 10629
imp 10712 89
all 10713
imp 10714 89
= 10672 260
imp 10716 89
all 10717
imp 10718 89
imp 6048 10676
imp 10719 10720
+ 401 260
+ 10722 1
= 10723 17
imp 10724 89
all 10725
imp 10726 89
= 10723 5
imp 10728 89
all 10729
imp 10730 89
imp 123 10731
imp 10727 10732
all 10733
spec 140 10606 3637
spec 10734 127 10735
spec 10721 1252 10736
mp 10618 10737 3637
= 127 1252
imp 4706 6048
spec 125 127 3637
spec 10740 1252 10741
= 1 10629
spec 3 127 3637
refl 1252
law 10745
subst 10743 1252 127 10744 10746
mp 10739 10742 10747
mp 10715 10738 10748
mp 10661 10711 10749
mp 10633 10657 10750
mp 10625 10626 10751
mp 2247 10621 10752
intro 10753
= 8734 142
imp 10755 89
all 10756
imp 10757 89
= 10614 3061
imp 10759 89
all 10760
imp 10761 89
= 10672 5555
imp 10763 89
all 10764
imp 10765 89
+ 5555 1
= 10767 5
imp 10768 89
all 10769
imp 10770 89
imp 10771 10676
imp 10766 10772
spec 10734 2291 10735
spec 10773 127 10774
= 10606 2291
= 259 1
imp 10777 10676
spec 125 10606 3637
spec 10778 2291 10779
= 1 3061
refl 2291
law 10782
subst 10781 2291 10606 3637 10783
mp 10776 10780 10784
mp 10762 10775 10785
= 8521 142
imp 10787 89
all 10788
imp 10789 89
= 8734 7691
imp 10791 89
all 10792
imp 10793 89
* 401 127
= 10767 10795
imp 10796 89
all 10797
imp 10798 89
+ 10795 1
= 10800 5
imp 10801 89
all 10802
imp 10803 89
imp 10804 10771
imp 10799 10805
+ 9745 1
= 10807 17
imp 10808 89
all 10809
imp 10810 89
= 10807 5
imp 10812 89
all 10813
imp 10814 89
imp 123 10815
imp 10811 10816
all 10817
spec 140 2291 3637
spec 10818 3093 10819
spec 10806 127 10820
= 2689 260
imp 10822 89
all 10823
imp 10824 89
= 1123 401
imp 10826 89
all 10827
imp 10828 89
= 10767 5572
imp 10830 89
all 10831
imp 10832 89
imp 123 10833
imp 10829 10834
= 3862 363
imp 10836 89
all 10837
imp 10838 89
+ 9909 1
= 10840 5583
imp 10841 89
all 10842
imp 10843 89
imp 123 10844
imp 10839 10845
all 10846
= 3965 127
imp 10848 89
all 10849
imp 10850 89
+ 10078 1
= 10852 163
imp 10853 89
all 10854
imp 10855 89
imp 123 10856
imp 10851 10857
all 10858
all 10859
spec 172 142 3637
spec 10860 142 10861
spec 10847 1 10862
spec 10835 5 10863
spec 107 142 3637
mp 10825 10864 10865
imp 538 530
spec 221 5 3637
spec 10867 1 10868
mp 215 10869 3637
mp 219 10866 10870
mp 10794 10821 10871
= 3093 127
= 7691 1
imp 10874 10804
spec 125 3093 3637
spec 10875 127 10876
mp 10873 10877 3637
mp 10790 10872 10878
mp 10758 10786 10879
mp 10618 10754 10880
mp 10613 3637 10881
intro 10882
= 2836 142
imp 10884 89
all 10885
imp 10886 89
spec 10885 1 3637
= 8290 259
+ 1 5572
= 10890 6628
= 5572 142
imp 10891 10892
+ 1 9909
= 10894 13
= 9909 5
imp 10895 10896
all 10897
spec 46 2636 3637
spec 10898 127 10899
spec 10893 142 10900
= 9411 1
+ 7691 2636
+ 10795 5572
= 10904 1
* 260 25
* 401 150
= 10907 1
= 10907 2836
refl 10906
law 10910
subst 10909 25 5 3637 10911
subst 10908 3061 259 3637 10912
= 1 10907
* 401 128
+ 10795 2836
= 10915 10916
* 363 8
+ 5583 3907
= 10918 10919
all 10920
spec 74 260 3637
spec 10921 17 10922
spec 10917 1 10923
subst 10914 10906 10903 10924 10911
subst 10905 10906 259 10913 10925
= 9411 10890
= 1 10795
refl 7691
law 10929
subst 10928 7691 142 3637 10930
refl 8290
law 10932
subst 10927 142 7691 10931 10933
subst 10902 10903 259 10926 10934
mp 10889 10901 10935
mp 10610 10888 10936
intro 10937
mp 10887 3637 10938
intro 10939
gen 10940
mp 122 3637 10941
intro 10942
dne 10943
mp 10613 3637 10944
intro 10945
mp 215 10883 10946
intro 10947
dne 10948
mp 10613 3637 10949
intro 10950
gen 10951
mp 10609 3637 10952
intro 10953
dne 10954
mp 6016 3637 10955
intro 10956
gen 10957
mp 507 3637 10958
intro 10959
dne 10960
intro 10961
intro 10962
gen 10963
gen 10964
gen 10965
mp 3043 10605 10966
intro 10967
mp 3018 3637 3637
intro 10969
intro 10970
mp 3020 3637 10971
intro 10972
dne 10973
mp 534 3637 3637
intro 10975
intro 10976
mp 3017 10974 10977
intro 10978
dne 10979
mp 534 3637 10980
mp 3020 3637 9462
intro 10982
dne 10983
mp 661 3637 10984
imp 742 661
imp 617 10986
all 10987
imp 10988 89
imp 7370 10989
imp 10990 89
imp 10991 89
imp 7490 10992
mp 10991 3637 3637
intro 10994
intro 10995
mp 10993 3637 10996
intro 10997
dne 10998
mp 10988 3637 3637
intro 11000
intro 11001
mp 10990 10999 11002
intro 11003
dne 11004
spec 10987 1 11005
mp 742 11006 3637
mp 661 11007 3637
intro 11008
intro 11009
gen 11010
mp 3024 10985 11011
intro 11012
mp 3027 10981 11013
intro 11014
intro 11015
gen 11016
gen 11017
gen 11018
mp 3034 10968 11019
intro 11020
imp 2989 89
all 11022
imp 11023 89
imp 8514 89
all 11025
imp 11026 89
spec 11025 1 3637
imp 3160 8514
imp 3201 8544
all 11030
imp 8636 8570
all 11032
all 11033
spec 2993 127 3637
spec 11034 17 11035
spec 11031 5 11036
spec 11029 1 11037
mp 2966 11038 3637
mp 2989 11028 11039
intro 11040
mp 11027 3637 11041
intro 11042
gen 11043
mp 2968 3637 11044
intro 11045
dne 11046
mp 11024 3637 11047
intro 11048
gen 11049
mp 2971 9199 11050
intro 11051
dne 11052
mp 3010 3637 11053
intro 11054
= 5 5
imp 206 11056
+ 59 17
= 11058 17
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
imp 201 11063
imp 11064 89
imp 495 11065
imp 11066 89
imp 11057 11067
imp 11068 89
spec 3008 5 3637
intro 6726
mp 11057 3637 11071
mp 11066 11072 9262
intro 11073
mp 11069 11070 11074
intro 11075
mp 3010 3637 11076
intro 11077
mp 207 11055 11078
intro 11079
dne 11080
gen 11081
gen 11082
mp 3012 11021 11083
intro 11084
mp 2977 3637 9297
mp 668 3637 9290
spec 2980 5 3637
mp 2965 3637 8651
intro 11089
dne 11090
mp 2963 11088 11091
intro 11092
mp 2982 11087 11093
intro 11094
intro 11095
mp 2986 11086 11096
intro 11097
intro 11098
gen 11099
gen 11100
gen 11101
gen 11102
mp 2994 11085 11103
intro 11104
spec 587 1 3637
mp 495 11106 3637
imp 8422 89
all 11108
imp 11109 89
imp 8435 89
all 11111
imp 11112 89
subst 2321 5 208 3637 6726
= 7 183
imp 11115 89
all 11116
imp 11117 89
+ 1418 5
= 11119 142
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
imp 11118 11124
imp 11125 89
imp 11126 89
all 11127
spec 565 1 3637
spec 564 17 11129
+ 6237 1
= 11131 260
imp 11132 89
imp 8055 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
= 7 322
imp 11142 89
all 11143
imp 11144 89
+ 805 1
= 11146 401
imp 11147 89
imp 11145 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
spec 11154 1 3637
imp 823 11121
imp 11158 89
spec 11136 5 3637
mp 823 3637 3637
mp 11120 11161 3637
intro 11162
mp 11159 11160 11163
intro 11164
mp 11138 11157 11165
intro 11166
mp 11156 3637 11167
intro 11168
gen 11169
mp 11122 3637 11170
intro 11171
dne 11172
intro 11173
mp 11123 3637 3637
intro 11175
intro 11176
mp 11125 3637 11177
intro 11178
dne 11179
mp 11123 11174 11180
intro 11181
mp 11118 3637 3637
intro 11183
intro 11184
mp 11125 3637 11185
intro 11186
dne 11187
mp 11118 11182 11188
intro 11189
mp 11126 11190 3637
mp 11141 3637 11191
intro 11192
gen 11193
mp 11128 11130 11194
intro 11195
dne 11196
subst 11113 208 5 11114 11197
mp 11110 3637 11198
intro 11199
gen 11200
mp 211 11107 11201
intro 11202
dne 11203
intro 11204
gen 11205
gen 11206
mp 2975 11105 11207
intro 11208
mp 102 3637 7803
spec 92 1 3637
mp 92 3637 11211
intro 3637
intro 11213
gen 11214
mp 2954 11212 11215
intro 11216
mp 2957 11210 11217
intro 11218
gen 11219
mp 2961 11209 11220
intro 11221
spec 229 1 3637
spec 228 0 11223
mp 2949 11224 3637
mp 112 11225 9193
intro 11226
gen 11227
mp 2951 11222 11228
intro 11229
= 51 1
imp 11231 89
imp 2936 11232
spec 204 51 3637
spec 11233 1 11234
mp 2936 3637 3637
intro 11236
intro 11237
mp 2942 3637 11238
intro 11239
dne 11240
mp 2936 11235 11241
subst 2937 1 51 3637 4049
mp 11231 11242 11243
intro 11244
spec 2931 1 3637
mp 2930 11246 3637
mp 1357 11245 11247
intro 11248
intro 11249
gen 11250
mp 2946 11230 11251
intro 11252
spec 2925 1 3637
spec 2924 51 11254
mp 2930 11255 3637
mp 97 11256 7510
intro 11257
gen 11258
mp 2932 11253 11259
intro 11260
imp 530 3202
imp 136 11262
spec 229 5 3637
spec 11263 1 11264
imp 207 136
imp 2380 11266
spec 2915 5 3637
spec 11267 1 11268
mp 2415 11269 3637
mp 207 11270 3637
mp 123 11265 11271
spec 2915 1 3637
spec 2914 5 11273
mp 534 11274 3637
mp 5706 11275 3637
mp 219 11272 11276
mp 119 3637 11277
intro 11278
subst 119 0 5 7797 3637
intro 11280
= 48 17
imp 11282 89
all 11283
imp 11284 89
spec 2921 5 3637
subst 661 1 0 3637 3637
mp 11285 11286 11287
mp 1476 11281 11288
subst 2937 1 5 11289 4049
mp 119 3637 11290
intro 11291
mp 207 11279 11292
intro 11293
dne 11294
mp 119 3637 11295
intro 11296
subst 3202 0 1 9258 3637
intro 11298
spec 2921 1 3637
subst 534 5 0 3637 3637
mp 2920 11300 11301
mp 206 11299 11302
mp 119 3637 11303
intro 11304
mp 5706 11297 11305
intro 11306
dne 11307
intro 11308
intro 11309
gen 11310
gen 11311
mp 2926 11261 11312
intro 11313
spec 49 1 3637
= 1 8668
refl 48
law 11317
subst 11316 48 5 3637 11318
subst 3202 48 0 11315 11319
mp 1476 3637 11320
intro 11321
gen 11322
mp 2919 3637 11323
intro 11324
dne 11325
intro 11326
gen 11327
mp 2922 11314 11328
intro 11329
= 8415 17
imp 11331 89
all 11332
imp 11333 89
= 128 163
imp 11335 89
all 11336
imp 11337 89
= 143 161
imp 11339 89
all 11340
imp 11341 89
= 162 5
imp 11343 89
all 11344
imp 11345 89
imp 11346 872
imp 11342 11347
imp 123 6048
imp 10652 11349
all 11350
spec 140 17 3637
spec 11351 70 11352
spec 11348 5 11353
= 143 3093
imp 11355 89
all 11356
imp 11357 89
imp 495 11358
spec 525 17 3637
spec 11359 1 11360
mp 495 11361 9198
mp 11338 11354 11362
imp 9669 11346
spec 125 70 3637
spec 11364 5 11365
mp 2412 11366 3637
mp 11334 11363 11367
intro 11368
= 163 504
subst 11370 1 0 3637 7478
subst 9669 8455 0 8471 11371
subst 3202 70 0 11372 9682
mp 1476 3637 11373
intro 11374
mp 207 11369 11375
mp 132 3637 11376
intro 11377
gen 11378
mp 2414 3637 11379
intro 11380
dne 11381
intro 11382
intro 11383
gen 11384
gen 11385
mp 2916 11330 11386
intro 11387
mp 2400 3637 5840
intro 11389
dne 11390
mp 2397 11391 3637
mp 206 3637 11392
intro 11393
imp 2278 2870
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 2835 2296
imp 2289 11400
imp 11401 89
imp 11399 11402
imp 11403 89
imp 11404 89
imp 2854 11405
imp 11406 89
imp 11407 89
imp 2246 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 11413 206
imp 7370 89
imp 3611 206
all 11416
imp 2381 11417
spec 2905 5 3637
spec 11418 17 11419
mp 11415 11420 3637
spec 11414 1 11421
mp 2396 3637 3637
intro 11423
intro 11424
mp 2400 3637 11425
intro 11426
dne 11427
mp 2327 11428 3637
mp 2395 11422 11429
mp 206 3637 11430
intro 11431
mp 2397 11394 11432
intro 11433
dne 11434
intro 11435
gen 11436
intro 11437
gen 11438
gen 11439
mp 2912 11388 11440
intro 11441
imp 2245 257
imp 2247 257
imp 466 2264
all 11445
all 11446
imp 11447 1345
imp 11448 89
imp 11449 89
imp 278 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
= 2465 127
imp 11459 89
imp 11458 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 3119 89
imp 2290 11466
imp 2289 11467
imp 11468 89
imp 11465 11469
imp 11470 89
imp 11471 89
imp 11444 11472
imp 11473 89
imp 11474 89
imp 11443 11475
imp 11476 89
imp 2693 257
imp 2333 257
imp 466 2619
all 11480
all 11481
imp 11482 1345
imp 11483 89
imp 11484 89
imp 278 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 2366
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 2376 2641
imp 2603 11499
imp 11500 89
imp 11498 11501
imp 11502 89
imp 11503 89
imp 11479 11504
imp 11505 89
imp 11506 89
imp 11478 11507
imp 11508 89
imp 11509 2247
imp 2733 11510
imp 3866 1121
imp 4321 1121
imp 283 3883
all 11514
all 11515
imp 11516 4287
imp 11517 89
imp 11518 89
imp 278 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
= 2465 401
imp 11528 89
imp 11527 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
= 3907 127
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
imp 7744 11539
imp 3906 11540
imp 11541 89
imp 11534 11542
imp 11543 89
imp 11544 89
imp 11513 11545
imp 11546 89
imp 11547 89
imp 11512 11548
imp 11549 89
imp 4321 1476
= 64 401
imp 11552 89
imp 3897 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 7744 3912
imp 3906 11559
imp 11560 89
imp 11558 11561
imp 11562 89
imp 11563 89
imp 11551 11564
imp 11565 89
imp 11566 89
imp 3867 11567
imp 11568 89
imp 11569 8739
imp 11550 11570
all 11571
all 11572
imp 3969 2333
imp 4323 2333
imp 357 3986
all 11576
all 11577
imp 11578 2657
imp 11579 89
imp 11580 89
imp 278 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
= 2465 363
imp 11590 89
imp 11589 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
= 4010 127
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
imp 4379 11601
imp 4009 11602
imp 11603 89
imp 11596 11604
imp 11605 89
imp 11606 89
imp 11575 11607
imp 11608 89
imp 11609 89
imp 11574 11610
imp 11611 89
imp 4323 1476
imp 4000 4369
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 4379 4015
imp 4009 11619
imp 11620 89
imp 11618 11621
imp 11622 89
imp 11623 89
imp 11613 11624
imp 11625 89
imp 11626 89
imp 3970 11627
imp 11628 89
imp 11629 2892
imp 11612 11630
all 11631
all 11632
all 11633
imp 4162 2333
imp 357 4179
all 11636
all 11637
imp 11638 2657
imp 11639 89
imp 11640 89
imp 278 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 2825
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 4536 89
imp 2835 11655
imp 4202 11656
imp 11657 89
imp 11654 11658
imp 11659 89
imp 11660 89
imp 2793 11661
imp 11662 89
imp 11663 89
imp 11635 11664
imp 11665 89
imp 4193 2870
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 2835 4208
imp 4202 11672
imp 11673 89
imp 11671 11674
imp 11675 89
imp 11676 89
imp 2854 11677
imp 11678 89
imp 11679 89
imp 4163 11680
imp 11681 89
imp 11682 2892
imp 11666 11683
all 11684
all 11685
all 11686
all 11687
spec 2899 127 3637
spec 11688 17 11689
spec 11634 5 11690
spec 11573 1 11691
spec 2895 0 11692
spec 11511 17 11693
mp 2307 11694 3637
mp 11443 3637 9255
mp 11444 3637 9255
imp 466 2350
all 11698
all 11699
imp 11700 470
imp 11701 89
imp 11702 89
imp 278 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
* 51 17
= 11712 17
imp 11713 89
imp 11711 11714
imp 11715 89
spec 11463 51 3637
spec 2163 127 3637
mp 11711 3637 11718
spec 56 17 3637
mp 11713 11719 11720
intro 11721
mp 11716 11717 11722
intro 11723
mp 11465 3637 11724
mp 11468 11725 11214
intro 11726
mp 11471 11697 11727
intro 11728
mp 11474 11696 11729
intro 11730
mp 11477 11695 11731
mp 1476 3637 11732
intro 11733
gen 11734
mp 2309 3637 11735
intro 11736
dne 11737
intro 11738
gen 11739
intro 11740
gen 11741
gen 11742
mp 2906 11442 11743
intro 11744
imp 2791 89
imp 4270 4706
imp 6048 11747
spec 229 127 3637
spec 11748 5 11749
imp 2823 3295
all 11751
imp 11752 2674
imp 2674 11752
imp 11754 89
imp 11753 11755
imp 2868 2869
all 11757
imp 5698 11552
all 11759
imp 11527 3854
all 11761
imp 11762 8981
imp 8981 11762
imp 11764 89
imp 11763 11765
imp 11766 89
imp 3912 11767
imp 11760 11768
imp 7744 11769
imp 3906 11770
imp 4000 4368
all 11772
imp 1058 3986
all 11774
all 11775
imp 11776 4356
imp 11777 89
imp 11778 89
imp 278 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 11787 3957
all 11788
imp 11789 7165
imp 7165 11789
imp 11791 89
imp 11790 11792
imp 11793 89
imp 4015 11794
imp 11773 11795
imp 4379 11796
imp 4009 11797
all 11798
imp 4193 2279
all 11800
imp 1522 4179
all 11802
all 11803
= 400 1528
imp 11805 89
all 11806
imp 11807 89
+ 1533 127
= 17 11809
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
imp 11808 11814
imp 11815 89
imp 11816 89
imp 11804 11817
imp 11818 89
imp 11819 89
imp 278 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 742
all 11829
= 3862 17
imp 11831 89
all 11832
imp 11833 89
imp 11830 11834
imp 11834 11830
imp 11836 89
imp 11835 11837
imp 11838 89
imp 4208 11839
imp 11801 11840
imp 2290 11841
imp 4202 11842
all 11843
all 11844
imp 1387 4340
all 11846
all 11847
imp 11848 1406
imp 11849 89
imp 11850 89
imp 278 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11859 2279
all 11860
imp 357 4340
all 11862
all 11863
imp 11864 2657
imp 11865 89
imp 11866 89
imp 278 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 11875 742
all 11876
imp 11877 2674
imp 2674 11877
imp 11879 89
imp 11878 11880
imp 11881 89
imp 4385 11882
imp 11861 11883
imp 2290 11884
imp 4378 11885
all 11886
all 11887
all 11888
spec 2687 260 3637
spec 11889 127 11890
spec 11845 142 11891
spec 11799 5 11892
spec 11771 1 11893
= 3862 5
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 11899 8757
spec 251 260 3637
spec 11900 51 11901
mp 11746 11902 3637
mp 2834 11894 11903
mp 2835 11904 3637
imp 4321 2247
imp 5698 11553
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11911 11561
imp 11912 89
imp 11913 89
imp 11906 11914
imp 11915 89
imp 11916 89
imp 5683 11917
imp 11918 89
imp 11919 11760
imp 11629 11773
all 11921
imp 4219 11801
all 11923
all 11924
spec 2745 260 3637
spec 11925 142 11926
spec 11922 5 11927
spec 11920 1 11928
mp 2891 11929 3637
mp 11758 11905 11930
imp 11919 11560
imp 11629 11620
all 11933
imp 4219 4210
all 11935
all 11936
spec 2750 260 3637
spec 11937 142 11938
spec 11934 5 11939
spec 11932 1 11940
mp 2891 11941 3637
mp 2834 11942 11903
mp 2835 11943 3637
mp 2880 11931 11944
mp 11753 3637 3637
intro 11946
intro 11947
mp 11756 11945 11948
intro 11949
dne 11950
imp 11527 11553
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 11561
imp 11957 89
imp 11958 89
imp 11513 11959
imp 11960 89
imp 11961 89
imp 11512 11962
imp 11963 89
imp 11964 11762
imp 4000 3957
all 11966
imp 11629 11967
all 11968
imp 4193 742
all 11970
imp 4219 11971
all 11972
all 11973
spec 2757 260 3637
spec 11974 142 11975
spec 11969 127 11976
spec 11965 17 11977
mp 2852 11978 3637
mp 11752 11951 11979
mp 2674 11750 11980
imp 2868 3295
all 11982
imp 11983 7964
imp 7964 11983
imp 11985 89
imp 11984 11986
imp 2823 2824
all 11988
imp 11527 11552
all 11990
imp 5698 3854
all 11992
imp 11993 8977
imp 8977 11993
imp 11995 89
imp 11994 11996
imp 11997 89
imp 3912 11998
imp 11991 11999
imp 7744 12000
imp 3906 12001
imp 11589 3957
all 12003
imp 12004 2674
imp 2674 12004
imp 12006 89
imp 12005 12007
imp 12008 89
imp 4015 12009
imp 11773 12010
imp 4379 12011
imp 4009 12012
all 12013
imp 283 4179
all 12015
all 12016
imp 12017 4287
imp 12018 89
imp 12019 89
imp 278 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12028 742
all 12029
imp 12030 10652
imp 10652 12030
imp 12032 89
imp 12031 12033
imp 12034 89
imp 4208 12035
imp 11801 12036
imp 2290 12037
imp 4202 12038
all 12039
all 12040
spec 11889 5 11890
spec 12041 142 12042
spec 12014 127 12043
spec 12002 17 12044
mp 2834 12045 11903
mp 2835 12046 3637
imp 11964 11991
spec 11922 127 11927
spec 12048 17 12049
mp 2852 12050 3637
mp 11989 12047 12051
imp 11964 11560
spec 11934 127 11939
spec 12053 17 12054
mp 2852 12055 3637
mp 2834 12056 11903
mp 2835 12057 3637
mp 2841 12052 12058
mp 11984 3637 3637
intro 12060
intro 12061
mp 11987 12059 12062
intro 12063
dne 12064
imp 11919 11993
spec 11969 5 11976
spec 12066 1 12067
mp 2891 12068 3637
mp 11983 12065 12069
mp 7964 11981 12070
mp 2892 3637 12071
intro 12072
imp 5698 2761
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
imp 12078 5665
imp 12079 89
imp 12080 89
imp 5888 12081
imp 12082 89
imp 12083 89
imp 5683 12084
imp 12085 89
imp 12086 2247
imp 4000 2761
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 2767 4015
imp 4009 12093
imp 12094 89
imp 12092 12095
imp 12096 89
imp 12097 89
imp 2759 12098
imp 12099 89
imp 12100 89
imp 3970 12101
imp 12102 89
imp 12103 1476
all 12104
spec 2781 260 3637
spec 12105 5 12106
spec 12087 1 12107
imp 206 2247
= 2710 5
imp 12110 89
imp 5698 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
= 3907 17
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
imp 207 12121
imp 3906 12122
imp 12123 89
imp 12116 12124
imp 12125 89
imp 12126 89
imp 12109 12127
imp 12128 89
imp 12129 89
imp 5683 12130
imp 12131 89
subst 12132 142 0 3637 3637
mp 5651 12108 12133
subst 2321 5 0 12134 6726
imp 257 2333
imp 7796 89
imp 2823 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 2767 2841
imp 2834 12143
imp 12144 89
imp 12142 12145
imp 12146 89
imp 12147 89
imp 12136 12148
imp 12149 89
imp 12150 89
imp 2792 12151
imp 12152 89
imp 257 1121
imp 11527 2761
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 12159 5665
imp 12160 89
imp 12161 89
imp 12154 12162
imp 12163 89
imp 12164 89
imp 11512 12165
imp 12166 89
imp 12167 1121
spec 12105 127 12106
spec 12168 17 12169
imp 206 1121
= 6731 5
imp 12172 89
imp 11527 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
= 3907 142
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
imp 207 12183
imp 3906 12184
imp 12185 89
imp 12178 12186
imp 12187 89
imp 12188 89
imp 12171 12189
imp 12190 89
imp 12191 89
imp 11512 12192
imp 12193 89
subst 12194 142 0 3637 3637
mp 12153 12170 12195
subst 4706 0 5 12135 12196
mp 2892 3637 12197
intro 12198
mp 2835 12073 12199
intro 12200
dne 12201
mp 2892 3637 12202
intro 12203
imp 11919 5683
imp 11629 3970
all 12206
imp 4219 4163
all 12208
all 12209
spec 2786 260 3637
spec 12210 142 12211
spec 12207 5 12212
spec 12205 1 12213
mp 2891 12214 3637
mp 2791 12215 3637
subst 2321 5 0 12216 6726
imp 11964 11512
spec 12207 127 12212
spec 12218 17 12219
mp 2852 12220 3637
mp 2791 12221 3637
subst 4706 0 5 12217 12222
mp 2892 3637 12223
intro 12224
mp 11746 12204 12225
intro 12226
dne 12227
intro 12228
intro 12229
gen 12230
gen 12231
gen 12232
gen 12233
gen 12234
gen 12235
mp 2900 11745 12236
intro 12237
mp 2245 3637 3637
intro 12239
mp 2298 3637 3637
intro 12241
intro 12242
mp 2300 3637 12243
intro 12244
dne 12245
mp 2298 12240 12246
intro 12247
mp 2285 3637 3637
intro 12249
intro 12250
mp 2300 3637 12251
intro 12252
dne 12253
mp 2285 12248 12254
intro 12255
mp 2301 3637 3637
intro 12257
intro 12258
mp 2303 3637 12259
intro 12260
dne 12261
mp 2301 12256 12262
intro 12263
mp 2248 3637 3637
intro 12265
intro 12266
mp 2303 3637 12267
intro 12268
dne 12269
mp 2248 12264 12270
intro 12271
mp 2304 3637 3637
intro 12273
intro 12274
mp 2306 3637 12275
intro 12276
dne 12277
mp 2304 12272 12278
intro 12279
mp 2246 3637 3637
intro 12281
intro 12282
mp 2306 3637 12283
intro 12284
dne 12285
mp 2246 12280 12286
intro 12287
mp 2307 12288 3637
intro 12289
intro 12290
gen 12291
gen 12292
gen 12293
gen 12294
mp 2787 12238 12295
intro 12296
mp 257 3637 8093
intro 12298
mp 2769 3637 3637
intro 12300
intro 12301
mp 2771 3637 12302
intro 12303
dne 12304
mp 2769 12299 12305
intro 12306
mp 2766 3637 3637
intro 12308
intro 12309
mp 2771 3637 12310
intro 12311
dne 12312
mp 2766 12307 12313
intro 12314
mp 2772 3637 3637
intro 12316
intro 12317
mp 2774 3637 12318
intro 12319
dne 12320
mp 2772 12315 12321
intro 12322
mp 2759 3637 3637
intro 12324
intro 12325
mp 2774 3637 12326
intro 12327
dne 12328
mp 2759 12323 12329
intro 12330
mp 2775 3637 3637
intro 12332
intro 12333
mp 2777 3637 12334
intro 12335
dne 12336
mp 2775 12331 12337
intro 12338
mp 2332 3637 3637
intro 12340
intro 12341
mp 2777 3637 12342
intro 12343
dne 12344
mp 2332 12339 12345
intro 12346
mp 2778 12347 3637
intro 12348
gen 12349
gen 12350
gen 12351
mp 2782 12297 12352
intro 12353
spec 740 5 3637
imp 2709 2711
imp 2852 12356
= 2710 401
imp 12358 89
imp 11527 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
imp 7744 12121
imp 3906 12365
imp 12366 89
imp 12364 12367
imp 12368 89
imp 12369 89
imp 11513 12370
imp 12371 89
imp 12372 89
imp 11512 12373
imp 12374 89
imp 2823 2869
imp 12375 12376
all 12377
imp 3969 2247
imp 4323 2247
imp 395 3986
all 12381
all 12382
imp 12383 418
imp 12384 89
imp 12385 89
imp 278 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
= 2710 363
imp 12395 89
imp 12394 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
= 4010 17
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
imp 4379 12406
imp 4009 12407
imp 12408 89
imp 12401 12409
imp 12410 89
imp 12411 89
imp 12380 12412
imp 12413 89
imp 12414 89
imp 12379 12415
imp 12416 89
imp 3897 11552
imp 12417 12418
all 12419
all 12420
imp 4162 2247
imp 395 4179
all 12423
all 12424
imp 12425 418
imp 12426 89
imp 12427 89
imp 278 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 2712
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
= 4203 17
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
imp 2376 12446
imp 4202 12447
imp 12448 89
imp 12441 12449
imp 12450 89
imp 12451 89
imp 2695 12452
imp 12453 89
imp 12454 89
imp 12422 12455
imp 12456 89
imp 4000 2279
imp 12457 12458
all 12459
all 12460
all 12461
spec 2739 142 3637
spec 12462 127 12463
spec 12421 17 12464
spec 12378 5 12465
spec 12357 1 12466
mp 2733 12467 3637
mp 2278 12468 3637
mp 2279 12355 12469
intro 12470
intro 12471
gen 12472
intro 12473
gen 12474
gen 12475
gen 12476
gen 12477
mp 2758 12354 12478
intro 12479
mp 2289 3637 3637
mp 2290 12481 3637
intro 12482
mp 2298 12483 12246
intro 12484
mp 2285 12485 12254
intro 12486
mp 2301 12487 12262
intro 12488
mp 2248 12489 12270
intro 12490
mp 2304 12491 12278
intro 12492
mp 2246 12493 12286
intro 12494
mp 2307 12495 3637
intro 12496
intro 12497
intro 12498
gen 12499
gen 12500
gen 12501
gen 12502
mp 2751 12480 12503
intro 12504
intro 12469
gen 12506
intro 12507
gen 12508
gen 12509
gen 12510
gen 12511
mp 2746 12505 12512
intro 12513
= 5534 142
imp 2698 2570
imp 12516 89
imp 12517 89
imp 278 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 2812 380
imp 12527 89
imp 12528 89
imp 278 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 2823 119
imp 12537 12538
imp 11516 1102
imp 12540 89
imp 12541 89
imp 278 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 11527 119
imp 12550 12551
all 12552
imp 3989 1441
imp 12554 89
imp 12555 89
imp 278 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 4000 119
imp 12564 12565
all 12566
all 12567
spec 2492 260 3637
spec 12568 127 12569
spec 12553 1 12570
spec 12539 5 12571
mp 2709 12572 3637
mp 12526 12573 3637
subst 2824 1 5 12574 3637
intro 12575
mp 2711 3637 3637
intro 12577
intro 12578
mp 2713 3637 12579
intro 12580
dne 12581
mp 2711 12576 12582
intro 12583
mp 2709 3637 3637
intro 12585
intro 12586
mp 2713 3637 12587
intro 12588
dne 12589
mp 2709 12584 12590
intro 12591
mp 2714 12592 3637
mp 12515 3637 12593
intro 12594
gen 12595
mp 2716 3637 12596
intro 12597
dne 12598
intro 12599
mp 2724 3637 3637
intro 12601
intro 12602
mp 2726 3637 12603
intro 12604
dne 12605
mp 2724 12600 12606
intro 12607
mp 2717 3637 3637
intro 12609
intro 12610
mp 2726 3637 12611
intro 12612
dne 12613
mp 2717 12608 12614
intro 12615
mp 2727 3637 3637
intro 12617
intro 12618
mp 2729 3637 12619
intro 12620
dne 12621
mp 2727 12616 12622
intro 12623
mp 2695 3637 3637
intro 12625
intro 12626
mp 2729 3637 12627
intro 12628
dne 12629
mp 2695 12624 12630
intro 12631
mp 2730 3637 3637
intro 12633
intro 12634
mp 2732 3637 12635
intro 12636
dne 12637
mp 2730 12632 12638
intro 12639
mp 2694 3637 3637
intro 12641
intro 12642
mp 2732 3637 12643
intro 12644
dne 12645
mp 2694 12640 12646
intro 12647
mp 2733 12648 3637
intro 12649
intro 12650
gen 12651
gen 12652
gen 12653
gen 12654
gen 12655
mp 2740 12514 12656
intro 12657
imp 2633 89
all 12659
imp 919 2809
all 12661
all 12662
imp 12663 995
imp 12664 89
imp 12665 89
imp 278 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
spec 2410 142 3637
spec 12677 5 12678
imp 283 2809
all 12680
all 12681
imp 12682 4287
imp 12683 89
imp 12684 89
imp 278 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
all 12694
imp 919 3883
all 12696
all 12697
imp 12698 995
imp 12699 89
imp 12700 89
imp 278 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
spec 2410 260 3637
spec 12712 142 12713
= 9937 260
imp 12715 89
all 12716
imp 12717 89
= 9937 3315
imp 12719 89
all 12720
imp 12721 89
* 10102 1
= 12723 163
imp 12724 89
all 12725
imp 12726 89
imp 12727 4014
imp 2290 12728
* 161 1
= 12730 3093
imp 12731 89
all 12732
imp 12733 89
imp 12734 2415
imp 2376 12735
all 12736
spec 2598 5 3637
spec 12737 401 12738
spec 12729 17 12739
subst 7795 5534 142 3637 7801
subst 8986 5534 0 7799 12741
mp 1121 3637 12742
intro 12743
mp 5706 12740 12744
= 12723 5
imp 12746 89
all 12747
imp 12748 89
subst 12749 142 5534 12741 3637
mp 12722 12745 12750
mp 11538 3637 12751
intro 12752
= 9937 5
imp 12754 89
all 12755
imp 12756 89
= 12723 17
imp 12758 89
all 12759
imp 12760 89
imp 2415 12749
imp 12761 12762
* 10283 1
= 12764 17
imp 12765 89
all 12766
imp 12767 89
= 12764 5
imp 12769 89
all 12770
imp 12771 89
imp 2415 12772
imp 12768 12773
all 12774
spec 2419 2421 3637
spec 12775 1 12776
spec 12763 142 12777
= 184 325
imp 12779 89
all 12780
imp 12781 89
imp 12782 2809
all 12783
all 12784
s 10283
+ 12786 1
s 402
* 12788 5
s 12789
= 12787 12790
imp 12791 89
all 12792
imp 12793 89
* 1 12790
+ 12795 10283
= 17 12796
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
imp 12794 12801
imp 12802 89
imp 12803 89
imp 12785 12804
imp 12805 89
imp 12806 89
imp 278 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
= 362 401
imp 12816 89
all 12817
imp 12818 89
= 323 363
imp 12820 89
all 12821
imp 12822 89
= 184 1062
imp 12824 89
all 12825
imp 12826 89
imp 12827 3883
all 12828
all 12829
* 260 279
s 12831
+ 12832 1
s 364
* 12834 5
s 12835
= 12833 12836
imp 12837 89
all 12838
imp 12839 89
* 1 12836
+ 12841 12831
= 17 12842
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
imp 12840 12847
imp 12848 89
imp 12849 89
imp 12830 12850
imp 12851 89
imp 12852 89
imp 278 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 1058 3883
all 12862
all 12863
imp 12864 4356
imp 12865 89
imp 12866 89
imp 278 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12875 12749
imp 12861 12876
imp 12823 12877
= 4657 324
imp 12879 89
all 12880
imp 12881 89
= 184 1526
imp 12883 89
all 12884
imp 12885 89
imp 12886 3986
all 12887
all 12888
s 325
* 12890 5
s 12891
= 362 12892
imp 12893 89
all 12894
imp 12895 89
* 1 12892
+ 12897 142
= 17 12898
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
imp 12896 12903
imp 12904 89
imp 12905 89
imp 12889 12906
imp 12907 89
imp 12908 89
imp 278 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 1522 3986
all 12918
all 12919
imp 12920 11817
imp 12921 89
imp 12922 89
imp 278 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
imp 12931 2415
imp 12917 12932
imp 12882 12933
all 12934
= 1116 127
imp 12936 89
all 12937
imp 12938 89
imp 1932 4179
all 12940
all 12941
imp 12942 1952
imp 12943 89
imp 12944 89
imp 278 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
all 12951
imp 12952 89
imp 4193 2415
imp 12953 12954
imp 12939 12955
all 12956
all 12957
imp 395 4340
all 12959
all 12960
imp 12961 2570
imp 12962 89
imp 12963 89
imp 278 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 11859 2415
imp 12972 12973
imp 147 12974
all 12975
all 12976
all 12977
spec 2588 401 3637
spec 12978 399 12979
spec 12958 260 12980
spec 12935 2421 12981
spec 12878 1 12982
= 1123 142
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
spec 11900 127 11901
mp 12988 12989 3637
mp 12819 12983 12990
imp 395 2809
all 12992
all 12993
imp 12994 2570
imp 12995 89
imp 12996 89
imp 278 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 357 3883
all 13006
all 13007
imp 13008 2657
imp 13009 89
imp 13010 89
imp 278 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
* 127 279
s 13020
+ 13021 1
= 13022 12836
imp 13023 89
all 13024
imp 13025 89
+ 12841 13020
= 17 13027
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
imp 13026 13032
imp 13033 89
imp 13034 89
imp 12830 13035
imp 13036 89
imp 13037 89
imp 278 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 13019 13046
imp 919 3986
all 13048
all 13049
imp 13050 995
imp 13051 89
imp 13052 89
imp 278 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 1010 3986
all 13062
all 13063
* 127 1054
s 13065
+ 13066 1
= 13067 1019
imp 13068 89
all 13069
imp 13070 89
+ 1024 13065
= 17 13072
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
imp 13071 13077
imp 13078 89
imp 13079 89
imp 13064 13080
imp 13081 89
imp 13082 89
imp 278 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 13061 13091
all 13092
spec 2240 401 3637
spec 13093 127 13094
spec 13047 5 13095
mp 13005 13096 3637
mp 12815 12991 13097
mp 12693 13098 3637
mp 12757 12778 13099
imp 12875 3295
spec 13101 1 3637
mp 12693 13102 3637
mp 617 13100 13103
mp 12718 12753 13104
intro 13105
imp 13019 2824
spec 13107 5 3637
mp 13005 13108 3637
mp 12515 13106 13109
mp 89 3637 13110
intro 13111
gen 13112
mp 12695 12714 13113
intro 13114
dne 13115
mp 89 3637 13116
intro 13117
gen 13118
mp 12660 12679 13119
intro 13120
dne 13121
intro 13122
dne 13123
intro 13124
mp 2675 3637 13125
imp 12994 418
imp 13127 89
imp 13128 89
imp 278 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
spec 12712 17 12713
imp 2415 2295
imp 6016 13141
all 13142
spec 2419 5 3637
spec 13143 1 13144
spec 2417 142 13145
imp 12682 1102
imp 13147 89
imp 13148 89
imp 278 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
= 3862 260
imp 13158 89
all 13159
imp 13160 89
imp 12864 1078
imp 13162 89
imp 13163 89
imp 278 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13019 2380
imp 13172 13173
imp 13161 13174
= 3965 401
imp 13176 89
all 13177
imp 13178 89
imp 12920 1542
imp 13180 89
imp 13181 89
imp 278 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
imp 283 3986
all 13191
all 13192
imp 13193 4287
imp 13194 89
imp 13195 89
imp 278 13196
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
imp 13204 2415
imp 13190 13205
imp 13179 13206
all 13207
= 4158 127
imp 13209 89
all 13210
imp 13211 89
imp 1487 4179
all 13213
all 13214
imp 13215 3815
imp 13216 89
imp 13217 89
imp 278 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
imp 13226 12954
imp 13212 13227
all 13228
all 13229
spec 12978 260 12979
spec 13230 127 13231
spec 13208 5 13232
spec 13175 1 13233
mp 12987 13234 3637
mp 13157 13235 3637
mp 13137 13236 3637
mp 2415 13146 13237
spec 615 17 3637
spec 13107 1 3637
mp 13137 13240 3637
mp 2711 13239 13241
intro 13242
mp 617 13238 13243
mp 9410 3637 13244
intro 13245
gen 13246
mp 13139 13140 13247
intro 13248
dne 13249
intro 13250
gen 13251
intro 13252
mp 2676 13126 13253
intro 13254
intro 13255
intro 13256
intro 13257
intro 13258
gen 13259
gen 13260
gen 13261
gen 13262
gen 13263
mp 2688 12658 13264
intro 13265
spec 506 1 3637
= 142 208
imp 13268 89
all 13269
spec 213 127 3637
mp 2376 13271 3637
= 163 17
* 163 208
= 13274 235
* 161 208
* 127 208
= 13276 13277
= 161 127
imp 13278 13279
* 2516 208
= 13281 236
= 2516 5
imp 13282 13283
all 13284
spec 244 163 3637
spec 13285 17 13286
spec 13280 1 13287
= 12730 504
* 161 260
= 13290 1
* 8711 17
= 13292 1
spec 6760 17 6761
subst 13293 161 3310 13294 3637
* 5 7326
= 1 13292
* 7626 17
= 13298 1
* 142 3305
= 13300 1
* 6756 142
* 3310 1
* 17 2291
= 13303 13304
spec 9892 127 9893
spec 13305 142 13306
= 13290 5564
spec 7843 5 7844
refl 7891
law 13310
subst 13308 163 6756 13309 13311
= 1 13290
* 142 70
= 12730 13314
spec 7867 5 7868
spec 13315 142 13316
subst 13313 7891 7882 13317 13311
subst 13301 7891 13302 13312 13318
subst 13301 13302 13296 13307 13319
* 142 7691
= 13321 2291
spec 6760 5 6761
refl 7908
law 13324
subst 13322 3093 7584 13323 13325
* 7626 1
* 142 2636
= 13327 13328
spec 7867 142 7868
spec 13329 5 13330
subst 13299 7908 7882 13326 13331
subst 13299 7882 13296 13320 13332
= 13292 2710
spec 6760 127 6761
refl 7826
law 13336
subst 13334 3187 7326 13335 13337
subst 13293 7879 13296 13333 13338
subst 13297 7826 13296 13339 13337
subst 13291 13302 13296 13307 13312
subst 13291 13296 7826 13340 13341
subst 13291 7826 3310 13295 13342
subst 13289 142 208 3637 13343
mp 13275 13288 13344
mp 13273 3637 13345
intro 13346
gen 13347
mp 13270 13272 13348
intro 13349
dne 13350
mp 2412 13267 13351
intro 13352
mp 508 3637 13353
intro 13354
gen 13355
mp 2593 3637 13356
intro 13357
dne 13358
intro 13359
intro 13360
gen 13361
gen 13362
gen 13363
mp 2599 13266 13364
intro 13365
spec 12712 1 12713
imp 2812 1266
imp 13368 89
imp 13369 89
imp 278 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
s 10795
+ 13379 1
= 13380 366
imp 13381 89
all 13382
imp 13383 89
+ 371 10795
= 17 13385
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 13384 13390
imp 13391 89
imp 13392 89
imp 2812 13393
imp 13394 89
imp 13395 89
imp 278 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
* 363 142
s 13405
+ 13406 1
= 13407 327
imp 13408 89
all 13409
imp 13410 89
+ 332 13405
= 17 13412
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
imp 13411 13417
imp 13418 89
imp 13419 89
imp 11516 13420
imp 13421 89
imp 13422 89
imp 278 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
imp 11527 7018
imp 13431 13432
imp 11776 1824
imp 13434 89
imp 13435 89
imp 278 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
imp 11787 119
imp 13444 13445
all 13446
imp 4182 1441
imp 13448 89
imp 13449 89
imp 278 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 4193 119
imp 13458 13459
all 13460
all 13461
spec 2492 401 3637
spec 13462 142 13463
spec 13447 504 13464
spec 13433 17 13465
imp 756 3883
all 13467
all 13468
= 13407 6238
imp 13470 89
all 13471
imp 13472 89
+ 6243 13405
= 17 13474
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
imp 13473 13479
imp 13480 89
imp 13481 89
imp 13469 13482
imp 13483 89
imp 13484 89
imp 278 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
+ 1054 363
= 184 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 3883
all 13499
all 13500
s 9745
+ 13502 1
s 6075
* 13504 5
s 13505
= 13503 13506
imp 13507 89
all 13508
imp 13509 89
* 1 13506
+ 13511 9745
= 17 13512
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 13510 13517
imp 13518 89
imp 13519 89
imp 13501 13520
imp 13521 89
imp 13522 89
imp 278 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
imp 3897 13531
imp 6192 3986
all 13533
all 13534
s 8800
+ 13536 1
= 13537 6199
imp 13538 89
all 13539
imp 13540 89
+ 6204 8800
= 17 13542
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
imp 13541 13547
imp 13548 89
imp 13549 89
imp 13535 13550
imp 13551 89
imp 13552 89
imp 278 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 13061 13561
all 13562
= 4657 327
imp 13564 89
all 13565
imp 13566 89
+ 332 401
= 17 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13567 13573
imp 13574 89
imp 13575 89
imp 12682 13576
imp 13577 89
imp 13578 89
imp 278 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
imp 919 4179
all 13588
all 13589
imp 13590 995
imp 13591 89
imp 13592 89
imp 278 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
+ 1138 401
= 184 13602
imp 13603 89
all 13604
imp 13605 89
imp 13606 4179
all 13607
all 13608
+ 1054 142
s 13610
* 13611 5
s 13612
= 2518 13613
imp 13614 89
all 13615
imp 13616 89
* 1 13613
+ 13618 2516
= 17 13619
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
imp 13617 13624
imp 13625 89
imp 13626 89
imp 13609 13627
imp 13628 89
imp 13629 89
imp 278 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 13601 13638
all 13639
all 13640
imp 12875 13641
imp 919 4340
all 13643
all 13644
imp 13645 995
imp 13646 89
imp 13647 89
imp 278 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 2512 4340
all 13657
all 13658
imp 13659 2536
imp 13660 89
imp 13661 89
imp 278 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 13656 13670
all 13671
all 13672
imp 13061 13673
all 13674
spec 2553 401 3637
spec 13675 260 13676
spec 13642 127 13677
mp 13587 13678 3637
spec 13563 5 13679
spec 13532 1 13680
mp 12674 13681 3637
subst 13493 720 142 3637 13682
mp 13404 13466 13683
mp 13378 13684 3637
= 504 504
= 2291 3093
imp 13687 89
spec 13688 1 3637
mp 13686 13689 7024
intro 13690
subst 2640 504 17 13685 13691
mp 3119 3637 13692
intro 13693
gen 13694
mp 12676 13367 13695
intro 13696
dne 13697
mp 508 3637 13698
intro 13699
gen 13700
mp 146 3637 13701
intro 13702
dne 13703
intro 13704
intro 13705
intro 13706
gen 13707
gen 13708
gen 13709
gen 13710
gen 13711
mp 2589 13366 13712
intro 13713
imp 1010 2264
all 13715
all 13716
imp 13717 1372
imp 13718 89
imp 13719 89
imp 278 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 6289 2264
all 13729
all 13730
= 2518 6296
imp 13732 89
all 13733
imp 13734 89
+ 6301 2516
= 17 13736
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
imp 13735 13741
imp 13742 89
imp 13743 89
imp 13731 13744
imp 13745 89
imp 13746 89
imp 278 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 13728 13755
all 13756
imp 2549 13757
all 13758
imp 11700 1345
imp 13760 89
imp 13761 89
imp 278 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
imp 6330 2350
all 13771
all 13772
s 3187
+ 13774 1
= 13775 6337
imp 13776 89
all 13777
imp 13778 89
+ 6342 3187
= 17 13780
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
imp 13779 13785
imp 13786 89
imp 13787 89
imp 13773 13788
imp 13789 89
imp 13790 89
imp 278 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
imp 13770 13799
all 13800
ind 2549
+ 324 0
= 184 13803
imp 13804 89
all 13805
imp 13806 89
imp 13807 2264
all 13808
all 13809
+ 401 0
s 13811
* 13812 5
s 13813
= 400 13814
imp 13815 89
all 13816
imp 13817 89
* 1 13814
+ 13819 127
= 17 13820
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
imp 13818 13825
imp 13826 89
imp 13827 89
imp 13810 13828
imp 13829 89
imp 13830 89
imp 278 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
= 1 69
imp 11458 1357
spec 2452 127 3637
spec 13841 1 13842
mp 13770 13843 3637
subst 2937 1 51 13844 4049
spec 53 5 3637
subst 7998 51 1 13845 13846
refl 59
law 13848
subst 13840 59 5 13847 13849
imp 756 2264
all 13851
all 13852
imp 13853 6252
imp 13854 89
imp 13855 89
imp 278 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
all 13862
imp 13863 89
= 1 8466
refl 6426
law 13866
subst 13865 6426 17 6428 13867
subst 13864 17 6426 13868 3637
subst 13839 5 59 13850 13869
intro 13870
gen 13871
mp 13801 13802 13872
= 5 5564
imp 13874 89
imp 2633 13875
imp 13876 89
imp 13877 89
all 13878
imp 7101 2619
all 13880
all 13881
imp 13882 7120
imp 13883 89
imp 13884 89
imp 278 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
= 5 5541
imp 13894 89
imp 13137 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
imp 13893 13900
imp 1010 2809
all 13902
all 13903
imp 13904 1372
imp 13905 89
imp 13906 89
imp 278 13907
imp 13908 89
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
all 13913
imp 13914 89
= 5 9773
imp 13916 89
imp 3897 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13915 13922
all 13923
spec 2475 142 3637
spec 13924 5 13925
spec 13901 1 13926
mp 13728 13927 3637
+ 353 364
= 184 13929
imp 13930 89
all 13931
imp 13932 89
imp 13933 2619
all 13934
all 13935
* 401 142
s 13937
+ 13938 1
+ 363 322
s 13940
* 13941 5
s 13942
= 13939 13943
imp 13944 89
all 13945
imp 13946 89
* 1 13943
+ 13948 13937
= 17 13949
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
imp 13947 13954
imp 13955 89
imp 13956 89
imp 13936 13957
imp 13958 89
imp 13959 89
imp 278 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
+ 279 325
= 184 13969
imp 13970 89
all 13971
imp 13972 89
imp 13973 2809
all 13974
all 13975
s 6285
* 13977 5
s 13978
= 400 13979
imp 13980 89
all 13981
imp 13982 89
* 1 13979
+ 13984 127
= 17 13985
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 13983 13990
imp 13991 89
imp 13992 89
imp 13976 13993
imp 13994 89
imp 13995 89
imp 278 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
* 504 260
* 3093 401
= 14006 1
* 127 5564
* 142 2421
= 14009 2291
subst 2321 5 5564 3637 6726
refl 14008
law 14012
subst 14010 5564 5 14011 14013
* 1 2211
= 1 14009
= 14009 1
* 2465 260
spec 7852 260 7853
= 14006 5541
refl 14005
law 14021
subst 14020 504 2465 7858 14022
= 1 14006
spec 7864 260 7869
subst 14024 14005 14008 14025 14022
subst 14017 14005 14018 14023 14026
subst 14017 14018 14015 14019 14027
subst 14016 14008 14015 14028 14013
subst 14007 14018 14015 14019 14023
subst 14007 14015 14008 14029 14030
subst 14007 14008 163 14014 14031
imp 756 2809
all 14033
all 14034
* 13405 353
s 14036
+ 14037 1
= 14038 6238
imp 14039 89
all 14040
imp 14041 89
+ 6243 14036
= 17 14043
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
imp 14042 14048
imp 14049 89
imp 14050 89
imp 14035 14051
imp 14052 89
imp 14053 89
imp 278 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
+ 260 399
= 1 14063
= 14063 1
+ 260 6611
= 14066 1
+ 51 1052
= 14068 482
refl 6677
law 14070
subst 14069 148 6608 6862 14071
+ 260 482
+ 51 2689
= 14073 14074
spec 10122 51 10123
spec 14075 17 14076
subst 14067 6677 6737 14072 14077
= 14063 2689
= 399 1
spec 10165 51 10166
= 1 6623
= 6623 1
s 8466
= 14084 208
refl 6704
law 14086
subst 14085 6426 17 6428 14087
addS 17 0
law 14089
subst 14083 6704 183 14088 14090
refl 6699
law 14092
subst 14082 6699 183 14091 14093
subst 14080 6699 6673 14081 14094
refl 6601
law 14096
subst 14079 183 6673 14095 14097
subst 14065 6674 6737 14078 14098
subst 14064 6601 6737 14099 14097
subst 6809 6737 6601 14100 6867
imp 6439 2619
all 14102
all 14103
= 13380 6446
imp 14105 89
all 14106
imp 14107 89
+ 6451 10795
= 17 14109
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
imp 14108 14114
imp 14115 89
imp 14116 89
imp 14104 14117
imp 14118 89
imp 14119 89
imp 278 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 6556 2809
all 14129
all 14130
imp 14131 6575
imp 14132 89
imp 14133 89
imp 278 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
s 6552
= 184 14143
imp 14144 89
all 14145
imp 14146 89
imp 14147 2809
all 14148
all 14149
s 10245
+ 14151 1
s 6480
* 14153 5
s 14154
= 14152 14155
imp 14156 89
all 14157
imp 14158 89
* 1 14155
+ 14160 10245
= 17 14161
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 14159 14166
imp 14167 89
imp 14168 89
imp 14150 14169
imp 14170 89
imp 14171 89
imp 278 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 14142 14180
imp 1010 3883
all 14182
all 14183
= 13022 1019
imp 14185 89
all 14186
imp 14187 89
+ 1024 13020
= 17 14189
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
imp 14188 14194
imp 14195 89
imp 14196 89
imp 14184 14197
imp 14198 89
imp 14199 89
imp 278 14200
imp 14201 89
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 12709 14208
all 14209
spec 2240 260 3637
spec 14210 148 14211
spec 14181 504 14212
= 13503 6561
imp 14214 89
all 14215
imp 14216 89
+ 6566 9745
= 17 14218
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
imp 14217 14223
imp 14224 89
imp 14225 89
imp 14131 14226
imp 14227 89
imp 14228 89
imp 278 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
imp 13137 14237
spec 14238 1 3637
mp 2633 14239 3637
mp 14128 14213 14240
subst 14062 6472 6601 14101 14241
subst 14004 14005 163 14032 14242
intro 14243
mp 13874 3637 3637
intro 14245
intro 14246
mp 13876 3637 14247
intro 14248
dne 14249
mp 13874 14244 14250
intro 14251
mp 2633 3637 3637
intro 14253
intro 14254
mp 13876 3637 14255
intro 14256
dne 14257
mp 2633 14252 14258
intro 14259
mp 13877 14260 3637
mp 13968 3637 14261
intro 14262
gen 14263
mp 13879 13928 14264
intro 14265
dne 14266
intro 14267
gen 14268
intro 14269
gen 14270
mp 13759 13873 14271
intro 14272
gen 14273
gen 14274
gen 14275
mp 2554 13714 14276
intro 14277
imp 7101 2350
all 14279
all 14280
= 362 7106
imp 14282 89
all 14283
imp 14284 89
+ 7111 142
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
imp 278 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 14281 7120
imp 14306 89
imp 14307 89
imp 278 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14316 119
imp 14305 14317
all 14318
all 14319
imp 2491 14320
all 14321
imp 466 2193
all 14323
all 14324
imp 14325 1290
imp 14326 89
imp 14327 89
imp 278 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14325 1345
imp 14337 89
imp 14338 89
imp 278 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
imp 14347 119
imp 14336 14348
all 14349
all 14350
ind 2491
imp 13770 1357
spec 2452 17 3637
spec 14353 1 14354
mp 14347 14355 3637
subst 2937 1 51 14356 4049
spec 14353 5 14354
mp 14336 14358 3637
subst 3202 51 1 14357 14359
intro 14360
intro 14361
gen 14362
gen 14363
mp 14351 14352 14364
= 17 6731
imp 14366 89
imp 5899 14367
imp 14368 89
imp 14369 89
all 14370
imp 12782 2264
all 14372
all 14373
= 400 12790
imp 14375 89
all 14376
imp 14377 89
+ 12795 127
= 17 14379
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 14378 14384
imp 14385 89
imp 14386 89
imp 14374 14387
imp 14388 89
imp 14389 89
imp 278 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 2668 13875
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 14398 14403
imp 1010 2619
all 14405
all 14406
imp 14407 1372
imp 14408 89
imp 14409 89
imp 278 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 2868 13895
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 14418 14423
all 14424
spec 2475 127 3637
spec 14425 17 14426
spec 14404 5 14427
mp 14305 14428 3637
= 17 5564
imp 14430 89
imp 2668 14431
imp 14432 89
imp 14433 89
all 14434
= 362 12790
imp 14436 89
all 14437
imp 14438 89
+ 12795 142
= 17 14440
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
imp 14439 14445
imp 14446 89
imp 14447 89
imp 14374 14448
imp 14449 89
imp 14450 89
imp 278 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 12827 2619
all 14460
all 14461
= 400 12836
imp 14463 89
all 14464
imp 14465 89
+ 12841 127
= 17 14467
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
imp 14466 14472
imp 14473 89
imp 14474 89
imp 14462 14475
imp 14476 89
imp 14477 89
imp 278 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 12693 13895
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
imp 14486 14491
spec 13924 127 13925
spec 14492 5 14493
mp 14459 14494 3637
= 127 17
= 9756 1
mp 14430 3637 3637
intro 14498
intro 14499
mp 14432 3637 14500
intro 14501
dne 14502
subst 2976 17 5564 14503 7020
= 9756 5541
imp 2644 380
imp 14506 89
imp 14507 89
imp 278 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 12682 341
imp 14517 89
imp 14518 89
imp 278 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
imp 12693 3202
imp 14527 14528
imp 12864 1824
imp 14530 89
imp 14531 89
imp 278 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
all 14538
imp 14539 89
imp 12875 119
imp 14540 14541
all 14542
spec 14543 5 3637
spec 14529 1 14544
= 127 2134
imp 14546 89
imp 14516 14547
mp 14516 3637 3637
intro 14549
intro 14550
mp 14548 3637 14551
intro 14552
dne 14553
mp 14516 14545 14554
mp 2668 3637 3637
intro 14556
intro 14557
mp 14432 3637 14558
intro 14559
dne 14560
mp 2668 14555 14561
refl 2134
law 14563
subst 14505 5 1 14562 14564
subst 14497 5564 17 14504 14565
mp 14546 3637 3637
intro 14567
intro 14568
mp 14548 3637 14569
intro 14570
dne 14571
subst 4706 2134 17 14566 14572
mp 14496 3637 14573
intro 14574
gen 14575
mp 14435 14495 14576
intro 14577
dne 14578
mp 37 3637 14579
intro 14580
gen 14581
mp 14371 14429 14582
intro 14583
dne 14584
intro 14585
intro 14586
gen 14587
gen 14588
intro 14589
gen 14590
mp 14322 14365 14591
gen 14592
mp 2493 14278 14593
intro 14594
imp 14371 89
= 127 5564
imp 14597 89
imp 2668 14598
imp 14599 89
imp 14600 89
all 14601
imp 14602 89
s 7220
= 7 14604
imp 14605 89
all 14606
imp 14607 89
* 1 14604
+ 14609 5
= 127 14610
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 14608 14615
imp 14616 89
imp 14617 89
all 14618
= 260 291
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
imp 289 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
all 14629
spec 585 5 3637
spec 14630 1 14631
spec 583 127 14632
= 142 5541
imp 14634 89
imp 12693 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
spec 14638 1 3637
= 142 271
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 269 14646
imp 14647 89
= 401 291
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
imp 289 14653
imp 14654 89
= 401 2256
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
imp 2255 14660
imp 14661 89
imp 14655 14662
imp 395 14663
all 14664
all 14665
= 184 404
imp 14667 89
all 14668
imp 14669 89
+ 409 17
= 142 14671
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
imp 14670 14676
imp 14677 89
imp 14678 89
imp 14666 14679
imp 14680 89
imp 14681 89
imp 14648 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
spec 2666 17 3637
s 11712
= 263 14689
imp 14690 89
all 14691
imp 14692 89
* 1 14689
+ 14694 51
= 127 14695
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
imp 14693 14700
imp 14701 89
* 302 142
s 14703
= 2337 14704
imp 14705 89
all 14706
imp 14707 89
* 1 14704
+ 14709 2335
= 260 14710
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 14708 14715
imp 14716 89
imp 981 14717
imp 1387 14718
all 14719
all 14720
imp 14721 14618
imp 14722 89
imp 14723 89
imp 14702 14724
imp 14725 89
spec 14685 5 3637
mp 14702 3637 3637
= 400 325
imp 14729 89
all 14730
imp 14731 89
= 7 629
imp 14733 89
all 14734
imp 14735 89
* 1 629
+ 14737 5
= 401 14738
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
imp 14736 14743
imp 14744 89
* 6985 260
s 14746
= 2251 14747
imp 14748 89
all 14749
imp 14750 89
* 1 14747
+ 14752 2249
= 401 14753
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
imp 14751 14758
imp 14759 89
imp 14745 14760
imp 14732 14761
* 302 401
s 14763
= 2606 14764
imp 14765 89
all 14766
imp 14767 89
* 1 14764
+ 14769 2604
= 363 14770
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
imp 14768 14775
imp 14776 89
imp 771 14777
imp 12827 14778
all 14779
spec 14780 5 3637
spec 14762 1 14781
= 3862 364
imp 14783 89
all 14784
imp 14785 89
= 3965 5
imp 14787 89
all 14788
imp 14789 89
imp 14790 8067
imp 8773 14791
= 362 17
imp 14793 89
all 14794
imp 14795 89
imp 123 8937
imp 14796 14797
all 14798
spec 140 6 3637
spec 14799 401 14800
spec 14792 402 14801
mp 1387 14802 3637
spec 117 401 3637
mp 14786 14803 14804
mp 7101 14782 14805
mp 981 14806 3637
intro 14807
intro 14808
gen 14809
gen 14810
mp 14721 3637 14811
mp 14617 14812 3637
intro 14813
mp 14723 14728 14814
intro 14815
mp 14726 14727 14816
intro 14817
mp 14687 14688 14818
intro 14819
mp 2668 3637 14820
* 1658 17
s 14822
= 2423 14823
imp 14824 89
all 14825
imp 14826 89
* 1 14823
+ 14828 2421
= 127 14829
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
imp 14827 14834
imp 14835 89
= 362 14823
imp 14837 89
all 14838
imp 14839 89
+ 14828 142
= 127 14841
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
imp 14840 14846
imp 14847 89
* 12788 127
s 14849
= 323 14850
imp 14851 89
all 14852
imp 14853 89
* 1 14850
+ 14855 260
= 142 14856
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
imp 14854 14861
imp 14862 89
= 7 14850
imp 14864 89
all 14865
imp 14866 89
+ 14855 5
= 142 14868
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
imp 14867 14873
imp 14874 89
imp 14875 4706
imp 14863 14876
* 12834 142
s 14878
= 184 14879
imp 14880 89
all 14881
imp 14882 89
* 1 14879
+ 14884 17
= 260 14885
imp 14886 89
all 14887
imp 14888 89
imp 14889 89
imp 14883 14890
imp 14891 89
= 7 14879
imp 14893 89
all 14894
imp 14895 89
+ 14884 5
= 260 14897
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
imp 14896 14902
imp 14903 89
imp 14904 119
imp 14892 14905
all 14906
= 184 629
imp 14908 89
all 14909
imp 14910 89
+ 14737 17
= 401 14912
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
imp 14911 14917
imp 14918 89
imp 14745 119
imp 14919 14920
all 14921
all 14922
= 363 707
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
imp 705 14928
imp 14929 89
= 363 854
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
imp 853 14935
imp 14936 89
imp 14937 119
imp 14930 14938
all 14939
all 14940
all 14941
spec 867 17 3637
spec 14942 5 14943
spec 14923 361 14944
spec 14907 127 14945
spec 14877 5564 14946
mp 14848 14947 3637
= 323 322
imp 14949 89
all 14950
imp 14951 89
= 4657 402
imp 14953 89
all 14954
imp 14955 89
* 402 127
s 14957
= 7 14958
imp 14959 89
all 14960
imp 14961 89
* 1 14958
+ 14963 5
= 142 14964
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
imp 14962 14969
imp 14970 89
= 2180 14850
imp 14972 89
all 14973
imp 14974 89
+ 14855 2178
= 142 14976
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 14975 14981
imp 14982 89
imp 14971 14983
imp 14956 14984
imp 7101 14718
all 14986
spec 14987 142 3637
spec 14985 1 14988
spec 107 361 3637
mp 14952 14989 14990
mp 14617 14991 3637
mp 14836 14948 14992
mp 14597 14821 14993
intro 14994
mp 14600 14641 14995
intro 14996
mp 14640 3637 14997
intro 14998
gen 14999
mp 14619 14633 15000
intro 15001
dne 15002
intro 15003
mp 1371 3637 3637
intro 15005
intro 15006
mp 2454 3637 15007
intro 15008
dne 15009
mp 1371 15004 15010
intro 15011
mp 2210 3637 3637
intro 15013
intro 15014
mp 2454 3637 15015
intro 15016
dne 15017
mp 2210 15012 15018
intro 15019
mp 2455 3637 3637
intro 15021
intro 15022
mp 2457 3637 15023
intro 15024
dne 15025
mp 2455 15020 15026
intro 15027
mp 278 3637 3637
intro 15029
intro 15030
mp 2457 3637 15031
intro 15032
dne 15033
mp 278 15028 15034
intro 15035
mp 2458 15036 3637
mp 14603 3637 15037
intro 15038
gen 15039
mp 2460 3637 15040
intro 15041
dne 15042
mp 14596 3637 15043
intro 15044
gen 15045
mp 2463 3637 15046
intro 15047
dne 15048
intro 15049
gen 15050
gen 15051
gen 15052
mp 2476 14595 15053
intro 15054
= 5 51
= 17 51
= 362 14689
imp 15058 89
all 15059
imp 15060 89
+ 14694 142
= 127 15062
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
imp 15061 15067
imp 15068 89
= 7 14689
imp 15070 89
all 15071
imp 15072 89
+ 14694 5
= 127 15074
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 15073 15079
imp 15080 89
imp 15081 8717
imp 15069 15082
* 51 127
s 15084
= 184 15085
imp 15086 89
all 15087
imp 15088 89
* 1 15085
+ 15090 17
= 142 15091
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
imp 15089 15096
imp 15097 89
= 7 15085
imp 15099 89
all 15100
imp 15101 89
+ 15090 5
= 142 15103
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
imp 15102 15108
imp 15109 89
imp 15110 119
imp 15098 15111
all 15112
= 401 707
imp 15114 89
all 15115
imp 15116 89
imp 15117 89
imp 705 15118
imp 15119 89
= 401 854
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 853 15125
imp 15126 89
imp 15127 119
imp 15120 15128
all 15129
all 15130
all 15131
spec 867 5 3637
spec 15132 1 15133
spec 865 0 15134
spec 15113 17 15135
spec 15083 51 15136
mp 1344 15137 3637
mp 278 15138 3637
intro 15139
mp 1344 3637 3637
intro 15141
intro 15142
mp 2440 3637 15143
intro 15144
dne 15145
mp 1344 15140 15146
intro 15147
mp 2439 3637 3637
intro 15149
intro 15150
mp 2440 3637 15151
intro 15152
dne 15153
mp 2439 15148 15154
intro 15155
mp 2441 3637 3637
intro 15157
intro 15158
mp 2443 3637 15159
intro 15160
dne 15161
mp 2441 15156 15162
intro 15163
mp 2443 3637 15031
intro 15165
dne 15166
mp 278 15164 15167
intro 15168
mp 2444 15169 3637
mp 15057 3637 15170
intro 15171
gen 15172
mp 2446 3637 15173
intro 15174
dne 15175
mp 15056 3637 15176
intro 15177
gen 15178
mp 2449 3637 15179
intro 15180
dne 15181
intro 15182
gen 15183
gen 15184
mp 2453 15055 15185
intro 15186
= 7863 17
spec 10611 59 3637
* 260 69
= 15190 1
* 7691 5
= 15192 1
= 15192 64
refl 7737
law 15195
subst 15194 3093 127 3637 15196
subst 15193 504 17 3637 15197
= 1 15192
* 260 70
= 7692 15200
all 5582
spec 86 142 3637
spec 15202 5 15203
spec 15201 1 15204
subst 15199 7737 7863 15205 15196
subst 15191 7737 17 15198 15206
mp 15188 15189 15207
intro 15208
mp 10613 3637 15209
intro 15210
gen 15211
mp 507 3637 15212
intro 15213
dne 15214
mp 6016 3637 15215
intro 15216
gen 15217
mp 507 3637 15218
intro 15219
dne 15220
intro 15221
intro 15222
gen 15223
gen 15224
gen 15225
mp 2420 15187 15226
intro 15227
imp 2464 89
all 15229
imp 15230 89
imp 2409 15231
all 15232
imp 2450 89
all 15234
imp 15235 89
ind 2409
spec 15234 51 3637
spec 2163 1 3637
mp 2163 15238 15239
intro 15240
mp 15236 15237 15241
imp 14316 89
all 15243
imp 15244 89
spec 15243 2710 3637
s 7538
+ 15247 1
= 15248 7106
imp 15249 89
all 15250
imp 15251 89
+ 7111 7538
= 17 15253
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
imp 15252 15258
imp 15259 89
imp 15260 89
imp 14281 15261
imp 15262 89
imp 15263 89
imp 278 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
all 15270
imp 15271 89
imp 2364 15272
s 9818
+ 15274 1
= 15275 1019
imp 15276 89
all 15277
imp 15278 89
+ 1024 9818
= 17 15280
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
imp 15279 15285
imp 15286 89
imp 15287 89
imp 13717 15288
imp 15289 89
imp 15290 89
imp 278 15291
imp 15292 89
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 2507 15299
all 15300
spec 2240 17 3637
spec 15301 5 15302
spec 15273 1 15303
mp 2207 15304 3637
mp 2237 15246 15305
intro 15306
mp 15245 3637 15307
intro 15308
gen 15309
mp 2408 3637 15310
intro 15311
dne 15312
intro 15313
gen 15314
mp 15233 15242 15315
gen 15316
mp 2411 15228 15317
intro 15318
imp 2943 89
= 25 51
imp 15321 89
all 15322
imp 15323 89
imp 15324 257
imp 14347 2280
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
imp 2290 2901
imp 2319 15331
imp 15332 89
imp 15330 15333
imp 15334 89
imp 15335 89
imp 11444 15336
imp 15337 89
imp 15338 89
imp 15325 15339
imp 15340 89
imp 15341 89
all 15342
imp 15343 89
imp 2943 15344
imp 15320 257
imp 15346 89
imp 15345 15347
imp 15348 89
spec 2402 0 3637
mp 2943 3637 3637
intro 15351
dne 15352
intro 15353
mp 15345 3637 15354
mp 15346 15355 9255
intro 15356
mp 15349 15350 15357
intro 15358
mp 2404 3637 15359
intro 15360
imp 2395 89
all 15362
spec 2314 1 3637
spec 2313 5 15364
imp 2320 2976
imp 742 15366
all 15367
imp 15368 89
imp 2375 15369
imp 15370 89
imp 15371 11413
imp 15371 89
imp 15373 206
imp 15374 89
imp 15372 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
spec 15378 1 3637
mp 2396 3637 11213
mp 2327 3637 3637
intro 15383
dne 15384
intro 15385
mp 2398 15382 15386
intro 15387
mp 2401 15381 15388
intro 15389
mp 15380 3637 15390
intro 15391
gen 15392
mp 15363 15365 15393
intro 15394
dne 15395
mp 2404 3637 15396
intro 15397
mp 15320 15361 15398
intro 15399
dne 15400
gen 15401
gen 15402
mp 2406 15319 15403
intro 15404
imp 3611 89
all 15406
imp 15407 89
spec 2314 5 3637
spec 15408 1 15409
imp 2633 2366
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 15415 11501
imp 15416 89
imp 15417 89
imp 2334 15418
imp 15419 89
imp 15420 89
imp 3592 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
imp 2891 89
all 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
imp 2709 2366
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
imp 15440 11501
imp 15441 89
imp 15442 89
imp 2695 15443
imp 15444 89
imp 15445 89
imp 2694 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
spec 15433 5 3637
spec 15449 1 3637
mp 2307 15453 3637
intro 15454
mp 15451 15452 15455
intro 15456
mp 15435 3637 15457
intro 15458
gen 15459
mp 2309 3637 15460
intro 15461
dne 15462
mp 15429 3637 15463
intro 15464
gen 15465
mp 2312 15410 15466
intro 15467
dne 15468
gen 15469
gen 15470
mp 2315 15405 15471
intro 15472
imp 249 15408
all 15474
all 15475
= 7 6
imp 15477 89
all 15478
imp 15479 89
imp 11118 15408
imp 3491 89
all 15482
imp 15483 89
imp 249 15484
all 15485
spec 15486 208 3637
spec 15481 1 15487
spec 107 208 3637
mp 15480 15488 15489
gen 15490
intro 15491
all 15481
imp 15475 15493
all 15494
imp 1249 2313
all 15496
ind 15475
spec 196 1 3637
imp 112 201
imp 466 15500
spec 8070 0 8071
spec 15501 1 15502
mp 1249 15503 3637
mp 112 15504 9193
mp 195 15499 15505
intro 15506
dne 15507
intro 15508
gen 15509
mp 15497 15498 15510
imp 2331 89
imp 1476 257
imp 11458 5700
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
imp 5706 2296
imp 2289 15519
imp 15520 89
imp 15518 15521
imp 15522 89
imp 15523 89
imp 15513 15524
imp 15525 89
imp 15526 89
imp 11443 15527
imp 15528 89
imp 15529 89
all 15530
imp 15531 89
spec 15406 0 3637
imp 2331 257
= 64 5
imp 15535 89
imp 13770 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 207 2381
imp 2375 15542
imp 15543 89
imp 15541 15544
imp 15545 89
imp 15546 89
imp 9240 15547
imp 15548 89
imp 15549 89
imp 15534 15550
imp 15551 89
spec 15530 1 3637
mp 15534 3637 9255
imp 14325 470
imp 15555 89
imp 15556 89
imp 278 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 56 89
imp 15565 15566
imp 15567 89
spec 15539 51 3637
spec 2163 17 3637
mp 15565 3637 15570
mp 56 15571 6792
intro 15572
mp 15568 15569 15573
intro 15574
mp 15541 3637 15575
mp 15543 15576 11214
intro 15577
mp 15546 9256 15578
intro 15579
mp 15549 15554 15580
intro 15581
mp 15552 15553 15582
intro 15583
mp 15532 15533 15584
intro 15585
mp 15408 3637 15586
intro 15587
imp 3748 89
all 15589
imp 15590 89
imp 3926 89
all 15592
imp 15593 89
imp 668 15594
spec 15595 1 3637
+ 265 1
= 15597 17
imp 15598 89
all 15599
imp 15600 89
= 7 265
imp 15602 89
all 15603
imp 15604 89
= 184 14689
imp 15606 89
all 15607
imp 15608 89
+ 14689 1
= 15610 5
imp 15611 89
all 15612
imp 15613 89
imp 15614 201
imp 15609 15615
s 55
spec 8070 15617 8071
spec 15616 5 15618
= 208 15617
= 6 1
imp 15621 201
spec 125 208 3637
spec 15622 15617 15623
= 1 265
= 265 1
+ 1 51
spec 15 1 3637
spec 14 51 15628
= 1 6695
= 6695 1
+ 1 0
s 15632
= 6703 208
add0 1
law 15635
refl 15633
law 15637
subst 15634 15632 1 15636 15638
addS 1 0
law 15640
subst 15631 15633 208 15639 15641
refl 15627
law 15643
subst 15630 15627 208 15642 15644
= 265 208
refl 15617
law 15647
subst 15646 55 1 6792 15648
subst 15626 208 15627 15645 15649
subst 15626 15627 482 15629 15650
subst 15625 15617 482 15651 15648
subst 15621 15627 482 15629 15645
subst 15621 482 15617 15652 15653
mp 15620 15624 15654
mp 15605 15619 15655
= 3197 17
imp 15657 89
all 15658
imp 15659 89
= 15597 3093
imp 15661 89
all 15662
imp 15663 89
= 15610 7691
imp 15665 89
all 15666
imp 15667 89
= 8521 5
imp 15669 89
all 15670
imp 15671 89
imp 15672 15614
imp 15668 15673
+ 15085 1
= 15675 17
imp 15676 89
all 15677
imp 15678 89
= 15675 5
imp 15680 89
all 15681
imp 15682 89
imp 123 15683
imp 15679 15684
all 15685
spec 140 15617 3637
spec 15686 504 15687
spec 15674 5 15688
= 15610 3061
imp 15690 89
all 15691
imp 15692 89
imp 123 15693
imp 491 15694
imp 2603 15695
= 15610 5572
imp 15697 89
all 15698
imp 15699 89
imp 123 15700
imp 491 15701
imp 2834 15702
all 15703
= 15610 163
imp 15705 89
all 15706
imp 15707 89
imp 123 15708
imp 491 15709
imp 2375 15710
all 15711
all 15712
spec 2176 51 3637
spec 15713 127 15714
spec 15704 1 15715
spec 15696 1 15716
imp 2245 89
imp 6048 89
imp 15719 3196
spec 251 127 3637
spec 15720 51 15721
mp 15718 15722 3637
mp 2289 15717 15723
= 2291 0
mul0 127
law 15726
subst 15725 0 1 9258 15727
subst 3202 504 0 15728 7753
mp 1476 3637 15729
intro 15730
mp 206 15731 9195
intro 15732
mp 3646 9194 15733
mp 495 15724 15734
spec 107 1 3637
mp 107 15735 15736
mp 15664 15689 15737
imp 7018 15672
spec 125 504 3637
spec 15739 5 15740
mp 2377 15741 3637
mp 15660 15738 15742
mp 15601 15656 15743
mp 249 15596 15744
imp 3897 2870
imp 15746 89
imp 15747 89
all 15748
imp 15749 89
imp 2835 3912
imp 3906 15751
imp 15752 89
imp 15750 15753
imp 15754 89
imp 15755 89
imp 2854 15756
imp 15757 89
imp 15758 89
imp 3867 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
imp 15764 89
all 15765
imp 15766 89
imp 4000 11553
imp 15768 89
imp 15769 89
all 15770
imp 15771 89
imp 7744 4015
imp 4009 15773
imp 15774 89
imp 15772 15775
imp 15776 89
imp 15777 89
imp 11551 15778
imp 15779 89
imp 15780 89
imp 3970 15781
imp 15782 89
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
imp 4193 4369
imp 15790 89
imp 15791 89
all 15792
imp 15793 89
imp 4379 4208
imp 4202 15795
imp 15796 89
imp 15794 15797
imp 15798 89
imp 15799 89
imp 11613 15800
imp 15801 89
imp 15802 89
imp 4163 15803
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
= 399 0
imp 3969 15812
imp 4321 15812
imp 12827 3986
all 15815
all 15816
imp 15817 14475
imp 15818 89
imp 15819 89
imp 278 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 15828 11553
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 15833 15775
imp 15834 89
imp 15835 89
imp 15814 15836
imp 15837 89
imp 15838 89
imp 15813 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
spec 15809 183 3637
imp 3866 7270
imp 1121 7270
imp 12782 3883
all 15848
all 15849
imp 15850 14387
imp 15851 89
imp 15852 89
imp 278 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
= 2710 260
imp 15862 89
imp 15861 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 2835 12121
imp 3906 15869
imp 15870 89
imp 15868 15871
imp 15872 89
imp 15873 89
imp 15847 15874
imp 15875 89
imp 15876 89
imp 15846 15877
imp 15878 89
spec 15842 5 3637
mp 3866 3637 3637
intro 15881
dne 15882
intro 15883
mp 15846 3637 15884
mp 1121 3637 3637
intro 15886
dne 15887
intro 15888
mp 15847 3637 15889
imp 7101 2809
all 15891
all 15892
= 14152 7106
imp 15894 89
all 15895
imp 15896 89
+ 7111 10245
= 17 15898
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
imp 15897 15903
imp 15904 89
imp 15905 89
imp 15893 15906
imp 15907 89
imp 15908 89
imp 278 15909
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
* 5541 5
= 15918 142
imp 15919 89
imp 15917 15920
imp 15921 89
spec 15866 5541 3637
= 13022 12790
imp 15924 89
all 15925
imp 15926 89
+ 12795 13020
= 17 15928
imp 15929 89
all 15930
imp 15931 89
imp 15932 89
imp 15927 15933
imp 15934 89
imp 15935 89
imp 15850 15936
imp 15937 89
imp 15938 89
imp 278 15939
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 5698 15947
spec 13093 17 13094
spec 15948 1 15949
mp 2868 15950 3637
mp 15917 3637 15951
* 2178 17
= 15953 1
* 401 64
* 363 5534
= 15956 1
= 15956 3907
refl 15955
law 15959
subst 15958 64 127 3637 15960
subst 15957 10795 142 3637 15961
* 1 2421
= 1 15956
* 1 5572
* 5 9909
= 15966 59
refl 15965
law 15968
subst 15967 5572 2421 9912 15969
spec 9783 5 9784
* 2836 5
* 5583 17
= 15973 2710
refl 15972
law 15975
subst 15974 2836 5541 9789 15976
= 1 15973
spec 5586 5 9799
subst 15978 15972 15955 15979 15976
subst 15957 15972 15918 15977 15980
subst 15957 15918 15965 15971 15981
subst 15957 15965 15963 15970 15982
subst 15964 15955 15963 15983 15960
subst 15954 15965 15963 15970 15971
subst 15954 15963 15955 15984 15985
subst 15954 15955 142 15962 15986
mp 15919 15952 15987
intro 15988
mp 15922 15923 15989
intro 15990
mp 15868 3637 15991
mp 3906 3637 3637
= 3907 0
refl 127
law 15995
subst 3585 127 0 3637 15996
mul0 401
law 15998
subst 15994 0 127 15997 15999
= 1 13405
refl 10795
law 16002
subst 16001 10795 142 3637 16003
subst 8986 10795 0 16000 16004
mp 1121 3637 16005
intro 16006
mp 2376 15993 16007
intro 16008
intro 16009
mp 15870 15992 16010
intro 16011
mp 15873 15890 16012
intro 16013
mp 15876 15885 16014
intro 16015
mp 15879 15880 16016
intro 16017
mp 15844 15845 16018
intro 16019
intro 16020
mp 2279 3637 3637
intro 16022
intro 16023
mp 3473 3637 16024
intro 16025
dne 16026
mp 2279 16021 16027
intro 16028
mp 2868 3637 3637
intro 16030
intro 16031
mp 3473 3637 16032
intro 16033
dne 16034
mp 2868 16029 16035
intro 16036
mp 3474 16037 3637
mp 15811 3637 16038
intro 16039
gen 16040
mp 3476 3637 16041
intro 16042
dne 16043
intro 16044
mp 3479 3637 3637
intro 16046
intro 16047
mp 3481 3637 16048
intro 16049
dne 16050
mp 3479 16045 16051
intro 16052
mp 3477 3637 3637
intro 16054
intro 16055
mp 3481 3637 16056
intro 16057
dne 16058
mp 3477 16053 16059
intro 16060
mp 3482 3637 3637
intro 16062
intro 16063
mp 3484 3637 16064
intro 16065
dne 16066
mp 3482 16061 16067
intro 16068
mp 3484 3637 12267
intro 16070
dne 16071
mp 2248 16069 16072
intro 16073
mp 3485 3637 3637
intro 16075
intro 16076
mp 3487 3637 16077
intro 16078
dne 16079
mp 3485 16074 16080
intro 16081
mp 2853 3637 3637
intro 16083
intro 16084
mp 3487 3637 16085
intro 16086
dne 16087
mp 2853 16082 16088
intro 16089
mp 3488 16090 3637
mp 15789 3637 16091
intro 16092
gen 16093
mp 3490 3637 16094
intro 16095
dne 16096
mp 15767 3637 16097
intro 16098
gen 16099
mp 15483 15745 16100
intro 16101
dne 16102
mp 15591 3637 16103
intro 16104
gen 16105
mp 2379 3637 16106
intro 16107
dne 16108
mp 15408 3637 16109
intro 16110
mp 2381 15588 16111
intro 16112
dne 16113
mp 15408 3637 16114
intro 16115
mp 206 3637 3637
intro 16117
dne 16118
intro 16119
intro 16120
mp 15543 15576 16121
intro 16122
mp 15546 9256 16123
intro 16124
mp 15549 15554 16125
intro 16126
mp 15552 15553 16127
intro 16128
mp 15532 15533 16129
intro 16130
mp 15408 3637 16131
intro 16132
mp 207 16116 16133
intro 16134
dne 16135
mp 15408 3637 16136
intro 16137
= 263 51
imp 16139 89
all 16140
imp 16141 89
spec 196 51 3637
imp 872 2936
imp 2289 16144
imp 123 2936
imp 2319 16146
all 16147
spec 140 262 3637
spec 16148 17 16149
spec 16145 51 16150
mp 2375 16151 3637
mp 2331 16152 3637
mp 16142 16143 16153
intro 16154
dne 16155
intro 16156
intro 16157
mp 15543 15576 16158
intro 16159
mp 15546 9256 16160
intro 16161
mp 15549 15554 16162
intro 16163
mp 15552 15553 16164
intro 16165
mp 15532 15533 16166
intro 16167
mp 15408 3637 16168
intro 16169
mp 15512 16138 16170
intro 16171
dne 16172
intro 16173
imp 3155 15594
spec 16175 1 3637
imp 136 201
imp 974 16177
spec 8070 5 8071
spec 16178 17 16179
mp 249 16180 3637
= 400 6
imp 16182 89
all 16183
imp 16184 89
imp 16185 136
spec 518 5 3637
spec 16186 17 16187
mp 823 16188 3637
mp 624 16181 16189
mp 668 16176 16190
intro 16191
gen 16192
mp 15486 16174 16193
intro 16194
gen 16195
intro 16196
gen 16197
mp 15495 15511 16198
mp 15476 15492 16199
gen 16200
mp 2315 15473 16201
intro 16202
s 7552
+ 16204 1
= 16205 7106
imp 16206 89
all 16207
imp 16208 89
+ 7111 7552
= 17 16210
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
imp 16209 16215
imp 16216 89
imp 16217 89
imp 14281 16218
imp 16219 89
imp 16220 89
imp 278 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
s 7649
+ 16230 1
= 16231 12790
imp 16232 89
all 16233
imp 16234 89
+ 12795 7649
= 17 16236
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
imp 16235 16241
imp 16242 89
imp 16243 89
imp 14374 16244
imp 16245 89
imp 16246 89
imp 278 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
all 16253
imp 16254 89
= 7 626
imp 16256 89
all 16257
imp 16258 89
* 1 626
+ 16260 5
= 401 16261
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
imp 16259 16266
imp 16267 89
imp 16268 298
imp 12782 16269
all 16270
all 16271
imp 16272 89
imp 16243 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
all 16279
imp 771 298
imp 12827 16281
all 16282
all 16283
imp 16284 89
imp 14474 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
= 353 927
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
imp 925 16298
imp 16299 89
imp 16300 298
imp 919 16301
all 16302
all 16303
imp 16304 89
imp 915 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
imp 16310 89
all 16311
imp 16312 89
all 16313
all 16314
spec 950 5 3637
spec 16315 1 16316
spec 948 399 16317
spec 16293 3310 16318
* 401 324
s 16320
+ 16321 1
= 16322 12836
imp 16323 89
all 16324
imp 16325 89
+ 12841 16320
= 17 16327
imp 16328 89
all 16329
imp 16330 89
imp 16331 89
imp 16326 16332
imp 16333 89
imp 16334 89
imp 14462 16335
imp 16336 89
imp 16337 89
imp 278 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
imp 16343 89
all 16344
imp 16345 89
imp 12886 2809
all 16347
all 16348
* 363 353
s 16350
+ 16351 1
= 16352 12892
imp 16353 89
all 16354
imp 16355 89
+ 12897 16350
= 17 16357
imp 16358 89
all 16359
imp 16360 89
imp 16361 89
imp 16356 16362
imp 16363 89
imp 16364 89
imp 16349 16365
imp 16366 89
imp 16367 89
imp 278 16368
imp 16369 89
imp 16370 89
all 16371
imp 16372 89
imp 16373 89
all 16374
imp 16375 89
= 127 271
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
imp 269 16381
imp 16382 89
= 260 2611
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
imp 2610 16388
imp 16389 89
imp 14626 16390
imp 12827 16391
all 16392
all 16393
= 127 16327
imp 16395 89
all 16396
imp 16397 89
imp 16398 89
imp 16326 16399
imp 16400 89
imp 16401 89
imp 16394 16402
imp 16403 89
imp 16404 89
imp 16383 16405
imp 16406 89
imp 16407 89
all 16408
imp 16409 89
spec 16374 5 3637
spec 16408 1 3637
= 263 15085
imp 16413 89
all 16414
imp 16415 89
+ 15090 51
= 142 16417
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
imp 16416 16422
imp 16423 89
= 482 402
imp 16425 89
all 16426
imp 16427 89
= 482 364
imp 16429 89
all 16430
imp 16431 89
* 51 142
s 16433
= 7 16434
imp 16435 89
all 16436
imp 16437 89
* 1 16434
+ 16439 5
= 260 16440
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
imp 16438 16445
imp 16446 89
imp 16447 15081
imp 16432 16448
spec 16271 0 3637
spec 16449 51 16450
spec 486 260 3637
mp 16428 16451 16452
mp 16424 16453 3637
mp 278 3637 16454
= 5 363
imp 16456 89
* 302 260
s 16458
= 2251 16459
imp 16460 89
all 16461
imp 16462 89
* 1 16459
+ 16464 2249
= 401 16465
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
imp 16463 16470
imp 16471 89
+ 302 1
= 16473 325
imp 16474 89
all 16475
imp 16476 89
+ 6985 1
= 16478 1062
imp 16479 89
all 16480
imp 16481 89
* 6985 401
s 16483
= 7 16484
imp 16485 89
all 16486
imp 16487 89
* 1 16484
+ 16489 5
= 363 16490
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
imp 16488 16495
imp 16496 89
* 6985 142
s 16498
= 7 16499
imp 16500 89
all 16501
imp 16502 89
* 1 16499
+ 16504 5
= 260 16505
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
imp 16503 16510
imp 16511 89
imp 16497 16512
imp 16482 16513
imp 934 16268
imp 12886 16515
all 16516
spec 16517 6 3637
spec 16514 10138 16518
= 16478 6
imp 16520 89
all 16521
imp 16522 89
imp 8067 16523
spec 190 6 3637
spec 16524 363 16525
mp 395 16526 3637
mp 16477 16519 16527
* 399 401
s 16529
= 7 16530
imp 16531 89
all 16532
imp 16533 89
* 1 16530
+ 16535 5
= 363 16536
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 16534 16541
imp 16542 89
= 2606 16484
imp 16544 89
all 16545
imp 16546 89
+ 16489 2604
= 363 16548
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 16547 16553
imp 16554 89
imp 16543 16555
imp 8799 16556
* 302 363
s 16558
= 2796 16559
imp 16560 89
all 16561
imp 16562 89
* 1 16559
+ 16564 2794
= 324 16565
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
imp 16563 16570
imp 16571 89
imp 934 16572
imp 283 16573
all 16574
spec 16575 5 3637
spec 16557 1 16576
mp 395 16577 3637
all 16517
imp 1932 967
all 16580
all 16581
= 400 1062
imp 16583 89
all 16584
imp 16585 89
imp 861 16543
imp 16586 16587
imp 16582 16588
* 183 353
s 16590
= 7 16591
imp 16592 89
all 16593
imp 16594 89
* 1 16591
+ 16596 5
= 279 16597
imp 16598 89
all 16599
imp 16600 89
imp 16601 89
imp 16595 16602
imp 16603 89
imp 16604 934
imp 1598 16605
all 16606
all 16607
imp 16268 934
imp 12886 16609
imp 16608 16610
all 16611
* 183 279
s 16613
= 7 16614
imp 16615 89
all 16616
imp 16617 89
* 1 16614
+ 16619 5
= 1054 16620
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
imp 16618 16625
imp 16626 89
imp 16627 966
imp 756 16628
all 16629
all 16630
imp 771 966
imp 974 16632
imp 16631 16633
all 16634
all 16635
* 183 1054
s 16637
= 7 16638
imp 16639 89
all 16640
imp 16641 89
* 1 16638
+ 16643 5
= 1175 16644
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
imp 16642 16649
imp 16650 89
= 279 764
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
imp 762 16656
imp 16657 89
imp 16651 16658
imp 756 16659
all 16660
all 16661
= 324 880
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
imp 878 16667
imp 16668 89
imp 16669 16604
imp 974 16670
imp 16662 16671
all 16672
all 16673
all 16674
* 183 1175
s 16676
= 7 16677
imp 16678 89
all 16679
imp 16680 89
* 1 16677
+ 16682 5
= 1138 16683
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
imp 16681 16688
imp 16689 89
imp 16690 771
imp 756 16691
all 16692
all 16693
imp 981 16627
imp 974 16695
imp 16694 16696
all 16697
all 16698
all 16699
all 16700
= 1167 959
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
imp 957 16706
imp 16707 89
imp 16708 771
imp 756 16709
all 16710
all 16711
= 1175 764
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
imp 762 16717
imp 16718 89
imp 981 16719
imp 974 16720
imp 16712 16721
all 16722
all 16723
all 16724
all 16725
all 16726
spec 990 260 3637
spec 16727 142 16728
spec 16701 127 16729
spec 16675 17 16730
spec 16636 364 16731
spec 16612 5 16732
spec 16589 1 16733
mp 16579 16734 3637
mp 12782 16735 3637
mp 298 16736 3637
mp 16268 16578 16737
mp 16472 16528 16738
intro 16739
= 25 324
imp 16741 89
all 16742
imp 16743 89
imp 3203 8067
imp 136 16745
spec 225 5 3637
spec 16746 363 16747
spec 16186 363 16187
mp 12782 16749 3637
mp 16744 16748 16750
mp 16457 16751 3637
mp 395 16740 16752
mp 2263 3637 16753
intro 16754
* 17 279
s 16756
+ 16757 1
s 6
* 16759 142
s 16760
= 16758 16761
imp 16762 89
all 16763
imp 16764 89
* 1 16761
+ 16766 16756
= 260 16767
imp 16768 89
all 16769
imp 16770 89
imp 16771 89
imp 16765 16772
imp 16773 89
subst 2321 5 363 3637 6726
* 1936 142
s 16776
= 2606 16777
imp 16778 89
all 16779
imp 16780 89
* 1 16777
+ 16782 2604
= 260 16783
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
imp 16781 16788
imp 16789 89
* 325 127
s 16791
= 7 16792
imp 16793 89
all 16794
imp 16795 89
* 1 16792
+ 16797 5
= 142 16798
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 16796 16803
imp 16804 89
= 1116 16792
imp 16806 89
all 16807
imp 16808 89
+ 16797 363
= 142 16810
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
imp 16809 16815
imp 16816 89
* 1062 142
s 16818
= 4537 16819
imp 16820 89
all 16821
imp 16822 89
* 1 16819
+ 16824 324
= 260 16825
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
imp 16823 16830
imp 16831 89
= 7 16819
imp 16833 89
all 16834
imp 16835 89
+ 16824 5
= 260 16837
imp 16838 89
all 16839
imp 16840 89
imp 16841 89
imp 16836 16842
imp 16843 89
imp 16844 9100
imp 16832 16845
* 1526 260
s 16847
= 184 16848
imp 16849 89
all 16850
imp 16851 89
* 1 16848
+ 16853 17
= 401 16854
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
imp 16852 16859
imp 16860 89
= 7 16848
imp 16862 89
all 16863
imp 16864 89
+ 16853 5
= 401 16866
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
imp 16865 16871
imp 16872 89
imp 16873 119
imp 16861 16874
all 16875
= 184 16530
imp 16877 89
all 16878
imp 16879 89
+ 16535 17
= 363 16881
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
imp 16880 16886
imp 16887 89
imp 16543 119
imp 16888 16889
all 16890
all 16891
= 324 707
imp 16893 89
all 16894
imp 16895 89
imp 16896 89
imp 705 16897
imp 16898 89
= 324 854
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
imp 853 16904
imp 16905 89
imp 16906 119
imp 16899 16907
all 16908
all 16909
all 16910
spec 867 127 3637
spec 16911 17 16912
spec 16892 363 16913
spec 16876 401 16914
spec 16846 1 16915
* 325 260
s 16917
= 1116 16918
imp 16919 89
all 16920
imp 16921 89
* 1 16918
+ 16923 363
= 401 16924
imp 16925 89
all 16926
imp 16927 89
imp 16928 89
imp 16922 16929
imp 16930 89
= 4537 325
imp 16932 89
all 16933
imp 16934 89
= 4551 1062
imp 16936 89
all 16937
imp 16938 89
* 1062 401
s 16940
= 7 16941
imp 16942 89
all 16943
imp 16944 89
* 1 16941
+ 16946 5
= 363 16947
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
imp 16945 16952
imp 16953 89
imp 16954 16844
imp 16939 16955
spec 16517 363 3637
spec 16956 401 16957
spec 107 364 3637
mp 16935 16958 16959
mp 16931 16960 3637
mp 16817 16916 16961
= 184 670
imp 16963 89
all 16964
imp 16965 89
* 1 670
+ 16967 17
= 260 16968
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 16966 16973
imp 16974 89
subst 16975 5 363 3637 3637
mp 16805 16962 16976
subst 16790 401 1 16977 3637
subst 16774 363 5 16775 16978
mp 2263 3637 16979
intro 16980
mp 16457 16755 16981
intro 16982
dne 16983
intro 16984
intro 16985
gen 16986
gen 16987
mp 14374 3637 16988
mp 16243 16989 3637
intro 16990
mp 16246 16455 16991
intro 16992
mp 16249 16412 16993
intro 16994
mp 16410 16411 16995
intro 16996
intro 16997
mp 16272 3637 3637
intro 16999
intro 17000
mp 16274 3637 17001
intro 17002
dne 17003
mp 16272 16998 17004
intro 17005
mp 16243 3637 3637
intro 17007
intro 17008
mp 16274 3637 17009
intro 17010
dne 17011
mp 16243 17006 17012
intro 17013
mp 16275 17014 3637
mp 16376 3637 17015
intro 17016
gen 17017
mp 16277 3637 17018
intro 17019
dne 17020
mp 16346 3637 17021
intro 17022
gen 17023
mp 16280 16319 17024
intro 17025
dne 17026
intro 17027
mp 915 3637 3637
intro 17029
intro 17030
mp 2197 3637 17031
intro 17032
dne 17033
mp 915 17028 17034
intro 17035
mp 2196 3637 3637
intro 17037
intro 17038
mp 2197 3637 17039
intro 17040
dne 17041
mp 2196 17036 17042
intro 17043
mp 2198 3637 3637
intro 17045
intro 17046
mp 2200 3637 17047
intro 17048
dne 17049
mp 2198 17044 17050
intro 17051
mp 2200 3637 15031
intro 17053
dne 17054
mp 278 17052 17055
intro 17056
mp 2201 17057 3637
mp 16255 3637 17058
intro 17059
gen 17060
mp 2203 3637 17061
intro 17062
dne 17063
mp 16229 3637 17064
intro 17065
gen 17066
mp 2206 3637 17067
intro 17068
dne 17069
intro 17070
gen 17071
gen 17072
gen 17073
mp 2241 16203 17074
intro 17075
+ 7202 1
= 17077 163
imp 17078 89
all 17079
imp 17080 89
= 2166 7202
imp 17082 89
all 17083
imp 17084 89
* 322 127
= 2518 17086
imp 17087 89
all 17088
imp 17089 89
+ 17086 1
= 17091 5
imp 17092 89
all 17093
imp 17094 89
= 2518 5
imp 17096 89
all 17097
imp 17098 89
imp 17095 17099
imp 17090 17100
= 13939 17
imp 17102 89
all 17103
imp 17104 89
= 13939 5
imp 17106 89
all 17107
imp 17108 89
imp 123 17109
imp 17105 17110
all 17111
s 163
spec 140 17113 3637
spec 17112 6237 17114
spec 17101 70 17115
+ 161 51
+ 17117 1
= 17118 7202
imp 17119 89
all 17120
imp 17121 89
= 2166 17117
imp 17123 89
all 17124
imp 17125 89
+ 2516 51
= 2518 17127
imp 17128 89
all 17129
imp 17130 89
+ 17127 1
= 17132 5
imp 17133 89
all 17134
imp 17135 89
imp 17136 17099
imp 17131 17137
+ 163 51
spec 17112 17139 17114
spec 17138 6237 17140
= 17113 17139
= 2165 1
imp 17143 17099
spec 125 17113 3637
spec 17144 17139 17145
+ 51 6756
= 1 17117
= 17117 1
+ 6756 51
+ 3310 1
+ 1 3310
= 17151 17152
spec 15 6756 3637
spec 17153 51 17154
= 17117 15627
refl 17139
law 17157
subst 17156 163 6756 13309 17158
subst 17149 17150 17147 17155 17159
subst 17148 17139 17147 17160 17158
s 6756
+ 3310 51
= 1 17163
= 17163 1
+ 6756 0
s 17166
+ 3310 0
s 17168
= 17169 208
add0 6756
law 17171
refl 17167
law 17173
subst 17170 17166 6756 17172 17174
addS 6756 0
law 17176
subst 17165 17167 17162 17175 17177
refl 17150
law 17179
subst 17164 17150 17162 17178 17180
= 2165 208
refl 17113
law 17183
subst 17182 163 6756 13309 17184
subst 17143 17162 17150 17181 17185
subst 17143 17150 17147 17155 17186
subst 17143 17147 17139 17161 17187
mp 17142 17146 17188
mp 17126 17141 17189
+ 161 17
+ 17191 1
= 17192 7202
imp 17193 89
all 17194
imp 17195 89
= 17118 17191
imp 17197 89
all 17198
imp 17199 89
+ 2516 127
= 17132 17201
imp 17202 89
all 17203
imp 17204 89
+ 17201 1
= 17206 5
imp 17207 89
all 17208
imp 17209 89
imp 17210 17136
imp 17205 17211
+ 13937 51
+ 17213 1
= 17214 17
imp 17215 89
all 17216
imp 17217 89
= 17214 5
imp 17219 89
all 17220
imp 17221 89
imp 123 17222
imp 17218 17223
all 17224
+ 163 5
spec 140 17139 3637
spec 17225 17226 17227
spec 17212 6237 17228
= 162 161
imp 17230 89
all 17231
imp 17232 89
+ 2516 1
= 17234 2516
imp 17235 89
all 17236
imp 17237 89
+ 2516 5
= 17132 17239
imp 17240 89
all 17241
imp 17242 89
imp 495 17243
imp 17238 17244
+ 13937 1
= 17246 13937
imp 17247 89
all 17248
imp 17249 89
+ 13937 17
+ 17251 1
+ 13937 5
= 17252 17253
imp 17254 89
all 17255
imp 17256 89
imp 123 17257
imp 17250 17258
all 17259
* 363 260
+ 17261 1
= 17262 127
imp 17263 89
all 17264
imp 17265 89
+ 17261 17
+ 17267 1
= 17268 150
imp 17269 89
all 17270
imp 17271 89
imp 123 17272
imp 17266 17273
all 17274
all 17275
spec 159 163 3637
spec 17276 163 17277
spec 17260 51 17278
spec 17245 5 17279
spec 107 163 3637
mp 17233 17280 17281
mp 491 17282 3637
mp 17200 17229 17283
= 17226 6237
= 17191 1
imp 17286 17210
spec 125 17226 3637
spec 17287 6237 17288
+ 5 6756
= 1 7202
= 7202 1
* 6611 5
* 6812 17
= 17294 1
+ 264 163
+ 11712 161
= 17297 1
+ 5 163
+ 17 161
= 17300 25
refl 17299
law 17302
subst 17301 163 6756 13309 17303
+ 1 161
= 17297 17305
spec 56 5 3637
refl 17296
law 17308
subst 17306 264 5 17307 17309
subst 17298 17299 17290 17304 17310
* 6812 1
+ 55 2291
= 17312 17313
spec 6803 127 6804
spec 17314 5 17315
subst 17295 17296 17290 17311 17316
= 7202 2710
= 361 1
= 1 6625
= 6625 1
+ 142 0
s 17322
= 17323 208
refl 14084
law 17325
subst 17324 8466 127 8468 17326
addS 127 0
law 17328
subst 17321 14084 399 17327 17329
refl 6623
law 17331
subst 17320 6623 399 17330 17332
subst 17319 6623 6611 6631 17333
refl 6237
law 17335
subst 17318 399 6611 17334 17336
subst 17292 17293 17290 17317 17337
subst 17291 6237 17290 17338 17336
+ 6756 5
spec 17153 5 17154
= 17191 42
refl 17226
law 17343
subst 17342 163 6756 13309 17344
subst 17286 17340 17290 17341 17345
subst 17286 17290 6237 17339 17346
mp 17285 17289 17347
mp 17196 17284 17348
mp 17122 17190 17349
mp 17085 17116 17350
= 17091 3093
imp 17352 89
all 17353
imp 17354 89
imp 136 17355
imp 1475 17356
= 4657 260
imp 17358 89
all 17359
imp 17360 89
* 402 17
+ 17362 1
= 17363 3061
imp 17364 89
all 17365
imp 17366 89
imp 123 17367
imp 17361 17368
all 17369
* 364 17
+ 17371 1
= 17372 163
imp 17373 89
all 17374
imp 17375 89
imp 123 17376
imp 12939 17377
all 17378
all 17379
spec 172 399 3637
spec 17380 17 17381
spec 17370 5 17382
spec 17357 1 17383
mp 1780 17384 3637
mp 123 17385 3637
mp 17081 17351 17386
intro 17387
intro 17388
intro 17389
gen 17390
gen 17391
gen 17392
gen 17393
mp 2177 17076 17394
intro 17395
= 51 271
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
imp 269 17401
imp 17402 89
= 51 291
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
imp 289 17408
imp 17409 89
s 7584
+ 17411 1
= 17412 304
imp 17413 89
all 17414
imp 17415 89
+ 309 7584
= 51 17417
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
imp 17416 17422
imp 17423 89
imp 17410 17424
imp 466 17425
all 17426
all 17427
imp 17403 89
imp 17428 17429
imp 17430 89
imp 17431 89
imp 17403 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
spec 2161 51 3637
* 51 51
s 17439
= 263 17440
imp 17441 89
all 17442
imp 17443 89
* 1 17440
+ 17445 51
= 51 17446
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
imp 17444 17451
imp 17452 89
* 183 51
s 17454
= 7 17455
imp 17456 89
all 17457
imp 17458 89
* 1 17455
+ 17460 5
= 51 17461
imp 17462 89
all 17463
imp 17464 89
imp 17465 89
imp 17459 17466
imp 17467 89
+ 17162 1
* 302 51
s 17470
= 17469 17471
imp 17472 89
all 17473
imp 17474 89
* 1 17471
+ 17476 6756
= 51 17477
imp 17478 89
all 17479
imp 17480 89
imp 17481 89
imp 17475 17482
imp 17483 89
imp 17468 17484
imp 466 17485
all 17486
all 17487
imp 17453 89
imp 17488 17489
imp 17490 89
imp 17491 89
imp 17453 17492
imp 17493 89
spec 17435 51 3637
+ 262 0
= 17496 17440
spec 17442 0 3637
= 17496 1
+ 51 51
= 1 17440
= 17440 1
= 1 17500
= 17500 1
+ 51 0
s 17505
= 17506 208
add0 51
law 17508
refl 17506
law 17510
subst 17507 17505 51 17509 17511
addS 51 0
law 17513
subst 17504 17506 262 17512 17514
refl 17500
law 17516
subst 17503 17500 262 17515 17517
= 17440 208
spec 56 51 3637
refl 17440
law 17521
subst 17519 17439 51 17520 17522
subst 17502 262 17500 17518 17523
subst 17501 17440 17500 17524 17522
+ 17500 0
add0 17500
law 17527
= 17496 15632
refl 17496
law 17530
subst 17529 262 17500 17518 17531
subst 17499 17526 17500 17528 17532
subst 17499 17500 17440 17525 17533
mp 17497 17498 17534
intro 17535
mp 17444 3637 17536
* 0 17440
+ 17538 51
= 51 17539
spec 17448 0 3637
= 1 17539
= 17539 1
+ 0 51
spec 3 51 3637
= 17539 15627
= 17538 1
* 0 17500
spec 49 17500 3637
= 17538 48
refl 17538
law 17551
subst 17550 17440 17500 17524 17552
subst 17547 17548 0 17549 17553
refl 17539
law 17555
subst 17546 17538 0 17554 17556
subst 17543 17544 51 17545 17557
subst 17542 17539 51 17558 17556
mp 17540 17541 17559
intro 17560
mp 17450 17537 17561
intro 17562
mp 17453 3637 17563
= 184 17
imp 17565 89
all 17566
imp 17567 89
spec 196 5 3637
= 2 17
imp 17570 89
all 17571
imp 17572 89
= 400 0
imp 17574 89
all 17575
imp 17576 89
imp 112 8067
imp 17577 17578
spec 14799 0 14800
spec 17579 5 17580
mp 466 17581 3637
spec 112 5 3637
mp 17573 17582 17583
mp 17568 17569 17584
intro 17585
dne 17586
intro 17587
intro 17588
gen 17589
gen 17590
mp 17488 3637 17591
mp 17453 17592 17563
intro 17593
mp 17491 17564 17594
intro 17595
mp 17494 17495 17596
intro 17597
mp 17437 17438 17598
intro 17599
gen 17600
mp 2164 17396 17601
intro 17602
= 3515 17
imp 17604 89
all 17605
imp 17606 89
imp 17607 206
= 25 3513
imp 17609 89
all 17610
imp 17611 89
= 1052 3525
imp 3563 1750
imp 17614 89
imp 17615 89
imp 17613 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
imp 17627 89
all 17628
imp 17629 89
imp 17612 17630
imp 17631 89
imp 17608 17632
imp 17633 89
imp 17634 89
all 17635
imp 17636 89
spec 2056 3636 3637
spec 17637 1 17638
gen 17639
mp 2133 17603 17640
intro 17641
= 16478 17
imp 17643 89
all 17644
imp 17645 89
imp 17646 206
= 1052 402
= 323 1938
imp 17649 89
all 17650
imp 17651 89
+ 1943 260
= 17 17653
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 17652 17658
imp 17659 89
imp 17660 89
imp 1935 17661
imp 17662 89
imp 17663 89
imp 278 17664
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
imp 17672 1750
imp 17673 89
imp 17674 89
imp 17648 17675
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 7979 17689
imp 17690 89
imp 17647 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
all 17696
imp 2056 17697
all 17698
imp 491 206
= 1052 0
= 323 265
imp 17702 89
all 17703
imp 17704 89
+ 270 260
= 17 17706
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
imp 17705 17711
imp 17712 89
imp 17713 89
imp 469 17714
imp 17715 89
imp 17716 89
imp 278 17717
imp 17718 89
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 17725 1750
imp 17726 89
imp 17727 89
imp 17701 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
all 17734
imp 17735 89
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
all 17740
imp 17741 89
imp 7077 17742
imp 17743 89
imp 17700 17744
imp 17745 89
imp 17746 89
all 17747
imp 17748 89
all 17749
ind 2056
imp 495 257
= 259 0
imp 17725 438
imp 17754 89
imp 17755 89
imp 17753 17756
imp 17757 89
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
imp 17767 89
all 17768
imp 17769 89
imp 2949 17770
imp 17771 89
imp 17752 17772
imp 17773 89
spec 17747 0 3637
imp 495 17774
spec 461 0 3637
spec 17776 1 17777
mp 495 17778 9198
mp 17774 17775 17779
intro 17780
mp 17749 3637 17781
intro 17782
imp 495 1250
imp 17725 1895
imp 17785 89
imp 17786 89
imp 17753 17787
imp 17788 89
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
imp 2949 17801
imp 17802 89
imp 17784 17803
imp 17804 89
spec 17747 51 3637
spec 1331 0 3637
subst 17805 0 1 9258 17807
mp 17805 17806 17808
intro 17809
mp 17749 3637 17810
intro 17811
mp 207 17783 17812
intro 17813
dne 17814
gen 17815
mp 17750 17751 17816
spec 213 1 3637
mp 207 17818 3637
= 1988 127
imp 17820 89
all 17821
imp 17822 89
imp 17823 206
= 1786 364
imp 2022 1863
imp 17826 89
imp 17827 89
imp 17825 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
imp 17839 89
all 17840
imp 17841 89
imp 8061 17842
imp 17843 89
imp 17824 17844
imp 17845 89
imp 17846 89
all 17847
imp 17848 89
imp 14796 206
= 1052 363
imp 1811 1750
imp 17852 89
imp 17853 89
imp 17851 17854
imp 17855 89
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
all 17860
imp 17861 89
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
all 17866
imp 17867 89
imp 7964 17868
imp 17869 89
imp 17850 17870
imp 17871 89
imp 17872 89
all 17873
= 323 17
imp 17875 89
all 17876
imp 17877 89
imp 17878 206
= 1052 324
imp 1518 1750
imp 17881 89
imp 17882 89
imp 17880 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
all 17892
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
imp 8046 17897
imp 17898 89
imp 17879 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
spec 17904 1 3637
= 1659 142
imp 17906 89
all 17907
imp 17908 89
imp 17909 206
= 143 322
imp 17911 89
all 17912
imp 17913 89
= 1482 325
imp 1700 5729
imp 17916 89
imp 17917 89
imp 17915 17918
imp 17919 89
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
imp 17914 17932
imp 17933 89
imp 17910 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
= 323 399
imp 17940 89
all 17941
imp 17942 89
imp 17943 206
= 1927 324
imp 1518 1966
imp 17946 89
imp 17947 89
imp 17945 17948
imp 17949 89
imp 17950 89
all 17951
imp 17952 89
imp 17953 89
all 17954
imp 17955 89
imp 17956 89
all 17957
imp 17958 89
imp 17959 89
all 17960
imp 17961 89
imp 3186 17962
imp 17963 89
imp 17944 17964
imp 17965 89
imp 17966 89
all 17967
imp 5807 89
all 17969
imp 17970 89
spec 17971 6 3637
+ 12788 1
= 17973 260
imp 17974 89
all 17975
imp 17976 89
imp 17977 206
= 2689 402
imp 17979 89
all 17980
imp 17981 89
= 3765 1062
= 184 4812
imp 17984 89
all 17985
imp 17986 89
imp 17987 318
all 17988
all 17989
s 1176
* 17991 5
s 17992
= 323 17993
imp 17994 89
all 17995
imp 17996 89
* 1 17993
+ 17998 260
= 17 17999
imp 18000 89
all 18001
imp 18002 89
imp 18003 89
imp 17997 18004
imp 18005 89
imp 18006 89
imp 17990 18007
imp 18008 89
imp 18009 89
imp 278 18010
imp 18011 89
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
imp 3826 1633
imp 18019 89
imp 18020 89
imp 18018 18021
imp 18022 89
imp 18023 89
imp 17983 18024
imp 18025 89
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
all 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
imp 17982 18038
imp 18039 89
imp 17978 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 17909 231
imp 1553 1707
imp 18047 89
imp 18048 89
imp 1700 18049
imp 18050 89
imp 18051 89
imp 17915 18052
imp 18053 89
imp 18054 89
all 18055
imp 18056 89
imp 18057 89
all 18058
imp 18059 89
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
imp 17914 18066
imp 18067 89
imp 18046 18068
imp 18069 89
spec 18043 8 3637
= 17973 5
imp 18072 89
all 18073
imp 18074 89
= 18 0
imp 18075 18076
= 8 402
imp 18078 89
all 18079
imp 18080 89
= 259 1062
* 59 10722
= 18083 17
imp 18084 89
imp 429 18085
imp 18086 89
imp 18087 89
imp 391 18088
imp 18089 89
imp 18090 89
imp 18018 18091
imp 18092 89
imp 18093 89
imp 18082 18094
imp 18095 89
imp 18096 89
all 18097
imp 18098 89
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
all 18106
imp 18107 89
imp 18081 18108
imp 18109 89
imp 18077 18110
imp 18111 89
subst 3585 127 183 3637 15996
= 323 127
imp 18114 89
all 18115
imp 18116 89
imp 18117 1476
= 1786 324
imp 1518 1838
imp 18120 89
imp 18121 89
imp 18119 18122
imp 18123 89
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
all 18134
imp 18135 89
imp 8977 18136
imp 18137 89
imp 18118 18138
imp 18139 89
= 4657 142
imp 18141 89
all 18142
imp 18143 89
imp 18144 2247
= 143 401
imp 18146 89
all 18147
imp 18148 89
= 1482 353
imp 5786 3708
imp 18151 89
imp 18152 89
imp 18150 18153
imp 18154 89
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
all 18159
imp 18160 89
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
all 18165
imp 18166 89
imp 18149 18167
imp 18168 89
imp 18145 18169
imp 18170 89
= 4657 361
imp 18172 89
all 18173
imp 18174 89
imp 18175 206
= 1593 353
imp 5786 1636
imp 18178 89
imp 18179 89
imp 18177 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
all 18192
imp 18193 89
imp 12819 18194
imp 18195 89
imp 18176 18196
imp 18197 89
= 17973 361
imp 18199 89
all 18200
imp 18201 89
imp 18202 7074
= 362 402
imp 18204 89
all 18205
imp 18206 89
= 1593 1062
* 59 2519
= 18209 17
imp 18210 89
imp 429 18211
imp 18212 89
imp 18213 89
imp 1629 18214
imp 18215 89
imp 18216 89
imp 18018 18217
imp 18218 89
imp 18219 89
imp 18208 18220
imp 18221 89
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
all 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
imp 18207 18234
imp 18235 89
imp 18203 18236
imp 18237 89
imp 18198 18238
imp 18171 18239
= 1116 260
imp 18241 89
all 18242
imp 18243 89
imp 18244 1476
= 2689 363
imp 18246 89
all 18247
imp 18248 89
= 3765 279
imp 1166 3829
imp 18251 89
imp 18252 89
imp 18250 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18249 18267
imp 18268 89
imp 18245 18269
imp 18270 89
= 1116 322
imp 18272 89
all 18273
imp 18274 89
imp 18275 206
+ 325 127
= 18277 279
= 362 1675
imp 18279 89
all 18280
imp 18281 89
+ 1680 142
= 17 18283
imp 18284 89
all 18285
imp 18286 89
imp 18287 89
imp 18282 18288
imp 18289 89
imp 18290 89
imp 1672 18291
imp 18292 89
imp 18293 89
imp 278 18294
imp 18295 89
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
all 18300
imp 18301 89
imp 18302 1633
imp 18303 89
imp 18304 89
imp 1166 18305
imp 18306 89
imp 18307 89
imp 18278 18308
imp 18309 89
imp 18310 89
all 18311
imp 18312 89
imp 18313 89
all 18314
imp 18315 89
imp 18316 89
all 18317
imp 18318 89
imp 18319 89
all 18320
imp 18321 89
imp 12823 18322
imp 18323 89
imp 18276 18324
imp 18325 89
+ 12834 1
= 18327 322
imp 18328 89
all 18329
imp 18330 89
imp 18331 231
= 323 364
imp 18333 89
all 18334
imp 18335 89
= 18277 1526
= 184 4889
imp 18338 89
all 18339
imp 18340 89
imp 18341 318
all 18342
all 18343
s 1139
* 18345 5
s 18346
= 323 18347
imp 18348 89
all 18349
imp 18350 89
* 1 18347
+ 18352 260
= 17 18353
imp 18354 89
all 18355
imp 18356 89
imp 18357 89
imp 18351 18358
imp 18359 89
imp 18360 89
imp 18344 18361
imp 18362 89
imp 18363 89
imp 278 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
imp 18369 89
all 18370
imp 18371 89
imp 18302 1707
imp 18373 89
imp 18374 89
imp 18372 18375
imp 18376 89
imp 18377 89
imp 18337 18378
imp 18379 89
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
all 18390
imp 18391 89
imp 18336 18392
imp 18393 89
imp 18332 18394
imp 18395 89
imp 18326 18396
imp 18271 18397
all 18398
= 4537 127
imp 18400 89
all 18401
imp 18402 89
imp 18403 1476
= 128 324
imp 18405 89
all 18406
imp 18407 89
= 1786 1054
imp 4839 1838
imp 18410 89
imp 18411 89
imp 18409 18412
imp 18413 89
imp 18414 89
all 18415
imp 18416 89
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
imp 18408 18426
imp 18427 89
imp 18404 18428
imp 18429 89
= 4537 399
imp 18431 89
all 18432
imp 18433 89
imp 18434 206
= 1927 1054
imp 4839 1966
imp 18437 89
imp 18438 89
imp 18436 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
all 18451
imp 18452 89
imp 8773 18453
imp 18454 89
imp 18435 18455
imp 18456 89
+ 12890 1
= 18458 399
imp 18459 89
all 18460
imp 18461 89
imp 18462 231
= 1927 1491
= 184 5010
imp 18465 89
all 18466
imp 18467 89
imp 18468 318
all 18469
all 18470
s 4812
* 18472 5
s 18473
= 323 18474
imp 18475 89
all 18476
imp 18477 89
* 1 18474
+ 18479 260
= 17 18480
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
imp 18478 18485
imp 18486 89
imp 18487 89
imp 18471 18488
imp 18489 89
imp 18490 89
imp 278 18491
imp 18492 89
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
all 18497
imp 18498 89
imp 18499 2025
imp 18500 89
imp 18501 89
imp 18464 18502
imp 18503 89
imp 18504 89
all 18505
imp 18506 89
imp 18507 89
all 18508
imp 18509 89
imp 18510 89
all 18511
imp 18512 89
imp 18513 89
all 18514
imp 18515 89
imp 14732 18516
imp 18517 89
imp 18463 18518
imp 18519 89
imp 18457 18520
imp 18430 18521
all 18522
all 18523
spec 2051 142 3637
spec 18524 17 18525
spec 18399 5 18526
spec 18240 1 18527
mp 18140 18528 3637
mp 17966 18529 3637
subst 18112 183 127 18113 18530
mp 18070 18071 18531
intro 18532
mp 18045 3637 18533
intro 18534
gen 18535
mp 17968 17972 18536
intro 18537
dne 18538
mp 17939 3637 18539
intro 18540
gen 18541
mp 17874 17905 18542
intro 18543
dne 18544
mp 17849 3637 18545
intro 18546
gen 18547
mp 211 17819 18548
intro 18549
dne 18550
mp 17696 3637 18551
intro 18552
= 16473 5
imp 18554 89
all 18555
imp 18556 89
imp 18557 1250
= 8 183
imp 18559 89
all 18560
imp 18561 89
= 259 322
imp 12886 318
all 18564
all 18565
= 323 12892
imp 18567 89
all 18568
imp 18569 89
+ 12897 260
= 17 18571
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
imp 18570 18576
imp 18577 89
imp 18578 89
imp 18566 18579
imp 18580 89
imp 18581 89
imp 278 18582
imp 18583 89
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
all 18588
imp 18589 89
imp 18590 1895
imp 18591 89
imp 18592 89
imp 18563 18593
imp 18594 89
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 18601 89
all 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
imp 18562 18607
imp 18608 89
imp 18558 18609
imp 18610 89
spec 17694 51 3637
= 16478 5
imp 18613 89
all 18614
imp 18615 89
imp 18616 1250
= 8 399
imp 18618 89
all 18619
imp 18620 89
= 259 402
imp 17672 1895
imp 18623 89
imp 18624 89
imp 18622 18625
imp 18626 89
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
all 18631
imp 18632 89
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
imp 18621 18639
imp 18640 89
imp 18617 18641
imp 18642 89
spec 1331 6 3637
subst 18643 0 1 9258 18644
mp 18611 18612 18645
intro 18646
mp 17696 3637 18647
intro 18648
mp 207 18553 18649
intro 18650
dne 18651
gen 18652
intro 18653
gen 18654
mp 17699 17817 18655
mp 2057 17642 18656
intro 18657
imp 14496 89
imp 8121 89
imp 8764 8937
imp 872 18661
spec 225 17 3637
spec 18662 127 18663
mp 1785 18664 4274
subst 2976 17 127 3637 7020
mp 14496 3637 18666
intro 18667
mp 18660 18665 18668
imp 1663 18076
imp 1629 18088
imp 18671 89
imp 18672 89
imp 1700 18673
imp 18674 89
imp 18675 89
imp 1665 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
all 18682
imp 18683 89
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
imp 804 18690
imp 18691 89
imp 18670 18692
imp 18693 89
imp 1587 1476
imp 1629 1559
imp 18696 89
imp 18697 89
imp 1518 18698
imp 18699 89
imp 18700 89
imp 1594 18701
imp 18702 89
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
imp 1592 18715
imp 18716 89
imp 18695 18717
imp 18718 89
imp 1475 2247
imp 1518 3708
imp 18721 89
imp 18722 89
imp 1483 18723
imp 18724 89
imp 18725 89
all 18726
imp 18727 89
imp 18728 89
all 18729
imp 18730 89
imp 18731 89
all 18732
imp 18733 89
imp 18734 89
all 18735
imp 18736 89
imp 1481 18737
imp 18738 89
imp 18720 18739
imp 18740 89
+ 361 5
= 18742 260
imp 17361 2333
= 2689 401
imp 18745 89
all 18746
imp 18747 89
= 3765 353
= 5094 17
imp 18750 89
imp 429 18751
imp 18752 89
imp 18753 89
imp 3826 18754
imp 18755 89
imp 18756 89
imp 5786 18757
imp 18758 89
imp 18759 89
imp 18749 18760
imp 18761 89
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
all 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
imp 18748 18774
imp 18775 89
imp 18744 18776
imp 18777 89
= 4657 322
imp 18779 89
all 18780
imp 18781 89
imp 18782 206
= 323 401
imp 18784 89
all 18785
imp 18786 89
= 18277 353
imp 5786 18305
imp 18789 89
imp 18790 89
imp 18788 18791
imp 18792 89
imp 18793 89
all 18794
imp 18795 89
imp 18796 89
all 18797
imp 18798 89
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
all 18803
imp 18804 89
imp 18787 18805
imp 18806 89
imp 18783 18807
imp 18808 89
= 17973 322
imp 18810 89
all 18811
imp 18812 89
imp 18813 10622
= 323 402
imp 18815 89
all 18816
imp 18817 89
= 18277 1062
* 59 4971
= 18820 17
imp 18821 89
imp 429 18822
imp 18823 89
imp 18824 89
imp 18302 18825
imp 18826 89
imp 18827 89
imp 18018 18828
imp 18829 89
imp 18830 89
imp 18819 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 18818 18845
imp 18846 89
imp 18814 18847
imp 18848 89
imp 18809 18849
imp 18778 18850
imp 18743 18851
+ 322 17
= 18853 401
imp 1120 1476
imp 1203 1559
imp 18856 89
imp 18857 89
imp 1166 18858
imp 18859 89
imp 18860 89
imp 1129 18861
imp 18862 89
imp 18863 89
all 18864
imp 18865 89
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
imp 1127 18875
imp 18876 89
imp 18855 18877
imp 18878 89
= 1116 402
imp 18880 89
all 18881
imp 18882 89
imp 18883 206
= 4657 363
imp 18885 89
all 18886
imp 18887 89
+ 1062 127
= 18889 279
= 362 17993
imp 18891 89
all 18892
imp 18893 89
+ 17998 142
= 17 18895
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
imp 18894 18900
imp 18901 89
imp 18902 89
imp 17990 18903
imp 18904 89
imp 18905 89
imp 278 18906
imp 18907 89
imp 18908 89
all 18909
imp 18910 89
imp 18911 89
all 18912
imp 18913 89
imp 18914 1633
imp 18915 89
imp 18916 89
imp 1166 18917
imp 18918 89
imp 18919 89
imp 18890 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
imp 18931 89
all 18932
imp 18933 89
imp 18888 18934
imp 18935 89
imp 18884 18936
imp 18937 89
= 18327 402
imp 18939 89
all 18940
imp 18941 89
imp 18942 231
= 4657 364
imp 18944 89
all 18945
imp 18946 89
= 18889 1526
imp 18914 1707
imp 18949 89
imp 18950 89
imp 18372 18951
imp 18952 89
imp 18953 89
imp 18948 18954
imp 18955 89
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
imp 18962 89
all 18963
imp 18964 89
imp 18965 89
all 18966
imp 18967 89
imp 18947 18968
imp 18969 89
imp 18943 18970
imp 18971 89
imp 18938 18972
imp 18879 18973
imp 18854 18974
all 18975
+ 402 17
= 18977 363
imp 4797 1476
imp 4732 1559
imp 18980 89
imp 18981 89
imp 4839 18982
imp 18983 89
imp 18984 89
imp 4804 18985
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 4802 18999
imp 19000 89
imp 18979 19001
imp 19002 89
= 4537 364
imp 19004 89
all 19005
imp 19006 89
imp 19007 206
= 1116 324
imp 19009 89
all 19010
imp 19011 89
+ 1526 127
= 19013 1054
= 362 18347
imp 19015 89
all 19016
imp 19017 89
+ 18352 142
= 17 19019
imp 19020 89
all 19021
imp 19022 89
imp 19023 89
imp 19018 19024
imp 19025 89
imp 19026 89
imp 18344 19027
imp 19028 89
imp 19029 89
imp 278 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 19038 1633
imp 19039 89
imp 19040 89
imp 4839 19041
imp 19042 89
imp 19043 89
imp 19014 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
all 19056
imp 19057 89
imp 19012 19058
imp 19059 89
imp 19008 19060
imp 19061 89
= 18458 364
imp 19063 89
all 19064
imp 19065 89
imp 19066 231
= 1116 325
imp 19068 89
all 19069
imp 19070 89
= 19013 1491
imp 19038 1707
imp 19073 89
imp 19074 89
imp 18499 19075
imp 19076 89
imp 19077 89
imp 19072 19078
imp 19079 89
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
all 19084
imp 19085 89
imp 19086 89
all 19087
imp 19088 89
imp 19089 89
all 19090
imp 19091 89
imp 19071 19092
imp 19093 89
imp 19067 19094
imp 19095 89
imp 19062 19096
imp 19003 19097
imp 18978 19098
all 19099
all 19100
= 1470 324
= 4551 142
imp 19103 89
all 19104
imp 19105 89
imp 19106 1476
= 143 353
imp 19108 89
all 19109
imp 19110 89
= 1482 1175
imp 4916 1562
imp 19113 89
imp 19114 89
imp 19112 19115
imp 19116 89
imp 19117 89
all 19118
imp 19119 89
imp 19120 89
all 19121
imp 19122 89
imp 19123 89
all 19124
imp 19125 89
imp 19126 89
all 19127
imp 19128 89
imp 19111 19129
imp 19130 89
imp 19107 19131
imp 19132 89
= 4551 361
imp 19134 89
all 19135
imp 19136 89
imp 19137 206
= 362 353
imp 19139 89
all 19140
imp 19141 89
= 1593 1175
imp 4916 1636
imp 19144 89
imp 19145 89
imp 19143 19146
imp 19147 89
imp 19148 89
all 19149
imp 19150 89
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
all 19155
imp 19156 89
imp 19157 89
all 19158
imp 19159 89
imp 19142 19160
imp 19161 89
imp 19138 19162
imp 19163 89
+ 1936 1
= 19165 361
imp 19166 89
all 19167
imp 19168 89
imp 19169 231
= 362 1062
imp 19171 89
all 19172
imp 19173 89
= 1593 1176
= 184 5122
imp 19176 89
all 19177
imp 19178 89
imp 19179 318
all 19180
all 19181
s 4889
* 19183 5
s 19184
= 323 19185
imp 19186 89
all 19187
imp 19188 89
* 1 19185
+ 19190 260
= 17 19191
imp 19192 89
all 19193
imp 19194 89
imp 19195 89
imp 19189 19196
imp 19197 89
imp 19198 89
imp 19182 19199
imp 19200 89
imp 19201 89
imp 278 19202
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
imp 19207 89
all 19208
imp 19209 89
imp 19210 1710
imp 19211 89
imp 19212 89
imp 19175 19213
imp 19214 89
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
all 19225
imp 19226 89
imp 19174 19227
imp 19228 89
imp 19170 19229
imp 19230 89
imp 19164 19231
imp 19133 19232
imp 19102 19233
all 19234
all 19235
all 19236
spec 1738 142 3637
spec 19237 127 19238
spec 19101 1 19239
spec 18976 17 19240
spec 18852 5 19241
mp 1923 19242 3637
mp 18741 19243 3637
mp 18719 19244 3637
mp 18694 3637 19245
intro 19246
gen 19247
mp 1925 18669 19248
intro 19249
dne 19250
mp 2046 3637 19251
intro 19252
imp 1663 206
imp 1700 1636
imp 19255 89
imp 19256 89
imp 1665 19257
imp 19258 89
imp 19259 89
all 19260
imp 19261 89
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
all 19269
imp 19270 89
imp 804 19271
imp 19272 89
imp 19254 19273
imp 19274 89
= 1 18
= 13 51
= 400 127
imp 19278 89
all 19279
imp 19280 89
imp 19281 1250
= 1786 401
imp 1835 1307
imp 19284 89
imp 19285 89
imp 1089 19286
imp 19287 89
imp 19288 89
imp 19283 19289
imp 19290 89
imp 19291 89
all 19292
imp 19293 89
imp 19294 89
all 19295
imp 19296 89
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
all 19301
imp 19302 89
imp 7948 19303
imp 19304 89
imp 19282 19305
imp 19306 89
imp 19281 1476
imp 1089 1838
imp 19309 89
imp 19310 89
imp 19283 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
imp 19316 89
all 19317
imp 19318 89
imp 19319 89
all 19320
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
imp 7948 19325
imp 19326 89
imp 19308 19327
imp 19328 89
= 362 142
imp 19330 89
all 19331
imp 19332 89
imp 19333 2247
= 143 142
imp 19335 89
all 19336
imp 19337 89
= 1482 363
imp 1811 3708
imp 19340 89
imp 19341 89
imp 19339 19342
imp 19343 89
imp 19344 89
all 19345
imp 19346 89
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
all 19354
imp 19355 89
imp 19338 19356
imp 19357 89
imp 19334 19358
imp 19359 89
imp 19333 206
imp 1811 5729
imp 19362 89
imp 19363 89
imp 19339 19364
imp 19365 89
imp 19366 89
all 19367
imp 19368 89
imp 19369 89
all 19370
imp 19371 89
imp 19372 89
all 19373
imp 19374 89
imp 19375 89
all 19376
imp 19377 89
imp 19338 19378
imp 19379 89
imp 19361 19380
imp 19381 89
imp 19382 3202
imp 19360 19383
= 323 260
imp 19385 89
all 19386
imp 19387 89
imp 19388 1476
= 3765 324
imp 1518 3829
imp 19391 89
imp 19392 89
imp 19390 19393
imp 19394 89
imp 19395 89
all 19396
imp 19397 89
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
all 19402
imp 19403 89
imp 19404 89
all 19405
imp 19406 89
imp 10825 19407
imp 19408 89
imp 19389 19409
imp 19410 89
imp 19388 206
imp 1518 18021
imp 19413 89
imp 19414 89
imp 19390 19415
imp 19416 89
imp 19417 89
all 19418
imp 19419 89
imp 19420 89
all 19421
imp 19422 89
imp 19423 89
all 19424
imp 19425 89
imp 19426 89
all 19427
imp 19428 89
imp 10825 19429
imp 19430 89
imp 19412 19431
imp 19432 89
imp 19433 119
imp 19411 19434
all 19435
= 4657 127
imp 19437 89
all 19438
imp 19439 89
imp 19440 1476
= 128 401
imp 19442 89
all 19443
imp 19444 89
= 1786 353
imp 5786 1838
imp 19447 89
imp 19448 89
imp 19446 19449
imp 19450 89
imp 19451 89
all 19452
imp 19453 89
imp 19454 89
all 19455
imp 19456 89
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
imp 19445 19463
imp 19464 89
imp 19441 19465
imp 19466 89
imp 19440 206
imp 5786 1863
imp 19469 89
imp 19470 89
imp 19446 19471
imp 19472 89
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
all 19480
imp 19481 89
imp 19482 89
all 19483
imp 19484 89
imp 19445 19485
imp 19486 89
imp 19468 19487
imp 19488 89
imp 19489 119
imp 19467 19490
all 19491
all 19492
spec 1889 17 3637
spec 19493 17 19494
spec 19436 5 19495
spec 19384 51 19496
imp 3155 2247
= 1482 142
imp 1277 3708
imp 19500 89
imp 19501 89
imp 19499 19502
imp 19503 89
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
all 19514
imp 19515 89
imp 872 19516
imp 19517 89
imp 19498 19518
imp 19519 89
subst 19520 127 17 3637 3637
mp 19329 19497 19521
spec 1916 17 3637
mp 19307 19522 19523
subst 2321 5 51 19524 6726
= 482 51
imp 1657 206
imp 1587 19527
spec 5810 183 5811
spec 19528 1 19529
subst 3585 127 17 3637 15996
spec 107 183 3637
subst 8055 17 127 19531 19532
mp 1921 19530 19533
mp 1987 19534 3637
subst 2937 1 0 19535 4049
subst 19526 0 1 19536 17509
subst 19277 51 5 19525 19537
refl 8
law 19539
subst 19276 8 51 19538 19540
imp 8055 1250
= 1593 142
imp 1629 1307
imp 19544 89
imp 19545 89
imp 1277 19546
imp 19547 89
imp 19548 89
imp 19543 19549
imp 19550 89
imp 19551 89
all 19552
imp 19553 89
imp 19554 89
all 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
imp 19560 89
all 19561
imp 19562 89
imp 8937 19563
imp 19564 89
imp 19542 19565
imp 19566 89
= 399 208
refl 183
law 19569
subst 19568 17 127 19531 19570
spec 1916 183 3637
subst 19567 183 399 19571 19572
subst 19275 51 8 19541 19573
mp 2046 3637 19574
intro 19575
mp 18659 19253 19576
intro 19577
dne 19578
mp 2046 3637 19579
intro 19580
= 13 0
subst 2321 5 0 5815 6726
= 2 0
imp 872 4265
imp 1475 19585
= 4657 5
imp 19587 89
all 19588
imp 19589 89
imp 123 19590
imp 5756 19591
all 19592
spec 140 399 3637
spec 19593 17 19594
spec 19586 183 19595
mp 1780 19596 3637
mp 7155 19597 7266
mp 1921 19530 19598
mp 1987 19599 3637
subst 2937 1 0 19600 4049
add0 0
law 19602
subst 19584 0 1 19601 19603
subst 19582 0 5 19583 19604
subst 19276 8 0 19605 19540
= 1659 5
imp 19607 89
all 19608
imp 19609 89
imp 19610 257
= 8 322
imp 19612 89
all 19613
imp 19614 89
= 259 325
imp 1700 438
imp 19617 89
imp 19618 89
imp 19616 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
imp 19615 19633
imp 19634 89
imp 19611 19635
imp 19636 89
imp 19610 19637
spec 461 399 3637
spec 19638 183 19639
= 1659 6
imp 19641 89
all 19642
imp 19643 89
imp 4265 19644
spec 190 399 3637
spec 19645 17 19646
mp 1780 19647 3637
mp 1992 19640 19648
subst 19275 0 8 19606 19649
mp 2046 3637 19650
intro 19651
mp 4261 19581 19652
intro 19653
dne 19654
intro 19655
intro 19656
gen 19657
gen 19658
gen 19659
gen 19660
mp 2052 18658 19661
intro 19662
spec 1050 1 3637
imp 17568 1250
= 1052 260
imp 1113 1307
imp 19667 89
imp 19668 89
imp 352 19669
imp 19670 89
imp 19671 89
imp 19666 19672
imp 19673 89
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
all 19678
imp 19679 89
imp 19680 89
all 19681
imp 19682 89
imp 19683 89
all 19684
imp 19685 89
imp 7944 19686
imp 19687 89
imp 19665 19688
imp 19689 89
* 52 51
= 19691 1
= 6702 5
= 6426 17
= 1302 5
imp 19695 19307
imp 1356 19696
imp 1452 19697
imp 1452 19698
imp 19694 19699
= 8466 127
imp 19333 1250
imp 1553 1307
imp 19703 89
imp 19704 89
imp 1811 19705
imp 19706 89
imp 19707 89
imp 19339 19708
imp 19709 89
imp 19710 89
all 19711
imp 19712 89
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
all 19720
imp 19721 89
imp 19338 19722
imp 19723 89
imp 19702 19724
imp 19725 89
imp 1303 19726
imp 1356 19727
imp 3431 19728
imp 6392 19729
imp 19701 19730
all 19731
= 17322 142
imp 19388 1250
imp 3826 1307
imp 19735 89
imp 19736 89
imp 1518 19737
imp 19738 89
imp 19739 89
imp 19390 19740
imp 19741 89
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
all 19746
imp 19747 89
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
all 19752
imp 19753 89
imp 10825 19754
imp 19755 89
imp 19734 19756
imp 19757 89
imp 1303 19758
imp 1356 19759
imp 391 19760
imp 1277 19761
imp 19733 19762
all 19763
all 19764
= 4657 401
imp 19766 89
all 19767
imp 19768 89
imp 19769 1250
= 1128 353
imp 1203 1307
imp 19772 89
imp 19773 89
imp 5786 19774
imp 19775 89
imp 19776 89
imp 19771 19777
imp 19778 89
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
imp 19788 89
all 19789
imp 19790 89
imp 10829 19791
imp 19792 89
imp 19770 19793
imp 19794 89
imp 1303 19795
imp 429 19796
imp 1113 19797
imp 352 19798
imp 19666 19799
all 19800
all 19801
all 19802
= 1116 363
imp 19804 89
all 19805
imp 19806 89
imp 19807 1121
= 4803 279
imp 4732 1209
imp 19810 89
imp 19811 89
imp 1166 19812
imp 19813 89
imp 19814 89
imp 19809 19815
imp 19816 89
imp 19817 89
all 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
all 19827
imp 19828 89
imp 10839 19829
imp 19830 89
imp 19808 19831
imp 19832 89
imp 1115 19833
imp 429 19834
imp 1835 19835
imp 1089 19836
imp 19283 19837
all 19838
all 19839
all 19840
all 19841
= 4537 401
imp 19843 89
all 19844
imp 19845 89
imp 19846 1121
= 1123 324
imp 19848 89
all 19849
imp 19850 89
= 1128 1054
imp 4839 1212
imp 19853 89
imp 19854 89
imp 19852 19855
imp 19856 89
imp 19857 89
all 19858
imp 19859 89
imp 19860 89
all 19861
imp 19862 89
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 19851 19869
imp 19870 89
imp 19847 19871
imp 19872 89
imp 1115 19873
imp 429 19874
imp 1113 19875
imp 1811 19876
imp 17851 19877
all 19878
all 19879
all 19880
all 19881
all 19882
spec 1244 5 3637
spec 19883 5 19884
spec 19842 51 19885
spec 19803 0 19886
spec 19765 1 19887
spec 19732 1 19888
spec 19700 51 19889
mp 19693 19890 6707
mp 1006 19891 3637
mp 1006 19892 3637
mp 481 19893 3637
* 6878 51
= 19895 1
= 19895 52
refl 19691
law 19898
subst 19897 52 1 6896 19899
subst 19896 52 1 6896 19900
mp 19692 19894 19901
mp 19690 3637 19902
intro 19903
gen 19904
mp 1049 19664 19905
intro 19906
dne 19907
gen 19908
mp 1917 19663 19909
intro 19910
= 142 127
= 260 142
= 69 208
imp 19914 89
all 19915
spec 213 59 3637
= 0 59
spec 3647 59 3648
= 482 163
imp 19920 89
all 19921
imp 19922 89
imp 495 19923
imp 738 19924
spec 502 5 3637
spec 19925 1 19926
imp 1525 11817
imp 19928 89
imp 19929 89
imp 278 19930
imp 19931 89
imp 19932 89
all 19933
imp 19934 89
imp 19935 89
all 19936
imp 19937 89
imp 19938 495
spec 1741 401 3637
spec 19939 5 19940
mp 1835 19941 3637
mp 491 19927 19942
imp 4983 495
spec 1741 127 3637
spec 19944 1 19945
mp 429 19946 3637
mp 495 19943 19947
mp 499 19919 19948
subst 13840 59 0 3637 13849
mp 19918 19949 19950
intro 19951
mp 100 19917 19952
= 401 260
* 401 208
* 260 208
= 19955 19956
* 363 208
= 19958 19955
= 363 401
imp 19959 19960
* 324 208
= 19962 236
= 324 5
imp 19963 19964
all 19965
spec 244 401 3637
spec 19966 260 19967
spec 19961 1 19968
= 3907 2836
= 9896 1
* 69 260
* 598 401
= 19973 1
* 5 3305
* 401 598
= 1 19976
= 19976 1
* 260 5534
* 401 3315
= 19980 1
* 5 7691
* 17 10795
= 19983 70
spec 5558 17 5559
refl 19982
law 19986
subst 19984 7691 3305 19985 19987
* 2134 17
= 9817 9836
spec 9892 260 9893
spec 19990 17 19991
* 3061 17
* 5555 127
= 19994 2465
refl 19993
law 19996
subst 19995 3061 2134 5560 19997
= 1 19994
= 7698 9738
spec 5587 5 5588
spec 20000 17 20001
subst 19999 19993 19979 20002 19997
subst 19981 19993 19989 19998 20003
subst 19981 19989 19982 19992 20004
subst 19981 19982 19975 19988 20005
= 19976 2836
refl 15190
law 20008
subst 20007 69 5534 7358 20009
subst 19978 19979 19975 20006 20010
subst 19977 15190 19975 20011 20009
* 5534 260
spec 9891 260 9894
= 19973 5541
refl 19972
law 20016
subst 20015 69 5534 7358 20017
subst 19974 20013 19975 20014 20018
subst 19974 19975 15190 20012 20019
= 1 19973
imp 4873 4321
imp 4940 4845
imp 20023 89
imp 20024 89
imp 4916 20025
imp 20026 89
imp 20027 89
imp 4880 20028
imp 20029 89
imp 20030 89
all 20031
imp 20032 89
imp 20033 89
all 20034
imp 20035 89
imp 20036 89
all 20037
imp 20038 89
imp 20039 89
all 20040
imp 20041 89
imp 4878 20042
imp 20043 89
imp 20022 20044
imp 20045 89
imp 4994 4323
imp 5061 4946
imp 20048 89
imp 20049 89
imp 5037 20050
imp 20051 89
imp 20052 89
imp 5001 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
imp 20058 89
all 20059
imp 20060 89
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
all 20065
imp 20066 89
imp 4999 20067
imp 20068 89
imp 20047 20069
imp 20070 89
* 504 401
= 20072 142
imp 4298 20073
imp 4681 20074
imp 4705 20075
imp 5093 20076
imp 20071 20077
imp 5106 4423
imp 5173 5067
imp 20080 89
imp 20081 89
imp 5149 20082
imp 20083 89
imp 20084 89
imp 5113 20085
imp 20086 89
imp 20087 89
all 20088
imp 20089 89
imp 20090 89
all 20091
imp 20092 89
imp 20093 89
all 20094
imp 20095 89
imp 20096 89
all 20097
imp 20098 89
imp 5111 20099
imp 20100 89
imp 20079 20101
imp 20102 89
= 4537 1141
imp 20104 89
all 20105
imp 20106 89
+ 1146 324
= 17 20108
imp 20109 89
all 20110
imp 20111 89
imp 20112 89
imp 20107 20113
imp 20114 89
imp 20115 89
imp 1137 20116
imp 20117 89
imp 20118 89
imp 278 20119
imp 20120 89
imp 20121 89
all 20122
imp 20123 89
imp 20124 89
all 20125
imp 20126 89
= 5094 260
imp 5216 20128
imp 1203 20129
imp 20127 20130
imp 5205 20131
imp 20103 20132
all 20133
imp 5228 4501
imp 5296 5179
imp 20136 89
imp 20137 89
imp 5272 20138
imp 20139 89
imp 20140 89
imp 5236 20141
imp 20142 89
imp 20143 89
all 20144
imp 20145 89
imp 20146 89
all 20147
imp 20148 89
imp 20149 89
all 20150
imp 20151 89
imp 20152 89
all 20153
imp 20154 89
imp 5234 20155
imp 20156 89
imp 20135 20157
imp 20158 89
+ 279 363
= 20160 1054
imp 19938 1205
imp 4732 20162
imp 4839 20163
imp 20161 20164
imp 20159 20165
all 20166
all 20167
imp 5339 5229
imp 5407 5302
imp 20170 89
imp 20171 89
imp 5383 20172
imp 20173 89
imp 20174 89
imp 5347 20175
imp 20176 89
imp 20177 89
all 20178
imp 20179 89
imp 20180 89
all 20181
imp 20182 89
imp 20183 89
all 20184
imp 20185 89
imp 20186 89
all 20187
imp 20188 89
imp 5345 20189
imp 20190 89
imp 20169 20191
imp 20192 89
imp 4940 5327
imp 4916 20194
imp 4880 20195
imp 20193 20196
all 20197
all 20198
all 20199
= 5440 1138
imp 20201 89
all 20202
imp 20203 89
imp 20204 1121
+ 1138 1
= 20206 1167
imp 20207 89
all 20208
imp 20209 89
+ 4425 127
= 20211 4881
= 362 5358
imp 20213 89
all 20214
imp 20215 89
+ 5363 142
= 17 20217
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
imp 20216 20222
imp 20223 89
imp 20224 89
imp 5355 20225
imp 20226 89
imp 20227 89
imp 278 20228
imp 20229 89
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
all 20234
imp 20235 89
imp 20236 1209
imp 20237 89
imp 20238 89
imp 5486 20239
imp 20240 89
imp 20241 89
imp 20212 20242
imp 20243 89
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
all 20254
imp 20255 89
imp 20210 20256
imp 20257 89
imp 20205 20258
imp 20259 89
imp 5061 1458
imp 5037 20261
imp 5001 20262
imp 20260 20263
all 20264
all 20265
all 20266
all 20267
+ 4889 1
= 20269 401
imp 20270 89
all 20271
imp 20272 89
imp 20273 1121
= 1123 1130
imp 20275 89
all 20276
imp 20277 89
= 1128 5002
v n23
= 184 20280
imp 20281 89
all 20282
imp 20283 89
imp 20284 318
all 20285
all 20286
s 5348
* 20288 5
s 20289
= 323 20290
imp 20291 89
all 20292
imp 20293 89
* 1 20290
+ 20295 260
= 17 20296
imp 20297 89
all 20298
imp 20299 89
imp 20300 89
imp 20294 20301
imp 20302 89
imp 20303 89
imp 20287 20304
imp 20305 89
imp 20306 89
imp 278 20307
imp 20308 89
imp 20309 89
all 20310
imp 20311 89
imp 20312 89
all 20313
imp 20314 89
imp 20315 1212
imp 20316 89
imp 20317 89
imp 20279 20318
imp 20319 89
imp 20320 89
all 20321
imp 20322 89
imp 20323 89
all 20324
imp 20325 89
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
imp 20278 20332
imp 20333 89
imp 20274 20334
imp 20335 89
= 1052 1167
imp 5149 1459
imp 20337 20338
imp 20336 20339
all 20340
all 20341
all 20342
all 20343
all 20344
spec 1468 324 3637
spec 20345 363 20346
spec 20268 260 20347
spec 20200 142 20348
spec 20168 127 20349
spec 20134 17 20350
spec 20078 5 20351
mp 20046 20352 3637
mp 4972 20353 3637
mp 4681 20354 3637
mp 1811 20355 3637
mp 391 20356 3637
subst 20021 19972 127 20357 20017
subst 4706 19972 15190 20020 20358
* 504 363
= 20360 142
imp 4298 20361
imp 4681 20362
imp 4705 20363
imp 5093 20364
imp 5091 20365
= 1204 260
imp 5216 20367
imp 1203 20368
imp 20127 20369
imp 5205 20370
imp 5203 20371
all 20372
imp 19938 4841
imp 4732 20374
imp 4839 20375
imp 20161 20376
imp 5326 20377
all 20378
all 20379
= 279 0
imp 5339 20381
* 59 1167
= 20383 17
imp 20384 89
imp 429 20385
imp 20386 89
imp 20387 89
imp 5407 20388
imp 20389 89
imp 20390 89
imp 5383 20391
imp 20392 89
imp 20393 89
imp 5347 20394
imp 20395 89
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
all 20400
imp 20401 89
imp 20402 89
all 20403
imp 20404 89
imp 20405 89
all 20406
imp 20407 89
imp 5345 20408
imp 20409 89
imp 20382 20410
imp 20411 89
imp 429 4942
imp 4940 20413
imp 4916 20414
imp 4880 20415
imp 20412 20416
all 20417
all 20418
all 20419
spec 20268 401 20347
spec 20420 142 20421
spec 20380 127 20422
spec 20373 17 20423
spec 20366 5 20424
mp 4970 20425 3637
mp 4972 20426 3637
mp 4681 20427 3637
mp 1811 20428 3637
mp 391 20429 3637
subst 19971 127 15190 20359 20430
subst 19971 9890 9876 9895 9900
subst 9901 5530 9876 20432 9899
subst 9928 9876 5530 20433 9961
subst 9928 5530 15190 20431 20434
subst 19970 69 208 3637 20435
mp 19957 19969 20436
mp 19954 3637 20437
intro 20438
gen 20439
mp 19916 19953 20440
intro 20441
dne 20442
mp 19913 3637 20443
intro 20444
gen 20445
mp 4303 4304 20446
intro 20447
dne 20448
mp 19912 3637 20449
intro 20450
gen 20451
mp 4300 4301 20452
intro 20453
dne 20454
mp 14496 3637 20455
intro 20456
gen 20457
mp 4300 4301 20458
intro 20459
dne 20460
mp 37 3637 20461
intro 20462
gen 20463
mp 1784 4274 20464
intro 20465
dne 20466
mp 119 3637 20467
intro 20468
spec 5752 1 5812
mp 1780 20470 3637
mp 1884 20471 3637
subst 2937 1 0 20472 4049
subst 3202 0 1 20473 5815
mp 119 3637 20474
intro 20475
mp 4261 20469 20476
intro 20477
dne 20478
intro 20479
intro 20480
gen 20481
gen 20482
gen 20483
gen 20484
mp 1890 19911 20485
intro 20486
mp 1747 3637 3637
intro 20488
intro 20489
mp 1770 3637 20490
intro 20491
dne 20492
mp 1746 20493 3637
intro 20494
intro 20495
gen 20496
gen 20497
gen 20498
mp 1776 20487 20499
intro 20500
imp 1383 495
all 20502
imp 1741 20503
all 20504
imp 1356 495
all 20506
ind 1741
subst 2937 1 51 7089 4049
spec 486 0 3637
subst 495 51 1 20509 20510
intro 20511
gen 20512
mp 20507 20508 20513
subst 2321 5 1418 3637 6726
= 482 805
imp 20516 89
all 20517
imp 20518 89
imp 495 20519
imp 8933 20520
spec 502 183 3637
spec 20521 1 20522
spec 486 17 3637
mp 8929 20523 20524
imp 429 495
spec 20526 1 3637
mp 1417 20527 3637
mp 495 20525 20528
subst 495 1418 5 20515 20529
intro 20530
mp 1419 20531 7291
intro 20532
mp 1417 20533 7299
intro 20534
mp 1422 20535 3637
mp 491 3637 20536
intro 20537
gen 20538
mp 1424 7142 20539
intro 20540
dne 20541
intro 20542
gen 20543
intro 20544
gen 20545
mp 20505 20514 20546
mp 1742 20501 20547
intro 20548
imp 18813 18076
imp 18302 18088
imp 20551 89
imp 20552 89
imp 18018 20553
imp 20554 89
imp 20555 89
imp 18819 20556
imp 20557 89
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
all 20562
imp 20563 89
imp 20564 89
all 20565
imp 20566 89
imp 20567 89
all 20568
imp 20569 89
imp 18818 20570
imp 20571 89
imp 20550 20572
imp 20573 89
= 10606 0
imp 18942 20575
+ 363 401
* 59 20577
= 20578 17
imp 20579 89
imp 429 20580
imp 20581 89
imp 20582 89
imp 18914 20583
imp 20584 89
imp 20585 89
imp 18372 20586
imp 20587 89
imp 20588 89
imp 18948 20589
imp 20590 89
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
all 20598
imp 20599 89
imp 20600 89
all 20601
imp 20602 89
imp 18947 20603
imp 20604 89
imp 20576 20605
imp 20606 89
imp 19066 17753
+ 324 363
* 59 20609
= 20610 17
imp 20611 89
imp 429 20612
imp 20613 89
imp 20614 89
imp 19038 20615
imp 20616 89
imp 20617 89
imp 18499 20618
imp 20619 89
imp 20620 89
imp 19072 20621
imp 20622 89
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
all 20627
imp 20628 89
imp 20629 89
all 20630
imp 20631 89
imp 20632 89
all 20633
imp 20634 89
imp 19071 20635
imp 20636 89
imp 20608 20637
imp 20638 89
* 322 1
* 403 20640
* 20641 259
= 20642 17371
+ 16792 1
= 20644 12892
imp 20645 89
all 20646
imp 20647 89
+ 12897 16791
= 17 20649
imp 20650 89
all 20651
imp 20652 89
imp 20653 89
imp 20648 20654
imp 20655 89
imp 20656 89
imp 18566 20657
imp 20658 89
imp 20659 89
imp 278 20660
imp 20661 89
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
all 20666
imp 20667 89
+ 16819 1
= 20669 1938
imp 20670 89
all 20671
imp 20672 89
+ 1943 16818
= 17 20674
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
imp 20673 20679
imp 20680 89
imp 20681 89
imp 1935 20682
imp 20683 89
imp 20684 89
imp 278 20685
imp 20686 89
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
all 20691
imp 20692 89
+ 16848 1
= 20694 1604
imp 20695 89
all 20696
imp 20697 89
+ 1609 16847
= 17 20699
imp 20700 89
all 20701
imp 20702 89
imp 20703 89
imp 20698 20704
imp 20705 89
imp 20706 89
imp 1601 20707
imp 20708 89
imp 20709 89
imp 278 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
+ 402 322
= 20719 364
+ 364 402
= 20721 325
* 1491 401
s 20723
+ 20724 1
= 20725 1675
imp 20726 89
all 20727
imp 20728 89
+ 1680 20723
= 17 20730
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
imp 20729 20735
imp 20736 89
imp 20737 89
imp 1672 20738
imp 20739 89
imp 20740 89
imp 278 20741
imp 20742 89
imp 20743 89
all 20744
imp 20745 89
imp 20746 89
all 20747
imp 20748 89
= 400 1938
imp 20750 89
all 20751
imp 20752 89
+ 1943 127
= 17 20754
imp 20755 89
all 20756
imp 20757 89
imp 20758 89
imp 20753 20759
imp 20760 89
imp 20761 89
imp 1935 20762
imp 20763 89
imp 20764 89
imp 278 20765
imp 20766 89
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
all 20771
imp 20772 89
* 17371 1
* 20774 1701
= 20775 16791
= 19165 325
imp 20777 89
all 20778
imp 20779 89
= 1701 0
imp 20780 20781
= 4537 1062
imp 20783 89
all 20784
imp 20785 89
+ 1491 127
= 20787 1176
= 362 18474
imp 20789 89
all 20790
imp 20791 89
+ 18479 142
= 17 20793
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
imp 20792 20798
imp 20799 89
imp 20800 89
imp 18471 20801
imp 20802 89
imp 20803 89
imp 278 20804
imp 20805 89
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
+ 353 324
* 59 20813
= 20814 17
imp 20815 89
imp 429 20816
imp 20817 89
imp 20818 89
imp 20812 20819
imp 20820 89
imp 20821 89
imp 19210 20822
imp 20823 89
imp 20824 89
imp 20788 20825
imp 20826 89
imp 20827 89
all 20828
imp 20829 89
imp 20830 89
all 20831
imp 20832 89
imp 20833 89
all 20834
imp 20835 89
imp 20836 89
all 20837
imp 20838 89
imp 20786 20839
imp 20840 89
imp 20782 20841
imp 20842 89
imp 20776 20843
imp 20773 20844
imp 20718 20845
imp 20749 20846
imp 20722 20847
+ 325 364
= 20849 1062
* 1176 363
s 20851
+ 20852 1
= 20853 17993
imp 20854 89
all 20855
imp 20856 89
+ 17998 20851
= 17 20858
imp 20859 89
all 20860
imp 20861 89
imp 20862 89
imp 20857 20863
imp 20864 89
imp 20865 89
imp 17990 20866
imp 20867 89
imp 20868 89
imp 278 20869
imp 20870 89
imp 20871 89
all 20872
imp 20873 89
imp 20874 89
all 20875
imp 20876 89
= 400 1604
imp 20878 89
all 20879
imp 20880 89
+ 1609 127
= 17 20882
imp 20883 89
all 20884
imp 20885 89
imp 20886 89
imp 20881 20887
imp 20888 89
imp 20889 89
imp 1601 20890
imp 20891 89
imp 20892 89
imp 278 20893
imp 20894 89
imp 20895 89
all 20896
imp 20897 89
imp 20898 89
all 20899
imp 20900 89
= 18083 16818
+ 1602 1
= 20903 1062
imp 20904 89
all 20905
imp 20906 89
= 10722 0
imp 20907 20908
= 4551 1526
imp 20910 89
all 20911
imp 20912 89
+ 1176 127
= 20914 1139
= 184 5245
imp 20916 89
all 20917
imp 20918 89
imp 20919 318
all 20920
all 20921
s 5010
* 20923 5
s 20924
= 323 20925
imp 20926 89
all 20927
imp 20928 89
* 1 20925
+ 20930 260
= 17 20931
imp 20932 89
all 20933
imp 20934 89
imp 20935 89
imp 20929 20936
imp 20937 89
imp 20938 89
imp 20922 20939
imp 20940 89
imp 20941 89
imp 278 20942
imp 20943 89
imp 20944 89
all 20945
imp 20946 89
imp 20947 89
all 20948
imp 20949 89
= 362 19185
imp 20951 89
all 20952
imp 20953 89
+ 19190 142
= 17 20955
imp 20956 89
all 20957
imp 20958 89
imp 20959 89
imp 20954 20960
imp 20961 89
imp 20962 89
imp 19182 20963
imp 20964 89
imp 20965 89
imp 278 20966
imp 20967 89
imp 20968 89
all 20969
imp 20970 89
imp 20971 89
all 20972
imp 20973 89
+ 279 353
* 59 20975
= 20976 17
imp 20977 89
imp 429 20978
imp 20979 89
imp 20980 89
imp 20974 20981
imp 20982 89
imp 20983 89
imp 20950 20984
imp 20985 89
imp 20986 89
imp 20915 20987
imp 20988 89
imp 20989 89
all 20990
imp 20991 89
imp 20992 89
all 20993
imp 20994 89
imp 20995 89
all 20996
imp 20997 89
imp 20998 89
all 20999
imp 21000 89
imp 20913 21001
imp 21002 89
imp 20909 21003
imp 21004 89
imp 20902 21005
imp 20901 21006
imp 18302 21007
imp 20877 21008
imp 20850 21009
all 21010
+ 1062 325
= 21012 1526
= 400 1675
imp 21014 89
all 21015
imp 21016 89
+ 1680 127
= 17 21018
imp 21019 89
all 21020
imp 21021 89
imp 21022 89
imp 21017 21023
imp 21024 89
imp 21025 89
imp 1672 21026
imp 21027 89
imp 21028 89
imp 278 21029
imp 21030 89
imp 21031 89
all 21032
imp 21033 89
imp 21034 89
all 21035
imp 21036 89
+ 1673 1
= 21038 1526
imp 21039 89
all 21040
imp 21041 89
= 20577 0
imp 21042 21043
= 4566 1491
imp 21045 89
all 21046
imp 21047 89
+ 1139 127
= 21049 4812
= 184 5356
imp 21051 89
all 21052
imp 21053 89
imp 21054 318
all 21055
all 21056
s 5122
* 21058 5
s 21059
= 323 21060
imp 21061 89
all 21062
imp 21063 89
* 1 21060
+ 21065 260
= 17 21066
imp 21067 89
all 21068
imp 21069 89
imp 21070 89
imp 21064 21071
imp 21072 89
imp 21073 89
imp 21057 21074
imp 21075 89
imp 21076 89
imp 278 21077
imp 21078 89
imp 21079 89
all 21080
imp 21081 89
imp 21082 89
all 21083
imp 21084 89
= 362 20925
imp 21086 89
all 21087
imp 21088 89
+ 20930 142
= 17 21090
imp 21091 89
all 21092
imp 21093 89
imp 21094 89
imp 21089 21095
imp 21096 89
imp 21097 89
imp 20922 21098
imp 21099 89
imp 21100 89
imp 278 21101
imp 21102 89
imp 21103 89
all 21104
imp 21105 89
imp 21106 89
all 21107
imp 21108 89
+ 1054 279
* 59 21110
= 21111 17
imp 21112 89
imp 429 21113
imp 21114 89
imp 21115 89
imp 21109 21116
imp 21117 89
imp 21118 89
imp 21085 21119
imp 21120 89
imp 21121 89
imp 21050 21122
imp 21123 89
imp 21124 89
all 21125
imp 21126 89
imp 21127 89
all 21128
imp 21129 89
imp 21130 89
all 21131
imp 21132 89
imp 21133 89
all 21134
imp 21135 89
imp 21048 21136
imp 21137 89
imp 21044 21138
imp 21139 89
imp 20579 21140
imp 21037 21141
imp 18914 21142
imp 18372 21143
imp 21013 21144
all 21145
all 21146
+ 17991 1
= 21148 1491
imp 21149 89
all 21150
imp 21151 89
= 20609 0
imp 21152 21153
= 5102 1176
imp 21155 89
all 21156
imp 21157 89
+ 4812 127
= 21159 4889
= 184 5459
imp 21161 89
all 21162
imp 21163 89
imp 21164 318
all 21165
all 21166
s 5245
* 21168 5
s 21169
= 323 21170
imp 21171 89
all 21172
imp 21173 89
* 1 21170
+ 21175 260
= 17 21176
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
imp 21174 21181
imp 21182 89
imp 21183 89
imp 21167 21184
imp 21185 89
imp 21186 89
imp 278 21187
imp 21188 89
imp 21189 89
all 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
= 362 21060
imp 21196 89
all 21197
imp 21198 89
+ 21065 142
= 17 21200
imp 21201 89
all 21202
imp 21203 89
imp 21204 89
imp 21199 21205
imp 21206 89
imp 21207 89
imp 21057 21208
imp 21209 89
imp 21210 89
imp 278 21211
imp 21212 89
imp 21213 89
all 21214
imp 21215 89
imp 21216 89
all 21217
imp 21218 89
+ 1175 1054
* 59 21220
= 21221 17
imp 21222 89
imp 429 21223
imp 21224 89
imp 21225 89
imp 21219 21226
imp 21227 89
imp 21228 89
imp 21195 21229
imp 21230 89
imp 21231 89
imp 21160 21232
imp 21233 89
imp 21234 89
all 21235
imp 21236 89
imp 21237 89
all 21238
imp 21239 89
imp 21240 89
all 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
imp 21158 21246
imp 21247 89
imp 21154 21248
imp 21249 89
imp 20611 21250
imp 429 21251
imp 19038 21252
imp 18499 21253
imp 19072 21254
all 21255
all 21256
all 21257
+ 18345 1
= 21259 1176
imp 21260 89
all 21261
imp 21262 89
imp 21263 1121
= 5224 1139
imp 21265 89
all 21266
imp 21267 89
+ 4889 127
= 21269 5010
= 184 20288
imp 21271 89
all 21272
imp 21273 89
imp 21274 318
all 21275
all 21276
s 5356
* 21278 5
s 21279
= 323 21280
imp 21281 89
all 21282
imp 21283 89
* 1 21280
+ 21285 260
= 17 21286
imp 21287 89
all 21288
imp 21289 89
imp 21290 89
imp 21284 21291
imp 21292 89
imp 21293 89
imp 21277 21294
imp 21295 89
imp 21296 89
imp 278 21297
imp 21298 89
imp 21299 89
all 21300
imp 21301 89
imp 21302 89
all 21303
imp 21304 89
= 362 21170
imp 21306 89
all 21307
imp 21308 89
+ 21175 142
= 17 21310
imp 21311 89
all 21312
imp 21313 89
imp 21314 89
imp 21309 21315
imp 21316 89
imp 21317 89
imp 21167 21318
imp 21319 89
imp 21320 89
imp 278 21321
imp 21322 89
imp 21323 89
all 21324
imp 21325 89
imp 21326 89
all 21327
imp 21328 89
imp 21329 1209
imp 21330 89
imp 21331 89
imp 21305 21332
imp 21333 89
imp 21334 89
imp 21270 21335
imp 21336 89
imp 21337 89
all 21338
imp 21339 89
imp 21340 89
all 21341
imp 21342 89
imp 21343 89
all 21344
imp 21345 89
imp 21346 89
all 21347
imp 21348 89
imp 21268 21349
imp 21350 89
imp 21264 21351
imp 21352 89
imp 1115 21353
imp 429 21354
imp 20812 21355
imp 19210 21356
imp 20788 21357
all 21358
all 21359
all 21360
all 21361
= 1052 1139
+ 18472 1
= 21364 401
imp 21365 89
all 21366
imp 21367 89
imp 21368 1121
= 1123 4812
imp 21370 89
all 21371
imp 21372 89
= 1128 5122
s 5451
= 184 21375
imp 21376 89
all 21377
imp 21378 89
imp 21379 318
all 21380
all 21381
s 5459
* 21383 5
s 21384
= 323 21385
imp 21386 89
all 21387
imp 21388 89
* 1 21385
+ 21390 260
= 17 21391
imp 21392 89
all 21393
imp 21394 89
imp 21395 89
imp 21389 21396
imp 21397 89
imp 21398 89
imp 21382 21399
imp 21400 89
imp 21401 89
imp 278 21402
imp 21403 89
imp 21404 89
all 21405
imp 21406 89
imp 21407 89
all 21408
imp 21409 89
imp 21410 1212
imp 21411 89
imp 21412 89
imp 21374 21413
imp 21414 89
imp 21415 89
all 21416
imp 21417 89
imp 21418 89
all 21419
imp 21420 89
imp 21421 89
all 21422
imp 21423 89
imp 21424 89
all 21425
imp 21426 89
imp 21373 21427
imp 21428 89
imp 21369 21429
imp 21430 89
imp 1115 21431
imp 429 21432
imp 1113 21433
imp 20950 21434
imp 21363 21435
all 21436
all 21437
all 21438
all 21439
all 21440
spec 1244 364 3637
spec 21441 402 21442
spec 21362 259 21443
spec 21258 322 21444
spec 21147 17371 21445
spec 21011 403 21446
spec 20848 20640 21447
= 20721 1
+ 402 260
s 21450
+ 364 401
s 21452
= 21453 208
refl 21451
law 21455
subst 21454 21450 363 3637 21456
+ 51 10683
+ 51 21458
= 1 21453
= 21453 1
+ 21458 51
+ 401 363
+ 51 21463
+ 21464 51
= 21465 1
+ 10683 51
+ 51 21467
+ 21463 51
+ 51 21469
= 21470 482
= 21469 1
+ 51 401
+ 260 21473
+ 401 482
+ 51 1123
= 21475 21476
+ 363 8
+ 5 3862
= 21478 21479
all 21480
spec 34 260 3637
spec 21481 51 21482
spec 21477 401 21483
+ 401 51
+ 260 21485
+ 363 51
+ 401 21487
= 21488 1123
spec 10366 51 10367
refl 21486
law 21491
subst 21489 21485 21473 21490 21492
+ 21463 1
+ 401 3862
= 21494 21495
+ 363 5
+ 21497 1
= 21498 21478
all 21499
spec 23 260 3637
spec 21500 401 21501
spec 21496 51 21502
subst 21472 21486 21474 21493 21503
subst 21472 21474 21458 21484 21504
refl 21468
law 21506
subst 21471 21467 21458 21505 21507
+ 21464 1
+ 51 21494
= 21509 21510
+ 6671 1
+ 51 8
= 21512 21513
all 21514
spec 23 51 3637
spec 21515 10683 21516
spec 21511 51 21517
subst 21466 21468 21459 21508 21518
s 21458
= 1 21465
+ 21458 0
s 21522
+ 21464 0
s 21524
= 21525 208
add0 21458
law 21527
refl 21523
law 21529
subst 21526 21522 21458 21528 21530
addS 21458 0
law 21532
subst 21466 21523 21520 21531 21533
refl 21462
law 21535
subst 21521 21462 21520 21534 21536
= 21452 1
+ 21473 260
+ 51 363
+ 21540 401
= 21541 1
+ 51 10722
+ 51 20577
= 21544 482
spec 10366 260 10367
refl 21543
law 21547
subst 21545 10722 10683 21546 21548
+ 21540 1
+ 51 3862
= 21550 21551
spec 21515 401 21516
spec 21552 260 21553
subst 21542 21543 21458 21549 21554
= 21452 10235
= 364 1
= 1 21487
= 21487 1
s 6326
= 21560 208
add0 401
law 21562
refl 13812
law 21564
subst 21561 13811 401 21563 21565
addS 401 0
law 21567
subst 21559 13812 402 21566 21568
refl 21485
law 21570
subst 21558 21485 402 21569 21571
subst 21557 21485 21473 21490 21572
refl 21450
law 21574
subst 21556 402 21473 21573 21575
subst 21538 21539 21458 21555 21576
subst 21454 21450 21458 21577 21456
subst 21461 21520 21462 21537 21578
subst 21461 21462 21459 21519 21579
subst 21460 21451 21459 21580 21456
+ 51 260
+ 21473 21582
+ 21540 21473
= 21584 1
+ 401 21582
+ 51 21586
+ 363 21473
+ 51 21588
= 21589 482
= 21588 1
+ 363 482
= 21592 21551
spec 10421 51 10422
spec 21593 260 21594
subst 21591 21543 21458 21549 21595
refl 21587
law 21597
subst 21590 21586 21458 21596 21598
spec 21552 21582 21553
subst 21585 21587 21459 21599 21600
+ 21473 322
+ 21540 402
= 21603 21550
= 402 1
spec 10236 51 10237
= 1 21485
= 21485 1
= 13812 208
add0 260
law 21610
refl 6335
law 21612
subst 21609 6334 260 21611 21613
addS 260 0
law 21615
subst 21608 6335 322 21614 21616
refl 6824
law 21618
subst 21607 6824 322 21617 21619
subst 21605 6824 21582 21606 21620
refl 21602
law 21622
subst 21604 322 21582 21621 21623
+ 1 402
= 20721 21625
refl 20719
law 21627
subst 21626 402 21473 21573 21628
subst 21449 21602 21583 21624 21629
subst 21449 21583 21459 21601 21630
subst 21449 21459 21451 21581 21631
subst 21449 21451 364 21457 21632
mp 20720 21448 21633
* 1491 127
s 21635
+ 21636 1
= 21637 1675
imp 21638 89
all 21639
imp 21640 89
+ 1680 21635
= 17 21642
imp 21643 89
all 21644
imp 21645 89
imp 21646 89
imp 21641 21647
imp 21648 89
imp 21649 89
imp 1672 21650
imp 21651 89
imp 21652 89
imp 278 21653
imp 21654 89
imp 21655 89
all 21656
imp 21657 89
imp 21658 89
all 21659
imp 21660 89
imp 4605 21661
spec 1046 363 3637
spec 21662 17 21663
mp 1811 21664 3637
mp 20718 21634 21665
* 1526 127
s 21667
+ 21668 1
= 21669 1604
imp 21670 89
all 21671
imp 21672 89
+ 1609 21667
= 17 21674
imp 21675 89
all 21676
imp 21677 89
imp 21678 89
imp 21673 21679
imp 21680 89
imp 21681 89
imp 1601 21682
imp 21683 89
imp 21684 89
imp 278 21685
imp 21686 89
imp 21687 89
all 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
imp 19938 21693
spec 1046 401 3637
spec 21694 5 21695
mp 1835 21696 3637
mp 20693 21666 21697
* 1062 127
s 21699
+ 21700 1
= 21701 1938
imp 21702 89
all 21703
imp 21704 89
+ 1943 21699
= 17 21706
imp 21707 89
all 21708
imp 21709 89
imp 21710 89
imp 21705 21711
imp 21712 89
imp 21713 89
imp 1935 21714
imp 21715 89
imp 21716 89
imp 278 21717
imp 21718 89
imp 21719 89
all 21720
imp 21721 89
imp 21722 89
all 21723
imp 21724 89
imp 5216 21725
spec 1046 260 3637
spec 21726 1 21727
mp 4298 21728 3637
mp 20668 21698 21729
* 17371 403
* 21731 1701
= 21732 1
* 5 20640
* 21734 142
* 402 21735
* 403 1
* 21737 127
* 322 21738
+ 21736 21739
* 17 403
* 21741 260
* 364 21742
* 17371 5
* 21744 142
* 402 21745
+ 21743 21746
= 21747 1
+ 17362 7220
* 364 127
+ 21750 14957
* 208 127
= 21751 21752
= 1 21452
subst 21754 21450 363 3637 21575
refl 363
law 21756
subst 4151 363 21450 21755 21757
= 21751 1
+ 3305 9756
+ 17 21760
+ 17 21761
* 21451 17
* 21453 127
= 1 21764
= 21764 1
* 21459 17
+ 51 21464
* 21768 127
= 21769 1
* 21458 17
+ 11712 21771
* 21464 127
+ 15084 21773
= 21774 1
+ 17 21771
+ 127 21773
= 21777 128
= 21773 1
* 10683 17
+ 11712 21780
* 21463 127
+ 15084 21782
= 21783 1
+ 17 21780
+ 127 21782
= 21786 128
= 21782 1
+ 7691 5555
+ 10795 9745
= 21790 1
+ 3305 5555
+ 7538 9745
+ 7538 1
= 21793 21794
refl 21792
law 21796
subst 21795 5555 9756 9776 21797
+ 1 9745
= 21790 21799
refl 21789
law 21801
subst 21800 7691 3305 19985 21802
subst 21791 21792 21760 21798 21803
* 21463 1
+ 2836 3907
= 21805 21806
* 21497 1
+ 3907 59
= 21808 21809
all 21810
spec 80 260 3637
spec 21811 401 21812
spec 21807 17 21813
subst 21788 21789 21760 21804 21814
refl 21785
law 21816
subst 21787 21780 21760 21815 21817
+ 1 21782
= 21783 21819
refl 21781
law 21821
subst 21820 11712 17 11720 21822
subst 21784 21785 21761 21818 21823
* 21464 1
+ 55 21805
= 21825 21826
spec 6803 10683 6804
spec 21827 17 21828
subst 21779 21781 21761 21824 21829
refl 21776
law 21831
subst 21778 21771 21761 21830 21832
+ 1 21773
= 21774 21834
refl 21772
law 21836
subst 21835 11712 17 11720 21837
subst 21775 21776 21762 21833 21838
* 21768 1
+ 55 21825
= 21840 21841
spec 6803 21458 6804
spec 21842 17 21843
subst 21770 21772 21762 21839 21844
= 21764 2465
refl 21763
law 21847
subst 21846 21451 21459 21580 21848
subst 21766 21767 21762 21845 21849
subst 21765 21763 21762 21850 21848
+ 17 9756
+ 17 3305
+ 21852 21853
+ 127 9818
+ 127 7538
+ 21855 21856
= 21857 1
+ 9756 21853
+ 17 21859
+ 9818 21856
+ 127 21861
= 21862 128
= 21861 1
+ 9756 3305
+ 17 21865
+ 9818 7538
+ 127 21867
= 21868 128
+ 9818 1
+ 1 9818
= 21870 21871
spec 15 9756 3637
spec 21872 3305 21873
refl 21866
law 21875
subst 21869 21865 21760 21874 21876
+ 9818 128
+ 127 21870
= 21878 21879
+ 10341 8
+ 5 10348
= 21881 21882
all 21883
spec 34 9756 3637
spec 21884 17 21885
spec 21880 3305 21886
subst 21864 21866 21761 21877 21887
refl 21860
law 21889
subst 21863 21859 21761 21888 21890
+ 21855 1
= 21892 21879
spec 6839 9756 6840
spec 21893 21853 21894
subst 21858 21860 21762 21891 21895
+ 21852 7220
+ 21855 14957
= 21898 21892
= 14957 1
* 21582 17
* 21473 127
= 21902 1
+ 11712 7691
+ 15084 10795
= 21905 1
+ 17 7691
+ 127 10795
= 21908 128
refl 21907
law 21910
subst 21909 7691 3305 19985 21911
+ 1 10795
= 21905 21913
refl 21904
law 21915
subst 21914 11712 17 11720 21916
subst 21906 21907 21853 21912 21917
* 21473 1
+ 55 2836
= 21919 21920
spec 6803 260 6804
spec 21921 17 21922
subst 21903 21904 21853 21918 21923
= 14957 2465
refl 7220
law 21926
subst 21925 322 21582 21621 21927
subst 21900 21901 21853 21924 21928
refl 21897
law 21930
subst 21899 7220 21853 21929 21931
+ 1 14957
= 21751 21933
= 21750 1
* 21473 17
* 21540 127
= 21937 1
+ 11712 5555
+ 15084 9745
= 21940 1
+ 17 5555
+ 127 9745
= 21943 128
refl 21942
law 21945
subst 21944 5555 9756 9776 21946
= 21940 21799
refl 21939
law 21949
subst 21948 11712 17 11720 21950
subst 21941 21942 21852 21947 21951
* 21540 1
+ 55 3907
= 21953 21954
spec 6803 401 6804
spec 21955 17 21956
subst 21938 21939 21852 21952 21957
= 21750 2465
refl 17362
law 21960
subst 21959 402 21473 21573 21961
subst 21935 21936 21852 21958 21962
refl 21749
law 21964
subst 21934 17362 21852 21963 21965
subst 21759 21897 21854 21932 21966
subst 21759 21854 21762 21896 21967
subst 21759 21762 21763 21851 21968
subst 21753 21450 363 21758 21969
* 364 1
+ 21971 21746
= 21972 21751
= 1 21742
+ 401 322
= 21975 363
imp 4797 1121
imp 4839 19812
imp 21978 89
imp 21979 89
imp 4804 21980
imp 21981 89
imp 21982 89
all 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
imp 21988 89
all 21989
imp 21990 89
imp 21991 89
all 21992
imp 21993 89
imp 4802 21994
imp 21995 89
imp 21977 21996
imp 21997 89
+ 363 402
= 21999 324
* 70 260
= 22001 127
imp 20773 22002
imp 1811 22003
imp 4681 22004
imp 22000 22005
imp 20046 22006
+ 324 364
= 22008 353
= 3700 142
imp 20901 22010
imp 3826 22011
imp 4705 22012
imp 22009 22013
imp 20071 22014
all 22015
+ 353 325
= 22017 279
imp 21037 18750
imp 1203 22019
imp 1166 22020
imp 22018 22021
imp 20103 22022
all 22023
all 22024
imp 429 1205
imp 4732 22026
imp 4839 22027
imp 4804 22028
imp 20159 22029
all 22030
all 22031
all 22032
spec 5439 142 5518
spec 22033 322 22034
spec 22025 17 22035
spec 22016 5 22036
spec 22007 20640 22037
mp 21998 22038 3637
= 21999 1
subst 21754 21450 21458 21577 21575
= 21999 3862
refl 21975
law 22043
subst 22042 322 21582 21621 22044
subst 22040 21586 21458 21596 22045
subst 22040 21458 21450 22041 22046
subst 22040 21450 363 3637 22047
mp 21976 22039 22048
mp 1811 22049 3637
mp 1835 22050 3637
mp 20668 22051 21729
refl 21735
law 22053
subst 21974 21735 17 22052 22054
* 402 1
+ 21750 22056
= 22057 21751
= 1 21745
= 21450 363
imp 19007 2333
imp 19038 18754
imp 22062 89
imp 22063 89
imp 4839 22064
imp 22065 89
imp 22066 89
imp 19014 22067
imp 22068 89
imp 22069 89
all 22070
imp 22071 89
imp 22072 89
all 22073
imp 22074 89
imp 22075 89
all 22076
imp 22077 89
imp 22078 89
all 22079
imp 22080 89
imp 19012 22081
imp 22082 89
imp 22061 22083
imp 22084 89
= 4551 325
imp 22086 89
all 22087
imp 22088 89
imp 22089 1121
= 20787 1175
imp 20812 1209
imp 22092 89
imp 22093 89
imp 4916 22094
imp 22095 89
imp 22096 89
imp 22091 22097
imp 22098 89
imp 22099 89
all 22100
imp 22101 89
imp 22102 89
all 22103
imp 22104 89
imp 22105 89
all 22106
imp 22107 89
imp 22108 89
all 22109
imp 22110 89
imp 4550 22111
imp 22112 89
imp 22090 22113
imp 22114 89
= 21452 324
* 20774 142
= 22117 127
imp 5216 22118
imp 20718 22119
imp 4681 22120
imp 22116 22121
imp 22115 22122
= 4566 1062
imp 22124 89
all 22125
imp 22126 89
imp 22127 4321
= 20914 1138
imp 20974 4845
imp 22130 89
imp 22131 89
imp 5037 22132
imp 22133 89
imp 22134 89
imp 22129 22135
imp 22136 89
imp 22137 89
all 22138
imp 22139 89
imp 22140 89
all 22141
imp 22142 89
imp 22143 89
all 22144
imp 22145 89
imp 22146 89
all 22147
imp 22148 89
imp 4555 22149
imp 22150 89
imp 22128 22151
imp 22152 89
+ 325 363
= 22154 353
= 1554 142
imp 19938 22156
imp 18302 22157
imp 4705 22158
imp 22155 22159
imp 22153 22160
all 22161
= 5102 1526
imp 22163 89
all 22164
imp 22165 89
imp 22166 4323
= 4566 1054
imp 22168 89
all 22169
imp 22170 89
= 21049 1167
imp 21109 4946
imp 22173 89
imp 22174 89
imp 5149 22175
imp 22176 89
imp 22177 89
imp 22172 22178
imp 22179 89
imp 22180 89
all 22181
imp 22182 89
imp 22183 89
all 22184
imp 22185 89
imp 22186 89
all 22187
imp 22188 89
imp 22189 89
all 22190
imp 22191 89
imp 22171 22192
imp 22193 89
imp 22167 22194
imp 22195 89
+ 1062 324
= 22197 279
imp 4605 3701
imp 18914 22199
imp 1166 22200
imp 22198 22201
imp 22196 22202
all 22203
all 22204
= 5224 1491
imp 22206 89
all 22207
imp 22208 89
imp 22209 4423
= 5102 1175
imp 22211 89
all 22212
imp 22213 89
= 21159 1130
imp 21219 5067
imp 22216 89
imp 22217 89
imp 5272 22218
imp 22219 89
imp 22220 89
imp 22215 22221
imp 22222 89
imp 22223 89
all 22224
imp 22225 89
imp 22226 89
all 22227
imp 22228 89
imp 22229 89
all 22230
imp 22231 89
imp 22232 89
all 22233
imp 22234 89
imp 22214 22235
imp 22236 89
imp 22210 22237
imp 22238 89
imp 429 18750
imp 19038 22240
imp 4839 22241
imp 19014 22242
imp 22239 22243
all 22244
all 22245
all 22246
= 5335 1176
imp 22248 89
all 22249
imp 22250 89
imp 22251 1121
= 5224 1138
imp 22253 89
all 22254
imp 22255 89
= 21269 4425
imp 5383 21332
imp 22258 89
imp 22259 89
imp 22257 22260
imp 22261 89
imp 22262 89
all 22263
imp 22264 89
imp 22265 89
all 22266
imp 22267 89
imp 22268 89
all 22269
imp 22270 89
imp 22271 89
all 22272
imp 22273 89
imp 22256 22274
imp 22275 89
imp 22252 22276
imp 22277 89
imp 20812 1458
imp 4916 22279
imp 22091 22280
imp 22278 22281
all 22282
all 22283
all 22284
all 22285
spec 5516 402 5517
spec 22286 127 22287
spec 22247 260 22288
spec 22205 17 22289
spec 22162 403 22290
spec 22123 1 22291
mp 22085 22292 3637
mp 22060 22293 3637
mp 1811 22294 3637
mp 20693 22295 21697
mp 4298 22296 3637
refl 21738
law 22298
subst 22059 21738 17 22297 22299
subst 22058 17 21738 22300 21965
subst 21973 17 21735 22055 22301
subst 21748 21749 17371 21970 22302
* 1 6756
* 5 2211
* 1 22305
* 127 7686
* 5 22307
* 1 22308
* 5 7538
* 1 22310
* 1 7584
* 5 7626
* 1 22313
* 142 7686
* 5 22315
* 1 22316
* 5 7552
* 1 22318
+ 22317 22319
+ 22314 22320
+ 22312 22321
+ 22311 22322
+ 22309 22323
+ 22306 22324
+ 22304 22325
= 1 21747
+ 22309 22311
+ 22306 22328
+ 22304 22329
+ 22322 22330
* 17 7686
* 5 22332
* 401 363
* 260 22334
* 17 22335
* 5 22336
* 17 7649
* 5 22338
+ 22337 22339
+ 22333 22340
+ 19975 22341
* 5 3310
* 17 7552
* 5 22344
* 142 22334
* 17 22346
* 5 22347
* 17 7547
* 5 22349
+ 22348 22350
+ 22345 22351
+ 22343 22352
+ 22342 22353
= 22354 1
+ 22311 22321
+ 22309 22356
+ 22306 22357
+ 22304 22358
+ 22312 22359
+ 22350 22341
+ 22348 22361
+ 22345 22362
+ 22343 22363
+ 19975 22364
= 22365 1
+ 22312 22358
+ 22304 22367
+ 19975 22363
+ 22343 22369
+ 22343 1
= 22370 22371
= 22369 1
+ 22312 22357
+ 22306 22374
+ 19975 22362
+ 22345 22376
+ 22345 1
= 22377 22378
= 22376 1
+ 22312 22356
+ 22309 22381
+ 19975 22361
+ 22348 22383
+ 22348 1
= 22384 22385
+ 22350 1
+ 19975 22387
+ 19975 1
+ 22350 22389
= 22388 22390
* 17 7538
+ 22392 8
+ 22392 1
+ 5 22394
= 22393 22395
all 22396
spec 34 22312 3637
spec 22397 22311 22398
spec 22391 22321 22399
refl 22382
law 22401
subst 22386 22381 22323 22400 22402
+ 19975 22385
+ 22348 22389
= 22404 22405
spec 22397 22309 22398
spec 22406 22356 22407
subst 22380 22382 22324 22403 22408
refl 22375
law 22410
subst 22379 22374 22324 22409 22411
+ 19975 22378
+ 22345 22389
= 22413 22414
spec 22397 22306 22398
spec 22415 22357 22416
subst 22373 22375 22325 22412 22417
refl 22368
law 22419
subst 22372 22367 22325 22418 22420
+ 19975 22371
+ 22343 22389
= 22422 22423
spec 22397 22304 22398
spec 22424 22358 22425
subst 22366 22368 22326 22421 22426
+ 22321 22330
+ 22312 22428
+ 22341 22353
+ 19975 22430
= 22431 22389
= 22430 1
+ 22311 22320
+ 22309 22434
+ 22306 22435
+ 22304 22436
+ 22314 22437
+ 22350 22340
+ 22348 22439
+ 22345 22440
+ 22343 22441
+ 22333 22442
= 22443 1
+ 22314 22436
+ 22304 22445
+ 22333 22441
+ 22343 22447
= 22448 22371
= 22447 1
+ 22314 22435
+ 22306 22451
+ 22333 22440
+ 22345 22453
= 22454 22378
= 22453 1
+ 22314 22434
+ 22309 22457
+ 22333 22439
+ 22348 22459
= 22460 22385
+ 22333 22387
+ 22333 1
+ 22350 22463
= 22462 22464
* 127 22334
* 17 22466
+ 22467 8
+ 22467 1
+ 5 22469
= 22468 22470
all 22471
spec 34 22314 3637
spec 22472 22311 22473
spec 22465 22320 22474
refl 22458
law 22476
subst 22461 22457 22356 22475 22477
+ 22333 22385
+ 22348 22463
= 22479 22480
spec 22472 22309 22473
spec 22481 22434 22482
subst 22456 22458 22357 22478 22483
refl 22452
law 22485
subst 22455 22451 22357 22484 22486
+ 22333 22378
+ 22345 22463
= 22488 22489
spec 22472 22306 22473
spec 22490 22435 22491
subst 22450 22452 22358 22487 22492
refl 22446
law 22494
subst 22449 22445 22358 22493 22495
+ 22333 22371
+ 22343 22463
= 22497 22498
spec 22472 22304 22473
spec 22499 22436 22500
subst 22444 22446 22359 22496 22501
+ 22320 22330
+ 22314 22503
+ 22340 22353
+ 22333 22505
= 22506 22463
= 22505 1
+ 22311 22319
+ 22309 22509
+ 22306 22510
+ 22304 22511
+ 22317 22512
+ 22350 22339
+ 22348 22514
+ 22345 22515
+ 22343 22516
+ 22337 22517
= 22518 1
+ 22317 22511
+ 22304 22520
+ 22337 22516
+ 22343 22522
= 22523 22371
= 22522 1
+ 22317 22510
+ 22306 22526
+ 22337 22515
+ 22345 22528
= 22529 22378
= 22528 1
+ 22317 22509
+ 22309 22532
+ 22337 22514
+ 22348 22534
= 22535 22385
+ 22337 22387
+ 22337 1
+ 22350 22538
= 22537 22539
* 363 324
* 401 22541
* 127 22542
* 17 22543
+ 22544 8
+ 22544 1
+ 5 22546
= 22545 22547
all 22548
spec 34 22317 3637
spec 22549 22311 22550
spec 22540 22319 22551
refl 22533
law 22553
subst 22536 22532 22434 22552 22554
+ 22337 22385
+ 22348 22538
= 22556 22557
spec 22549 22309 22550
spec 22558 22509 22559
subst 22531 22533 22435 22555 22560
refl 22527
law 22562
subst 22530 22526 22435 22561 22563
+ 22337 22378
+ 22345 22538
= 22565 22566
spec 22549 22306 22550
spec 22567 22510 22568
subst 22525 22527 22436 22564 22569
refl 22521
law 22571
subst 22524 22520 22436 22570 22572
+ 22337 22371
+ 22343 22538
= 22574 22575
spec 22549 22304 22550
spec 22576 22511 22577
subst 22519 22521 22437 22573 22578
+ 22319 22330
+ 22317 22580
+ 22339 22353
+ 22337 22582
= 22583 22538
= 22582 1
+ 22319 22329
+ 22304 22586
+ 22339 22352
+ 22343 22588
= 22589 22371
= 22588 1
+ 22319 22328
+ 22306 22592
+ 22339 22351
+ 22345 22594
= 22595 22378
= 22594 1
+ 22319 22311
+ 22309 22598
+ 22339 22350
+ 22348 22600
= 22601 22385
+ 22339 1
+ 1 22339
= 22603 22604
spec 15 22319 3637
spec 22605 22311 22606
refl 22599
law 22608
subst 22602 22598 22509 22607 22609
+ 22339 22385
+ 22348 22603
= 22611 22612
* 127 16320
* 17 22614
+ 22615 8
+ 22615 1
+ 5 22617
= 22616 22618
all 22619
spec 34 22319 3637
spec 22620 22309 22621
spec 22613 22311 22622
subst 22597 22599 22510 22610 22623
refl 22593
law 22625
subst 22596 22592 22510 22624 22626
+ 22339 22378
+ 22345 22603
= 22628 22629
spec 22620 22306 22621
spec 22630 22328 22631
subst 22591 22593 22511 22627 22632
refl 22587
law 22634
subst 22590 22586 22511 22633 22635
+ 22339 22371
+ 22343 22603
= 22637 22638
spec 22620 22304 22621
spec 22639 22329 22640
subst 22585 22587 22512 22636 22641
refl 22581
law 22643
subst 22584 22580 22512 22642 22644
+ 22340 1
+ 22337 22603
= 22646 22647
+ 22544 5
+ 22649 1
= 22650 22545
all 22651
spec 23 22317 3637
spec 22652 22319 22653
spec 22648 22330 22654
subst 22508 22581 22513 22645 22655
subst 22508 22513 22437 22579 22656
refl 22504
law 22658
subst 22507 22503 22437 22657 22659
+ 22341 1
+ 22333 22646
= 22661 22662
+ 22467 5
+ 22664 1
= 22665 22468
all 22666
spec 23 22314 3637
spec 22667 22320 22668
spec 22663 22330 22669
subst 22433 22504 22438 22660 22670
subst 22433 22438 22359 22502 22671
refl 22429
law 22673
subst 22432 22428 22359 22672 22674
+ 22342 1
+ 19975 22661
= 22676 22677
+ 22392 5
+ 22679 1
= 22680 22393
all 22681
spec 23 22312 3637
spec 22682 22321 22683
spec 22678 22330 22684
subst 22355 22429 22360 22675 22685
subst 22355 22360 22326 22427 22686
+ 22322 21739
+ 22342 21746
= 22689 22676
= 21746 1
+ 22304 22311
* 21582 22692
+ 22343 22350
* 21473 22694
= 22695 1
+ 22306 22309
+ 22692 22697
+ 22345 22348
+ 22694 22699
= 22700 1
+ 22311 22697
+ 22304 22702
+ 22350 22699
+ 22343 22704
= 22705 22371
= 22704 1
+ 22311 22309
+ 22306 22708
+ 22350 22348
+ 22345 22710
= 22711 22378
+ 1 22350
= 22387 22713
spec 15 22311 3637
spec 22714 22309 22715
refl 22709
law 22717
subst 22712 22708 22328 22716 22718
+ 22350 22378
+ 22345 22387
= 22720 22721
* 127 7568
* 17 22723
+ 22724 8
+ 22724 1
+ 5 22726
= 22725 22727
all 22728
spec 34 22311 3637
spec 22729 22306 22730
spec 22722 22309 22731
subst 22707 22709 22329 22719 22732
refl 22703
law 22734
subst 22706 22702 22329 22733 22735
+ 22694 1
+ 22343 22387
= 22737 22738
* 17 2211
+ 22740 5
+ 22741 1
+ 22740 8
= 22742 22743
all 22744
spec 23 22304 3637
spec 22745 22311 22746
spec 22739 22697 22747
subst 22701 22703 22330 22736 22748
* 51 22692
* 260 22692
+ 22750 22751
* 51 22694
* 401 22694
+ 22753 22754
= 22755 1
+ 22692 22751
+ 22694 22754
= 22758 22737
= 22754 1
* 260 22304
* 260 22311
+ 22761 22762
* 401 22343
* 401 22350
+ 22764 22765
= 22766 1
+ 22306 22762
+ 22345 22765
= 22769 22378
= 22765 1
* 260 22310
* 1 22772
* 401 22349
* 5 22774
= 22775 59
= 22774 1
* 260 7538
* 5 22778
* 401 7547
* 17 22780
= 22781 70
= 22780 1
* 2211 401
* 7552 1
* 142 2836
= 22785 22786
spec 7867 260 7868
spec 22787 401 22788
* 2516 401
* 13937 363
= 22791 9773
spec 5558 127 5559
refl 22790
law 22794
subst 22792 2516 2211 22793 22795
= 1 22791
* 13937 1
* 401 2291
= 22798 22799
spec 5587 127 5588
spec 22800 401 22801
subst 22797 22790 22778 22802 22795
subst 22783 22790 22784 22796 22803
subst 22783 22784 22307 22789 22804
refl 22779
law 22806
subst 22782 22778 22307 22805 22807
* 2134 7538
spec 19990 7538 19991
* 3061 7538
* 5555 7547
* 1 7547
= 22812 22813
refl 22811
law 22815
subst 22814 3061 2134 5560 22816
= 1 22812
spec 20000 7538 20001
subst 22818 22811 22772 22819 22816
subst 22777 22811 22809 22817 22820
subst 22777 22809 22779 22810 22821
subst 22777 22779 22308 22808 22822
refl 22773
law 22824
subst 22776 22772 22308 22823 22825
* 5564 22310
spec 5568 22310 5569
* 2636 22310
* 5572 22349
* 1 22349
= 22830 22831
refl 22829
law 22833
subst 22832 2636 5564 5575 22834
= 1 22830
spec 5582 22310 5589
subst 22836 22829 22762 22837 22834
subst 22771 22829 22827 22835 22838
subst 22771 22827 22773 22828 22839
subst 22771 22773 22309 22826 22840
refl 22768
law 22842
subst 22770 22762 22309 22841 22843
+ 1 22765
= 22766 22845
= 22764 1
* 260 6756
* 1 22848
* 401 3310
* 5 22850
= 22851 59
= 22850 1
* 5 2516
* 17 13937
= 22855 70
refl 22854
law 22857
subst 22856 2516 2211 22793 22858
* 2134 127
spec 19990 127 19991
* 3061 127
* 5555 142
= 22863 6731
refl 22862
law 22865
subst 22864 3061 2134 5560 22866
= 1 22863
spec 20000 127 20001
subst 22868 22862 22848 22869 22866
subst 22853 22862 22860 22867 22870
subst 22853 22860 22854 22861 22871
subst 22853 22854 22305 22859 22872
refl 22849
law 22874
subst 22852 22848 22305 22873 22875
* 5564 6756
spec 5568 6756 5569
* 2636 6756
* 5572 3310
* 1 3310
= 22880 22881
refl 22879
law 22883
subst 22882 2636 5564 5575 22884
= 1 22880
spec 5582 6756 5589
subst 22886 22879 22761 22887 22884
subst 22847 22879 22877 22885 22888
subst 22847 22877 22849 22878 22889
subst 22847 22849 22306 22876 22890
refl 22763
law 22892
subst 22846 22761 22306 22891 22893
subst 22767 22768 22697 22844 22894
* 401 22371
+ 22764 2836
= 22896 22897
spec 10921 22304 10922
spec 22898 22311 22899
subst 22760 22763 22697 22895 22900
refl 22757
law 22902
subst 22759 22751 22697 22901 22903
+ 1 22754
= 22755 22905
= 22753 1
* 51 22304
* 51 22311
+ 22908 22909
* 51 22343
* 51 22350
+ 22911 22912
= 22913 1
+ 22304 22909
+ 22343 22912
= 22916 22371
spec 56 22311 3637
refl 22915
law 22919
subst 22917 22909 22311 22918 22920
+ 1 22912
= 22913 22922
spec 56 22304 3637
refl 22910
law 22925
subst 22923 22908 22304 22924 22926
subst 22914 22915 22692 22921 22927
* 51 22371
+ 22911 55
= 22929 22930
* 51 8
+ 264 55
= 22932 22933
all 22934
spec 74 51 3637
spec 22935 22304 22936
spec 22931 22311 22937
subst 22907 22910 22692 22928 22938
refl 22752
law 22940
subst 22906 22750 22692 22939 22941
subst 22756 22757 22698 22904 22942
spec 21921 22692 21922
subst 22696 22752 22698 22943 22944
subst 22696 22698 22330 22749 22945
* 21582 21738
* 21473 21745
= 22948 21919
= 21745 1
+ 64 15963
* 22951 127
* 5 9887
+ 5534 22953
* 22954 142
= 22955 1
* 64 127
* 15963 127
+ 22957 22958
* 5534 142
* 22953 142
+ 22960 22961
= 22962 1
+ 22304 22958
+ 22343 22961
= 22965 22371
= 22961 1
* 2421 127
* 1 22968
* 9887 142
* 5 22970
= 22971 59
= 22970 1
* 5 10795
* 17 13405
= 22975 70
spec 9774 127 9775
refl 22974
law 22978
subst 22976 10795 7538 22977 22979
spec 9939 127 9940
subst 22973 22974 22310 22980 22981
refl 22969
law 22983
subst 22972 22968 22310 22982 22984
* 22953 1
* 5 9937
= 22986 22987
spec 85 2421 5538
spec 22988 127 22989
subst 22967 22969 22311 22985 22990
refl 22964
law 22992
subst 22966 22958 22311 22991 22993
+ 1 22961
= 22962 22995
spec 5537 127 5539
refl 22959
law 22998
subst 22996 22957 22304 22997 22999
subst 22963 22964 22692 22994 23000
* 22954 1
+ 5535 22986
= 23002 23003
+ 3315 5
* 23005 1
+ 7878 59
= 23006 23007
all 23008
spec 80 64 3637
spec 23009 15963 23010
spec 23004 127 23011
subst 22956 22959 22692 23001 23012
= 21745 6731
= 21744 1
+ 5 2421
* 23016 1
+ 17 9887
* 23018 5
= 23019 1
+ 59 5566
* 9887 5
+ 69 23022
= 23023 1
+ 64 5566
+ 5534 23022
+ 5534 1
= 23026 23027
= 23022 1
* 5 5541
* 17 2178
= 23031 1
* 64 401
spec 5537 401 5539
* 69 363
= 23035 9773
refl 3700
law 23037
subst 23036 59 64 5545 23038
= 1 23035
spec 9892 1 9893
spec 84 401 23041
subst 23040 3700 23030 23042 23038
subst 23032 3700 23033 23039 23043
subst 23032 23033 15963 23034 23044
* 17 5583
= 23046 70
refl 5567
law 23048
subst 23047 2836 5541 9789 23049
spec 9939 1 9940
subst 23029 5567 23030 23050 23051
subst 23029 23030 15963 23045 23052
refl 23025
law 23054
subst 23028 5566 15963 23053 23055
+ 1 23022
= 23023 23057
refl 23021
law 23059
subst 23058 59 64 5545 23060
subst 23024 23025 22951 23056 23061
* 23018 1
+ 70 9937
= 23063 23064
* 150 1
+ 504 59
= 23066 23067
all 23068
spec 80 5 3637
spec 23069 2421 23070
spec 23065 1 23071
subst 23020 23021 22951 23062 23072
= 21744 64
= 17371 1
* 21473 5
* 21540 17
= 23077 1
+ 264 5572
+ 11712 9909
= 23080 1
+ 5 5572
+ 17 9909
= 23083 25
refl 23082
law 23085
subst 23084 5572 2421 9912 23086
= 23080 10894
refl 23079
law 23089
subst 23088 264 5 17307 23090
subst 23081 23082 23016 23087 23091
spec 21955 5 21956
subst 23078 23079 23016 23092 23093
= 17371 2710
refl 403
law 23096
subst 23095 402 21473 21573 23097
subst 23075 23076 23016 23094 23098
refl 21737
law 23100
subst 23074 403 23016 23099 23101
subst 23015 23017 22951 23073 23102
subst 23014 21737 22951 23103 22299
subst 22950 22952 22692 23013 23104
refl 22947
law 23106
subst 22949 21738 22692 23105 23107
* 1 21745
= 21746 23109
refl 21739
law 23111
subst 23110 322 21582 21621 23112
subst 22691 22947 22693 23108 23113
subst 22691 22693 22330 22946 23114
refl 22688
law 23116
subst 22690 21739 22330 23115 23117
+ 1 21746
= 21747 23119
= 21743 1
+ 22312 22314
* 21473 23122
+ 19975 22333
* 21540 23124
= 23125 1
+ 23122 22320
+ 23124 1
+ 19975 22463
= 23128 23129
spec 22682 22314 22683
spec 23130 22320 23131
* 51 23122
* 401 23122
+ 23133 23134
* 51 23124
* 363 23124
+ 23136 23137
= 23138 1
+ 23122 23134
+ 23124 23137
= 23141 23128
= 23137 1
+ 22319 22317
spec 22605 22317 22606
* 401 22312
* 401 22314
+ 23146 23147
* 363 19975
* 363 22333
+ 23149 23150
= 23151 1
+ 22319 23147
+ 22339 23150
= 23154 22603
= 23150 1
* 401 22313
* 1 23157
* 363 22332
* 5 23159
= 23160 59
= 23159 1
* 401 7626
* 5 23163
* 363 7686
* 17 23165
= 23166 70
= 23165 1
* 142 8748
* 260 8774
= 23170 2636
spec 9774 260 9775
refl 23169
law 23173
subst 23171 8748 7686 23172 23174
* 7552 260
* 7649 1
* 260 3907
= 23177 23178
spec 15202 401 15203
spec 23179 260 23180
* 13937 260
* 17261 401
= 23183 5541
spec 9774 142 9775
refl 23182
law 23186
subst 23184 13937 7552 23185 23187
= 1 23183
* 17261 1
* 363 2636
= 23190 23191
spec 9797 142 9798
spec 23192 260 23193
subst 23189 23182 23163 23194 23187
subst 23168 23182 23176 23188 23195
subst 23168 23176 23169 23181 23196
subst 23168 23169 22315 23175 23197
refl 23164
law 23199
subst 23167 23163 22315 23198 23200
* 2421 7626
spec 9939 7626 9940
* 5572 7626
* 9909 7686
* 1 7686
= 23205 23206
refl 23204
law 23208
subst 23207 5572 2421 9912 23209
= 1 23205
spec 9950 7626 9951
subst 23211 23204 23157 23212 23209
subst 23162 23204 23202 23210 23213
subst 23162 23202 23164 23203 23214
subst 23162 23164 22316 23201 23215
refl 23158
law 23217
subst 23161 23157 22316 23216 23218
* 5541 22313
spec 9783 22313 9784
* 2836 22313
* 5583 22332
* 1 22332
= 23223 23224
refl 23222
law 23226
subst 23225 2836 5541 9789 23227
= 1 23223
spec 5586 22313 9799
subst 23229 23222 23147 23230 23227
subst 23156 23222 23220 23228 23231
subst 23156 23220 23158 23221 23232
subst 23156 23158 22317 23219 23233
refl 23153
law 23235
subst 23155 23147 22317 23234 23236
+ 1 23150
= 23151 23238
= 23149 1
* 401 7584
* 1 23241
* 363 3305
* 5 23243
= 23244 59
= 23243 1
* 5 13937
* 17 17261
= 23248 70
refl 23247
law 23250
subst 23249 13937 7552 23185 23251
* 2421 142
spec 9939 142 9940
* 5572 142
* 9909 260
= 23256 5564
refl 23255
law 23258
subst 23257 5572 2421 9912 23259
= 1 23256
spec 9950 142 9951
subst 23261 23255 23241 23262 23259
subst 23246 23255 23253 23260 23263
subst 23246 23253 23247 23254 23264
subst 23246 23247 22318 23252 23265
refl 23242
law 23267
subst 23245 23241 22318 23266 23268
* 5541 7584
spec 9783 7584 9784
* 2836 7584
* 5583 3305
* 1 3305
= 23273 23274
refl 23272
law 23276
subst 23275 2836 5541 9789 23277
= 1 23273
spec 5586 7584 9799
subst 23279 23272 23146 23280 23277
subst 23240 23272 23270 23278 23281
subst 23240 23270 23242 23271 23282
subst 23240 23242 22319 23269 23283
refl 23148
law 23285
subst 23239 23146 22319 23284 23286
subst 23152 23153 23144 23237 23287
* 363 22389
+ 23149 3907
= 23289 23290
all 10154
spec 74 401 3637
spec 23292 22312 23293
spec 23291 22314 23294
subst 23143 23148 23144 23288 23295
subst 23143 23144 22320 23145 23296
refl 23140
law 23298
subst 23142 23134 22320 23297 23299
+ 1 23137
= 23138 23301
= 23136 1
* 51 22312
* 51 22314
+ 23304 23305
* 51 19975
* 51 22333
+ 23307 23308
= 23309 1
+ 22312 23305
+ 19975 23308
= 23312 22389
spec 56 22314 3637
refl 23311
law 23315
subst 23313 23305 22314 23314 23316
+ 1 23308
= 23309 23318
spec 56 22312 3637
refl 23306
law 23321
subst 23319 23304 22312 23320 23322
subst 23310 23311 23122 23317 23323
* 51 22389
+ 23307 55
= 23325 23326
spec 22935 22312 22936
spec 23327 22314 23328
subst 23303 23306 23122 23324 23329
refl 23135
law 23331
subst 23302 23133 23122 23330 23332
subst 23139 23140 23127 23300 23333
spec 21955 23122 21956
subst 23126 23135 23127 23334 23335
subst 23126 23127 22322 23132 23336
* 21473 21735
* 21540 21742
= 23339 21953
= 21742 1
+ 64 5529
* 23342 142
+ 5534 9876
* 23344 260
= 23345 1
* 64 142
* 5529 142
+ 23347 23348
* 9876 260
+ 20013 23350
= 23351 1
+ 22312 23348
+ 19975 23350
= 23354 22389
= 23350 1
* 2134 142
* 1 23357
* 9756 260
* 5 23359
= 23360 59
= 23359 1
* 5 8711
* 17 8748
= 23364 70
spec 5558 142 5559
refl 23363
law 23367
subst 23365 8711 7626 23366 23368
spec 19990 142 19991
subst 23362 23363 22313 23369 23370
refl 23358
law 23372
subst 23361 23357 22313 23371 23373
* 9876 1
* 5 9817
= 23375 23376
spec 85 2134 5538
spec 23377 142 23378
subst 23356 23358 22314 23374 23379
refl 23353
law 23381
subst 23355 23348 22314 23380 23382
+ 1 23350
= 23351 23384
spec 5537 142 5539
refl 23349
law 23387
subst 23385 23347 22312 23386 23388
subst 23352 23353 23122 23383 23389
* 23344 1
+ 5535 23375
= 23391 23392
spec 23009 5529 23010
spec 23393 142 23394
subst 23346 23349 23122 23390 23395
= 21742 5564
= 21741 1
+ 1 5564
* 5 23399
* 17 23016
= 23401 1
* 5 5564
+ 59 23403
+ 69 9886
= 23405 1
+ 64 23403
+ 5534 9886
= 23408 23027
= 9886 1
spec 84 260 23041
subst 5531 1554 23403 23411 5547
subst 23410 1554 5533 5548 23412
subst 23410 5533 5529 5540 23413
refl 23407
law 23415
subst 23409 23403 5529 23414 23416
+ 1 9886
= 23405 23418
refl 23404
law 23420
subst 23419 59 64 5545 23421
subst 23406 23407 23342 23417 23422
* 127 8
+ 163 504
= 23424 23425
all 23426
spec 74 5 3637
spec 23427 1 23428
spec 72 5564 23429
subst 23402 23404 23342 23423 23430
= 21741 70
= 403 1
* 21582 1
= 23076 1
+ 55 2636
= 23079 1
+ 1 2636
= 23082 8
refl 23438
law 23440
subst 23439 2636 5564 5575 23441
= 23079 10890
refl 23436
law 23444
subst 23443 55 1 6792 23445
subst 23437 23438 23399 23442 23446
spec 21921 1 21922
subst 23435 23436 23399 23447 23448
= 403 64
refl 20640
law 23451
subst 23450 322 21582 21621 23452
subst 23433 23434 23399 23449 23453
refl 21734
law 23455
subst 23432 20640 23399 23454 23456
subst 23398 23400 23342 23431 23457
subst 23397 21734 23342 23458 22054
subst 23341 23343 23122 23396 23459
refl 23338
law 23461
subst 23340 21735 23122 23460 23462
* 1 21742
= 21743 23464
refl 21736
law 23466
subst 23465 402 21473 21573 23467
subst 23121 23338 23123 23463 23468
subst 23121 23123 22322 23337 23469
refl 21740
law 23471
subst 23120 21736 22322 23470 23472
subst 21748 22688 22331 23118 23473
subst 21748 22331 22326 22687 23474
subst 22327 21740 22326 23475 23472
* 5 7686
* 1 23477
+ 23478 15963
+ 5529 23479
+ 64 23480
* 23481 10627
* 17 22334
* 5 23483
+ 23484 22953
+ 9876 23485
+ 5534 23486
* 23487 10666
= 23488 1
+ 22304 22312
+ 23490 22358
+ 22343 19975
+ 23492 22363
= 23493 1
+ 23492 1
= 23495 22423
spec 22745 22312 22746
spec 23496 22358 23497
subst 23494 22368 22326 22421 23498
* 64 10627
* 23480 10627
+ 23500 23501
* 5534 10666
* 23486 10666
+ 23503 23504
= 23505 1
+ 23490 23501
+ 23492 23504
= 23508 23495
= 23504 1
+ 22306 22314
+ 23511 22435
+ 22345 22333
+ 23513 22440
= 23514 1
+ 23513 1
= 23516 22489
* 127 7649
* 17 23518
+ 23519 5
+ 23520 1
+ 23519 8
= 23521 23522
all 23523
spec 23 22306 3637
spec 23524 22314 23525
spec 23517 22435 23526
subst 23515 22452 22358 22487 23527
* 5529 10627
* 23479 10627
+ 23529 23530
* 9876 10666
* 23485 10666
+ 23532 23533
= 23534 1
+ 23511 23530
+ 23513 23533
= 23537 23516
= 23533 1
+ 22309 22317
+ 23540 22509
+ 22348 22337
+ 23542 22514
= 23543 1
+ 23542 1
= 23545 22557
* 260 22541
* 127 23547
* 17 23548
+ 23549 5
+ 23550 1
+ 23549 8
= 23551 23552
all 23553
spec 23 22309 3637
spec 23554 22317 23555
spec 23546 22509 23556
subst 23544 22533 22435 22555 23557
* 23478 10627
* 15963 10627
+ 23559 23560
* 23484 10666
* 22953 10666
+ 23562 23563
= 23564 1
+ 23540 23560
+ 23542 23563
= 23567 23545
= 23563 1
* 15963 142
+ 22958 23570
* 22953 260
+ 22961 23572
= 23573 1
+ 22311 23570
+ 22350 23572
= 23576 22387
= 23572 1
* 1 23253
* 9887 260
* 5 23580
= 23581 59
= 23580 1
subst 23583 23247 22318 23252 23254
refl 23579
law 23585
subst 23582 23253 22318 23584 23586
spec 22988 142 22989
subst 23578 23579 22319 23587 23588
refl 23575
law 23590
subst 23577 23570 22319 23589 23591
+ 1 23572
= 23573 23593
refl 23571
law 23595
subst 23594 22958 22311 22991 23596
subst 23574 23575 22509 23592 23597
* 22953 143
+ 22961 22986
= 23599 23600
* 17 10102
* 23602 8
* 23602 5
* 23602 1
+ 23604 23605
= 23603 23606
all 23607
spec 74 15963 3637
spec 23608 127 23609
spec 23601 142 23610
subst 23569 23571 22509 23598 23611
refl 23566
law 23613
subst 23568 23560 22509 23612 23614
+ 1 23563
= 23564 23616
= 23562 1
* 23478 127
* 23478 142
+ 23619 23620
* 23484 142
* 23484 260
+ 23622 23623
= 23624 1
+ 22309 23620
+ 22348 23623
= 23627 22385
= 23623 1
* 23477 142
* 1 23630
* 23483 260
* 5 23632
= 23633 59
= 23632 1
* 7686 142
* 5 23636
* 22334 260
* 17 23638
= 23639 70
= 23638 1
* 260 7552
* 401 7649
= 23643 1
* 7626 401
* 7686 1
* 260 2836
= 23646 23647
spec 15202 260 15203
spec 23648 401 23649
* 8711 401
* 8748 363
= 23652 9773
refl 23651
law 23654
subst 23653 8711 7626 23366 23655
= 1 23652
* 8748 1
* 401 2636
= 23658 23659
spec 5587 142 5588
spec 23660 401 23661
subst 23657 23651 23642 23662 23655
subst 23644 23651 23645 23656 23663
subst 23644 23645 22315 23650 23664
* 260 13937
* 401 17261
= 23667 2836
refl 23666
law 23669
subst 23668 13937 7552 23185 23670
* 22334 1
* 401 3907
= 23672 23673
spec 5587 401 5588
spec 23674 142 23675
subst 23641 23666 23642 23671 23676
subst 23641 23642 22315 23665 23677
refl 23637
law 23679
subst 23640 23636 22315 23678 23680
* 23483 1
* 17 23672
= 23682 23683
spec 9892 7686 9893
spec 23684 142 23685
subst 23635 23637 22316 23681 23686
refl 23631
law 23688
subst 23634 23630 22316 23687 23689
* 23484 1
* 5 23682
= 23691 23692
spec 85 23477 5538
spec 23693 142 23694
subst 23629 23631 22317 23690 23695
refl 23626
law 23697
subst 23628 23620 22317 23696 23698
+ 1 23623
= 23624 23700
= 23622 1
* 23477 127
* 1 23703
* 23483 142
* 5 23705
= 23706 59
= 23705 1
* 7686 127
* 5 23709
* 22334 142
* 17 23711
= 23712 70
= 23711 1
* 260 10795
* 401 13405
= 23716 2836
refl 23715
law 23718
subst 23717 10795 7538 22977 23719
spec 23674 127 23675
subst 23714 23715 22778 23720 23721
subst 23714 22778 22307 22805 23722
refl 23710
law 23724
subst 23713 23709 22307 23723 23725
spec 23684 127 23685
subst 23708 23710 22308 23726 23727
refl 23704
law 23729
subst 23707 23703 22308 23728 23730
spec 23693 127 23694
subst 23702 23704 22309 23731 23732
refl 23621
law 23734
subst 23701 23619 22309 23733 23735
subst 23625 23626 23540 23699 23736
* 23484 143
+ 23622 23691
= 23738 23739
* 127 22541
* 17 23741
* 23742 8
* 23742 5
* 23742 1
+ 23744 23745
= 23743 23746
all 23747
spec 74 23478 3637
spec 23748 127 23749
spec 23740 142 23750
subst 23618 23621 23540 23737 23751
refl 23561
law 23753
subst 23617 23559 23540 23752 23754
subst 23565 23566 23541 23615 23755
* 23485 1
+ 23691 22986
= 23757 23758
+ 23742 5
* 23760 1
+ 23745 59
= 23761 23762
all 23763
spec 80 23478 3637
spec 23764 15963 23765
spec 23759 10627 23766
subst 23539 23561 23541 23756 23767
subst 23539 23541 22435 23558 23768
refl 23536
law 23770
subst 23538 23530 22435 23769 23771
+ 1 23533
= 23534 23773
= 23532 1
* 5529 127
+ 23776 23348
* 9876 142
+ 23778 23350
= 23779 1
+ 22306 23348
+ 22345 23350
= 23782 22378
refl 23781
law 23784
subst 23783 23348 22314 23380 23785
= 23779 23384
= 23778 1
* 1 22860
* 9756 142
* 5 23790
= 23791 59
= 23790 1
subst 23793 22854 22305 22859 22861
refl 23789
law 23795
subst 23792 22860 22305 23794 23796
spec 23377 127 23378
subst 23788 23789 22306 23797 23798
refl 23777
law 23800
subst 23787 23776 22306 23799 23801
subst 23780 23781 23511 23786 23802
* 9876 143
+ 23778 23375
= 23804 23805
* 17 9818
* 23807 8
* 23807 5
* 23807 1
+ 23809 23810
= 23808 23811
all 23812
spec 74 5529 3637
spec 23813 127 23814
spec 23806 142 23815
subst 23775 23777 23511 23803 23816
refl 23531
law 23818
subst 23774 23529 23511 23817 23819
subst 23535 23536 23512 23772 23820
* 23486 1
+ 23375 23757
= 23822 23823
+ 23807 5
* 23825 1
+ 23810 59
= 23826 23827
all 23828
spec 80 5529 3637
spec 23829 23479 23830
spec 23824 10627 23831
subst 23510 23531 23512 23821 23832
subst 23510 23512 22358 23528 23833
refl 23507
law 23835
subst 23509 23501 22358 23834 23836
+ 1 23504
= 23505 23838
= 23503 1
+ 22957 23347
+ 22960 20013
= 23842 1
+ 22304 23347
+ 22343 20013
= 23845 22371
refl 23844
law 23847
subst 23846 23347 22312 23386 23848
+ 1 20013
= 23842 23850
refl 23841
law 23852
subst 23851 22957 22304 22997 23853
subst 23843 23844 23490 23849 23854
* 5534 143
+ 22960 5535
= 23856 23857
* 3315 8
* 3315 5
+ 23860 7878
= 23859 23861
all 23862
spec 74 64 3637
spec 23863 127 23864
spec 23858 142 23865
subst 23840 23841 23490 23855 23866
refl 23502
law 23868
subst 23839 23500 23490 23867 23869
subst 23506 23507 23491 23837 23870
* 23487 1
+ 5535 23822
= 23872 23873
spec 23009 23480 23010
spec 23874 10627 23875
subst 23489 23502 23491 23871 23876
subst 23489 23491 22326 23499 23877
* 23481 259
* 23487 1701
= 23880 23872
spec 6828 127 6829
refl 23879
law 23883
subst 23881 259 10627 23882 23884
* 1 1701
= 21732 23886
= 21731 1
* 23016 23399
* 23018 23016
= 23890 1
+ 23342 23479
+ 23344 1
+ 9876 1
+ 5534 23894
= 23893 23895
+ 23005 1
+ 3315 8
= 23897 23898
all 23899
spec 23 64 3637
spec 23900 5529 23901
spec 23896 23479 23902
* 2421 23399
+ 23400 23904
* 9887 23016
+ 23401 23906
= 23907 1
+ 23342 23904
+ 23344 23906
= 23910 23893
= 23906 1
+ 15963 23478
+ 22953 1
+ 1 22953
= 23914 23915
spec 15 15963 3637
spec 23916 23478 23917
* 2421 5564
+ 5566 23919
* 9887 2421
+ 23022 23921
= 23922 1
+ 15963 23919
+ 22953 23921
= 23925 23914
= 23921 1
* 5 23206
* 5 22334
* 17 23929
= 23930 1
* 64 7686
spec 5537 7686 5539
* 59 7686
* 69 22334
* 1 22334
= 23935 23936
refl 23934
law 23938
subst 23937 59 64 5545 23939
= 1 23935
spec 84 7686 23041
subst 23941 23934 23928 23942 23939
subst 23931 23934 23932 23940 23943
subst 23931 23932 23478 23933 23944
* 401 5564
* 5 23946
* 363 2421
* 17 23948
= 23949 70
= 23948 1
* 1 8748
* 5 8774
= 23953 59
refl 23952
law 23955
subst 23954 8748 7686 23172 23956
* 5541 260
spec 9783 260 9784
* 2836 260
* 5583 401
= 23961 5541
refl 23960
law 23963
subst 23962 2836 5541 9789 23964
= 1 23961
spec 5586 260 9799
subst 23966 23960 23946 23967 23964
subst 23951 23960 23958 23965 23968
subst 23951 23958 23952 23959 23969
subst 23951 23952 23206 23957 23970
refl 23947
law 23972
subst 23950 23946 23206 23971 23973
spec 9939 5564 9940
subst 23927 23947 23928 23974 23975
subst 23927 23928 23478 23945 23976
refl 23924
law 23978
subst 23926 23919 23478 23977 23979
+ 1 23921
= 23922 23981
refl 23920
law 23983
subst 23982 5566 15963 23053 23984
subst 23923 23924 23913 23980 23985
* 9887 8
+ 23022 9937
= 23987 23988
* 10102 8
* 10102 5
+ 23991 12723
= 23990 23992
all 23993
spec 74 2421 3637
spec 23994 1 23995
spec 23989 5564 23996
subst 23912 23920 23913 23986 23997
subst 23912 23913 23479 23918 23998
refl 23909
law 24000
subst 23911 23904 23479 23999 24001
+ 1 23906
= 23907 24003
refl 23905
law 24005
subst 24004 23400 23342 23431 24006
subst 23908 23909 23892 24002 24007
spec 23065 23399 23071
subst 23891 23905 23892 24008 24009
subst 23891 23892 23481 23903 24010
* 23016 20640
* 23018 403
= 24013 23063
refl 24012
law 24015
subst 24014 20640 23399 23454 24016
* 1 403
= 21731 24018
refl 20641
law 24020
subst 24019 403 23016 23099 24021
subst 23888 24012 23889 24017 24022
subst 23888 23889 23481 24011 24023
refl 20642
law 24025
subst 23887 20641 23481 24024 24026
subst 21733 23879 23482 23885 24027
subst 21733 23482 22326 23878 24028
subst 21733 22326 21740 23476 24029
subst 21733 21740 17371 22303 24030
mp 20643 21730 24031
mp 20639 3637 24032
intro 24033
gen 24034
mp 4300 4301 24035
intro 24036
dne 24037
mp 20607 3637 24038
intro 24039
gen 24040
mp 4300 4301 24041
intro 24042
dne 24043
mp 20574 3637 24044
intro 24045
gen 24046
mp 4300 4301 24047
intro 24048
dne 24049
intro 24050
intro 24051
intro 24052
gen 24053
gen 24054
gen 24055
gen 24056
gen 24057
mp 1739 20549 24058
intro 24059
mp 1230 3637 3637
intro 24061
intro 24062
mp 1232 3637 24063
intro 24064
dne 24065
spec 1125 127 3637
mp 1053 24067 3637
intro 24068
mp 1127 24066 24069
= 19972 127
= 19973 142
* 3187 363
= 24073 260
* 8711 324
= 24075 401
* 8748 353
= 24077 1
= 4551 1141
imp 24079 89
all 24080
imp 24081 89
+ 1146 353
= 17 24083
imp 24084 89
all 24085
imp 24086 89
imp 24087 89
imp 24082 24088
imp 24089 89
imp 24090 89
imp 1137 24091
imp 24092 89
imp 24093 89
imp 278 24094
imp 24095 89
imp 24096 89
all 24097
imp 24098 89
imp 24099 89
all 24100
imp 24101 89
= 4566 4814
imp 24103 89
all 24104
imp 24105 89
+ 4819 279
= 17 24107
imp 24108 89
all 24109
imp 24110 89
imp 24111 89
imp 24106 24112
imp 24113 89
imp 24114 89
imp 4811 24115
imp 24116 89
imp 24117 89
imp 278 24118
imp 24119 89
imp 24120 89
all 24121
imp 24122 89
imp 24123 89
all 24124
imp 24125 89
= 400 4814
imp 24127 89
all 24128
imp 24129 89
+ 4819 127
= 17 24131
imp 24132 89
all 24133
imp 24134 89
imp 24135 89
imp 24130 24136
imp 24137 89
imp 24138 89
imp 4811 24139
imp 24140 89
imp 24141 89
imp 278 24142
imp 24143 89
imp 24144 89
all 24145
imp 24146 89
imp 24147 89
all 24148
imp 24149 89
imp 24150 9100
imp 24126 24151
= 400 4891
imp 24153 89
all 24154
imp 24155 89
+ 4896 127
= 17 24157
imp 24158 89
all 24159
imp 24160 89
imp 24161 89
imp 24156 24162
imp 24163 89
imp 24164 89
imp 4888 24165
imp 24166 89
imp 24167 89
imp 278 24168
imp 24169 89
imp 24170 89
all 24171
imp 24172 89
imp 24173 89
all 24174
imp 24175 89
imp 24176 119
imp 5061 24177
all 24178
spec 1456 279 3637
spec 24179 401 24180
spec 24152 17 24181
mp 24102 24182 3637
mp 1166 24183 3637
refl 401
law 24185
subst 3958 401 17 24184 24186
* 5564 353
= 24188 127
= 4537 1178
imp 24190 89
all 24191
imp 24192 89
+ 1183 324
= 17 24194
imp 24195 89
all 24196
imp 24197 89
imp 24198 89
imp 24193 24199
imp 24200 89
imp 24201 89
imp 1174 24202
imp 24203 89
imp 24204 89
imp 278 24205
imp 24206 89
imp 24207 89
all 24208
imp 24209 89
imp 24210 89
all 24211
imp 24212 89
= 401 1
imp 4756 24214
imp 24102 24215
imp 24150 119
imp 4940 24217
all 24218
spec 1456 353 3637
spec 24219 260 24220
spec 24216 5 24221
mp 24213 24222 3637
mp 1203 24223 3637
refl 260
law 24225
subst 3855 260 5 24224 24226
* 70 353
= 24228 127
= 1116 1528
imp 24230 89
all 24231
imp 24232 89
+ 1533 363
= 17 24234
imp 24235 89
all 24236
imp 24237 89
imp 24238 89
imp 24233 24239
imp 24240 89
imp 24241 89
imp 1525 24242
imp 24243 89
imp 24244 89
imp 278 24245
imp 24246 89
imp 24247 89
all 24248
imp 24249 89
imp 24250 89
all 24251
imp 24252 89
= 4537 1493
imp 24254 89
all 24255
imp 24256 89
+ 1498 324
= 17 24258
imp 24259 89
all 24260
imp 24261 89
imp 24262 89
imp 24257 24263
imp 24264 89
imp 24265 89
imp 1490 24266
imp 24267 89
imp 24268 89
imp 278 24269
imp 24270 89
imp 24271 89
all 24272
imp 24273 89
imp 24274 89
all 24275
imp 24276 89
imp 4605 8986
imp 24277 24278
imp 4635 119
imp 1203 24280
all 24281
spec 1456 363 3637
spec 24282 142 24283
spec 24279 1 24284
mp 24253 24285 3637
= 1128 6435
+ 1 324
= 6628 24288
= 142 324
imp 24289 24290
spec 9095 363 9096
spec 24291 353 24292
= 6196 1
= 1 6552
refl 6435
law 24296
subst 24295 6435 279 3637 24297
subst 24294 279 6435 24298 3637
mp 24287 24293 24299
subst 6425 127 363 24300 3637
mp 19938 24286 24301
subst 3466 142 1 24302 9103
subst 24229 1 142 24303 3637
subst 24189 5 260 24227 24304
subst 24078 17 401 24187 24305
intro 24306
mp 1205 3637 3637
intro 24308
intro 24309
mp 1207 3637 24310
intro 24311
dne 24312
mp 1205 24307 24313
intro 24314
mp 429 3637 3637
intro 24316
intro 24317
mp 1207 3637 24318
intro 24319
dne 24320
mp 429 24315 24321
intro 24322
mp 1208 3637 3637
intro 24324
intro 24325
mp 1210 3637 24326
intro 24327
dne 24328
mp 1208 24323 24329
intro 24330
mp 1203 3637 3637
intro 24332
intro 24333
mp 1210 3637 24334
intro 24335
dne 24336
mp 1203 24331 24337
intro 24338
mp 1211 3637 3637
intro 24340
intro 24341
mp 1213 3637 24342
intro 24343
dne 24344
mp 1211 24339 24345
intro 24346
mp 1166 3637 3637
intro 24348
intro 24349
mp 1213 3637 24350
intro 24351
dne 24352
mp 1166 24347 24353
intro 24354
mp 1214 3637 3637
intro 24356
intro 24357
mp 1216 3637 24358
intro 24359
dne 24360
mp 1214 24355 24361
intro 24362
mp 1129 3637 3637
intro 24364
intro 24365
mp 1216 3637 24366
intro 24367
dne 24368
mp 1129 24363 24369
intro 24370
mp 1217 24371 3637
mp 24076 3637 24372
intro 24373
gen 24374
mp 1219 3637 24375
intro 24376
dne 24377
mp 24074 3637 24378
intro 24379
gen 24380
mp 1222 3637 24381
intro 24382
dne 24383
mp 24072 3637 24384
intro 24385
gen 24386
mp 1225 3637 24387
intro 24388
dne 24389
mp 24071 3637 24390
intro 24391
gen 24392
mp 1228 24070 24393
intro 24394
dne 24395
intro 24396
intro 24397
intro 24398
intro 24399
intro 24400
gen 24401
gen 24402
gen 24403
gen 24404
gen 24405
gen 24406
gen 24407
mp 1469 24060 24408
intro 24409
imp 7104 14294
imp 24411 89
imp 24412 89
imp 278 24413
imp 24414 89
imp 24415 89
all 24416
imp 24417 89
imp 24418 89
all 24419
imp 24420 89
imp 7131 119
imp 24421 24422
all 24423
all 24424
imp 1456 24425
all 24426
imp 1356 119
imp 1301 24428
all 24429
all 24430
ind 1456
spec 1358 5 3637
mp 1301 24433 3637
subst 3202 51 1 20509 24434
intro 24435
intro 24436
gen 24437
gen 24438
mp 24431 24432 24439
= 17 553
imp 24441 89
imp 429 24442
imp 24443 89
imp 24444 89
all 24445
imp 12782 318
all 24447
all 24448
imp 24449 14387
imp 24450 89
imp 24451 89
imp 278 24452
imp 24453 89
imp 24454 89
all 24455
imp 24456 89
imp 24457 89
all 24458
imp 24459 89
= 5 808
imp 24461 89
imp 4983 24462
imp 24463 89
imp 24464 89
all 24465
imp 24466 89
imp 24460 24467
spec 1427 17 3637
spec 24468 5 24469
mp 24421 24470 3637
= 17 808
imp 24472 89
imp 4983 24473
imp 24474 89
imp 24475 89
all 24476
imp 24449 14448
imp 24478 89
imp 24479 89
imp 278 24480
imp 24481 89
imp 24482 89
all 24483
imp 24484 89
imp 24485 89
all 24486
imp 24487 89
imp 12827 318
all 24489
all 24490
imp 24491 14475
imp 24492 89
imp 24493 89
imp 278 24494
imp 24495 89
imp 24496 89
all 24497
imp 24498 89
imp 24499 89
all 24500
imp 24501 89
= 5 20640
imp 24503 89
imp 4298 24504
imp 24505 89
imp 24506 89
all 24507
imp 24508 89
imp 24502 24509
spec 1427 127 3637
spec 24510 5 24511
mp 24488 24512 3637
= 7220 1
mp 24472 3637 3637
intro 24515
intro 24516
mp 24474 3637 24517
intro 24518
dne 24519
subst 2976 17 808 24520 7020
= 7220 20640
imp 4298 3202
imp 352 24523
imp 5216 119
imp 1835 24525
all 24526
spec 24527 5 3637
spec 24524 1 24528
= 127 805
imp 24530 89
imp 391 24531
mp 391 3637 3637
intro 24533
intro 24534
mp 24532 3637 24535
intro 24536
dne 24537
mp 391 24529 24538
mp 4983 3637 3637
intro 24540
intro 24541
mp 24474 3637 24542
intro 24543
dne 24544
mp 4983 24539 24545
refl 805
law 24547
subst 24522 5 1 24546 24548
subst 24514 808 17 24521 24549
mp 24530 3637 3637
intro 24551
intro 24552
mp 24532 3637 24553
intro 24554
dne 24555
subst 4706 805 17 24550 24556
mp 14496 3637 24557
intro 24558
gen 24559
mp 24477 24513 24560
intro 24561
dne 24562
mp 37 3637 24563
intro 24564
gen 24565
mp 24446 24471 24566
intro 24567
dne 24568
intro 24569
intro 24570
gen 24571
gen 24572
intro 24573
gen 24574
mp 24427 24440 24575
mp 1457 24410 24576
intro 24577
imp 24446 89
= 127 808
imp 24580 89
imp 4983 24581
imp 24582 89
imp 24583 89
all 24584
imp 24585 89
= 142 20640
imp 24587 89
imp 4298 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
spec 24591 1 3637
= 401 310
imp 24595 89
all 24596
imp 24597 89
imp 24598 89
imp 308 24599
imp 24600 89
imp 14655 24601
imp 395 24602
all 24603
all 24604
imp 24605 14679
imp 24606 89
imp 24607 89
imp 14648 24608
imp 24609 89
imp 24610 89
all 24611
imp 24612 89
spec 4981 17 3637
= 301 14704
imp 24615 89
all 24616
imp 24617 89
+ 14709 299
= 260 24619
imp 24620 89
all 24621
imp 24622 89
imp 24623 89
imp 24618 24624
imp 24625 89
imp 981 24626
imp 1387 24627
all 24628
all 24629
imp 24630 14618
imp 24631 89
imp 24632 89
imp 14702 24633
imp 24634 89
spec 24611 5 3637
+ 6238 1
= 24637 14747
imp 24638 89
all 24639
imp 24640 89
+ 14752 6237
= 401 24642
imp 24643 89
all 24644
imp 24645 89
imp 24646 89
imp 24641 24647
imp 24648 89
imp 14745 24649
imp 14732 24650
= 301 14764
imp 24652 89
all 24653
imp 24654 89
+ 14769 299
= 363 24656
imp 24657 89
all 24658
imp 24659 89
imp 24660 89
imp 24655 24661
imp 24662 89
imp 771 24663
imp 12827 24664
all 24665
spec 24666 5 3637
spec 24651 1 24667
mp 7101 24668 14805
mp 981 24669 3637
intro 24670
intro 24671
gen 24672
gen 24673
mp 24630 3637 24674
mp 14617 24675 3637
intro 24676
mp 24632 14728 24677
intro 24678
mp 24635 24636 24679
intro 24680
mp 24613 24614 24681
intro 24682
mp 4983 3637 24683
+ 1392 1
= 24685 14823
imp 24686 89
all 24687
imp 24688 89
+ 14828 1391
= 127 24690
imp 24691 89
all 24692
imp 24693 89
imp 24694 89
imp 24689 24695
imp 24696 89
spec 14877 808 14946
mp 14848 24698 3637
+ 404 1
= 24700 14850
imp 24701 89
all 24702
imp 24703 89
+ 14855 403
= 142 24705
imp 24706 89
all 24707
imp 24708 89
imp 24709 89
imp 24704 24710
imp 24711 89
imp 14971 24712
imp 14956 24713
imp 7101 24627
all 24715
spec 24716 142 3637
spec 24714 1 24717
mp 14952 24718 14990
mp 14617 24719 3637
mp 24697 24699 24720
mp 24580 24684 24721
intro 24722
mp 24583 24594 24723
intro 24724
mp 24593 3637 24725
intro 24726
gen 24727
mp 14619 14633 24728
intro 24729
dne 24730
intro 24731
mp 1373 3637 15007
intro 24733
dne 24734
mp 1371 24732 24735
intro 24736
mp 1013 3637 3637
intro 24738
intro 24739
mp 1373 3637 24740
intro 24741
dne 24742
mp 1013 24737 24743
intro 24744
mp 1374 3637 3637
intro 24746
intro 24747
mp 1376 3637 24748
intro 24749
dne 24750
mp 1374 24745 24751
intro 24752
mp 1376 3637 15031
intro 24754
dne 24755
mp 278 24753 24756
intro 24757
mp 1377 24758 3637
mp 24586 3637 24759
intro 24760
gen 24761
mp 1379 3637 24762
intro 24763
dne 24764
mp 24579 3637 24765
intro 24766
gen 24767
mp 1382 3637 24768
intro 24769
dne 24770
intro 24771
gen 24772
gen 24773
mp 1428 24578 24774
intro 24775
mp 1346 3637 15143
intro 24777
dne 24778
mp 1344 15140 24779
intro 24780
mp 469 3637 3637
intro 24782
intro 24783
mp 1346 3637 24784
intro 24785
dne 24786
mp 469 24781 24787
intro 24788
mp 1347 3637 3637
intro 24790
intro 24791
mp 1349 3637 24792
intro 24793
dne 24794
mp 1347 24789 24795
intro 24796
mp 1349 3637 15031
intro 24798
dne 24799
mp 278 24797 24800
intro 24801
mp 1350 24802 3637
mp 15057 3637 24803
intro 24804
gen 24805
mp 1352 3637 24806
intro 24807
dne 24808
mp 15056 3637 24809
intro 24810
gen 24811
mp 1355 3637 24812
intro 24813
dne 24814
intro 24815
gen 24816
mp 1359 24776 24817
intro 24818
imp 466 1250
= 1252 260
imp 352 1310
imp 24822 89
imp 24823 89
imp 24821 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
imp 24829 89
all 24830
imp 24831 89
imp 24832 89
all 24833
imp 24834 89
imp 24835 89
all 24836
imp 24837 89
imp 17573 24838
imp 24839 89
imp 24820 24840
imp 24841 89
* 55 51
= 24843 1
= 10634 5
+ 0 17
= 24846 17
= 24843 5
imp 17577 1250
= 1252 401
imp 1089 1310
imp 24851 89
imp 24852 89
imp 24850 24853
imp 24854 89
imp 24855 89
all 24856
imp 24857 89
imp 24858 89
all 24859
imp 24860 89
imp 24861 89
all 24862
imp 24863 89
imp 24864 89
all 24865
imp 24866 89
imp 8085 24867
imp 24868 89
imp 24849 24869
imp 24870 89
imp 24848 24871
imp 1417 24872
imp 481 24873
imp 1452 24874
imp 24847 24875
= 1252 127
= 362 0
imp 24878 89
all 24879
imp 24880 89
imp 24881 1250
= 2 142
imp 24883 89
all 24884
imp 24885 89
= 1252 363
imp 1811 1310
imp 24888 89
imp 24889 89
imp 24887 24890
imp 24891 89
imp 24892 89
all 24893
imp 24894 89
imp 24895 89
all 24896
imp 24897 89
imp 24898 89
all 24899
imp 24900 89
imp 24901 89
all 24902
imp 24903 89
imp 24886 24904
imp 24905 89
imp 24882 24906
imp 24907 89
imp 1303 24908
imp 429 24909
imp 1301 24910
imp 6392 24911
imp 24877 24912
all 24913
= 10629 142
= 323 0
imp 24916 89
all 24917
imp 24918 89
imp 24919 1250
= 2 260
imp 24921 89
all 24922
imp 24923 89
= 1252 324
imp 1518 1310
imp 24926 89
imp 24927 89
imp 24925 24928
imp 24929 89
imp 24930 89
all 24931
imp 24932 89
imp 24933 89
all 24934
imp 24935 89
imp 24936 89
all 24937
imp 24938 89
imp 24939 89
all 24940
imp 24941 89
imp 24924 24942
imp 24943 89
imp 24920 24944
imp 24945 89
imp 1303 24946
imp 4983 24947
imp 1301 24948
imp 1277 24949
imp 24915 24950
all 24951
all 24952
= 4657 0
imp 24954 89
all 24955
imp 24956 89
imp 24957 1250
= 2 401
imp 24959 89
all 24960
imp 24961 89
= 1252 353
imp 5786 1310
imp 24964 89
imp 24965 89
imp 24963 24966
imp 24967 89
imp 24968 89
all 24969
imp 24970 89
imp 24971 89
all 24972
imp 24973 89
imp 24974 89
all 24975
imp 24976 89
imp 24977 89
all 24978
imp 24979 89
imp 24962 24980
imp 24981 89
imp 24958 24982
imp 24983 89
imp 1303 24984
imp 429 24985
imp 1301 24986
imp 352 24987
imp 24821 24988
all 24989
all 24990
all 24991
= 1116 0
imp 24993 89
all 24994
imp 24995 89
imp 24996 1121
= 2 363
imp 24998 89
all 24999
imp 25000 89
= 1252 279
imp 1301 1209
imp 25003 89
imp 25004 89
imp 1166 25005
imp 25006 89
imp 25007 89
imp 25002 25008
imp 25009 89
imp 25010 89
all 25011
imp 25012 89
imp 25013 89
all 25014
imp 25015 89
imp 25016 89
all 25017
imp 25018 89
imp 25019 89
all 25020
imp 25021 89
imp 25001 25022
imp 25023 89
imp 24997 25024
imp 25025 89
imp 1115 25026
imp 429 25027
imp 1301 25028
imp 1089 25029
imp 24850 25030
all 25031
all 25032
all 25033
all 25034
spec 19883 0 19884
spec 25035 51 25036
spec 24992 5 25037
spec 24953 1 25038
spec 24914 51 25039
spec 24876 1 25040
spec 3 5 3637
mp 24845 25041 25042
mp 1006 25043 3637
mp 481 25044 3637
mp 1006 25045 3637
* 264 51
= 25047 1
= 25047 52
refl 24843
law 25050
subst 25049 55 1 6792 25051
subst 25048 52 1 6896 25052
mp 24844 25046 25053
mp 24842 3637 25054
intro 25055
gen 25056
mp 1049 19664 25057
intro 25058
dne 25059
gen 25060
mp 1332 24819 25061
intro 25062
spec 196 401 3637
= 4537 5
imp 25065 89
all 25066
imp 25067 89
imp 11898 25068
imp 4797 25069
= 4551 17
imp 25071 89
all 25072
imp 25073 89
imp 123 4563
imp 25074 25075
all 25076
spec 140 402 3637
spec 25077 260 25078
spec 25070 401 25079
mp 1120 25080 3637
mp 1127 25081 24069
mp 19807 25064 25082
intro 25083
dne 25084
intro 25085
mp 1122 3637 25086
= 2508 353
imp 5216 18751
imp 25089 89
imp 25090 89
imp 3826 25091
imp 25092 89
imp 25093 89
imp 5786 25094
imp 25095 89
imp 25096 89
imp 25088 25097
imp 25098 89
imp 25099 89
all 25100
imp 25101 89
imp 25102 89
all 25103
imp 25104 89
imp 25105 89
all 25106
imp 25107 89
spec 1227 127 3637
= 6443 324
= 1116 1493
imp 25111 89
all 25112
imp 25113 89
+ 1498 363
= 17 25115
imp 25116 89
all 25117
imp 25118 89
imp 25119 89
imp 25114 25120
imp 25121 89
imp 25122 89
imp 1490 25123
imp 25124 89
imp 25125 89
imp 278 25126
imp 25127 89
imp 25128 89
all 25129
imp 25130 89
imp 25131 89
all 25132
imp 25133 89
imp 22010 89
imp 4298 25135
imp 25136 89
imp 25137 89
imp 1553 25138
imp 25139 89
imp 25140 89
imp 25134 25141
imp 25142 89
imp 25143 89
imp 25110 25144
imp 25145 89
imp 25146 89
all 25147
imp 25148 89
imp 25149 89
all 25150
imp 25151 89
spec 25106 17 3637
= 2519 363
= 4657 1528
imp 25155 89
all 25156
imp 25157 89
+ 1533 401
= 17 25159
imp 25160 89
all 25161
imp 25162 89
imp 25163 89
imp 25158 25164
imp 25165 89
imp 25166 89
imp 1525 25167
imp 25168 89
imp 25169 89
imp 278 25170
imp 25171 89
imp 25172 89
all 25173
imp 25174 89
imp 25175 89
all 25176
imp 25177 89
imp 22002 89
imp 4983 25179
imp 25180 89
imp 25181 89
imp 1089 25182
imp 25183 89
imp 25184 89
imp 25178 25185
imp 25186 89
imp 25187 89
imp 25154 25188
imp 25189 89
imp 25190 89
all 25191
imp 25192 89
spec 25150 5 3637
spec 25191 1 3637
mp 1053 3637 3637
mp 1089 3637 3637
mp 1113 3637 3637
mp 1115 24316 3637
intro 25199
mp 1632 25198 25200
intro 25201
mp 1749 25197 25202
intro 25203
mp 1752 25196 25204
intro 25205
mp 1755 25195 25206
intro 25207
mp 25193 25194 25208
intro 25209
mp 25152 25153 25210
intro 25211
mp 25108 25109 25212
intro 25213
intro 25214
mp 1230 25087 25215
intro 25216
intro 25217
intro 25218
intro 25219
intro 25220
intro 25221
gen 25222
gen 25223
gen 25224
gen 25225
gen 25226
gen 25227
gen 25228
mp 1245 25063 25229
intro 25230
imp 1383 89
all 25232
imp 25233 89
imp 1050 25234
all 25235
imp 1356 89
all 25237
imp 25238 89
ind 1050
spec 25237 51 3637
mp 481 25241 3637
intro 25242
mp 25239 25240 25243
imp 7131 89
all 25245
imp 25246 89
spec 25245 58 3637
s 17086
+ 25249 1
= 25250 7106
imp 25251 89
all 25252
imp 25253 89
+ 7111 17086
= 17 25255
imp 25256 89
all 25257
imp 25258 89
imp 25259 89
imp 25254 25260
imp 25261 89
imp 25262 89
imp 7104 25263
imp 25264 89
imp 25265 89
imp 278 25266
imp 25267 89
imp 25268 89
all 25269
imp 25270 89
imp 25271 89
all 25272
imp 25273 89
imp 1417 25274
spec 1046 5 3637
spec 25275 1 25276
mp 1006 25277 3637
mp 1044 25248 25278
intro 25279
mp 25247 3637 25280
intro 25281
gen 25282
mp 1049 3637 25283
intro 25284
dne 25285
intro 25286
gen 25287
mp 25236 25244 25288
mp 1051 25231 25289
intro 25290
* 322 142
s 25292
+ 25293 1
= 25294 7106
imp 25295 89
all 25296
imp 25297 89
+ 7111 25292
= 17 25299
imp 25300 89
all 25301
imp 25302 89
imp 25303 89
imp 25298 25304
imp 25305 89
imp 25306 89
imp 7104 25307
imp 25308 89
imp 25309 89
imp 278 25310
imp 25311 89
imp 25312 89
all 25313
imp 25314 89
imp 25315 89
all 25316
imp 25317 89
* 402 260
s 25319
+ 25320 1
= 25321 12790
imp 25322 89
all 25323
imp 25324 89
+ 12795 25319
= 17 25326
imp 25327 89
all 25328
imp 25329 89
imp 25330 89
imp 25325 25331
imp 25332 89
imp 25333 89
imp 24449 25334
imp 25335 89
imp 25336 89
imp 278 25337
imp 25338 89
imp 25339 89
all 25340
imp 25341 89
imp 25342 89
all 25343
imp 25344 89
imp 25333 16273
imp 25346 89
imp 25347 89
all 25348
imp 25349 89
imp 25350 89
all 25351
* 399 17
spec 16293 25353 16318
* 364 401
s 25355
+ 25356 1
= 25357 12836
imp 25358 89
all 25359
imp 25360 89
+ 12841 25355
= 17 25362
imp 25363 89
all 25364
imp 25365 89
imp 25366 89
imp 25361 25367
imp 25368 89
imp 25369 89
imp 24491 25370
imp 25371 89
imp 25372 89
imp 278 25373
imp 25374 89
imp 25375 89
all 25376
imp 25377 89
imp 25378 89
all 25379
imp 25380 89
* 325 363
s 25382
+ 25383 1
= 25384 12892
imp 25385 89
all 25386
imp 25387 89
+ 12897 25382
= 17 25389
imp 25390 89
all 25391
imp 25392 89
imp 25393 89
imp 25388 25394
imp 25395 89
imp 25396 89
imp 18566 25397
imp 25398 89
imp 25399 89
imp 278 25400
imp 25401 89
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
all 25406
imp 25407 89
= 260 310
imp 25409 89
all 25410
imp 25411 89
imp 25412 89
imp 308 25413
imp 25414 89
imp 14626 25415
imp 12827 25416
all 25417
all 25418
= 127 25362
imp 25420 89
all 25421
imp 25422 89
imp 25423 89
imp 25361 25424
imp 25425 89
imp 25426 89
imp 25419 25427
imp 25428 89
imp 25429 89
imp 16383 25430
imp 25431 89
imp 25432 89
all 25433
imp 25434 89
spec 25406 5 3637
spec 25433 1 3637
= 301 16459
imp 25438 89
all 25439
imp 25440 89
+ 16464 299
= 401 25442
imp 25443 89
all 25444
imp 25445 89
imp 25446 89
imp 25441 25447
imp 25448 89
spec 16514 58 16518
mp 16477 25450 16527
= 24637 16484
imp 25452 89
all 25453
imp 25454 89
+ 16489 6237
= 363 25456
imp 25457 89
all 25458
imp 25459 89
imp 25460 89
imp 25455 25461
imp 25462 89
imp 16543 25463
imp 8799 25464
= 301 16559
imp 25466 89
all 25467
imp 25468 89
+ 16564 299
= 324 25470
imp 25471 89
all 25472
imp 25473 89
imp 25474 89
imp 25469 25475
imp 25476 89
imp 934 25477
imp 283 25478
all 25479
spec 25480 5 3637
spec 25465 1 25481
mp 395 25482 3637
mp 16268 25483 16737
mp 25449 25451 25484
intro 25485
mp 395 25486 16752
mp 317 3637 25487
intro 25488
* 6 17
s 25490
+ 25491 1
= 25492 16761
imp 25493 89
all 25494
imp 25495 89
+ 16766 25490
= 260 25497
imp 25498 89
all 25499
imp 25500 89
imp 25501 89
imp 25496 25502
imp 25503 89
+ 1064 1
= 25505 16777
imp 25506 89
all 25507
imp 25508 89
+ 16782 1063
= 260 25510
imp 25511 89
all 25512
imp 25513 89
imp 25514 89
imp 25509 25515
imp 25516 89
subst 25517 401 1 16977 3637
subst 25504 363 5 16775 25518
mp 317 3637 25519
intro 25520
mp 16457 25489 25521
intro 25522
dne 25523
intro 25524
intro 25525
gen 25526
gen 25527
mp 24449 3637 25528
mp 25333 25529 3637
intro 25530
mp 25336 16455 25531
intro 25532
mp 25339 25437 25533
intro 25534
mp 25435 25436 25535
intro 25536
intro 25537
mp 25346 3637 17001
intro 25539
dne 25540
mp 16272 25538 25541
intro 25542
mp 25333 3637 3637
intro 25544
intro 25545
mp 25346 3637 25546
intro 25547
dne 25548
mp 25333 25543 25549
intro 25550
mp 25347 25551 3637
mp 25408 3637 25552
intro 25553
gen 25554
mp 25349 3637 25555
intro 25556
dne 25557
mp 25381 3637 25558
intro 25559
gen 25560
mp 25352 25354 25561
intro 25562
dne 25563
intro 25564
mp 996 3637 17031
intro 25566
dne 25567
mp 915 25565 25568
intro 25569
mp 994 3637 3637
intro 25571
intro 25572
mp 996 3637 25573
intro 25574
dne 25575
mp 994 25570 25576
intro 25577
mp 997 3637 3637
intro 25579
intro 25580
mp 999 3637 25581
intro 25582
dne 25583
mp 997 25578 25584
intro 25585
mp 999 3637 15031
intro 25587
dne 25588
mp 278 25586 25589
intro 25590
mp 1000 25591 3637
mp 25345 3637 25592
intro 25593
gen 25594
mp 1002 3637 25595
intro 25596
dne 25597
mp 25318 3637 25598
intro 25599
gen 25600
mp 1005 3637 25601
intro 25602
dne 25603
intro 25604
gen 25605
gen 25606
mp 1047 25291 25607
intro 25608
* 399 363
s 25610
= 7 25611
imp 25612 89
all 25613
imp 25614 89
* 1 25611
+ 25616 5
= 324 25617
imp 25618 89
all 25619
imp 25620 89
imp 25621 89
imp 25615 25622
imp 25623 89
imp 25624 89
all 25625
imp 966 89
all 25627
imp 25628 89
= 279 291
imp 25630 89
all 25631
imp 25632 89
imp 25633 89
imp 289 25634
imp 25635 89
imp 25636 89
all 25637
imp 25638 89
all 25639
spec 585 401 3637
spec 25640 260 25641
spec 25629 5 25642
= 184 25611
imp 25644 89
all 25645
imp 25646 89
+ 25616 17
= 324 25648
imp 25649 89
all 25650
imp 25651 89
imp 25652 89
imp 25647 25653
imp 25654 89
* 361 324
s 25656
= 7 25657
imp 25658 89
all 25659
imp 25660 89
* 1 25657
+ 25662 5
= 353 25663
imp 25664 89
all 25665
imp 25666 89
imp 25667 89
imp 25661 25668
imp 25669 89
* 361 401
s 25671
= 184 25672
imp 25673 89
all 25674
imp 25675 89
* 1 25672
+ 25677 17
= 363 25678
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
imp 25676 25683
imp 25684 89
= 7 25672
imp 25686 89
all 25687
imp 25688 89
+ 25677 5
= 363 25690
imp 25691 89
all 25692
imp 25693 89
imp 25694 89
imp 25689 25695
imp 25696 89
imp 25697 119
imp 25685 25698
* 322 363
s 25700
= 184 25701
imp 25702 89
all 25703
imp 25704 89
* 1 25701
+ 25706 17
= 324 25707
imp 25708 89
all 25709
imp 25710 89
imp 25711 89
imp 25705 25712
imp 25713 89
= 7 25701
imp 25715 89
all 25716
imp 25717 89
+ 25706 5
= 324 25719
imp 25720 89
all 25721
imp 25722 89
imp 25723 89
imp 25718 25724
imp 25725 89
imp 25726 119
imp 25714 25727
all 25728
* 399 324
s 25730
= 184 25731
imp 25732 89
all 25733
imp 25734 89
* 1 25731
+ 25736 17
= 353 25737
imp 25738 89
all 25739
imp 25740 89
imp 25741 89
imp 25735 25742
imp 25743 89
= 7 25731
imp 25745 89
all 25746
imp 25747 89
+ 25736 5
= 353 25749
imp 25750 89
all 25751
imp 25752 89
imp 25753 89
imp 25748 25754
imp 25755 89
imp 25756 119
imp 25744 25757
all 25758
all 25759
= 279 707
imp 25761 89
all 25762
imp 25763 89
imp 25764 89
imp 705 25765
imp 25766 89
= 279 854
imp 25768 89
all 25769
imp 25770 89
imp 25771 89
imp 853 25772
imp 25773 89
imp 25774 119
imp 25767 25775
all 25776
all 25777
all 25778
spec 867 260 3637
spec 25779 142 25780
spec 25760 17 25781
spec 25729 1 25782
spec 25699 5 25783
imp 25670 25697
imp 1592 25785
imp 919 16605
all 25787
spec 25788 17 3637
spec 25786 1 25789
mp 1926 25790 3637
mp 25624 25791 3637
mp 14745 25784 25792
mp 14919 25793 3637
subst 25670 1 5 25794 3637
mp 25655 3637 25795
intro 25796
gen 25797
mp 25626 25643 25798
intro 25799
dne 25800
intro 25801
intro 25802
intro 25803
gen 25804
gen 25805
gen 25806
gen 25807
gen 25808
gen 25809
gen 25810
mp 991 25609 25811
intro 25812
imp 613 534
imp 495 25814
all 25815
+ 260 17
+ 25817 1
= 25818 5
imp 25819 89
all 25820
imp 25821 89
imp 25822 89
imp 25816 25823
imp 25824 89
imp 25825 89
imp 495 25826
imp 25827 89
imp 25828 89
all 25829
+ 1786 1
= 25831 5
imp 25832 89
all 25833
imp 25834 89
imp 25835 89
imp 537 25836
imp 25837 89
imp 25838 89
imp 495 25839
imp 25840 89
imp 25841 89
all 25842
imp 25843 89
spec 547 128 3637
spec 25844 5 25845
imp 966 298
imp 1387 25847
all 25848
all 25849
imp 25850 89
imp 1440 25851
imp 25852 89
imp 25853 89
all 25854
imp 25855 89
imp 25856 89
all 25857
imp 25858 89
imp 934 887
imp 919 25860
all 25861
all 25862
imp 25863 89
all 25864
imp 4270 534
imp 495 25866
all 25867
imp 966 887
imp 1387 25869
all 25870
all 25871
imp 25872 89
all 25873
imp 25874 89
imp 7169 25875
imp 25868 25876
imp 495 25877
imp 16604 887
imp 756 25879
all 25880
all 25881
imp 25882 89
all 25883
imp 25884 89
imp 11898 25885
imp 537 25886
imp 495 25887
all 25888
= 1054 764
imp 25890 89
all 25891
imp 25892 89
imp 25893 89
imp 762 25894
imp 25895 89
imp 25896 887
imp 756 25897
all 25898
all 25899
imp 25900 89
all 25901
imp 25902 89
imp 14790 25903
imp 537 25904
imp 495 25905
all 25906
all 25907
spec 900 142 3637
spec 25908 127 25909
spec 25889 17 25910
spec 25878 1 25911
mp 495 25912 3637
mp 25816 25913 3637
= 2689 25817
imp 25915 89
all 25916
imp 25917 89
= 1123 1786
imp 25919 89
all 25920
imp 25921 89
imp 25835 7169
imp 25922 25923
imp 123 11898
imp 11834 25925
all 25926
spec 140 142 3637
spec 25927 6778 25928
spec 25924 1 25929
= 6778 6778
spec 25916 5 3637
refl 6778
law 25933
mp 25931 25932 25934
intro 25935
mp 25918 25930 25936
mp 25822 25937 3637
mp 6048 25914 25938
imp 16604 298
imp 395 25940
all 25941
all 25942
imp 25943 89
imp 6380 25944
imp 25945 89
imp 25946 89
all 25947
imp 25948 89
imp 25949 89
all 25950
imp 25951 89
= 362 25249
imp 25953 89
all 25954
imp 25955 89
* 1 25249
+ 25957 142
= 5 25958
imp 25959 89
all 25960
imp 25961 89
imp 25962 89
imp 25956 25963
imp 25964 89
= 142 16261
imp 25966 89
all 25967
imp 25968 89
imp 25969 89
imp 16259 25970
imp 25971 89
= 127 16261
imp 25973 89
all 25974
imp 25975 89
imp 25976 89
imp 16259 25977
imp 25978 89
imp 25972 25979
imp 1387 25980
all 25981
all 25982
imp 25983 89
imp 25965 25984
imp 25985 89
imp 25986 89
all 25987
imp 4270 661
imp 495 25989
all 25990
imp 8985 742
imp 495 25992
all 25993
* 402 142
s 25995
= 184 25996
imp 25997 89
all 25998
imp 25999 89
* 1 25996
+ 26001 17
= 5 26002
imp 26003 89
all 26004
imp 26005 89
imp 26006 89
imp 26000 26007
imp 26008 89
= 260 764
imp 26010 89
all 26011
imp 26012 89
imp 26013 89
imp 762 26014
imp 26015 89
imp 26016 778
imp 395 26017
all 26018
all 26019
imp 26020 89
imp 26009 26021
imp 26022 89
imp 26023 89
all 26024
imp 26025 89
imp 530 26026
imp 25994 26027
imp 738 26028
imp 530 617
imp 495 26030
all 26031
= 5 14912
imp 26033 89
all 26034
imp 26035 89
imp 26036 89
imp 14911 26037
imp 26038 89
= 401 927
imp 26040 89
all 26041
imp 26042 89
imp 26043 89
imp 925 26044
imp 26045 89
= 127 927
imp 26047 89
all 26048
imp 26049 89
imp 26050 89
imp 925 26051
imp 26052 89
imp 26046 26053
imp 756 26054
all 26055
all 26056
imp 26057 89
imp 26039 26058
imp 26059 89
imp 26060 89
all 26061
imp 26062 89
imp 613 26063
imp 26032 26064
imp 609 26065
all 26066
spec 794 1 3637
spec 793 5 26068
spec 26067 127 26069
spec 26029 17 26070
mp 491 26071 3637
mp 25991 26072 3637
= 25831 17
imp 26074 89
all 26075
imp 26076 89
= 128 1786
imp 26078 89
all 26079
imp 26080 89
= 143 4971
imp 26082 89
all 26083
imp 26084 89
+ 4971 1
= 26086 5
imp 26087 89
all 26088
imp 26089 89
imp 26090 872
imp 26085 26091
spec 11351 25817 11352
spec 26092 5 26093
+ 17 260
= 26095 25817
spec 26079 260 3637
spec 10165 260 10166
mp 26096 26097 26098
intro 26099
mp 26081 26094 26100
mp 26077 26101 3637
mp 132 26073 26102
= 4657 366
imp 26104 89
all 26105
imp 26106 89
+ 371 401
= 17 26108
imp 26109 89
all 26110
imp 26111 89
imp 26112 89
imp 26107 26113
imp 26114 89
imp 16627 298
imp 357 26116
all 26117
all 26118
imp 26119 89
imp 26115 26120
imp 26121 89
imp 26122 89
all 26123
imp 26124 89
imp 26125 89
all 26126
imp 26127 89
spec 26126 1 3637
imp 966 25979
imp 1387 26130
all 26131
all 26132
imp 26133 89
imp 25965 26134
imp 26135 89
spec 25947 17 3637
mp 25965 3637 3637
= 260 16536
imp 26139 89
all 26140
imp 26141 89
imp 26142 89
imp 16534 26143
imp 26144 89
= 142 16536
imp 26146 89
all 26147
imp 26148 89
imp 26149 89
imp 16534 26150
imp 26151 89
imp 26145 26152
imp 8773 26153
= 260 927
imp 26155 89
all 26156
imp 26157 89
imp 26158 89
imp 925 26159
imp 26160 89
imp 26046 26161
imp 357 26162
all 26163
spec 26164 5 3637
spec 26154 1 26165
mp 1387 26166 3637
* 399 353
s 26168
= 7 26169
imp 26170 89
all 26171
imp 26172 89
* 1 26169
+ 26174 5
= 279 26175
imp 26176 89
all 26177
imp 26178 89
imp 26179 89
imp 26173 26180
imp 26181 89
imp 26182 26145
imp 8773 26183
imp 16627 26046
imp 357 26185
all 26186
spec 26187 5 3637
spec 26184 1 26188
mp 1387 26189 3637
mp 966 26190 3637
mp 25972 26167 26191
intro 26192
intro 26193
gen 26194
gen 26195
mp 26133 26138 26196
intro 26197
mp 26136 26137 26198
intro 26199
mp 25949 26129 26200
intro 26201
intro 26202
mp 25983 3637 3637
intro 26204
intro 26205
mp 25985 3637 26206
intro 26207
dne 26208
mp 25983 26203 26209
intro 26210
intro 26138
intro 26212
mp 25985 3637 26213
intro 26214
dne 26215
mp 25965 26211 26216
intro 26217
mp 25986 26218 3637
mp 26128 3637 26219
intro 26220
gen 26221
mp 25988 26103 26222
intro 26223
dne 26224
mp 25952 3637 26225
intro 26226
gen 26227
mp 25865 25939 26228
intro 26229
dne 26230
intro 26231
mp 25822 3637 3637
intro 26233
intro 26234
mp 25824 3637 26235
intro 26236
dne 26237
mp 25822 26232 26238
intro 26239
mp 25816 3637 3637
intro 26241
intro 26242
mp 25824 3637 26243
intro 26244
dne 26245
mp 25816 26240 26246
intro 26247
mp 25825 3637 3637
intro 26249
intro 26250
mp 25827 3637 26251
intro 26252
dne 26253
mp 25825 26248 26254
intro 26255
mp 495 3637 3637
intro 26257
intro 26258
mp 25827 3637 26259
intro 26260
dne 26261
mp 495 26256 26262
intro 26263
mp 25828 26264 3637
mp 25859 3637 26265
intro 26266
gen 26267
mp 25830 25846 26268
intro 26269
dne 26270
gen 26271
gen 26272
gen 26273
gen 26274
mp 951 25813 26275
intro 26276
imp 934 25979
imp 3244 26278
all 26279
all 26280
imp 26281 89
all 26282
imp 26283 89
imp 530 26284
all 26285
spec 26285 5 3637
mp 7944 26287 7970
intro 26288
= 184 361
imp 26290 89
all 26291
imp 26292 89
imp 26293 26278
all 26294
all 26295
imp 26296 89
all 26297
imp 26298 89
imp 668 26299
imp 26285 26300
all 26301
imp 466 888
all 26303
all 26304
imp 26305 89
all 26306
imp 26307 89
imp 17573 26308
ind 26285
= 0 291
imp 26311 89
all 26312
imp 26313 89
imp 26314 89
imp 289 26315
imp 26316 89
imp 16268 26317
imp 466 26318
all 26319
all 26320
spec 26306 0 3637
mp 26321 26322 17591
intro 26323
intro 26324
mp 26309 26310 26325
mp 530 3637 3637
imp 966 778
imp 6981 26328
all 26329
all 26330
imp 26331 89
all 26332
imp 26333 89
imp 16543 89
all 26335
imp 934 89
all 26337
imp 26338 89
= 353 291
imp 26340 89
all 26341
imp 26342 89
imp 26343 89
imp 289 26344
imp 26345 89
imp 26346 89
all 26347
imp 26348 89
all 26349
spec 585 260 3637
spec 26350 142 26351
spec 26339 5 26352
imp 16604 26053
imp 1010 26354
all 26355
all 26356
imp 26357 89
all 26358
imp 26359 89
* 361 260
s 26361
= 184 26362
imp 26363 89
all 26364
imp 26365 89
* 1 26362
+ 26367 17
= 5 26368
imp 26369 89
all 26370
imp 26371 89
imp 26372 89
imp 26366 26373
imp 26374 89
imp 26161 26053
imp 919 26376
all 26377
all 26378
imp 26379 89
imp 26375 26380
imp 26381 89
imp 26382 89
all 26383
imp 4270 3295
imp 495 26385
all 26386
* 322 401
s 26388
= 184 26389
imp 26390 89
all 26391
imp 26392 89
* 1 26389
+ 26394 17
= 5 26395
imp 26396 89
all 26397
imp 26398 89
imp 26399 89
imp 26393 26400
imp 26401 89
= 401 959
imp 26403 89
all 26404
imp 26405 89
imp 26406 89
imp 957 26407
imp 26408 89
= 127 959
imp 26410 89
all 26411
imp 26412 89
imp 26413 89
imp 957 26414
imp 26415 89
imp 26409 26416
imp 1387 26417
all 26418
all 26419
imp 26420 89
imp 26402 26421
imp 26422 89
imp 26423 89
all 26424
imp 26425 89
imp 4270 26426
imp 26387 26427
imp 6032 26428
imp 530 3854
imp 495 26430
all 26431
= 5 25648
imp 26433 89
all 26434
imp 26435 89
imp 26436 89
imp 25647 26437
imp 26438 89
= 363 16597
imp 26440 89
all 26441
imp 26442 89
imp 26443 89
imp 16595 26444
imp 26445 89
= 127 16597
imp 26447 89
all 26448
imp 26449 89
imp 26450 89
imp 16595 26451
imp 26452 89
imp 26446 26453
imp 756 26454
all 26455
all 26456
imp 26457 89
imp 26439 26458
imp 26459 89
imp 26460 89
all 26461
imp 26462 89
imp 8985 26463
imp 26432 26464
imp 8151 26465
all 26466
= 324 764
imp 26468 89
all 26469
imp 26470 89
imp 26471 89
imp 762 26472
imp 26473 89
imp 26474 778
imp 756 26475
all 26476
all 26477
imp 26478 89
imp 752 26479
imp 26480 89
imp 26481 89
all 26482
imp 26483 89
imp 530 26484
imp 745 26485
imp 738 26486
all 26487
all 26488
spec 794 5 3637
spec 26489 127 26490
spec 26467 17 26491
spec 26429 1 26492
mp 609 26493 3637
= 8 363
imp 26495 89
all 26496
imp 26497 89
imp 26498 3295
imp 495 26499
spec 26500 1 3637
mp 495 26501 3637
imp 6048 123
imp 8046 26503
spec 140 1 3637
spec 139 127 26505
spec 26504 260 26506
mp 613 26507 3637
mp 18149 26508 3637
mp 8985 26502 26509
intro 26510
intro 26511
gen 26512
mp 620 26494 26513
= 3862 142
imp 26515 89
all 26516
imp 26517 89
imp 14790 123
imp 16744 26519
spec 139 401 26505
spec 26520 127 26521
* 361 363
s 26523
= 7 26524
imp 26525 89
all 26526
imp 26527 89
* 1 26524
+ 26529 5
= 324 26530
imp 26531 89
all 26532
imp 26533 89
imp 26534 89
imp 26528 26535
imp 26536 89
= 8 324
imp 26538 89
all 26539
imp 26540 89
imp 26537 26541
imp 966 4641
all 26543
= 8 279
imp 26545 89
all 26546
imp 26547 89
imp 25636 26548
all 26549
all 26550
spec 799 401 3637
spec 26551 260 26552
spec 26544 17 26553
spec 26542 1 26554
mp 16543 26555 3637
mp 26498 26522 26556
mp 26518 26557 3637
mp 613 26514 26558
imp 16627 26416
imp 7101 26560
all 26561
all 26562
imp 26563 89
all 26564
imp 26565 89
spec 26564 1 3637
= 5 260
imp 26568 89
= 400 363
imp 26570 89
all 26571
imp 26572 89
= 401 25749
imp 26574 89
all 26575
imp 26576 89
imp 26577 89
imp 25748 26578
imp 26579 89
= 142 25749
imp 26581 89
all 26582
imp 26583 89
imp 26584 89
imp 25748 26585
imp 26586 89
imp 26580 26587
imp 26573 26588
= 260 16597
imp 26590 89
all 26591
imp 26592 89
imp 26593 89
imp 16595 26594
imp 26595 89
imp 26446 26596
imp 395 26597
all 26598
spec 26599 5 3637
spec 26589 1 26600
mp 919 26601 3637
* 399 279
s 26603
= 7 26604
imp 26605 89
all 26606
imp 26607 89
* 1 26604
+ 26609 5
= 1054 26610
imp 26611 89
all 26612
imp 26613 89
imp 26614 89
imp 26608 26615
imp 26616 89
imp 26617 26580
imp 26573 26618
imp 16651 26446
imp 395 26620
all 26621
spec 26622 5 3637
spec 26619 1 26623
mp 919 26624 3637
mp 16604 26625 3637
mp 26161 26602 26626
intro 26627
spec 16746 260 16747
spec 16186 260 16187
mp 1010 26630 3637
mp 5761 26629 26631
mp 26569 26632 3637
mp 919 26628 26633
mp 26053 3637 26634
intro 26635
* 6 324
s 26637
= 184 26638
imp 26639 89
all 26640
imp 26641 89
* 1 26638
+ 26643 17
= 142 26644
imp 26645 89
all 26646
imp 26647 89
imp 26648 89
imp 26642 26649
imp 26650 89
subst 2321 5 260 3637 6726
* 402 353
s 26653
= 7 26654
imp 26655 89
all 26656
imp 26657 89
* 1 26654
+ 26659 5
= 279 26660
imp 26661 89
all 26662
imp 26663 89
imp 26664 89
imp 26658 26665
imp 26666 89
* 364 324
s 26668
= 7 26669
imp 26670 89
all 26671
imp 26672 89
* 1 26669
+ 26674 5
= 142 26675
imp 26676 89
all 26677
imp 26678 89
imp 26679 89
imp 26673 26680
imp 26681 89
= 362 26654
imp 26683 89
all 26684
imp 26685 89
+ 26659 142
= 279 26687
imp 26688 89
all 26689
imp 26690 89
imp 26691 89
imp 26686 26692
imp 26693 89
* 364 279
s 26695
= 323 26696
imp 26697 89
all 26698
imp 26699 89
* 1 26696
+ 26701 260
= 1054 26702
imp 26703 89
all 26704
imp 26705 89
imp 26706 89
imp 26700 26707
imp 26708 89
= 7 26696
imp 26710 89
all 26711
imp 26712 89
+ 26701 5
= 1054 26714
imp 26715 89
all 26716
imp 26717 89
imp 26718 89
imp 26713 26719
imp 26720 89
imp 26721 4706
imp 26709 26722
* 325 1054
s 26724
= 184 26725
imp 26726 89
all 26727
imp 26728 89
* 1 26725
+ 26730 17
= 1175 26731
imp 26732 89
all 26733
imp 26734 89
imp 26735 89
imp 26729 26736
imp 26737 89
= 7 26725
imp 26739 89
all 26740
imp 26741 89
+ 26730 5
= 1175 26743
imp 26744 89
all 26745
imp 26746 89
imp 26747 89
imp 26742 26748
imp 26749 89
imp 26750 119
imp 26738 26751
all 26752
* 399 1175
s 26754
= 184 26755
imp 26756 89
all 26757
imp 26758 89
* 1 26755
+ 26760 17
= 1138 26761
imp 26762 89
all 26763
imp 26764 89
imp 26765 89
imp 26759 26766
imp 26767 89
= 7 26755
imp 26769 89
all 26770
imp 26771 89
+ 26760 5
= 1138 26773
imp 26774 89
all 26775
imp 26776 89
imp 26777 89
imp 26772 26778
imp 26779 89
imp 26780 119
imp 26768 26781
all 26782
all 26783
= 1167 707
imp 26785 89
all 26786
imp 26787 89
imp 26788 89
imp 705 26789
imp 26790 89
= 1167 854
imp 26792 89
all 26793
imp 26794 89
imp 26795 89
imp 853 26796
imp 26797 89
imp 26798 119
imp 26791 26799
all 26800
all 26801
all 26802
spec 867 353 3637
spec 26803 324 26804
spec 26784 260 26805
spec 26753 127 26806
spec 26723 1 26807
mp 26694 26808 3637
mp 26667 26809 3637
subst 26682 127 1 26810 3637
intro 26811
* 6 279
s 26813
= 184 26814
imp 26815 89
all 26816
imp 26817 89
* 1 26814
+ 26819 17
= 1054 26820
imp 26821 89
all 26822
imp 26823 89
imp 26824 89
imp 26818 26825
imp 26826 89
subst 3855 260 5 26652 24226
subst 26827 5 260 26828 3637
mp 26667 26812 26829
subst 26651 260 5 26652 26830
mp 26053 3637 26831
intro 26832
mp 26569 26636 26833
intro 26834
dne 26835
intro 26836
intro 26837
gen 26838
gen 26839
mp 26357 26567 26840
intro 26841
intro 26842
mp 26379 3637 3637
intro 26844
intro 26845
mp 26381 3637 26846
intro 26847
dne 26848
mp 26379 26843 26849
intro 26850
mp 26375 3637 3637
intro 26852
intro 26853
mp 26381 3637 26854
intro 26855
dne 26856
mp 26375 26851 26857
intro 26858
mp 26382 26859 3637
mp 26566 3637 26860
intro 26861
gen 26862
mp 26384 26559 26863
intro 26864
dne 26865
mp 26360 3637 26866
intro 26867
gen 26868
mp 26336 26353 26869
intro 26870
dne 26871
mp 26334 3637 26872
intro 26873
gen 26874
mp 26283 26327 26875
intro 26876
dne 26877
intro 26878
= 25 183
imp 26880 89
all 26881
imp 26882 89
imp 201 123
imp 26883 26884
spec 139 208 26505
spec 26885 17 26886
spec 117 1 3637
mp 117 26887 26888
mp 668 26889 3637
mp 530 26879 26890
intro 26891
intro 26892
gen 26893
mp 26302 26326 26894
mp 26286 26289 26895
intro 26896
intro 26897
intro 26898
gen 26899
gen 26900
gen 26901
gen 26902
mp 901 26277 26903
intro 26904
+ 715 5
= 26906 260
imp 26907 89
all 26908
imp 26909 89
imp 26910 89
imp 853 26911
imp 26912 89
+ 715 17
= 26914 260
imp 26915 89
all 26916
imp 26917 89
imp 26918 89
imp 705 26919
imp 26920 89
= 400 26362
imp 26922 89
all 26923
imp 26924 89
* 26362 1
+ 26926 127
= 26927 401
imp 26928 89
all 26929
imp 26930 89
imp 26931 89
imp 26925 26932
imp 26933 89
= 7 26362
imp 26935 89
all 26936
imp 26937 89
+ 26926 5
= 26939 401
imp 26940 89
all 26941
imp 26942 89
imp 26943 89
imp 26938 26944
imp 26945 89
imp 26946 3202
imp 26934 26947
* 26389 1
+ 26949 17
= 26950 363
imp 26951 89
all 26952
imp 26953 89
imp 26954 89
imp 26393 26955
imp 26956 89
= 7 26389
imp 26958 89
all 26959
imp 26960 89
+ 26949 5
= 26962 363
imp 26963 89
all 26964
imp 26965 89
imp 26966 89
imp 26961 26967
imp 26968 89
imp 26969 119
imp 26957 26970
all 26971
= 824 324
imp 26973 89
all 26974
imp 26975 89
imp 26976 89
imp 823 26977
imp 26978 89
= 554 324
imp 26980 89
all 26981
imp 26982 89
imp 26983 89
imp 552 26984
imp 26985 89
imp 26986 119
imp 26979 26987
all 26988
all 26989
spec 843 142 3637
spec 26990 284 26991
spec 26972 5 26992
spec 26948 1 26993
+ 26367 5
= 401 26995
imp 26996 89
all 26997
imp 26998 89
imp 26999 89
imp 26938 27000
imp 27001 89
imp 27002 26946
* 758 1
+ 27004 5
= 27005 363
imp 27006 89
all 27007
imp 27008 89
imp 27009 89
imp 762 27010
imp 27011 89
imp 771 27012
all 27013
= 324 291
imp 27015 89
all 27016
imp 27017 89
imp 27018 89
imp 289 27019
imp 27020 89
= 568 324
imp 27022 89
all 27023
imp 27024 89
imp 27025 89
imp 289 27026
imp 27027 89
imp 27021 27028
all 27029
all 27030
spec 848 142 3637
spec 27031 127 27032
spec 27014 17 27033
spec 27003 5 27034
mp 714 27035 3637
mp 26921 26994 27036
spec 27003 1 27034
mp 861 27038 3637
mp 26913 27037 27039
intro 27040
intro 27041
gen 27042
gen 27043
gen 27044
gen 27045
gen 27046
mp 868 26905 27047
intro 27048
mp 289 3637 3637
intro 27050
intro 27051
mp 297 3637 27052
intro 27053
dne 27054
mp 289 3637 27055
mp 295 3637 3637
intro 27057
intro 27058
mp 297 3637 27059
intro 27060
dne 27061
spec 26916 1 3637
* 673 5
+ 27064 17
= 27065 1
subst 3466 142 291 3637 9103
= 27065 42
= 715 706
spec 66 285 3637
spec 27069 1 27070
refl 568
law 27072
subst 27068 567 290 27071 27073
subst 27066 291 142 27067 27074
mp 569 27063 27075
intro 27076
mp 26918 3637 27077
intro 27078
gen 27079
mp 294 27062 27080
intro 27081
dne 27082
mp 572 27056 27083
intro 27084
intro 27085
gen 27086
gen 27087
gen 27088
gen 27089
mp 849 27049 27090
intro 27091
imp 810 89
all 27093
+ 805 17
= 806 27095
= 6628 10164
imp 27097 19912
spec 9095 17 9096
spec 27098 805 27099
+ 7220 142
= 27101 1
+ 20640 127
+ 7220 127
= 27103 27104
= 400 322
imp 27106 89
all 27107
imp 27108 89
+ 1391 127
= 27110 401
+ 20640 142
= 27112 401
imp 27113 219
imp 27111 27114
imp 18207 27115
+ 403 142
= 27117 363
+ 22056 260
= 27119 363
imp 27120 219
imp 27118 27121
imp 18336 27122
all 27123
= 4657 325
imp 27125 89
all 27126
imp 27127 89
+ 365 260
= 27129 324
+ 21971 17
= 27131 324
imp 27132 219
imp 27130 27133
imp 27128 27134
all 27135
all 27136
+ 326 127
= 27138 353
* 325 1
+ 27140 17
= 27141 353
imp 27142 219
imp 27139 27143
imp 19174 27144
all 27145
all 27146
all 27147
all 9026
spec 818 260 3637
spec 27149 142 27150
spec 27148 17 27151
spec 27137 127 27152
spec 27124 1 27153
spec 27116 5 27154
mp 27109 27155 3637
mp 810 27156 3637
mp 807 27157 3637
mp 123 11265 27158
= 27101 401
= 27103 401
imp 27161 530
imp 27160 27162
imp 18818 27163
+ 403 260
= 27165 363
+ 22056 142
= 27167 363
imp 27168 219
imp 27166 27169
imp 18947 27170
all 27171
+ 365 401
= 27173 324
imp 27174 27133
imp 19071 27175
all 27176
all 27177
spec 27148 127 27151
spec 27178 17 27179
spec 27172 5 27180
spec 27164 1 27181
mp 804 27182 3637
mp 807 27183 3637
mp 810 27184 3637
mp 219 27159 27185
subst 2321 5 1 27186 6726
subst 2937 1 5 27187 4049
refl 27095
law 27189
subst 27105 5 1 27188 27190
= 1 27110
refl 809
law 27193
subst 27192 809 260 3637 27194
subst 24214 809 27095 27191 27195
subst 27102 260 27095 27196 3637
mp 27096 27100 27197
mp 14496 3637 27198
intro 27199
gen 27200
mp 27094 3637 27201
intro 27202
dne 27203
mp 37 3637 27204
intro 27205
gen 27206
mp 827 3637 27207
intro 27208
dne 27209
intro 27210
mp 835 3637 3637
intro 27212
intro 27213
mp 837 3637 27214
intro 27215
dne 27216
mp 835 27211 27217
intro 27218
mp 552 3637 3637
intro 27220
intro 27221
mp 837 3637 27222
intro 27223
dne 27224
mp 552 27219 27225
intro 27226
mp 838 27227 3637
intro 27228
mp 828 3637 3637
intro 27230
intro 27231
mp 830 3637 27232
intro 27233
dne 27234
mp 828 27229 27235
intro 27236
intro 11161
intro 27238
mp 830 3637 27239
intro 27240
dne 27241
mp 823 27237 27242
intro 27243
mp 831 27244 3637
intro 27245
intro 27246
gen 27247
gen 27248
gen 27249
gen 27250
mp 844 27092 27251
intro 27252
s 27101
+ 27254 1
= 27255 27101
imp 27256 89
all 27257
imp 27258 89
spec 196 806 3637
+ 27110 1
= 27261 27101
imp 27262 89
all 27263
imp 27264 89
= 27255 27110
imp 27266 89
all 27267
imp 27268 89
+ 14957 260
s 27270
+ 27271 1
+ 17362 142
= 27272 27273
imp 27274 89
all 27275
imp 27276 89
+ 27273 1
= 27278 5
imp 27279 89
all 27280
imp 27281 89
= 27272 5
imp 27283 89
all 27284
imp 27285 89
imp 27282 27286
imp 27277 27287
* 364 142
+ 27289 401
s 27290
+ 27291 1
= 27292 17
imp 27293 89
all 27294
imp 27295 89
= 27292 5
imp 27297 89
all 27298
imp 27299 89
imp 123 27300
imp 27296 27301
all 27302
s 806
spec 140 27304 3637
spec 27303 809 27305
spec 27288 806 27306
+ 7220 322
+ 27308 1
= 27309 27110
imp 27310 89
all 27311
imp 27312 89
= 27255 27308
imp 27314 89
all 27315
imp 27316 89
+ 14957 402
= 27272 27318
imp 27319 89
all 27320
imp 27321 89
+ 27318 1
= 27323 5
imp 27324 89
all 27325
imp 27326 89
imp 27327 27286
imp 27322 27328
+ 805 361
spec 27303 27330 27305
spec 27329 809 27331
+ 7220 361
+ 27333 1
= 27334 27308
imp 27335 89
all 27336
imp 27337 89
= 27255 27333
imp 27339 89
all 27340
imp 27341 89
+ 14957 322
= 27272 27343
imp 27344 89
all 27345
imp 27346 89
+ 27343 1
= 27348 5
imp 27349 89
all 27350
imp 27351 89
imp 27352 27286
imp 27347 27353
+ 805 399
spec 27303 27355 27305
spec 27354 27330 27356
= 27304 27355
= 27254 1
imp 27359 27286
spec 125 27304 3637
spec 27360 27355 27361
= 1 27333
addS 805 127
law 27364
refl 27355
law 27366
subst 27363 27355 27304 27365 27367
mp 27358 27362 27368
mp 27342 27357 27369
+ 7220 1
= 27371 7220
imp 27372 89
all 27373
imp 27374 89
+ 14957 1
= 27376 14957
imp 27377 89
all 27378
imp 27379 89
+ 14957 5
= 27348 27381
imp 27382 89
all 27383
imp 27384 89
imp 4265 27385
imp 27380 27386
+ 27289 1
= 27388 27289
imp 27389 89
all 27390
imp 27391 89
+ 27289 17
+ 27393 1
+ 27289 5
= 27394 27395
imp 27396 89
all 27397
imp 27398 89
imp 123 27399
imp 27392 27400
all 27401
+ 16917 1
= 27403 127
imp 27404 89
all 27405
imp 27406 89
+ 16917 17
+ 27408 1
= 27409 150
imp 27410 89
all 27411
imp 27412 89
imp 123 27413
imp 27407 27414
all 27415
all 27416
spec 159 805 3637
spec 27417 805 27418
spec 27402 399 27419
spec 27387 361 27420
spec 107 805 3637
mp 27375 27421 27422
mp 804 27423 3637
mp 27338 27370 27424
mp 27317 27332 27425
+ 1391 1
= 27427 27110
imp 27428 89
all 27429
imp 27430 89
= 27309 1391
imp 27432 89
all 27433
imp 27434 89
= 27323 17362
imp 27436 89
all 27437
imp 27438 89
= 17363 5
imp 27440 89
all 27441
imp 27442 89
imp 27443 27327
imp 27439 27444
+ 27289 364
+ 27446 1
= 27447 17
imp 27448 89
all 27449
imp 27450 89
= 27447 5
imp 27452 89
all 27453
imp 27454 89
imp 123 27455
imp 27451 27456
all 27457
spec 140 27330 3637
spec 27458 808 27459
spec 27445 809 27460
* 322 183
+ 27462 1
= 27463 1391
imp 27464 89
all 27465
imp 27466 89
= 27309 27462
imp 27468 89
all 27469
imp 27470 89
* 402 399
= 27323 27472
imp 27473 89
all 27474
imp 27475 89
+ 27472 1
= 27477 5
imp 27478 89
all 27479
imp 27480 89
imp 27481 27327
imp 27476 27482
* 361 6
spec 27458 27484 27459
spec 27483 808 27485
= 27330 27484
= 27308 1
imp 27488 27327
spec 125 27330 3637
spec 27489 27484 27490
= 1 27462
mulS 361 5
law 27493
refl 27484
law 27495
subst 27492 27484 27330 27494 27496
mp 27487 27491 27497
mp 27471 27486 27498
= 27477 403
imp 27500 89
all 27501
imp 27502 89
imp 8067 27503
imp 14956 27504
= 1116 364
imp 27506 89
all 27507
imp 27508 89
= 17372 365
imp 27510 89
all 27511
imp 27512 89
imp 123 27513
imp 27509 27514
all 27515
* 325 17
+ 27517 1
= 27518 163
imp 27519 89
all 27520
imp 27521 89
imp 123 27522
imp 18403 27523
all 27524
all 27525
spec 172 361 3637
spec 27526 361 27527
spec 27516 6 27528
spec 27505 1 27529
mp 14952 27530 14990
mp 201 27531 3637
mp 27467 27499 27532
mp 27435 27461 27533
= 809 809
spec 27429 17 3637
mp 27535 27536 27194
intro 27537
mp 27431 27534 27538
mp 27313 27426 27539
mp 27269 27307 27540
= 809 806
= 27110 1
imp 27543 27282
spec 125 809 3637
spec 27544 806 27545
= 1 27101
refl 806
law 27548
subst 27547 806 260 3637 27549
subst 27543 260 806 27550 3637
mp 27542 27546 27551
mp 27265 27541 27552
mp 27259 27260 27553
intro 27554
imp 219 89
spec 251 1 3637
spec 250 5 27557
mp 27556 27558 3637
mp 201 27555 27559
intro 27560
dne 27561
intro 27562
intro 27563
intro 27564
gen 27565
gen 27566
gen 27567
gen 27568
gen 27569
gen 27570
mp 819 27253 27571
intro 27572
+ 5 290
= 27574 142
spec 8044 290 3637
* 5 673
+ 17 27577
= 27578 1
spec 6696 290 6697
subst 27579 291 142 27067 27580
mp 27575 27576 27581
intro 27582
mp 8046 3637 27583
intro 27584
gen 27585
mp 294 27062 27586
intro 27587
dne 27588
intro 27589
gen 27590
gen 27591
gen 27592
gen 27593
mp 800 27573 27594
intro 27595
s 9050
* 27597 1
* 26362 17
s 27599
= 27598 27600
imp 27601 89
all 27602
imp 27603 89
imp 3155 27604
all 27605
imp 27606 89
all 27607
imp 219 617
imp 495 27609
all 27610
* 6 401
s 27612
* 27613 1
* 16530 17
s 27615
= 27614 27616
imp 27617 89
all 27618
imp 27619 89
imp 668 27620
all 27621
imp 27622 89
all 27623
imp 27624 89
imp 27611 27625
imp 609 27626
spec 687 17 3637
spec 27627 5 27628
mp 738 27629 3637
mp 745 27630 3637
+ 26367 127
= 5 27632
imp 27633 89
all 27634
imp 27635 89
imp 27636 89
imp 26925 27637
imp 27638 89
imp 934 26053
imp 919 27640
all 27641
all 27642
imp 27643 89
imp 27639 27644
imp 27645 89
imp 27646 89
all 27647
imp 27648 89
s 27064
* 672 260
+ 27651 17
* 27650 27652
+ 260 27653
= 27654 707
imp 27655 89
all 27656
imp 27657 89
imp 27658 89
imp 705 27659
imp 27660 89
* 26389 127
s 27662
* 26388 363
+ 27664 142
* 27663 27665
+ 363 27666
= 27667 764
imp 27668 89
all 27669
imp 27670 89
imp 27671 89
imp 762 27672
imp 27673 89
imp 771 27674
imp 756 27675
all 27676
all 27677
imp 27678 89
imp 27661 27679
imp 27680 89
s 567
* 284 142
+ 27683 5
* 27682 27684
+ 142 27685
spec 27647 27686 3637
= 25 672
imp 27688 89
all 27689
imp 27690 89
imp 136 16185
spec 190 5 3637
spec 27692 284 27693
= 143 672
imp 27695 89
all 27696
imp 27697 89
imp 6048 136
imp 8977 27699
imp 123 872
imp 2674 27701
all 27702
spec 140 5 3637
spec 27703 127 27704
spec 27700 284 27705
mp 7964 27706 3637
+ 16433 1
= 27708 672
imp 27709 89
all 27710
imp 27711 89
= 143 16433
imp 27713 89
all 27714
imp 27715 89
* 51 260
= 2689 27717
imp 27718 89
all 27719
imp 27720 89
+ 27717 1
= 27722 5
imp 27723 89
all 27724
imp 27725 89
imp 27726 6048
imp 27721 27727
spec 7172 15084 7173
spec 27728 284 27729
= 127 15084
spec 10740 15084 10741
= 1 16433
spec 56 127 3637
refl 15084
law 27735
subst 27733 15084 127 27734 27736
mp 27731 27732 27737
mp 27716 27730 27738
= 27722 805
imp 27740 89
all 27741
imp 27742 89
imp 6048 27743
imp 8933 27744
= 482 322
imp 27746 89
all 27747
imp 27748 89
+ 11712 1
= 27750 1391
imp 27751 89
all 27752
imp 27753 89
imp 123 27754
imp 27749 27755
all 27756
= 27750 163
imp 27758 89
all 27759
imp 27760 89
imp 123 27761
imp 738 27762
all 27763
all 27764
spec 172 51 3637
spec 27765 183 27766
spec 27757 127 27767
spec 27745 127 27768
mp 8929 27769 20524
spec 107 127 3637
mp 19338 27770 27771
mp 27712 27739 27772
mp 27698 27707 27773
mp 27691 27694 27774
mp 705 3637 27775
* 1 27684
+ 27777 142
* 27778 285
+ 27779 5
= 27686 27780
spec 27656 27778 3637
s 715
* 27783 27652
+ 260 27784
* 1 27652
+ 27786 260
* 27787 673
+ 27788 17
= 27785 27789
s 26926
* 26361 401
+ 27792 5
* 27791 27793
+ 401 27794
* 1 27793
+ 27796 401
* 27797 26362
+ 27798 5
= 27795 27799
all 27800
s 26949
* 26388 17
+ 27803 5
* 27802 27804
+ 17 27805
* 1 27804
+ 27807 17
* 27808 26389
+ 27809 5
= 27806 27810
all 27811
all 27812
spec 700 284 3637
spec 27813 142 27814
spec 27801 5 27815
spec 27790 1 27816
mp 27781 27782 27817
intro 27818
mp 27658 27776 27819
intro 27820
mp 27661 3637 27821
= 27004 27666
imp 27823 89
all 27824
imp 27825 89
* 25611 1
= 27827 5
imp 27828 89
all 27829
imp 27830 89
+ 324 5
= 27832 25648
imp 27833 89
all 27834
imp 27835 89
imp 27836 89
imp 25647 27837
imp 27838 89
imp 27831 27839
imp 25655 27840
+ 27792 127
* 27600 27842
= 184 25657
imp 27844 89
all 27845
imp 27846 89
+ 25662 17
= 353 27848
imp 27849 89
all 27850
imp 27851 89
imp 27852 89
imp 27847 27853
imp 27854 89
* 25657 1
= 27856 5
imp 27857 89
all 27858
imp 27859 89
+ 353 5
= 27861 27848
imp 27862 89
all 27863
imp 27864 89
imp 27865 89
imp 27847 27866
imp 27867 89
imp 27860 27868
imp 27855 27869
all 27870
= 184 26169
imp 27872 89
all 27873
imp 27874 89
+ 26174 17
= 279 27876
imp 27877 89
all 27878
imp 27879 89
imp 27880 89
imp 27875 27881
imp 27882 89
* 26169 1
= 27884 5
imp 27885 89
all 27886
imp 27887 89
+ 279 5
= 27889 27876
imp 27890 89
all 27891
imp 27892 89
imp 27893 89
imp 27875 27894
imp 27895 89
imp 27888 27896
imp 27883 27897
all 27898
all 27899
= 1054 707
imp 27901 89
all 27902
imp 27903 89
imp 27904 89
imp 705 27905
imp 27906 89
+ 1054 5
= 27908 707
imp 27909 89
all 27910
imp 27911 89
imp 27912 89
imp 705 27913
imp 27914 89
imp 719 27915
imp 27907 27916
all 27917
all 27918
all 27919
spec 733 401 3637
spec 27920 260 27921
spec 27900 5 27922
spec 27871 1 27923
spec 27841 27843 27924
mp 771 27925 3637
= 27004 27663
imp 27927 89
all 27928
imp 27929 89
* 402 363
s 27931
* 27932 142
s 27933
= 27827 27934
imp 27935 89
all 27936
imp 27937 89
* 27934 5
= 27827 27939
imp 27940 89
all 27941
imp 27942 89
imp 27938 27943
= 27856 17
imp 27945 89
all 27946
imp 27947 89
= 27856 69
imp 27949 89
all 27950
imp 27951 89
imp 27948 27952
all 27953
spec 515 27597 3637
spec 27954 27600 27955
spec 27944 27842 27956
* 6 363
s 27958
* 27959 1
= 27960 27934
imp 27961 89
all 27962
imp 27963 89
imp 8520 27964
spec 27965 5 3637
mp 756 27966 3637
mp 27930 27957 27967
mp 27826 27926 27968
intro 27969
intro 27970
gen 27971
gen 27972
mp 27678 27822 27973
intro 27974
mp 27681 27687 27975
intro 27976
mp 27649 3637 27977
intro 27978
gen 27979
mp 27608 27631 27980
intro 27981
dne 27982
intro 27983
intro 27984
intro 27985
gen 27986
gen 27987
gen 27988
gen 27989
mp 795 27596 27990
intro 27991
mp 705 3637 3637
intro 27993
intro 27994
mp 713 3637 27995
intro 27996
dne 27997
mp 705 3637 27998
mp 711 3637 3637
intro 28000
intro 28001
mp 713 3637 28002
intro 28003
dne 28004
+ 401 17
= 28006 27632
imp 28007 89
all 28008
imp 28009 89
= 26926 17
imp 28011 89
all 28012
+ 26394 142
= 1482 28014
imp 28015 89
all 28016
imp 28017 89
* 8 26362
+ 28019 127
= 28006 28020
spec 28016 8 3637
* 18 26389
+ 28023 142
= 10164 28024
* 5 26362
+ 28026 127
subst 3958 401 28027 3637 24186
* 17 26389
+ 28029 142
+ 28030 1
= 28031 28024
* 26389 5
= 1 28033
refl 26926
law 28035
subst 28034 26926 17 3637 28036
subst 2976 17 26926 28037 7020
+ 28030 28033
= 28039 1
* 1 7626
+ 2134 127
+ 22313 28042
+ 5 28043
+ 5564 28044
+ 28041 28045
+ 1 28046
= 1 28024
= 28024 1
+ 22313 2134
+ 5 28050
+ 5564 28051
+ 28041 28052
+ 1 28053
+ 28054 127
+ 22332 9756
+ 17 28056
+ 2421 28057
+ 23477 28058
+ 5 28059
+ 28060 142
= 28061 1
+ 28053 127
+ 1 28063
+ 28059 142
+ 5 28065
= 28066 8
= 28065 1
+ 28052 127
+ 28041 28069
+ 28058 142
+ 23477 28071
+ 23477 1
= 28072 28073
= 28071 1
+ 28051 127
+ 5564 28076
+ 28057 142
+ 2421 28078
+ 2421 1
= 28079 28080
= 28078 1
+ 28050 127
+ 5 28083
+ 28056 142
+ 17 28085
= 28086 25
+ 28056 1
+ 9756 1
+ 22332 28089
= 28088 28090
+ 22466 5
+ 28092 1
+ 22466 8
= 28093 28094
all 28095
spec 23 22313 3637
spec 28096 2134 28097
spec 28091 127 28098
refl 28084
law 28100
subst 28087 28083 28043 28099 28101
+ 28057 1
+ 17 28088
= 28103 28104
spec 6639 28050 6640
spec 28105 127 28106
subst 28082 28084 28044 28102 28107
refl 28077
law 28109
subst 28081 28076 28044 28108 28110
+ 28058 1
+ 2421 28103
= 28112 28113
+ 9887 5
+ 28115 1
+ 9887 8
= 28116 28117
all 28118
spec 23 5564 3637
spec 28119 28051 28120
spec 28114 127 28121
subst 28075 28077 28045 28111 28122
refl 28070
law 28124
subst 28074 28069 28045 28123 28125
+ 28059 1
+ 23477 28112
= 28127 28128
+ 23483 5
+ 28130 1
+ 23483 8
= 28131 28132
all 28133
spec 23 28041 3637
spec 28134 28052 28135
spec 28129 127 28136
subst 28068 28070 28046 28126 28137
refl 28064
law 28139
subst 28067 28063 28046 28138 28140
+ 28060 1
+ 5 28127
= 28142 28143
spec 23 1 3637
spec 22 28053 28145
spec 28144 127 28146
subst 28062 28064 28047 28141 28147
= 28024 6628
= 28023 1
+ 7626 260
+ 51 28151
* 13 28152
+ 7686 401
+ 51 28154
* 10574 28155
= 28156 1
+ 28041 5564
+ 1 28158
+ 28159 28051
+ 23477 2421
+ 5 28161
+ 28162 28057
= 28163 1
+ 28158 28051
+ 1 28165
+ 28161 28057
+ 5 28167
= 28168 8
+ 28161 1
+ 23477 28080
= 28170 28171
spec 28134 5564 28135
spec 28172 28051 28173
refl 28166
law 28175
subst 28169 28165 28053 28174 28176
+ 28162 1
+ 5 28170
= 28178 28179
spec 22 28158 28145
spec 28180 28051 28181
subst 28164 28166 28054 28177 28182
* 1 28152
* 5 28152
+ 28184 28185
* 5 28155
* 17 28155
+ 28187 28188
= 28189 1
+ 28159 28185
+ 28162 28188
= 28192 28178
= 28188 1
* 5 28151
+ 6878 28195
* 17 28154
+ 7390 28197
= 28198 1
+ 5 28195
+ 17 28197
= 28201 25
+ 7686 1
* 17 28203
+ 22332 70
= 28204 28205
spec 23427 7626 23428
spec 28206 260 28207
refl 28200
law 28209
subst 28202 28195 28050 28208 28210
+ 1 28197
= 28198 28212
refl 28196
law 28214
subst 28213 6878 5 13846 28215
subst 28199 28200 28051 28211 28216
* 17 482
+ 7390 70
= 28218 28219
spec 23427 51 23428
spec 28220 28151 28221
subst 28194 28196 28051 28217 28222
refl 28191
law 28224
subst 28193 28185 28051 28223 28225
+ 1 28188
= 28189 28227
= 28187 1
* 1 28151
+ 52 28230
* 5 28154
+ 6878 28232
= 28233 1
+ 1 28230
+ 5 28232
= 28236 8
* 5 28203
+ 23477 59
= 28238 28239
spec 73 7626 6888
spec 28240 260 28241
refl 28235
law 28243
subst 28237 28230 28158 28242 28244
+ 1 28232
= 28233 28246
refl 28231
law 28248
subst 28247 52 1 6896 28249
subst 28234 28235 28159 28245 28250
spec 6903 28151 6904
subst 28229 28231 28159 28251 28252
refl 28186
law 28254
subst 28228 28184 28159 28253 28255
subst 28190 28191 28160 28226 28256
* 10574 1
+ 59 70
= 28258 28259
spec 80 1 3637
spec 79 5 28261
spec 28260 28152 28262
subst 28157 28186 28160 28257 28263
subst 28157 28160 28054 28183 28264
* 13 26362
* 10574 26389
= 28267 28258
= 26389 1
+ 28151 51
+ 28154 51
= 28271 1
+ 7626 21582
+ 7686 482
+ 51 28203
= 28274 28275
+ 22334 8
+ 22334 1
+ 5 28278
= 28277 28279
all 28280
spec 34 7626 3637
spec 28281 51 28282
spec 28276 260 28283
+ 7626 6824
+ 7686 21485
= 28286 28203
refl 28285
law 28288
subst 28287 6824 21582 21606 28289
+ 28154 1
+ 7686 1123
= 28291 28292
+ 22334 5
+ 28294 1
= 28295 28277
all 28296
spec 23 7626 3637
spec 28297 260 28298
spec 28293 51 28299
subst 28272 28285 28273 28290 28300
subst 28272 28273 28152 28284 28301
s 28151
= 1 28271
+ 28151 0
s 28305
+ 28154 0
s 28307
= 28308 208
add0 28151
law 28310
refl 28306
law 28312
subst 28309 28305 28151 28311 28313
addS 28151 0
law 28315
subst 28272 28306 28303 28314 28316
refl 28270
law 28318
subst 28304 28270 28303 28317 28319
= 26389 208
= 26388 1
* 6812 260
* 21582 401
= 28324 1
+ 260 7626
spec 10236 7626 10237
+ 27717 7626
* 51 401
+ 28329 7686
+ 1 7686
= 28330 28331
spec 56 260 3637
refl 28328
law 28334
subst 28332 27717 260 28333 28335
= 23434 23436
spec 6803 142 6804
spec 28337 260 28338
subst 28325 28328 28326 28336 28339
subst 28325 28326 28151 28327 28340
= 26388 5541
= 322 1
= 1 6824
= 6824 1
= 6335 208
add0 142
law 28347
refl 17323
law 28349
subst 28346 17322 142 28348 28350
addS 142 0
law 28352
subst 28345 17323 361 28351 28353
refl 6625
law 28355
subst 28344 6625 361 28354 28356
subst 28343 6625 6812 6830 28357
refl 26361
law 28359
subst 28342 361 6812 28358 28360
subst 28322 28323 28151 28341 28361
refl 26362
law 28363
subst 28321 26361 28151 28362 28364
subst 28269 28303 28270 28320 28365
subst 28269 28270 28152 28302 28366
refl 28266
law 28368
subst 28268 26362 28152 28367 28369
= 28023 26394
refl 28019
law 28372
subst 28371 8 13 10596 28373
subst 28150 28266 28153 28370 28374
subst 28150 28153 28054 28265 28375
refl 28020
law 28377
subst 28149 28019 28054 28376 28378
subst 28049 28055 28047 28148 28379
subst 28048 28020 28047 28380 28378
+ 28044 28159
+ 9756 142
+ 22332 28383
+ 17 28384
+ 28385 28162
= 28386 1
+ 5564 28043
+ 28041 28388
+ 1 28389
+ 5 28390
+ 2421 28384
+ 23477 28392
+ 5 28393
+ 17 28394
= 28395 1
+ 5 28389
+ 1 28397
+ 17 28393
+ 5 28399
= 28400 8
= 28399 1
+ 5 28388
+ 28041 28403
+ 17 28392
+ 23477 28405
= 28406 28073
+ 17 28080
+ 2421 25
= 28408 28409
spec 6619 5564 6620
spec 28410 28043 28411
refl 28404
law 28413
subst 28407 28403 28045 28412 28414
+ 17 28073
+ 23477 25
= 28416 28417
spec 6619 28041 6620
spec 28418 28388 28419
subst 28402 28404 28046 28415 28420
refl 28398
law 28422
subst 28401 28397 28046 28421 28423
spec 6619 1 6620
spec 32 28389 28425
subst 28396 28398 28047 28424 28426
+ 28043 28159
+ 5 28428
+ 28384 28162
+ 17 28430
= 28431 25
= 28430 1
+ 5564 28042
+ 28041 28434
+ 1 28435
+ 22313 28436
+ 2421 28383
+ 23477 28438
+ 5 28439
+ 22332 28440
= 28441 1
+ 22313 28435
+ 1 28443
+ 22332 28439
+ 5 28445
= 28446 8
= 28445 1
+ 22313 28434
+ 28041 28449
+ 22332 28438
+ 23477 28451
= 28452 28073
+ 22332 28080
+ 22332 1
+ 2421 28455
= 28454 28456
+ 22466 1
+ 5 28458
= 28094 28459
all 28460
spec 34 22313 3637
spec 28461 5564 28462
spec 28457 28042 28463
refl 28450
law 28465
subst 28453 28449 28388 28464 28466
+ 22332 28073
+ 23477 28455
= 28468 28469
spec 28461 28041 28462
spec 28470 28434 28471
subst 28448 28450 28389 28467 28472
refl 28444
law 28474
subst 28447 28443 28389 28473 28475
+ 22332 8
+ 5 28455
= 28477 28478
spec 28461 1 28462
spec 28479 28435 28480
subst 28442 28444 28390 28476 28481
+ 28042 28159
+ 22313 28483
+ 28383 28162
+ 22332 28485
= 28486 28455
= 28485 1
+ 5564 127
+ 28041 28489
+ 1 28490
+ 2134 28491
+ 2421 142
+ 23477 28493
+ 5 28494
+ 9756 28495
= 28496 1
+ 2134 28490
+ 1 28498
+ 9756 28494
+ 5 28500
= 28501 8
= 28500 1
+ 2134 28489
+ 28041 28504
+ 9756 28493
+ 23477 28506
= 28507 28073
+ 9756 28080
+ 2421 28089
= 28509 28510
+ 9818 8
+ 5 21870
= 28512 28513
all 28514
spec 34 2134 3637
spec 28515 5564 28516
spec 28511 127 28517
refl 28505
law 28519
subst 28508 28504 28434 28518 28520
+ 9756 28073
+ 23477 28089
= 28522 28523
spec 28515 28041 28516
spec 28524 28489 28525
subst 28503 28505 28435 28521 28526
refl 28499
law 28528
subst 28502 28498 28435 28527 28529
+ 9756 8
+ 5 28089
= 28531 28532
spec 28515 1 28516
spec 28533 28490 28534
subst 28497 28499 28436 28530 28535
+ 127 28159
+ 2134 28537
+ 142 28162
+ 9756 28539
= 28540 28089
= 28539 1
+ 127 28158
+ 1 28543
+ 142 28161
+ 5 28545
= 28546 8
= 28545 1
+ 127 5564
+ 28041 28549
+ 142 2421
+ 23477 28551
= 28552 28073
spec 6629 5564 6630
refl 28550
law 28555
subst 28553 28549 28489 28554 28556
+ 142 28073
+ 23477 143
= 28558 28559
spec 6688 28041 6689
spec 28560 5564 28561
subst 28548 28550 28490 28557 28562
refl 28544
law 28564
subst 28547 28543 28490 28563 28565
spec 6688 1 6689
spec 6819 28158 28567
subst 28542 28544 28491 28566 28568
refl 28538
law 28570
subst 28541 28537 28491 28569 28571
+ 28383 1
+ 9756 143
= 28573 28574
+ 9818 5
+ 28576 1
= 28577 28512
all 28578
spec 23 2134 3637
spec 28579 127 28580
spec 28575 28159 28581
subst 28488 28538 28492 28572 28582
subst 28488 28492 28436 28536 28583
refl 28484
law 28585
subst 28487 28483 28436 28584 28586
+ 28384 1
+ 22332 28573
= 28588 28589
spec 28096 28042 28097
spec 28590 28159 28591
subst 28433 28484 28437 28587 28592
subst 28433 28437 28390 28482 28593
refl 28429
law 28595
subst 28432 28428 28390 28594 28596
+ 28385 1
+ 17 28588
= 28598 28599
spec 6639 28043 6640
spec 28600 28159 28601
subst 28387 28429 28391 28597 28602
subst 28387 28391 28047 28427 28603
+ 28044 26926
+ 28385 28033
= 28606 28598
= 28033 1
* 28152 1
* 28155 5
= 28610 1
* 28151 1
+ 55 28612
* 28154 5
+ 264 28614
= 28615 1
+ 1 28612
+ 5 28614
= 28618 8
= 28614 1
+ 13327 2636
* 7686 5
+ 28622 5572
= 28623 1
+ 28041 2636
+ 23477 5572
= 28626 28073
refl 28625
law 28628
subst 28627 2636 5564 5575 28629
= 28623 10890
= 28622 1
* 142 5564
* 260 2421
= 28634 1
* 6731 260
* 2134 1
* 5 2636
= 28637 28638
spec 85 142 5538
spec 28639 260 28640
* 2291 260
* 3061 401
= 28643 5541
refl 28642
law 28645
subst 28644 2291 6731 6762 28646
= 1 28643
spec 15202 1 15203
spec 7866 260 28649
subst 28648 28642 28633 28650 28646
subst 28635 28642 28636 28647 28651
subst 28635 28636 28041 28641 28652
* 260 5572
= 28654 2636
refl 13328
law 28656
subst 28655 2636 5564 5575 28657
spec 23648 1 23649
subst 28632 13328 28633 28658 28659
subst 28632 28633 28041 28653 28660
refl 28621
law 28662
subst 28631 13327 28041 28661 28663
subst 28624 28625 28158 28630 28664
* 28154 1
+ 23646 2836
= 28666 28667
* 28294 1
+ 23672 59
= 28669 28670
all 28671
spec 80 7626 3637
spec 28672 260 28673
spec 28668 1 28674
subst 28620 28621 28158 28665 28675
refl 28617
law 28677
subst 28619 28612 28158 28676 28678
+ 1 28614
= 28615 28680
refl 28613
law 28682
subst 28681 55 1 6792 28683
subst 28616 28617 28159 28679 28684
* 28155 1
+ 55 28666
= 28686 28687
spec 6803 28151 6804
spec 28688 1 28689
subst 28611 28613 28159 28685 28690
= 28033 64
subst 28692 26362 28152 28367 28036
subst 28608 28609 28159 28691 28693
refl 28605
law 28695
subst 28607 26926 28159 28694 28696
+ 1 28033
= 28039 28698
= 28030 1
= 28030 6628
= 28029 1
= 28029 70
refl 28026
law 28704
subst 28703 26362 28152 28367 28705
subst 28702 28185 28051 28223 28706
refl 28027
law 28708
subst 28701 28026 28051 28707 28709
subst 28700 28076 28044 28108 28710
+ 28027 26926
refl 28712
law 28713
subst 28699 28027 28044 28711 28714
subst 28040 28605 28382 28697 28715
subst 28040 28382 28047 28604 28716
subst 28040 28047 28020 28381 28717
subst 28032 26926 17 28038 28718
subst 28025 28027 401 28028 28719
mp 28021 28022 28720
intro 28721
mp 28018 3637 28722
intro 28723
gen 28724
mp 28013 3637 28725
intro 28726
dne 28727
mp 28010 3637 28728
intro 28729
gen 28730
mp 710 28005 28731
intro 28732
dne 28733
mp 724 27999 28734
intro 28735
intro 28736
intro 28737
gen 28738
gen 28739
gen 28740
gen 28741
gen 28742
mp 734 27992 28743
intro 28744
* 902 3188
+ 127 28746
= 28747 1
* 127 127
* 17 28749
* 1 28750
+ 17 3315
+ 5 28752
+ 28751 28753
+ 7834 28754
+ 22304 28755
+ 64 28756
* 5 3188
+ 28758 127
* 28759 361
+ 28760 17
= 1 28761
= 28761 1
+ 28751 28752
+ 7834 28764
+ 22304 28765
+ 64 28766
+ 28767 5
* 142 142
* 127 28769
* 5 28770
+ 127 7326
+ 28771 28772
+ 13296 28773
+ 22343 28774
+ 5534 28775
+ 28776 17
= 28777 1
+ 28766 5
+ 64 28779
+ 28775 17
+ 5534 28781
= 28782 23027
= 28781 1
+ 28765 5
+ 22304 28785
+ 28774 17
+ 22343 28787
= 28788 22371
= 28787 1
+ 28764 5
+ 7834 28791
+ 28773 17
+ 13296 28793
+ 13296 1
= 28794 28795
= 28793 1
+ 28752 5
+ 28751 28798
+ 28772 17
+ 28771 28800
+ 28771 1
= 28801 28802
= 28800 1
+ 5 3315
+ 17 28805
+ 127 25
+ 17 128
= 28807 28808
spec 6820 5 6821
spec 28809 3315 28810
+ 17 23005
+ 7326 17
+ 127 28813
= 28814 128
+ 7326 1
+ 1 7326
= 28816 28817
spec 15 3315 3637
spec 28818 5 28819
refl 28812
law 28821
subst 28815 23005 28805 28820 28822
+ 28772 1
+ 127 28816
= 28824 28825
spec 6839 3315 6840
spec 28826 5 28827
subst 28804 28812 28806 28823 28828
subst 28804 28806 28753 28811 28829
refl 28799
law 28831
subst 28803 28798 28753 28830 28832
+ 28773 1
+ 28771 28824
= 28834 28835
* 260 260
* 142 28837
* 17 28838
+ 28839 5
+ 28840 1
+ 28839 8
= 28841 28842
all 28843
spec 23 28751 3637
spec 28844 28752 28845
spec 28836 5 28846
subst 28797 28799 28754 28833 28847
refl 28792
law 28849
subst 28796 28791 28754 28848 28850
+ 28774 1
+ 13296 28834
= 28852 28853
* 17 7626
+ 28855 5
+ 28856 1
+ 28855 8
= 28857 28858
all 28859
spec 23 7834 3637
spec 28860 28764 28861
spec 28854 5 28862
subst 28790 28792 28755 28851 28863
refl 28786
law 28865
subst 28789 28785 28755 28864 28866
+ 28775 1
+ 22343 28852
= 28868 28869
spec 22745 28765 22746
spec 28870 5 28871
subst 28784 28786 28756 28867 28872
refl 28780
law 28874
subst 28783 28779 28756 28873 28875
+ 28776 1
+ 5534 28868
= 28877 28878
spec 23900 28766 23901
spec 28879 5 28880
subst 28778 28780 28757 28876 28881
= 28761 42
= 28760 1
+ 7834 17
+ 64 28885
* 28886 6611
+ 13296 127
+ 5534 28888
* 28889 6812
= 28890 1
+ 64 22304
+ 28892 28765
+ 5534 22343
+ 28894 1
+ 5534 22371
= 28895 28896
spec 23900 22304 23901
spec 28897 28765 28898
* 64 6611
* 28885 6611
+ 28900 28901
* 5534 6812
* 28888 6812
+ 28903 28904
= 28905 1
+ 28892 28901
+ 28894 28904
= 28908 28895
= 28904 1
+ 7834 28751
+ 28911 28752
+ 13296 28771
+ 28913 1
+ 13296 28802
= 28914 28915
spec 28860 28751 28861
spec 28916 28752 28917
* 7834 6611
* 17 6611
+ 28919 28920
* 13296 6812
* 127 6812
+ 28922 28923
= 28924 1
+ 28911 28920
+ 28913 28923
= 28927 28914
= 28923 1
+ 7390 3315
* 127 51
+ 28931 7326
= 28932 28817
refl 28930
law 28934
subst 28933 7390 17 7391 28935
* 127 482
+ 28931 504
= 28937 28938
* 142 8
+ 3093 2291
= 28940 28941
all 28942
spec 74 17 3637
spec 28943 51 28944
spec 28939 127 28945
subst 28929 28930 28752 28936 28946
refl 28926
law 28948
subst 28928 28920 28752 28947 28949
+ 1 28923
= 28924 28951
= 28922 1
* 7834 51
* 7834 127
+ 28954 28955
* 13296 51
* 13296 142
+ 28957 28958
= 28959 1
+ 7834 28955
+ 13296 28958
= 28962 28795
= 28958 1
* 3315 127
* 1 28965
* 7326 142
* 5 28967
= 28968 59
spec 7915 127 7916
refl 28966
law 28971
subst 28969 28965 28750 28970 28972
* 13296 1
* 5 7913
= 28974 28975
spec 85 3315 5538
spec 28976 127 28977
subst 28964 28966 28751 28973 28978
refl 28961
law 28980
subst 28963 28955 28751 28979 28981
+ 1 28958
= 28959 28983
spec 53 7834 3637
refl 28956
law 28986
subst 28984 28954 7834 28985 28987
subst 28960 28961 28911 28982 28988
* 13296 482
+ 28957 28974
= 28990 28991
* 28855 8
* 28855 5
* 28855 1
+ 28994 28995
= 28993 28996
all 28997
spec 74 7834 3637
spec 28998 51 28999
spec 28992 127 29000
subst 28953 28956 28911 28989 29001
refl 28921
law 29003
subst 28952 28919 28911 29002 29004
subst 28925 28926 28912 28950 29005
* 28888 1
+ 28974 504
= 29007 29008
* 28856 1
+ 28995 59
= 29010 29011
all 29012
spec 80 7834 3637
spec 29013 17 29014
spec 29009 6611 29015
subst 28910 28921 28912 29006 29016
subst 28910 28912 28765 28918 29017
refl 28907
law 29019
subst 28909 28901 28765 29018 29020
+ 1 28904
= 28905 29022
= 28903 1
* 64 51
+ 29025 22957
* 5534 51
+ 29027 22960
= 29028 1
+ 64 22957
+ 5534 22960
= 29031 23027
refl 29030
law 29033
subst 29032 22957 22304 22997 29034
+ 1 22960
= 29028 29036
spec 53 64 3637
refl 29026
law 29039
subst 29037 29025 64 29038 29040
subst 29029 29030 28892 29035 29041
* 5534 482
+ 29027 5535
= 29043 29044
spec 23863 51 23864
spec 29045 127 29046
subst 29024 29026 28892 29042 29047
refl 28902
law 29049
subst 29023 28900 28892 29048 29050
subst 28906 28907 28893 29021 29051
* 28889 1
+ 5535 29007
= 29053 29054
spec 23009 28885 23010
spec 29055 6611 29056
subst 28891 28902 28893 29052 29057
subst 28891 28893 28767 28899 29058
* 28886 399
* 28889 361
= 29061 29053
refl 29060
law 29063
subst 29062 399 6611 17334 29064
* 1 361
= 28760 29066
= 28759 1
+ 64 7834
+ 29069 17
+ 5534 13296
+ 29071 1
+ 5534 28795
= 29072 29073
spec 23900 7834 23901
spec 29074 17 29075
= 28759 10164
= 28758 1
* 1 28805
* 5 25
+ 5534 59
= 29080 29081
spec 73 5 6888
spec 29082 3315 29083
= 28758 59
= 3188 1
= 3188 42
refl 690
law 29088
subst 29087 598 3315 7845 29089
subst 29086 23005 28805 28820 29090
refl 693
law 29092
subst 29085 690 28805 29091 29093
subst 29078 29079 29069 29084 29094
refl 694
law 29096
subst 29077 693 29069 29095 29097
subst 29068 29070 28886 29076 29098
refl 695
law 29100
subst 29067 694 28886 29099 29101
subst 28884 29060 28887 29065 29102
subst 28884 28887 28767 29059 29103
refl 696
law 29105
subst 28883 695 28767 29104 29106
subst 28763 28768 28757 28882 29107
subst 28762 696 28757 29108 29106
+ 28751 28805
+ 7834 29110
+ 22304 29111
+ 64 29112
+ 17 29113
+ 17 7326
+ 28771 29115
+ 13296 29116
+ 22343 29117
+ 5534 29118
+ 127 29119
= 29120 1
+ 17 29112
+ 64 29122
+ 127 29118
+ 5534 29124
= 29125 23027
= 29124 1
+ 17 29111
+ 22304 29128
+ 127 29117
+ 22343 29130
= 29131 22371
= 29130 1
+ 17 29110
+ 7834 29134
+ 127 29116
+ 13296 29136
= 29137 28795
= 29136 1
+ 28751 28806
+ 127 29115
+ 28771 29141
= 29142 28802
refl 29140
law 29144
subst 29143 28806 28753 28811 29145
+ 127 28802
+ 28771 128
= 29147 29148
spec 6820 28751 6821
spec 29149 28805 29150
subst 29139 29140 28754 29146 29151
refl 29135
law 29153
subst 29138 29134 28754 29152 29154
+ 127 28795
+ 13296 128
= 29156 29157
spec 6820 7834 6821
spec 29158 29110 29159
subst 29133 29135 28755 29155 29160
refl 29129
law 29162
subst 29132 29128 28755 29161 29163
+ 127 22371
+ 22343 128
= 29165 29166
spec 6820 22304 6821
spec 29167 29111 29168
subst 29127 29129 28756 29164 29169
refl 29123
law 29171
subst 29126 29122 28756 29170 29172
+ 127 23027
+ 5534 128
= 29174 29175
spec 6820 64 6821
spec 29176 29112 29177
subst 29121 29123 28757 29173 29178
= 28747 128
= 28746 1
+ 1 2465
+ 51 29182
* 29183 28805
+ 5 7584
+ 51 29185
* 29186 29115
= 29187 1
+ 22304 28911
+ 64 29189
+ 28805 29190
+ 22343 28913
+ 5534 29192
+ 29115 29193
= 29194 1
+ 28751 3315
+ 7834 29196
+ 22304 29197
+ 64 29198
+ 5 29199
+ 28771 7326
+ 13296 29201
+ 22343 29202
+ 5534 29203
+ 17 29204
= 29205 1
+ 5 29198
+ 64 29207
+ 17 29203
+ 5534 29209
= 29210 23027
= 29209 1
+ 5 29197
+ 22304 29213
+ 17 29202
+ 22343 29215
= 29216 22371
= 29215 1
+ 5 29196
+ 7834 29219
+ 17 29201
+ 13296 29221
= 29222 28795
+ 17 28802
+ 28771 25
= 29224 29225
spec 6619 28751 6620
spec 29226 3315 29227
refl 29220
law 29229
subst 29223 29219 29110 29228 29230
+ 17 28795
+ 13296 25
= 29232 29233
spec 6619 7834 6620
spec 29234 29196 29235
subst 29218 29220 29111 29231 29236
refl 29214
law 29238
subst 29217 29213 29111 29237 29239
+ 17 22371
+ 22343 25
= 29241 29242
spec 6619 22304 6620
spec 29243 29197 29244
subst 29212 29214 29112 29240 29245
refl 29208
law 29247
subst 29211 29207 29112 29246 29248
+ 17 23027
+ 5534 25
= 29250 29251
spec 6619 64 6620
spec 29252 29198 29253
subst 29206 29208 29113 29249 29254
+ 3315 29190
+ 5 29256
+ 7326 29193
+ 17 29258
= 29259 25
= 29258 1
+ 3315 29189
+ 64 29262
+ 7326 29192
+ 5534 29264
= 29265 23027
= 29264 1
+ 3315 28911
+ 22304 29268
+ 7326 28913
+ 22343 29270
= 29271 22371
= 29270 1
+ 3315 28751
+ 7834 29274
+ 7326 28771
+ 13296 29276
= 29277 28795
spec 28818 28751 28819
refl 29275
law 29280
subst 29278 29274 29196 29279 29281
+ 7326 28795
+ 13296 28816
= 29283 29284
+ 7626 8
+ 7626 1
+ 5 29287
= 29286 29288
all 29289
spec 34 3315 3637
spec 29290 7834 29291
spec 29285 28751 29292
subst 29273 29275 29197 29282 29293
refl 29269
law 29295
subst 29272 29268 29197 29294 29296
+ 7326 22371
+ 22343 28816
= 29298 29299
spec 29290 22304 29291
spec 29300 28911 29301
subst 29267 29269 29198 29297 29302
refl 29263
law 29304
subst 29266 29262 29198 29303 29305
+ 7326 23027
+ 5534 28816
= 29307 29308
spec 29290 64 29291
spec 29309 29189 29310
subst 29261 29263 29199 29306 29311
refl 29257
law 29313
subst 29260 29256 29199 29312 29314
+ 29115 1
+ 17 28816
= 29316 29317
spec 6639 3315 6640
spec 29318 29190 29319
subst 29195 29257 29200 29315 29320
subst 29195 29200 29113 29255 29321
* 51 28805
* 29182 28805
+ 29323 29324
* 51 29115
* 29185 29115
+ 29326 29327
= 29328 1
+ 28805 29324
+ 29115 29327
= 29331 29316
= 29327 1
+ 22304 28751
+ 29069 29334
+ 22343 28771
+ 29071 29336
= 29337 1
+ 7834 29334
+ 64 29339
+ 13296 29336
+ 5534 29341
= 29342 23027
+ 13296 22371
+ 22343 28795
= 29344 29345
+ 28855 1
+ 5 29347
= 28858 29348
all 29349
spec 34 7834 3637
spec 29350 22304 29351
spec 29346 28751 29352
refl 29340
law 29354
subst 29343 29339 29189 29353 29355
spec 29074 29334 29075
subst 29338 29340 29190 29356 29357
* 2465 28805
+ 29079 29359
* 5 29115
* 7584 29115
+ 29361 29362
= 29363 1
+ 29069 29359
+ 29071 29362
= 29366 29072
= 29362 1
* 2465 5
* 2465 3315
+ 29369 29370
* 7584 17
* 7584 7326
+ 29372 29373
= 29374 1
+ 22304 29370
+ 22343 29373
= 29377 22371
= 29373 1
* 127 3315
* 1 29380
* 142 7326
* 5 29382
= 29383 59
= 29382 1
* 598 127
* 3187 142
= 29387 6731
refl 29386
law 29389
subst 29388 598 3315 7845 29390
= 1 29387
* 142 504
= 7820 29393
spec 7867 17 7868
spec 29394 127 29395
subst 29392 29386 29380 29396 29390
subst 29385 29386 28965 29391 29397
subst 29385 28965 28750 28970 29398
refl 29381
law 29400
subst 29384 29380 28750 29399 29401
spec 7852 3315 7853
subst 29379 29381 28751 29402 29403
refl 29376
law 29405
subst 29378 29370 28751 29404 29406
+ 1 29373
= 29374 29408
= 29372 1
* 1 163
* 5 161
= 29412 59
refl 29411
law 29414
subst 29413 163 6756 13309 29415
spec 7852 5 7853
subst 29410 29411 22304 29416 29417
refl 29371
law 29419
subst 29409 29369 22304 29418 29420
subst 29375 29376 29334 29407 29421
* 7584 25
+ 29372 7850
= 29423 29424
* 3305 8
* 3305 5
* 3305 1
+ 29427 29428
= 29426 29429
all 29430
spec 74 2465 3637
spec 29431 5 29432
spec 29425 3315 29433
subst 29368 29371 29334 29422 29434
refl 29365
law 29436
subst 29367 29359 29334 29435 29437
+ 1 29362
= 29363 29439
refl 29360
law 29441
subst 29440 29079 29069 29084 29442
subst 29364 29365 29335 29438 29443
* 29185 1
+ 59 7850
= 29445 29446
spec 79 2465 28261
spec 29447 28805 29448
subst 29333 29360 29335 29444 29449
subst 29333 29335 29190 29358 29450
refl 29330
law 29452
subst 29332 29324 29190 29451 29453
+ 1 29327
= 29328 29455
= 29326 1
* 51 3315
+ 264 29458
* 51 7326
+ 11712 29460
= 29461 1
+ 5 29458
+ 17 29460
= 29464 25
spec 56 3315 3637
refl 29463
law 29467
subst 29465 29458 3315 29466 29468
+ 1 29460
= 29461 29470
refl 29459
law 29472
subst 29471 264 5 17307 29473
subst 29462 29463 28805 29469 29474
* 51 25
+ 11712 55
= 29476 29477
spec 22935 5 22936
spec 29478 3315 29479
subst 29457 29459 28805 29475 29480
refl 29325
law 29482
subst 29456 29323 28805 29481 29483
subst 29329 29330 29191 29454 29484
* 29186 1
+ 55 29445
= 29486 29487
spec 6803 29182 6804
spec 29488 28805 29489
subst 29188 29325 29191 29485 29490
subst 29188 29191 29113 29322 29491
* 29183 690
* 29186 3188
= 29494 29486
refl 29493
law 29496
subst 29495 690 28805 29091 29497
* 1 3188
= 28746 29499
= 902 1
+ 29182 51
+ 29185 51
= 29503 1
+ 51 2465
+ 1 29505
+ 5 482
= 29507 21513
spec 34 1 3637
spec 33 51 29509
spec 29508 2465 29510
+ 2465 51
+ 1 29512
+ 7584 51
+ 5 29514
= 29515 8
+ 7584 1
+ 1 7584
= 29517 29518
spec 15 2465 3637
spec 29519 51 29520
refl 29513
law 29522
subst 29516 29512 29505 29521 29523
+ 29185 1
+ 5 29517
= 29525 29526
spec 22 2465 28145
spec 29527 51 29528
subst 29504 29513 29506 29524 29529
subst 29504 29506 29183 29511 29530
s 29182
= 1 29503
+ 29182 0
s 29534
+ 29185 0
s 29536
= 29537 208
add0 29182
law 29539
refl 29535
law 29541
subst 29538 29534 29182 29540 29542
addS 29182 0
law 29544
subst 29504 29535 29532 29543 29545
refl 29502
law 29547
subst 29533 29502 29532 29546 29548
= 902 208
= 805 1
* 6611 1
* 6812 5
= 29553 1
+ 55 504
+ 264 3093
= 29556 1
+ 1 504
+ 5 3093
= 29559 8
refl 29558
law 29561
subst 29560 504 2465 7858 29562
+ 1 3093
= 29556 29564
refl 29555
law 29566
subst 29565 55 1 6792 29567
subst 29557 29558 29182 29563 29568
spec 17314 1 17315
subst 29554 29555 29182 29569 29570
= 805 64
refl 553
law 29573
subst 29572 399 6611 17334 29574
subst 29551 29552 29182 29571 29575
refl 689
law 29577
subst 29550 553 29182 29576 29578
subst 29501 29532 29502 29549 29579
subst 29501 29502 29183 29531 29580
refl 691
law 29582
subst 29500 689 29183 29581 29583
subst 29181 29493 29184 29498 29584
subst 29181 29184 29113 29492 29585
refl 692
law 29587
subst 29180 691 29113 29586 29588
subst 28748 29114 28757 29179 29589
subst 28748 28757 696 29109 29590
gen 29591
gen 29592
gen 29593
gen 29594
mp 701 28745 29595
intro 29596
imp 668 27604
all 29598
imp 29599 89
all 29600
imp 29601 89
imp 219 29602
all 29603
spec 29603 1 3637
mp 107 29605 15736
intro 29606
imp 552 27604
all 29608
imp 29609 89
all 29610
imp 29611 89
imp 249 29612
imp 29603 29613
all 29614
imp 1249 679
all 29616
imp 29617 89
all 29618
imp 29619 89
imp 112 29620
ind 29603
s 8995
* 29623 1
* 285 0
s 29625
= 29624 29626
imp 29627 89
all 29628
imp 29629 89
imp 1249 29630
all 29631
spec 29618 0 3637
mp 29632 29633 15510
intro 29634
intro 29635
mp 29621 29622 29636
spec 26885 5 26886
mp 117 29638 26888
mp 249 29639 3637
mp 219 3637 29640
* 26389 17
s 29642
= 27614 29643
imp 29644 89
all 29645
imp 29646 89
imp 8055 29647
all 29648
imp 29649 89
all 29650
imp 29651 89
* 629 5
= 29653 27791
imp 29654 89
all 29655
imp 29656 89
imp 29657 89
all 29658
* 758 5
= 29660 27802
imp 29661 89
all 29662
imp 29663 89
imp 29664 89
all 29665
imp 29666 89
imp 3155 29667
imp 19338 29668
imp 26387 29669
imp 6032 29670
imp 8985 3854
imp 495 29672
all 29673
* 921 5
s 27827
= 29675 29676
imp 29677 89
all 29678
imp 29679 89
imp 29680 89
all 29681
imp 29682 89
imp 249 29683
imp 8046 29684
imp 29674 29685
imp 8151 29686
all 29687
imp 613 3957
imp 495 29689
all 29690
* 953 5
* 25731 1
s 29693
= 29692 29694
imp 29695 89
all 29696
imp 29697 89
imp 29698 89
all 29699
imp 29700 89
imp 249 29701
imp 624 29702
imp 29691 29703
imp 8188 29704
all 29705
all 29706
spec 645 127 3637
spec 29707 17 29708
spec 29688 17 29709
spec 29671 5 29710
mp 609 29711 3637
mp 620 29712 3637
spec 107 17 3637
mp 7948 29713 29714
mp 974 29715 3637
* 27932 17
s 29717
= 27960 29718
imp 29719 89
all 29720
imp 29721 89
imp 11145 29722
all 29723
imp 29724 89
all 29725
imp 29726 89
= 7 402
imp 29728 89
all 29729
imp 29730 89
* 26638 1
* 26669 17
s 29733
= 29732 29734
imp 29735 89
all 29736
imp 29737 89
imp 29731 29738
all 29739
imp 29740 89
all 29741
imp 29742 89
* 142 29718
+ 29744 17
* 27932 29745
s 29746
= 27960 29747
imp 29748 89
all 29749
imp 29750 89
imp 11145 29751
all 29752
* 17 27791
+ 29754 1
spec 29741 29755 3637
* 953 1
= 29757 5
imp 29758 89
all 29759
imp 29760 89
s 28033
* 27663 29762
* 127 29762
+ 29764 5
* 26389 29765
s 29766
= 1 29747
* 27932 1
s 29769
* 142 29770
+ 29771 1
* 27932 29772
s 29773
* 27934 29770
= 29774 29775
* 26669 1
s 29777
* 5 29778
+ 29779 1
* 26669 29780
s 29781
* 26669 5
s 29783
* 29784 29778
= 29782 29785
all 29786
spec 656 26389 3637
spec 29787 127 29788
spec 29776 5 29789
refl 29767
law 29791
subst 29768 29767 29763 29790 29792
imp 3585 89
* 27934 29718
= 27960 29795
imp 29796 89
all 29797
imp 29798 89
* 26669 260
s 29800
= 29757 29801
imp 29802 89
all 29803
imp 29804 89
* 29801 5
= 29757 29806
imp 29807 89
all 29808
imp 29809 89
imp 29805 29810
= 27884 17
imp 29812 89
all 29813
imp 29814 89
= 27884 69
imp 29816 89
all 29817
imp 29818 89
imp 29815 29819
all 29820
* 208 401
s 29822
spec 515 29823 3637
spec 29821 27663 29824
spec 29811 29762 29825
= 29732 29801
imp 29827 89
all 29828
imp 29829 89
imp 8520 29830
spec 29831 1 3637
spec 225 1 3637
spec 224 142 29833
spec 517 142 8056
mp 11145 29835 3637
mp 4270 29834 29836
mp 29794 29837 3637
mp 3196 29832 29838
mp 27964 29826 29839
mp 29799 3637 29840
intro 29841
* 26669 127
s 29843
* 29801 29844
= 29732 29845
imp 29846 89
all 29847
imp 29848 89
subst 2937 1 142 3637 4049
* 402 324
s 29851
* 29852 1
= 29853 5
imp 29854 89
all 29855
imp 29856 89
* 29762 27663
= 1 29795
* 27934 1
* 1 27934
= 29860 29861
spec 66 27663 3637
spec 29862 29762 29863
refl 29763
law 29865
subst 29859 29763 29858 29864 29866
* 25701 1
= 29868 29718
imp 29869 89
all 29870
imp 29871 89
= 29853 29844
imp 29873 89
all 29874
imp 29875 89
* 29844 5
= 29853 29877
imp 29878 89
all 29879
imp 29880 89
imp 29876 29881
* 364 353
s 29883
* 29884 1
= 29885 17
imp 29886 89
all 29887
imp 29888 89
= 29885 69
imp 29890 89
all 29891
imp 29892 89
imp 29889 29893
all 29894
spec 515 25672 3637
spec 29895 29762 29896
spec 29882 27663 29897
* 25672 17
= 29899 29762
spec 29870 17 3637
mp 29900 29901 3637
intro 29902
mp 29872 29898 29903
subst 29857 29858 29763 29867 29904
subst 29849 142 1 29850 29905
mp 29799 3637 29906
intro 29907
mp 29794 29842 29908
intro 29909
dne 29910
subst 29761 29763 29767 29793 29911
intro 29912
gen 29913
mp 29753 29756 29914
intro 29915
mp 29743 3637 29916
intro 29917
gen 29918
mp 29656 3637 29919
intro 29920
dne 29921
mp 29727 3637 29922
intro 29923
gen 29924
mp 29659 29716 29925
intro 29926
dne 29927
mp 29652 3637 29928
intro 29929
gen 29930
mp 29601 29641 29931
intro 29932
dne 29933
intro 29934
intro 29935
gen 29936
mp 29615 29637 29937
mp 29604 29607 29938
intro 29939
intro 29940
gen 29941
gen 29942
mp 688 29597 29943
intro 29944
* 17 17113
+ 29946 5
* 127 29947
s 29948
= 29949 1
* 17 17
* 5 29951
* 1 29952
+ 2710 5534
+ 29953 29954
+ 51 29955
s 598
* 29957 17113
= 1 29958
= 29958 1
+ 51 5534
+ 51 2710
* 29961 29962
+ 51 3315
* 29964 17147
= 29965 1
+ 29953 5534
+ 29962 29967
* 5 28750
+ 29969 3315
+ 17147 29970
= 29971 1
+ 2710 29967
+ 51 29973
+ 6756 29970
+ 51 29975
= 29976 482
+ 29969 1
+ 6756 29978
+ 29969 6758
= 29979 29980
+ 3310 8
+ 5 17151
= 29982 29983
all 29984
spec 34 2710 3637
spec 29985 29953 29986
spec 29981 5534 29987
refl 29974
law 29989
subst 29977 29973 29955 29988 29990
+ 17147 1
+ 51 6758
= 29992 29993
spec 21515 2710 21516
spec 29994 29967 29995
subst 29972 29974 29956 29991 29996
* 51 29962
* 5534 29962
+ 29998 29999
* 51 17147
* 3315 17147
+ 30001 30002
= 30003 1
+ 29962 29999
+ 17147 30002
= 30006 29992
= 30002 1
+ 5534 29953
+ 3315 1
+ 1 3315
= 30010 30011
spec 15 5534 3637
spec 30012 29953 30013
* 5534 2710
+ 29027 30015
* 3315 51
* 3315 6756
+ 30017 30018
= 30019 1
+ 5534 30015
+ 3315 30018
= 30022 30010
= 30018 1
* 1 29951
* 5 30025
* 5 28749
* 17 30027
= 30028 1
* 64 29951
spec 5537 29951 5539
* 59 29951
* 69 28749
* 1 28749
= 30033 30034
refl 30032
law 30036
subst 30035 59 64 5545 30037
= 1 30033
spec 84 29951 23041
subst 30039 30032 30026 30040 30037
subst 30029 30032 30030 30038 30041
subst 30029 30030 29953 30031 30042
* 17 2710
* 5 30044
* 127 6756
* 17 30046
= 30047 70
= 30046 1
* 2710 17
spec 7887 17 7888
* 70 17
* 163 127
= 30053 2465
refl 30052
law 30055
subst 30054 70 2710 6770 30056
= 1 30053
spec 7899 17 7902
subst 30058 30052 30044 30059 30056
subst 30049 30052 30050 30057 30060
subst 30049 30050 30025 30051 30061
refl 30045
law 30063
subst 30048 30044 30025 30062 30064
spec 9891 2710 9894
subst 30024 30045 30026 30065 30066
subst 30024 30026 29953 30043 30067
refl 30021
law 30069
subst 30023 30015 29953 30068 30070
+ 1 30018
= 30019 30072
spec 53 5534 3637
refl 30016
law 30075
subst 30073 29027 5534 30074 30076
subst 30020 30021 30009 30071 30077
* 3315 482
+ 30017 7878
= 30079 30080
* 7326 8
+ 7879 7913
= 30082 30083
all 30084
spec 74 5534 3637
spec 30085 51 30086
spec 30081 2710 30087
subst 30008 30016 30009 30078 30088
subst 30008 30009 29967 30014 30089
refl 30005
law 30091
subst 30007 29999 29967 30090 30092
+ 1 30002
= 30003 30094
= 30001 1
* 51 2710
+ 17439 30097
* 51 6756
+ 17439 30099
= 30100 1
+ 51 30097
+ 51 30099
= 30103 482
spec 56 2710 3637
refl 30102
law 30106
subst 30104 30097 2710 30105 30107
+ 1 30099
= 30100 30109
refl 30098
law 30111
subst 30110 17439 51 17520 30112
subst 30101 30102 29962 30108 30113
* 51 482
+ 17439 55
= 30115 30116
spec 22935 51 22936
spec 30117 2710 30118
subst 30096 30098 29962 30114 30119
refl 30000
law 30121
subst 30095 29998 29962 30120 30122
subst 30004 30005 29968 30093 30123
* 29964 1
+ 55 7878
= 30125 30126
spec 6803 5534 6804
spec 30127 29962 30128
subst 29966 30000 29968 30124 30129
subst 29966 29968 29956 29997 30130
* 29961 647
* 29964 17113
= 30133 30125
= 17113 1
+ 2710 51
+ 1 6756
= 6758 30137
spec 15 2710 3637
spec 30138 51 30139
s 2710
= 1 17150
= 17150 1
+ 2710 0
s 30144
= 17167 208
add0 2710
law 30147
refl 30145
law 30149
subst 30146 30144 2710 30148 30150
addS 2710 0
law 30152
subst 30143 30145 30141 30151 30153
refl 30136
law 30155
subst 30142 30136 30141 30154 30156
= 17113 208
refl 647
law 30159
subst 30158 70 2710 6770 30160
subst 30135 30141 30136 30157 30161
subst 30135 30136 29962 30140 30162
refl 30132
law 30164
subst 30134 647 29962 30163 30165
* 1 17113
= 29958 30167
= 29957 1
+ 5534 51
spec 30012 51 30013
s 5534
+ 3315 51
= 1 30173
= 30173 1
+ 5534 0
s 30176
+ 3315 0
s 30178
= 30179 208
add0 5534
law 30181
refl 30177
law 30183
subst 30180 30176 5534 30182 30184
addS 5534 0
law 30186
subst 30175 30177 30172 30185 30187
refl 30170
law 30189
subst 30174 30170 30172 30188 30190
= 29957 208
refl 652
law 30193
subst 30192 69 5534 7358 30194
subst 30169 30172 30170 30191 30195
subst 30169 30170 29961 30171 30196
refl 653
law 30198
subst 30168 652 29961 30197 30199
subst 29960 30132 29963 30166 30200
subst 29960 29963 29956 30131 30201
subst 29959 653 29956 30202 30199
+ 29955 51
+ 6756 3315
+ 29969 30205
+ 30206 51
= 30207 1
+ 51 29954
+ 29953 30209
+ 29969 482
+ 51 29978
= 30211 30212
* 17 28770
+ 30214 8
+ 30214 1
+ 5 30216
= 30215 30217
all 30218
spec 34 29953 3637
spec 30219 51 30220
spec 30213 29954 30221
+ 29954 51
+ 29953 30223
+ 30205 51
+ 29969 30225
= 30226 29978
= 30225 1
+ 2710 29961
+ 6756 482
= 30230 29993
spec 29985 51 29986
spec 30231 5534 30232
+ 2710 30170
+ 6756 30173
= 30235 6758
refl 30234
law 30237
subst 30236 30170 29961 30171 30238
+ 30205 1
+ 6756 30010
= 30240 30241
+ 3310 5
+ 30243 1
= 30244 29982
all 30245
spec 23 2710 3637
spec 30246 5534 30247
spec 30242 51 30248
subst 30228 30234 30229 30239 30249
subst 30228 30229 30209 30233 30250
refl 30224
law 30252
subst 30227 30223 30209 30251 30253
+ 30206 1
+ 29969 30240
= 30255 30256
+ 30214 5
+ 30258 1
= 30259 30215
all 30260
spec 23 29953 3637
spec 30261 29954 30262
spec 30257 51 30263
subst 30208 30224 30210 30254 30264
subst 30208 30210 29956 30222 30265
s 29955
= 1 30207
+ 29955 0
s 30269
+ 30206 0
s 30271
= 30272 208
add0 29955
law 30274
refl 30270
law 30276
subst 30273 30269 29955 30275 30277
addS 29955 0
law 30279
subst 30208 30270 30267 30278 30280
refl 30204
law 30282
subst 30268 30204 30267 30281 30283
= 29949 208
= 29948 1
* 1 5534
+ 30287 5
+ 1 30288
* 17 30289
* 5 3315
+ 30291 17
+ 5 30292
* 127 30293
= 30294 1
* 17 30288
+ 70 30296
* 127 30292
+ 163 30298
= 30299 1
+ 2710 30296
+ 6756 30298
= 30302 6758
= 30298 1
* 17 30287
+ 30305 69
* 127 30291
+ 30307 598
= 30308 1
+ 29953 69
+ 29969 598
= 30311 29978
refl 30310
law 30313
subst 30312 69 5534 7358 30314
+ 1 598
= 30308 30316
= 30307 1
* 17 5534
* 1 30319
* 5 29380
= 30321 59
= 29380 1
* 5534 17
spec 9891 17 9894
* 69 17
= 29386 2465
refl 30326
law 30328
subst 30327 69 5534 7358 30329
= 1 29386
spec 9902 17 9903
subst 30331 30326 30319 30332 30329
subst 30323 30326 30324 30330 30333
subst 30323 30324 29952 30325 30334
refl 30320
law 30336
subst 30322 30319 29952 30335 30337
* 2710 5534
spec 7887 5534 7888
* 70 5534
* 163 3315
= 30342 7834
refl 30341
law 30344
subst 30343 70 2710 6770 30345
= 1 30342
spec 7899 5534 7902
subst 30347 30341 30305 30348 30345
subst 30318 30341 30339 30346 30349
subst 30318 30339 30320 30340 30350
subst 30318 30320 29953 30338 30351
refl 30306
law 30353
subst 30317 30305 29953 30352 30354
subst 30309 30310 29967 30315 30355
+ 30291 1
* 127 30357
+ 30307 504
= 30358 30359
spec 28943 30287 28944
spec 30360 5 30361
subst 30304 30306 29967 30356 30362
refl 30301
law 30364
subst 30303 30296 29967 30363 30365
+ 1 30298
= 30299 30367
refl 30297
law 30369
subst 30368 70 2710 6770 30370
subst 30300 30301 29973 30366 30371
spec 28943 1 28944
spec 23426 30288 30373
subst 30295 30297 29973 30372 30374
subst 30295 29973 29955 29988 30375
= 29948 504
= 29947 1
+ 30288 1
+ 30292 5
= 30380 1
+ 30287 13
+ 30291 8
+ 5 30357
= 30383 30384
* 17 7326
+ 30386 8
+ 30386 1
+ 5 30388
= 30387 30389
all 30390
spec 34 30287 3637
spec 30391 1 30392
spec 30385 5 30393
+ 30287 8
+ 30291 18
= 30396 30357
refl 30395
law 30398
subst 30397 8 13 10596 30399
+ 30292 1
+ 30291 25
= 30401 30402
+ 30386 5
+ 30404 1
= 30405 30387
all 30406
spec 23 30287 3637
spec 30407 5 30408
spec 30403 1 30409
subst 30381 30395 30382 30400 30410
subst 30381 30382 30289 30394 30411
= 29947 13
= 29946 1
* 5 29962
* 17 17147
= 30416 1
+ 5 30287
spec 6696 30287 6697
* 5 2710
+ 6878 30420
* 17 6756
+ 7390 30422
= 30423 1
+ 5 30420
+ 17 30422
= 30426 25
= 30422 1
* 64 17
spec 5537 17 5539
* 59 17
* 69 127
= 30432 2465
refl 30431
law 30434
subst 30433 59 64 5545 30435
= 1 30432
spec 84 17 23041
subst 30437 30431 30420 30438 30435
subst 30428 30431 30429 30436 30439
subst 30428 30429 30287 30430 30440
refl 30425
law 30442
subst 30427 30420 30287 30441 30443
+ 1 30422
= 30423 30445
refl 30421
law 30447
subst 30446 6878 5 13846 30448
subst 30424 30425 30418 30444 30449
spec 28220 2710 28221
subst 30417 30421 30418 30450 30451
subst 30417 30418 30288 30419 30452
= 29946 70
refl 648
law 30455
subst 30454 647 29962 30163 30456
subst 30414 30415 30288 30453 30457
refl 649
law 30459
subst 30413 648 30288 30458 30460
subst 30378 30379 30289 30412 30461
refl 650
law 30463
subst 30377 649 30289 30462 30464
subst 30286 30290 29955 30376 30465
refl 651
law 30467
subst 30285 650 29955 30466 30468
subst 29950 30267 30204 30284 30469
subst 29950 30204 29956 30266 30470
subst 29950 29956 653 30203 30471
gen 30472
gen 30473
gen 30474
mp 657 29945 30475
intro 30476
* 16530 5
* 25672 1
s 30479
= 30478 30480
imp 30481 89
all 30482
imp 30483 89
imp 30484 89
all 30485
imp 30486 89
= 58 260
imp 30488 89
all 30489
spec 26386 208 3637
spec 486 1 3637
mp 486 30491 30492
spec 8063 127 8072
+ 208 5
= 30495 17
spec 666 5 3637
+ 6 17
= 30498 1
+ 51 13
+ 183 5
= 1 30501
= 30501 1
+ 6673 5
= 30504 1
+ 51 18
= 30506 482
refl 21513
law 30508
subst 30507 8 13 10596 30509
+ 6673 1
= 30511 6614
spec 21515 5 21516
spec 30512 1 30513
subst 30505 21513 30500 30510 30514
= 30501 13
refl 7
law 30517
subst 30516 6 6671 6717 30518
subst 30503 21512 30500 30515 30519
subst 30502 7 30500 30520 30518
+ 482 5
spec 21515 1 21516
spec 21514 5 30523
= 30498 42
refl 30495
law 30526
subst 30525 208 482 15653 30527
subst 30499 30522 30500 30524 30528
subst 30499 30500 7 30521 30529
subst 30499 7 17 3637 30530
mp 30496 30497 30531
intro 30532
mp 668 30494 30533
mp 1785 30534 3637
mp 3155 30493 30535
* 26524 5
s 29868
= 30537 30538
imp 30539 89
all 30540
imp 30541 89
imp 30542 89
all 30543
imp 30544 89
* 16530 1
* 16529 16529
* 16529 30547
s 30548
= 30546 30549
imp 30550 89
all 30551
= 482 16529
imp 30553 89
all 30554
imp 30555 89
spec 596 625 3637
spec 20521 260 20522
mp 8929 30558 20524
mp 8151 30559 3637
mp 30556 30557 30560
* 322 324
s 30562
* 30563 5
s 29853
= 30564 30565
imp 30566 89
all 30567
imp 30568 89
imp 30569 89
all 30570
imp 30571 89
* 361 26523
* 7202 30573
+ 30574 5
* 26524 30575
= 30576 30538
imp 30577 89
all 30578
imp 30579 89
* 399 16529
* 6237 30581
+ 30582 1
spec 30570 30583 3637
* 16530 30583
* 25672 30582
s 30586
= 30585 30587
spec 30578 30582 3637
= 30576 1
* 16530 30582
+ 30591 30546
* 26524 30574
+ 30593 30537
= 30594 1
+ 30591 30549
* 26523 26523
* 26523 30597
s 30598
+ 30593 30599
= 30600 1
* 757 30582
s 30602
+ 30591 30603
* 25610 30574
s 30605
+ 30593 30606
= 30607 1
+ 16530 757
* 30609 30582
s 30610
+ 26524 25610
* 30612 30574
s 30613
* 1 30574
s 30615
= 30614 30616
= 1 25701
= 25701 1
+ 399 183
* 30620 401
s 30621
+ 361 399
* 30623 363
s 30624
= 30625 1
+ 16529 757
s 30627
= 1 30612
+ 26524 1
+ 26523 1
s 30631
= 30630 30632
spec 11 16529 3637
spec 30633 757 30634
refl 30609
law 30636
subst 30629 30609 30628 30635 30637
= 30625 208
* 30623 1
+ 808 553
= 30640 30641
+ 322 5
* 30643 1
+ 20640 59
= 30644 30645
all 30646
spec 80 399 3637
spec 30647 183 30648
spec 30642 401 30649
refl 30622
law 30651
subst 30639 30621 30627 30650 30652
subst 30626 30628 30609 30638 30653
s 9773
= 25701 30655
s 1470
= 1 30623
addS 399 17
law 30659
refl 30620
law 30661
subst 30658 30620 30657 30660 30662
= 322 208
+ 361 127
= 1 30665
refl 1470
law 30667
subst 30666 1470 142 3637 30668
refl 361
law 30670
subst 30664 142 1470 30669 30671
subst 28343 30657 30620 30663 30672
refl 25672
law 30674
subst 30656 361 30620 30673 30675
subst 30619 30622 30609 30654 30676
subst 30618 25672 30609 30677 30675
refl 30611
law 30679
subst 30617 30609 25672 30678 30680
+ 30591 30602
s 30682
+ 30593 30605
s 30684
= 30685 208
= 1 30613
* 30612 1
* 26524 1
* 25610 1
+ 30689 30690
= 30688 30691
+ 30563 5
* 30693 1
* 30563 1
+ 30695 59
= 30694 30696
all 30697
spec 80 16530 3637
spec 30698 757 30699
spec 30692 30582 30700
refl 30610
law 30702
subst 30687 30610 30682 30701 30703
refl 30683
law 30705
subst 30686 30682 30610 30704 30706
addS 30591 30602
law 30708
subst 30608 30683 30611 30707 30709
subst 30608 30611 30587 30681 30710
+ 30593 208
= 30600 30712
= 1 30605
= 30605 1
* 183 6237
* 401 30581
* 30716 30717
* 363 30573
* 1 30719
= 30720 30598
* 399 7202
= 1 30722
= 30722 1
* 399 299
* 361 25353
= 30726 808
refl 30725
law 30728
subst 30727 299 401 3637 30729
+ 30291 6756
+ 5534 30731
+ 5 30732
= 1 30726
= 30726 1
+ 5 5534
* 6611 30736
* 6812 28752
= 30738 1
+ 30736 30731
+ 28752 1
+ 17 30010
= 30741 30742
spec 6639 5534 6640
spec 30743 30731 30744
* 51 30736
* 127 30736
+ 30746 30747
* 51 28752
* 142 28752
+ 30749 30750
= 30751 1
+ 30736 30747
+ 28752 30750
= 30754 30741
= 30750 1
+ 6756 30291
spec 17153 30291 17154
* 127 5534
+ 163 30759
* 142 3315
+ 161 30761
= 30762 1
+ 6756 30759
+ 3310 30761
= 30765 17151
= 30761 1
* 5 598
* 17 3187
= 30769 70
refl 30768
law 30771
subst 30770 598 3315 7845 30772
* 6756 17
spec 13305 17 13306
* 163 17
* 161 127
= 30777 2465
refl 30776
law 30779
subst 30778 163 6756 13309 30780
= 1 30777
spec 13315 17 13316
subst 30782 30776 30759 30783 30780
subst 30767 30776 30774 30781 30784
subst 30767 30774 30768 30775 30785
subst 30767 30768 30291 30773 30786
refl 30764
law 30788
subst 30766 30759 30291 30787 30789
+ 1 30761
= 30762 30791
refl 30760
law 30793
subst 30792 163 6756 13309 30794
subst 30763 30764 30757 30790 30795
* 142 25
+ 161 2291
= 30797 30798
* 260 8
+ 3061 2636
= 30800 30801
all 30802
spec 74 127 3637
spec 30803 5 30804
spec 30799 5534 30805
subst 30756 30760 30757 30796 30806
subst 30756 30757 30731 30758 30807
refl 30753
law 30809
subst 30755 30747 30731 30808 30810
+ 1 30750
= 30751 30812
= 30749 1
* 51 5534
+ 264 30815
+ 11712 29458
= 30817 1
+ 5 30815
+ 17 29458
= 30820 25
spec 56 5534 3637
refl 30819
law 30823
subst 30821 30815 5534 30822 30824
+ 1 29458
= 30817 30826
refl 30816
law 30828
subst 30827 264 5 17307 30829
subst 30818 30819 30736 30825 30830
spec 29478 5534 29479
subst 30814 30816 30736 30831 30832
refl 30748
law 30834
subst 30813 30746 30736 30833 30835
subst 30752 30753 30740 30811 30836
spec 17314 30736 17315
subst 30739 30748 30740 30837 30838
subst 30739 30740 30733 30745 30839
* 6611 299
* 6812 25353
= 30842 17312
= 25353 1
* 6673 5
* 6611 17
= 30846 1
+ 264 69
+ 11712 598
= 30849 1
+ 5 69
+ 17 598
= 30852 25
refl 30851
law 30854
subst 30853 69 5534 7358 30855
= 30849 30316
refl 30848
law 30858
subst 30857 264 5 17307 30859
subst 30850 30851 30736 30856 30860
= 29552 29555
spec 6803 17 6804
spec 30862 5 30863
subst 30847 30848 30736 30861 30864
= 25353 2710
refl 299
law 30867
subst 30866 183 6673 14095 30868
subst 30844 30845 30736 30865 30869
refl 30841
law 30871
subst 30843 299 30736 30870 30872
* 1 25353
= 30726 30874
subst 30875 399 6611 17334 30729
subst 30735 30841 30737 30873 30876
subst 30735 30737 30733 30840 30877
subst 30734 30725 30733 30878 30729
* 6673 17290
+ 17 3310
* 6611 30881
= 30882 1
+ 5534 30291
+ 17290 30884
+ 3315 30386
+ 30881 30886
= 30887 1
+ 6756 30884
+ 5 30889
+ 3310 30886
+ 17 30891
= 30892 25
= 30891 1
+ 5534 30757
+ 3310 30386
+ 3315 30896
= 30897 30010
refl 30895
law 30899
subst 30898 30757 30731 30758 30900
+ 3310 30010
+ 3315 17151
= 30902 30903
+ 2211 8
+ 2211 1
+ 5 30906
= 30905 30907
all 30908
spec 34 6756 3637
spec 30909 5534 30910
spec 30904 30291 30911
subst 30894 30895 30732 30901 30912
refl 30890
law 30914
subst 30893 30889 30732 30913 30915
+ 30881 1
+ 17 17151
= 30917 30918
spec 6639 6756 6640
spec 30919 30884 30920
subst 30888 30890 30733 30916 30921
* 51 17290
* 17 17290
+ 30923 30924
* 51 30881
* 127 30881
+ 30926 30927
= 30928 1
+ 17290 30924
+ 30881 30927
= 30931 30917
= 30927 1
+ 69 30422
* 127 3310
+ 598 30935
= 30936 1
+ 5534 30422
+ 3315 30935
= 30939 30010
= 30935 1
* 5534 127
spec 9891 127 9894
* 598 142
= 30944 6731
refl 30432
law 30946
subst 30945 69 5534 7358 30947
= 1 30944
spec 9902 127 9903
subst 30949 30432 30422 30950 30947
subst 30941 30432 30942 30948 30951
subst 30941 30942 30291 30943 30952
refl 30938
law 30954
subst 30940 30422 30291 30953 30955
+ 1 30935
= 30936 30957
refl 30934
law 30959
subst 30958 69 5534 7358 30960
subst 30937 30938 30884 30956 30961
* 127 25
+ 598 504
= 30963 30964
spec 28943 5 28944
spec 30965 6756 30966
subst 30933 30934 30884 30962 30967
refl 30930
law 30969
subst 30932 30924 30884 30968 30970
+ 1 30927
= 30928 30972
= 30926 1
+ 264 30099
* 51 3310
+ 11712 30976
= 30977 1
+ 5 30099
+ 17 30976
= 30980 25
spec 56 6756 3637
refl 30979
law 30983
subst 30981 30099 6756 30982 30984
+ 1 30976
= 30977 30986
refl 30975
law 30988
subst 30987 264 5 17307 30989
subst 30978 30979 17290 30985 30990
spec 29478 6756 29479
subst 30974 30975 17290 30991 30992
refl 30925
law 30994
subst 30973 30923 17290 30993 30995
subst 30929 30930 30885 30971 30996
spec 30862 17290 30863
subst 30883 30925 30885 30997 30998
subst 30883 30885 30733 30922 30999
* 6673 6237
* 6611 7202
= 31002 29552
refl 31001
law 31004
subst 31003 6237 17290 17338 31005
* 1 7202
= 30722 31007
refl 30716
law 31009
subst 31008 183 6673 14095 31010
subst 30724 31001 30880 31006 31011
subst 30724 30880 30733 31000 31012
subst 30724 30733 30725 30879 31013
subst 30724 30725 16529 30730 31014
subst 30723 30716 16529 31015 31010
* 26523 1
= 31017 30598
= 1 30719
= 30719 1
* 401 399
* 31021 16529
* 363 361
* 31023 26523
* 1 26523
= 31024 31025
spec 9774 399 9775
refl 31022
law 31028
subst 31026 31021 16529 31027 31029
= 1 31024
* 31023 1
* 363 808
= 31032 31033
spec 9797 399 9798
spec 31034 16529 31035
subst 31031 31022 30717 31036 31029
subst 31020 31022 30547 31030 31037
refl 30717
law 31039
subst 31019 30717 30547 31038 31040
refl 30548
law 31042
subst 31018 30547 30717 31041 31043
subst 30721 16529 30716 31016 31044
* 7202 1
* 25610 31046
* 30722 3907
= 31047 31048
* 25656 59
* 805 4010
= 31050 31051
all 31052
* 7220 59
* 1391 70
= 31054 31055
all 31056
all 31057
spec 604 183 3637
spec 31058 401 31059
spec 31053 6237 31060
spec 31049 30581 31061
subst 30715 30718 30548 31045 31062
refl 30602
law 31064
subst 30714 30602 30548 31063 31065
refl 30596
law 31067
subst 30713 30548 30602 31066 31068
subst 30601 30604 30587 30711 31069
+ 30593 1
= 30594 31071
refl 30592
law 31073
subst 31072 30546 30549 3637 31074
subst 30595 30596 30587 31070 31075
+ 30574 1
* 26524 31077
+ 30593 30689
= 31078 31079
* 30563 8
+ 30564 30695
= 31081 31082
all 31083
spec 74 16530 3637
spec 31084 30582 31085
spec 31080 1 31086
subst 30590 30592 30587 31076 31087
mp 30588 30589 31088
intro 31089
mp 30580 30584 31090
intro 31091
mp 30572 3637 31092
intro 31093
gen 31094
mp 30552 30561 31095
intro 31096
dne 31097
mp 30545 3637 31098
intro 31099
gen 31100
mp 30490 30536 31101
intro 31102
dne 31103
mp 30487 3637 31104
intro 31105
gen 31106
mp 248 3637 31107
intro 31108
dne 31109
intro 31110
intro 31111
intro 31112
intro 31113
gen 31114
gen 31115
gen 31116
gen 31117
mp 646 30477 31118
intro 31119
* 3187 69
= 31121 1
* 127 83
* 127 69
* 142 31124
= 31125 1
* 127 5536
* 161 163
= 1 31128
spec 13315 70 13316
refl 600
law 31131
subst 31129 600 31127 31130 31132
= 31125 2291
= 31124 1
* 17 163
= 1 31136
= 31136 1
= 31136 70
refl 5536
law 31140
subst 31139 70 2710 6770 31141
subst 31138 30420 30287 30441 31142
subst 31137 5536 30287 31143 31141
* 17 64
= 30759 1
* 1 69
= 30768 59
refl 31147
law 31149
subst 31148 69 5534 7358 31150
* 2710 5
spec 7887 5 7888
* 70 5
= 30776 2710
refl 31154
law 31156
subst 31155 70 2710 6770 31157
= 1 30776
spec 7899 5 7902
subst 31159 31154 31145 31160 31157
subst 31146 31154 31152 31158 31161
subst 31146 31152 31147 31153 31162
subst 31146 31147 30287 31151 31163
= 31124 504
refl 83
law 31166
subst 31165 59 64 5545 31167
subst 31135 31145 30287 31164 31168
subst 31135 30287 5536 31144 31169
refl 31123
law 31171
subst 31134 83 5536 31170 31172
subst 31126 31127 600 31133 31173
spec 29394 59 29395
subst 31122 31123 600 31174 31175
gen 31176
gen 31177
gen 31178
gen 31179
mp 605 31120 31180
intro 31181
* 17 29951
s 31183
= 1418 31184
imp 31185 89
all 31186
imp 31187 89
s 59
* 6 31189
= 31190 591
spec 31186 31189 3637
s 64
* 208 31193
* 1 1
* 1 31195
s 31196
= 31194 31197
* 6 5
s 31199
* 16759 31200
= 31201 1
+ 31195 31196
+ 31195 31203
+ 31195 31204
+ 1 31205
+ 1 31206
+ 1 31207
+ 51 31208
+ 51 31209
* 208 208
* 208 31211
s 31212
* 6 6
* 6 31214
s 31215
= 1 31216
= 31216 1
+ 31209 51
+ 589 590
+ 589 31220
+ 589 31221
+ 5 31222
+ 5 31223
+ 5 31224
+ 51 31225
+ 31226 51
= 31227 1
+ 31208 51
+ 51 31229
+ 31225 51
+ 51 31231
= 31232 482
= 31231 1
+ 51 31207
+ 1 31235
spec 29508 31207 29510
+ 31207 51
+ 1 31238
+ 31224 51
+ 5 31240
= 31241 8
= 31240 1
+ 51 31206
+ 1 31244
spec 29508 31206 29510
+ 31206 51
+ 1 31247
+ 31223 51
+ 5 31249
= 31250 8
= 31249 1
+ 51 31205
+ 1 31253
spec 29508 31205 29510
+ 31205 51
+ 1 31256
+ 31222 51
+ 5 31258
= 31259 8
= 31258 1
+ 51 31204
+ 31195 31262
+ 589 482
+ 589 1
+ 51 31265
= 31264 31266
+ 29951 8
+ 29951 1
+ 5 31269
= 31268 31270
all 31271
spec 34 31195 3637
spec 31272 51 31273
spec 31267 31204 31274
+ 31204 51
+ 31195 31276
+ 31221 51
+ 589 31278
= 31279 31265
= 31278 1
+ 51 31203
+ 31195 31282
spec 31267 31203 31274
+ 31203 51
+ 31195 31285
+ 31220 51
+ 589 31287
= 31288 31265
= 31287 1
+ 51 31196
+ 31195 31291
spec 31267 31196 31274
+ 31196 51
+ 31195 31294
+ 590 51
+ 589 31296
= 31297 31265
+ 590 1
+ 1 590
= 31299 31300
spec 15 31196 3637
spec 31301 51 31302
refl 31295
law 31304
subst 31298 31294 31291 31303 31305
+ 31220 1
+ 589 31299
= 31307 31308
+ 29951 5
+ 31310 1
= 31311 31268
all 31312
spec 23 31195 3637
spec 31313 31196 31314
spec 31309 51 31315
subst 31290 31295 31292 31306 31316
subst 31290 31292 31282 31293 31317
refl 31286
law 31319
subst 31289 31285 31282 31318 31320
+ 31221 1
+ 589 31307
= 31322 31323
spec 31313 31203 31314
spec 31324 51 31325
subst 31281 31286 31283 31321 31326
subst 31281 31283 31262 31284 31327
refl 31277
law 31329
subst 31280 31276 31262 31328 31330
+ 31222 1
+ 589 31322
= 31332 31333
spec 31313 31204 31314
spec 31334 51 31335
subst 31261 31277 31263 31331 31336
subst 31261 31263 31253 31275 31337
refl 31257
law 31339
subst 31260 31256 31253 31338 31340
+ 31223 1
+ 5 31332
= 31342 31343
spec 22 31205 28145
spec 31344 51 31345
subst 31252 31257 31254 31341 31346
subst 31252 31254 31244 31255 31347
refl 31248
law 31349
subst 31251 31247 31244 31348 31350
+ 31224 1
+ 5 31342
= 31352 31353
spec 22 31206 28145
spec 31354 51 31355
subst 31243 31248 31245 31351 31356
subst 31243 31245 31235 31246 31357
refl 31239
law 31359
subst 31242 31238 31235 31358 31360
+ 31225 1
+ 5 31352
= 31362 31363
spec 22 31207 28145
spec 31364 51 31365
subst 31234 31239 31236 31361 31366
subst 31234 31236 31209 31237 31367
refl 31230
law 31369
subst 31233 31229 31209 31368 31370
+ 31226 1
+ 51 31362
= 31372 31373
spec 21515 31208 21516
spec 31374 51 31375
subst 31228 31230 31210 31371 31376
s 31209
= 1 31227
+ 31209 0
s 31380
+ 31226 0
s 31382
= 31383 208
add0 31209
law 31385
refl 31381
law 31387
subst 31384 31380 31209 31386 31388
addS 31209 0
law 31390
subst 31228 31381 31378 31389 31391
refl 31219
law 31393
subst 31379 31219 31378 31392 31394
= 31216 208
= 31215 1
+ 1 31195
+ 1 31398
+ 51 31399
* 482 31400
+ 5 589
+ 5 31402
+ 51 31403
* 6671 31404
= 31405 1
+ 1 31204
+ 31400 31407
+ 5 31221
+ 31404 31409
= 31410 1
+ 31399 31407
+ 51 31412
+ 31403 31409
+ 51 31414
= 31415 482
= 31414 1
+ 31398 31407
+ 1 31418
+ 31402 31409
+ 5 31420
= 31421 8
= 31420 1
+ 31195 31407
+ 1 31424
+ 589 31409
+ 5 31426
= 31427 8
+ 589 8
+ 5 31265
= 31429 31430
spec 31272 1 31273
spec 31431 31204 31432
refl 31425
law 31434
subst 31428 31424 31206 31433 31435
+ 31402 1
= 31437 31430
spec 22 31195 28145
spec 31438 31407 31439
subst 31423 31425 31207 31436 31440
refl 31419
law 31442
subst 31422 31418 31207 31441 31443
+ 31403 1
+ 5 31437
= 31445 31446
spec 22 31398 28145
spec 31447 31407 31448
subst 31417 31419 31208 31444 31449
refl 31413
law 31451
subst 31416 31412 31208 31450 31452
+ 31404 1
+ 51 31445
= 31454 31455
spec 21515 31399 21516
spec 31456 31407 31457
subst 31411 31413 31209 31453 31458
* 51 31400
* 1 31400
+ 31460 31461
* 51 31404
* 5 31404
+ 31463 31464
= 31465 1
+ 31400 31461
+ 31404 31464
= 31468 31454
= 31464 1
* 1 31399
+ 52 31471
* 5 31403
+ 6878 31473
= 31474 1
+ 1 31471
+ 5 31473
= 31477 8
= 31473 1
* 1 31398
+ 31195 31480
* 5 31402
+ 589 31482
= 31483 31265
* 5 8
+ 589 59
= 31485 31486
spec 73 1 6888
spec 31487 31195 31488
refl 31481
law 31490
subst 31484 31480 31203 31489 31491
spec 31487 31398 31488
subst 31479 31481 31204 31492 31493
refl 31476
law 31495
subst 31478 31471 31204 31494 31496
+ 1 31473
= 31474 31498
refl 31472
law 31500
subst 31499 52 1 6896 31501
subst 31475 31476 31407 31497 31502
spec 6903 31399 6904
subst 31470 31472 31407 31503 31504
refl 31467
law 31506
subst 31469 31461 31407 31505 31507
+ 1 31464
= 31465 31509
= 31463 1
* 51 31399
+ 17439 31512
* 51 31403
+ 17439 31514
= 31515 1
+ 51 31512
+ 51 31514
= 31518 482
= 31514 1
* 51 31398
+ 55 31521
* 51 31402
+ 264 31523
= 31524 1
+ 1 31521
+ 5 31523
= 31527 8
= 31523 1
* 51 31195
+ 55 31530
* 51 589
+ 264 31532
= 31533 1
+ 1 31530
+ 5 31532
= 31536 8
spec 56 31195 3637
refl 31535
law 31539
subst 31537 31530 31195 31538 31540
+ 1 31532
= 31533 31542
refl 31531
law 31544
subst 31543 55 1 6792 31545
subst 31534 31535 31398 31541 31546
spec 22935 1 22936
spec 22934 31195 31548
subst 31529 31531 31398 31547 31549
refl 31526
law 31551
subst 31528 31521 31398 31550 31552
+ 1 31523
= 31524 31554
refl 31522
law 31556
subst 31555 55 1 6792 31557
subst 31525 31526 31399 31553 31558
spec 22934 31398 31548
subst 31520 31522 31399 31559 31560
refl 31517
law 31562
subst 31519 31512 31399 31561 31563
+ 1 31514
= 31515 31565
refl 31513
law 31567
subst 31566 17439 51 17520 31568
subst 31516 31517 31400 31564 31569
spec 30117 31399 30118
subst 31511 31513 31400 31570 31571
refl 31462
law 31573
subst 31510 31460 31400 31572 31574
subst 31466 31467 31408 31508 31575
spec 6803 1 6804
spec 6802 31400 31577
subst 31406 31462 31408 31576 31578
subst 31406 31408 31209 31459 31579
* 482 31211
* 6671 31214
= 31582 6800
= 31214 1
* 482 482
* 6671 6671
= 31586 1
+ 482 31398
spec 21514 31398 30523
* 1 482
+ 30115 31590
* 51 6671
* 5 6671
+ 31592 31593
= 31594 1
+ 482 31590
+ 6671 31593
= 31597 21512
= 31593 1
+ 52 31195
+ 6878 589
+ 1 589
= 31601 31602
refl 31600
law 31604
subst 31603 52 1 6896 31605
spec 6903 1 6904
subst 31599 31600 31398 31606 31607
refl 31596
law 31609
subst 31598 31590 31398 31608 31610
+ 1 31593
= 31594 31612
= 31592 1
+ 17439 264
= 31615 1
+ 51 55
+ 51 264
= 31618 482
refl 31617
law 31620
subst 31619 55 1 6792 31621
+ 1 264
= 31615 31623
refl 30116
law 31625
subst 31624 17439 51 17520 31626
subst 31616 31617 482 31622 31627
spec 30117 1 30118
subst 31614 30116 482 31628 31629
refl 31591
law 31631
subst 31613 30115 482 31630 31632
subst 31595 31596 31588 31611 31633
spec 6802 482 31577
subst 31587 31591 31588 31634 31635
subst 31587 31588 31400 31589 31636
* 482 208
* 6671 6
= 31639 6800
refl 31638
law 31641
subst 31640 208 482 15653 31642
* 1 6
= 31214 31644
refl 31211
law 31646
subst 31645 208 482 15653 31647
subst 31584 31638 31585 31643 31648
subst 31584 31585 31400 31637 31649
refl 31581
law 31651
subst 31583 31211 31400 31650 31652
* 1 31214
= 31215 31654
refl 31212
law 31656
subst 31655 208 482 15653 31657
subst 31397 31581 31401 31653 31658
subst 31397 31401 31209 31580 31659
refl 31213
law 31661
subst 31396 31212 31209 31660 31662
subst 31218 31378 31219 31395 31663
subst 31218 31219 31210 31377 31664
subst 31217 31213 31210 31665 31662
+ 51 482
+ 51 31398
* 31667 31668
+ 51 6671
+ 51 31402
* 31670 31671
= 31672 1
+ 1 31407
+ 51 31674
+ 31668 31675
+ 5 31409
+ 51 31677
+ 31671 31678
= 31679 1
+ 31398 31675
+ 51 31681
+ 31402 31678
+ 51 31683
= 31684 482
= 31683 1
+ 31195 31675
+ 1 31687
+ 589 31678
+ 5 31689
= 31690 8
= 31689 1
+ 31195 31674
+ 51 31693
+ 589 31677
+ 51 31695
= 31696 482
= 31695 1
spec 31431 31407 31432
subst 31698 31425 31207 31436 31699
refl 31694
law 31701
subst 31697 31693 31207 31700 31702
spec 31267 31674 31274
subst 31692 31694 31235 31703 31704
refl 31688
law 31706
subst 31691 31687 31235 31705 31707
spec 31438 31675 31439
subst 31686 31688 31236 31708 31709
subst 31686 31236 31209 31237 31710
refl 31682
law 31712
subst 31685 31681 31209 31711 31713
+ 31671 1
+ 51 31437
= 31715 31716
spec 21515 31398 21516
spec 31717 31675 31718
subst 31680 31682 31210 31714 31719
* 51 31668
* 482 31668
+ 31721 31722
* 51 31671
* 6671 31671
+ 31724 31725
= 31726 1
+ 31668 31722
+ 31671 31725
= 31729 31715
= 31725 1
+ 1 31203
+ 31668 31732
+ 5 31220
+ 31671 31734
= 31735 1
+ 31398 31732
+ 51 31737
+ 31402 31734
+ 51 31739
= 31740 482
= 31739 1
+ 31195 31732
+ 1 31743
+ 589 31734
+ 5 31745
= 31746 8
spec 31431 31203 31432
refl 31744
law 31749
subst 31747 31743 31407 31748 31750
spec 31438 31732 31439
subst 31742 31744 31674 31751 31752
refl 31738
law 31754
subst 31741 31737 31674 31753 31755
spec 31717 31732 31718
subst 31736 31738 31675 31756 31757
* 1 31668
+ 31721 31759
* 5 31671
+ 31724 31761
= 31762 1
+ 31668 31759
+ 31671 31761
= 31765 31715
= 31761 1
+ 52 31480
+ 6878 31482
= 31769 1
+ 1 31480
+ 5 31482
= 31772 8
refl 31771
law 31774
subst 31773 31480 31203 31489 31775
+ 1 31482
= 31769 31777
refl 31768
law 31779
subst 31778 52 1 6896 31780
subst 31770 31771 31732 31776 31781
spec 6903 31398 6904
subst 31767 31768 31732 31782 31783
refl 31764
law 31785
subst 31766 31759 31732 31784 31786
+ 1 31761
= 31762 31788
= 31724 1
+ 17439 31521
+ 17439 31523
= 31792 1
+ 51 31521
+ 51 31523
= 31795 482
refl 31794
law 31797
subst 31796 31521 31398 31550 31798
= 31792 31554
refl 31791
law 31801
subst 31800 17439 51 17520 31802
subst 31793 31794 31668 31799 31803
spec 30117 31398 30118
subst 31790 31791 31668 31804 31805
refl 31760
law 31807
subst 31789 31721 31668 31806 31808
subst 31763 31764 31733 31787 31809
spec 6802 31668 31577
subst 31731 31760 31733 31810 31811
subst 31731 31733 31675 31758 31812
refl 31728
law 31814
subst 31730 31722 31675 31813 31815
+ 1 31725
= 31726 31817
refl 31723
law 31819
subst 31818 31721 31668 31806 31820
subst 31727 31728 31676 31816 31821
* 31670 1
+ 55 6800
= 31823 31824
spec 6803 482 6804
spec 31825 31668 31826
subst 31673 31723 31676 31822 31827
subst 31673 31676 31210 31720 31828
* 208 1
s 31830
* 31667 31831
* 31670 31200
= 31833 31823
= 31200 1
+ 31398 51
+ 31402 51
= 31837 1
+ 51 31195
+ 1 31839
spec 29508 31195 29510
+ 31195 51
+ 1 31842
+ 589 51
+ 5 31844
= 31845 8
= 31265 31602
spec 15 31195 3637
spec 31847 51 31848
refl 31843
law 31850
subst 31846 31842 31839 31849 31851
spec 31438 51 31439
subst 31838 31843 31840 31852 31853
subst 31838 31840 31668 31841 31854
s 31398
= 1 31837
+ 31398 0
s 31858
+ 31402 0
s 31860
= 31861 208
add0 31398
law 31863
refl 31859
law 31865
subst 31862 31858 31398 31864 31866
addS 31398 0
law 31868
subst 31838 31859 31856 31867 31869
refl 31836
law 31871
subst 31857 31836 31856 31870 31872
= 31200 208
= 31199 1
* 482 1
* 6671 5
= 31877 1
+ 55 31195
+ 264 589
= 31880 31602
refl 31879
law 31882
subst 31881 55 1 6792 31883
spec 6802 1 31577
subst 31878 31879 31398 31884 31885
= 31199 64
refl 31830
law 31888
subst 31887 208 482 15653 31889
subst 31875 31876 31398 31886 31890
refl 31831
law 31892
subst 31874 31830 31398 31891 31893
subst 31835 31856 31836 31873 31894
subst 31835 31836 31668 31855 31895
refl 31832
law 31897
subst 31834 31831 31668 31896 31898
* 1 31200
= 31201 31900
s 208
= 16759 1
+ 482 51
+ 6671 51
= 31905 1
+ 51 15627
+ 51 6695
= 31908 482
refl 31907
law 31910
subst 31909 15627 482 15629 31911
spec 21514 51 30523
subst 31906 31907 31667 31912 31913
s 482
= 1 31905
+ 482 0
s 31917
+ 6671 0
s 31919
= 31920 208
add0 482
law 31922
refl 31918
law 31924
subst 31921 31917 482 31923 31925
addS 482 0
law 31927
subst 31906 31918 31915 31926 31928
refl 31904
law 31930
subst 31916 31904 31915 31929 31931
= 16759 208
refl 31902
law 31934
subst 31933 208 482 15653 31935
subst 31903 31915 31904 31932 31936
subst 31903 31904 31667 31914 31937
* 31902 31831
refl 31939
law 31940
subst 31901 31902 31667 31938 31941
subst 31202 31832 31669 31899 31942
subst 31202 31669 31210 31829 31943
subst 31202 31210 31213 31666 31944
subst 31198 208 5 11114 31945
mp 31191 31192 31946
intro 31947
mp 31188 3637 31948
intro 31949
gen 31950
mp 211 11107 31951
intro 31952
dne 31953
intro 31954
gen 31955
mp 597 31182 31956
intro 31957
mp 207 17818 9260
intro 31959
gen 31960
mp 588 31958 31961
intro 31962
imp 575 89
all 31964
= 26906 17
imp 31966 89
all 31967
imp 31968 89
imp 31969 89
imp 853 31970
imp 31971 89
imp 31972 89
all 31973
imp 31974 89
* 208 5
spec 565 31976 3637
spec 31975 17 31977
imp 861 89
all 31979
imp 31980 89
spec 31979 1 3637
imp 26913 861
* 626 1
+ 31984 5
= 31985 401
imp 31986 89
all 31987
imp 31988 89
imp 31989 89
imp 16259 31990
imp 31991 89
imp 31992 16268
all 31993
= 568 363
imp 31995 89
all 31996
imp 31997 89
imp 31998 89
imp 289 31999
imp 32000 89
= 363 291
imp 32002 89
all 32003
imp 32004 89
imp 32005 89
imp 289 32006
imp 32007 89
imp 32001 32008
all 32009
all 32010
spec 579 127 3637
spec 32011 17 32012
spec 31994 5 32013
spec 31983 1 32014
mp 575 32015 3637
mp 298 31982 32016
intro 32017
mp 31981 3637 32018
intro 32019
gen 32020
mp 31965 31978 32021
intro 32022
dne 32023
gen 32024
gen 32025
gen 32026
mp 586 31963 32027
intro 32028
mp 574 3637 27052
intro 32030
dne 32031
mp 289 3637 32032
mp 572 3637 3637
intro 32034
intro 32035
mp 574 3637 32036
intro 32037
dne 32038
spec 709 1 3637
= 1 27065
subst 32041 568 142 3637 27073
subst 8986 568 291 27074 32042
mp 292 32040 32043
intro 32044
mp 711 3637 32045
intro 32046
gen 32047
mp 571 32039 32048
intro 32049
dne 32050
mp 295 32033 32051
intro 32052
intro 32053
gen 32054
gen 32055
gen 32056
gen 32057
mp 580 32029 32058
intro 32059
= 554 183
imp 32061 89
all 32062
imp 32063 89
imp 32064 89
imp 552 32065
imp 32066 89
imp 32067 89
all 32068
imp 32069 89
imp 564 32070
all 32071
= 11119 0
imp 32073 89
all 32074
imp 32075 89
imp 32076 89
imp 11118 32077
imp 32078 89
imp 32079 89
all 32080
imp 32081 89
ind 564
+ 58 0
= 32084 0
imp 32085 89
all 32086
imp 32087 89
imp 32088 89
imp 486 32089
imp 32090 89
spec 32080 0 3637
mp 486 3637 30492
* 208 0
+ 32094 0
= 32095 0
spec 32086 0 3637
* 6 0
+ 32098 0
= 32099 1
mul0 208
law 32101
add0 32094
law 32103
subst 32100 32094 0 32102 32104
mp 32096 32097 32105
intro 32106
mp 32088 32093 32107
intro 32108
mp 32091 32092 32109
intro 32110
mp 32082 32083 32111
+ 808 5
= 32113 399
imp 32114 89
all 32115
imp 32116 89
imp 32117 89
imp 8055 32118
imp 32119 89
imp 32120 89
all 32121
imp 32122 89
mp 558 3637 3637
intro 32124
intro 32125
mp 560 3637 32126
intro 32127
dne 32128
+ 20640 5
= 32130 361
imp 32131 89
all 32132
imp 32133 89
imp 32134 89
imp 11145 32135
imp 32136 89
imp 32137 89
all 32138
imp 32139 89
= 6 399
imp 32141 89
= 16473 361
imp 32143 89
all 32144
imp 32145 89
+ 808 183
= 32147 399
imp 32148 89
all 32149
imp 32150 89
imp 32151 89
imp 32146 32152
imp 32153 89
spec 32138 6 3637
imp 6694 89
imp 32156 18616
imp 8067 32157
spec 225 6 3637
spec 32158 399 32159
mp 26293 32160 3637
mp 32142 32161 3637
mp 32146 3637 32162
+ 553 6
= 32164 183
spec 32149 1 3637
+ 805 183
= 32167 1
s 554
s 27095
= 32170 208
refl 32169
law 32172
subst 32171 554 17 3637 32173
addS 553 5
law 32175
subst 32168 32169 183 32174 32176
mp 32165 32166 32177
intro 32178
mp 32151 32163 32179
intro 32180
mp 32154 32155 32181
intro 32182
mp 32140 3637 32183
intro 32184
+ 808 0
= 32186 399
imp 32187 89
all 32188
imp 32189 89
imp 32190 89
imp 8933 32191
imp 32192 89
spec 32138 0 3637
spec 486 127 3637
mp 8933 3637 32195
* 399 208
+ 32197 0
= 32198 183
spec 32188 208 3637
+ 27484 0
= 32201 1
+ 553 399
= 27330 1
+ 64 1
+ 64 183
= 32205 32206
= 1 361
= 1 183
refl 6
law 32210
subst 32209 6 399 3637 32211
refl 399
law 32213
subst 32208 399 6 32212 32214
+ 58 6
refl 32216
law 32217
subst 32207 6 399 32215 32218
subst 32204 32164 183 32177 32219
mulS 399 1
law 32221
add0 32197
law 32223
subst 32202 32197 32203 32222 32224
subst 32202 32203 183 32220 32225
mp 32199 32200 32226
intro 32227
mp 32190 32196 32228
intro 32229
mp 32193 32194 32230
intro 32231
mp 32140 3637 32232
intro 32233
mp 32142 32185 32234
intro 32235
dne 32236
mp 32140 3637 32237
intro 32238
gen 32239
mp 557 32129 32240
intro 32241
dne 32242
intro 32243
mp 560 3637 27222
intro 32245
dne 32246
mp 552 32244 32247
mp 32123 3637 32248
intro 32249
gen 32250
mp 563 3637 32251
intro 32252
dne 32253
intro 32254
gen 32255
mp 32072 32112 32256
gen 32257
mp 566 32060 32258
intro 32259
imp 18621 534
imp 495 32261
all 32262
imp 32263 538
imp 32264 89
imp 32265 89
imp 495 32266
imp 32267 89
imp 32268 89
all 32269
imp 32270 89
imp 546 32271
all 32272
imp 2949 534
imp 495 32274
all 32275
imp 32276 215
imp 32277 89
imp 32278 89
imp 495 32279
imp 32280 89
imp 32281 89
all 32282
imp 32283 89
ind 546
= 59 183
imp 32286 89
all 32287
imp 32288 89
imp 2949 32289
imp 495 32290
all 32291
imp 117 89
imp 32292 32293
imp 32294 89
imp 32295 89
imp 486 32296
imp 32297 89
spec 32282 208 3637
= 482 0
imp 32300 89
all 32301
imp 32302 89
spec 196 0 3637
spec 5986 1 5987
spec 5985 0 32305
mp 495 32306 3637
mp 2949 32307 3637
mp 32303 32304 32308
intro 32309
dne 32310
intro 32311
intro 32312
gen 32313
mp 32292 3637 32314
mp 117 32315 26888
intro 32316
mp 32295 32093 32317
intro 32318
mp 32298 32299 32319
intro 32320
mp 32284 32285 32321
= 8 361
imp 32323 89
all 32324
imp 32325 89
imp 32326 534
imp 495 32327
all 32328
imp 872 89
imp 32329 32330
imp 32331 89
imp 32332 89
imp 495 32333
imp 32334 89
imp 32335 89
all 32336
imp 32337 89
* 5 183
= 482 32339
imp 32340 89
all 32341
imp 32342 89
* 17 399
= 59 32344
imp 32345 89
all 32346
imp 32347 89
imp 18621 32348
imp 495 32349
all 32350
= 128 32339
imp 32352 89
all 32353
imp 32354 89
imp 32355 89
imp 32351 32356
imp 32357 89
imp 32358 89
imp 32343 32359
imp 32360 89
spec 32336 31644 3637
spec 502 1 3637
spec 501 6 32363
mp 495 32364 3637
spec 486 5 3637
mp 9280 32365 32366
mp 32343 3637 32367
imp 32209 89
spec 7375 183 7377
imp 613 661
imp 495 32371
spec 32372 1 3637
mp 495 32373 3637
spec 517 17 8056
spec 224 183 29833
mp 18621 32376 3637
mp 32369 32377 3637
mp 552 32375 32378
mp 530 32374 32379
mp 534 32370 32380
mp 32348 3637 32381
intro 32382
= 64 32339
spec 32346 5 3637
= 2710 32344
subst 2937 1 183 3637 4049
* 1 399
= 553 32388
spec 66 183 3637
spec 32389 5 32390
subst 32386 183 1 32387 32391
mp 32384 32385 32392
intro 32393
mp 32348 3637 32394
intro 32395
mp 32369 32383 32396
intro 32397
dne 32398
intro 32399
intro 32400
gen 32401
mp 32351 3637 32402
= 8 32339
imp 32404 89
all 32405
imp 32406 89
spec 11351 1 11352
spec 27702 31644 32408
mp 136 32409 3637
spec 525 1 3637
spec 524 6 32411
mp 9280 32412 32366
mp 32407 32410 32413
mp 32355 32403 32414
intro 32415
mp 32358 32368 32416
intro 32417
mp 32361 32362 32418
intro 32419
intro 32420
mp 136 3637 3637
intro 32422
intro 32423
mp 539 3637 32424
intro 32425
dne 32426
mp 136 32421 32427
intro 32428
mp 537 3637 3637
intro 32430
intro 32431
mp 539 3637 32432
intro 32433
dne 32434
mp 537 32429 32435
intro 32436
mp 540 3637 3637
intro 32438
intro 32439
mp 542 3637 32440
intro 32441
dne 32442
mp 540 32437 32443
intro 32444
mp 542 3637 26259
intro 32446
dne 32447
mp 495 32445 32448
intro 32449
mp 543 32450 3637
mp 32338 3637 32451
intro 32452
gen 32453
mp 545 3637 32454
intro 32455
dne 32456
intro 32457
gen 32458
mp 32273 32322 32459
gen 32460
mp 548 32260 32461
intro 32462
+ 7390 1
= 32464 69
imp 32465 89
all 32466
imp 32467 89
= 25 7390
imp 32469 89
all 32470
imp 32471 89
= 128 28931
imp 32473 89
all 32474
imp 32475 89
+ 28931 1
= 32477 5
imp 32478 89
all 32479
imp 32480 89
imp 32481 136
imp 32476 32482
spec 27703 6878 27704
spec 32483 59 32484
= 5 6878
imp 3202 136
spec 125 5 3637
spec 32487 6878 32488
= 1 7390
refl 6878
law 32491
subst 32490 6878 5 13846 32492
mp 32486 32489 32493
mp 32472 32485 32494
= 32477 163
imp 32496 89
all 32497
imp 32498 89
imp 495 32499
imp 7948 32500
= 162 3093
imp 32502 89
all 32503
imp 32504 89
imp 123 32505
imp 19338 32506
all 32507
= 8521 163
imp 32509 89
all 32510
imp 32511 89
imp 123 32512
imp 8981 32513
all 32514
all 32515
spec 172 5 3637
spec 32516 5 32517
spec 32508 51 32518
spec 32501 1 32519
mp 7944 32520 7970
mp 495 32521 3637
mp 32468 32495 32522
intro 32523
gen 32524
gen 32525
mp 526 32463 32526
intro 32527
+ 6699 1
= 32529 6695
imp 32530 89
all 32531
imp 32532 89
= 6837 18
imp 32534 89
all 32535
imp 32536 89
imp 32537 2674
all 32538
spec 181 5 3637
spec 32539 1 32540
spec 179 51 32541
= 184 6695
imp 32543 89
all 32544
imp 32545 89
= 32529 183
imp 32547 89
all 32548
imp 32549 89
+ 6623 1
= 32551 399
imp 32552 89
all 32553
imp 32554 89
= 32551 5
imp 32556 89
all 32557
imp 32558 89
imp 8067 32559
imp 32555 32560
+ 6625 1
= 32562 17
imp 32563 89
all 32564
imp 32565 89
= 32562 5
imp 32567 89
all 32568
imp 32569 89
imp 123 32570
imp 32566 32571
all 32572
spec 140 6695 3637
spec 32573 6 32574
spec 32561 15627 32575
= 6695 6
imp 6701 32559
spec 125 6695 3637
spec 32578 6 32579
subst 32209 6 6671 6717 32211
subst 6701 6671 6 32581 6698
mp 32577 32580 32582
mp 32550 32576 32583
= 7 6695
imp 32585 89
all 32586
imp 32587 89
imp 201 8067
imp 8994 32589
spec 14799 208 14800
spec 32590 15627 32591
mp 188 32592 3637
= 208 15627
spec 15622 15627 15623
subst 15630 15627 482 15629 15644
subst 15621 482 15627 32596 15653
mp 32594 32595 32597
mp 32588 32593 32598
mp 32546 32584 32599
mp 32533 32542 32600
intro 32601
gen 32602
gen 32603
mp 519 32528 32604
intro 32605
= 2291 598
imp 32607 89
all 32608
imp 32609 89
* 127 64
= 32611 69
spec 32608 64 3637
* 142 5534
= 32614 1
* 504 5
* 3093 17
= 32617 2710
refl 32616
law 32619
subst 32618 504 17 3637 32620
= 1 32617
spec 7864 5 7869
subst 32622 32616 32611 32623 32620
subst 32615 32616 69 32621 32624
mp 32612 32613 32625
intro 32626
mp 32610 3637 32627
intro 32628
gen 32629
mp 507 3637 32630
intro 32631
dne 32632
intro 32633
gen 32634
gen 32635
gen 32636
mp 516 32606 32637
intro 32638
+ 17439 1
= 32640 69
imp 32641 89
all 32642
imp 32643 89
= 482 17439
imp 32645 89
all 32646
imp 32647 89
= 32640 5
imp 32649 89
all 32650
imp 32651 89
imp 32652 495
imp 32648 32653
spec 5986 17439 5987
spec 32654 59 32655
= 51 17439
imp 11231 495
spec 125 51 3637
spec 32658 17439 32659
= 1 17439
refl 17439
law 32662
subst 32661 17439 51 17520 32663
mp 32657 32660 32664
mp 32648 32656 32665
= 32640 163
imp 32667 89
all 32668
imp 32669 89
imp 495 32670
imp 738 32671
= 27750 3093
imp 32673 89
all 32674
imp 32675 89
imp 123 32676
imp 609 32677
all 32678
spec 27765 5 27766
spec 32679 51 32680
spec 32672 1 32681
mp 491 32682 3637
mp 495 32683 3637
mp 32644 32666 32684
intro 32685
intro 32686
gen 32687
gen 32688
mp 503 32639 32689
intro 32690
gen 9286
mp 487 32691 32692
intro 32693
= 51 310
imp 32695 89
all 32696
imp 32697 89
imp 32698 89
imp 308 32699
imp 32700 89
imp 17410 32701
imp 466 32702
all 32703
all 32704
imp 32705 17429
imp 32706 89
imp 32707 89
imp 17403 32708
imp 32709 89
imp 32710 89
all 32711
imp 32712 89
spec 479 51 3637
= 301 17471
imp 32715 89
all 32716
imp 32717 89
+ 17476 299
= 51 32719
imp 32720 89
all 32721
imp 32722 89
imp 32723 89
imp 32718 32724
imp 32725 89
imp 17468 32726
imp 466 32727
all 32728
all 32729
imp 32730 17489
imp 32731 89
imp 32732 89
imp 17453 32733
imp 32734 89
spec 32711 51 3637
mp 32730 3637 17591
mp 17453 32737 17563
intro 32738
mp 32732 17564 32739
intro 32740
mp 32735 32736 32741
intro 32742
mp 32713 32714 32743
intro 32744
mp 481 32694 32745
intro 32746
mp 258 3637 9255
spec 14799 1 14800
spec 8069 5 32749
mp 201 32750 3637
mp 219 32751 3637
mp 17568 17569 32752
intro 32753
dne 32754
intro 32755
mp 456 32748 32756
intro 32757
intro 32758
gen 32759
gen 32760
mp 462 32747 32761
intro 32762
mp 201 3637 27559
intro 32764
dne 32765
intro 32766
gen 32767
gen 32768
mp 256 32763 32769
intro 32770
imp 2937 89
spec 224 5 29833
mp 219 32773 10870
spec 32487 1 32488
subst 2937 1 5 3637 4049
mp 119 32775 32776
mp 123 3637 32777
intro 32778
mp 32772 32774 32779
intro 32780
gen 32781
gen 32782
mp 252 32771 32783
intro 32784
imp 132 89
= 236 235
= 235 13277
imp 32788 8121
imp 1785 32789
= 13277 236
imp 32791 2892
imp 2674 32792
all 32793
spec 241 5 3637
spec 32794 17 32795
spec 32790 1 32796
imp 32330 613
spec 221 17 3637
spec 32798 5 32799
mp 32786 32800 3637
mp 624 32797 32801
* 127 6
= 1 32803
refl 235
law 32805
subst 32804 235 236 3637 32806
mp 32787 32802 32807
subst 2321 5 17 32808 6726
mp 37 3637 32809
intro 32810
= 13277 235
imp 32812 14496
imp 147 32813
* 142 208
= 32815 236
imp 32816 8739
imp 10652 32817
all 32818
spec 241 17 3637
spec 32819 5 32820
spec 32814 1 32821
mp 132 32822 3637
mp 237 32823 3637
mp 37 3637 32824
intro 32825
mp 32786 32811 32826
intro 32827
dne 32828
intro 32829
gen 32830
gen 32831
gen 32832
mp 245 32785 32833
intro 32834
= 31644 0
= 142 143
= 1 17322
refl 8466
law 32839
subst 32838 8466 127 8468 32840
subst 32837 0 1 9258 32841
subst 4706 128 17 3637 32842
intro 32843
= 32205 0
= 23027 0
imp 32846 206
spec 233 64 3637
spec 32847 1 32848
+ 5534 5
= 32850 1
= 1 32339
mulS 1 5
law 32853
refl 31644
law 32855
subst 32852 31644 32205 32854 32856
subst 32851 31644 0 3637 32857
mp 32845 32849 32858
mp 206 32844 32859
intro 32860
+ 32803 31644
+ 32803 0
= 32862 32863
+ 1 32339
= 32865 15632
= 32339 0
imp 32866 32867
+ 1 32344
= 32869 13
= 32344 5
imp 32870 32871
all 32872
spec 46 31644 3637
spec 32873 0 32874
spec 32868 32803 32875
* 142 183
+ 32877 32339
= 32878 1
* 128 6
* 6778 183
= 32881 1
* 17 6
* 127 183
= 32884 1
+ 32877 0
= 1 32886
add0 32803
law 32888
refl 32863
law 32890
subst 32887 32863 32803 32889 32891
= 1 32877
refl 32803
law 32894
subst 32893 32803 32883 3637 32895
subst 32885 32803 32863 32892 32896
* 1 183
= 32881 32898
refl 32880
law 32900
subst 32899 128 17 3637 32901
subst 32882 32883 32863 32897 32902
+ 6756 127
+ 64 32904
+ 1 32905
= 1 32881
* 10164 6671
+ 5 142
* 32909 6673
= 32910 1
+ 1 64
+ 32912 32904
+ 30736 1
+ 5 23027
= 32914 32915
spec 22 64 28145
spec 32916 32904 32917
* 1 6671
* 127 6671
+ 32919 32920
* 5 6673
* 142 6673
+ 32922 32923
= 32924 1
+ 32912 32920
+ 30736 32923
= 32927 32914
= 32923 1
+ 127 6756
spec 6629 6756 6630
+ 28931 163
+ 7422 161
= 32933 1
+ 127 163
+ 142 161
= 32936 143
refl 32935
law 32938
subst 32937 163 6756 13309 32939
= 32933 17305
spec 53 127 3637
refl 32932
law 32943
subst 32941 28931 127 32942 32944
subst 32934 32935 32930 32940 32945
* 142 482
+ 7422 2291
= 32947 32948
spec 30803 51 30804
spec 32949 5 32950
subst 32929 32932 32930 32946 32951
subst 32929 32930 32904 32931 32952
refl 32926
law 32954
subst 32928 32920 32904 32953 32955
+ 1 32923
= 32924 32957
= 32922 1
+ 52 64
+ 6878 5534
+ 1 5534
= 32961 32962
refl 32960
law 32964
subst 32963 52 1 6896 32965
spec 6903 5 6904
subst 32959 32960 32912 32966 32967
refl 32921
law 32969
subst 32958 32919 32912 32968 32970
subst 32925 32926 32913 32956 32971
* 32909 1
+ 59 2291
= 32973 32974
spec 79 127 28261
spec 32975 6671 32976
subst 32911 32921 32913 32972 32977
subst 32911 32913 32906 32918 32978
* 10164 6
* 32909 183
= 32981 32973
refl 32980
law 32983
subst 32982 6 6671 6717 32984
spec 6629 1 6630
subst 32899 128 10164 32986 32901
subst 32882 32980 32908 32985 32987
subst 32882 32908 32906 32979 32988
subst 32907 32880 32906 32989 32901
+ 32904 32912
+ 3310 142
+ 32992 30736
= 32993 1
+ 64 127
+ 1 32995
+ 6756 32996
+ 5534 142
+ 5 32998
+ 3310 32999
= 33000 1
+ 6756 32995
+ 1 33002
+ 3310 32998
+ 5 33004
= 33005 8
+ 3310 23027
+ 5534 17151
= 33007 33008
spec 30909 64 30910
spec 33009 127 33010
refl 33003
law 33012
subst 33006 33002 32905 33011 33013
spec 30909 1 30910
spec 29984 32995 33015
subst 33001 33003 32906 33014 33016
+ 127 32912
+ 6756 33018
+ 142 30736
+ 3310 33020
= 33021 17151
= 33020 1
+ 127 64
+ 1 33024
+ 142 5534
+ 5 33026
= 33027 8
spec 6629 64 6630
refl 33025
law 33030
subst 33028 33024 32995 33029 33031
spec 6819 64 28567
subst 33023 33025 32996 33032 33033
refl 33019
law 33035
subst 33022 33018 32996 33034 33036
+ 32992 1
+ 3310 143
= 33038 33039
+ 2211 5
+ 33041 1
= 33042 30905
all 33043
spec 23 6756 3637
spec 33044 127 33045
spec 33040 32912 33046
subst 32994 33019 32997 33037 33047
subst 32994 32997 32906 33017 33048
+ 32904 31644
+ 32992 32339
= 33051 33038
= 32339 1
= 32339 59
subst 33054 6 6671 6717 32856
subst 33053 32919 32912 32968 33055
refl 33050
law 33057
subst 33052 31644 32912 33056 33058
= 32878 32865
= 32877 1
= 32877 2291
subst 33062 6 6671 6717 32895
subst 33061 32920 32904 32953 33063
refl 32862
law 33065
subst 33060 32803 32904 33064 33066
subst 32879 33050 32991 33059 33067
subst 32879 32991 32906 33049 33068
subst 32879 32906 32880 32990 33069
subst 32879 32880 32863 32903 33070
mp 32864 32876 33071
mp 32836 32861 33072
mp 14496 3637 33073
intro 33074
gen 33075
mp 131 3637 33076
intro 33077
dne 33078
intro 33079
intro 33080
gen 33081
gen 33082
gen 33083
mp 242 32835 33084
intro 33085
+ 5 208
= 33087 0
= 208 0
imp 33088 33089
imp 232 33090
all 33091
= 15632 0
imp 33093 257
ind 232
mp 33094 33095 9255
= 9 0
nz 8
law 33098
s 18
= 33100 1
+ 17 6
= 1 33102
addS 5 1
law 33104
refl 33087
law 33106
subst 33103 33087 9 33105 33107
subst 33101 33087 0 3637 33108
mp 33097 33099 33109
intro 33110
dne 33111
intro 33112
intro 33113
gen 33114
mp 33092 33096 33115
gen 33116
mp 234 33086 33117
intro 33118
spec 16746 1 16747
mp 123 33120 3637
mp 202 33121 3637
mp 201 32750 33122
mp 219 33123 3637
mp 17568 17569 33124
intro 33125
dne 33126
intro 33127
intro 33128
gen 33129
gen 33130
mp 230 33119 33131
intro 33132
spec 1778 1 3637
= 18742 1
= 1 148
refl 150
law 33137
subst 33136 150 17 3637 33138
subst 2976 17 150 33139 7020
= 18742 143
+ 51 10164
+ 127 208
+ 142 6
= 1 33144
= 33144 1
+ 142 6671
= 33147 1
+ 51 6778
= 33149 482
refl 6815
law 33151
subst 33150 128 10164 32986 33152
spec 6684 1 6690
subst 33148 6815 33142 33153 33154
= 33144 143
refl 33143
law 33157
subst 33156 208 482 15653 33158
subst 33146 6814 33142 33155 33159
subst 33145 33143 33142 33160 33158
+ 6611 1
+ 6812 5
= 33163 1
+ 6812 1
= 33165 6683
spec 21515 127 21516
spec 33166 1 33167
subst 33164 6815 33142 33153 33168
= 18742 13
refl 400
law 33171
subst 33170 399 6611 17334 33172
subst 33135 33162 33142 33169 33173
subst 33135 33142 33143 33161 33174
subst 33141 208 5 11114 33175
subst 33135 150 17 33140 33176
mp 1743 33134 33177
intro 33178
mp 1780 3637 33179
intro 33180
gen 33181
mp 211 17819 33182
intro 33183
dne 33184
mp 1746 3637 33185
intro 33186
= 127 128
subst 33188 0 1 9258 13868
subst 8717 25 5 3637 33189
mp 37 3637 33190
intro 33191
dne 33192
mp 1746 3637 33193
intro 33194
mp 207 33187 33195
intro 33196
dne 33197
mp 1746 3637 33198
intro 33199
gen 33200
mp 122 3637 33201
intro 33202
dne 33203
intro 33204
intro 33205
gen 33206
gen 33207
mp 226 33133 33208
intro 33209
imp 253 18562
all 33211
imp 221 33212
all 33213
imp 112 89
imp 33215 2949
all 33216
ind 221
mp 112 3637 9193
intro 33219
dne 33220
intro 33221
gen 33222
mp 33217 33218 33223
spec 190 1 3637
spec 189 17 33225
spec 32798 1 3637
imp 872 8961
spec 190 17 3637
spec 33228 1 33229
mp 136 33230 3637
subst 8937 208 5 11114 33231
mp 1746 3637 33232
intro 33233
mp 538 33227 33234
mp 530 33226 33235
subst 32326 208 5 11114 33236
mp 7979 3637 33237
intro 33238
gen 33239
mp 211 17819 33240
intro 33241
dne 33242
mp 18562 3637 33243
intro 33244
spec 112 6 3637
subst 18621 0 1 9258 33246
mp 18562 3637 33247
intro 33248
mp 207 33245 33249
intro 33250
dne 33251
intro 33252
gen 33253
intro 33254
gen 33255
mp 33214 33224 33256
mp 222 33210 33257
intro 33258
imp 33089 89
= 6 208
imp 33261 89
all 33262
imp 33263 89
imp 33260 33264
imp 213 33265
all 33266
= 0 208
imp 33268 89
all 33269
imp 33270 89
imp 2767 33271
ind 213
dne 12299
intro 33274
mp 33272 33273 33275
= 208 208
spec 33262 1 3637
refl 208
law 33279
mp 33277 33278 33280
intro 33281
intro 33282
intro 33283
gen 33284
mp 33267 33276 33285
mp 214 33259 33286
intro 33287
spec 125 1 3637
spec 124 5 33289
subst 2321 5 1 3637 6726
mp 2937 33290 33291
mp 219 32751 33292
mp 17568 17569 33293
intro 33294
intro 33295
gen 33296
gen 33297
mp 205 33288 33298
intro 33299
nz 1
law 33301
= 33087 6702
+ 1 6
= 33304 15632
= 6 0
imp 33305 33306
+ 1 183
= 33308 13
= 183 5
imp 33309 33310
all 33311
spec 46 208 3637
spec 33312 0 33313
spec 33307 5 33314
= 33102 1
= 1 6426
refl 6702
law 33318
subst 33317 6702 5 6707 33319
subst 30503 5 6702 33320 3637
+ 17 6671
= 33322 1
spec 6615 1 6621
subst 33323 21513 30500 30510 33324
= 33102 25
subst 33326 208 482 15653 33107
subst 33316 29507 30500 33325 33327
subst 33316 30500 7 30521 33328
subst 33316 7 6702 33321 33329
mp 33303 33315 33330
mp 33089 33302 33331
mp 89 3637 33332
intro 33333
gen 33334
mp 194 3637 33335
intro 33336
dne 33337
intro 33338
gen 33339
mp 197 33300 33340
intro 33341
spec 8992 1 3637
+ 399 5
= 33344 208
= 1 150
refl 25
law 33347
subst 33346 25 5 3637 33348
subst 2321 5 25 33349 6726
= 33344 1
+ 51 42
s 25
= 1 6600
= 6600 1
+ 42 51
= 6607 1
+ 1 6673
spec 29508 17 29510
+ 1 6699
= 6624 8
refl 33360
law 33362
subst 33361 6699 6673 14081 33363
+ 6603 1
= 33365 6617
spec 22 17 28145
spec 33366 51 33367
subst 33357 33360 33358 33364 33368
subst 33357 33358 33352 33359 33369
s 42
= 1 6607
+ 42 0
s 33373
= 6648 208
add0 42
law 33376
refl 33374
law 33378
subst 33375 33373 42 33377 33379
addS 42 0
law 33381
subst 33357 33374 33371 33380 33382
refl 33356
law 33384
subst 33372 33356 33371 33383 33385
= 6600 208
refl 33353
law 33388
subst 33387 25 42 10167 33389
subst 33355 33371 33356 33386 33390
subst 33355 33356 33352 33370 33391
subst 33354 33353 33352 33392 33389
+ 6611 5
= 33394 1
= 6676 482
refl 6614
law 33397
subst 33396 25 42 10167 33398
= 33162 6815
spec 21515 17 21516
spec 33400 1 33401
subst 33395 6614 33352 33399 33402
= 33344 13
refl 184
law 33405
subst 33404 183 6673 14095 33406
subst 33351 30511 33352 33403 33407
subst 33351 33352 33353 33393 33408
subst 33345 25 5 33350 33409
mp 185 33343 33410
intro 33411
mp 8994 3637 33412
intro 33413
gen 33414
mp 122 3637 33415
intro 33416
dne 33417
intro 33418
gen 33419
gen 33420
mp 191 33342 33421
intro 33422
spec 145 1 3637
+ 128 5
= 33425 18
= 6837 128
= 6778 127
imp 33427 33428
= 25818 8
= 25817 5
imp 33430 33431
all 33432
spec 40 128 3637
spec 33433 17 33434
spec 33429 5 33435
+ 6778 17
= 33437 1
+ 1 6603
+ 148 5
= 1 33440
= 33440 1
+ 6608 5
= 33443 1
+ 5 10164
spec 32 127 28425
+ 17 6778
= 33447 25
refl 6617
law 33449
subst 33448 128 10164 32986 33450
spec 6637 1 6641
subst 33444 6617 33445 33451 33452
subst 33444 33445 33439 33446 33453
= 33440 13
refl 174
law 33456
subst 33455 150 6603 6664 33457
subst 33442 33365 33439 33454 33458
subst 33441 174 33439 33459 33457
+ 10164 5
+ 32909 17
= 33462 1
+ 1 150
+ 5 148
= 33465 8
refl 33464
law 33467
subst 33466 150 6603 6664 33468
+ 32909 1
= 33470 6818
spec 22 127 28145
spec 33471 5 33472
subst 33463 33464 33439 33469 33473
= 33437 42
refl 33425
law 33476
subst 33475 128 10164 32986 33477
subst 33438 33461 33439 33474 33478
subst 33438 33439 174 33460 33479
subst 33438 174 18 3637 33480
mp 33426 33436 33481
mp 129 33424 33482
intro 33483
mp 147 3637 33484
intro 33485
gen 33486
mp 177 3637 33487
intro 33488
dne 33489
intro 33490
gen 33491
gen 33492
gen 33493
mp 182 33423 33494
intro 33495
= 17234 161
imp 33497 89
all 33498
imp 33499 89
= 17246 2516
imp 33501 89
all 33502
imp 33503 89
+ 6756 2291
+ 2516 33505
= 33506 161
spec 33502 33505 3637
+ 3310 64
+ 13937 33509
= 33510 2465
= 1 28006
refl 720
law 33513
subst 33512 720 142 3637 33514
subst 3466 142 720 33515 9103
* 28006 5
+ 3310 33517
+ 13937 33518
* 28006 1
= 33519 33520
= 1 6778
refl 128
law 33523
subst 33522 128 17 3637 33524
subst 2976 17 128 33525 7020
= 33519 1
+ 6756 2211
+ 5564 33528
+ 64 33529
* 720 128
* 28006 6778
= 1 33532
= 33532 1
+ 5 260
* 33535 10164
+ 17 401
* 33537 32909
= 33538 1
+ 64 6756
+ 5564 2211
+ 33540 33541
+ 5534 3310
+ 2421 7552
+ 33543 33544
= 33545 1
+ 6756 33541
+ 64 33547
+ 3310 33544
+ 5534 33549
= 33550 23027
+ 3310 28080
+ 2421 17151
= 33552 33553
spec 30909 5564 30910
spec 33554 2211 33555
refl 33548
law 33557
subst 33551 33547 33529 33556 33558
+ 33543 1
= 33560 33008
spec 23900 6756 23901
spec 33561 33541 33562
subst 33546 33548 33530 33559 33563
* 5 10164
* 260 10164
+ 33565 33566
* 17 32909
* 401 32909
+ 33568 33569
= 33570 1
+ 33540 33566
+ 33543 33569
= 33573 33560
= 33569 1
+ 2636 2516
+ 5572 13937
= 33577 1
+ 5564 2516
+ 2421 13937
= 33580 28080
refl 33579
law 33582
subst 33581 2516 2211 22793 33583
+ 1 13937
= 33577 33585
refl 33576
law 33587
subst 33586 2636 5564 5575 33588
subst 33578 33579 33541 33584 33589
* 401 8
+ 5572 2836
= 33591 33592
spec 10921 1 10922
spec 33593 127 33594
subst 33575 33576 33541 33590 33595
refl 33572
law 33597
subst 33574 33566 33541 33596 33598
+ 1 33569
= 33570 33600
= 33568 1
+ 59 6756
+ 69 3310
= 33604 17152
refl 33603
law 33606
subst 33605 59 64 5545 33607
spec 72 127 23429
subst 33602 33603 33540 33608 33609
refl 33567
law 33611
subst 33601 33565 33540 33610 33612
subst 33571 33572 33542 33599 33613
* 33537 1
+ 70 2836
= 33615 33616
spec 23069 260 23070
spec 33617 10164 33618
subst 33539 33567 33542 33614 33619
subst 33539 33542 33530 33564 33620
* 33535 128
* 33537 6778
= 33623 33615
refl 33622
law 33625
subst 33624 128 10164 32986 33626
* 1 6778
= 33532 33628
spec 10236 5 10237
refl 33531
law 33631
subst 33629 720 33535 33630 33632
subst 33534 33622 33536 33627 33633
subst 33534 33536 33530 33621 33634
subst 33533 33531 33530 33635 33632
+ 5564 6756
+ 64 33637
+ 2211 33638
+ 2421 3310
+ 5534 33640
+ 7552 33641
= 33642 1
+ 2211 33637
+ 64 33644
+ 7552 33640
+ 5534 33646
= 33647 23027
= 33646 1
+ 2211 6756
+ 5564 33650
+ 7552 3310
+ 2421 33652
= 33653 28080
+ 7552 1
+ 1 7552
= 33655 33656
spec 15 2211 3637
spec 33657 6756 33658
refl 33651
law 33660
subst 33654 33650 33528 33659 33661
+ 7552 28080
+ 2421 33655
= 33663 33664
+ 7649 8
+ 7649 1
+ 5 33667
= 33666 33668
all 33669
spec 34 2211 3637
spec 33670 5564 33671
spec 33665 6756 33672
subst 33649 33651 33529 33662 33673
refl 33645
law 33675
subst 33648 33644 33529 33674 33676
+ 7552 23027
+ 5534 33655
= 33678 33679
spec 33670 64 33671
spec 33680 33637 33681
subst 33643 33645 33530 33677 33682
* 720 1
+ 6756 33684
+ 2211 33685
+ 7552 33518
= 33687 33655
= 33518 1
+ 64 5564
+ 6756 33690
+ 5534 2421
+ 3310 33692
= 33693 1
+ 6756 5564
+ 64 33695
+ 3310 2421
+ 5534 33697
= 33698 23027
spec 17153 5564 17154
refl 33696
law 33701
subst 33699 33695 33637 33700 33702
spec 33009 5564 33010
subst 33694 33696 33638 33703 33704
= 33518 17151
= 33517 1
* 33535 1
* 33537 5
= 33709 1
+ 59 2636
+ 69 5572
= 33712 1
+ 64 2636
+ 5534 5572
= 33715 23027
refl 33714
law 33717
subst 33716 2636 5564 5575 33718
= 33712 10890
refl 33711
law 33721
subst 33720 59 64 5545 33722
subst 33713 33714 33690 33719 33723
spec 33617 1 33618
subst 33710 33711 33690 33724 33725
= 33517 64
refl 33684
law 33728
subst 33727 720 33535 33630 33729
subst 33707 33708 33690 33726 33730
refl 33685
law 33732
subst 33706 33684 33690 33731 33733
subst 33689 33691 33638 33705 33734
refl 33686
law 33736
subst 33688 33685 33638 33735 33737
+ 1 33518
= 33519 33739
+ 2516 33685
refl 33741
law 33742
subst 33740 2516 2211 22793 33743
subst 33527 33686 33639 33738 33744
subst 33527 33639 33530 33683 33745
subst 33527 33530 33531 33636 33746
subst 33521 128 17 33526 33747
subst 33511 720 142 33516 33748
mp 33507 33508 33749
intro 33750
mp 33504 3637 33751
intro 33752
gen 33753
mp 131 3637 33754
intro 33755
dne 33756
mp 33500 3637 33757
intro 33758
gen 33759
mp 146 3637 33760
intro 33761
dne 33762
intro 33763
intro 33764
gen 33765
gen 33766
gen 33767
gen 33768
mp 173 33496 33769
intro 33770
+ 1052 1
= 33772 148
imp 33773 89
all 33774
imp 33775 89
+ 2519 1
= 33777 1052
imp 33778 89
all 33779
imp 33780 89
+ 1052 8
= 33782 148
spec 33779 8 3637
+ 2519 18
= 33785 10164
+ 28006 1
= 33785 33787
= 33785 1
+ 5 6739
+ 1 33790
+ 720 128
+ 28006 6778
= 1 33793
= 33793 1
+ 33535 10164
+ 33537 32909
= 33797 1
+ 1 6739
+ 5 33799
spec 32 6739 28425
+ 260 10164
+ 5 33802
+ 401 32909
+ 17 33804
= 33805 25
= 33804 1
+ 1 1052
+ 5 2519
= 33809 8
spec 10236 127 10237
refl 33808
law 33812
subst 33810 1052 6739 33811 33813
spec 21481 1 21482
spec 10121 127 33815
subst 33807 33808 33799 33814 33816
refl 33803
law 33818
subst 33806 33802 33799 33817 33819
+ 33537 1
+ 17 1123
= 33821 33822
spec 6639 260 6640
spec 33823 10164 33824
subst 33798 33803 33800 33820 33825
subst 33798 33800 33791 33801 33826
+ 33535 128
+ 33537 6778
= 33829 33821
refl 33828
law 33831
subst 33830 128 10164 32986 33832
+ 1 6778
= 33793 33834
refl 33792
law 33836
subst 33835 720 33535 33630 33837
subst 33795 33828 33796 33833 33838
subst 33795 33796 33791 33827 33839
subst 33794 33792 33791 33840 33837
+ 6739 13
+ 142 401
+ 33843 10574
= 33844 1
+ 1 33535
+ 127 33846
+ 5 33537
+ 142 33848
= 33849 1
+ 127 33535
+ 1 33851
+ 142 33537
+ 5 33853
= 33854 8
+ 142 25
= 33856 6636
spec 6688 5 6689
spec 33857 260 33858
refl 33852
law 33860
subst 33855 33851 33790 33859 33861
spec 6819 33535 28567
subst 33850 33852 33791 33862 33863
+ 260 13
+ 127 33865
+ 401 10574
+ 142 33867
= 33868 143
= 33867 1
+ 1 720
+ 5 28006
= 33872 8
refl 33871
law 33874
subst 33873 720 33535 33630 33875
spec 10121 5 33815
subst 33870 33871 33846 33876 33877
refl 33866
law 33879
subst 33869 33865 33846 33878 33880
+ 33843 1
+ 142 1123
= 33882 33883
= 10644 6685
all 33885
spec 23 127 3637
spec 33886 260 33887
spec 33884 13 33888
subst 33845 33866 33847 33881 33889
subst 33845 33847 33791 33864 33890
+ 6739 8
+ 33843 18
= 33893 33882
refl 33892
law 33895
subst 33894 8 13 10596 33896
+ 1 18
= 33785 33898
refl 33782
law 33900
subst 33899 1052 6739 33811 33901
subst 33789 33892 33842 33897 33902
subst 33789 33842 33791 33891 33903
subst 33789 33791 33792 33841 33904
subst 33788 128 17 33526 33905
subst 33786 720 142 33516 33906
mp 33783 33784 33907
intro 33908
mp 33781 3637 33909
intro 33910
gen 33911
mp 131 3637 33912
intro 33913
dne 33914
mp 33776 3637 33915
intro 33916
gen 33917
mp 146 3637 33918
intro 33919
dne 33920
intro 33921
intro 33922
gen 33923
gen 33924
gen 33925
gen 33926
mp 160 33771 33927
intro 33928
= 6817 17
spec 8979 8 3637
+ 260 18
= 33932 1
= 33932 13
= 1 25817
subst 33935 6778 127 3637 25934
subst 3585 127 6778 33936 15996
+ 1 32909
+ 25817 5
= 1 33939
= 33939 1
+ 26095 5
= 33942 1
+ 5 6628
spec 32 142 28425
+ 17 720
= 33946 25
spec 6828 1 6829
refl 6818
law 33949
subst 33947 143 6628 33948 33950
+ 26095 1
+ 17 2689
= 33952 33953
spec 6639 142 6640
spec 33954 1 33955
subst 33943 6818 33944 33951 33956
subst 33943 33944 33938 33945 33957
= 33939 13
spec 6828 5 6829
refl 6837
law 33961
subst 33959 6778 32909 33960 33962
subst 33941 33470 33938 33958 33963
subst 33940 6837 33938 33964 33962
+ 142 13
+ 260 10574
= 33967 1
+ 5 25817
= 33969 8
refl 33834
law 33971
subst 33970 6778 32909 33960 33972
spec 10122 1 10123
spec 6687 5 33974
subst 33968 33834 33938 33973 33975
= 33932 2689
refl 6817
law 33978
subst 33977 8 13 10596 33979
subst 33933 33966 33938 33976 33980
subst 33933 33938 6837 33965 33981
subst 33934 6778 127 33937 33982
subst 33933 128 17 33526 33983
mp 33930 33931 33984
intro 33985
mp 8981 3637 33986
intro 33987
gen 33988
mp 131 3637 33989
intro 33990
dne 33991
mp 2674 3637 33992
intro 33993
gen 33994
mp 131 3637 33995
intro 33996
dne 33997
intro 33998
intro 33999
gen 34000
gen 34001
gen 34002
mp 141 33929 34003
intro 34004
= 6702 1
spec 121 0 3637
= 6426 1
subst 34008 5 1 3637 6707
mp 34006 34007 34009
intro 34010
intro 34011
gen 34012
gen 34013
mp 126 34005 34014
intro 34015
= 15627 208
spec 115 51 3637
= 1 6
subst 34019 208 482 15653 33280
subst 15631 482 208 34020 15629
mp 34017 34018 34021
intro 34022
gen 34023
mp 118 34016 34024
intro 34025
spec 110 1 3637
mp 3 34027 8665
intro 34028
gen 34029
mp 113 34026 34030
intro 34031
= 15632 1
spec 105 0 3637
mp 34033 34034 15636
intro 34035
gen 34036
mp 108 34032 34037
intro 34038
* 1 0
= 34040 0
spec 100 0 3637
mul0 1
law 34043
mp 34041 34042 34044
intro 34045
gen 34046
mp 103 34039 34047
intro 34048
spec 95 1 3637
mp 56 34050 6792
intro 34051
gen 34052
mp 98 34049 34053
intro 34054
spec 90 51 3637
mp 53 34056 6896
intro 34057
gen 34058
mp 93 34055 34059
intro 34060
* 69 208
* 17 236
= 34062 34063
imp 84 34064
all 34065
* 5 34040
= 430 34067
ind 84
* 69 0
= 34070 1
= 8455 70
= 1 9241
refl 34040
law 34074
subst 34073 34040 0 34044 34075
refl 9241
law 34077
subst 34072 0 34040 34076 34078
= 1 8455
mul0 5
law 34081
subst 34080 9241 0 34082 34078
subst 3645 9241 34067 34079 34083
mul0 59
law 34085
subst 34071 0 34067 34084 34086
mp 34068 34069 34087
* 598 6
= 34089 1
+ 82 69
* 598 5
+ 34092 598
= 34093 1
+ 83 69
+ 31124 598
= 34096 1
+ 59 5
* 17 34098
+ 69 17
* 127 34100
= 34101 504
= 1 32883
mulS 5 1
law 34104
refl 236
law 34106
subst 34103 236 34098 34105 34107
refl 34099
law 34109
subst 34102 34098 236 34108 34110
= 1 34101
* 127 2962
+ 31124 504
= 34113 34114
spec 28943 59 28944
spec 34115 5 34116
subst 34112 34099 34095 34117 34110
subst 34097 34099 34063 34111 34118
= 34093 30316
refl 34091
law 34121
subst 34120 82 83 3637 34122
subst 34094 34095 34063 34119 34123
mulS 69 1
law 34125
subst 34090 34091 34063 34124 34126
intro 34127
gen 34128
mp 34066 34088 34129
gen 34130
gen 34131
mp 87 34061 34132
intro 34133
* 10606 5
= 34135 1
* 1 18
* 5 10606
= 34138 1
+ 2710 64
+ 6756 5534
= 34141 1
+ 70 64
+ 163 5534
= 34144 8415
spec 66 1 3637
spec 65 5 34146
refl 34143
law 34148
subst 34145 64 59 34147 34149
= 34141 32962
spec 65 17 34146
refl 34140
law 34153
subst 34151 2710 70 34152 34154
subst 34142 34143 77 34150 34155
spec 6887 5 6889
subst 34139 34140 77 34156 34157
* 10606 1
* 1 10606
= 34159 34160
spec 66 18 3637
spec 34161 1 34162
subst 34136 34137 77 34158 34163
gen 34164
gen 34165
gen 34166
mp 81 34134 34167
intro 34168
* 17 33087
+ 69 235
= 34170 34171
imp 72 34172
all 34173
* 5 15632
+ 59 9241
= 34175 34176
ind 72
* 17 6702
= 34179 1
= 69 1
+ 59 0
+ 69 0
= 34183 2962
refl 34182
law 34185
subst 34184 0 9241 34083 34186
= 1 34183
add0 59
law 34189
subst 34188 34182 59 34190 34186
subst 34181 34182 34176 34187 34191
= 34179 70
refl 34175
law 34194
subst 34193 15632 1 15636 34195
subst 34180 59 34176 34192 34196
mp 34177 34178 34197
* 127 33102
= 34199 1
* 17 9
* 127 33100
= 34202 1
+ 68 17
* 127 18
+ 34205 127
= 34206 1
+ 71 17
+ 598 163
+ 34209 127
= 34210 1
+ 70 17
+ 69 34212
+ 163 127
+ 598 34214
= 34215 3156
mulS 17 1
law 34217
subst 32804 235 34212 34218 32806
refl 34213
law 34220
subst 34216 34212 235 34219 34221
+ 34209 1
+ 598 8415
= 34223 34224
+ 8720 1
+ 3187 8
= 34226 34227
all 34228
spec 23 69 3637
spec 34229 70 34230
spec 34225 17 34231
subst 34211 34213 34171 34222 34232
= 34206 10164
refl 34204
law 34235
subst 34234 68 71 3637 34236
subst 34207 34208 34171 34233 34237
mulS 17 8
law 34239
subst 34203 34204 34171 34238 34240
= 34199 504
refl 34170
law 34243
subst 34242 33087 9 33105 34244
subst 34200 34201 34171 34241 34245
intro 34246
gen 34247
mp 34174 34198 34248
gen 34249
gen 34250
mp 75 34169 34251
intro 34252
= 236 31976
imp 65 34254
all 34255
= 34040 48
ind 65
= 9241 1
subst 11316 48 0 11315 11318
subst 34259 0 48 34260 34044
mp 34257 34258 34261
= 32883 1
= 34100 1
+ 64 5
= 1 25490
spec 62 1 3637
spec 61 5 34267
refl 31976
law 34269
subst 34266 31976 34265 34268 34270
= 34100 42
refl 34098
law 34273
subst 34272 59 64 3637 34274
subst 34264 34265 31976 34271 34275
subst 34263 34098 31976 34276 34105
intro 34277
gen 34278
mp 34256 34262 34279
gen 34280
mp 67 34253 34281
intro 34282
* 6 208
+ 236 208
= 34284 34285
imp 61 34286
all 34287
+ 34040 0
= 32094 34289
ind 61
= 32098 1
+ 9241 0
= 1 34293
add0 34040
law 34295
refl 34289
law 34297
subst 34294 34289 34040 34296 34298
subst 3645 34040 34289 34299 34076
subst 34292 0 34289 34300 32102
mp 34290 34291 34301
* 183 6
= 34303 1
+ 299 183
= 34305 1
+ 60 6
+ 69 5
+ 34308 183
= 34309 1
+ 60 5
s 34311
+ 34308 17
s 34313
= 34314 1
+ 34098 1
s 34316
+ 34100 5
s 34318
= 34319 1
+ 34098 208
+ 34100 6
= 34322 33304
refl 34321
law 34324
subst 34323 34098 236 34108 34325
= 1 34322
addS 34098 1
law 34328
subst 34327 34321 34317 34329 34325
subst 34320 34321 34285 34326 34330
= 34314 208
+ 34308 1
+ 2962 5
= 34333 34334
+ 690 1
+ 3156 5
= 34336 34337
all 34338
spec 29 59 3637
spec 34339 1 34340
spec 34335 5 34341
refl 34312
law 34343
subst 34332 34311 34316 34342 34344
subst 34315 34317 34285 34331 34345
addS 60 5
law 34347
subst 34310 34312 34285 34346 34348
= 34305 33308
subst 34350 58 60 3637 32218
subst 34306 34307 34285 34349 34351
mulS 6 1
law 34353
subst 34304 32216 34285 34352 34354
intro 34355
gen 34356
mp 34288 34302 34357
gen 34358
mp 63 34283 34359
intro 34360
* 51 208
= 34362 208
imp 56 34363
all 34364
* 51 0
= 34366 0
ind 56
mul0 51
law 34369
mp 34367 34368 34370
* 51 6
= 34372 1
+ 55 51
+ 264 51
= 34375 1
+ 55 0
s 34377
+ 264 0
s 34379
= 34380 1
subst 15646 55 1 3637 15648
= 34380 208
add0 55
law 34384
refl 34378
law 34386
subst 34383 34377 55 34385 34387
subst 34381 15617 208 34382 34388
addS 55 0
law 34390
subst 34376 34378 208 34389 34391
mulS 51 1
law 34393
subst 34373 34374 208 34392 34394
intro 34395
gen 34396
mp 34365 34371 34397
mp 57 34361 34398
intro 34399
= 6878 1
+ 34040 1
+ 9241 5
= 34403 1
= 34403 13
refl 34402
law 34406
subst 34405 34040 0 34044 34407
subst 34404 2 1 8665 34408
mulS 1 0
law 34410
subst 34401 34402 1 34409 34411
gen 34412
mp 54 34400 34413
intro 34414
* 0 208
= 34416 0
imp 49 34417
all 34418
* 0 0
= 34420 0
ind 49
mul0 0
law 34423
mp 34421 34422 34424
* 0 6
= 34426 1
+ 48 0
+ 8668 0
= 34429 1
add0 48
law 34431
subst 34430 48 0 3637 34432
mulS 0 1
law 34434
subst 34427 34428 0 34433 34435
intro 34436
gen 34437
mp 34419 34425 34438
mp 50 34415 34439
intro 34440
= 128 25
imp 34442 14496
= 143 8
imp 34444 8739
all 34445
spec 40 17 3637
spec 34446 5 34447
spec 34443 1 34448
= 150 1
= 6603 1
spec 14 5 15628
subst 34451 13 8 34452 3637
subst 34450 42 8 34453 10167
mp 36 34449 34454
intro 34455
gen 34456
gen 34457
gen 34458
mp 47 34441 34459
intro 34460
+ 17 208
= 34462 33087
imp 34463 37
imp 38 34464
all 34465
= 6702 15632
imp 34467 119
ind 38
subst 34008 15632 1 15636 3637
subst 3202 6702 1 34470 33320
intro 34471
mp 34468 34469 34472
= 33353 9
inj 25 8
law 34475
= 6599 1
subst 34477 33087 9 33105 3637
= 1 6599
addS 17 1
law 34480
refl 34462
law 34482
subst 34479 34462 33353 34481 34483
subst 33355 34462 9 34478 34484
mp 34474 34476 34485
mp 36 3637 34486
intro 34487
intro 34488
gen 34489
mp 34466 34473 34490
gen 34491
gen 34492
mp 41 34461 34493
intro 34494
+ 127 18
= 34496 1
+ 10606 5
= 34498 1
+ 10574 1
+ 10696 1
= 34501 28808
spec 6639 17 6640
spec 34502 1 34503
= 34498 13
spec 10165 5 10166
refl 19
law 34507
subst 34505 18 10574 34506 34508
subst 34499 34500 31 34504 34509
= 1 34498
+ 10606 1
= 34512 28807
spec 6839 5 6840
spec 34513 1 34514
subst 34511 19 20 34515 34508
subst 34497 19 31 34510 34516
gen 34517
gen 34518
gen 34519
mp 35 34495 34520
intro 34521
+ 17 13
+ 150 17
= 1 34524
spec 6839 1 6840
spec 6638 5 34526
refl 26
law 34528
subst 34525 26 34523 34527 34529
= 34496 128
refl 20
law 34532
subst 34531 8 13 10596 34533
subst 34497 34523 26 34530 34534
subst 34499 20 26 34535 34515
gen 34536
gen 34537
gen 34538
mp 30 34522 34539
intro 34540
+ 18 208
+ 17 33087
= 34542 34543
imp 21 34544
all 34545
+ 8 0
+ 5 15632
= 34547 34548
ind 21
+ 18 0
= 34551 1
= 18 25
= 1 6702
refl 15632
law 34555
subst 34554 15632 1 15636 34556
subst 34553 1 15632 34557 19540
add0 8
law 34559
subst 34552 8 34548 34558 34560
mp 34549 34550 34561
+ 10606 6
= 34563 1
s 19
s 34498
= 34566 1
s 20
s 34496
= 34569 1
+ 17 9
+ 127 33100
= 34572 128
refl 34571
law 34574
subst 34573 9 33087 33108 34575
= 1 34572
addS 17 8
law 34578
subst 34577 34571 34568 34579 34575
subst 34570 34571 34543 34576 34580
= 34566 208
refl 34565
law 34583
subst 34582 19 20 3637 34584
subst 34567 34568 34543 34581 34585
addS 18 1
law 34587
subst 34564 34565 34543 34586 34588
intro 34589
gen 34590
mp 34546 34562 34591
gen 34592
gen 34593
mp 24 34541 34594
intro 34595
= 33087 30495
imp 14 34597
all 34598
= 15632 2
ind 14
= 1 10634
refl 2
law 34603
subst 34602 2 1 8665 34604
subst 34006 1 2 34605 15636
mp 34600 34601 34606
s 13
= 1 30498
spec 11 1 3637
spec 10 5 34610
subst 34609 30495 34608 34611 30527
= 33100 208
refl 9
law 34614
subst 34613 8 13 3637 34615
subst 33101 34608 30495 34612 34616
subst 33316 9 30495 34617 33105
intro 34618
gen 34619
mp 34599 34607 34620
gen 34621
mp 16 34596 34622
intro 34623
+ 6 208
s 33087
= 34625 34626
imp 10 34627
all 34628
+ 208 0
= 34630 15633
ind 10
+ 6 0
= 34633 1
subst 33261 1 15632 34557 33280
add0 208
law 34636
subst 34634 208 15633 34635 34637
mp 34631 34632 34638
+ 183 6
= 34640 1
s 7
s 30501
= 34643 1
s 9
s 33100
= 34646 208
refl 34645
law 34648
subst 34647 9 33087 33108 34649
= 34643 208
refl 34642
law 34652
subst 34651 7 9 3637 34653
subst 34644 34645 34626 34650 34654
addS 6 1
law 34656
subst 34641 34642 34626 34655 34657
intro 34658
gen 34659
mp 34629 34639 34660
gen 34661
mp 12 34624 34662
intro 34663
+ 0 208
= 34665 208
imp 3 34666
all 34667
+ 0 0
= 34669 0
ind 3
mp 34670 34671 19603
+ 0 6
= 34673 1
s 2
s 10634
= 34676 208
refl 34675
law 34678
subst 34677 2 1 3637 34679
addS 0 1
law 34681
subst 34674 34675 208 34680 34682
intro 34683
gen 34684
mp 34668 34672 34685
mp 4 34664 34686"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 8
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 6
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 11
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 12
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 9
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 9
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 6
theorem result21 : part21.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part21.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 8 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 6 result14
    (link Peanis.Theory.pa target part14.rest 6 result15
    (link Peanis.Theory.pa target part15.rest 11 result16
    (link Peanis.Theory.pa target part16.rest 12 result17
    (link Peanis.Theory.pa target part17.rest 6 result18
    (link Peanis.Theory.pa target part18.rest 9 result19
    (link Peanis.Theory.pa target part19.rest 9 result20
    (link Peanis.Theory.pa target part20.rest 6 result21 bodyOk))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False))))) → ((∀ n2 : Nat, (((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → False) → (n3 = 0))) → (∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)))))) → (∃ n2 : Nat, ((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n1)))))) :=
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
