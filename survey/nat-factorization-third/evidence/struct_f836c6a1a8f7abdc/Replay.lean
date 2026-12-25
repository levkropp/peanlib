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
z
= 0 1
bot
imp 2 3
v n1
= 5 1
imp 6 3
s 1
s 8
v n0
+ 9 10
v n7
= 11 12
imp 13 3
all 14
imp 15 3
* 5 10
v n8
= 17 18
imp 19 3
all 20
imp 21 3
= 10 8
imp 23 3
= 10 12
imp 24 25
imp 22 26
all 27
imp 28 3
imp 16 29
imp 30 3
+ 18 10
= 32 8
imp 33 3
all 34
imp 35 3
v n6
= 37 1
imp 36 38
v n9
* 40 18
= 41 1
imp 42 38
* 8 5
s 44
= 11 45
imp 46 3
all 47
imp 48 3
* 10 45
+ 50 8
= 0 51
imp 52 3
all 53
imp 54 3
imp 55 3
imp 49 56
imp 57 3
s 0
+ 59 10
v n12
= 60 61
imp 62 3
all 63
imp 64 3
s 5
+ 66 10
v n3
* 59 68
s 69
= 67 70
imp 71 3
all 72
imp 73 3
v n4
* 10 70
+ 76 5
= 75 77
imp 78 3
all 79
imp 80 3
imp 81 3
imp 74 82
imp 83 3
v n13
* 5 85
s 86
+ 87 10
s 59
* 89 68
s 90
= 88 91
imp 92 3
all 93
imp 94 3
* 10 91
+ 96 86
= 75 97
imp 98 3
all 99
imp 100 3
imp 101 3
imp 95 102
imp 103 3
imp 84 104
imp 65 105
all 106
all 107
s 68
+ 109 10
v n10
s 111
* 112 5
s 113
= 110 114
imp 115 3
all 116
imp 117 3
* 10 114
+ 119 68
= 0 120
imp 121 3
all 122
imp 123 3
imp 124 3
imp 118 125
imp 126 3
imp 127 3
imp 108 128
imp 129 3
imp 130 3
imp 58 131
imp 132 3
imp 133 3
all 134
imp 135 3
imp 136 3
all 137
imp 138 3
* 10 5
* 111 40
= 140 141
imp 142 3
imp 139 143
imp 144 3
imp 145 3
all 146
imp 147 3
= 11 18
imp 149 3
all 150
imp 151 3
imp 42 3
* 18 10
= 154 5
imp 155 3
all 156
imp 157 3
imp 158 3
imp 153 159
imp 152 160
imp 161 3
imp 148 162
imp 163 3
imp 164 3
imp 43 165
imp 166 3
imp 167 3
imp 39 168
imp 169 3
imp 170 3
all 171
imp 172 3
imp 31 173
imp 31 3
v n5
= 176 1
imp 175 177
imp 178 3
imp 174 179
imp 180 3
= 60 111
imp 182 3
all 183
imp 184 3
v n11
* 5 186
s 187
+ 188 10
= 189 91
imp 190 3
all 191
imp 192 3
+ 96 187
= 75 194
imp 195 3
all 196
imp 197 3
imp 198 3
imp 193 199
imp 200 3
imp 84 201
imp 185 202
all 203
all 204
s 12
+ 206 10
s 18
* 208 5
s 209
= 207 210
imp 211 3
all 212
imp 213 3
* 10 210
+ 215 12
= 0 216
imp 217 3
all 218
imp 219 3
imp 220 3
imp 214 221
imp 222 3
imp 223 3
imp 205 224
imp 225 3
imp 226 3
imp 58 227
imp 228 3
imp 229 3
all 230
imp 231 3
imp 232 3
all 233
imp 234 3
= 75 1
imp 36 236
= 40 1
imp 238 236
imp 185 105
all 240
all 241
= 110 210
imp 243 3
all 244
imp 245 3
+ 215 68
= 0 247
imp 248 3
all 249
imp 250 3
imp 251 3
imp 246 252
imp 253 3
imp 254 3
imp 242 255
imp 256 3
imp 257 3
imp 58 258
imp 259 3
imp 260 3
all 261
imp 262 3
imp 263 3
all 264
imp 265 3
= 140 111
imp 267 3
imp 266 268
imp 269 3
imp 270 3
all 271
imp 272 3
imp 238 3
imp 274 159
imp 152 275
imp 276 3
imp 273 277
imp 278 3
imp 279 3
imp 239 280
imp 281 3
imp 282 3
imp 237 283
imp 284 3
imp 285 3
all 286
imp 287 3
imp 31 288
= 68 1
imp 175 290
imp 291 3
imp 289 292
imp 293 3
= 60 18
imp 295 3
all 296
imp 297 3
imp 298 202
all 299
all 300
s 176
+ 302 10
s 37
* 304 5
s 305
= 303 306
imp 307 3
all 308
imp 309 3
* 10 306
+ 311 176
= 0 312
imp 313 3
all 314
imp 315 3
imp 316 3
imp 310 317
imp 318 3
imp 319 3
imp 301 320
imp 321 3
imp 322 3
imp 58 323
imp 324 3
imp 325 3
all 326
imp 327 3
imp 328 3
all 329
imp 330 3
imp 36 2
= 18 1
imp 333 2
imp 298 105
all 335
all 336
= 110 306
imp 338 3
all 339
imp 340 3
+ 311 68
= 0 342
imp 343 3
all 344
imp 345 3
imp 346 3
imp 341 347
imp 348 3
imp 349 3
imp 337 350
imp 351 3
imp 352 3
imp 58 353
imp 354 3
imp 355 3
all 356
imp 357 3
imp 358 3
all 359
imp 360 3
= 140 40
imp 362 3
imp 361 363
imp 364 3
imp 365 3
all 366
imp 367 3
imp 333 3
imp 369 159
imp 152 370
imp 371 3
imp 368 372
imp 373 3
imp 374 3
imp 334 375
imp 376 3
imp 377 3
imp 332 378
imp 379 3
imp 380 3
all 381
imp 382 3
imp 31 383
imp 175 6
imp 385 3
imp 384 386
imp 387 3
= 60 37
imp 389 3
all 390
imp 391 3
imp 392 202
all 393
all 394
s 75
* 396 5
s 397
= 110 398
imp 399 3
all 400
imp 401 3
* 10 398
+ 403 68
= 0 404
imp 405 3
all 406
imp 407 3
imp 408 3
imp 402 409
imp 410 3
imp 411 3
imp 395 412
imp 413 3
imp 414 3
imp 58 415
imp 416 3
imp 417 3
all 418
imp 419 3
imp 420 3
all 421
imp 422 3
* 0 10
= 75 424
imp 423 425
imp 388 426
imp 331 427
imp 294 428
imp 235 429
imp 181 430
all 431
all 432
all 433
all 434
all 435
all 436
imp 7 437
imp 4 438
all 439
all 440
all 441"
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
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
s 51
+ 371 1
* 51 5
s 373
= 372 374
imp 375 89
all 376
imp 377 89
* 1 374
+ 379 51
= 17 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
= 184 0
imp 388 89
all 389
imp 390 89
v n6
* 5 392
s 393
+ 394 1
s 183
* 396 127
s 397
= 395 398
imp 399 89
all 400
imp 401 89
* 1 398
+ 403 393
= 142 404
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 322 411
imp 391 412
all 413
all 414
+ 276 1
= 416 374
imp 417 89
all 418
imp 419 89
+ 379 127
= 17 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 420 426
imp 427 89
imp 428 89
imp 415 429
imp 430 89
imp 431 89
imp 387 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 1 51
imp 440 441
all 442
all 443
+ 51 1
= 445 6
imp 446 89
all 447
imp 448 89
all 449
= 294 17
imp 451 89
all 452
imp 453 89
imp 454 89
imp 293 455
imp 456 89
imp 457 89
all 458
imp 459 89
all 460
all 461
imp 331 322
all 463
all 464
all 465
all 466
imp 322 89
all 468
imp 469 89
all 470
all 471
all 472
s 392
= 184 474
imp 475 89
all 476
imp 477 89
v n7
* 5 479
s 480
+ 481 1
= 482 398
imp 483 89
all 484
imp 485 89
+ 403 480
= 142 487
imp 488 89
all 489
imp 490 89
imp 491 89
imp 486 492
imp 493 89
imp 322 494
imp 478 495
all 496
all 497
s 253
* 499 5
s 500
= 416 501
imp 502 89
all 503
imp 504 89
* 1 501
+ 506 127
= 17 507
imp 508 89
all 509
imp 510 89
imp 511 89
imp 505 512
imp 513 89
imp 514 89
imp 498 515
imp 516 89
imp 517 89
imp 387 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 523 89
all 524
imp 525 89
= 184 479
imp 527 89
all 528
imp 529 89
v n8
* 5 531
s 532
+ 533 1
= 534 398
imp 535 89
all 536
imp 537 89
+ 403 532
= 142 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 538 544
imp 545 89
imp 322 546
imp 530 547
all 548
all 549
* 256 5
s 551
= 416 552
imp 553 89
all 554
imp 555 89
* 1 552
+ 557 127
= 17 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 556 563
imp 564 89
imp 565 89
imp 550 566
imp 567 89
imp 568 89
imp 387 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 574 89
all 575
imp 576 89
* 1 127
= 5 578
imp 579 89
imp 577 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 526 585
all 586
all 587
all 588
= 254 552
imp 590 89
all 591
imp 592 89
+ 557 142
= 17 594
imp 595 89
all 596
imp 597 89
imp 598 89
imp 593 599
imp 600 89
imp 601 89
imp 550 602
imp 603 89
imp 604 89
imp 387 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 89
all 611
imp 612 89
imp 577 119
imp 613 614
all 615
all 616
all 617
all 618
* 5 255
s 620
+ 621 1
= 622 398
imp 623 89
all 624
imp 625 89
+ 403 620
= 142 627
imp 628 89
all 629
imp 630 89
imp 631 89
imp 626 632
imp 633 89
imp 322 634
imp 391 635
all 636
all 637
imp 387 89
imp 638 639
imp 640 89
imp 641 89
imp 387 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 647 89
all 648
imp 649 89
all 650
= 445 17
imp 652 89
all 653
imp 654 89
= 445 5
imp 656 89
all 657
imp 658 89
= 445 69
imp 660 89
all 661
imp 662 89
imp 659 663
imp 655 664
all 665
all 666
* 127 1
= 668 17
imp 669 89
all 670
imp 671 89
= 668 69
imp 673 89
all 674
imp 675 89
imp 672 676
all 677
all 678
all 679
imp 188 123
all 681
all 682
= 25 69
imp 684 89
all 685
imp 686 89
imp 659 687
all 688
all 689
= 8 127
imp 691 89
all 692
imp 693 89
= 59 17
imp 695 89
all 696
imp 697 89
imp 694 698
imp 659 699
all 700
imp 136 89
imp 701 702
imp 703 89
imp 704 89
imp 659 705
imp 706 89
imp 707 89
all 708
imp 709 89
all 710
all 711
imp 659 212
all 713
* 5 5
* 5 715
s 716
= 58 717
imp 718 89
all 719
imp 720 89
imp 659 721
all 722
* 127 17
* 724 59
* 163 70
= 725 726
all 727
all 728
all 729
all 730
= 445 142
imp 732 89
all 733
imp 734 89
= 8 142
imp 736 89
all 737
imp 738 89
= 59 255
imp 740 89
all 741
imp 742 89
imp 739 743
imp 659 744
all 745
= 25 127
imp 747 89
all 748
imp 749 89
* 183 255
s 751
* 752 5
* 276 255
s 754
* 755 1
s 756
= 753 757
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 249 764
imp 750 765
imp 746 766
imp 735 767
all 768
all 769
all 770
all 771
s 70
* 5 773
+ 774 1
* 17 775
s 776
s 69
* 778 773
= 777 779
all 780
all 781
all 782
= 59 127
imp 784 89
all 785
imp 786 89
imp 219 787
imp 659 788
all 789
= 7 127
imp 791 89
all 792
imp 793 89
* 6 142
s 795
* 796 1
* 338 17
s 798
= 797 799
imp 800 89
all 801
imp 802 89
imp 794 803
all 804
imp 805 89
all 806
imp 807 89
imp 790 808
imp 655 809
all 810
all 811
s 281
+ 724 5
* 813 814
+ 17 815
* 1 814
+ 817 17
* 818 276
+ 819 5
= 816 820
all 821
all 822
all 823
all 824
* 338 1
= 826 5
imp 827 89
all 828
imp 829 89
+ 255 5
= 831 344
imp 832 89
all 833
imp 834 89
imp 835 89
imp 342 836
imp 837 89
imp 830 838
imp 351 839
all 840
all 841
all 842
all 843
all 844
= 445 127
imp 846 89
all 847
imp 848 89
= 59 142
imp 850 89
all 851
imp 852 89
imp 694 853
imp 659 854
all 855
= 5 344
imp 857 89
all 858
imp 859 89
imp 860 89
imp 342 861
imp 862 89
= 184 255
imp 864 89
all 865
imp 866 89
* 183 392
s 868
= 7 869
imp 870 89
all 871
imp 872 89
* 1 869
+ 874 5
= 479 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 873 880
imp 881 89
= 127 875
imp 883 89
all 884
imp 885 89
imp 886 89
imp 873 887
imp 888 89
imp 882 889
imp 867 890
all 891
all 892
imp 893 89
imp 863 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 694 899
imp 856 900
imp 849 901
all 902
all 903
all 904
all 905
imp 322 739
all 907
all 908
all 909
all 910
= 143 5
imp 912 89
all 913
imp 914 89
* 183 142
s 916
= 7 917
imp 918 89
all 919
imp 920 89
* 1 917
+ 922 5
= 127 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 921 928
imp 929 89
imp 882 930
imp 867 931
all 932
all 933
imp 934 89
all 935
imp 936 89
imp 915 937
imp 701 938
imp 659 939
all 940
all 941
all 942
all 943
s 261
= 416 945
imp 946 89
all 947
imp 948 89
* 1 945
+ 950 127
= 17 951
imp 952 89
all 953
imp 954 89
imp 955 89
imp 949 956
imp 957 89
= 184 392
imp 959 89
all 960
imp 961 89
* 183 479
s 963
= 7 964
imp 965 89
all 966
imp 967 89
* 1 964
+ 969 5
= 531 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 968 975
imp 976 89
imp 977 322
imp 962 978
all 979
all 980
imp 981 89
imp 958 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
all 990
all 991
all 992
all 993
* 183 531
s 995
= 7 996
imp 997 89
all 998
imp 999 89
v n9
* 1 996
+ 1002 5
= 1001 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1000 1008
imp 1009 89
imp 1010 882
imp 867 1011
all 1012
all 1013
= 184 127
imp 1015 89
all 1016
imp 1017 89
= 255 923
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 921 1023
imp 1024 89
imp 1025 882
imp 1018 1026
imp 1014 1027
all 1028
all 1029
all 1030
all 1031
all 1032
all 1033
all 1034
imp 962 495
all 1036
all 1037
imp 958 89
imp 1038 1039
imp 1040 89
imp 1041 89
imp 387 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
* 127 255
s 1051
+ 1052 1
= 1053 501
imp 1054 89
all 1055
imp 1056 89
+ 506 1051
= 17 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1057 1063
imp 1064 89
imp 1065 89
imp 498 1066
imp 1067 89
imp 1068 89
imp 387 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1050 1077
all 1078
all 1079
all 1080
imp 1050 89
all 1082
imp 1083 89
all 1084
all 1085
= 70 5
imp 1087 89
all 1088
imp 1089 89
= 668 5
imp 1091 89
all 1092
imp 1093 89
imp 1090 1094
imp 672 1095
all 1096
all 1097
all 1098
* 5 1001
s 1100
+ 1101 1
= 1102 398
imp 1103 89
all 1104
imp 1105 89
+ 403 1100
= 142 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 322 1114
imp 962 1115
all 1116
all 1117
imp 1118 1039
imp 1119 89
imp 1120 89
imp 387 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
+ 531 392
= 184 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 1115
all 1135
all 1136
* 255 127
s 1138
+ 1139 1
+ 392 142
s 1141
* 1142 5
s 1143
= 1140 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 1138
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1137 1158
imp 1159 89
imp 1160 89
imp 387 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1129 1169
all 1170
all 1171
imp 1050 1172
all 1173
all 1174
all 1175
= 184 531
imp 1177 89
all 1178
imp 1179 89
imp 1180 1115
all 1181
all 1182
* 474 5
s 1184
= 254 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 142
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1183 1199
imp 1200 89
imp 1201 89
imp 387 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 530 1115
all 1211
all 1212
imp 1213 566
imp 1214 89
imp 1215 89
imp 387 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 1090
imp 1210 1225
imp 147 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 17 0
imp 1233 89
* 724 1
= 1235 163
imp 1236 89
all 1237
imp 1238 89
imp 1239 1090
imp 1234 1240
all 1241
all 1242
all 1243
= 372 255
imp 1245 89
all 1246
imp 1247 89
v n10
* 5 1249
s 1250
+ 1251 1
= 1252 398
imp 1253 89
all 1254
imp 1255 89
+ 403 1250
= 142 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 322 1264
imp 530 1265
all 1266
all 1267
imp 1268 566
imp 1269 89
imp 1270 89
imp 387 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
= 64 127
imp 1279 1280
all 1281
* 255 1
= 1283 5
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
= 184 1001
imp 1289 89
all 1290
imp 1291 89
imp 1292 1265
all 1293
all 1294
s 479
* 1296 5
s 1297
= 416 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1295 1312
imp 1313 89
imp 1314 89
imp 387 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 853
all 1324
= 143 17
imp 1326 89
all 1327
imp 1328 89
imp 1325 1329
imp 1329 1325
imp 1331 89
imp 1330 1332
imp 1333 89
imp 1288 1334
imp 1282 1335
imp 1234 1336
imp 1248 1337
all 1338
all 1339
all 1340
all 1341
all 1342
+ 255 1
= 1344 51
imp 1345 89
all 1346
imp 1347 89
imp 1348 1233
= 127 0
imp 1350 1233
imp 1180 1265
all 1352
all 1353
= 416 1185
imp 1355 89
all 1356
imp 1357 89
+ 1190 127
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1354 1367
imp 1368 89
imp 1369 89
imp 387 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
* 1 17
= 1379 142
imp 1380 89
imp 1378 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1350 89
= 1283 17
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1387 1392
imp 1248 1393
imp 1394 89
imp 1386 1395
imp 1396 89
imp 1397 89
imp 1351 1398
imp 1399 89
imp 1400 89
imp 1349 1401
imp 1402 89
imp 1224 1280
imp 1403 1404
all 1405
all 1406
all 1407
all 1408
all 1409
= 143 51
imp 1411 89
all 1412
imp 1413 89
= 5 0
imp 1414 1415
imp 1233 1415
imp 1280 89
imp 1224 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
= 372 142
imp 1424 89
all 1425
imp 1426 89
* 142 1
= 1428 5
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1234 1433
imp 1427 1434
imp 1435 89
imp 1423 1436
imp 1437 89
imp 1438 89
imp 1417 1439
imp 1440 89
imp 1441 89
imp 1416 1442
imp 1443 89
all 1404
imp 1444 1445
all 1446
all 1447
all 1448
all 1449
imp 1444 1435
all 1451
all 1452
all 1453
all 1454
imp 1224 853
all 1456
imp 1444 1457
all 1458
all 1459
all 1460
all 1461
= 128 51
imp 1463 89
all 1464
imp 1465 89
imp 1466 1415
= 0 0
imp 1468 1415
= 64 0
imp 1470 89
imp 577 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 372 127
imp 1477 89
all 1478
imp 1479 89
imp 1468 89
imp 1094 89
imp 1481 1482
imp 1480 1483
imp 1484 89
imp 1476 1485
imp 1486 89
imp 1487 89
imp 1469 1488
imp 1489 89
imp 1490 89
imp 1467 1491
imp 1492 89
imp 1493 1415
all 1494
all 1495
all 1496
imp 1444 1416
all 1498
all 1499
all 1500
all 1501
+ 392 1
= 1503 51
imp 1504 89
all 1505
imp 1506 89
imp 1507 1350
= 142 0
imp 1509 1350
v n11
* 5 1511
s 1512
+ 1513 1
= 1514 398
imp 1515 89
all 1516
imp 1517 89
+ 403 1512
= 142 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 322 1526
imp 1292 1527
all 1528
all 1529
imp 1530 1312
imp 1531 89
imp 1532 89
imp 387 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 578 255
imp 1542 89
imp 1541 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 372 392
imp 1549 89
all 1550
imp 1551 89
imp 1509 89
* 392 1
= 1554 127
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1552 1560
imp 1561 89
imp 1548 1562
imp 1563 89
imp 1564 89
imp 1510 1565
imp 1566 89
imp 1567 89
imp 1508 1568
imp 1569 89
imp 1507 1415
imp 1509 1415
imp 530 1527
all 1573
all 1574
imp 1575 566
imp 1576 89
imp 1577 89
imp 387 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 64 255
imp 1587 89
imp 1586 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 1554 5
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1553 1598
imp 1552 1599
imp 1600 89
imp 1593 1601
imp 1602 89
imp 1603 89
imp 1572 1604
imp 1605 89
imp 1606 89
imp 1571 1607
imp 1608 89
= 127 5
imp 1609 1610
imp 1570 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
imp 1609 89
all 1619
imp 1620 89
= 1 17
imp 1621 1622
all 1623
imp 1444 1624
all 1625
all 1626
all 1627
all 1628
imp 231 89
all 1630
imp 1631 89
imp 1632 206
all 1633
imp 698 698
imp 102 1635
all 1636
imp 1637 89
imp 92 1638
imp 1639 89
imp 1640 89
imp 102 1641
imp 1642 89
all 1643
+ 69 1
= 1645 127
imp 1646 89
imp 794 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 659 1655
all 1656
all 1657
= 1 127
imp 1233 1659
+ 668 5
= 1661 142
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 794 1666
imp 1667 89
imp 849 1668
imp 1669 89
imp 1660 1670
imp 1671 89
imp 1649 1672
all 1673
all 1674
all 1675
all 1676
imp 1415 1622
+ 70 5
= 1679 127
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 249 1684
imp 1685 89
imp 655 1686
imp 1687 89
imp 1678 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
all 1693
all 1694
imp 787 698
imp 853 1696
all 1697
imp 1698 89
imp 698 1699
imp 1700 89
imp 1701 89
imp 787 1702
imp 1703 89
imp 853 698
imp 787 1705
all 1706
imp 1707 89
imp 787 1708
imp 1709 89
imp 1710 89
imp 698 1711
imp 1712 89
imp 1704 1713
all 1714
all 1715
all 1716
= 668 18
imp 1718 89
all 1719
imp 1720 89
imp 1721 1094
imp 672 1722
all 1723
all 1724
all 1725
imp 1721 672
imp 1094 1727
all 1728
all 1729
all 1730
+ 17 163
+ 0 668
= 1732 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 1090
all 1741
all 1742
* 255 5
+ 142 1744
+ 127 1283
= 1745 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
+ 127 1744
+ 17 1283
= 1754 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
= 1745 1755
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1762 1769
imp 1753 1770
all 1771
all 1772
all 1773
all 1774
* 142 5
+ 127 1776
+ 17 1428
= 1777 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
+ 17 1776
+ 127 1428
= 1786 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1785 1794
all 1795
all 1796
all 1797
= 1428 127
imp 1799 89
all 1800
imp 1801 89
imp 1785 1762
imp 1802 1803
all 1804
all 1805
all 1806
all 1807
imp 1090 1740
all 1809
all 1810
imp 743 698
imp 853 1812
all 1813
imp 1814 89
imp 853 1815
imp 1816 89
imp 1817 89
imp 787 1818
imp 1819 89
imp 787 1812
all 1821
imp 1822 89
imp 853 1823
imp 1824 89
imp 1825 89
imp 698 1826
imp 1827 89
imp 1820 1828
imp 1753 1829
all 1830
all 1831
all 1832
all 1833
= 7 142
imp 1835 89
all 1836
imp 1837 89
+ 724 1
= 1839 142
imp 1840 89
imp 1838 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 849 1846
imp 1847 89
imp 1417 1848
imp 1849 89
imp 1649 1850
all 1851
all 1852
all 1853
all 1854
imp 1415 206
imp 655 1652
imp 1857 89
imp 1856 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
all 1863
all 1864
= 416 255
imp 1866 89
all 1867
imp 1868 89
* 142 127
+ 1870 17
= 1871 255
imp 1872 89
imp 1869 1873
imp 1874 89
= 7 255
imp 1876 89
all 1877
imp 1878 89
+ 1776 1
= 1880 255
imp 1881 89
imp 1879 1882
imp 1883 89
= 17 1
imp 1885 89
imp 1610 1886
imp 1887 89
imp 1884 1888
imp 1875 1889
all 1890
all 1891
all 1892
all 1893
all 1894
all 1895
imp 1672 1649
imp 1850 1897
imp 849 1898
all 1899
all 1900
all 1901
all 1902
imp 1672 1646
imp 1850 1904
all 1905
all 1906
all 1907
all 1908
+ 142 668
= 1732 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1690 1917
all 1918
all 1919
all 1920
= 5 17
imp 1350 1922
= 184 142
imp 1924 89
all 1925
imp 1926 89
+ 1428 17
= 1928 127
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1927 1933
imp 1934 89
imp 735 1935
imp 1936 89
imp 1923 1937
imp 1938 89
imp 743 1705
all 1940
imp 1941 89
imp 787 1942
imp 1943 89
imp 1944 89
imp 853 1945
imp 1946 89
imp 1828 1947
imp 1939 1948
all 1949
all 1950
all 1951
all 1952
imp 1704 89
all 1954
imp 1955 89
imp 750 1956
all 1957
all 1958
all 1959
all 1956
all 1961
imp 1090 1239
all 1963
all 1964
all 1965
= 668 255
imp 1967 89
all 1968
imp 1969 89
= 668 142
imp 1971 89
all 1972
imp 1973 89
= 59 392
imp 1975 89
all 1976
imp 1977 89
imp 743 853
imp 1978 1979
all 1980
imp 1981 89
imp 1974 1982
imp 1983 89
imp 1984 89
imp 1970 1985
imp 1986 89
* 17 255
= 59 1988
imp 1989 89
all 1990
imp 1991 89
* 17 142
= 59 1993
imp 1994 89
all 1995
imp 1996 89
* 17 127
= 59 1998
imp 1999 89
all 2000
imp 2001 89
imp 1997 2002
imp 1992 2003
imp 1987 2004
all 2005
all 2006
all 2007
all 2008
all 2009
imp 119 1090
all 2011
all 2012
imp 698 441
imp 787 2014
all 2015
= 55 17
imp 2017 89
all 2018
imp 2019 89
= 59 51
imp 2021 89
all 2022
imp 2023 89
imp 698 2024
imp 787 2025
all 2026
imp 2027 89
imp 97 2028
imp 2029 89
imp 2030 89
imp 2020 2031
imp 2032 89
imp 2016 2033
all 2034
all 2035
imp 787 441
imp 698 2037
all 2038
= 59 724
imp 2040 89
all 2041
imp 2042 89
imp 2043 787
imp 787 2043
imp 2045 89
imp 2044 2046
imp 2047 89
imp 2039 2048
all 2049
all 2050
all 2051
imp 853 441
imp 698 2053
all 2054
imp 2043 698
imp 698 2043
imp 2057 89
imp 2056 2058
imp 2059 89
imp 2055 2060
all 2061
all 2062
all 2063
imp 441 89
imp 2065 1659
imp 853 2066
all 2067
imp 2068 89
imp 1480 2069
imp 2070 89
imp 672 89
imp 676 89
imp 1482 2073
imp 2072 2074
imp 2071 2075
all 2076
all 2077
all 2078
= 372 479
imp 2080 89
all 2081
imp 2082 89
= 59 531
imp 2084 89
all 2085
imp 2086 89
= 1 479
imp 2065 2088
imp 2087 2089
all 2090
imp 2091 89
imp 2083 2092
imp 2093 89
= 255 0
imp 2095 89
+ 479 1
= 2097 51
imp 2098 89
all 2099
imp 2100 89
imp 2101 1350
imp 2095 1350
v n12
* 5 2104
s 2105
+ 2106 1
= 2107 398
imp 2108 89
all 2109
imp 2110 89
+ 403 2105
= 142 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
imp 322 2119
imp 1292 2120
all 2121
all 2122
imp 2123 1312
imp 2124 89
imp 2125 89
imp 387 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
= 1379 392
imp 2135 89
imp 2134 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
* 479 1
= 2142 17
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2096 2147
imp 2083 2148
imp 2149 89
imp 2141 2150
imp 2151 89
imp 2152 89
imp 2103 2153
imp 2154 89
imp 2155 89
imp 2102 2156
imp 2157 89
imp 2101 1233
imp 1509 1233
imp 1180 2120
all 2161
all 2162
imp 2163 1367
imp 2164 89
imp 2165 89
imp 387 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 1588
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
= 2142 5
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 1553 2184
imp 2083 2185
imp 2186 89
imp 2179 2187
imp 2188 89
imp 2189 89
imp 2160 2190
imp 2191 89
imp 2192 89
imp 2159 2193
imp 2194 89
+ 127 17
= 2196 0
imp 2101 2197
* 255 142
= 2199 0
imp 2200 2197
+ 1001 531
= 184 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 2120
all 2207
all 2208
+ 479 392
s 2210
* 2211 5
s 2212
= 416 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 127
= 17 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
imp 2226 89
imp 2209 2227
imp 2228 89
imp 2229 89
imp 387 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
* 1 69
* 392 255
= 2239 2240
imp 2241 89
imp 2238 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2200 89
= 2142 69
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2248 2253
imp 2083 2254
imp 2255 89
imp 2247 2256
imp 2257 89
imp 2258 89
imp 2201 2259
imp 2260 89
imp 2261 89
imp 2198 2262
imp 2263 89
imp 2195 2264
imp 2158 2265
imp 1553 2266
imp 2096 2267
imp 2094 2268
all 2269
all 2270
all 2271
all 2272
all 2273
all 2274
all 2275
imp 1415 89
imp 2200 1350
= 64 2240
imp 2279 89
imp 2134 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2248 2184
imp 2083 2286
imp 2287 89
imp 2285 2288
imp 2289 89
imp 2290 89
imp 2278 2291
imp 2292 89
imp 2293 89
imp 2102 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2095 1233
= 64 392
imp 2301 89
imp 2174 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2096 2184
imp 2083 2308
imp 2309 89
imp 2307 2310
imp 2311 89
imp 2312 89
imp 2300 2313
imp 2314 89
imp 2315 89
imp 2159 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2101 1415
imp 530 2120
all 2323
all 2324
imp 2325 566
imp 2326 89
imp 2327 89
imp 387 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 1588
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 2187
imp 2342 89
imp 2343 89
imp 1572 2344
imp 2345 89
imp 2346 89
imp 2322 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
= 17 8
imp 2352 2353
imp 2321 2354
imp 2299 2355
all 2356
all 2357
all 2358
imp 207 2359
imp 2277 2360
imp 2071 2361
all 2362
all 2363
all 2364
= 59 479
imp 2366 89
all 2367
imp 2368 89
= 1 392
imp 2065 2370
imp 2369 2371
all 2372
imp 2373 89
imp 1552 2374
imp 2375 89
imp 2376 2299
imp 2376 89
imp 2378 1233
imp 2379 89
imp 2377 2380
imp 2381 89
imp 2376 2321
imp 2378 1415
imp 2384 89
imp 2383 2385
imp 2386 89
imp 2376 2352
imp 2378 206
imp 2389 89
imp 2388 2390
imp 2391 89
imp 2392 2353
imp 2387 2393
imp 2382 2394
all 2395
all 2396
all 2397
imp 207 2398
imp 2277 2399
all 2400
all 2401
all 2402
imp 1134 1527
all 2404
all 2405
imp 2406 1158
imp 2407 89
imp 2408 89
imp 387 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
+ 1296 1
= 2418 1144
imp 2419 89
all 2420
imp 2421 89
+ 1149 479
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
imp 2430 89
imp 2406 2431
imp 2432 89
imp 2433 89
imp 387 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
+ 1001 479
= 184 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 2120
all 2448
all 2449
s 531
+ 2451 1
+ 479 255
s 2453
* 2454 5
s 2455
= 2452 2456
imp 2457 89
all 2458
imp 2459 89
* 1 2456
+ 2461 531
= 17 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2460 2467
imp 2468 89
imp 2469 89
imp 2450 2470
imp 2471 89
imp 2472 89
imp 387 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
= 416 2456
imp 2482 89
all 2483
imp 2484 89
+ 2461 127
= 17 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2485 2491
imp 2492 89
imp 2493 89
imp 2450 2494
imp 2495 89
imp 2496 89
imp 387 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
= 255 1
imp 2505 2506
imp 2481 2507
+ 1249 531
= 184 2509
imp 2510 89
all 2511
imp 2512 89
v n13
* 5 2514
s 2515
+ 2516 1
= 2517 398
imp 2518 89
all 2519
imp 2520 89
+ 403 2515
= 142 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2521 2527
imp 2528 89
imp 322 2529
imp 2513 2530
all 2531
all 2532
s 1130
* 2534 5
s 2535
= 254 2536
imp 2537 89
all 2538
imp 2539 89
* 1 2536
+ 2541 142
= 17 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2540 2547
imp 2548 89
imp 2549 89
imp 2533 2550
imp 2551 89
imp 2552 89
imp 387 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
= 416 2536
imp 2562 89
all 2563
imp 2564 89
+ 2541 127
= 17 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2565 2571
imp 2572 89
imp 2573 89
imp 2533 2574
imp 2575 89
imp 2576 89
imp 387 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 119
imp 2561 2586
all 2587
v n14
* 5 2589
s 2590
+ 2591 1
= 2592 398
imp 2593 89
all 2594
imp 2595 89
+ 403 2590
= 142 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
imp 322 2604
imp 530 2605
all 2606
all 2607
imp 2608 602
imp 2609 89
imp 2610 89
imp 387 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2608 566
imp 2620 89
imp 2621 89
imp 387 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 119
imp 2619 2631
all 2632
all 2633
hyp
spec 618 392 2635
spec 2634 150 2636
spec 2588 142 2637
spec 2508 70 2638
imp 867 2120
all 2640
all 2641
* 276 5
s 2643
= 2452 2644
imp 2645 89
all 2646
imp 2647 89
* 1 2644
+ 2649 531
= 17 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2648 2655
imp 2656 89
imp 2657 89
imp 2642 2658
imp 2659 89
imp 2660 89
imp 387 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
+ 531 1
= 2670 51
imp 2671 89
all 2672
imp 2673 89
imp 2674 1233
= 531 0
imp 2676 1233
imp 1180 2530
all 2678
all 2679
imp 2680 1367
imp 2681 89
imp 2682 89
imp 387 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
= 64 1001
imp 2692 89
imp 2691 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
= 372 531
imp 2699 89
all 2700
imp 2701 89
imp 2676 89
* 531 1
= 2704 5
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
imp 2703 2709
imp 2702 2710
imp 2711 89
imp 2698 2712
imp 2713 89
imp 2714 89
imp 2677 2715
imp 2716 89
imp 2717 89
imp 2675 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2094 2723
imp 2094 89
imp 2725 1415
imp 2726 89
imp 2724 2727
imp 2728 89
imp 2674 1509
= 1001 0
imp 2731 1509
= 184 1249
imp 2733 89
all 2734
imp 2735 89
imp 2736 2530
all 2737
all 2738
* 2451 5
s 2740
= 416 2741
imp 2742 89
all 2743
imp 2744 89
* 1 2741
+ 2746 127
= 17 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2745 2752
imp 2753 89
imp 2754 89
imp 2739 2755
imp 2756 89
imp 2757 89
imp 387 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
= 64 1249
imp 2767 89
imp 2766 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2731 89
imp 2774 2709
imp 2702 2775
imp 2776 89
imp 2773 2777
imp 2778 89
imp 2779 89
imp 2732 2780
imp 2781 89
imp 2782 89
imp 2730 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2094 2788
imp 2725 1350
imp 2790 89
imp 2789 2791
imp 2792 89
= 392 0
imp 2674 2794
* 1001 531
= 2796 0
imp 2797 2794
= 184 2104
imp 2799 89
all 2800
imp 2801 89
imp 2802 2530
all 2803
all 2804
s 1249
* 2806 5
s 2807
= 416 2808
imp 2809 89
all 2810
imp 2811 89
* 1 2808
+ 2813 127
= 17 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2812 2819
imp 2820 89
imp 2821 89
imp 2805 2822
imp 2823 89
imp 2824 89
imp 387 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
* 1249 1001
= 64 2834
imp 2835 89
imp 2833 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2797 89
imp 2842 2709
imp 2702 2843
imp 2844 89
imp 2841 2845
imp 2846 89
imp 2847 89
imp 2798 2848
imp 2849 89
imp 2850 89
imp 2795 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2094 2856
imp 2725 2095
imp 2858 89
imp 2857 2859
imp 2860 89
= 59 1001
imp 2862 89
all 2863
imp 2864 89
= 1 531
imp 2065 2866
imp 2865 2867
all 2868
imp 2869 89
imp 2702 2870
imp 2871 89
+ 1001 1
= 2873 51
imp 2874 89
all 2875
imp 2876 89
= 479 0
imp 2877 2878
= 2834 0
imp 2880 2878
= 184 2514
imp 2882 89
all 2883
imp 2884 89
imp 2885 2605
all 2886
all 2887
s 1511
* 2889 5
s 2890
= 416 2891
imp 2892 89
all 2893
imp 2894 89
* 1 2891
+ 2896 127
= 17 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2895 2902
imp 2903 89
imp 2904 89
imp 2888 2905
imp 2906 89
imp 2907 89
imp 387 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
* 1511 1249
= 64 2917
imp 2918 89
imp 2916 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
= 372 1001
imp 2925 89
all 2926
imp 2927 89
imp 2880 89
* 1001 1
= 2930 5
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2929 2935
imp 2928 2936
imp 2937 89
imp 2924 2938
imp 2939 89
imp 2940 89
imp 2881 2941
imp 2942 89
imp 2943 89
imp 2879 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2872 2949
imp 2872 89
imp 2951 2794
imp 2952 89
imp 2950 2953
imp 2954 89
imp 2877 2095
= 1249 0
imp 2957 2095
= 184 1511
imp 2959 89
all 2960
imp 2961 89
imp 2962 2605
all 2963
all 2964
s 1001
* 2966 5
s 2967
= 416 2968
imp 2969 89
all 2970
imp 2971 89
* 1 2968
+ 2973 127
= 17 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2972 2979
imp 2980 89
imp 2981 89
imp 2965 2982
imp 2983 89
imp 2984 89
imp 387 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
= 64 1511
imp 2994 89
imp 2993 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 2957 89
imp 3001 2935
imp 2928 3002
imp 3003 89
imp 3000 3004
imp 3005 89
imp 3006 89
imp 2958 3007
imp 3008 89
imp 3009 89
imp 2956 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 2872 3015
imp 2951 1509
imp 3017 89
imp 3016 3018
imp 3019 89
imp 2877 1415
imp 2731 1415
imp 2630 2768
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 2774 2935
imp 2928 3028
imp 3029 89
imp 3027 3030
imp 3031 89
imp 3032 89
imp 3022 3033
imp 3034 89
imp 3035 89
imp 3021 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 2872 3041
imp 2951 206
imp 3043 89
imp 3042 3044
imp 3045 89
= 392 143
imp 3046 3047
imp 3020 3048
imp 2955 3049
= 59 1249
imp 3051 89
all 3052
imp 3053 89
= 1 1001
imp 2065 3055
imp 3054 3056
all 3057
imp 3058 89
imp 2928 3059
imp 3060 89
+ 1249 1
= 3062 51
imp 3063 89
all 3064
imp 3065 89
imp 3066 2676
= 2917 0
imp 3068 2676
= 184 2589
imp 3070 89
all 3071
imp 3072 89
v n15
* 5 3074
s 3075
+ 3076 1
= 3077 398
imp 3078 89
all 3079
imp 3080 89
+ 403 3075
= 142 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3081 3087
imp 3088 89
imp 322 3089
imp 3073 3090
all 3091
all 3092
s 2104
* 3094 5
s 3095
= 416 3096
imp 3097 89
all 3098
imp 3099 89
* 1 3096
+ 3101 127
= 17 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3100 3107
imp 3108 89
imp 3109 89
imp 3093 3110
imp 3111 89
imp 3112 89
imp 387 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
* 2104 1511
= 64 3122
imp 3123 89
imp 3121 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
= 372 1249
imp 3130 89
all 3131
imp 3132 89
imp 3068 89
* 1249 1
= 3135 5
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3134 3140
imp 3133 3141
imp 3142 89
imp 3129 3143
imp 3144 89
imp 3145 89
imp 3069 3146
imp 3147 89
imp 3148 89
imp 3067 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3061 3154
imp 3061 89
imp 3156 2878
imp 3157 89
imp 3155 3158
imp 3159 89
imp 3066 1233
= 1511 0
imp 3162 1233
imp 1180 3090
all 3164
all 3165
imp 3166 1367
imp 3167 89
imp 3168 89
imp 387 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
= 64 2104
imp 3178 89
imp 3177 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3162 89
imp 3185 3140
imp 3133 3186
imp 3187 89
imp 3184 3188
imp 3189 89
imp 3190 89
imp 3163 3191
imp 3192 89
imp 3193 89
imp 3161 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3061 3199
imp 3156 1415
imp 3201 89
imp 3200 3202
imp 3203 89
imp 3066 1415
imp 2957 1415
imp 530 3090
all 3207
all 3208
imp 3209 566
imp 3210 89
imp 3211 89
imp 387 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 2995
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3001 3140
imp 3133 3226
imp 3227 89
imp 3225 3228
imp 3229 89
imp 3230 89
imp 3206 3231
imp 3232 89
imp 3233 89
imp 3205 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3061 3239
imp 3156 206
imp 3241 89
imp 3240 3242
imp 3243 89
= 479 8
imp 3244 3245
imp 3204 3246
imp 3160 3247
all 3248
= 59 1511
imp 3250 89
all 3251
imp 3252 89
= 1 1249
imp 2065 3254
imp 3253 3255
all 3256
imp 3257 89
imp 3133 3258
imp 3259 89
+ 1511 1
= 3261 51
imp 3262 89
all 3263
imp 3264 89
imp 3265 1350
= 3122 0
imp 3267 1350
v n16
* 5 3269
s 3270
+ 3271 1
= 3272 398
imp 3273 89
all 3274
imp 3275 89
+ 403 3270
= 142 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3276 3282
imp 3283 89
imp 322 3284
imp 1292 3285
all 3286
all 3287
imp 3288 1312
imp 3289 89
imp 3290 89
imp 387 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
* 2514 2104
= 64 3300
imp 3301 89
imp 3299 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
= 372 1511
imp 3308 89
all 3309
imp 3310 89
imp 3267 89
* 1511 1
= 3313 5
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3312 3318
imp 3311 3319
imp 3320 89
imp 3307 3321
imp 3322 89
imp 3323 89
imp 3268 3324
imp 3325 89
imp 3326 89
imp 3266 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3260 3332
imp 3260 89
imp 3334 1233
imp 3335 89
imp 3333 3336
imp 3337 89
imp 3265 1233
= 2104 0
imp 3340 1233
imp 1180 3285
all 3342
all 3343
imp 3344 1367
imp 3345 89
imp 3346 89
imp 387 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
= 64 2514
imp 3356 89
imp 3355 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3340 89
imp 3363 3318
imp 3311 3364
imp 3365 89
imp 3362 3366
imp 3367 89
imp 3368 89
imp 3341 3369
imp 3370 89
imp 3371 89
imp 3339 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3260 3377
imp 3334 1415
imp 3379 89
imp 3378 3380
imp 3381 89
imp 3265 1415
imp 3162 1415
imp 530 3285
all 3385
all 3386
imp 3387 566
imp 3388 89
imp 3389 89
imp 387 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 3179
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3185 3318
imp 3311 3404
imp 3405 89
imp 3403 3406
imp 3407 89
imp 3408 89
imp 3384 3409
imp 3410 89
imp 3411 89
imp 3383 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3260 3417
imp 3334 206
imp 3419 89
imp 3418 3420
imp 3421 89
imp 3422 2353
imp 3382 3423
imp 3338 3424
all 3425
all 3426
imp 2878 89
= 59 2104
imp 3429 89
all 3430
imp 3431 89
= 1 1511
imp 2065 3433
imp 3432 3434
all 3435
imp 3436 89
imp 3311 3437
imp 3438 89
+ 2104 1
= 3440 51
imp 3441 89
all 3442
imp 3443 89
imp 3444 1350
* 2514 142
= 3446 0
imp 3447 1350
v n17
* 5 3449
s 3450
+ 3451 1
= 3452 398
imp 3453 89
all 3454
imp 3455 89
+ 403 3450
= 142 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3456 3462
imp 3463 89
imp 322 3464
imp 1292 3465
all 3466
all 3467
imp 3468 1312
imp 3469 89
imp 3470 89
imp 387 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
* 2589 255
= 64 3480
imp 3481 89
imp 3479 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
= 372 2104
imp 3488 89
all 3489
imp 3490 89
imp 3447 89
* 2104 1
= 3493 5
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3492 3498
imp 3491 3499
imp 3500 89
imp 3487 3501
imp 3502 89
imp 3503 89
imp 3448 3504
imp 3505 89
imp 3506 89
imp 3445 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3439 3512
imp 3439 89
imp 3514 1233
imp 3515 89
imp 3513 3516
imp 3517 89
imp 3444 1233
= 2514 0
imp 3520 1233
imp 1180 3465
all 3522
all 3523
imp 3524 1367
imp 3525 89
imp 3526 89
imp 387 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
= 64 2589
imp 3536 89
imp 3535 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3520 89
imp 3543 3498
imp 3491 3544
imp 3545 89
imp 3542 3546
imp 3547 89
imp 3548 89
imp 3521 3549
imp 3550 89
imp 3551 89
imp 3519 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3439 3557
imp 3514 1415
imp 3559 89
imp 3558 3560
imp 3561 89
imp 3444 1415
imp 530 3465
all 3564
all 3565
imp 3566 566
imp 3567 89
imp 3568 89
imp 387 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 1588
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 1553 3498
imp 3491 3583
imp 3584 89
imp 3582 3585
imp 3586 89
imp 3587 89
imp 1572 3588
imp 3589 89
imp 3590 89
imp 3563 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3439 3596
imp 3514 206
imp 3598 89
imp 3597 3599
imp 3600 89
imp 3601 2353
imp 3562 3602
imp 3518 3603
all 3604
all 3605
all 3606
imp 207 3607
imp 2774 3608
= 59 2514
imp 3610 89
all 3611
imp 3612 89
= 1 2104
imp 2065 3614
imp 3613 3615
all 3616
imp 3617 89
imp 3491 3618
imp 3619 89
+ 2514 1
= 3621 51
imp 3622 89
all 3623
imp 3624 89
imp 3625 1350
v n18
* 5 3627
s 3628
+ 3629 1
= 3630 398
imp 3631 89
all 3632
imp 3633 89
+ 403 3628
= 142 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3634 3640
imp 3641 89
imp 322 3642
imp 1292 3643
all 3644
all 3645
imp 3646 1312
imp 3647 89
imp 3648 89
imp 387 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 2280
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
= 372 2514
imp 3663 89
all 3664
imp 3665 89
* 2514 1
= 3667 5
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 2248 3672
imp 3666 3673
imp 3674 89
imp 3662 3675
imp 3676 89
imp 3677 89
imp 2278 3678
imp 3679 89
imp 3680 89
imp 3626 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3620 3686
imp 3620 89
imp 3688 1233
imp 3689 89
imp 3687 3690
imp 3691 89
imp 3625 1233
imp 1180 3643
all 3694
all 3695
imp 3696 1367
imp 3697 89
imp 3698 89
imp 387 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 2302
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 2096 3672
imp 3666 3713
imp 3714 89
imp 3712 3715
imp 3716 89
imp 3717 89
imp 2300 3718
imp 3719 89
imp 3720 89
imp 3693 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3620 3726
imp 3688 1415
imp 3728 89
imp 3727 3729
imp 3730 89
imp 3625 1415
imp 530 3643
all 3733
all 3734
imp 3735 566
imp 3736 89
imp 3737 89
imp 387 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 1588
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 1553 3672
imp 3666 3752
imp 3753 89
imp 3751 3754
imp 3755 89
imp 3756 89
imp 1572 3757
imp 3758 89
imp 3759 89
imp 3732 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3620 3765
imp 3688 206
imp 3767 89
imp 3766 3768
imp 3769 89
imp 3770 2353
imp 3731 3771
imp 3692 3772
all 3773
all 3774
all 3775
imp 207 3776
imp 2277 3777
all 3778
spec 2402 392 2635
spec 3779 531 3780
spec 3609 479 3781
mp 2703 3782 2635
mp 3428 3783 2635
spec 3427 255 3784
spec 3249 127 3785
spec 3050 5 3786
mp 2861 3787 2635
mp 2793 3788 2635
mp 2729 3789 2635
subst 2669 255 150 3790 2635
mp 2442 2639 3791
imp 962 1527
all 3793
all 3794
imp 3795 1039
imp 3796 89
imp 3797 89
imp 387 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
* 392 127
s 3807
+ 3808 1
= 3809 2456
imp 3810 89
all 3811
imp 3812 89
+ 2461 3807
= 17 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 3813 3819
imp 3820 89
imp 3821 89
imp 2450 3822
imp 3823 89
imp 3824 89
imp 387 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 2336 3833
imp 962 2530
all 3835
all 3836
imp 3837 1039
imp 3838 89
imp 3839 89
imp 387 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
+ 1249 392
= 184 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 2530
all 3854
all 3855
* 479 127
s 3857
+ 3858 1
+ 531 142
s 3860
* 3861 5
s 3862
= 3859 3863
imp 3864 89
all 3865
imp 3866 89
* 1 3863
+ 3868 3857
= 17 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3867 3874
imp 3875 89
imp 3876 89
imp 3856 3877
imp 3878 89
imp 3879 89
imp 387 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3848 3888
all 3889
imp 1180 1527
all 3891
all 3892
+ 256 1
= 3894 1185
imp 3895 89
all 3896
imp 3897 89
+ 1190 255
= 17 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3898 3904
imp 3905 89
imp 3906 89
imp 3893 3907
imp 3908 89
imp 3909 89
imp 387 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 962 2605
all 3919
all 3920
imp 3921 1039
imp 3922 89
imp 3923 89
imp 387 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
+ 1511 392
= 184 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 2605
all 3938
all 3939
+ 1001 142
s 3941
* 3942 5
s 3943
= 1140 3944
imp 3945 89
all 3946
imp 3947 89
* 1 3944
+ 3949 1138
= 17 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3948 3955
imp 3956 89
imp 3957 89
imp 3940 3958
imp 3959 89
imp 3960 89
imp 387 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3932 3969
all 3970
all 3971
imp 2134 3972
imp 962 3090
all 3974
all 3975
imp 3976 1039
imp 3977 89
imp 3978 89
imp 387 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 1134 3090
all 3988
all 3989
imp 3990 1158
imp 3991 89
imp 3992 89
imp 387 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 3987 4001
all 4002
all 4003
imp 3848 4004
all 4005
spec 1175 392 2635
spec 4006 127 4007
spec 3973 17 4008
mp 3918 4009 2635
spec 3890 5 4010
spec 3834 1 4011
mp 3806 4012 2635
mp 2417 3792 4013
intro 4014
intro 4015
intro 4016
intro 4017
intro 4018
intro 4019
gen 4020
gen 4021
gen 4022
gen 4023
gen 4024
gen 4025
intro 4026
intro 4027
gen 4028
gen 4029
gen 4030
intro 4031
= 127 1
= 1 18
= 13 0
mp 2384 2635 2635
intro 4036
intro 4037
mp 2386 2635 4038
intro 4039
dne 4040
mp 2378 4041 2635
refl 5
law 4043
subst 1622 5 0 4042 4044
= 2 0
= 1 5
mp 2389 2635 2635
intro 4048
intro 4049
mp 2391 2635 4050
intro 4051
dne 4052
mp 2378 4053 2635
refl 1
law 4055
subst 4047 1 0 4054 4056
add0 0
law 4058
subst 4046 0 1 4057 4059
subst 4035 0 5 4045 4060
refl 8
law 4062
subst 4034 8 0 4061 4063
mp 2379 2635 2635
intro 4065
intro 4066
mp 2381 2635 4067
intro 4068
dne 4069
mp 2378 4070 2635
subst 4033 0 8 4064 4071
mp 2353 2635 4072
intro 4073
= 2240 0
imp 4075 1509
* 479 392
= 64 4077
imp 4078 89
imp 2766 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4075 89
imp 4085 2709
imp 2702 4086
imp 4087 89
imp 4084 4088
imp 4089 89
imp 4090 89
imp 4076 4091
imp 4092 89
imp 4093 89
imp 2730 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 2674 1350
imp 2794 1350
imp 1292 2530
all 4102
all 4103
imp 4104 1312
imp 4105 89
imp 4106 89
imp 387 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
= 64 479
imp 4116 89
imp 4115 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 2794 89
imp 4123 2709
imp 2702 4124
imp 4125 89
imp 4122 4126
imp 4127 89
imp 4128 89
imp 4101 4129
imp 4130 89
imp 4131 89
imp 4100 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 2674 1415
imp 2095 1415
imp 530 2530
all 4140
all 4141
imp 4142 566
imp 4143 89
imp 4144 89
imp 387 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 2302
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 2096 2709
imp 2702 4159
imp 4160 89
imp 4158 4161
imp 4162 89
imp 4163 89
imp 4139 4164
imp 4165 89
imp 4166 89
imp 4138 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
= 127 25
imp 4172 4173
imp 4137 4174
imp 4099 4175
= 4077 0
imp 4177 2095
* 531 479
= 64 4179
imp 4180 89
imp 2993 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4177 89
imp 4187 2935
imp 2928 4188
imp 4189 89
imp 4186 4190
imp 4191 89
imp 4192 89
imp 4178 4193
imp 4194 89
imp 4195 89
imp 2956 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 2877 1233
imp 2878 1233
imp 1180 2605
all 4204
all 4205
imp 4206 1367
imp 4207 89
imp 4208 89
imp 387 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
= 64 531
imp 4218 89
imp 4217 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 3428 2935
imp 2928 4225
imp 4226 89
imp 4224 4227
imp 4228 89
imp 4229 89
imp 4203 4230
imp 4231 89
imp 4232 89
imp 4202 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 2794 1415
imp 2630 4117
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4123 2935
imp 2928 4245
imp 4246 89
imp 4244 4247
imp 4248 89
imp 4249 89
imp 4239 4250
imp 4251 89
imp 4252 89
imp 3021 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
= 142 8
imp 4258 4259
imp 4238 4260
imp 4201 4261
all 4262
imp 3066 1350
= 4179 0
imp 4265 1350
imp 1292 3090
all 4267
all 4268
imp 4269 1312
imp 4270 89
imp 4271 89
imp 387 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
= 64 2796
imp 4281 89
imp 4280 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4265 89
imp 4288 3140
imp 3133 4289
imp 4290 89
imp 4287 4291
imp 4292 89
imp 4293 89
imp 4266 4294
imp 4295 89
imp 4296 89
imp 4264 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 3177 2693
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 2703 3140
imp 3133 4308
imp 4309 89
imp 4307 4310
imp 4311 89
imp 4312 89
imp 2677 4313
imp 4314 89
imp 4315 89
imp 3161 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 2878 1415
imp 3220 4219
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 3428 3140
imp 3133 4328
imp 4329 89
imp 4327 4330
imp 4331 89
imp 4332 89
imp 4322 4333
imp 4334 89
imp 4335 89
imp 3205 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 2353
imp 4321 4342
imp 4302 4343
all 4344
all 4345
* 1001 142
= 4347 0
imp 4348 1350
* 1249 255
= 64 4350
imp 4351 89
imp 3299 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4348 89
imp 4358 3318
imp 3311 4359
imp 4360 89
imp 4357 4361
imp 4362 89
imp 4363 89
imp 4349 4364
imp 4365 89
imp 4366 89
imp 3266 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 2731 1233
imp 3355 2768
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 2774 3318
imp 3311 4379
imp 4380 89
imp 4378 4381
imp 4382 89
imp 4383 89
imp 4373 4384
imp 4385 89
imp 4386 89
imp 3339 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 3398 1588
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 1553 3318
imp 3311 4398
imp 4399 89
imp 4397 4400
imp 4401 89
imp 4402 89
imp 1572 4403
imp 4404 89
imp 4405 89
imp 3383 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 2353
imp 4392 4412
imp 4372 4413
all 4414
all 4415
all 4416
imp 207 4417
imp 2096 4418
imp 2094 4419
imp 3479 2280
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 2248 3498
imp 3491 4426
imp 4427 89
imp 4425 4428
imp 4429 89
imp 4430 89
imp 2278 4431
imp 4432 89
imp 4433 89
imp 3445 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 3535 2302
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 2096 3498
imp 3491 4445
imp 4446 89
imp 4444 4447
imp 4448 89
imp 4449 89
imp 2300 4450
imp 4451 89
imp 4452 89
imp 3519 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 3596 2353
imp 4458 4459
imp 4439 4460
all 4461
all 4462
all 4463
imp 207 4464
imp 2277 4465
imp 2872 4466
all 4467
spec 2364 255 2635
spec 4468 142 4469
spec 4420 127 4470
mp 2376 4471 2635
mp 1553 4472 2635
mp 1387 4473 2635
spec 4346 17 4474
spec 4263 5 4475
spec 4176 1 4476
mp 2377 2635 2635
intro 4478
intro 4479
mp 2381 2635 4480
intro 4481
dne 4482
mp 2376 4483 2635
mp 2299 4477 4484
mp 2383 2635 2635
intro 4486
intro 4487
mp 2386 2635 4488
intro 4489
dne 4490
mp 2376 4491 2635
mp 2321 4485 4492
mp 2388 2635 2635
intro 4494
intro 4495
mp 2391 2635 4496
intro 4497
dne 4498
mp 2376 4499 2635
mp 2352 4493 4500
mp 2353 2635 4501
intro 4502
mp 2378 4074 4503
intro 4504
dne 4505
intro 4506
intro 4507
intro 4508
gen 4509
gen 4510
gen 4511
intro 4512
intro 4513
gen 4514
gen 4515
gen 4516
mp 2403 4032 4517
intro 4518
= 127 18
imp 2691 2302
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 4161
imp 4526 89
imp 4527 89
imp 2300 4528
imp 4529 89
imp 4530 89
imp 2675 4531
imp 4532 89
imp 4533 89
all 4534
= 142 2196
imp 4265 1415
imp 3220 4282
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 4291
imp 4543 89
imp 4544 89
imp 4537 4545
imp 4546 89
imp 4547 89
imp 3205 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
+ 142 127
= 1 4554
imp 4553 4555
imp 2674 2197
imp 4075 2197
imp 2206 2530
all 4559
all 4560
imp 4561 2227
imp 4562 89
imp 4563 89
imp 387 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
= 2239 4077
imp 4573 89
imp 4572 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
= 2704 69
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4085 4584
imp 2702 4585
imp 4586 89
imp 4579 4587
imp 4588 89
imp 4589 89
imp 4558 4590
imp 4591 89
imp 4592 89
imp 4557 4593
imp 4594 89
= 4554 0
imp 2877 4596
imp 4177 4596
+ 1249 1001
= 184 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 2605
all 4604
all 4605
+ 531 479
s 4607
* 4608 5
s 4609
= 416 4610
imp 4611 89
all 4612
imp 4613 89
* 1 4610
+ 4615 127
= 17 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4614 4621
imp 4622 89
imp 4623 89
imp 4606 4624
imp 4625 89
imp 4626 89
imp 387 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 4181
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 4190
imp 4641 89
imp 4642 89
imp 4598 4643
imp 4644 89
imp 4645 89
imp 4597 4646
imp 4647 89
imp 2797 1415
imp 3398 2836
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 2842 3318
imp 3311 4655
imp 4656 89
imp 4654 4657
imp 4658 89
imp 4659 89
imp 4649 4660
imp 4661 89
imp 4662 89
imp 3383 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
+ 255 142
= 1 4669
imp 4668 4670
all 4671
imp 4648 4672
imp 2880 1415
imp 3577 2919
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 2929 3498
imp 3491 4680
imp 4681 89
imp 4679 4682
imp 4683 89
imp 4684 89
imp 4674 4685
imp 4686 89
imp 4687 89
imp 3563 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 1622
all 4694
imp 4550 4695
all 4696
imp 3398 1418
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 1234 3318
imp 3311 4703
imp 4704 89
imp 4702 4705
imp 4706 89
imp 4707 89
imp 1417 4708
imp 4709 89
imp 4710 89
imp 3383 4711
imp 4712 89
imp 3765 1622
all 4714
imp 4713 4715
all 4716
all 4717
spec 1628 479 2635
spec 4718 2240 4719
spec 4697 2196 4720
spec 4673 59 4721
= 1379 479
imp 4723 89
imp 4115 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
= 2704 17
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4123 4734
imp 2702 4735
imp 4736 89
imp 4729 4737
imp 4738 89
imp 4739 89
imp 4101 4740
imp 4741 89
imp 4742 89
imp 4100 4743
imp 4744 89
imp 2877 1509
imp 2878 1509
imp 2736 2605
all 4748
all 4749
imp 4750 2755
imp 4751 89
imp 4752 89
imp 387 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
= 578 531
imp 4762 89
imp 4761 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
= 2930 127
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 3428 4773
imp 2928 4774
imp 4775 89
imp 4768 4776
imp 4777 89
imp 4778 89
imp 4747 4779
imp 4780 89
imp 4781 89
imp 4746 4782
imp 4783 89
imp 2877 1350
imp 1292 2605
all 4786
all 4787
imp 4788 1312
imp 4789 89
imp 4790 89
imp 387 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 4117
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 4247
imp 4805 89
imp 4806 89
imp 4101 4807
imp 4808 89
imp 4809 89
imp 4785 4810
imp 4811 89
* 1 163
= 4813 4179
imp 4814 89
imp 4635 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
= 2930 163
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4187 4825
imp 2928 4826
imp 4827 89
imp 4820 4828
imp 4829 89
imp 4830 89
imp 4598 4831
imp 4832 89
imp 4833 89
imp 4597 4834
imp 4835 89
imp 4812 4836
imp 4784 4837
imp 4123 4838
imp 3428 4839
imp 3061 4840
imp 3066 2095
imp 2676 2095
imp 2962 3090
all 4844
all 4845
imp 4846 2982
imp 4847 89
imp 4848 89
imp 387 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
= 1379 1001
imp 4858 89
imp 4857 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
= 3135 17
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 2703 4869
imp 3133 4870
imp 4871 89
imp 4864 4872
imp 4873 89
imp 4874 89
imp 4843 4875
imp 4876 89
imp 4877 89
imp 4842 4878
imp 4879 89
imp 3066 1509
imp 2736 3090
all 4882
all 4883
imp 4884 2755
imp 4885 89
imp 4886 89
imp 387 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 4219
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 4330
imp 4901 89
imp 4902 89
imp 4747 4903
imp 4904 89
imp 4905 89
imp 4881 4906
imp 4907 89
= 4669 0
imp 3066 4909
imp 4265 4909
+ 1511 1249
= 184 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 3090
all 4917
all 4918
s 2202
* 4920 5
s 4921
= 416 4922
imp 4923 89
all 4924
imp 4925 89
* 1 4922
+ 4927 127
= 17 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4926 4933
imp 4934 89
imp 4935 89
imp 4919 4936
imp 4937 89
imp 4938 89
imp 387 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
= 2239 2796
imp 4948 89
imp 4947 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
= 3135 69
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 4288 4959
imp 3133 4960
imp 4961 89
imp 4954 4962
imp 4963 89
imp 4964 89
imp 4911 4965
imp 4966 89
imp 4967 89
imp 4910 4968
imp 4969 89
imp 4908 4970
imp 4880 4971
imp 3428 4972
imp 2703 4973
imp 3260 4974
all 4975
imp 3265 2794
imp 2731 2794
imp 2802 3285
all 4979
all 4980
imp 4981 2822
imp 4982 89
imp 4983 89
imp 387 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
= 1379 1249
imp 4993 89
imp 4992 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
= 3313 17
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 2774 5004
imp 3311 5005
imp 5006 89
imp 4999 5007
imp 5008 89
imp 5009 89
imp 4978 5010
imp 5011 89
imp 5012 89
imp 4977 5013
imp 5014 89
imp 3355 2693
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 2703 3318
imp 3311 5021
imp 5022 89
imp 5020 5023
imp 5024 89
imp 5025 89
imp 2677 5026
imp 5027 89
imp 5028 89
imp 3339 5029
imp 5030 89
+ 392 17
= 5032 0
imp 3265 5033
imp 2797 5033
+ 2104 531
= 184 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 3285
all 5041
all 5042
s 3849
* 5044 5
s 5045
= 416 5046
imp 5047 89
all 5048
imp 5049 89
* 1 5046
+ 5051 127
= 17 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 5050 5057
imp 5058 89
imp 5059 89
imp 5043 5060
imp 5061 89
imp 5062 89
imp 387 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
= 2239 2834
imp 5072 89
imp 5071 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
= 3313 69
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 2842 5083
imp 3311 5084
imp 5085 89
imp 5078 5086
imp 5087 89
imp 5088 89
imp 5035 5089
imp 5090 89
imp 5091 89
imp 5034 5092
imp 5093 89
imp 5031 5094
imp 5015 5095
imp 2703 5096
imp 2774 5097
imp 3439 5098
all 5099
all 5100
imp 2957 1350
= 1379 1511
imp 5103 89
imp 3479 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
= 3493 17
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 3001 5114
imp 3491 5115
imp 5116 89
imp 5109 5117
imp 5118 89
imp 5119 89
imp 5102 5120
imp 5121 89
imp 5122 89
imp 3445 5123
imp 5124 89
imp 3535 2768
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 2774 3498
imp 3491 5131
imp 5132 89
imp 5130 5133
imp 5134 89
imp 5135 89
imp 4373 5136
imp 5137 89
imp 5138 89
imp 3519 5139
imp 5140 89
imp 3444 2197
imp 2880 2197
imp 2206 3465
all 5144
all 5145
imp 5146 2227
imp 5147 89
imp 5148 89
imp 387 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
= 2239 2917
imp 5158 89
imp 5157 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
= 3493 69
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 2929 5169
imp 3491 5170
imp 5171 89
imp 5164 5172
imp 5173 89
imp 5174 89
imp 5143 5175
imp 5176 89
imp 5177 89
imp 5142 5178
imp 5179 89
imp 5141 5180
imp 5125 5181
imp 2774 5182
imp 3001 5183
imp 3620 5184
all 5185
all 5186
all 5187
= 59 2589
imp 5189 89
all 5190
imp 5191 89
= 1 2514
imp 2065 5193
imp 5192 5194
all 5195
imp 5196 89
imp 3666 5197
imp 5198 89
imp 3162 1350
= 1379 2104
imp 5201 89
imp 3657 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
= 3667 17
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 3185 5212
imp 3666 5213
imp 5214 89
imp 5207 5215
imp 5216 89
imp 5217 89
imp 5200 5218
imp 5219 89
imp 5220 89
imp 3626 5221
imp 5222 89
imp 3707 1588
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 3754
imp 5229 89
imp 5230 89
imp 2160 5231
imp 5232 89
imp 5233 89
imp 3693 5234
imp 5235 89
imp 3625 2197
* 1511 142
= 5238 0
imp 5239 2197
imp 2206 3643
all 5241
all 5242
imp 5243 2227
imp 5244 89
imp 5245 89
imp 387 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
* 2104 255
= 2239 5255
imp 5256 89
imp 5254 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5239 89
= 3667 69
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5263 5268
imp 3666 5269
imp 5270 89
imp 5262 5271
imp 5272 89
imp 5273 89
imp 5240 5274
imp 5275 89
imp 5276 89
imp 5237 5277
imp 5278 89
imp 5236 5279
imp 5223 5280
imp 1553 5281
imp 3185 5282
imp 5199 5283
all 5284
all 5285
all 5286
all 5287
= 372 2589
imp 5289 89
all 5290
imp 5291 89
= 59 3074
imp 5293 89
all 5294
imp 5295 89
= 1 2589
imp 2065 5297
imp 5296 5298
all 5299
imp 5300 89
imp 5292 5301
imp 5302 89
+ 2589 1
= 5304 51
imp 5305 89
all 5306
imp 5307 89
imp 5308 1350
v n19
* 5 5310
s 5311
+ 5312 1
= 5313 398
imp 5314 89
all 5315
imp 5316 89
+ 403 5311
= 142 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5317 5323
imp 5324 89
imp 322 5325
imp 1292 5326
all 5327
all 5328
imp 5329 1312
imp 5330 89
imp 5331 89
imp 387 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 2136
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
* 2589 1
= 5346 17
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 2096 5351
imp 5292 5352
imp 5353 89
imp 5345 5354
imp 5355 89
imp 5356 89
imp 2103 5357
imp 5358 89
imp 5359 89
imp 5309 5360
imp 5361 89
imp 5308 1233
imp 1180 5326
all 5364
all 5365
imp 5366 1367
imp 5367 89
imp 5368 89
imp 387 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 1588
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
= 5346 5
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 1553 5387
imp 5292 5388
imp 5389 89
imp 5382 5390
imp 5391 89
imp 5392 89
imp 2160 5393
imp 5394 89
imp 5395 89
imp 5363 5396
imp 5397 89
imp 5308 2197
imp 2206 5326
all 5400
all 5401
imp 5402 2227
imp 5403 89
imp 5404 89
imp 387 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 2242
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
= 5346 69
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 2248 5423
imp 5292 5424
imp 5425 89
imp 5418 5426
imp 5427 89
imp 5428 89
imp 2201 5429
imp 5430 89
imp 5431 89
imp 5399 5432
imp 5433 89
imp 5398 5434
imp 5362 5435
imp 1553 5436
imp 2096 5437
imp 5303 5438
all 5439
all 5440
all 5441
all 5442
all 5443
spec 2275 479 2635
spec 5444 392 5445
spec 5288 255 5446
spec 5188 127 5447
spec 5101 17 5448
spec 4976 5 5449
spec 4841 1 5450
mp 2872 5451 2635
mp 4123 5452 2635
mp 2096 5453 2635
mp 4745 5454 2635
mp 4533 5455 2635
mp 4595 4722 5456
spec 4556 142 5457
mp 4201 5458 2635
mp 4536 2635 5459
intro 5460
gen 5461
mp 4535 2635 5462
intro 5463
dne 5464
mp 4520 2635 5465
intro 5466
gen 5467
mp 2320 2635 5468
intro 5469
dne 5470
intro 5471
intro 5472
intro 5473
gen 5474
gen 5475
gen 5476
intro 5477
intro 5478
intro 5479
gen 5480
gen 5481
gen 5482
mp 2365 4519 5483
intro 5484
imp 2674 4596
imp 4075 4596
imp 4603 2530
all 5488
all 5489
imp 5490 4624
imp 5491 89
imp 5492 89
imp 387 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
* 1 724
= 5502 4077
imp 5503 89
imp 5501 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
= 2704 724
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 4085 5514
imp 2702 5515
imp 5516 89
imp 5509 5517
imp 5518 89
imp 5519 89
imp 5487 5520
imp 5521 89
imp 5522 89
imp 5486 5523
imp 5524 89
imp 4115 2136
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 2096 4734
imp 2702 5531
imp 5532 89
imp 5530 5533
imp 5534 89
imp 5535 89
imp 2103 5536
imp 5537 89
imp 5538 89
imp 4100 5539
imp 5540 89
imp 2877 4909
imp 4177 4909
imp 4916 2605
all 5544
all 5545
imp 5546 4936
imp 5547 89
imp 5548 89
imp 387 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
* 1 1870
= 5558 4179
imp 5559 89
imp 5557 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
= 2930 1870
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 4187 5570
imp 2928 5571
imp 5572 89
imp 5565 5573
imp 5574 89
imp 5575 89
imp 5543 5576
imp 5577 89
imp 5578 89
imp 5542 5579
imp 5580 89
= 372 51
imp 5582 89
all 5583
imp 5584 89
spec 196 51 2635
= 3062 5
imp 5587 89
all 5588
imp 5589 89
= 372 5
imp 5591 89
all 5592
imp 5593 89
imp 5590 5594
imp 3133 5595
= 372 17
imp 5597 89
all 5598
imp 5599 89
imp 123 5594
imp 5600 5601
all 5602
spec 140 371 2635
spec 5603 531 5604
spec 5596 51 5605
mp 2928 2635 2635
intro 5607
intro 5608
mp 3060 2635 5609
intro 5610
dne 5611
mp 2928 5606 5612
mp 2877 5613 2635
mp 5585 5586 5614
intro 5615
dne 5616
intro 5617
mp 5542 2635 5618
= 0 4077
= 445 4179
imp 5621 89
all 5622
imp 5623 89
= 0 1
imp 5625 89
imp 659 5626
spec 204 0 2635
spec 5627 4077 5628
= 445 479
imp 5630 89
all 5631
imp 5632 89
= 445 531
imp 5634 89
all 5635
imp 5636 89
= 445 1001
imp 5638 89
all 5639
imp 5640 89
* 1001 5
= 445 5642
imp 5643 89
all 5644
imp 5645 89
imp 659 5646
imp 5641 5647
spec 666 479 2635
spec 5648 392 5649
= 0 479
imp 5651 89
= 2 531
imp 5653 89
all 5654
imp 5655 89
imp 5626 659
imp 112 5657
spec 225 0 2635
spec 5658 479 5659
spec 112 479 2635
mp 5656 5660 5661
refl 0
law 5663
subst 206 0 479 2635 5664
mp 2878 2635 5665
intro 5666
mp 5652 5662 5667
mp 5637 5650 5668
= 0 392
imp 5670 89
= 2 479
imp 5672 89
all 5673
imp 5674 89
spec 5658 392 5659
spec 112 392 2635
mp 5675 5676 5677
subst 206 0 392 2635 5664
mp 2794 2635 5679
intro 5680
mp 5671 5678 5681
mp 5633 5669 5682
mp 5624 5629 5683
= 1 4179
refl 4077
law 5686
subst 5685 4077 0 2635 5687
mp 5620 5684 5688
intro 5689
mp 4177 5690 2635
intro 5691
dne 5692
intro 5693
mp 5543 2635 5694
s 1870
+ 5696 1
= 5697 4610
imp 5698 89
all 5699
imp 5700 89
+ 4615 1870
= 17 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5701 5707
imp 5708 89
imp 5709 89
imp 5490 5710
imp 5711 89
imp 5712 89
imp 387 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
* 59 724
= 5722 4077
imp 5723 89
imp 5721 5724
imp 5725 89
spec 5563 59 2635
= 1140 4922
imp 5728 89
all 5729
imp 5730 89
+ 4927 1138
= 17 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 5731 5737
imp 5738 89
imp 5739 89
imp 5546 5740
imp 5741 89
imp 5742 89
imp 387 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 4761 5751
+ 2104 392
= 184 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 3090
all 5758
all 5759
+ 1249 142
s 5761
* 5762 5
s 5763
= 3809 5764
imp 5765 89
all 5766
imp 5767 89
* 1 5764
+ 5769 3807
= 17 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5768 5775
imp 5776 89
imp 5777 89
imp 5760 5778
imp 5779 89
imp 5780 89
imp 387 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 3987 5789
all 5790
= 254 2741
imp 5792 89
all 5793
imp 5794 89
+ 2746 142
= 17 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 5795 5801
imp 5802 89
imp 5803 89
imp 2739 5804
imp 5805 89
imp 5806 89
imp 387 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 962 3285
all 5816
all 5817
imp 5818 1039
imp 5819 89
imp 5820 89
imp 387 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
+ 2514 392
= 184 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 3285
all 5835
all 5836
+ 1511 142
s 5838
* 5839 5
s 5840
= 1140 5841
imp 5842 89
all 5843
imp 5844 89
* 1 5841
+ 5846 1138
= 17 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 5845 5852
imp 5853 89
imp 5854 89
imp 5837 5855
imp 5856 89
imp 5857 89
imp 387 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5829 5866
all 5867
all 5868
imp 2993 5869
imp 962 3465
all 5871
all 5872
imp 5873 1039
imp 5874 89
imp 5875 89
imp 387 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 1134 3465
all 5885
all 5886
imp 5887 1158
imp 5888 89
imp 5889 89
imp 387 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5884 5898
all 5899
all 5900
imp 3987 5901
all 5902
spec 1175 531 2635
spec 5903 255 5904
spec 5870 5 5905
mp 5815 5906 2635
spec 5791 142 5907
spec 5752 1 5908
mp 4115 5909 2635
mp 5721 2635 5910
* 69 1870
= 5912 1
* 5 127
* 5914 1379
* 1993 5914
= 5916 1
* 479 1379
* 531 5914
= 5919 2704
refl 5918
law 5921
subst 5920 1379 392 2635 5922
* 1 5914
= 5916 5924
refl 5915
law 5926
subst 5925 5914 479 2635 5927
subst 5917 5918 4077 5923 5928
* 5 1998
* 1 5930
= 1 5916
* 1 1998
* 5 5933
* 127 142
* 5 5935
* 17 5936
= 5937 1
* 64 1998
* 5 17
* 5940 1
* 5 70
= 5941 5942
spec 86 1 2635
spec 85 5 5944
spec 5943 1998 5945
* 59 1998
* 69 5935
* 1 5935
= 5948 5949
= 70 1379
spec 66 5 2635
spec 5951 1 5952
refl 5947
law 5954
subst 5950 59 64 5953 5955
= 1 5948
* 163 1
* 127 59
= 5958 5959
all 5960
spec 86 5 2635
spec 5961 1 5962
spec 84 1998 5963
subst 5957 5947 5934 5964 5955
subst 5938 5947 5939 5956 5965
subst 5938 5939 5931 5946 5966
* 127 1379
* 5 5968
* 142 5914
* 17 5970
= 5971 70
= 5970 1
* 5 1870
= 5974 59
* 1 142
= 1428 5976
spec 66 127 2635
spec 5977 17 5978
refl 5502
law 5980
subst 5975 724 1998 5979 5981
* 578 17
* 5 142
* 5984 1
* 5 1428
= 5985 5986
spec 85 127 5944
spec 5987 17 5988
* 668 17
* 1776 127
= 5991 578
spec 5977 1 5978
refl 5990
law 5994
subst 5992 668 578 5993 5995
= 1 5991
* 1776 1
* 142 59
= 5998 5999
* 1744 1
* 255 59
= 6001 6002
all 6003
spec 86 127 2635
spec 6004 1 6005
spec 6000 17 6006
subst 5997 5990 5968 6007 5995
subst 5973 5990 5983 5996 6008
subst 5973 5983 5502 5989 6009
subst 5973 5502 5933 5982 6010
refl 5969
law 6012
subst 5972 5968 5933 6011 6013
* 1993 1
* 17 1428
= 6015 6016
spec 5961 127 5962
spec 6017 1379 6018
subst 5917 5969 5934 6014 6019
subst 5917 5934 5931 5967 6020
subst 5932 5915 5931 6021 5927
* 64 724
* 5940 1870
= 6024 5941
refl 6023
law 6026
subst 6025 724 1998 5979 6027
= 5912 5558
refl 5722
law 6030
subst 6029 59 64 5953 6031
subst 5913 6023 5939 6028 6032
subst 5913 5939 5931 5946 6033
subst 5913 5931 5915 6022 6034
subst 5913 5915 4077 5929 6035
mp 5723 5911 6036
intro 6037
mp 5726 5727 6038
intro 6039
mp 5565 2635 6040
= 2930 142
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
= 3135 255
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
= 3135 1744
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 3140 6056
imp 6051 6057
imp 3260 6058
imp 3318 5083
imp 5004 6060
imp 3439 6061
all 6062
spec 2078 531 2635
spec 6063 127 6064
spec 6059 17 6065
mp 3061 6066 2635
imp 2878 2095
= 5976 531
imp 6069 89
imp 2993 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 3428 6046
imp 2928 6076
imp 6077 89
imp 6075 6078
imp 6079 89
imp 6080 89
imp 6068 6081
imp 6082 89
imp 6083 89
imp 2956 6084
imp 6085 89
imp 3066 2794
imp 2676 2794
imp 2802 3090
all 6089
all 6090
imp 6091 2822
imp 6092 89
imp 6093 89
imp 387 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 2693
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 4310
imp 6108 89
imp 6109 89
imp 6088 6110
imp 6111 89
imp 6112 89
imp 6087 6113
imp 6114 89
imp 6115 4309
imp 3398 2768
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 4381
imp 6122 89
imp 6123 89
imp 3022 6124
imp 6125 89
imp 6126 89
imp 3383 6127
imp 6128 89
imp 6129 4380
all 6130
imp 3577 1418
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 1234 3498
imp 3491 6137
imp 6138 89
imp 6136 6139
imp 6140 89
imp 6141 89
imp 1417 6142
imp 6143 89
imp 6144 89
imp 3563 6145
imp 6146 89
imp 6147 6138
all 6148
all 6149
spec 1454 531 2635
spec 6150 479 6151
spec 6131 255 6152
spec 6116 127 6153
mp 6086 6154 2635
mp 2928 6155 5612
mp 3428 6156 2635
mp 6046 6067 6157
imp 2794 1509
= 578 479
imp 6160 89
imp 4761 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 4123 4773
imp 2928 6167
imp 6168 89
imp 6166 6169
imp 6170 89
imp 6171 89
imp 6159 6172
imp 6173 89
imp 6174 89
imp 4746 6175
imp 6176 89
imp 4857 4219
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6182 4330
imp 6183 89
imp 6184 89
imp 6068 6185
imp 6186 89
imp 6187 89
imp 4842 6188
imp 6189 89
imp 6190 4329
imp 2676 1415
imp 3398 2693
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 5023
imp 6198 89
imp 6199 89
imp 6192 6200
imp 6201 89
imp 6202 89
imp 3383 6203
imp 6204 89
imp 6205 5022
all 6206
spec 6150 392 6151
spec 6207 142 6208
spec 6191 17 6209
mp 6177 6210 2635
mp 2928 6211 5612
mp 4123 6212 2635
mp 4773 6158 6213
intro 6214
intro 6215
mp 5572 6041 6216
intro 6217
mp 5575 5695 6218
intro 6219
mp 5578 5619 6220
intro 6221
intro 6222
mp 2135 2635 2635
intro 6224
intro 6225
mp 5526 2635 6226
intro 6227
dne 6228
mp 2135 6223 6229
intro 6230
mp 4115 2635 2635
intro 6232
intro 6233
mp 5526 2635 6234
intro 6235
dne 6236
mp 4115 6231 6237
intro 6238
mp 5527 6239 2635
mp 5581 2635 6240
intro 6241
gen 6242
mp 5529 2635 6243
intro 6244
dne 6245
intro 6246
mp 5532 2635 2635
intro 6248
intro 6249
mp 5534 2635 6250
intro 6251
dne 6252
mp 5532 6247 6253
intro 6254
mp 5530 2635 2635
intro 6256
intro 6257
mp 5534 2635 6258
intro 6259
dne 6260
mp 5530 6255 6261
intro 6262
mp 5535 2635 2635
intro 6264
intro 6265
mp 5537 2635 6266
intro 6267
dne 6268
mp 5535 6263 6269
intro 6270
mp 2103 2635 2635
intro 6272
intro 6273
mp 5537 2635 6274
intro 6275
dne 6276
mp 2103 6271 6277
intro 6278
mp 5538 2635 2635
intro 6280
intro 6281
mp 5540 2635 6282
intro 6283
dne 6284
mp 5538 6279 6285
intro 6286
mp 4100 2635 2635
intro 6288
intro 6289
mp 5540 2635 6290
intro 6291
dne 6292
mp 4100 6287 6293
intro 6294
mp 5541 6295 2635
intro 6296
mp 2137 2635 6226
intro 6298
dne 6299
mp 2135 6297 6300
intro 6301
mp 2134 2635 2635
intro 6303
intro 6304
mp 2137 2635 6305
intro 6306
dne 6307
mp 2134 6302 6308
intro 6309
mp 2138 6310 2635
mp 5525 2635 6311
intro 6312
gen 6313
mp 2140 2635 6314
intro 6315
dne 6316
intro 6317
mp 2149 2635 2635
intro 6319
intro 6320
mp 2151 2635 6321
intro 6322
dne 6323
mp 2149 6318 6324
intro 6325
mp 2141 2635 2635
intro 6327
intro 6328
mp 2151 2635 6329
intro 6330
dne 6331
mp 2141 6326 6332
intro 6333
mp 2152 2635 2635
intro 6335
intro 6336
mp 2154 2635 6337
intro 6338
dne 6339
mp 2152 6334 6340
intro 6341
mp 2154 2635 6274
intro 6343
dne 6344
mp 2103 6342 6345
intro 6346
mp 2155 2635 2635
intro 6348
intro 6349
mp 2157 2635 6350
intro 6351
dne 6352
mp 2155 6347 6353
intro 6354
mp 2102 2635 2635
intro 6356
intro 6357
mp 2157 2635 6358
intro 6359
dne 6360
mp 2102 6355 6361
intro 6362
mp 2158 6363 2635
intro 6364
intro 6365
intro 6366
intro 6367
intro 6368
gen 6369
gen 6370
gen 6371
gen 6372
gen 6373
gen 6374
gen 6375
mp 2276 5485 6376
intro 6377
imp 676 1094
imp 1094 676
imp 6380 89
imp 6379 6381
imp 853 2037
all 6383
imp 743 441
imp 698 6385
all 6386
= 59 161
imp 6388 89
all 6389
imp 6390 89
imp 6391 698
imp 698 6391
imp 6393 89
imp 6392 6394
imp 6395 89
imp 6387 6396
all 6397
spec 2063 5 2635
spec 6398 1 6399
spec 2061 17 6400
= 1 142
imp 2065 6402
imp 743 6403
all 6404
imp 6405 89
imp 1427 6406
mp 6405 2635 2635
intro 6408
intro 6409
mp 6407 2635 6410
intro 6411
dne 6412
spec 6404 1 6413
mp 853 6414 2635
mp 2065 6415 2635
subst 853 1 127 6416 2635
mp 1802 2635 6417
intro 6418
dne 6419
intro 6420
intro 6421
gen 6422
mp 6384 6401 6423
mp 6379 2635 2635
intro 6425
intro 6426
mp 6382 6424 6427
intro 6428
dne 6429
mp 676 6430 2635
mp 1094 2635 6431
intro 6432
intro 6433
intro 6434
intro 6435
gen 6436
gen 6437
gen 6438
mp 2079 6378 6439
intro 6440
imp 2002 698
imp 698 2002
imp 6443 89
imp 6442 6444
= 59 5935
imp 6446 89
all 6447
imp 6448 89
imp 6449 787
imp 787 6449
imp 6451 89
imp 6450 6452
imp 6453 89
imp 6387 6454
imp 6391 853
imp 853 6391
imp 6457 89
imp 6456 6458
imp 6459 89
imp 2039 6460
all 6461
spec 2051 5 2635
spec 6462 17 6463
spec 6455 1 6464
mp 2055 6465 2635
mp 6442 2635 2635
intro 6467
intro 6468
mp 6445 6466 6469
intro 6470
dne 6471
= 668 578
spec 66 17 2635
spec 6473 5 6474
subst 1090 69 5940 6475 2635
mp 2002 6472 6476
intro 6477
mp 2056 2635 6478
= 1 724
refl 69
law 6481
subst 6480 69 5940 6475 6482
= 70 127
imp 6484 89
all 6485
imp 6486 89
= 70 163
imp 6488 89
all 6489
imp 6490 89
imp 6487 6491
spec 679 1 2635
spec 678 5 6493
spec 6492 17 6494
mp 698 6495 2635
subst 1090 5940 69 6483 6496
intro 6497
mp 2057 6479 6498
intro 6499
intro 6500
gen 6501
gen 6502
gen 6503
mp 2064 6441 6504
intro 6505
* 17 51
spec 53 17 2635
= 59 163
imp 6509 89
all 6510
imp 6511 89
imp 787 2024
imp 698 6513
all 6514
imp 6515 89
imp 2020 6516
imp 6517 89
imp 6518 89
imp 97 6519
imp 6520 89
= 55 127
imp 6522 89
all 6523
imp 6524 89
imp 853 2024
imp 787 6526
all 6527
imp 6528 89
imp 6525 6529
imp 6530 89
imp 6531 89
imp 2020 6532
imp 6533 89
= 59 1870
imp 6535 89
all 6536
imp 6537 89
* 142 51
= 59 6539
imp 6540 89
all 6541
imp 6542 89
imp 6538 6543
imp 6391 6544
imp 6534 6545
= 55 142
imp 6547 89
all 6548
imp 6549 89
imp 743 2024
imp 853 6551
all 6552
imp 6553 89
imp 6550 6554
imp 6555 89
imp 6556 89
imp 6525 6557
imp 6558 89
= 59 6507
imp 6560 89
all 6561
imp 6562 89
imp 1997 6563
imp 2002 6564
imp 6559 6565
all 6566
imp 1978 853
imp 743 6568
all 6569
imp 6570 89
imp 1970 6571
imp 6572 89
imp 6573 89
imp 1974 6574
imp 6575 89
imp 1992 2002
imp 1997 6577
imp 6576 6578
all 6579
all 6580
spec 2009 1 2635
spec 2008 5 6582
spec 6581 51 6583
spec 6567 17 6584
spec 6546 1 6585
spec 2035 1 2635
spec 2034 5 6587
mp 2039 6588 2635
mp 6521 6586 6589
= 1379 70
spec 6510 17 2635
= 1 163
spec 6473 1 6474
refl 70
law 6595
subst 6593 70 1379 6594 6596
mp 6591 6592 6597
intro 6598
mp 6512 6590 6599
mp 2043 6600 2635
subst 1090 6507 17 6508 6601
intro 6602
mp 2044 2635 6603
= 70 142
imp 6605 89
all 6606
imp 6607 89
= 70 1776
imp 6609 89
all 6610
imp 6611 89
imp 6608 6612
spec 678 17 6493
spec 6613 5 6614
mp 787 6615 2635
intro 6616
mp 2045 6604 6617
intro 6618
intro 6619
gen 6620
gen 6621
gen 6622
mp 2052 6506 6623
intro 6624
spec 97 5 2635
mp 2020 2635 6626
spec 97 1 2635
mp 97 2635 6628
spec 2012 1 2635
spec 2011 51 6630
spec 6383 1 2635
mp 787 6632 2635
mp 698 6633 2635
mp 441 6631 6634
intro 6635
intro 6636
gen 6637
mp 2027 6629 6638
intro 6639
mp 2030 6627 6640
intro 6641
intro 6642
gen 6643
gen 6644
mp 2036 6625 6645
intro 6646
spec 92 5 2635
subst 1094 5 1 2635 6648
intro 6649
gen 6650
gen 6651
mp 2013 6647 6652
intro 6653
* 127 392
= 59 6655
imp 6656 89
all 6657
imp 6658 89
= 59 1051
imp 6660 89
all 6661
imp 6662 89
* 142 479
= 59 6664
imp 6665 89
all 6666
imp 6667 89
* 142 392
= 59 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 698
imp 6668 6674
all 6675
imp 6676 89
imp 6663 6677
imp 6678 89
imp 6679 89
imp 6659 6680
imp 6681 89
imp 6682 89
all 6683
* 255 531
= 59 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 1696
all 6690
imp 6691 89
imp 698 6692
imp 6693 89
imp 6694 89
imp 6668 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
spec 1961 5984 2635
spec 6700 5914 6701
= 70 5935
imp 6703 89
all 6704
imp 6705 89
= 668 1051
imp 6707 89
all 6708
imp 6709 89
= 668 6655
imp 6711 89
all 6712
imp 6713 89
mp 6679 2635 2635
intro 6715
intro 6716
mp 6681 2635 6717
intro 6718
dne 6719
mp 6676 2635 2635
intro 6721
intro 6722
mp 6678 6720 6723
intro 6724
dne 6725
spec 6675 17 6726
= 1988 1988
spec 6712 255 2635
refl 1988
law 6730
mp 6728 6729 6731
intro 6732
mp 6714 6727 6733
= 1993 1993
spec 6708 142 2635
refl 1993
law 6737
mp 6735 6736 6738
intro 6739
mp 6710 6734 6740
* 142 255
= 668 6742
imp 6743 89
all 6744
imp 6745 89
= 70 6742
imp 6747 89
all 6748
imp 6749 89
imp 1094 1432
imp 1802 6751
imp 1090 1287
imp 1391 6753
all 6754
spec 1098 17 2635
spec 6755 5 6756
spec 6752 5935 6757
= 668 6669
imp 6759 89
all 6760
imp 6761 89
= 668 6664
imp 6763 89
all 6764
imp 6765 89
* 255 479
= 59 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 787
imp 6689 6772
= 70 6669
imp 6774 89
all 6775
imp 6776 89
all 6773
imp 6778 89
imp 6777 6779
= 70 6664
imp 6781 89
all 6782
imp 6783 89
imp 6780 89
imp 6785 89
imp 6784 6786
mp 6785 2635 2635
intro 6788
intro 6789
mp 6787 2635 6790
intro 6791
dne 6792
mp 6778 2635 2635
intro 6794
intro 6795
mp 6780 6793 6796
intro 6797
dne 6798
spec 6773 17 6799
mp 6766 6800 2635
mp 6762 6801 2635
mp 672 6758 6802
* 255 392
= 59 6804
imp 6805 89
all 6806
imp 6807 89
* 255 17
* 6809 1
= 6810 1744
imp 6811 89
all 6812
imp 6813 89
imp 1090 6814
* 392 17
* 6816 1
* 392 5
= 6817 6818
imp 6819 89
all 6820
imp 6821 89
imp 1090 6822
all 6823
spec 1965 127 2635
spec 6824 1 6825
spec 6815 142 6826
imp 2369 1978
imp 2087 6828
= 1283 392
imp 6830 89
all 6831
imp 6832 89
all 6829
imp 6834 89
imp 6833 6835
= 1283 479
imp 6837 89
all 6838
imp 6839 89
imp 6836 89
imp 6841 89
imp 6840 6842
mp 6841 2635 2635
intro 6844
intro 6845
mp 6843 2635 6846
intro 6847
dne 6848
mp 6834 2635 2635
intro 6850
intro 6851
mp 6836 6849 6852
intro 6853
dne 6854
spec 6829 1 6855
= 5998 6664
imp 6857 89
all 6858
imp 6859 89
imp 6814 1090
imp 1553 6861
imp 6822 1090
imp 2096 6863
all 6864
spec 1243 127 2635
spec 6865 1 6866
spec 6862 392 6867
mp 1387 6868 2635
= 1 1776
refl 668
law 6871
subst 6870 668 5 2635 6872
mp 6784 2635 2635
intro 6874
intro 6875
mp 6787 2635 6876
intro 6877
dne 6878
subst 6689 5 668 6873 6879
mp 6860 6869 6880
mp 2369 6856 6881
= 5998 6669
imp 6883 89
all 6884
imp 6885 89
spec 6862 255 6867
mp 1387 6887 2635
mp 6777 2635 2635
intro 6889
intro 6890
mp 6780 6793 6891
intro 6892
dne 6893
subst 6771 5 668 6873 6894
mp 6886 6888 6895
mp 1978 6882 6896
mp 743 6827 6897
subst 6808 668 5 2635 6898
mp 6750 6803 6899
mp 6746 2635 6900
intro 6901
gen 6902
mp 1093 6741 6903
intro 6904
dne 6905
mp 6706 2635 6906
intro 6907
gen 6908
mp 6684 6702 6909
intro 6910
dne 6911
mp 2002 2635 6912
intro 6913
= 1 1998
= 578 0
subst 1622 5 0 2635 4044
spec 49 17 2635
subst 6916 0 5 6917 6918
refl 5940
law 6920
subst 6915 5940 0 6919 6921
spec 102 1 2635
subst 1090 0 5940 6922 6923
mp 2002 2635 6924
intro 6925
mp 2277 6914 6926
intro 6927
dne 6928
intro 6929
intro 6930
intro 6931
gen 6932
gen 6933
gen 6934
gen 6935
gen 6936
mp 2010 6654 6937
intro 6938
* 1870 1
= 6940 161
imp 6941 89
all 6942
imp 6943 89
spec 6942 1 2635
* 1870 5
= 6946 1
* 127 70
* 142 163
= 6949 1428
refl 6948
law 6951
subst 6950 70 5 2635 6952
= 1 6949
= 6949 1
subst 6950 70 1379 6594 6952
subst 6955 5968 5933 6011 6956
subst 6954 6948 5933 6957 6952
* 1998 1
* 5935 5
= 6960 1
* 17 578
* 127 5984
= 6963 1
* 1379 127
* 5914 1
* 5 668
= 6966 6967
spec 85 17 5944
spec 6968 127 6969
* 70 127
* 163 142
= 6972 5976
refl 6971
law 6974
subst 6973 70 1379 6594 6975
= 1 6972
all 6000
spec 86 17 2635
spec 6978 1 6979
spec 5960 127 6980
subst 6977 6971 6962 6981 6975
subst 6964 6971 6965 6976 6982
subst 6964 6965 5933 6970 6983
* 17 668
* 127 1776
= 6986 668
refl 6985
law 6988
subst 6987 668 578 5993 6989
* 5935 1
* 127 1428
= 6991 6992
spec 6978 127 6979
spec 6993 1 6994
subst 6961 6985 6962 6990 6995
subst 6961 6962 5933 6984 6996
= 6946 64
refl 1235
law 6999
subst 6998 724 1998 5979 7000
subst 6947 6959 5933 6997 7001
subst 6947 5933 6948 6958 7002
subst 6947 6948 163 6953 7003
mp 1236 6945 7004
intro 7005
mp 6944 2635 7006
intro 7007
gen 7008
mp 1089 2635 7009
intro 7010
dne 7011
intro 7012
gen 7013
gen 7014
gen 7015
mp 1966 6939 7016
intro 7017
= 25 17
imp 7019 89
all 7020
imp 7021 89
= 128 127
imp 7023 89
all 7024
imp 7025 89
imp 743 1696
all 7027
imp 7028 89
imp 698 7029
imp 7030 89
imp 7031 89
imp 853 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7026 7037
= 25 142
imp 7039 89
all 7040
imp 7041 89
imp 7042 1956
all 7043
spec 1959 5 2635
spec 7044 5 7045
spec 7038 1 7046
spec 107 5 2635
mp 7022 7047 7048
gen 7049
gen 7050
mp 1962 7018 7051
intro 7052
= 25 276
imp 7054 89
all 7055
imp 7056 89
imp 7057 1956
all 7058
all 7059
imp 1959 7060
all 7061
= 25 0
imp 7063 89
all 7064
imp 7065 89
imp 7066 1956
all 7067
all 7068
ind 1959
imp 787 1635
all 7071
imp 7072 89
imp 92 7073
imp 7074 89
imp 7075 89
imp 698 7076
imp 7077 89
spec 1954 1 2635
= 70 17
imp 7080 89
all 7081
imp 7082 89
imp 787 787
imp 698 7084
all 7085
imp 7086 89
imp 7083 7087
imp 7088 89
imp 7089 89
imp 1090 7090
imp 7091 89
spec 1633 5 2635
mp 7066 7093 2635
subst 1622 5 0 7094 4044
spec 1643 1 2635
subst 7092 0 5 7095 7096
mp 7078 7079 7097
intro 7098
intro 7099
gen 7100
gen 7101
mp 7069 7070 7102
imp 1233 4047
= 1661 17
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 794 7109
imp 7110 89
imp 849 7111
imp 7112 89
imp 7104 7113
imp 7114 89
imp 7115 89
all 7116
spec 1694 1 2635
spec 1693 5 7118
imp 1947 89
all 7120
imp 7121 89
imp 1828 89
all 7123
= 25 255
imp 7125 89
all 7126
imp 7127 89
imp 7128 1956
= 25 392
imp 7130 89
all 7131
imp 7132 89
imp 7133 1956
all 7134
spec 7135 1 2635
spec 7129 17 7136
= 7 253
imp 7138 89
all 7139
imp 7140 89
spec 682 1 2635
spec 681 127 7142
= 128 253
imp 7144 89
all 7145
imp 7146 89
imp 915 201
imp 1927 7148
= 416 17
imp 7150 89
all 7151
imp 7152 89
= 416 5
imp 7154 89
all 7155
imp 7156 89
imp 123 7157
imp 7153 7158
all 7159
spec 140 208 2635
spec 7160 17 7161
spec 7149 276 7162
mp 7112 2635 2635
intro 7164
intro 7165
mp 7114 2635 7166
intro 7167
dne 7168
= 0 17
imp 7170 89
= 2 127
imp 7172 89
all 7173
imp 7174 89
spec 5658 17 5659
spec 112 17 2635
mp 7175 7176 7177
subst 206 0 17 2635 5664
mp 1233 2635 7179
intro 7180
mp 7171 7178 7181
mp 849 7169 7182
mp 794 2635 2635
intro 7184
intro 7185
mp 7110 7183 7186
intro 7187
dne 7188
mp 794 7163 7189
mp 7147 7190 2635
mp 7141 7143 7191
mp 739 7137 7192
imp 1978 1812
all 7194
imp 7195 89
imp 853 7196
imp 7197 89
imp 7198 89
imp 743 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
spec 7202 1 2635
= 17 127
imp 1509 7206
= 445 255
imp 7208 89
all 7209
imp 7210 89
+ 1283 127
= 7212 142
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 1869 7217
imp 7218 89
imp 7211 7219
imp 7220 89
imp 7207 7221
imp 7222 89
imp 1978 698
imp 853 7224
all 7225
imp 7226 89
imp 743 7227
imp 7228 89
imp 7229 89
imp 787 7230
imp 7231 89
imp 7232 7201
imp 7223 7233
= 5 142
imp 2095 7235
= 445 392
imp 7237 89
all 7238
imp 7239 89
+ 1554 17
= 7241 255
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 962 7246
imp 7247 89
imp 7240 7248
imp 7249 89
imp 7236 7250
imp 7251 89
imp 2369 698
imp 787 7253
all 7254
imp 7255 89
imp 1978 7256
imp 7257 89
imp 7258 89
imp 698 7259
imp 7260 89
imp 2369 7224
all 7262
imp 7263 89
imp 743 7264
imp 7265 89
imp 7266 89
imp 1978 7267
imp 7268 89
imp 7261 7269
imp 7252 7270
all 7271
imp 2794 1922
+ 2142 17
= 7274 127
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 530 7279
imp 7280 89
imp 5633 7281
imp 7282 89
imp 7273 7283
imp 7284 89
imp 2087 698
imp 787 7286
all 7287
imp 7288 89
imp 2369 7289
imp 7290 89
imp 7291 89
imp 698 7292
imp 7293 89
imp 2087 1705
all 7295
imp 7296 89
imp 787 7297
imp 7298 89
imp 7299 89
imp 2369 7300
imp 7301 89
imp 7294 7302
imp 7285 7303
all 7304
all 7305
spec 1952 127 2635
spec 7306 17 7307
spec 7272 5 7308
spec 7234 1 7309
mp 1939 7310 2635
mp 1828 7311 2635
mp 1947 7205 7312
intro 7313
mp 7204 2635 7314
intro 7315
gen 7316
mp 7124 7193 7317
intro 7318
dne 7319
mp 7122 2635 7320
intro 7321
gen 7322
mp 7117 7119 7323
intro 7324
dne 7325
mp 1956 2635 7326
intro 7327
subst 7092 0 5 6917 7096
mp 7078 7079 7329
intro 7330
mp 1956 2635 7331
intro 7332
mp 2277 7328 7333
intro 7334
dne 7335
intro 7336
gen 7337
gen 7338
intro 7339
gen 7340
mp 7062 7103 7341
mp 1960 7053 7342
intro 7343
imp 743 7224
all 7345
imp 7346 89
imp 743 7347
imp 7348 89
imp 7349 89
imp 853 7350
imp 7351 89
imp 7352 7201
imp 1978 1696
all 7354
imp 7355 89
imp 698 7356
imp 7357 89
imp 7358 89
imp 743 7359
imp 7360 89
imp 787 7224
all 7362
imp 7363 89
imp 743 7364
imp 7365 89
imp 7366 89
imp 698 7367
imp 7368 89
imp 7361 7369
all 7370
spec 1716 17 2635
spec 7371 127 7372
spec 7353 1 7373
+ 142 1283
= 1754 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
+ 142 6818
+ 255 1554
= 7383 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7232 7352
imp 7391 7392
* 479 5
+ 255 7394
+ 127 2142
= 7395 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 743 7253
all 7404
imp 7405 89
imp 1978 7406
imp 7407 89
imp 7408 89
imp 853 7409
imp 7410 89
imp 7411 7261
imp 7403 7412
all 7413
* 531 5
+ 142 7415
+ 127 2704
= 7416 7417
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 853 7286
all 7425
imp 7426 89
imp 2369 7427
imp 7428 89
imp 7429 89
imp 787 7430
imp 7431 89
imp 7432 7294
imp 7424 7433
all 7434
all 7435
spec 1833 127 2635
spec 7436 5 7437
spec 7414 17 7438
spec 7393 1 7439
imp 1509 1659
+ 1283 5
= 7442 142
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 1879 7447
imp 7448 89
imp 7211 7449
imp 7450 89
imp 7441 7451
imp 7452 89
+ 17 6818
= 7454 7384
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7453 7461
imp 1415 6402
= 1679 255
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
imp 249 7468
imp 7469 89
imp 655 7470
imp 7471 89
imp 7463 7472
imp 7473 89
+ 392 668
= 1732 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7474 7482
all 7483
spec 1920 17 2635
spec 7484 127 7485
spec 7462 5 7486
mp 1939 7487 2635
mp 7382 7440 7488
mp 1828 7489 2635
mp 1820 7374 7490
intro 7491
intro 7492
gen 7493
gen 7494
gen 7495
gen 7496
mp 1953 7344 7497
intro 7498
imp 1233 206
+ 163 1
= 7501 142
imp 7502 89
imp 1838 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 849 7508
imp 7509 89
imp 7500 7510
imp 7511 89
imp 7512 89
all 7513
= 1645 255
imp 7515 89
imp 794 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 655 7521
imp 7522 89
imp 1856 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
spec 1864 17 2635
spec 7528 5 7529
+ 255 1428
= 1777 7531
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
spec 7536 1 2635
+ 5 70
* 17 0
+ 127 7541
= 7540 7542
spec 1912 0 2635
= 1732 1
+ 163 17
= 7546 1
* 127 0
+ 142 7548
= 1 7549
= 7549 1
+ 127 0
add0 127
law 7553
= 7549 143
mul0 17
law 7556
refl 7542
law 7558
subst 7555 7541 0 7557 7559
subst 7551 7552 127 7554 7560
subst 7550 7542 127 7561 7559
= 5 127
imp 1233 7563
+ 668 17
= 7565 142
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 1018 7570
imp 7571 89
imp 849 7572
imp 7573 89
imp 7564 7574
imp 7575 89
imp 1350 1415
= 162 255
imp 7578 89
imp 1879 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 735 7584
imp 7585 89
imp 7577 7586
imp 7587 89
imp 1350 6402
+ 1428 5
= 7590 255
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
imp 1838 7595
imp 7596 89
imp 735 7597
imp 7598 89
imp 7589 7599
imp 7600 89
imp 7601 7502
imp 7588 7602
= 7 392
imp 7604 89
all 7605
imp 7606 89
+ 6809 1
= 7608 392
imp 7609 89
imp 7607 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7211 7615
imp 7616 89
imp 1572 7617
imp 7618 89
= 1 255
imp 1509 7620
= 7442 392
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 1879 7626
imp 7627 89
imp 7211 7628
imp 7629 89
imp 7621 7630
imp 7631 89
imp 7632 1881
imp 7619 7633
all 7634
= 1839 479
imp 7636 89
imp 1838 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 849 7642
imp 7643 89
imp 1417 7644
imp 7645 89
imp 1233 2370
= 1661 479
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 794 7652
imp 7653 89
imp 849 7654
imp 7655 89
imp 7647 7656
imp 7657 89
= 1645 392
imp 7658 7659
imp 7646 7660
all 7661
all 7662
spec 1908 127 2635
spec 7663 17 7664
spec 7635 1 7665
spec 7603 5 7666
mp 7512 7667 2635
mp 7576 7668 2635
subst 7547 127 7542 7562 7669
+ 1379 5
= 1 7546
= 7546 42
refl 1679
law 7674
subst 7673 70 1379 6594 7675
subst 7672 1679 7671 7676 7675
+ 5 1379
= 25 42
spec 15 5 2635
spec 7679 1379 7680
= 1732 25
refl 7540
law 7683
subst 7682 70 1379 6594 7684
subst 7545 7678 7671 7681 7685
subst 7545 7671 1679 7677 7686
subst 7545 1679 7542 7670 7687
mp 7543 7544 7688
intro 7689
mp 1914 7539 7690
intro 7691
mp 7538 2635 7692
intro 7693
gen 7694
mp 7514 7530 7695
intro 7696
dne 7697
intro 7698
gen 7699
gen 7700
gen 7701
mp 1921 7499 7702
intro 7703
+ 1870 1
= 7705 255
imp 7706 89
imp 1879 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 735 7712
imp 7713 89
imp 1351 7714
imp 7715 89
imp 7601 1843
imp 7716 7717
imp 735 7718
imp 7632 1884
imp 7619 7720
imp 7211 7721
all 7722
imp 7659 89
imp 794 7724
imp 7725 89
imp 7658 7726
imp 7646 7727
imp 849 7728
all 7729
all 7730
spec 1902 127 2635
spec 7731 17 7732
spec 7723 5 7733
spec 7719 1 7734
mp 849 7735 7182
mp 1850 7736 2635
mp 1672 7737 2635
mp 1646 2635 2635
intro 7739
intro 7740
mp 1648 7738 7741
intro 7742
dne 7743
mp 1646 2635 7744
intro 7745
= 814 1
mp 1660 2635 2635
intro 7748
intro 7749
mp 1671 2635 7750
intro 7751
dne 7752
mp 1233 7753 2635
spec 3 1 2635
= 814 13
= 724 1
* 0 5
spec 49 5 2635
= 724 1379
subst 7760 17 0 2635 6482
subst 7757 7758 0 7759 7761
refl 1645
law 7763
subst 7756 69 0 7762 7764
subst 7747 2 1 7755 7765
subst 7747 1 127 7754 7766
mp 1646 2635 7767
intro 7768
mp 1234 7746 7769
intro 7770
dne 7771
intro 7772
intro 7773
gen 7774
gen 7775
gen 7776
gen 7777
mp 1909 7704 7778
intro 7779
mp 1847 2635 2635
intro 7781
intro 7782
mp 1849 2635 7783
intro 7784
dne 7785
mp 849 7786 2635
= 814 142
imp 7788 89
imp 1927 7789
imp 7790 89
= 1928 255
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
imp 1927 7796
imp 7797 89
imp 1869 7793
imp 7799 89
+ 2199 1
= 7801 392
imp 7802 89
imp 7607 7803
imp 7804 89
imp 1922 89
imp 4033 7806
+ 1870 5
= 7808 255
imp 7809 89
imp 867 7810
imp 7811 89
= 416 392
imp 7813 89
all 7814
imp 7815 89
+ 2199 17
= 7817 392
imp 7818 89
imp 7816 7819
imp 7820 89
+ 1744 1
= 7822 392
imp 7823 89
imp 7607 7824
imp 7825 89
= 142 5
imp 7827 1886
imp 7828 89
imp 7826 7829
imp 7821 7830
= 254 479
imp 7832 89
all 7833
imp 7834 89
+ 2240 127
= 7836 479
imp 7837 89
imp 7835 7838
imp 7839 89
= 7 479
imp 7841 89
all 7842
imp 7843 89
+ 6818 1
= 7845 479
imp 7846 89
imp 7844 7847
imp 7848 89
= 255 5
imp 4033 89
imp 7850 7851
imp 7852 89
imp 7849 7853
imp 7840 7854
all 7855
= 416 531
imp 7857 89
all 7858
imp 7859 89
+ 4077 17
= 7861 531
imp 7862 89
imp 7860 7863
imp 7864 89
= 7 531
imp 7866 89
all 7867
imp 7868 89
+ 7394 1
= 7870 531
imp 7871 89
imp 7869 7872
imp 7873 89
= 392 5
imp 7875 1886
imp 7876 89
imp 7874 7877
imp 7865 7878
all 7879
all 7880
= 416 1001
imp 7882 89
all 7883
imp 7884 89
* 531 127
+ 7886 17
= 7887 1001
imp 7888 89
imp 7885 7889
imp 7890 89
= 7 1001
imp 7892 89
all 7893
imp 7894 89
+ 7415 1
= 7896 1001
imp 7897 89
imp 7895 7898
imp 7899 89
imp 7900 1888
imp 7891 7901
all 7902
all 7903
all 7904
= 1871 1249
imp 7906 89
imp 1869 7907
imp 7908 89
= 1880 1249
imp 7910 89
imp 1879 7911
imp 7912 89
imp 7913 1888
imp 7909 7914
all 7915
all 7916
all 7917
all 7918
spec 1895 255 2635
spec 7919 142 7920
spec 7905 127 7921
spec 7881 5 7922
spec 7856 1 7923
spec 7831 17 7924
mp 7812 7925 2635
mp 7800 7926 2635
mp 1922 2635 2635
intro 7928
intro 7929
mp 7807 7927 7930
intro 7931
dne 7932
subst 7805 5 17 7933 2635
intro 7934
mp 1869 2635 2635
mp 7792 7936 2635
intro 7937
mp 7800 7935 7938
mp 1875 2635 7939
intro 7940
gen 7941
mp 7794 2635 7942
intro 7943
dne 7944
intro 7945
mp 7795 2635 2635
intro 7947
intro 7948
mp 7797 2635 7949
intro 7950
dne 7951
mp 7795 7946 7952
intro 7953
mp 1927 2635 2635
intro 7955
intro 7956
mp 7797 2635 7957
intro 7958
dne 7959
mp 1927 7954 7960
intro 7961
imp 1350 7235
imp 735 7798
imp 7964 89
imp 7963 7965
mp 7964 2635 2635
intro 7967
intro 7968
mp 7966 2635 7969
intro 7970
dne 7971
mp 735 7972 2635
mp 7798 7962 7973
intro 7974
mp 1840 2635 2635
intro 7976
intro 7977
mp 1842 2635 7978
intro 7979
dne 7980
mp 1840 7975 7981
intro 7982
mp 1838 2635 2635
intro 7984
intro 7985
mp 1842 2635 7986
intro 7987
dne 7988
mp 1838 7983 7989
intro 7990
mp 1843 7991 2635
mp 7791 2635 7992
intro 7993
gen 7994
mp 1845 7787 7995
intro 7996
dne 7997
intro 7998
intro 7999
intro 8000
gen 8001
gen 8002
gen 8003
gen 8004
mp 1903 7780 8005
intro 8006
= 255 208
imp 8008 89
all 8009
spec 713 142 2635
= 445 276
imp 8012 89
all 8013
imp 8014 89
= 445 253
imp 8016 89
all 8017
imp 8018 89
= 254 5
imp 8020 89
all 8021
imp 8022 89
imp 8023 659
imp 8019 8024
imp 123 659
imp 655 8026
all 8027
spec 140 51 2635
spec 8028 183 8029
spec 8025 142 8030
imp 112 449
spec 190 0 2635
spec 8032 17 8033
mp 7175 8034 7177
mp 8015 8031 8035
intro 7936
intro 8037
mp 1874 2635 8038
intro 8039
dne 8040
mp 1869 8036 8041
mp 7211 8011 8042
= 142 17
imp 1610 89
imp 8044 8045
imp 8046 89
= 254 6
imp 8048 89
all 8049
imp 8050 89
* 208 142
+ 8052 127
= 8053 392
imp 8054 89
imp 8051 8055
imp 8056 89
* 208 17
+ 8058 5
= 8059 392
imp 8060 89
imp 188 8061
imp 8062 89
= 128 255
imp 8064 89
all 8065
imp 8066 89
= 1344 127
imp 8068 89
all 8069
imp 8070 89
= 1503 5
imp 8072 89
all 8073
imp 8074 89
= 8 392
imp 8076 89
all 8077
imp 8078 89
imp 8079 2506
imp 8075 8080
spec 229 142 2635
spec 8081 17 8082
= 416 183
imp 8084 89
all 8085
imp 8086 89
* 6 127
+ 8088 17
= 8089 479
+ 58 142
= 8091 479
imp 8092 739
imp 8090 8093
imp 8087 8094
= 254 276
imp 8096 89
all 8097
imp 8098 89
* 183 5
+ 8100 127
= 8101 531
* 183 1
+ 8103 255
= 8104 531
imp 8105 219
imp 8102 8106
imp 8099 8107
all 8108
= 3894 253
imp 8110 89
all 8111
imp 8112 89
+ 2643 142
= 8114 1001
= 282 1001
imp 8116 219
imp 8115 8117
imp 8113 8118
all 8119
all 8120
= 262 1249
= 265 1249
imp 8123 219
imp 8122 8124
imp 260 8125
all 8126
all 8127
all 8128
= 262 1511
= 265 1511
imp 8131 219
imp 8130 8132
imp 260 8133
all 8134
all 8135
all 8136
all 8137
spec 274 392 2635
spec 8138 1 8139
spec 8129 5 8140
spec 8121 127 8141
spec 8109 17 8142
spec 8095 142 8143
mp 188 8144 2635
mp 8060 8145 2635
mp 8054 8146 2635
mp 8071 8083 8147
= 3894 183
imp 8149 89
all 8150
imp 8151 89
* 6 255
+ 8153 142
= 8154 479
+ 58 17
= 8156 479
imp 8157 8079
imp 8155 8158
imp 8152 8159
+ 474 1
= 8161 276
imp 8162 89
all 8163
imp 8164 89
+ 8100 255
= 8166 531
+ 8103 127
= 8168 531
imp 8169 219
imp 8167 8170
imp 8165 8171
all 8172
= 2418 253
imp 8174 89
all 8175
imp 8176 89
+ 2643 392
= 8178 1001
imp 8179 8117
imp 8177 8180
all 8181
all 8182
spec 8129 127 8140
spec 8183 5 8184
spec 8173 142 8185
spec 8160 17 8186
mp 8051 8187 2635
mp 8054 8188 2635
mp 8060 8189 2635
mp 8067 8148 8190
mp 8044 2635 8191
+ 8052 5
= 8053 8193
+ 1 142
= 8195 42
imp 8196 8044
+ 1 255
= 8198 13
imp 8199 7850
all 8200
spec 46 127 2635
spec 8201 5 8202
spec 8197 8052 8203
= 8154 1
= 479 1
= 8089 8156
refl 142
law 8208
subst 7620 142 17 8191 8209
refl 8059
law 8211
subst 8207 17 142 8210 8212
= 1 8089
subst 8214 8059 392 2635 8212
subst 8206 8059 8193 8213 8215
subst 8205 392 8193 8216 2635
mp 8194 8204 8217
mp 1610 8192 8218
intro 8219
intro 8220
mp 8060 2635 2635
intro 8222
intro 8223
mp 8062 2635 8224
intro 8225
dne 8226
mp 8060 8221 8227
intro 8228
mp 188 2635 2635
intro 8230
intro 8231
mp 8062 2635 8232
intro 8233
dne 8234
mp 188 8229 8235
intro 8236
+ 578 17
= 8238 479
imp 8239 89
imp 7157 8240
imp 8241 89
subst 8242 255 208 2635 2635
mp 8063 8237 8243
intro 8244
mp 8054 2635 2635
intro 8246
intro 8247
mp 8056 2635 8248
intro 8249
dne 8250
mp 8054 8245 8251
intro 8252
mp 8051 2635 2635
intro 8254
intro 8255
mp 8056 2635 8256
intro 8257
dne 8258
mp 8051 8253 8259
intro 8260
= 3894 5
imp 8262 89
all 8263
imp 8264 89
* 1 255
+ 8266 142
= 8267 479
imp 8268 89
imp 8265 8269
imp 8270 89
subst 8271 255 208 2635 2635
mp 8057 8261 8272
mp 8047 2635 8273
intro 8274
gen 8275
mp 8010 8043 8276
intro 8277
dne 8278
intro 8279
intro 8280
gen 8281
gen 8282
gen 8283
gen 8284
gen 8285
gen 8286
mp 1896 8007 8287
intro 8288
= 1645 142
imp 8290 89
imp 794 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 659 8299
spec 1657 5 2635
spec 8300 1 8301
spec 5658 1 5659
spec 112 1 2635
mp 112 8303 8304
subst 206 0 1 2635 5664
mp 206 2635 8306
intro 8307
mp 5626 8305 8308
mp 659 8302 8309
imp 7514 89
imp 1350 206
imp 1884 89
all 8313
imp 8314 89
imp 735 8315
imp 8316 89
imp 8312 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
spec 8320 5 2635
imp 1843 7716
imp 1884 7619
all 8325
imp 7726 7646
all 8327
all 8328
spec 1854 127 2635
spec 8329 17 8330
spec 8326 5 8331
spec 8324 1 8332
mp 1649 8333 2635
mp 1850 8323 8334
intro 8335
mp 8322 2635 8336
intro 8337
gen 8338
mp 1651 2635 8339
intro 8340
dne 8341
mp 8311 2635 8342
intro 8343
gen 8344
mp 1654 8310 8345
intro 8346
dne 8347
mp 1863 2635 8348
intro 8349
imp 206 1468
* 5 0
+ 8352 1
= 8353 17
imp 8354 89
imp 249 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 659 8360
imp 8361 89
imp 8351 8362
imp 8363 89
spec 1861 0 2635
intro 5664
mp 8351 2635 8366
spec 5627 1 5628
mp 659 8368 2635
subst 4047 1 0 2635 4056
mp 5625 8369 8370
intro 8371
dne 8372
intro 8373
mp 8361 8367 8374
intro 8375
mp 8364 8365 8376
intro 8377
mp 1863 2635 8378
intro 8379
mp 207 8350 8380
intro 8381
dne 8382
gen 8383
gen 8384
mp 1865 8289 8385
intro 8386
spec 5627 17 5628
= 445 183
imp 8389 89
all 8390
imp 8391 89
imp 201 659
imp 8392 8393
spec 8028 208 8029
spec 8394 17 8395
spec 8032 1 8033
mp 112 8397 8304
mp 449 8396 8398
mp 1648 2635 7186
intro 8400
dne 8401
mp 794 8399 8402
mp 849 8388 8403
refl 17
law 8405
subst 1659 17 0 2635 8406
mp 7170 8404 8407
intro 8408
dne 8409
intro 8410
mp 1417 2635 8411
spec 1844 1 2635
mp 1649 8413 2635
intro 8414
intro 8415
mp 1847 8412 8416
intro 8417
intro 8418
gen 8419
gen 8420
gen 8421
gen 8422
mp 1855 8387 8423
intro 8424
+ 127 69
+ 0 70
= 8426 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
spec 1742 1 2635
spec 1741 5 8435
+ 142 69
= 8437 8427
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
+ 142 70
= 8426 8445
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
+ 142 163
+ 255 668
= 8453 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
+ 255 163
+ 17 668
= 8462 8463
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
= 8453 8463
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8470 8477
imp 8461 8478
+ 255 1776
= 8480 1787
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
= 8480 1778
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 1785 8494
imp 8487 8495
all 8496
spec 1774 1 2635
spec 1773 5 8498
spec 8497 17 8499
spec 8479 0 8500
+ 127 70
= 8437 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
= 1732 8454
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8470 8516
spec 1797 1 2635
spec 1796 17 8518
spec 8517 5 8519
= 70 255
imp 8521 89
all 8522
imp 8523 89
+ 255 6818
+ 17 1554
= 8525 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 8533 8470
imp 8524 8534
= 668 392
imp 8536 89
all 8537
imp 8538 89
+ 127 7394
+ 17 2142
= 8540 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 1785
imp 8539 8549
all 8550
spec 1807 1 2635
spec 1806 127 8552
spec 8551 17 8553
spec 8535 5 8554
mp 1817 2635 2635
intro 8556
intro 8557
mp 1819 2635 8558
intro 8559
dne 8560
mp 853 2635 2635
intro 8562
intro 8563
mp 1816 8561 8564
intro 8565
dne 8566
mp 853 8555 8567
mp 1753 8568 2635
mp 8509 8520 8569
mp 8452 8501 8570
spec 1810 1 2635
spec 1809 17 8572
mp 787 2635 2635
intro 8574
intro 8575
mp 1819 2635 8576
intro 8577
dne 8578
mp 787 8573 8579
mp 8444 8571 8580
mp 8434 8436 8581
mp 698 2635 8582
mp 853 2635 8567
imp 1978 787
imp 743 8585
all 8586
imp 8587 89
imp 8524 8588
imp 8589 89
imp 8590 89
imp 6608 8591
mp 8590 2635 2635
intro 8593
intro 8594
mp 8592 2635 8595
intro 8596
dne 8597
mp 8587 2635 2635
intro 8599
intro 8600
mp 8589 8598 8601
intro 8602
dne 8603
spec 8586 1 8604
+ 255 69
= 8606 8427
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
spec 1741 127 8435
= 8606 8445
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
+ 392 163
= 8622 8454
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
= 8622 8463
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8470 8636
imp 8629 8637
+ 479 1776
= 8639 1787
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
= 8639 1778
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 1785 8653
imp 8646 8654
all 8655
spec 1773 127 8498
spec 8656 17 8657
spec 8638 0 8658
+ 255 70
= 8437 8660
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
spec 8517 127 8519
= 70 392
imp 8669 89
all 8670
imp 8671 89
= 7395 8541
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 8470
imp 8672 8680
= 668 479
imp 8682 89
all 8683
imp 8684 89
+ 127 7415
+ 17 2704
= 8686 8687
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 1785
imp 8685 8695
all 8696
spec 1806 142 8552
spec 8697 17 8698
spec 8681 127 8699
mp 743 8700 2635
+ 142 1554
= 8525 8702
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
+ 392 7394
= 8710 8541
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
+ 17 7394
+ 392 2142
= 8718 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8717 8726
+ 17 7415
= 8728 7417
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8694 8735
all 8736
spec 1797 142 2635
spec 8737 127 8738
spec 8727 17 8739
mp 8709 8740 2635
mp 7391 8701 8741
mp 8667 8668 8742
mp 8621 8659 8743
mp 787 8573 2635
mp 8444 8744 8745
mp 8613 8614 8746
mp 853 8605 8747
mp 743 8748 2635
intro 8749
intro 8750
gen 8751
mp 1822 8584 8752
intro 8753
mp 1825 8583 8754
intro 8755
intro 8756
intro 8757
gen 8758
gen 8759
gen 8760
gen 8761
mp 1834 8425 8762
intro 8763
+ 0 1428
= 1777 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
+ 17 7548
= 8773 1733
imp 8774 89
all 8775
imp 8776 89
spec 8770 0 2635
+ 5 7541
= 8779 8427
spec 8775 1 2635
= 8773 1
= 163 1
+ 0 163
= 1 8784
= 8784 1
+ 0 1379
spec 3 1379 2635
= 8784 2
refl 8427
law 8790
subst 8789 70 1379 6594 8791
subst 8786 8787 1379 8788 8792
subst 8785 8427 1379 8793 8791
subst 8783 1379 8427 8794 6594
subst 6593 70 5 2635 6596
subst 1885 70 8427 8795 8796
+ 5 0
add0 5
law 8799
= 8773 25
refl 8779
law 8802
subst 8801 7541 0 7557 8803
subst 8782 8798 5 8800 8804
subst 8782 5 8427 8797 8805
mp 8780 8781 8806
intro 8807
mp 8777 8778 8808
intro 8809
mp 8772 2635 8810
intro 8811
gen 8812
mp 1089 2635 8813
intro 8814
dne 8815
intro 8816
gen 8817
gen 8818
mp 1811 8764 8819
intro 8820
+ 127 1554
= 7383 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
+ 142 2142
= 7395 8830
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
+ 392 7415
+ 255 2704
= 8838 8839
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
* 479 724
+ 255 8847
= 8848 8830
imp 8849 89
all 8850
imp 8851 89
spec 8844 69 2635
* 392 69
+ 142 8854
* 392 70
+ 127 8856
= 8855 8857
spec 8850 70 2635
= 8848 1
* 6816 5
+ 142 8861
* 3857 17
+ 255 8863
= 8864 1
+ 255 6816
= 8866 1
= 7383 1
+ 127 6817
* 3857 5
+ 142 8870
= 8871 1
* 17 392
* 1 8873
+ 8874 127
* 479 163
+ 142 8876
= 1 8877
= 8877 1
+ 127 8874
= 143 8195
spec 15 127 2635
spec 8881 8874 8882
= 8877 143
= 8876 1
* 392 1379
* 479 5914
= 8887 1
* 1 6816
* 5 3857
= 8890 59
* 1 479
= 2142 8892
spec 66 392 2635
spec 8893 17 8894
refl 8889
law 8896
subst 8891 6816 8873 8895 8897
* 1 392
* 8899 17
* 480 1
* 5 2142
= 8901 8902
spec 85 392 5944
spec 8903 17 8904
* 1554 17
* 7394 127
= 8907 578
spec 8893 1 8894
refl 8906
law 8910
subst 8908 1554 8899 8909 8911
= 1 8907
* 7394 1
* 479 59
= 8914 8915
* 7415 1
* 531 59
= 8917 8918
all 8919
spec 86 392 2635
spec 8920 1 8921
spec 8916 17 8922
subst 8913 8906 8886 8923 8911
subst 8888 8906 8900 8912 8924
subst 8888 8900 8889 8905 8925
subst 8888 8889 8874 8898 8926
= 8876 2142
refl 8856
law 8929
subst 8928 70 1379 6594 8930
subst 8885 8886 8874 8927 8931
refl 8857
law 8933
subst 8884 8856 8874 8932 8934
subst 8879 8880 8875 8883 8935
subst 8878 8857 8875 8936 8934
= 8871 143
= 8870 1
* 8873 1
* 127 479
* 8941 5
= 8942 1
* 17 8899
* 127 480
= 8945 1
* 1379 392
spec 6968 392 6969
* 70 392
* 163 479
= 8950 8892
refl 8949
law 8952
subst 8951 70 1379 6594 8953
= 1 8950
spec 5960 392 6980
subst 8955 8949 8944 8956 8953
subst 8946 8949 8947 8954 8957
subst 8946 8947 8874 8948 8958
* 17 1554
* 127 7394
= 8961 668
refl 8960
law 8963
subst 8962 1554 8899 8909 8964
* 8941 1
* 127 2142
= 8966 8967
spec 6978 392 6979
spec 8968 1 8969
subst 8943 8960 8944 8965 8970
subst 8943 8944 8874 8959 8971
= 8870 64
refl 6817
law 8974
subst 8973 6816 8873 8895 8975
subst 8939 8940 8874 8972 8976
refl 8869
law 8978
subst 8938 6817 8874 8977 8979
subst 8872 8880 8875 8883 8980
subst 8872 8875 8857 8937 8981
+ 142 64
= 7383 8983
= 1 3857
refl 6816
law 8986
subst 8985 6816 255 2635 8987
refl 1746
law 8989
subst 8984 255 6816 8988 8990
subst 8868 8869 8857 8982 8991
subst 8867 1746 8857 8992 2635
+ 255 1379
= 8864 8994
refl 8862
law 8996
subst 8995 6816 255 2635 8997
subst 8865 1745 8857 8993 8998
* 5 8873
+ 9000 142
= 1 8864
+ 142 9000
= 1344 8198
spec 15 142 2635
spec 9004 9000 9005
= 8864 1344
= 8863 1
* 8873 5
* 8941 17
= 9010 1
* 17 393
* 17 479
* 127 9013
= 9014 1
* 5940 392
= 6959 6985
spec 5961 17 5962
spec 9017 392 9018
* 69 392
* 724 479
= 9021 8892
refl 9020
law 9023
subst 9022 69 5940 6475 9024
= 1 9021
= 1235 6948
spec 6978 5 6979
spec 9027 392 9028
subst 9026 9020 9012 9029 9024
subst 9015 9020 9016 9025 9030
subst 9015 9016 9000 9019 9031
* 17 6818
* 479 17
* 127 9034
= 9035 668
spec 8893 5 8894
refl 9033
law 9038
subst 9036 6818 393 9037 9039
spec 8968 5 8969
subst 9011 9033 9012 9040 9041
subst 9011 9012 9000 9032 9042
= 8863 1379
refl 8861
law 9045
subst 9044 6816 8873 8895 9046
subst 9008 9009 9000 9043 9047
subst 9007 8861 9000 9048 8997
subst 8865 9003 9001 9006 9049
subst 9002 8862 9001 9050 8997
= 8848 1344
= 8847 1
* 392 5940
* 479 1998
= 9055 1
* 5 6816
* 17 3857
= 9058 70
refl 9057
law 9060
subst 9059 6816 8873 8895 9061
* 393 17
* 9013 1
* 17 2142
= 9064 9065
spec 5961 392 5962
spec 9066 17 9067
* 6818 17
* 9034 127
= 9070 578
refl 9069
law 9072
subst 9071 6818 393 9037 9073
= 1 9070
* 9034 1
* 479 70
= 9076 9077
spec 8920 5 8921
spec 9078 17 9079
subst 9075 9069 9054 9080 9073
subst 9056 9069 9063 9074 9081
subst 9056 9063 9057 9068 9082
subst 9056 9057 9000 9062 9083
= 8847 2142
refl 8854
law 9086
subst 9085 69 5940 6475 9087
subst 9053 9054 9000 9084 9088
refl 8855
law 9090
subst 9052 8854 9000 9089 9091
subst 8860 9003 9001 9006 9092
subst 8860 9001 8862 9051 9093
subst 8860 8862 8857 8999 9094
mp 8858 8859 9095
intro 9096
mp 8852 8853 9097
intro 9098
mp 8846 2635 9099
intro 9100
gen 9101
mp 1749 2635 9102
intro 9103
dne 9104
mp 8837 2635 9105
intro 9106
gen 9107
mp 1752 2635 9108
intro 9109
dne 9110
mp 8829 2635 9111
intro 9112
gen 9113
mp 1801 2635 9114
intro 9115
dne 9116
intro 9117
intro 9118
gen 9119
gen 9120
gen 9121
gen 9122
mp 1808 8821 9123
intro 9124
spec 7389 1 2635
= 1778 1777
spec 7377 5 2635
+ 142 6809
= 1 9129
refl 1777
law 9131
subst 9130 1777 1778 2635 9132
mp 9127 9128 9133
intro 9134
mp 7379 9126 9135
intro 9136
mp 7391 2635 9137
intro 9138
gen 9139
mp 1781 2635 9140
intro 9141
dne 9142
mp 7382 2635 9143
intro 9144
gen 9145
mp 1784 2635 9146
intro 9147
dne 9148
intro 9149
gen 9150
gen 9151
gen 9152
mp 1798 9125 9153
intro 9154
= 8525 8822
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
= 8710 8830
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
+ 479 7415
= 9170 8839
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
+ 531 5642
+ 392 2930
= 9178 9179
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
* 531 148
+ 479 9187
= 9188 8839
imp 9189 89
all 9190
imp 9191 89
spec 9184 150 2635
* 479 150
+ 392 9194
* 479 25
+ 142 9196
= 9195 9197
spec 9190 25 2635
= 9188 1
+ 392 3857
+ 9201 7394
* 531 142
+ 479 9203
* 531 17
+ 9204 9205
= 9206 1
+ 255 9034
+ 9208 7394
+ 392 7886
+ 9210 9205
= 9211 1
+ 7395 9034
+ 392 9205
+ 9214 7886
= 9215 1
+ 8830 9034
+ 255 7415
+ 9218 7886
= 9219 1
+ 9013 142
+ 8892 9221
* 531 150
+ 255 9223
= 1 9224
= 9224 1
+ 8892 9013
+ 142 9227
* 127 531
+ 532 9229
+ 255 9230
= 9231 1
+ 142 9013
+ 8892 9233
+ 255 9229
+ 532 9235
+ 532 1
= 9236 9237
spec 9004 9013 9005
refl 9234
law 9240
subst 9238 9233 9221 9239 9241
+ 255 9237
+ 532 1344
= 9243 9244
+ 392 8
+ 5 1503
= 9246 9247
all 9248
spec 34 142 2635
spec 9249 8892 9250
spec 9245 9013 9251
subst 9232 9234 9222 9242 9252
= 9224 1344
= 9223 1
* 479 42
+ 5 127
* 531 9257
= 9258 1
+ 2142 9034
+ 7415 7886
= 9261 1
+ 8892 9034
+ 532 7886
= 9264 9237
* 1 531
= 2704 9266
spec 66 479 2635
spec 9267 17 9268
refl 9263
law 9270
subst 9265 9034 9013 9269 9271
+ 1 7886
= 9261 9273
spec 9267 1 9268
refl 9260
law 9276
subst 9274 2142 8892 9275 9277
subst 9262 9263 9227 9272 9278
* 531 8
+ 7415 2704
= 9280 9281
* 1001 8
+ 5642 2930
= 9283 9284
all 9285
spec 74 479 2635
spec 9286 1 9287
spec 9282 17 9288
subst 9259 9260 9227 9279 9289
= 9223 2704
+ 1 127
= 128 9292
spec 15 17 2635
spec 9293 1 9294
refl 9196
law 9296
subst 9291 25 42 9295 9297
subst 9255 9256 9227 9290 9298
refl 9197
law 9300
subst 9254 9196 9227 9299 9301
subst 9226 9228 9222 9253 9302
subst 9225 9197 9222 9303 9301
+ 8892 142
+ 9305 9013
+ 532 255
+ 9307 9229
= 9308 1
+ 9307 1
= 9310 9244
* 17 1001
+ 9312 5
+ 9313 1
+ 9312 8
= 9314 9315
all 9316
spec 23 8892 2635
spec 9317 142 9318
spec 9311 9013 9319
subst 9309 9234 9222 9242 9320
+ 9305 9034
+ 9307 7886
= 9323 9310
refl 9322
law 9325
subst 9324 9034 9013 9269 9326
= 9219 9273
= 9218 1
+ 142 8892
spec 9004 8892 9005
= 9218 1344
refl 8830
law 9333
subst 9332 2142 8892 9275 9334
subst 9329 9330 9305 9331 9335
refl 9217
law 9337
subst 9328 8830 9305 9336 9338
subst 9220 9322 9306 9327 9339
subst 9220 9306 9222 9321 9340
subst 9220 9222 9197 9304 9341
= 9215 9273
refl 9213
law 9344
subst 9343 7395 8830 2635 9345
subst 9216 9217 9197 9342 9346
+ 9013 255
+ 480 9348
= 1 9215
+ 480 255
+ 9351 9013
* 17 531
+ 9353 392
+ 9354 9229
= 9355 1
+ 255 9013
+ 480 9357
+ 392 9229
+ 9353 9359
+ 9353 1
= 9360 9361
+ 1 392
= 1503 9363
spec 15 255 2635
spec 9364 9013 9365
refl 9358
law 9367
subst 9362 9357 9348 9366 9368
+ 9354 1
+ 9353 1503
= 9370 9371
* 127 1001
+ 9373 5
+ 9374 1
+ 9373 8
= 9375 9376
all 9377
spec 23 480 2635
spec 9378 255 9379
spec 9372 9013 9380
subst 9356 9358 9349 9369 9381
+ 9351 9034
+ 9354 7886
= 9384 9370
refl 9383
law 9386
subst 9385 9034 9013 9269 9387
= 9214 1
+ 255 480
spec 9364 480 9365
= 9214 1503
spec 9267 5 9268
refl 7395
law 9394
subst 9392 7394 480 9393 9395
subst 9389 9390 9351 9391 9396
subst 9343 7395 9351 9397 9345
subst 9216 9383 9352 9388 9398
subst 9216 9352 9349 9382 9399
subst 9350 9213 9349 9400 9345
+ 9348 480
+ 9229 392
+ 9403 9353
= 9404 1
+ 9013 9351
+ 9229 9361
+ 9229 1
+ 9353 9408
= 9407 9409
* 142 1001
+ 9411 8
+ 9411 1
+ 5 9413
= 9412 9414
all 9415
spec 34 9013 2635
spec 9416 480 9417
spec 9410 255 9418
+ 9013 9390
+ 392 9353
+ 9229 9421
= 9422 9408
refl 9420
law 9424
subst 9423 9390 9351 9391 9425
+ 9403 1
+ 9229 1503
= 9427 9428
+ 9411 5
+ 9430 1
= 9431 9412
all 9432
spec 23 9013 2635
spec 9433 255 9434
spec 9429 480 9435
subst 9405 9420 9406 9426 9436
subst 9405 9406 9349 9419 9437
+ 9348 7394
+ 9403 9205
= 9440 9427
refl 9439
law 9442
subst 9441 7394 480 9393 9443
+ 1 9205
= 9211 9445
= 9210 1
= 9210 1503
refl 9208
law 9449
subst 9448 9034 9013 9269 9450
subst 9447 9357 9348 9366 9451
refl 9209
law 9453
subst 9446 9208 9348 9452 9454
subst 9212 9439 9402 9444 9455
subst 9212 9402 9349 9438 9456
subst 9212 9349 9213 9401 9457
subst 9212 9213 9197 9347 9458
= 9206 9445
refl 9202
law 9461
subst 9460 9201 9208 2635 9462
subst 9207 9209 9197 9459 9463
+ 8941 392
+ 480 9465
= 1 9206
+ 9465 480
* 142 531
+ 9469 479
+ 9470 9353
= 9471 1
+ 480 392
+ 8941 9473
+ 9469 9361
+ 9469 1
+ 9353 9476
= 9475 9477
* 255 1001
+ 9479 8
+ 9479 1
+ 5 9481
= 9480 9482
all 9483
spec 34 8941 2635
spec 9484 480 9485
spec 9478 392 9486
+ 392 480
+ 8941 9488
+ 479 9353
+ 9469 9490
= 9491 9476
+ 1 479
= 2097 9493
spec 15 392 2635
spec 9494 480 9495
refl 9489
law 9497
subst 9492 9488 9473 9496 9498
+ 9470 1
+ 9469 2097
= 9500 9501
+ 9479 5
+ 9503 1
= 9504 9480
all 9505
spec 23 8941 2635
spec 9506 392 9507
spec 9502 480 9508
subst 9472 9489 9474 9499 9509
subst 9472 9474 9466 9487 9510
+ 9465 7394
+ 9470 9205
= 9513 9500
refl 9512
law 9515
subst 9514 7394 480 9393 9516
= 9204 1
+ 392 8941
spec 9494 8941 9495
= 9204 2097
spec 9267 127 9268
refl 9201
law 9523
subst 9521 3857 8941 9522 9524
subst 9518 9519 9465 9520 9525
subst 9460 9201 9465 9526 9462
subst 9207 9512 9468 9517 9527
subst 9207 9468 9466 9511 9528
subst 9467 9202 9466 9529 9462
+ 480 8941
+ 392 9531
+ 9353 9469
+ 479 9533
= 9534 1
+ 480 9519
+ 479 9469
+ 9353 9537
= 9538 9361
refl 9536
law 9540
subst 9539 9519 9465 9520 9541
+ 479 9361
+ 9353 2097
= 9543 9544
+ 531 8
+ 5 2670
= 9546 9547
all 9548
spec 34 392 2635
spec 9549 480 9550
spec 9545 8941 9551
subst 9535 9536 9466 9542 9552
= 9188 2097
= 9187 1
* 479 9257
+ 17 142
* 531 9557
= 9558 1
+ 7394 3857
+ 9205 9203
= 9561 1
+ 480 3857
+ 9353 9203
= 9564 9361
refl 9563
law 9566
subst 9565 3857 8941 9522 9567
+ 1 9203
= 9561 9569
refl 9560
law 9571
subst 9570 7394 480 9393 9572
subst 9562 9563 9531 9568 9573
* 531 25
+ 9205 2704
= 9575 9576
spec 9286 5 9287
spec 9577 127 9578
subst 9559 9560 9531 9574 9579
= 9187 2704
spec 8881 5 8882
refl 9194
law 9583
subst 9581 150 9257 9582 9584
subst 9555 9556 9531 9580 9585
refl 9195
law 9587
subst 9554 9194 9531 9586 9588
subst 9200 9532 9466 9553 9589
subst 9200 9466 9202 9530 9590
subst 9200 9202 9197 9464 9591
mp 9198 9199 9592
intro 9593
mp 9192 9193 9594
intro 9595
mp 9186 2635 9596
intro 9597
gen 9598
mp 8833 2635 9599
intro 9600
dne 9601
mp 9177 2635 9602
intro 9603
gen 9604
mp 8836 2635 9605
intro 9606
dne 9607
mp 9169 2635 9608
intro 9609
gen 9610
mp 1749 2635 9611
intro 9612
dne 9613
mp 9162 2635 9614
intro 9615
gen 9616
mp 1752 2635 9617
intro 9618
dne 9619
intro 9620
intro 9621
gen 9622
gen 9623
gen 9624
gen 9625
mp 1775 9155 9626
intro 9627
+ 127 161
= 1428 9629
imp 9630 89
all 9631
imp 9632 89
= 1428 161
imp 9634 89
all 9635
imp 9636 89
+ 142 5
= 1283 9638
imp 9639 89
all 9640
imp 9641 89
= 1283 142
imp 9643 89
all 9644
imp 9645 89
imp 9642 9646
imp 1287 9647
= 1554 18
imp 9649 89
all 9650
imp 9651 89
= 1554 17
imp 9653 89
all 9654
imp 9655 89
imp 9652 9656
imp 1597 9657
all 9658
spec 1730 127 2635
spec 9659 17 9660
spec 9648 163 9661
= 163 163
spec 9635 5 2635
refl 163
law 9665
mp 9663 9664 9666
intro 9667
mp 9637 9662 9668
= 668 1732
spec 9631 1 2635
= 1776 1
= 1 9629
refl 1732
law 9674
subst 9673 1732 1733 2635 9675
+ 0 1776
= 1 9677
= 9677 1
+ 0 578
spec 3 578 2635
= 9677 2
refl 1733
law 9683
subst 9682 668 578 5993 9684
subst 9679 9680 578 9681 9685
subst 9678 1733 578 9686 9684
subst 9672 578 1733 9687 5993
subst 9672 1733 1732 9676 9688
mp 9670 9671 9689
intro 9690
mp 9633 9669 9691
mp 1802 2635 9692
intro 9693
gen 9694
mp 1736 2635 9695
intro 9696
dne 9697
mp 672 2635 9698
intro 9699
gen 9700
mp 1739 2635 9701
intro 9702
dne 9703
intro 9704
gen 9705
gen 9706
mp 1743 9628 9707
intro 9708
+ 5 17
= 668 9710
imp 9711 89
all 9712
imp 9713 89
= 1428 17
imp 9715 89
all 9716
imp 9717 89
= 1428 18
imp 9719 89
all 9720
imp 9721 89
imp 9722 1432
imp 9718 9723
= 1283 18
imp 9725 89
all 9726
imp 9727 89
imp 9728 1287
imp 1391 9729
all 9730
spec 1725 17 2635
spec 9731 1 9732
spec 9724 5 9733
mp 1094 9734 2635
spec 7679 1 7680
subst 1432 8 13 9736 2635
mp 9714 9735 9737
intro 9738
intro 9739
gen 9740
gen 9741
gen 9742
mp 1731 9709 9743
intro 9744
= 1428 2196
imp 9746 89
all 9747
= 1283 127
imp 9749 89
all 9750
imp 9751 89
+ 4554 1
= 9753 142
imp 9754 89
all 9755
imp 9756 89
spec 102 142 2635
subst 1597 0 17 8407 9758
intro 9759
= 128 0
imp 9761 89
all 9762
imp 9763 89
spec 1633 17 2635
+ 127 142
+ 9766 1
+ 0 142
= 9767 9768
imp 9769 89
all 9770
imp 9771 89
+ 9638 1
+ 0 5
= 9773 9774
imp 9775 89
all 9776
imp 9777 89
= 143 0
imp 9779 89
all 9780
imp 9781 89
imp 9778 9782
+ 831 1
= 9784 18
imp 9785 89
all 9786
imp 9787 89
= 1344 17
imp 9789 89
all 9790
imp 9791 89
imp 9788 9792
all 9793
spec 181 17 2635
spec 9794 0 9795
spec 9783 127 9796
= 9753 9768
imp 9798 89
all 9799
imp 9800 89
= 9767 4554
imp 9802 89
all 9803
imp 9804 89
+ 142 255
+ 9806 1
= 9807 4669
imp 9808 89
all 9809
imp 9810 89
+ 4669 1
= 9812 5
imp 9813 89
all 9814
imp 9815 89
= 9807 5
imp 9817 89
all 9818
imp 9819 89
imp 9816 9820
imp 9811 9821
+ 0 127
+ 255 392
+ 9824 1
= 9825 17
imp 9826 89
all 9827
imp 9828 89
= 9825 5
imp 9830 89
all 9831
imp 9832 89
imp 123 9833
imp 9829 9834
all 9835
+ 17 127
spec 140 9837 2635
spec 9836 2196 9838
spec 9822 9823 9839
= 9837 2196
= 9766 1
imp 9842 9820
spec 125 9837 2635
spec 9843 2196 9844
spec 8881 17 8882
refl 2196
law 9847
subst 4555 2196 9837 9846 9848
mp 9841 9845 9849
mp 9805 9840 9850
= 143 9768
imp 9852 89
all 9853
imp 9854 89
= 9812 255
imp 9856 89
all 9857
imp 9858 89
= 1344 5
imp 9860 89
all 9861
imp 9862 89
imp 9863 9816
imp 9859 9864
+ 392 255
+ 9866 1
= 9867 17
imp 9868 89
all 9869
imp 9870 89
= 9867 5
imp 9872 89
all 9873
imp 9874 89
imp 123 9875
imp 9871 9876
all 9877
spec 140 2196 2635
spec 9878 127 9879
spec 9865 9823 9880
mp 9757 9881 2635
= 127 9823
= 142 1
imp 9884 9863
spec 125 127 2635
spec 9885 9823 9886
= 1 9768
spec 3 127 2635
refl 9823
law 9890
subst 9888 9823 127 9889 9891
mp 9883 9887 9892
mp 9855 9882 9893
mp 9801 9851 9894
mp 9772 9797 9895
mp 9764 9765 9896
mp 1233 9760 9897
intro 9898
= 7822 142
imp 9900 89
all 9901
imp 9902 89
= 9753 1744
imp 9904 89
all 9905
imp 9906 89
= 9812 6816
imp 9908 89
all 9909
imp 9910 89
+ 6816 1
= 9912 5
imp 9913 89
all 9914
imp 9915 89
imp 9916 9816
imp 9911 9917
spec 9878 1428 9879
spec 9918 127 9919
= 2196 1428
= 4554 1
imp 9922 9816
spec 125 2196 2635
spec 9923 1428 9924
= 1 1744
refl 1428
law 9927
subst 9926 1428 2196 2635 9928
mp 9921 9925 9929
mp 9907 9920 9930
= 7608 142
imp 9932 89
all 9933
imp 9934 89
= 7822 6809
imp 9936 89
all 9937
imp 9938 89
= 9912 3807
imp 9940 89
all 9941
imp 9942 89
+ 3807 1
= 9944 5
imp 9945 89
all 9946
imp 9947 89
imp 9948 9916
imp 9943 9949
+ 3857 1
= 9951 17
imp 9952 89
all 9953
imp 9954 89
= 9951 5
imp 9956 89
all 9957
imp 9958 89
imp 123 9959
imp 9955 9960
all 9961
spec 140 1428 2635
spec 9962 1776 9963
spec 9950 127 9964
= 1344 255
imp 9966 89
all 9967
imp 9968 89
= 1503 392
imp 9970 89
all 9971
imp 9972 89
= 9912 6818
imp 9974 89
all 9975
imp 9976 89
imp 123 9977
imp 9973 9978
= 2097 479
imp 9980 89
all 9981
imp 9982 89
+ 9034 1
= 9984 7394
imp 9985 89
all 9986
imp 9987 89
imp 123 9988
imp 9983 9989
all 9990
= 2670 127
imp 9992 89
all 9993
imp 9994 89
+ 9205 1
= 9996 163
imp 9997 89
all 9998
imp 9999 89
imp 123 10000
imp 9995 10001
all 10002
all 10003
spec 172 142 2635
spec 10004 142 10005
spec 9991 1 10006
spec 9979 5 10007
spec 107 142 2635
mp 9969 10008 10009
imp 702 694
spec 221 5 2635
spec 10011 1 10012
mp 215 10013 2635
mp 219 10010 10014
mp 9939 9965 10015
= 1776 127
= 6809 1
imp 10018 9948
spec 125 1776 2635
spec 10019 127 10020
mp 10017 10021 2635
mp 9935 10016 10022
mp 9903 9931 10023
mp 9757 9899 10024
mp 9752 2635 10025
intro 10026
= 1554 142
imp 10028 89
all 10029
imp 10030 89
spec 10029 1 2635
= 7375 4554
+ 1 6818
= 10034 8195
= 6818 142
imp 10035 10036
+ 1 9034
= 10038 13
= 9034 5
imp 10039 10040
all 10041
spec 46 1283 2635
spec 10042 127 10043
spec 10037 142 10044
= 8525 1
+ 6809 1283
+ 3807 6818
= 10048 1
* 255 25
* 392 150
= 10051 1
= 10051 1554
refl 10050
law 10054
subst 10053 25 5 2635 10055
subst 10052 1744 4554 2635 10056
= 1 10051
* 392 128
+ 3807 1554
= 10059 10060
* 479 8
+ 7394 2142
= 10062 10063
all 10064
spec 74 255 2635
spec 10065 17 10066
spec 10061 1 10067
subst 10058 10050 10047 10068 10055
subst 10049 10050 4554 10057 10069
= 8525 10034
= 1 3807
refl 6809
law 10073
subst 10072 6809 142 2635 10074
refl 7375
law 10076
subst 10071 142 6809 10075 10077
subst 10046 10047 4554 10070 10078
mp 10033 10045 10079
mp 9749 10032 10080
intro 10081
mp 10031 2635 10082
intro 10083
gen 10084
mp 122 2635 10085
intro 10086
dne 10087
mp 9752 2635 10088
intro 10089
mp 215 10027 10090
intro 10091
dne 10092
mp 9752 2635 10093
intro 10094
gen 10095
mp 9748 2635 10096
intro 10097
dne 10098
mp 9718 2635 10099
intro 10100
gen 10101
mp 671 2635 10102
intro 10103
dne 10104
intro 10105
intro 10106
gen 10107
gen 10108
gen 10109
mp 1726 9745 10110
intro 10111
mp 1701 2635 2635
intro 10113
intro 10114
mp 1703 2635 10115
intro 10116
dne 10117
mp 698 2635 2635
intro 10119
intro 10120
mp 1700 10118 10121
intro 10122
dne 10123
mp 698 2635 10124
mp 1703 2635 8576
intro 10126
dne 10127
mp 787 2635 10128
imp 853 787
imp 743 10130
all 10131
imp 10132 89
imp 6487 10133
imp 10134 89
imp 10135 89
imp 6608 10136
mp 10135 2635 2635
intro 10138
intro 10139
mp 10137 2635 10140
intro 10141
dne 10142
mp 10132 2635 2635
intro 10144
intro 10145
mp 10134 10143 10146
intro 10147
dne 10148
spec 10131 1 10149
mp 853 10150 2635
mp 787 10151 2635
intro 10152
intro 10153
gen 10154
mp 1707 10129 10155
intro 10156
mp 1710 10125 10157
intro 10158
intro 10159
gen 10160
gen 10161
gen 10162
mp 1717 10112 10163
intro 10164
imp 1672 89
all 10166
imp 10167 89
imp 7601 89
all 10169
imp 10170 89
spec 10169 1 2635
imp 1843 7601
imp 1884 7632
all 10174
imp 7726 7658
all 10176
all 10177
spec 1676 127 2635
spec 10178 17 10179
spec 10175 5 10180
spec 10173 1 10181
mp 1649 10182 2635
mp 1672 10172 10183
intro 10184
mp 10171 2635 10185
intro 10186
gen 10187
mp 1651 2635 10188
intro 10189
dne 10190
mp 10168 2635 10191
intro 10192
gen 10193
mp 1654 8310 10194
intro 10195
dne 10196
mp 1693 2635 10197
intro 10198
= 5 5
imp 206 10200
+ 59 17
= 10202 17
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 201 10207
imp 10208 89
imp 659 10209
imp 10210 89
imp 10201 10211
imp 10212 89
spec 1691 5 2635
intro 4044
mp 10201 2635 10215
mp 10210 10216 8374
intro 10217
mp 10213 10214 10218
intro 10219
mp 1693 2635 10220
intro 10221
mp 207 10199 10222
intro 10223
dne 10224
gen 10225
gen 10226
mp 1695 10165 10227
intro 10228
mp 1660 2635 8411
mp 794 2635 8402
spec 1663 5 2635
mp 1648 2635 7741
intro 10233
dne 10234
mp 1646 10232 10235
intro 10236
mp 1665 10231 10237
intro 10238
intro 10239
mp 1669 10230 10240
intro 10241
intro 10242
gen 10243
gen 10244
gen 10245
gen 10246
mp 1677 10229 10247
intro 10248
spec 713 1 2635
mp 659 10250 2635
imp 7508 89
all 10252
imp 10253 89
imp 7521 89
all 10255
imp 10256 89
subst 1622 5 208 2635 4044
= 7 183
imp 10259 89
all 10260
imp 10261 89
+ 8103 5
= 10263 142
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 10262 10268
imp 10269 89
imp 10270 89
all 10271
spec 461 1 2635
spec 460 17 10273
+ 2643 1
= 10275 255
imp 10276 89
imp 7141 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
= 7 256
imp 10286 89
all 10287
imp 10288 89
+ 261 1
= 10290 392
imp 10291 89
imp 10289 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
spec 10298 1 2635
imp 280 10265
imp 10302 89
spec 10280 5 2635
mp 280 2635 2635
mp 10264 10305 2635
intro 10306
mp 10303 10304 10307
intro 10308
mp 10282 10301 10309
intro 10310
mp 10300 2635 10311
intro 10312
gen 10313
mp 10266 2635 10314
intro 10315
dne 10316
intro 10317
mp 10267 2635 2635
intro 10319
intro 10320
mp 10269 2635 10321
intro 10322
dne 10323
mp 10267 10318 10324
intro 10325
mp 10262 2635 2635
intro 10327
intro 10328
mp 10269 2635 10329
intro 10330
dne 10331
mp 10262 10326 10332
intro 10333
mp 10270 10334 2635
mp 10285 2635 10335
intro 10336
gen 10337
mp 10272 10274 10338
intro 10339
dne 10340
subst 10257 208 5 10258 10341
mp 10254 2635 10342
intro 10343
gen 10344
mp 211 10251 10345
intro 10346
dne 10347
intro 10348
gen 10349
gen 10350
mp 1658 10249 10351
intro 10352
mp 102 2635 6923
spec 92 1 2635
mp 92 2635 10355
intro 2635
intro 10357
gen 10358
mp 1637 10356 10359
intro 10360
mp 1640 10354 10361
intro 10362
gen 10363
mp 1644 10353 10364
intro 10365
spec 229 1 2635
spec 228 0 10367
mp 1632 10368 2635
mp 112 10369 8304
intro 10370
gen 10371
mp 1634 10366 10372
intro 10373
imp 2174 2136
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 2150
imp 10380 89
imp 10381 89
imp 2300 10382
imp 10383 89
imp 10384 89
imp 2159 10385
imp 10386 89
imp 2101 1509
imp 2095 1509
imp 2736 2120
all 10390
all 10391
imp 10392 2755
imp 10393 89
imp 10394 89
imp 387 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 10403 2302
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 2310
imp 10409 89
imp 10410 89
imp 10389 10411
imp 10412 89
imp 10413 89
imp 10388 10414
imp 10415 89
= 17 142
imp 10416 10417
imp 10387 10418
imp 4115 6161
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
= 2704 127
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
imp 4123 10429
imp 2702 10430
imp 10431 89
imp 10424 10432
imp 10433 89
imp 10434 89
imp 4101 10435
imp 10436 89
imp 10437 89
imp 4100 10438
imp 10439 89
imp 4153 4117
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 4126
imp 10446 89
imp 10447 89
imp 4239 10448
imp 10449 89
imp 10450 89
imp 4138 10451
imp 10452 89
imp 10453 1610
imp 10440 10454
all 10455
imp 2630 4219
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 4227
imp 10462 89
imp 10463 89
imp 4322 10464
imp 10465 89
imp 10466 89
imp 3021 10467
imp 10468 89
imp 10469 7827
imp 4784 10470
all 10471
all 10472
imp 2676 1350
= 578 1001
imp 10475 89
imp 4280 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
= 3135 127
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
imp 2703 10486
imp 3133 10487
imp 10488 89
imp 10481 10489
imp 10490 89
imp 10491 89
imp 10474 10492
imp 10493 89
imp 10494 89
imp 4264 10495
imp 10496 89
imp 3220 2693
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 4310
imp 10503 89
imp 10504 89
imp 6192 10505
imp 10506 89
imp 10507 89
imp 3205 10508
imp 10509 89
imp 10510 1610
imp 10497 10511
all 10512
all 10513
all 10514
imp 3299 1543
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
= 3313 127
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
imp 1553 10525
imp 3311 10526
imp 10527 89
imp 10520 10528
imp 10529 89
imp 10530 89
imp 1510 10531
imp 10532 89
imp 10533 89
imp 3266 10534
imp 10535 89
imp 4408 1610
imp 10536 10537
all 10538
all 10539
all 10540
all 10541
spec 1617 255 2635
spec 10542 142 10543
spec 10515 5 10544
spec 10473 1 10545
spec 10456 127 10546
spec 10419 17 10547
mp 1609 10548 2635
mp 1570 10549 2635
mp 7563 2635 10550
intro 10551
gen 10552
mp 1620 2635 10553
intro 10554
dne 10555
intro 10556
gen 10557
intro 10558
gen 10559
gen 10560
gen 10561
gen 10562
mp 1629 10374 10563
intro 10564
imp 1507 89
= 8 255
imp 10567 89
all 10568
imp 10569 89
imp 10570 9884
imp 9863 10571
spec 229 127 2635
spec 10572 5 10573
imp 1541 1978
all 10575
imp 10576 1329
imp 1329 10576
imp 10578 89
imp 10577 10579
imp 1586 1587
all 10581
imp 2174 2301
all 10583
imp 10403 2369
all 10585
imp 10586 8071
imp 8071 10586
imp 10588 89
imp 10587 10589
imp 10590 89
imp 2184 10591
imp 10584 10592
imp 2096 10593
imp 2083 10594
imp 4153 4116
all 10596
imp 2962 2530
all 10598
all 10599
imp 10600 2982
imp 10601 89
imp 10602 89
imp 387 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 2087
all 10612
= 1503 17
imp 10614 89
all 10615
imp 10616 89
imp 10613 10617
imp 10617 10613
imp 10619 89
imp 10618 10620
imp 10621 89
imp 2709 10622
imp 10597 10623
imp 4123 10624
imp 2702 10625
all 10626
imp 2630 1280
all 10628
imp 2802 2605
all 10630
all 10631
imp 10632 2822
imp 10633 89
imp 10634 89
imp 387 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 853
all 10644
= 2097 17
imp 10646 89
all 10647
imp 10648 89
imp 10645 10649
imp 10649 10645
imp 10651 89
imp 10650 10652
imp 10653 89
imp 2935 10654
imp 10629 10655
imp 1234 10656
imp 2928 10657
all 10658
all 10659
imp 3220 1280
all 10661
imp 4280 853
all 10663
imp 10664 1329
imp 1329 10664
imp 10666 89
imp 10665 10667
imp 10668 89
imp 3140 10669
imp 10662 10670
imp 1234 10671
imp 3133 10672
all 10673
all 10674
all 10675
spec 1342 255 2635
spec 10676 127 10677
spec 10660 142 10678
spec 10627 5 10679
spec 10595 1 10680
= 2097 5
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
imp 10686 7844
spec 251 255 2635
spec 10687 51 10688
mp 10566 10689 2635
mp 1552 10681 10690
mp 1553 10691 2635
imp 2318 10584
imp 10453 10597
all 10694
imp 2630 1418
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 1234 2935
imp 2928 10701
imp 10702 89
imp 10700 10703
imp 10704 89
imp 10705 89
imp 1417 10706
imp 10707 89
imp 10708 89
imp 3021 10709
imp 10710 89
imp 10711 10629
all 10712
all 10713
spec 1449 255 2635
spec 10714 142 10715
spec 10695 5 10716
spec 10693 1 10717
mp 1609 10718 2635
mp 10582 10692 10719
imp 2318 2309
imp 10453 4125
all 10722
imp 10711 10702
all 10724
all 10725
spec 1454 255 2635
spec 10726 142 10727
spec 10723 5 10728
spec 10721 1 10729
mp 1609 10730 2635
mp 1552 10731 10690
mp 1553 10732 2635
mp 1598 10720 10733
mp 10577 2635 2635
intro 10735
intro 10736
mp 10580 10734 10737
intro 10738
dne 10739
imp 10416 10586
imp 4153 2087
all 10742
imp 10453 10743
all 10744
imp 2630 853
all 10746
imp 10711 10747
all 10748
all 10749
spec 1461 255 2635
spec 10750 142 10751
spec 10745 127 10752
spec 10741 17 10753
mp 1570 10754 2635
mp 10576 10740 10755
mp 1329 10574 10756
imp 1586 1978
all 10758
imp 10759 7042
imp 7042 10759
imp 10761 89
imp 10760 10762
imp 1541 1542
all 10764
imp 10403 2301
all 10766
imp 2174 2369
all 10768
imp 10769 8067
imp 8067 10769
imp 10771 89
imp 10770 10772
imp 10773 89
imp 2184 10774
imp 10767 10775
imp 2096 10776
imp 2083 10777
imp 4115 2087
all 10779
imp 10780 1329
imp 1329 10780
imp 10782 89
imp 10781 10783
imp 10784 89
imp 2709 10785
imp 10597 10786
imp 4123 10787
imp 2702 10788
all 10789
imp 4761 853
all 10791
imp 10792 9792
imp 9792 10792
imp 10794 89
imp 10793 10795
imp 10796 89
imp 2935 10797
imp 10629 10798
imp 1234 10799
imp 2928 10800
all 10801
all 10802
spec 10676 5 10677
spec 10803 142 10804
spec 10790 127 10805
spec 10778 17 10806
mp 1552 10807 10690
mp 1553 10808 2635
imp 10416 10767
spec 10695 127 10716
spec 10810 17 10811
mp 1570 10812 2635
mp 10765 10809 10813
imp 10416 2309
spec 10723 127 10728
spec 10815 17 10816
mp 1570 10817 2635
mp 1552 10818 10690
mp 1553 10819 2635
mp 1559 10814 10820
mp 10760 2635 2635
intro 10822
intro 10823
mp 10763 10821 10824
intro 10825
dne 10826
imp 2318 10769
spec 10745 5 10752
spec 10828 1 10829
mp 1609 10830 2635
mp 10759 10827 10831
mp 7042 10757 10832
mp 1610 2635 10833
intro 10834
imp 1586 1471
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
imp 1481 1598
imp 1552 10841
imp 10842 89
imp 10840 10843
imp 10844 89
imp 10845 89
imp 1469 10846
imp 10847 89
imp 10848 89
imp 1571 10849
imp 10850 89
imp 1468 1233
imp 2174 1471
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 1481 2184
imp 2083 10858
imp 10859 89
imp 10857 10860
imp 10861 89
imp 10862 89
imp 10852 10863
imp 10864 89
imp 10865 89
imp 2159 10866
imp 10867 89
imp 10868 1233
imp 4153 1471
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 1481 2709
imp 2702 10875
imp 10876 89
imp 10874 10877
imp 10878 89
imp 10879 89
imp 1469 10880
imp 10881 89
imp 10882 89
imp 4138 10883
imp 10884 89
imp 10885 1415
all 10886
spec 1496 255 2635
spec 10887 5 10888
spec 10869 1 10889
imp 206 1233
= 1379 5
imp 10892 89
imp 2174 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 207 2147
imp 2083 10899
imp 10900 89
imp 10898 10901
imp 10902 89
imp 10903 89
imp 10891 10904
imp 10905 89
imp 10906 89
imp 2159 10907
imp 10908 89
subst 10909 142 0 2635 2635
mp 10851 10890 10910
subst 1622 5 0 10911 4044
imp 1468 1350
imp 6916 89
imp 1541 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 1481 1559
imp 1552 10920
imp 10921 89
imp 10919 10922
imp 10923 89
imp 10924 89
imp 10913 10925
imp 10926 89
imp 10927 89
imp 1508 10928
imp 10929 89
imp 1468 1509
imp 10403 1471
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 10936 10860
imp 10937 89
imp 10938 89
imp 10931 10939
imp 10940 89
imp 10941 89
imp 10388 10942
imp 10943 89
imp 10944 1509
spec 10887 127 10888
spec 10945 17 10946
imp 206 1509
= 5976 5
imp 10949 89
imp 10403 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
= 2142 142
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 207 10960
imp 2083 10961
imp 10962 89
imp 10955 10963
imp 10964 89
imp 10965 89
imp 10948 10966
imp 10967 89
imp 10968 89
imp 10388 10969
imp 10970 89
subst 10971 142 0 2635 2635
mp 10930 10947 10972
subst 9884 0 5 10912 10973
mp 1610 2635 10974
intro 10975
mp 1553 10835 10976
intro 10977
dne 10978
mp 1610 2635 10979
intro 10980
imp 2318 2159
imp 10453 4138
all 10983
imp 10711 3021
all 10985
all 10986
spec 1501 255 2635
spec 10987 142 10988
spec 10984 5 10989
spec 10982 1 10990
mp 1609 10991 2635
mp 1507 10992 2635
subst 1622 5 0 10993 4044
imp 10416 10388
spec 10984 127 10989
spec 10995 17 10996
mp 1570 10997 2635
mp 1507 10998 2635
subst 9884 0 5 10994 10999
mp 1610 2635 11000
intro 11001
mp 10566 10981 11002
intro 11003
dne 11004
intro 11005
intro 11006
gen 11007
gen 11008
gen 11009
gen 11010
gen 11011
gen 11012
mp 1618 10565 11013
intro 11014
mp 1414 2635 2635
intro 11016
mp 1435 2635 2635
intro 11018
intro 11019
mp 1437 2635 11020
intro 11021
dne 11022
mp 1435 11017 11023
intro 11024
mp 1423 2635 2635
intro 11026
intro 11027
mp 1437 2635 11028
intro 11029
dne 11030
mp 1423 11025 11031
intro 11032
mp 1438 2635 2635
intro 11034
intro 11035
mp 1440 2635 11036
intro 11037
dne 11038
mp 1438 11033 11039
intro 11040
mp 1417 2635 2635
intro 11042
intro 11043
mp 1440 2635 11044
intro 11045
dne 11046
mp 1417 11041 11047
intro 11048
mp 1441 2635 2635
intro 11050
intro 11051
mp 1443 2635 11052
intro 11053
dne 11054
mp 1441 11049 11055
intro 11056
mp 1416 2635 2635
intro 11058
intro 11059
mp 1443 2635 11060
intro 11061
dne 11062
mp 1416 11057 11063
intro 11064
mp 1444 11065 2635
intro 11066
intro 11067
gen 11068
gen 11069
gen 11070
gen 11071
mp 1502 11015 11072
intro 11073
mp 1468 2635 5664
intro 11075
mp 1484 2635 2635
intro 11077
intro 11078
mp 1486 2635 11079
intro 11080
dne 11081
mp 1484 11076 11082
intro 11083
mp 1476 2635 2635
intro 11085
intro 11086
mp 1486 2635 11087
intro 11088
dne 11089
mp 1476 11084 11090
intro 11091
mp 1487 2635 2635
intro 11093
intro 11094
mp 1489 2635 11095
intro 11096
dne 11097
mp 1487 11092 11098
intro 11099
mp 1469 2635 2635
intro 11101
intro 11102
mp 1489 2635 11103
intro 11104
dne 11105
mp 1469 11100 11106
intro 11107
mp 1490 2635 2635
intro 11109
intro 11110
mp 1492 2635 11111
intro 11112
dne 11113
mp 1490 11108 11114
intro 11115
mp 1467 2635 2635
intro 11117
intro 11118
mp 1492 2635 11119
intro 11120
dne 11121
mp 1467 11116 11122
intro 11123
mp 1493 11124 2635
intro 11125
gen 11126
gen 11127
gen 11128
mp 1497 11074 11129
intro 11130
spec 851 5 2635
imp 1378 1380
imp 1570 11133
imp 10403 2136
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11139 2150
imp 11140 89
imp 11141 89
imp 10389 11142
imp 11143 89
imp 11144 89
imp 10388 11145
imp 11146 89
imp 1541 1587
imp 11147 11148
all 11149
imp 2794 1233
imp 2691 4724
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11156 4737
imp 11157 89
imp 11158 89
imp 11151 11159
imp 11160 89
imp 11161 89
imp 2675 11162
imp 11163 89
imp 2336 2301
imp 11164 11165
all 11166
all 11167
imp 4217 1381
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
= 2930 17
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
imp 1387 11178
imp 2928 11179
imp 11180 89
imp 11173 11181
imp 11182 89
imp 11183 89
imp 1351 11184
imp 11185 89
imp 11186 89
imp 4202 11187
imp 11188 89
imp 4153 1280
imp 11189 11190
all 11191
all 11192
all 11193
spec 1409 142 2635
spec 11194 127 11195
spec 11168 17 11196
spec 11150 5 11197
spec 11134 1 11198
mp 1403 11199 2635
mp 1224 11200 2635
mp 1280 11132 11201
intro 11202
intro 11203
gen 11204
intro 11205
gen 11206
gen 11207
gen 11208
gen 11209
mp 1462 11131 11210
intro 11211
mp 1427 2635 2635
mp 1234 11213 2635
intro 11214
mp 1435 11215 11023
intro 11216
mp 1423 11217 11031
intro 11218
mp 1438 11219 11039
intro 11220
mp 1417 11221 11047
intro 11222
mp 1441 11223 11055
intro 11224
mp 1416 11225 11063
intro 11226
mp 1444 11227 2635
intro 11228
intro 11229
intro 11230
gen 11231
gen 11232
gen 11233
gen 11234
mp 1455 11212 11235
intro 11236
intro 11201
gen 11238
intro 11239
gen 11240
gen 11241
gen 11242
gen 11243
mp 1450 11237 11244
intro 11245
= 5940 142
imp 1354 1199
imp 11248 89
imp 11249 89
imp 387 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
= 254 1298
imp 11259 89
all 11260
imp 11261 89
+ 1303 142
= 17 11263
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
imp 11262 11268
imp 11269 89
imp 11270 89
imp 1530 11271
imp 11272 89
imp 11273 89
imp 387 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 1541 119
imp 11282 11283
imp 10392 5804
imp 11285 89
imp 11286 89
imp 387 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
imp 10403 119
imp 11295 11296
all 11297
imp 4142 602
imp 11299 89
imp 11300 89
imp 387 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 4153 119
imp 11309 11310
all 11311
all 11312
spec 618 255 2635
spec 11313 127 11314
spec 11298 1 11315
spec 11284 5 11316
mp 1378 11317 2635
mp 11258 11318 2635
subst 1542 1 5 11319 2635
intro 11320
mp 1380 2635 2635
intro 11322
intro 11323
mp 1382 2635 11324
intro 11325
dne 11326
mp 1380 11321 11327
intro 11328
mp 1378 2635 2635
intro 11330
intro 11331
mp 1382 2635 11332
intro 11333
dne 11334
mp 1378 11329 11335
intro 11336
mp 1383 11337 2635
mp 11247 2635 11338
intro 11339
gen 11340
mp 1385 2635 11341
intro 11342
dne 11343
intro 11344
mp 1394 2635 2635
intro 11346
intro 11347
mp 1396 2635 11348
intro 11349
dne 11350
mp 1394 11345 11351
intro 11352
mp 1386 2635 2635
intro 11354
intro 11355
mp 1396 2635 11356
intro 11357
dne 11358
mp 1386 11353 11359
intro 11360
mp 1397 2635 2635
intro 11362
intro 11363
mp 1399 2635 11364
intro 11365
dne 11366
mp 1397 11361 11367
intro 11368
mp 1351 2635 2635
intro 11370
intro 11371
mp 1399 2635 11372
intro 11373
dne 11374
mp 1351 11369 11375
intro 11376
mp 1400 2635 2635
intro 11378
intro 11379
mp 1402 2635 11380
intro 11381
dne 11382
mp 1400 11377 11383
intro 11384
mp 1349 2635 2635
intro 11386
intro 11387
mp 1402 2635 11388
intro 11389
dne 11390
mp 1349 11385 11391
intro 11392
mp 1403 11393 2635
intro 11394
intro 11395
gen 11396
gen 11397
gen 11398
gen 11399
gen 11400
mp 1410 11246 11401
intro 11402
imp 1279 89
all 11404
imp 3806 89
all 11406
imp 11407 89
spec 1085 142 2635
spec 11408 5 11409
imp 2736 1527
all 11411
all 11412
imp 11413 2755
imp 11414 89
imp 11415 89
imp 387 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
all 11425
imp 962 2120
all 11427
all 11428
imp 11429 1039
imp 11430 89
imp 11431 89
imp 387 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
spec 1085 255 2635
spec 11443 142 11444
= 9064 255
imp 11446 89
all 11447
imp 11448 89
= 2142 127
imp 11450 89
all 11451
imp 11452 89
= 9064 1998
imp 11454 89
all 11455
imp 11456 89
* 9229 1
= 11458 163
imp 11459 89
all 11460
imp 11461 89
imp 11462 2708
imp 1234 11463
* 161 1
= 11465 1776
imp 11466 89
all 11467
imp 11468 89
imp 11469 1090
imp 1387 11470
all 11471
spec 1243 5 2635
spec 11472 392 11473
spec 11464 17 11474
subst 6915 5940 142 2635 6921
subst 2506 5940 0 6919 11476
mp 1509 2635 11477
intro 11478
mp 2277 11475 11479
= 11458 5
imp 11481 89
all 11482
imp 11483 89
subst 11484 142 5940 11476 2635
mp 11457 11480 11485
mp 11453 2635 11486
intro 11487
= 9064 5
imp 11489 89
all 11490
imp 11491 89
= 11458 17
imp 11493 89
all 11494
imp 11495 89
imp 1090 11484
imp 11496 11497
* 9411 1
= 11499 17
imp 11500 89
all 11501
imp 11502 89
= 11499 5
imp 11504 89
all 11505
imp 11506 89
imp 1090 11507
imp 11503 11508
all 11509
spec 1098 393 2635
spec 11510 1 11511
spec 11498 142 11512
= 184 2451
imp 11514 89
all 11515
imp 11516 89
imp 11517 1527
all 11518
all 11519
s 9411
+ 11521 1
s 474
* 11523 5
s 11524
= 11522 11525
imp 11526 89
all 11527
imp 11528 89
* 1 11525
+ 11530 9411
= 17 11531
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
imp 11529 11536
imp 11537 89
imp 11538 89
imp 11520 11539
imp 11540 89
imp 11541 89
imp 387 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
= 254 392
imp 11551 89
all 11552
imp 11553 89
= 3894 479
imp 11555 89
all 11556
imp 11557 89
= 184 2966
imp 11559 89
all 11560
imp 11561 89
imp 11562 2120
all 11563
all 11564
* 255 1249
s 11566
+ 11567 1
s 1296
* 11569 5
s 11570
= 11568 11571
imp 11572 89
all 11573
imp 11574 89
* 1 11571
+ 11576 11566
= 17 11577
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
imp 11575 11582
imp 11583 89
imp 11584 89
imp 11565 11585
imp 11586 89
imp 11587 89
imp 387 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
imp 2962 2120
all 11597
all 11598
imp 11599 2982
imp 11600 89
imp 11601 89
imp 387 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 11484
imp 11596 11611
imp 11558 11612
= 8161 531
imp 11614 89
all 11615
imp 11616 89
= 184 2806
imp 11618 89
all 11619
imp 11620 89
imp 11621 2530
all 11622
all 11623
s 2451
* 11625 5
s 11626
= 254 11627
imp 11628 89
all 11629
imp 11630 89
* 1 11627
+ 11632 142
= 17 11633
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 11631 11638
imp 11639 89
imp 11640 89
imp 11624 11641
imp 11642 89
imp 11643 89
imp 387 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 2833 1090
imp 11652 11653
imp 11617 11654
all 11655
= 2418 127
imp 11657 89
all 11658
imp 11659 89
= 184 2889
imp 11661 89
all 11662
imp 11663 89
imp 11664 2605
all 11665
all 11666
s 2966
* 11668 5
s 11669
= 254 11670
imp 11671 89
all 11672
imp 11673 89
* 1 11670
+ 11675 142
= 17 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 11674 11681
imp 11682 89
imp 11683 89
imp 11667 11684
imp 11685 89
imp 11686 89
imp 387 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 2630 1090
imp 11695 11696
imp 11660 11697
all 11698
all 11699
imp 3166 1199
imp 11701 89
imp 11702 89
imp 387 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 3220 1090
imp 11711 11712
imp 147 11713
all 11714
all 11715
all 11716
spec 1231 392 2635
spec 11717 276 11718
spec 11700 255 11719
spec 11656 393 11720
spec 11613 1 11721
= 1503 142
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
spec 10687 127 10688
mp 11727 11728 2635
mp 11554 11722 11729
imp 3893 1199
imp 11731 89
imp 11732 89
imp 387 11733
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
* 127 1249
s 11742
+ 11743 1
= 11744 11571
imp 11745 89
all 11746
imp 11747 89
+ 11576 11742
= 17 11749
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 11748 11754
imp 11755 89
imp 11756 89
imp 11565 11757
imp 11758 89
imp 11759 89
imp 387 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 2134 11768
imp 478 2530
all 11770
all 11771
* 127 1511
s 11773
+ 11774 1
= 11775 501
imp 11776 89
all 11777
imp 11778 89
+ 506 11773
= 17 11780
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
imp 11779 11785
imp 11786 89
imp 11787 89
imp 11772 11788
imp 11789 89
imp 11790 89
imp 387 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 3848 11799
all 11800
spec 1080 392 2635
spec 11801 127 11802
spec 11769 5 11803
mp 11741 11804 2635
mp 11550 11730 11805
mp 11424 11806 2635
mp 11492 11513 11807
imp 11610 1978
spec 11809 1 2635
mp 11424 11810 2635
mp 743 11808 11811
mp 11449 11488 11812
intro 11813
imp 2134 1542
spec 11815 5 2635
mp 11741 11816 2635
mp 11247 11814 11817
mp 89 2635 11818
intro 11819
gen 11820
mp 11426 11445 11821
intro 11822
dne 11823
mp 89 2635 11824
intro 11825
gen 11826
mp 11405 11410 11827
intro 11828
dne 11829
intro 11830
dne 11831
intro 11832
mp 1330 2635 11833
imp 3893 1367
imp 11835 89
imp 11836 89
imp 387 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
spec 11443 17 11444
imp 1090 1432
imp 9718 11849
all 11850
spec 1098 5 2635
spec 11851 1 11852
spec 1096 142 11853
imp 11413 5804
imp 11855 89
imp 11856 89
imp 387 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
= 2097 255
imp 11866 89
all 11867
imp 11868 89
= 3894 2968
imp 11870 89
all 11871
imp 11872 89
+ 2973 255
= 17 11874
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 11873 11879
imp 11880 89
imp 11881 89
imp 11599 11882
imp 11883 89
imp 11884 89
imp 387 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 2134 1094
imp 11893 11894
imp 11869 11895
= 2670 392
imp 11897 89
all 11898
imp 11899 89
= 254 2808
imp 11901 89
all 11902
imp 11903 89
+ 2813 142
= 17 11905
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 11904 11910
imp 11911 89
imp 11912 89
imp 2805 11913
imp 11914 89
imp 11915 89
imp 387 11916
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 2766 1090
imp 11924 11925
imp 11900 11926
all 11927
= 2873 127
imp 11929 89
all 11930
imp 11931 89
= 254 2891
imp 11933 89
all 11934
imp 11935 89
+ 2896 142
= 17 11937
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
imp 11936 11942
imp 11943 89
imp 11944 89
imp 2888 11945
imp 11946 89
imp 11947 89
imp 387 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 11696
imp 11932 11957
all 11958
all 11959
spec 11717 255 11718
spec 11960 127 11961
spec 11928 5 11962
spec 11896 1 11963
mp 11726 11964 2635
mp 11865 11965 2635
mp 11845 11966 2635
mp 1090 11854 11967
spec 741 17 2635
spec 11815 1 2635
mp 11845 11970 2635
mp 1380 11969 11971
intro 11972
mp 743 11968 11973
mp 8524 2635 11974
intro 11975
gen 11976
mp 11847 11848 11977
intro 11978
dne 11979
intro 11980
gen 11981
intro 11982
mp 1331 11834 11983
intro 11984
intro 11985
intro 11986
intro 11987
intro 11988
gen 11989
gen 11990
gen 11991
gen 11992
gen 11993
mp 1343 11403 11994
intro 11995
spec 670 1 2635
= 142 208
imp 11998 89
all 11999
spec 213 127 2635
mp 1387 12001 2635
= 163 17
* 163 208
= 12004 235
* 161 208
* 127 208
= 12006 12007
= 161 127
imp 12008 12009
* 1138 208
= 12011 236
= 1138 5
imp 12012 12013
all 12014
spec 244 163 2635
spec 12015 17 12016
spec 12010 1 12017
= 11465 668
* 161 255
= 12020 1
* 2199 17
= 12022 1
= 1283 8266
spec 66 142 2635
spec 12024 17 12025
subst 12023 161 1993 12026 2635
= 1 12022
* 6742 17
= 12029 1
* 142 1988
= 12031 1
* 5914 142
spec 6017 142 6018
= 12020 8266
spec 5977 5 5978
refl 6972
law 12037
subst 12035 163 5914 12036 12038
= 1 12020
* 142 70
= 11465 12041
spec 6004 5 6005
spec 12042 142 12043
subst 12040 6972 6963 12044 12038
subst 12032 6972 12033 12039 12045
subst 12032 12033 5936 12034 12046
* 142 6809
= 12048 1428
spec 12024 5 12025
refl 6986
law 12051
subst 12049 1776 5984 12050 12052
* 6742 1
* 142 1283
= 12054 12055
spec 6004 142 6005
spec 12056 5 12057
subst 12030 6986 6963 12053 12058
subst 12030 6963 5936 12047 12059
= 12022 1379
spec 12024 127 12025
refl 6946
law 12063
subst 12061 1870 5935 12062 12064
subst 12023 6960 5936 12060 12065
subst 12028 6946 5936 12066 12064
subst 12021 12033 5936 12034 12039
subst 12021 5936 6946 12067 12068
subst 12021 6946 1993 12027 12069
subst 12019 142 208 2635 12070
mp 12005 12018 12071
mp 12003 2635 12072
intro 12073
gen 12074
mp 12000 12002 12075
intro 12076
dne 12077
mp 1087 11997 12078
intro 12079
mp 672 2635 12080
intro 12081
gen 12082
mp 1238 2635 12083
intro 12084
dne 12085
intro 12086
intro 12087
gen 12088
gen 12089
gen 12090
mp 1244 11996 12091
intro 12092
spec 11443 1 11444
= 3894 1298
imp 12095 89
all 12096
imp 12097 89
+ 1303 255
= 17 12099
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
imp 12098 12104
imp 12105 89
imp 12106 89
imp 1530 12107
imp 12108 89
imp 12109 89
imp 387 12110
imp 12111 89
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
= 3809 1298
imp 12119 89
all 12120
imp 12121 89
+ 1303 3807
= 17 12123
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
imp 12122 12128
imp 12129 89
imp 12130 89
imp 1530 12131
imp 12132 89
imp 12133 89
imp 387 12134
imp 12135 89
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
* 479 142
s 12143
+ 12144 1
= 12145 2741
imp 12146 89
all 12147
imp 12148 89
+ 2746 12143
= 17 12150
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
imp 12149 12155
imp 12156 89
imp 12157 89
imp 10392 12158
imp 12159 89
imp 12160 89
imp 387 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
imp 10403 9672
imp 12169 12170
= 254 2968
imp 12172 89
all 12173
imp 12174 89
+ 2973 142
= 17 12176
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
imp 12175 12181
imp 12182 89
imp 12183 89
imp 10600 12184
imp 12185 89
imp 12186 89
imp 387 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
all 12193
imp 12194 89
imp 10611 119
imp 12195 12196
all 12197
spec 2634 142 2636
spec 12198 668 12199
spec 12171 17 12200
= 12145 2644
imp 12202 89
all 12203
imp 12204 89
+ 2649 12143
= 17 12206
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
imp 12205 12211
imp 12212 89
imp 12213 89
imp 2642 12214
imp 12215 89
imp 12216 89
imp 387 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
+ 1511 479
= 184 12226
imp 12227 89
all 12228
imp 12229 89
imp 12230 2120
all 12231
all 12232
+ 1001 255
s 12234
* 12235 5
s 12236
= 3859 12237
imp 12238 89
all 12239
imp 12240 89
* 1 12237
+ 12242 3857
= 17 12243
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 12241 12248
imp 12249 89
imp 12250 89
imp 12233 12251
imp 12252 89
imp 12253 89
imp 387 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
imp 2336 12262
imp 5757 2530
all 12264
all 12265
s 7886
+ 12267 1
= 12268 5764
imp 12269 89
all 12270
imp 12271 89
+ 5769 7886
= 17 12273
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
imp 12272 12278
imp 12279 89
imp 12280 89
imp 12266 12281
imp 12282 89
imp 12283 89
imp 387 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
imp 3848 12292
all 12293
= 8161 2741
imp 12295 89
all 12296
imp 12297 89
+ 2746 392
= 17 12299
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
imp 12298 12304
imp 12305 89
imp 12306 89
imp 11413 12307
imp 12308 89
imp 12309 89
imp 387 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 5834 2605
all 12319
all 12320
imp 12321 5855
imp 12322 89
imp 12323 89
imp 387 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
imp 3932 12332
all 12333
all 12334
imp 11610 12335
spec 4006 255 4007
spec 12336 127 12337
mp 12318 12338 2635
spec 12294 5 12339
spec 12263 1 12340
mp 3806 12341 2635
subst 12225 831 142 2635 12342
mp 12142 12201 12343
mp 12118 12344 2635
= 668 668
= 1428 1776
imp 12347 89
spec 12348 1 2635
mp 12346 12349 6872
intro 12350
subst 1287 668 17 12345 12351
mp 1802 2635 12352
intro 12353
gen 12354
mp 11407 12094 12355
intro 12356
dne 12357
mp 672 2635 12358
intro 12359
gen 12360
mp 146 2635 12361
intro 12362
dne 12363
intro 12364
intro 12365
intro 12366
gen 12367
gen 12368
gen 12369
gen 12370
gen 12371
mp 1232 12093 12372
intro 12373
imp 478 1115
all 12375
all 12376
imp 12377 515
imp 12378 89
imp 12379 89
imp 387 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
+ 531 474
= 184 12389
imp 12390 89
all 12391
imp 12392 89
imp 12393 1115
all 12394
all 12395
+ 392 253
s 12397
* 12398 5
s 12399
= 1140 12400
imp 12401 89
all 12402
imp 12403 89
* 1 12400
+ 12405 1138
= 17 12406
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 12404 12411
imp 12412 89
imp 12413 89
imp 12396 12414
imp 12415 89
imp 12416 89
imp 387 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12388 12425
all 12426
imp 1171 12427
all 12428
imp 391 547
all 12430
all 12431
imp 12432 429
imp 12433 89
imp 12434 89
imp 387 12435
imp 12436 89
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
+ 479 0
= 184 12444
imp 12445 89
all 12446
imp 12447 89
imp 12448 547
all 12449
all 12450
+ 255 0
s 12452
* 12453 5
s 12454
= 5697 12455
imp 12456 89
all 12457
imp 12458 89
* 1 12455
+ 12460 1870
= 17 12461
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
imp 12459 12466
imp 12467 89
imp 12468 89
imp 12451 12469
imp 12470 89
imp 12471 89
imp 387 12472
imp 12473 89
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
all 12478
imp 12479 89
imp 12443 12480
all 12481
ind 1171
+ 531 0
= 184 12484
imp 12485 89
all 12486
imp 12487 89
imp 12488 1115
all 12489
all 12490
+ 392 0
s 12492
* 12493 5
s 12494
= 416 12495
imp 12496 89
all 12497
imp 12498 89
* 1 12495
+ 12500 127
= 17 12501
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 12499 12506
imp 12507 89
imp 12508 89
imp 12491 12509
imp 12510 89
imp 12511 89
imp 387 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
= 1 69
imp 391 1115
all 12522
all 12523
imp 12524 429
imp 12525 89
imp 12526 89
imp 387 12527
imp 12528 89
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 12535 441
spec 443 127 2635
spec 12536 1 12537
mp 12443 12538 2635
subst 4047 1 51 12539 4056
spec 53 5 2635
subst 7080 51 1 12540 12541
refl 59
law 12543
subst 12521 59 5 12542 12544
imp 867 1115
all 12546
all 12547
= 3894 2644
imp 12549 89
all 12550
imp 12551 89
+ 2649 255
= 17 12553
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
imp 12552 12558
imp 12559 89
imp 12560 89
imp 12548 12561
imp 12562 89
imp 12563 89
imp 387 12564
imp 12565 89
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
+ 17 0
= 1 7552
add0 17
law 12575
refl 12573
law 12577
subst 12574 12573 17 12576 12578
subst 12572 17 12573 12579 2635
subst 12520 5 59 12545 12580
intro 12581
gen 12582
mp 12482 12483 12583
= 5 8266
imp 12585 89
imp 1279 12586
imp 12587 89
imp 12588 89
all 12589
= 184 1296
imp 12591 89
all 12592
imp 12593 89
imp 12594 1265
all 12595
all 12596
s 256
* 12598 5
s 12599
= 416 12600
imp 12601 89
all 12602
imp 12603 89
* 1 12600
+ 12605 127
= 17 12606
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
imp 12604 12611
imp 12612 89
imp 12613 89
imp 12597 12614
imp 12615 89
imp 12616 89
imp 387 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
= 5 8899
imp 12626 89
imp 11845 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 12625 12632
imp 478 1527
all 12634
all 12635
imp 12636 515
imp 12637 89
imp 12638 89
imp 387 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
= 5 8892
imp 12648 89
imp 2336 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12647 12654
all 12655
spec 588 142 2635
spec 12656 5 12657
spec 12633 1 12658
mp 12388 12659 2635
+ 1001 1296
= 184 12661
imp 12662 89
all 12663
imp 12664 89
imp 12665 1265
all 12666
all 12667
* 392 142
s 12669
+ 12670 1
+ 479 256
s 12672
* 12673 5
s 12674
= 12671 12675
imp 12676 89
all 12677
imp 12678 89
* 1 12675
+ 12680 12669
= 17 12681
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 12679 12686
imp 12687 89
imp 12688 89
imp 12668 12689
imp 12690 89
imp 12691 89
imp 387 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
+ 1249 2451
= 184 12701
imp 12702 89
all 12703
imp 12704 89
imp 12705 1527
all 12706
all 12707
s 12389
* 12709 5
s 12710
= 416 12711
imp 12712 89
all 12713
imp 12714 89
* 1 12711
+ 12716 127
= 17 12717
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 12715 12722
imp 12723 89
imp 12724 89
imp 12708 12725
imp 12726 89
imp 12727 89
imp 387 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
* 668 255
* 1776 392
= 12738 1
* 127 8266
* 142 393
= 12741 1428
subst 1622 5 8266 2635 4044
refl 12740
law 12744
subst 12742 8266 5 12743 12745
* 1 1051
= 1 12741
= 12741 1
* 578 255
spec 5987 255 5988
= 12738 8899
refl 12737
law 12753
subst 12752 668 578 5993 12754
= 1 12738
spec 6000 255 6006
subst 12756 12737 12740 12757 12754
subst 12749 12737 12750 12755 12758
subst 12749 12750 12747 12751 12759
subst 12748 12740 12747 12760 12745
subst 12739 12750 12747 12751 12755
subst 12739 12747 12740 12761 12762
subst 12739 12740 163 12746 12763
imp 867 1527
all 12765
all 12766
* 12143 1001
s 12768
+ 12769 1
= 12770 2644
imp 12771 89
all 12772
imp 12773 89
+ 2649 12768
= 17 12775
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
imp 12774 12780
imp 12781 89
imp 12782 89
imp 12767 12783
imp 12784 89
imp 12785 89
imp 387 12786
imp 12787 89
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
s 148
+ 142 183
+ 255 127
s 12797
= 12798 1
+ 51 9557
+ 255 276
= 1 12801
= 12801 1
+ 51 17
+ 142 12804
+ 51 127
+ 255 12806
= 12807 1
+ 51 148
+ 51 12797
= 12810 445
spec 9004 17 9005
refl 12809
law 12813
subst 12811 148 9557 12812 12814
+ 255 445
+ 51 1344
= 12816 12817
spec 9249 51 9250
spec 12818 17 12819
subst 12808 12809 12800 12815 12820
= 12801 1344
= 276 1
+ 17 51
spec 9293 51 9294
+ 127 51
= 1 12826
= 12826 1
s 12573
s 7552
= 12830 208
refl 12829
law 12832
subst 12831 12573 17 12576 12833
addS 17 0
law 12835
subst 12828 12829 183 12834 12836
refl 12824
law 12838
subst 12827 12824 183 12837 12839
subst 12823 12824 12804 12825 12840
refl 12796
law 12842
subst 12822 183 12804 12841 12843
subst 12803 12805 12800 12821 12844
subst 12802 12796 12800 12845 12843
+ 9557 51
+ 127 255
+ 12848 51
= 12849 1
+ 51 142
+ 17 12851
+ 127 445
+ 51 128
= 12853 12854
+ 142 8
+ 5 143
= 12856 12857
all 12858
spec 34 17 2635
spec 12859 51 12860
spec 12855 142 12861
+ 142 51
+ 17 12863
+ 255 51
+ 127 12865
= 12866 128
spec 9004 51 9005
refl 12864
law 12869
subst 12867 12863 12851 12868 12870
+ 12848 1
+ 127 1344
= 12872 12873
= 9773 12856
all 12875
spec 23 17 2635
spec 12876 142 12877
spec 12874 51 12878
subst 12850 12864 12852 12871 12879
subst 12850 12852 12800 12862 12880
s 9557
= 1 12849
+ 9557 0
s 12884
+ 12848 0
s 12886
= 12887 208
add0 9557
law 12889
refl 12885
law 12891
subst 12888 12884 9557 12890 12892
addS 9557 0
law 12894
subst 12850 12885 12882 12893 12895
refl 12847
law 12897
subst 12883 12847 12882 12896 12898
= 12798 208
refl 12795
law 12901
subst 12900 148 9557 12812 12902
subst 12799 12882 12847 12899 12903
subst 12799 12847 12800 12881 12904
subst 12799 12800 12796 12846 12905
imp 2447 1265
all 12907
all 12908
imp 12909 3822
imp 12910 89
imp 12911 89
imp 387 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 2513 1527
all 12921
all 12922
imp 12923 2574
imp 12924 89
imp 12925 89
imp 387 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
s 2509
= 184 12935
imp 12936 89
all 12937
imp 12938 89
imp 12939 1527
all 12940
all 12941
s 9373
+ 12943 1
s 2534
* 12945 5
s 12946
= 12944 12947
imp 12948 89
all 12949
imp 12950 89
* 1 12947
+ 12952 9373
= 17 12953
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 12951 12958
imp 12959 89
imp 12960 89
imp 12942 12961
imp 12962 89
imp 12963 89
imp 387 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 12934 12972
imp 478 2120
all 12974
all 12975
= 11744 501
imp 12977 89
all 12978
imp 12979 89
+ 506 11742
= 17 12981
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
imp 12980 12986
imp 12987 89
imp 12988 89
imp 12976 12989
imp 12990 89
imp 12991 89
imp 387 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 11440 13000
all 13001
spec 1080 255 2635
spec 13002 148 13003
spec 12973 668 13004
= 3859 2536
imp 13006 89
all 13007
imp 13008 89
+ 2541 3857
= 17 13010
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
imp 13009 13015
imp 13016 89
imp 13017 89
imp 12923 13018
imp 13019 89
imp 13020 89
imp 387 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
imp 11845 13029
spec 13030 1 2635
mp 1279 13031 2635
mp 12920 13005 13032
subst 12794 12795 12796 12906 13033
subst 12736 12737 163 12764 13034
intro 13035
mp 12585 2635 2635
intro 13037
intro 13038
mp 12587 2635 13039
intro 13040
dne 13041
mp 12585 13036 13042
intro 13043
mp 1279 2635 2635
intro 13045
intro 13046
mp 12587 2635 13047
intro 13048
dne 13049
mp 1279 13044 13050
intro 13051
mp 12588 13052 2635
mp 12700 2635 13053
intro 13054
gen 13055
mp 12590 12660 13056
intro 13057
dne 13058
intro 13059
gen 13060
intro 13061
gen 13062
mp 12429 12584 13063
intro 13064
gen 13065
gen 13066
gen 13067
mp 1176 12374 13068
intro 13069
= 5999 17
spec 9750 59 2635
* 255 69
= 13073 1
* 6809 5
= 13075 1
= 13075 64
refl 5998
law 13078
subst 13077 1776 127 2635 13079
subst 13076 668 17 2635 13080
= 1 13075
* 255 70
= 6810 13083
* 6818 1
* 392 59
= 13085 13086
all 13087
spec 86 142 2635
spec 13088 5 13089
spec 13084 1 13090
subst 13082 5998 5999 13091 13079
subst 13074 5998 17 13081 13092
mp 13071 13072 13093
intro 13094
mp 9752 2635 13095
intro 13096
gen 13097
mp 671 2635 13098
intro 13099
dne 13100
mp 9718 2635 13101
intro 13102
gen 13103
mp 671 2635 13104
intro 13105
dne 13106
intro 13107
intro 13108
gen 13109
gen 13110
gen 13111
mp 1099 13070 13112
intro 13113
imp 526 89
all 13115
imp 13116 89
imp 1084 13117
all 13118
imp 440 89
all 13120
imp 13121 89
ind 1084
spec 13120 51 2635
spec 650 1 2635
mp 650 13124 13125
intro 13126
mp 13122 13123 13127
imp 12594 547
all 13129
all 13130
imp 13131 12614
imp 13132 89
imp 13133 89
imp 387 13134
imp 13135 89
imp 13136 89
all 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
spec 13143 1379 2635
s 6655
+ 13147 1
= 13148 12600
imp 13149 89
all 13150
imp 13151 89
+ 12605 6655
= 17 13153
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 13152 13158
imp 13159 89
imp 13160 89
imp 13131 13161
imp 13162 89
imp 13163 89
imp 387 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 577 13172
s 8941
+ 13174 1
= 13175 501
imp 13176 89
all 13177
imp 13178 89
+ 506 8941
= 17 13180
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
imp 13179 13185
imp 13186 89
imp 13187 89
imp 12377 13188
imp 13189 89
imp 13190 89
imp 387 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 1129 13199
all 13200
spec 1080 17 2635
spec 13201 5 13202
spec 13173 1 13203
mp 1050 13204 2635
mp 1077 13146 13205
intro 13206
mp 13145 2635 13207
intro 13208
gen 13209
mp 1083 2635 13210
intro 13211
dne 13212
intro 13213
gen 13214
mp 13119 13128 13215
gen 13216
mp 1086 13114 13217
intro 13218
s 6669
+ 13220 1
= 13221 12600
imp 13222 89
all 13223
imp 13224 89
+ 12605 6669
= 17 13226
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 13225 13231
imp 13232 89
imp 13233 89
imp 13131 13234
imp 13235 89
imp 13236 89
imp 387 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
imp 11517 1115
all 13246
all 13247
s 6767
+ 13249 1
= 13250 11525
imp 13251 89
all 13252
imp 13253 89
+ 11530 6767
= 17 13255
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
imp 13254 13260
imp 13261 89
imp 13262 89
imp 13248 13263
imp 13264 89
imp 13265 89
imp 387 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
= 7 752
imp 13275 89
all 13276
imp 13277 89
* 1 752
+ 13279 5
= 392 13280
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
imp 13278 13285
imp 13286 89
imp 13287 322
imp 11517 13288
all 13289
all 13290
imp 13291 89
imp 13262 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
all 13298
= 416 11571
imp 13300 89
all 13301
imp 13302 89
+ 11576 127
= 17 13304
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
imp 13303 13309
imp 13310 89
imp 882 322
imp 11562 13312
all 13313
all 13314
imp 13315 89
imp 13311 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
= 1001 970
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 968 13329
imp 13330 89
imp 13331 322
imp 962 13332
all 13333
all 13334
imp 13335 89
imp 958 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
all 13344
all 13345
spec 993 5 2635
spec 13346 1 13347
spec 991 276 13348
spec 13324 1993 13349
imp 11562 1265
all 13351
all 13352
* 392 531
s 13354
+ 13355 1
= 13356 11571
imp 13357 89
all 13358
imp 13359 89
+ 11576 13354
= 17 13361
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
imp 13360 13366
imp 13367 89
imp 13368 89
imp 13353 13369
imp 13370 89
imp 13371 89
imp 387 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
all 13378
imp 13379 89
imp 11621 1527
all 13381
all 13382
* 479 1001
s 13384
+ 13385 1
= 13386 11627
imp 13387 89
all 13388
imp 13389 89
+ 11632 13384
= 17 13391
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
imp 13390 13396
imp 13397 89
imp 13398 89
imp 13383 13399
imp 13400 89
imp 13401 89
imp 387 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
= 127 380
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
imp 378 13415
imp 13416 89
= 255 315
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
imp 313 13422
imp 13423 89
= 255 1257
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 1256 13429
imp 13430 89
imp 13424 13431
imp 11562 13432
all 13433
all 13434
= 127 13361
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
imp 13360 13440
imp 13441 89
imp 13442 89
imp 13435 13443
imp 13444 89
imp 13445 89
imp 13417 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
spec 13408 5 2635
spec 13449 1 2635
* 51 127
s 13454
= 372 13455
imp 13456 89
all 13457
imp 13458 89
* 1 13455
+ 13460 51
= 142 13461
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
imp 13459 13466
imp 13467 89
= 445 474
imp 13469 89
all 13470
imp 13471 89
= 445 1296
imp 13473 89
all 13474
imp 13475 89
* 51 142
s 13477
= 7 13478
imp 13479 89
all 13480
imp 13481 89
* 1 13478
+ 13483 5
= 255 13484
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
imp 13482 13489
imp 13490 89
* 51 17
s 13492
= 7 13493
imp 13494 89
all 13495
imp 13496 89
* 1 13493
+ 13498 5
= 127 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13497 13504
imp 13505 89
imp 13491 13506
imp 13476 13507
spec 13290 0 2635
spec 13508 51 13509
spec 449 255 2635
mp 13472 13510 13511
mp 13468 13512 2635
mp 387 2635 13513
= 5 479
imp 13515 89
* 396 255
s 13517
= 1102 13518
imp 13519 89
all 13520
imp 13521 89
* 1 13518
+ 13523 1100
= 392 13524
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 13522 13529
imp 13530 89
+ 396 1
= 13532 2451
imp 13533 89
all 13534
imp 13535 89
s 276
+ 13537 1
= 13538 2966
imp 13539 89
all 13540
imp 13541 89
* 13537 392
s 13543
= 7 13544
imp 13545 89
all 13546
imp 13547 89
* 1 13544
+ 13549 5
= 479 13550
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
imp 13548 13555
imp 13556 89
* 13537 142
s 13558
= 7 13559
imp 13560 89
all 13561
imp 13562 89
* 1 13559
+ 13564 5
= 255 13565
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
imp 13563 13570
imp 13571 89
imp 13557 13572
imp 13542 13573
imp 977 13287
imp 11621 13575
all 13576
spec 13577 6 2635
spec 13574 9266 13578
= 13538 6
imp 13580 89
all 13581
imp 13582 89
imp 7157 13583
spec 190 6 2635
spec 13584 479 13585
mp 1180 13586 2635
mp 13536 13579 13587
* 276 392
s 13589
= 7 13590
imp 13591 89
all 13592
imp 13593 89
* 1 13590
+ 13595 5
= 479 13596
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
imp 13594 13601
imp 13602 89
= 1252 13544
imp 13604 89
all 13605
imp 13606 89
+ 13549 1250
= 479 13608
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
imp 13607 13613
imp 13614 89
imp 13603 13615
imp 7885 13616
* 396 479
s 13618
= 1514 13619
imp 13620 89
all 13621
imp 13622 89
* 1 13619
+ 13624 1512
= 531 13625
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
imp 13623 13630
imp 13631 89
imp 977 13632
imp 2736 13633
all 13634
spec 13635 5 2635
spec 13617 1 13636
mp 1180 13637 2635
all 13577
imp 11664 1011
all 13640
all 13641
= 416 2966
imp 13643 89
all 13644
imp 13645 89
imp 363 13603
imp 13646 13647
imp 13642 13648
= 184 3094
imp 13650 89
all 13651
imp 13652 89
* 183 1001
s 13654
= 7 13655
imp 13656 89
all 13657
imp 13658 89
* 1 13655
+ 13660 5
= 1249 13661
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
imp 13659 13666
imp 13667 89
imp 13668 977
imp 13653 13669
all 13670
all 13671
imp 13287 977
imp 11621 13673
imp 13672 13674
all 13675
* 183 1249
s 13677
= 7 13678
imp 13679 89
all 13680
imp 13681 89
* 1 13678
+ 13683 5
= 1511 13684
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
imp 13682 13689
imp 13690 89
imp 13691 1010
imp 867 13692
all 13693
all 13694
imp 882 1010
imp 1018 13696
imp 13695 13697
all 13698
all 13699
* 183 1511
s 13701
= 7 13702
imp 13703 89
all 13704
imp 13705 89
* 1 13702
+ 13707 5
= 2104 13708
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 13706 13713
imp 13714 89
= 1249 875
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
imp 873 13720
imp 13721 89
imp 13715 13722
imp 867 13723
all 13724
all 13725
= 531 923
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
imp 921 13731
imp 13732 89
imp 13733 13668
imp 1018 13734
imp 13726 13735
all 13736
all 13737
all 13738
* 183 2104
s 13740
= 7 13741
imp 13742 89
all 13743
imp 13744 89
* 1 13741
+ 13746 5
= 2514 13747
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
imp 13745 13752
imp 13753 89
imp 13754 882
imp 867 13755
all 13756
all 13757
imp 1025 13691
imp 1018 13759
imp 13758 13760
all 13761
all 13762
all 13763
all 13764
= 2589 1003
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 1000 13770
imp 13771 89
imp 13772 882
imp 867 13773
all 13774
all 13775
= 2104 875
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
imp 873 13781
imp 13782 89
imp 1025 13783
imp 1018 13784
imp 13776 13785
all 13786
all 13787
all 13788
all 13789
all 13790
spec 1034 255 2635
spec 13791 142 13792
spec 13765 127 13793
spec 13739 17 13794
spec 13700 1296 13795
spec 13676 5 13796
spec 13649 1 13797
mp 13639 13798 2635
mp 11517 13799 2635
mp 322 13800 2635
mp 13287 13638 13801
mp 13531 13588 13802
intro 13803
= 25 531
imp 13805 89
all 13806
imp 13807 89
imp 1886 7157
imp 136 13809
spec 225 5 2635
spec 13810 479 13811
= 416 6
imp 13813 89
all 13814
imp 13815 89
imp 13816 136
spec 682 5 2635
spec 13817 479 13818
mp 11517 13819 2635
mp 13808 13812 13820
mp 13516 13821 2635
mp 1180 13804 13822
mp 1114 2635 13823
intro 13824
* 17 1249
s 13826
+ 13827 1
s 6
* 13829 142
s 13830
= 13828 13831
imp 13832 89
all 13833
imp 13834 89
* 1 13831
+ 13836 13826
= 255 13837
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 13835 13842
imp 13843 89
subst 1622 5 479 2635 4044
* 11668 142
s 13846
= 1252 13847
imp 13848 89
all 13849
imp 13850 89
* 1 13847
+ 13852 1250
= 255 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 13851 13858
imp 13859 89
* 2451 127
s 13861
= 7 13862
imp 13863 89
all 13864
imp 13865 89
* 1 13862
+ 13867 5
= 142 13868
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
imp 13866 13873
imp 13874 89
= 2418 13862
imp 13876 89
all 13877
imp 13878 89
+ 13867 479
= 142 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 13879 13885
imp 13886 89
* 2966 142
s 13888
= 2452 13889
imp 13890 89
all 13891
imp 13892 89
* 1 13889
+ 13894 531
= 255 13895
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
imp 13893 13900
imp 13901 89
= 7 13889
imp 13903 89
all 13904
imp 13905 89
+ 13894 5
= 255 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 13906 13912
imp 13913 89
imp 13914 8206
imp 13902 13915
* 2806 255
s 13917
= 184 13918
imp 13919 89
all 13920
imp 13921 89
* 1 13918
+ 13923 17
= 392 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13922 13929
imp 13930 89
= 7 13918
imp 13932 89
all 13933
imp 13934 89
+ 13923 5
= 392 13936
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13935 13941
imp 13942 89
imp 13943 119
imp 13931 13944
all 13945
= 184 13590
imp 13947 89
all 13948
imp 13949 89
+ 13595 17
= 479 13951
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
imp 13950 13956
imp 13957 89
imp 13603 119
imp 13958 13959
all 13960
all 13961
= 531 344
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
imp 342 13967
imp 13968 89
= 531 356
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
imp 355 13974
imp 13975 89
imp 13976 119
imp 13969 13977
all 13978
all 13979
all 13980
spec 369 127 2635
spec 13981 17 13982
spec 13962 479 13983
spec 13946 392 13984
spec 13916 1 13985
* 2451 255
s 13987
= 2418 13988
imp 13989 89
all 13990
imp 13991 89
* 1 13988
+ 13993 479
= 392 13994
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 13992 13999
imp 14000 89
= 2452 2451
imp 14002 89
all 14003
imp 14004 89
+ 2966 1
= 14006 2966
imp 14007 89
all 14008
imp 14009 89
* 2966 392
s 14011
= 7 14012
imp 14013 89
all 14014
imp 14015 89
* 1 14012
+ 14017 5
= 479 14018
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
imp 14016 14023
imp 14024 89
imp 14025 13914
imp 14010 14026
spec 13577 479 2635
spec 14027 392 14028
spec 107 1296 2635
mp 14005 14029 14030
mp 14001 14031 2635
mp 13887 13986 14032
= 184 796
imp 14034 89
all 14035
imp 14036 89
* 1 796
+ 14038 17
= 255 14039
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 14037 14044
imp 14045 89
subst 14046 5 479 2635 2635
mp 13875 14033 14047
subst 13860 392 1 14048 2635
subst 13844 479 5 13845 14049
mp 1114 2635 14050
intro 14051
mp 13516 13825 14052
intro 14053
dne 14054
intro 14055
intro 14056
gen 14057
gen 14058
mp 13248 2635 14059
mp 13262 14060 2635
intro 14061
mp 13265 13514 14062
intro 14063
mp 13268 13453 14064
intro 14065
mp 13451 13452 14066
intro 14067
intro 14068
mp 13291 2635 2635
intro 14070
intro 14071
mp 13293 2635 14072
intro 14073
dne 14074
mp 13291 14069 14075
intro 14076
mp 13262 2635 2635
intro 14078
intro 14079
mp 13293 2635 14080
intro 14081
dne 14082
mp 13262 14077 14083
intro 14084
mp 13294 14085 2635
mp 13410 2635 14086
intro 14087
gen 14088
mp 13296 2635 14089
intro 14090
dne 14091
mp 13380 2635 14092
intro 14093
gen 14094
mp 13299 13350 14095
intro 14096
dne 14097
intro 14098
mp 958 2635 2635
intro 14100
intro 14101
mp 1040 2635 14102
intro 14103
dne 14104
mp 958 14099 14105
intro 14106
mp 1038 2635 2635
intro 14108
intro 14109
mp 1040 2635 14110
intro 14111
dne 14112
mp 1038 14107 14113
intro 14114
mp 1041 2635 2635
intro 14116
intro 14117
mp 1043 2635 14118
intro 14119
dne 14120
mp 1041 14115 14121
intro 14122
mp 387 2635 2635
intro 14124
intro 14125
mp 1043 2635 14126
intro 14127
dne 14128
mp 387 14123 14129
intro 14130
mp 1044 14131 2635
mp 13274 2635 14132
intro 14133
gen 14134
mp 1046 2635 14135
intro 14136
dne 14137
mp 13245 2635 14138
intro 14139
gen 14140
mp 1049 2635 14141
intro 14142
dne 14143
intro 14144
gen 14145
gen 14146
gen 14147
mp 1081 13219 14148
intro 14149
* 276 479
s 14151
= 7 14152
imp 14153 89
all 14154
imp 14155 89
* 1 14152
+ 14157 5
= 531 14158
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 14156 14163
imp 14164 89
imp 14165 89
all 14166
imp 1010 89
all 14168
imp 14169 89
= 1249 315
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
imp 313 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
all 14180
spec 472 392 2635
spec 14181 255 14182
spec 14170 5 14183
= 184 14152
imp 14185 89
all 14186
imp 14187 89
+ 14157 17
= 531 14189
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
imp 14188 14194
imp 14195 89
* 253 531
s 14197
= 7 14198
imp 14199 89
all 14200
imp 14201 89
* 1 14198
+ 14203 5
= 1001 14204
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
imp 14202 14209
imp 14210 89
= 184 755
imp 14212 89
all 14213
imp 14214 89
* 1 755
+ 14216 17
= 392 14217
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
imp 14215 14222
imp 14223 89
= 7 755
imp 14225 89
all 14226
imp 14227 89
+ 14216 5
= 392 14229
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
imp 14228 14234
imp 14235 89
* 253 392
s 14237
= 184 14238
imp 14239 89
all 14240
imp 14241 89
* 1 14238
+ 14243 17
= 479 14244
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 14242 14249
imp 14250 89
= 7 14238
imp 14252 89
all 14253
imp 14254 89
+ 14243 5
= 479 14256
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
imp 14255 14261
imp 14262 89
imp 14263 119
imp 14251 14264
* 256 479
s 14266
= 184 14267
imp 14268 89
all 14269
imp 14270 89
* 1 14267
+ 14272 17
= 531 14273
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 14271 14278
imp 14279 89
= 7 14267
imp 14281 89
all 14282
imp 14283 89
+ 14272 5
= 531 14285
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
imp 14284 14290
imp 14291 89
imp 14292 119
imp 14280 14293
all 14294
* 276 531
s 14296
= 184 14297
imp 14298 89
all 14299
imp 14300 89
* 1 14297
+ 14302 17
= 1001 14303
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
imp 14301 14308
imp 14309 89
= 7 14297
imp 14311 89
all 14312
imp 14313 89
+ 14302 5
= 1001 14315
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 14314 14320
imp 14321 89
imp 14322 119
imp 14310 14323
all 14324
all 14325
= 1249 344
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
imp 342 14331
imp 14332 89
= 1249 356
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
imp 355 14338
imp 14339 89
imp 14340 119
imp 14333 14341
all 14342
all 14343
all 14344
spec 369 255 2635
spec 14345 142 14346
spec 14326 17 14347
spec 14295 1 14348
spec 14265 5 14349
= 416 142
imp 14351 89
all 14352
imp 14353 89
= 254 255
imp 14355 89
all 14356
imp 14357 89
imp 14211 14263
imp 14358 14359
imp 962 13669
all 14361
spec 14362 17 2635
spec 14360 1 14363
mp 14354 14364 2635
mp 14165 14365 2635
mp 14236 14350 14366
mp 14224 14367 2635
subst 14211 1 5 14368 2635
mp 14196 2635 14369
intro 14370
gen 14371
mp 14167 14184 14372
intro 14373
dne 14374
intro 14375
intro 14376
intro 14377
gen 14378
gen 14379
gen 14380
gen 14381
gen 14382
gen 14383
gen 14384
mp 1035 14150 14385
intro 14386
imp 739 698
imp 659 14388
all 14389
+ 255 17
+ 14391 1
= 14392 5
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
imp 14390 14397
imp 14398 89
imp 14399 89
imp 659 14400
imp 14401 89
imp 14402 89
all 14403
+ 392 127
+ 14405 1
= 14406 5
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
imp 701 14411
imp 14412 89
imp 14413 89
imp 659 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
spec 711 128 2635
spec 14419 5 14420
imp 1010 322
imp 530 14422
all 14423
all 14424
imp 14425 89
imp 601 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 977 930
imp 962 14435
all 14436
all 14437
imp 14438 89
all 14439
imp 10570 698
imp 659 14441
all 14442
imp 1010 930
imp 530 14444
all 14445
all 14446
imp 14447 89
all 14448
imp 14449 89
imp 8075 14450
imp 14443 14451
imp 659 14452
imp 13668 930
imp 867 14454
all 14455
all 14456
imp 14457 89
all 14458
imp 14459 89
imp 10685 14460
imp 701 14461
imp 659 14462
all 14463
= 2670 5
imp 14465 89
all 14466
imp 14467 89
= 1511 875
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 873 14473
imp 14474 89
imp 14475 930
imp 867 14476
all 14477
all 14478
imp 14479 89
all 14480
imp 14481 89
imp 14468 14482
imp 701 14483
imp 659 14484
all 14485
all 14486
spec 943 142 2635
spec 14487 127 14488
spec 14464 17 14489
spec 14453 1 14490
mp 659 14491 2635
mp 14390 14492 2635
= 1344 14391
imp 14494 89
all 14495
imp 14496 89
= 1503 14405
imp 14498 89
all 14499
imp 14500 89
imp 14410 8075
imp 14501 14502
imp 123 10685
imp 10649 14504
all 14505
spec 140 142 2635
spec 14506 9638 14507
spec 14503 1 14508
= 9638 9638
spec 14495 5 2635
refl 9638
law 14512
mp 14510 14511 14513
intro 14514
mp 14497 14509 14515
mp 14396 14516 2635
mp 9863 14493 14517
imp 13668 322
imp 1180 14519
all 14520
all 14521
imp 14522 89
imp 3906 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
* 256 127
s 14532
= 254 14533
imp 14534 89
all 14535
imp 14536 89
* 1 14533
+ 14538 142
= 5 14539
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 14537 14544
imp 14545 89
= 142 13280
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
imp 13278 14551
imp 14552 89
= 127 13280
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
imp 13278 14558
imp 14559 89
imp 14553 14560
imp 530 14561
all 14562
all 14563
imp 14564 89
imp 14546 14565
imp 14566 89
imp 14567 89
all 14568
imp 10570 787
imp 659 14570
all 14571
imp 8079 853
imp 659 14573
all 14574
* 474 142
s 14576
= 184 14577
imp 14578 89
all 14579
imp 14580 89
* 1 14577
+ 14582 17
= 5 14583
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
imp 14581 14588
imp 14589 89
= 255 875
imp 14591 89
all 14592
imp 14593 89
imp 14594 89
imp 873 14595
imp 14596 89
imp 14597 889
imp 1180 14598
all 14599
all 14600
imp 14601 89
imp 14590 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
imp 694 14607
imp 14575 14608
imp 849 14609
imp 694 743
imp 659 14611
all 14612
= 5 14217
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
imp 14215 14618
imp 14619 89
= 392 970
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 968 14625
imp 14626 89
= 127 970
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
imp 968 14632
imp 14633 89
imp 14627 14634
imp 867 14635
all 14636
all 14637
imp 14638 89
imp 14620 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 739 14644
imp 14613 14645
imp 735 14646
all 14647
spec 905 1 2635
spec 904 5 14649
spec 14648 127 14650
spec 14610 17 14651
mp 655 14652 2635
mp 14572 14653 2635
= 14406 17
imp 14655 89
all 14656
imp 14657 89
= 128 14405
imp 14659 89
all 14660
imp 14661 89
+ 479 142
= 143 14663
imp 14664 89
all 14665
imp 14666 89
+ 14663 1
= 14668 5
imp 14669 89
all 14670
imp 14671 89
imp 14672 915
imp 14667 14673
imp 123 9863
imp 9792 14675
all 14676
spec 140 17 2635
spec 14677 14391 14678
spec 14674 5 14679
+ 17 255
= 14681 14391
spec 14660 255 2635
spec 9293 255 9294
mp 14682 14683 14684
intro 14685
mp 14662 14680 14686
mp 14658 14687 2635
mp 132 14654 14688
= 8161 1298
imp 14690 89
all 14691
imp 14692 89
+ 1303 392
= 17 14694
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
imp 14693 14699
imp 14700 89
imp 13691 322
imp 1292 14702
all 14703
all 14704
imp 14705 89
imp 14701 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
spec 14712 1 2635
imp 1010 14560
imp 530 14716
all 14717
all 14718
imp 14719 89
imp 14546 14720
imp 14721 89
spec 14526 17 2635
mp 14546 2635 2635
= 255 13596
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
imp 13594 14729
imp 14730 89
= 142 13596
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 13594 14736
imp 14737 89
imp 14731 14738
imp 7860 14739
= 255 970
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
imp 968 14745
imp 14746 89
imp 14627 14747
imp 1292 14748
all 14749
spec 14750 5 2635
spec 14740 1 14751
mp 530 14752 2635
* 276 1001
s 14754
= 7 14755
imp 14756 89
all 14757
imp 14758 89
* 1 14755
+ 14760 5
= 1249 14761
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
imp 14759 14766
imp 14767 89
imp 14768 14731
imp 7860 14769
imp 13691 14627
imp 1292 14771
all 14772
spec 14773 5 2635
spec 14770 1 14774
mp 530 14775 2635
mp 1010 14776 2635
mp 14553 14753 14777
intro 14778
intro 14779
gen 14780
gen 14781
mp 14719 14724 14782
intro 14783
mp 14722 14723 14784
intro 14785
mp 14528 14715 14786
intro 14787
intro 14788
mp 14564 2635 2635
intro 14790
intro 14791
mp 14566 2635 14792
intro 14793
dne 14794
mp 14564 14789 14795
intro 14796
intro 14724
intro 14798
mp 14566 2635 14799
intro 14800
dne 14801
mp 14546 14797 14802
intro 14803
mp 14567 14804 2635
mp 14714 2635 14805
intro 14806
gen 14807
mp 14569 14689 14808
intro 14809
dne 14810
mp 14531 2635 14811
intro 14812
gen 14813
mp 14440 14518 14814
intro 14815
dne 14816
intro 14817
mp 14396 2635 2635
intro 14819
intro 14820
mp 14398 2635 14821
intro 14822
dne 14823
mp 14396 14818 14824
intro 14825
mp 14390 2635 2635
intro 14827
intro 14828
mp 14398 2635 14829
intro 14830
dne 14831
mp 14390 14826 14832
intro 14833
mp 14399 2635 2635
intro 14835
intro 14836
mp 14401 2635 14837
intro 14838
dne 14839
mp 14399 14834 14840
intro 14841
mp 659 2635 2635
intro 14843
intro 14844
mp 14401 2635 14845
intro 14846
dne 14847
mp 659 14842 14848
intro 14849
mp 14402 14850 2635
mp 14434 2635 14851
intro 14852
gen 14853
mp 14404 14421 14854
intro 14855
dne 14856
gen 14857
gen 14858
gen 14859
gen 14860
mp 994 14387 14861
intro 14862
imp 977 14560
imp 1927 14864
all 14865
all 14866
imp 14867 89
all 14868
imp 14869 89
imp 694 14870
all 14871
spec 14871 5 2635
mp 7022 14873 7048
intro 14874
= 184 253
imp 14876 89
all 14877
imp 14878 89
imp 14879 14864
all 14880
all 14881
imp 14882 89
all 14883
imp 14884 89
imp 794 14885
imp 14871 14886
all 14887
= 2 17
imp 14889 89
all 14890
imp 14891 89
imp 391 931
all 14893
all 14894
imp 14895 89
all 14896
imp 14897 89
imp 14892 14898
ind 14871
= 0 315
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
imp 313 14905
imp 14906 89
imp 13287 14907
imp 391 14908
all 14909
all 14910
spec 14896 0 2635
= 184 17
imp 14913 89
all 14914
imp 14915 89
spec 196 5 2635
= 416 0
imp 14918 89
all 14919
imp 14920 89
imp 112 7157
imp 14921 14922
= 254 17
imp 14924 89
all 14925
imp 14926 89
imp 123 8023
imp 14927 14928
all 14929
spec 140 6 2635
spec 14930 0 14931
spec 14923 5 14932
mp 391 14933 2635
spec 112 5 2635
mp 14892 14934 14935
mp 14916 14917 14936
intro 14937
dne 14938
intro 14939
intro 14940
gen 14941
gen 14942
mp 14911 14912 14943
intro 14944
intro 14945
mp 14899 14900 14946
mp 694 2635 2635
= 184 256
imp 14949 89
all 14950
imp 14951 89
imp 1010 889
imp 14952 14953
all 14954
all 14955
imp 14956 89
all 14957
imp 14958 89
imp 13603 89
all 14960
imp 977 89
all 14962
imp 14963 89
= 1001 315
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
imp 313 14969
imp 14970 89
imp 14971 89
all 14972
imp 14973 89
all 14974
spec 472 255 2635
spec 14975 142 14976
spec 14964 5 14977
imp 13668 14634
imp 478 14979
all 14980
all 14981
imp 14982 89
all 14983
imp 14984 89
* 253 255
s 14986
= 184 14987
imp 14988 89
all 14989
imp 14990 89
* 1 14987
+ 14992 17
= 5 14993
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
imp 14991 14998
imp 14999 89
imp 14747 14634
imp 962 15001
all 15002
all 15003
imp 15004 89
imp 15000 15005
imp 15006 89
imp 15007 89
all 15008
imp 10570 1978
imp 659 15010
all 15011
* 256 392
s 15013
= 184 15014
imp 15015 89
all 15016
imp 15017 89
* 1 15014
+ 15019 17
= 5 15020
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
imp 15018 15025
imp 15026 89
= 392 1003
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 1000 15032
imp 15033 89
= 127 1003
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
imp 1000 15039
imp 15040 89
imp 15034 15041
imp 530 15042
all 15043
all 15044
imp 15045 89
imp 15027 15046
imp 15047 89
imp 15048 89
all 15049
imp 15050 89
imp 10570 15051
imp 15012 15052
imp 7211 15053
imp 694 2369
imp 659 15055
all 15056
= 5 14189
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
imp 14188 15062
imp 15063 89
= 479 13661
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
imp 13659 15069
imp 15070 89
= 127 13661
imp 15072 89
all 15073
imp 15074 89
imp 15075 89
imp 13659 15076
imp 15077 89
imp 15071 15078
imp 867 15079
all 15080
all 15081
imp 15082 89
imp 15064 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
imp 8079 15088
imp 15057 15089
imp 7240 15090
all 15091
= 531 875
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 873 15097
imp 15098 89
imp 15099 889
imp 867 15100
all 15101
all 15102
imp 15103 89
imp 863 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
imp 694 15109
imp 856 15110
imp 849 15111
all 15112
all 15113
spec 905 5 2635
spec 15114 127 15115
spec 15092 17 15116
spec 15054 1 15117
mp 735 15118 2635
= 8 479
imp 15120 89
all 15121
imp 15122 89
imp 15123 1978
imp 659 15124
spec 15125 1 2635
mp 659 15126 2635
= 143 392
imp 15128 89
all 15129
imp 15130 89
imp 9863 123
imp 7128 15132
spec 140 1 2635
spec 139 127 15134
spec 15133 255 15135
mp 739 15136 2635
mp 15131 15137 2635
mp 8079 15127 15138
intro 15139
intro 15140
gen 15141
mp 746 15119 15142
= 2097 142
imp 15144 89
all 15145
imp 15146 89
imp 14468 123
imp 13808 15148
spec 139 392 15134
spec 15149 127 15150
* 253 479
s 15152
= 7 15153
imp 15154 89
all 15155
imp 15156 89
* 1 15153
+ 15158 5
= 531 15159
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
imp 15157 15164
imp 15165 89
= 8 531
imp 15167 89
all 15168
imp 15169 89
imp 15166 15170
= 8 1001
imp 15172 89
all 15173
imp 15174 89
imp 1010 15175
all 15176
= 8 1249
imp 15178 89
all 15179
imp 15180 89
imp 14177 15181
all 15182
all 15183
spec 910 392 2635
spec 15184 255 15185
spec 15177 17 15186
spec 15171 1 15187
mp 13603 15188 2635
mp 15123 15151 15189
mp 15147 15190 2635
mp 739 15143 15191
imp 13691 15041
imp 12594 15193
all 15194
all 15195
imp 15196 89
all 15197
imp 15198 89
spec 15197 1 2635
= 5 255
imp 15201 89
= 416 479
imp 15203 89
all 15204
imp 15205 89
= 392 14315
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
imp 14314 15211
imp 15212 89
= 142 14315
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
imp 14314 15218
imp 15219 89
imp 15213 15220
imp 15206 15221
= 255 13661
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
imp 13659 15227
imp 15228 89
imp 15071 15229
imp 1180 15230
all 15231
spec 15232 5 2635
spec 15222 1 15233
mp 962 15234 2635
* 276 1249
s 15236
= 7 15237
imp 15238 89
all 15239
imp 15240 89
* 1 15237
+ 15242 5
= 1511 15243
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
imp 15241 15248
imp 15249 89
imp 15250 15213
imp 15206 15251
imp 13715 15071
imp 1180 15253
all 15254
spec 15255 5 2635
spec 15252 1 15256
mp 962 15257 2635
mp 13668 15258 2635
mp 14747 15235 15259
intro 15260
spec 13810 255 13811
spec 13817 255 13818
mp 478 15263 2635
mp 7133 15262 15264
mp 15202 15265 2635
mp 962 15261 15266
mp 14634 2635 15267
intro 15268
* 6 531
s 15270
= 184 15271
imp 15272 89
all 15273
imp 15274 89
* 1 15271
+ 15276 17
= 142 15277
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
imp 15275 15282
imp 15283 89
subst 1622 5 255 2635 4044
* 474 1001
s 15286
= 7 15287
imp 15288 89
all 15289
imp 15290 89
* 1 15287
+ 15292 5
= 1249 15293
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
imp 15291 15298
imp 15299 89
* 1296 531
s 15301
= 7 15302
imp 15303 89
all 15304
imp 15305 89
* 1 15302
+ 15307 5
= 142 15308
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
imp 15306 15313
imp 15314 89
= 254 15287
imp 15316 89
all 15317
imp 15318 89
+ 15292 142
= 1249 15320
imp 15321 89
all 15322
imp 15323 89
imp 15324 89
imp 15319 15325
imp 15326 89
* 1296 1249
s 15328
= 3894 15329
imp 15330 89
all 15331
imp 15332 89
* 1 15329
+ 15334 255
= 1511 15335
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
imp 15333 15340
imp 15341 89
= 7 15329
imp 15343 89
all 15344
imp 15345 89
+ 15334 5
= 1511 15347
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
imp 15346 15352
imp 15353 89
imp 15354 9884
imp 15342 15355
* 2451 1511
s 15357
= 184 15358
imp 15359 89
all 15360
imp 15361 89
* 1 15358
+ 15363 17
= 2104 15364
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
imp 15362 15369
imp 15370 89
= 7 15358
imp 15372 89
all 15373
imp 15374 89
+ 15363 5
= 2104 15376
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
imp 15375 15381
imp 15382 89
imp 15383 119
imp 15371 15384
all 15385
* 276 2104
s 15387
= 184 15388
imp 15389 89
all 15390
imp 15391 89
* 1 15388
+ 15393 17
= 2514 15394
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
imp 15392 15399
imp 15400 89
= 7 15388
imp 15402 89
all 15403
imp 15404 89
+ 15393 5
= 2514 15406
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
imp 15405 15411
imp 15412 89
imp 15413 119
imp 15401 15414
all 15415
all 15416
= 2589 344
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
imp 342 15422
imp 15423 89
= 2589 356
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 355 15429
imp 15430 89
imp 15431 119
imp 15424 15432
all 15433
all 15434
all 15435
spec 369 1001 2635
spec 15436 531 15437
spec 15417 255 15438
spec 15386 127 15439
spec 15356 1 15440
mp 15327 15441 2635
mp 15300 15442 2635
subst 15315 127 1 15443 2635
intro 15444
* 6 1249
s 15446
= 184 15447
imp 15448 89
all 15449
imp 15450 89
* 1 15447
+ 15452 17
= 1511 15453
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 15451 15458
imp 15459 89
refl 255
law 15461
subst 2370 255 5 15285 15462
subst 15460 5 255 15463 2635
mp 15300 15445 15464
subst 15284 255 5 15285 15465
mp 14634 2635 15466
intro 15467
mp 15202 15269 15468
intro 15469
dne 15470
intro 15471
intro 15472
gen 15473
gen 15474
mp 14982 15200 15475
intro 15476
intro 15477
mp 15004 2635 2635
intro 15479
intro 15480
mp 15006 2635 15481
intro 15482
dne 15483
mp 15004 15478 15484
intro 15485
mp 15000 2635 2635
intro 15487
intro 15488
mp 15006 2635 15489
intro 15490
dne 15491
mp 15000 15486 15492
intro 15493
mp 15007 15494 2635
mp 15199 2635 15495
intro 15496
gen 15497
mp 15009 15192 15498
intro 15499
dne 15500
mp 14985 2635 15501
intro 15502
gen 15503
mp 14961 14978 15504
intro 15505
dne 15506
mp 14959 2635 15507
intro 15508
gen 15509
mp 14869 14948 15510
intro 15511
dne 15512
intro 15513
= 25 183
imp 15515 89
all 15516
imp 15517 89
imp 201 123
imp 15518 15519
spec 139 208 15134
spec 15520 17 15521
spec 117 1 2635
mp 117 15522 15523
mp 794 15524 2635
mp 694 15514 15525
intro 15526
intro 15527
gen 15528
mp 14888 14947 15529
mp 14872 14875 15530
intro 15531
intro 15532
intro 15533
gen 15534
gen 15535
gen 15536
gen 15537
mp 944 14863 15538
intro 15539
mp 319 2635 2635
intro 15541
intro 15542
mp 321 2635 15543
intro 15544
dne 15545
+ 5 314
= 15547 142
spec 7126 314 2635
* 5 338
+ 17 15550
= 15551 1
subst 7620 142 315 2635 8209
spec 7679 314 7680
subst 15552 315 142 15553 15554
mp 15548 15549 15555
intro 15556
mp 7128 2635 15557
intro 15558
gen 15559
mp 318 15546 15560
intro 15561
dne 15562
intro 15563
gen 15564
gen 15565
gen 15566
gen 15567
mp 911 15540 15568
intro 15569
s 8153
* 15571 1
* 14987 17
s 15573
= 15572 15574
imp 15575 89
all 15576
imp 15577 89
imp 1838 15578
all 15579
imp 15580 89
all 15581
imp 219 743
imp 659 15583
all 15584
* 6 392
s 15586
* 15587 1
* 13590 17
s 15589
= 15588 15590
imp 15591 89
all 15592
imp 15593 89
imp 794 15594
all 15595
imp 15596 89
all 15597
imp 15598 89
imp 15585 15599
imp 735 15600
spec 811 17 2635
spec 15601 5 15602
mp 849 15603 2635
mp 856 15604 2635
= 416 14987
imp 15606 89
all 15607
imp 15608 89
+ 14992 127
= 5 15610
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
imp 15609 15615
imp 15616 89
imp 977 14634
imp 962 15618
all 15619
all 15620
imp 15621 89
imp 15617 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
* 338 5
s 15628
* 337 255
+ 15630 17
* 15629 15631
+ 255 15632
= 15633 344
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
imp 342 15638
imp 15639 89
* 15014 127
s 15641
* 15013 479
+ 15643 142
* 15642 15644
+ 479 15645
= 15646 875
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
imp 873 15651
imp 15652 89
imp 882 15653
imp 867 15654
all 15655
all 15656
imp 15657 89
imp 15640 15658
imp 15659 89
s 323
* 308 142
+ 15662 5
* 15661 15663
+ 142 15664
spec 15625 15665 2635
= 25 337
imp 15667 89
all 15668
imp 15669 89
imp 136 13816
spec 190 5 2635
spec 15671 308 15672
= 143 337
imp 15674 89
all 15675
imp 15676 89
imp 9863 136
imp 8067 15678
imp 123 915
imp 1329 15680
all 15681
spec 140 5 2635
spec 15682 127 15683
spec 15679 308 15684
mp 7042 15685 2635
+ 13477 1
= 15687 337
imp 15688 89
all 15689
imp 15690 89
= 143 13477
imp 15692 89
all 15693
imp 15694 89
* 51 255
= 1344 15696
imp 15697 89
all 15698
imp 15699 89
+ 15696 1
= 15701 5
imp 15702 89
all 15703
imp 15704 89
imp 15705 9863
imp 15700 15706
imp 123 8075
imp 10617 15708
all 15709
spec 140 127 2635
spec 15710 13454 15711
spec 15707 308 15712
= 127 13454
spec 9885 13454 9886
= 1 13477
spec 56 127 2635
refl 13454
law 15718
subst 15716 13454 127 15717 15719
mp 15714 15715 15720
mp 15695 15713 15721
= 143 142
imp 15723 89
all 15724
imp 15725 89
= 15701 261
imp 15727 89
all 15728
imp 15729 89
imp 9863 15730
imp 8019 15731
= 445 256
imp 15733 89
all 15734
imp 15735 89
+ 13492 1
= 15737 551
imp 15738 89
all 15739
imp 15740 89
imp 123 15741
imp 15736 15742
all 15743
= 15737 163
imp 15745 89
all 15746
imp 15747 89
imp 123 15748
imp 849 15749
all 15750
all 15751
spec 172 51 2635
spec 15752 183 15753
spec 15744 127 15754
spec 15732 127 15755
spec 449 17 2635
mp 8015 15756 15757
spec 107 127 2635
mp 15726 15758 15759
mp 15691 15722 15760
mp 15677 15686 15761
mp 15670 15673 15762
mp 342 2635 15763
* 1 15663
+ 15765 142
* 15766 309
+ 15767 5
= 15665 15768
spec 15635 15766 2635
s 826
* 15771 15631
+ 255 15772
* 1 15631
+ 15774 255
* 15775 338
+ 15776 17
= 15773 15777
* 14987 1
s 15779
* 14986 392
+ 15781 5
* 15780 15782
+ 392 15783
* 1 15782
+ 15785 392
* 15786 14987
+ 15787 5
= 15784 15788
all 15789
* 15014 1
s 15791
* 15013 17
+ 15793 5
* 15792 15794
+ 17 15795
* 1 15794
+ 15797 17
* 15798 15014
+ 15799 5
= 15796 15800
all 15801
all 15802
spec 824 308 2635
spec 15803 142 15804
spec 15790 5 15805
spec 15778 1 15806
mp 15769 15770 15807
intro 15808
mp 15637 15764 15809
intro 15810
mp 15640 2635 15811
* 869 1
= 15813 15645
imp 15814 89
all 15815
imp 15816 89
* 14152 1
= 15818 5
imp 15819 89
all 15820
imp 15821 89
+ 531 5
= 15823 14189
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
imp 14188 15828
imp 15829 89
imp 15822 15830
imp 14196 15831
+ 15781 127
* 15574 15833
= 184 14198
imp 15835 89
all 15836
imp 15837 89
+ 14203 17
= 1001 15839
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
imp 15838 15844
imp 15845 89
* 14198 1
= 15847 5
imp 15848 89
all 15849
imp 15850 89
+ 1001 5
= 15852 15839
imp 15853 89
all 15854
imp 15855 89
imp 15856 89
imp 15838 15857
imp 15858 89
imp 15851 15859
imp 15846 15860
all 15861
= 184 14755
imp 15863 89
all 15864
imp 15865 89
+ 14760 17
= 1249 15867
imp 15868 89
all 15869
imp 15870 89
imp 15871 89
imp 15866 15872
imp 15873 89
* 14755 1
= 15875 5
imp 15876 89
all 15877
imp 15878 89
+ 1249 5
= 15880 15867
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
imp 15866 15885
imp 15886 89
imp 15879 15887
imp 15874 15888
all 15889
all 15890
= 1511 344
imp 15892 89
all 15893
imp 15894 89
imp 15895 89
imp 342 15896
imp 15897 89
+ 1511 5
= 15899 344
imp 15900 89
all 15901
imp 15902 89
imp 15903 89
imp 342 15904
imp 15905 89
imp 830 15906
imp 15898 15907
all 15908
all 15909
all 15910
spec 844 392 2635
spec 15911 255 15912
spec 15891 5 15913
spec 15862 1 15914
spec 15832 15834 15915
mp 882 15916 2635
= 15813 15642
imp 15918 89
all 15919
imp 15920 89
* 474 479
s 15922
* 15923 142
s 15924
= 15818 15925
imp 15926 89
all 15927
imp 15928 89
* 15925 5
= 15818 15930
imp 15931 89
all 15932
imp 15933 89
imp 15929 15934
= 15847 17
imp 15936 89
all 15937
imp 15938 89
= 15847 69
imp 15940 89
all 15941
imp 15942 89
imp 15939 15943
all 15944
spec 679 15571 2635
spec 15945 15574 15946
spec 15935 15833 15947
* 6 479
s 15949
* 15950 1
= 15951 15925
imp 15952 89
all 15953
imp 15954 89
imp 7607 15955
spec 15956 5 2635
mp 867 15957 2635
mp 15921 15948 15958
mp 15817 15917 15959
intro 15960
intro 15961
gen 15962
gen 15963
mp 15657 15812 15964
intro 15965
mp 15660 15666 15966
intro 15967
mp 15627 2635 15968
intro 15969
gen 15970
mp 15582 15605 15971
intro 15972
dne 15973
intro 15974
intro 15975
intro 15976
gen 15977
gen 15978
gen 15979
gen 15980
mp 906 15570 15981
intro 15982
mp 342 2635 2635
intro 15984
intro 15985
mp 350 2635 15986
intro 15987
dne 15988
mp 342 2635 15989
mp 348 2635 2635
intro 15991
intro 15992
mp 350 2635 15993
intro 15994
dne 15995
= 5032 15610
imp 15997 89
all 15998
imp 15999 89
= 15779 17
imp 16001 89
all 16002
+ 479 127
+ 15019 142
= 16004 16005
imp 16006 89
all 16007
imp 16008 89
* 8 14987
+ 16010 127
= 5032 16011
spec 16007 8 2635
* 18 15014
+ 16014 142
= 9292 16015
* 5 14987
+ 16017 127
refl 392
law 16019
subst 2088 392 16018 2635 16020
* 17 15014
+ 16022 142
+ 16023 1
= 16024 16015
* 15014 5
= 1 16026
refl 15779
law 16028
subst 16027 15779 17 2635 16029
subst 1659 17 15779 16030 8406
+ 16023 16026
= 16032 1
* 1 6742
* 5 6742
+ 620 127
+ 16035 16036
+ 5 16037
+ 8266 16038
+ 16034 16039
+ 1 16040
= 1 16015
= 16015 1
+ 16035 620
+ 5 16044
+ 8266 16045
+ 16034 16046
+ 1 16047
+ 16048 127
* 5 6804
* 17 6804
+ 16051 8873
+ 17 16052
+ 393 16053
+ 16050 16054
+ 5 16055
+ 16056 142
= 16057 1
+ 16047 127
+ 1 16059
+ 16055 142
+ 5 16061
= 16062 8
= 16061 1
+ 16046 127
+ 16034 16065
+ 16054 142
+ 16050 16067
+ 16050 1
= 16068 16069
= 16067 1
+ 16045 127
+ 8266 16072
+ 16053 142
+ 393 16074
+ 393 1
= 16075 16076
= 16074 1
+ 16044 127
+ 5 16079
+ 16052 142
+ 17 16081
= 16082 25
+ 16052 1
+ 8873 1
+ 16051 16085
= 16084 16086
* 392 479
* 127 16088
+ 16089 5
+ 16090 1
+ 16089 8
= 16091 16092
all 16093
spec 23 16035 2635
spec 16094 620 16095
spec 16087 127 16096
refl 16080
law 16098
subst 16083 16079 16037 16097 16099
+ 16053 1
+ 17 16084
= 16101 16102
+ 127 8
= 174 16104
all 16105
spec 23 5 2635
spec 16106 16044 16107
spec 16103 127 16108
subst 16078 16080 16038 16100 16109
refl 16073
law 16111
subst 16077 16072 16038 16110 16112
+ 16054 1
+ 393 16101
= 16114 16115
+ 9013 5
+ 16117 1
+ 9013 8
= 16118 16119
all 16120
spec 23 8266 2635
spec 16121 16045 16122
spec 16116 127 16123
subst 16071 16073 16039 16113 16124
refl 16066
law 16126
subst 16070 16065 16039 16125 16127
+ 16055 1
+ 16050 16114
= 16129 16130
* 17 16088
+ 16132 5
+ 16133 1
+ 16132 8
= 16134 16135
all 16136
spec 23 16034 2635
spec 16137 16046 16138
spec 16131 127 16139
subst 16064 16066 16040 16128 16140
refl 16060
law 16142
subst 16063 16059 16040 16141 16143
+ 16056 1
+ 5 16129
= 16145 16146
spec 23 1 2635
spec 22 16047 16148
spec 16147 127 16149
subst 16058 16060 16041 16144 16150
= 16015 8195
= 16014 1
+ 6742 255
+ 51 16154
* 13 16155
+ 6804 392
+ 51 16157
* 9710 16158
= 16159 1
+ 16034 8266
+ 1 16161
+ 16162 16045
+ 16050 393
+ 5 16164
+ 16165 16053
= 16166 1
+ 16161 16045
+ 1 16168
+ 16164 16053
+ 5 16170
= 16171 8
+ 16164 1
+ 16050 16076
= 16173 16174
spec 16137 8266 16138
spec 16175 16045 16176
refl 16169
law 16178
subst 16172 16168 16047 16177 16179
+ 16165 1
+ 5 16173
= 16181 16182
spec 22 16161 16148
spec 16183 16045 16184
subst 16167 16169 16048 16180 16185
* 1 16155
* 5 16155
+ 16187 16188
* 5 16158
* 17 16158
+ 16190 16191
= 16192 1
+ 16162 16188
+ 16165 16191
= 16195 16181
= 16191 1
* 5 51
* 5 16154
+ 16198 16199
* 17 16157
+ 6507 16201
= 16202 1
+ 5 16199
+ 17 16201
= 16205 25
+ 6804 1
* 17 16207
+ 16051 70
= 16208 16209
* 127 8
+ 163 668
= 16211 16212
all 16213
spec 74 5 2635
spec 16214 6742 16215
spec 16210 255 16216
refl 16204
law 16218
subst 16206 16199 16044 16217 16219
+ 1 16201
= 16202 16221
refl 16200
law 16223
subst 16222 16198 5 12541 16224
subst 16203 16204 16045 16220 16225
* 17 445
+ 6507 70
= 16227 16228
spec 16214 51 16215
spec 16229 16154 16230
subst 16197 16200 16045 16226 16231
refl 16194
law 16233
subst 16196 16188 16045 16232 16234
+ 1 16191
= 16192 16236
= 16190 1
* 1 16154
+ 52 16239
* 5 16157
+ 16198 16241
= 16242 1
+ 1 16239
+ 5 16241
= 16245 8
* 5 16207
+ 16050 59
= 16247 16248
spec 74 1 2635
spec 73 6742 16250
spec 16249 255 16251
refl 16244
law 16253
subst 16246 16239 16161 16252 16254
+ 1 16241
= 16242 16256
spec 53 1 2635
refl 16240
law 16259
subst 16257 52 1 16258 16260
subst 16243 16244 16162 16255 16261
* 5 445
+ 16198 59
= 16263 16264
spec 73 51 16250
spec 16265 16154 16266
subst 16238 16240 16162 16262 16267
refl 16189
law 16269
subst 16237 16187 16162 16268 16270
subst 16193 16194 16163 16235 16271
* 9710 1
+ 59 70
= 16273 16274
spec 80 1 2635
spec 79 5 16276
spec 16275 16155 16277
subst 16160 16189 16163 16272 16278
subst 16160 16163 16048 16186 16279
* 13 14987
* 9710 15014
= 16282 16273
= 15014 1
+ 16154 51
+ 16157 51
= 16286 1
+ 51 255
+ 6742 16288
+ 6804 445
+ 51 16207
= 16290 16291
+ 16088 8
+ 16088 1
+ 5 16294
= 16293 16295
all 16296
spec 34 6742 2635
spec 16297 51 16298
spec 16292 255 16299
+ 6742 12865
+ 392 51
+ 6804 16302
= 16303 16207
spec 9364 51 9365
refl 16301
law 16306
subst 16304 12865 16288 16305 16307
+ 16157 1
+ 6804 1503
= 16309 16310
+ 16088 5
+ 16312 1
= 16313 16293
all 16314
spec 23 6742 2635
spec 16315 255 16316
spec 16311 51 16317
subst 16287 16301 16289 16308 16318
subst 16287 16289 16155 16300 16319
s 16154
= 1 16286
+ 16154 0
s 16323
+ 16157 0
s 16325
= 16326 208
add0 16154
law 16328
refl 16324
law 16330
subst 16327 16323 16154 16329 16331
addS 16154 0
law 16333
subst 16287 16324 16321 16332 16334
refl 16285
law 16336
subst 16322 16285 16321 16335 16337
= 15014 208
= 15013 1
* 12851 255
* 16288 392
= 16342 1
+ 255 6742
spec 9364 6742 9365
+ 15696 6742
* 51 392
+ 16347 6804
+ 1 6804
= 16348 16349
spec 56 255 2635
refl 16346
law 16352
subst 16350 15696 255 16351 16353
* 16288 1
+ 55 1283
= 16355 16356
+ 51 5
* 16358 1
+ 55 59
= 16359 16360
all 16361
spec 80 51 2635
spec 16362 142 16363
spec 16357 255 16364
subst 16343 16346 16344 16354 16365
subst 16343 16344 16154 16345 16366
= 15013 8899
= 256 1
= 1 12865
= 12865 1
+ 142 0
s 16372
= 12453 208
add0 142
law 16375
refl 16373
law 16377
subst 16374 16372 142 16376 16378
addS 142 0
law 16380
subst 16371 16373 253 16379 16381
refl 12863
law 16383
subst 16370 12863 253 16382 16384
subst 16369 12863 12851 12868 16385
refl 14986
law 16387
subst 16368 253 12851 16386 16388
subst 16340 16341 16154 16367 16389
refl 14987
law 16391
subst 16339 14986 16154 16390 16392
subst 16284 16321 16285 16338 16393
subst 16284 16285 16155 16320 16394
refl 16281
law 16396
subst 16283 14987 16155 16395 16397
= 16014 15019
refl 16010
law 16400
subst 16399 8 13 9736 16401
subst 16153 16281 16156 16398 16402
subst 16153 16156 16048 16280 16403
refl 16011
law 16405
subst 16152 16010 16048 16404 16406
subst 16043 16049 16041 16151 16407
subst 16042 16011 16041 16408 16406
+ 16038 16162
+ 8873 142
+ 16051 16411
+ 17 16412
+ 16413 16165
= 16414 1
+ 8266 16037
+ 16034 16416
+ 1 16417
+ 5 16418
+ 393 16412
+ 16050 16420
+ 5 16421
+ 17 16422
= 16423 1
+ 5 16417
+ 1 16425
+ 17 16421
+ 5 16427
= 16428 8
= 16427 1
+ 5 16416
+ 16034 16431
+ 17 16420
+ 16050 16433
= 16434 16069
+ 17 16076
+ 393 25
= 16436 16437
+ 5 128
= 16104 16439
all 16440
spec 34 5 2635
spec 16441 8266 16442
spec 16438 16037 16443
refl 16432
law 16445
subst 16435 16431 16039 16444 16446
+ 17 16069
+ 16050 25
= 16448 16449
spec 16441 16034 16442
spec 16450 16416 16451
subst 16430 16432 16040 16447 16452
refl 16426
law 16454
subst 16429 16425 16040 16453 16455
spec 16441 1 16442
spec 32 16417 16457
subst 16424 16426 16041 16456 16458
+ 16037 16162
+ 5 16460
+ 16412 16165
+ 17 16462
= 16463 25
= 16462 1
+ 8266 16036
+ 16034 16466
+ 1 16467
+ 16035 16468
+ 393 16411
+ 16050 16470
+ 5 16471
+ 16051 16472
= 16473 1
+ 16035 16467
+ 1 16475
+ 16051 16471
+ 5 16477
= 16478 8
= 16477 1
+ 16035 16466
+ 16034 16481
+ 16051 16470
+ 16050 16483
= 16484 16069
+ 16051 16076
+ 16051 1
+ 393 16487
= 16486 16488
+ 16089 1
+ 5 16490
= 16092 16491
all 16492
spec 34 16035 2635
spec 16493 8266 16494
spec 16489 16036 16495
refl 16482
law 16497
subst 16485 16481 16416 16496 16498
+ 16051 16069
+ 16050 16487
= 16500 16501
spec 16493 16034 16494
spec 16502 16466 16503
subst 16480 16482 16417 16499 16504
refl 16476
law 16506
subst 16479 16475 16417 16505 16507
+ 16051 8
+ 5 16487
= 16509 16510
spec 16493 1 16494
spec 16511 16467 16512
subst 16474 16476 16418 16508 16513
+ 16036 16162
+ 16035 16515
+ 16411 16165
+ 16051 16517
= 16518 16487
= 16517 1
+ 8266 127
+ 16034 16521
+ 1 16522
+ 620 16523
+ 393 142
+ 16050 16525
+ 5 16526
+ 8873 16527
= 16528 1
+ 620 16522
+ 1 16530
+ 8873 16526
+ 5 16532
= 16533 8
= 16532 1
+ 620 16521
+ 16034 16536
+ 8873 16525
+ 16050 16538
= 16539 16069
+ 8873 16076
+ 393 16085
= 16541 16542
+ 8941 8
+ 8941 1
+ 5 16545
= 16544 16546
all 16547
spec 34 620 2635
spec 16548 8266 16549
spec 16543 127 16550
refl 16537
law 16552
subst 16540 16536 16466 16551 16553
+ 8873 16069
+ 16050 16085
= 16555 16556
spec 16548 16034 16549
spec 16557 16521 16558
subst 16535 16537 16467 16554 16559
refl 16531
law 16561
subst 16534 16530 16467 16560 16562
+ 8873 8
+ 5 16085
= 16564 16565
spec 16548 1 16549
spec 16566 16522 16567
subst 16529 16531 16468 16563 16568
+ 127 16162
+ 620 16570
+ 142 16165
+ 8873 16572
= 16573 16085
= 16572 1
+ 127 16161
+ 1 16576
+ 142 16164
+ 5 16578
= 16579 8
= 16578 1
+ 127 8266
+ 16034 16582
+ 142 393
+ 16050 16584
= 16585 16069
spec 8881 8266 8882
refl 16583
law 16588
subst 16586 16582 16521 16587 16589
+ 142 16069
+ 16050 143
= 16591 16592
+ 255 8
+ 5 1344
= 16594 16595
all 16596
spec 34 127 2635
spec 16597 16034 16598
spec 16593 8266 16599
subst 16581 16583 16522 16590 16600
refl 16577
law 16602
subst 16580 16576 16522 16601 16603
spec 16597 1 16598
spec 12858 16161 16605
subst 16575 16577 16523 16604 16606
refl 16571
law 16608
subst 16574 16570 16523 16607 16609
+ 16411 1
+ 8873 143
= 16611 16612
+ 8941 5
+ 16614 1
= 16615 16544
all 16616
spec 23 620 2635
spec 16617 127 16618
spec 16613 16162 16619
subst 16520 16571 16524 16610 16620
subst 16520 16524 16468 16569 16621
refl 16516
law 16623
subst 16519 16515 16468 16622 16624
+ 16412 1
+ 16051 16611
= 16626 16627
spec 16094 16036 16095
spec 16628 16162 16629
subst 16465 16516 16469 16625 16630
subst 16465 16469 16418 16514 16631
refl 16461
law 16633
subst 16464 16460 16418 16632 16634
+ 16413 1
+ 17 16626
= 16636 16637
spec 16106 16037 16107
spec 16638 16162 16639
subst 16415 16461 16419 16635 16640
subst 16415 16419 16041 16459 16641
+ 16038 15779
+ 16413 16026
= 16644 16636
= 16026 1
* 16155 1
* 16158 5
= 16648 1
* 16154 1
+ 55 16650
* 16157 5
+ 373 16652
= 16653 1
+ 1 16650
+ 5 16652
= 16656 8
= 16652 1
+ 12054 1283
* 6804 5
+ 16660 6818
= 16661 1
+ 16034 1283
+ 16050 6818
= 16664 16069
= 1554 8899
spec 66 255 2635
spec 16666 1 16667
refl 16663
law 16669
subst 16665 1283 8266 16668 16670
= 16661 10034
= 16660 1
* 142 8266
* 255 393
= 16675 1
* 5976 255
* 620 1
* 5 1283
= 16678 16679
spec 85 142 5944
spec 16680 255 16681
* 1428 255
* 1744 392
= 16684 8899
spec 12024 1 12025
refl 16683
law 16687
subst 16685 1428 5976 16686 16688
= 1 16684
spec 13088 1 13089
spec 6003 255 16691
subst 16690 16683 16674 16692 16688
subst 16676 16683 16677 16689 16693
subst 16676 16677 16034 16682 16694
* 255 6818
= 16696 1283
refl 12055
law 16698
subst 16697 1283 8266 16668 16699
* 6804 1
* 255 1554
= 16701 16702
spec 13088 255 13089
spec 16703 1 16704
subst 16673 12055 16674 16700 16705
subst 16673 16674 16034 16695 16706
refl 16659
law 16708
subst 16672 12054 16034 16707 16709
subst 16662 16663 16161 16671 16710
* 16157 1
+ 16701 1554
= 16712 16713
* 16312 1
* 16088 1
+ 16716 59
= 16715 16717
all 16718
spec 80 6742 2635
spec 16719 255 16720
spec 16714 1 16721
subst 16658 16659 16161 16711 16722
refl 16655
law 16724
subst 16657 16650 16161 16723 16725
+ 1 16652
= 16653 16727
spec 56 1 2635
refl 16651
law 16730
subst 16728 55 1 16729 16731
subst 16654 16655 16162 16726 16732
* 16158 1
+ 55 16712
= 16734 16735
spec 16362 16154 16363
spec 16736 1 16737
subst 16649 16651 16162 16733 16738
= 16026 64
subst 16740 14987 16155 16395 16029
subst 16646 16647 16162 16739 16741
refl 16643
law 16743
subst 16645 15779 16162 16742 16744
+ 1 16026
= 16032 16746
= 16023 1
= 16023 8195
= 16022 1
= 16022 70
refl 16017
law 16752
subst 16751 14987 16155 16395 16753
subst 16750 16188 16045 16232 16754
refl 16018
law 16756
subst 16749 16017 16045 16755 16757
subst 16748 16072 16038 16110 16758
+ 16018 15779
refl 16760
law 16761
subst 16747 16018 16038 16759 16762
subst 16033 16643 16410 16745 16763
subst 16033 16410 16041 16642 16764
subst 16033 16041 16011 16409 16765
subst 16025 15779 17 16031 16766
subst 16016 16018 392 16021 16767
mp 16012 16013 16768
intro 16769
mp 16009 2635 16770
intro 16771
gen 16772
mp 16003 2635 16773
intro 16774
dne 16775
mp 16000 2635 16776
intro 16777
gen 16778
mp 347 15996 16779
intro 16780
dne 16781
mp 835 15990 16782
intro 16783
intro 16784
intro 16785
gen 16786
gen 16787
gen 16788
gen 16789
gen 16790
mp 845 15983 16791
intro 16792
* 945 1871
+ 127 16794
= 16795 1
* 127 127
* 17 16797
* 1 16798
+ 17 1998
+ 5 16800
+ 16799 16801
+ 5933 16802
+ 5924 16803
+ 64 16804
* 5 1871
+ 16806 127
* 16807 253
+ 16808 17
= 1 16809
= 16809 1
+ 16799 16800
+ 5933 16812
+ 5924 16813
+ 64 16814
+ 16815 5
* 5 1993
* 142 142
* 127 16818
* 5 16819
+ 127 5935
+ 16820 16821
+ 5936 16822
+ 16817 16823
+ 5940 16824
+ 16825 17
= 16826 1
+ 16814 5
+ 64 16828
+ 16824 17
+ 5940 16830
+ 5940 1
= 16831 16832
= 16830 1
+ 16813 5
+ 5924 16835
+ 16823 17
+ 16817 16837
+ 16817 1
= 16838 16839
= 16837 1
+ 16812 5
+ 5933 16842
+ 16822 17
+ 5936 16844
+ 5936 1
= 16845 16846
= 16844 1
+ 16800 5
+ 16799 16849
+ 16821 17
+ 16820 16851
+ 16820 1
= 16852 16853
= 16851 1
+ 5 1998
+ 17 16856
+ 127 25
+ 17 128
= 16858 16859
spec 12859 5 12860
spec 16860 1998 16861
+ 1998 5
+ 17 16863
+ 5935 17
+ 127 16865
= 16866 128
+ 5935 1
+ 1 5935
= 16868 16869
spec 15 1998 2635
spec 16870 5 16871
refl 16864
law 16873
subst 16867 16863 16856 16872 16874
+ 16821 1
+ 127 16868
= 16876 16877
spec 12876 1998 12877
spec 16878 5 16879
subst 16855 16864 16857 16875 16880
subst 16855 16857 16801 16862 16881
refl 16850
law 16883
subst 16854 16849 16801 16882 16884
+ 16822 1
+ 16820 16876
= 16886 16887
* 255 255
* 142 16889
* 17 16890
+ 16891 5
+ 16892 1
+ 16891 8
= 16893 16894
all 16895
spec 23 16799 2635
spec 16896 16800 16897
spec 16888 5 16898
subst 16848 16850 16802 16885 16899
refl 16843
law 16901
subst 16847 16842 16802 16900 16902
+ 16823 1
+ 5936 16886
= 16904 16905
* 17 6742
+ 16907 5
+ 16908 1
+ 16907 8
= 16909 16910
all 16911
spec 23 5933 2635
spec 16912 16812 16913
spec 16906 5 16914
subst 16841 16843 16803 16903 16915
refl 16836
law 16917
subst 16840 16835 16803 16916 16918
+ 16824 1
+ 16817 16904
= 16920 16921
* 17 1051
+ 16923 5
+ 16924 1
+ 16923 8
= 16925 16926
all 16927
spec 23 5924 2635
spec 16928 16813 16929
spec 16922 5 16930
subst 16834 16836 16804 16919 16931
refl 16829
law 16933
subst 16833 16828 16804 16932 16934
+ 16825 1
+ 5940 16920
= 16936 16937
+ 16863 1
+ 1998 8
= 16939 16940
all 16941
spec 23 64 2635
spec 16942 16814 16943
spec 16938 5 16944
subst 16827 16829 16805 16935 16945
= 16809 42
= 16808 1
+ 5933 17
+ 64 16949
* 16950 12806
+ 5936 127
+ 5940 16952
* 16953 12851
= 16954 1
+ 64 5924
+ 16956 16813
+ 5940 16817
+ 16958 1
+ 5940 16839
= 16959 16960
spec 16942 5924 16943
spec 16961 16813 16962
* 64 12806
* 16949 12806
+ 16964 16965
* 5940 12851
* 16952 12851
+ 16967 16968
= 16969 1
+ 16956 16965
+ 16958 16968
= 16972 16959
= 16968 1
+ 5933 16799
+ 16975 16800
+ 5936 16820
+ 16977 1
+ 5936 16853
= 16978 16979
spec 16912 16799 16913
spec 16980 16800 16981
* 5933 12806
* 17 12806
+ 16983 16984
* 5936 12851
* 127 12851
+ 16986 16987
= 16988 1
+ 16975 16984
+ 16977 16987
= 16991 16978
= 16987 1
+ 6507 1998
* 127 51
+ 16995 5935
= 16996 16869
refl 16994
law 16998
subst 16997 6507 17 6508 16999
* 127 445
+ 16995 668
= 17001 17002
* 142 8
+ 1776 1428
= 17004 17005
all 17006
spec 74 17 2635
spec 17007 51 17008
spec 17003 127 17009
subst 16993 16994 16800 17000 17010
refl 16990
law 17012
subst 16992 16984 16800 17011 17013
+ 1 16987
= 16988 17015
= 16986 1
* 5933 51
* 5933 127
+ 17018 17019
* 5936 51
* 5936 142
+ 17021 17022
= 17023 1
+ 5933 17019
+ 5936 17022
= 17026 16846
= 17022 1
* 1998 127
* 1 17029
* 5935 142
* 5 17031
= 17032 59
spec 6993 127 6994
refl 17030
law 17035
subst 17033 17029 16798 17034 17036
* 5936 1
* 5 6991
= 17038 17039
spec 85 1998 5944
spec 17040 127 17041
subst 17028 17030 16799 17037 17042
refl 17025
law 17044
subst 17027 17019 16799 17043 17045
+ 1 17022
= 17023 17047
spec 53 5933 2635
refl 17020
law 17050
subst 17048 17018 5933 17049 17051
subst 17024 17025 16975 17046 17052
* 5936 445
+ 17021 17038
= 17054 17055
* 16907 8
* 16907 5
* 16907 1
+ 17058 17059
= 17057 17060
all 17061
spec 74 5933 2635
spec 17062 51 17063
spec 17056 127 17064
subst 17017 17020 16975 17053 17065
refl 16985
law 17067
subst 17016 16983 16975 17066 17068
subst 16989 16990 16976 17014 17069
* 16952 1
+ 17038 668
= 17071 17072
* 16908 1
+ 17059 59
= 17074 17075
all 17076
spec 80 5933 2635
spec 17077 17 17078
spec 17073 12806 17079
subst 16974 16985 16976 17070 17080
subst 16974 16976 16813 16982 17081
refl 16971
law 17083
subst 16973 16965 16813 17082 17084
+ 1 16968
= 16969 17086
= 16967 1
* 64 51
* 64 127
+ 17089 17090
* 5940 51
* 5940 142
+ 17092 17093
= 17094 1
+ 64 17090
+ 5940 17093
= 17097 16832
spec 5943 127 5945
refl 17096
law 17100
subst 17098 17090 5924 17099 17101
+ 1 17093
= 17094 17103
spec 53 64 2635
refl 17091
law 17106
subst 17104 17089 64 17105 17107
subst 17095 17096 16956 17102 17108
* 5940 445
+ 17092 5941
= 17110 17111
* 1998 8
* 1998 5
+ 17114 6959
= 17113 17115
all 17116
spec 74 64 2635
spec 17117 51 17118
spec 17112 127 17119
subst 17088 17091 16956 17109 17120
refl 16966
law 17122
subst 17087 16964 16956 17121 17123
subst 16970 16971 16957 17085 17124
* 16953 1
+ 5941 17071
= 17126 17127
* 16863 1
+ 6959 59
= 17129 17130
all 17131
spec 80 64 2635
spec 17132 16949 17133
spec 17128 12806 17134
subst 16955 16966 16957 17125 17135
subst 16955 16957 16815 16963 17136
* 16950 276
* 16953 253
= 17139 17126
= 253 1
spec 8881 51 8882
= 1 12863
= 12863 1
= 16373 208
refl 12830
law 17146
subst 17145 7552 127 7554 17147
addS 127 0
law 17149
subst 17144 12830 276 17148 17150
refl 12826
law 17152
subst 17143 12826 276 17151 17153
subst 17141 12826 12806 17142 17154
refl 17138
law 17156
subst 17140 276 12806 17155 17157
* 1 253
= 16808 17159
= 16807 1
+ 64 5933
+ 17162 17
+ 5940 5936
+ 17164 1
+ 5940 16846
= 17165 17166
spec 16942 5933 16943
spec 17167 17 17168
= 16807 9292
= 16806 1
* 1 16856
* 5 25
+ 5940 59
= 17173 17174
spec 73 5 16250
spec 17175 1998 17176
= 16806 59
= 1871 1
= 1871 42
refl 814
law 17181
subst 17180 724 1998 5979 17182
subst 17179 16863 16856 16872 17183
refl 817
law 17185
subst 17178 814 16856 17184 17186
subst 17171 17172 17162 17177 17187
refl 818
law 17189
subst 17170 817 17162 17188 17190
subst 17161 17163 16950 17169 17191
refl 819
law 17193
subst 17160 818 16950 17192 17194
subst 16948 17138 16951 17158 17195
subst 16948 16951 16815 17137 17196
refl 820
law 17198
subst 16947 819 16815 17197 17199
subst 16811 16816 16805 16946 17200
subst 16810 820 16805 17201 17199
+ 16799 16856
+ 5933 17203
+ 5924 17204
+ 64 17205
+ 17 17206
+ 17 5935
+ 16820 17208
+ 5936 17209
+ 16817 17210
+ 5940 17211
+ 127 17212
= 17213 1
+ 17 17205
+ 64 17215
+ 127 17211
+ 5940 17217
= 17218 16832
= 17217 1
+ 17 17204
+ 5924 17221
+ 127 17210
+ 16817 17223
= 17224 16839
= 17223 1
+ 17 17203
+ 5933 17227
+ 127 17209
+ 5936 17229
= 17230 16846
= 17229 1
+ 16799 16857
+ 127 17208
+ 16820 17234
= 17235 16853
refl 17233
law 17237
subst 17236 16857 16801 16862 17238
+ 127 16853
+ 16820 128
= 17240 17241
spec 12859 16799 12860
spec 17242 16856 17243
subst 17232 17233 16802 17239 17244
refl 17228
law 17246
subst 17231 17227 16802 17245 17247
+ 127 16846
+ 5936 128
= 17249 17250
spec 12859 5933 12860
spec 17251 17203 17252
subst 17226 17228 16803 17248 17253
refl 17222
law 17255
subst 17225 17221 16803 17254 17256
+ 127 16839
+ 16817 128
= 17258 17259
spec 12859 5924 12860
spec 17260 17204 17261
subst 17220 17222 16804 17257 17262
refl 17216
law 17264
subst 17219 17215 16804 17263 17265
+ 127 16832
+ 5940 128
= 17267 17268
spec 12859 64 12860
spec 17269 17205 17270
subst 17214 17216 16805 17266 17271
= 16795 128
= 16794 1
+ 1 578
+ 51 17275
* 17276 16856
+ 5 5984
+ 51 17278
* 17279 17208
= 17280 1
+ 5924 16975
+ 64 17282
+ 16856 17283
+ 16817 16977
+ 5940 17285
+ 17208 17286
= 17287 1
+ 16799 1998
+ 5933 17289
+ 5924 17290
+ 64 17291
+ 5 17292
+ 16820 5935
+ 5936 17294
+ 16817 17295
+ 5940 17296
+ 17 17297
= 17298 1
+ 5 17291
+ 64 17300
+ 17 17296
+ 5940 17302
= 17303 16832
= 17302 1
+ 5 17290
+ 5924 17306
+ 17 17295
+ 16817 17308
= 17309 16839
= 17308 1
+ 5 17289
+ 5933 17312
+ 17 17294
+ 5936 17314
= 17315 16846
+ 17 16853
+ 16820 25
= 17317 17318
spec 16441 16799 16442
spec 17319 1998 17320
refl 17313
law 17322
subst 17316 17312 17203 17321 17323
+ 17 16846
+ 5936 25
= 17325 17326
spec 16441 5933 16442
spec 17327 17289 17328
subst 17311 17313 17204 17324 17329
refl 17307
law 17331
subst 17310 17306 17204 17330 17332
+ 17 16839
+ 16817 25
= 17334 17335
spec 16441 5924 16442
spec 17336 17290 17337
subst 17305 17307 17205 17333 17338
refl 17301
law 17340
subst 17304 17300 17205 17339 17341
+ 17 16832
+ 5940 25
= 17343 17344
spec 16441 64 16442
spec 17345 17291 17346
subst 17299 17301 17206 17342 17347
+ 1998 17283
+ 5 17349
+ 5935 17286
+ 17 17351
= 17352 25
= 17351 1
+ 1998 17282
+ 64 17355
+ 5935 17285
+ 5940 17357
= 17358 16832
= 17357 1
+ 1998 16975
+ 5924 17361
+ 5935 16977
+ 16817 17363
= 17364 16839
= 17363 1
+ 1998 16799
+ 5933 17367
+ 5935 16820
+ 5936 17369
= 17370 16846
spec 16870 16799 16871
refl 17368
law 17373
subst 17371 17367 17289 17372 17374
+ 5935 16846
+ 5936 16868
= 17376 17377
+ 6742 8
+ 6742 1
+ 5 17380
= 17379 17381
all 17382
spec 34 1998 2635
spec 17383 5933 17384
spec 17378 16799 17385
subst 17366 17368 17290 17375 17386
refl 17362
law 17388
subst 17365 17361 17290 17387 17389
+ 5935 16839
+ 16817 16868
= 17391 17392
spec 17383 5924 17384
spec 17393 16975 17394
subst 17360 17362 17291 17390 17395
refl 17356
law 17397
subst 17359 17355 17291 17396 17398
+ 5935 16832
+ 5940 16868
= 17400 17401
spec 17383 64 17384
spec 17402 17282 17403
subst 17354 17356 17292 17399 17404
refl 17350
law 17406
subst 17353 17349 17292 17405 17407
+ 17208 1
+ 17 16868
= 17409 17410
spec 16106 1998 16107
spec 17411 17283 17412
subst 17288 17350 17293 17408 17413
subst 17288 17293 17206 17348 17414
* 51 16856
* 17275 16856
+ 17416 17417
* 51 17208
* 17278 17208
+ 17419 17420
= 17421 1
+ 16856 17417
+ 17208 17420
= 17424 17409
= 17420 1
+ 5924 16799
+ 17162 17427
+ 16817 16820
+ 17164 17429
= 17430 1
+ 5933 17427
+ 64 17432
+ 5936 17429
+ 5940 17434
= 17435 16832
+ 5936 16839
+ 16817 16846
= 17437 17438
+ 16907 1
+ 5 17440
= 16910 17441
all 17442
spec 34 5933 2635
spec 17443 5924 17444
spec 17439 16799 17445
refl 17433
law 17447
subst 17436 17432 17282 17446 17448
spec 17167 17427 17168
subst 17431 17433 17283 17449 17450
* 578 16856
+ 17172 17452
* 5 17208
* 5984 17208
+ 17454 17455
= 17456 1
+ 17162 17452
+ 17164 17455
= 17459 17165
= 17455 1
* 578 5
* 578 1998
+ 17462 17463
* 5984 17
* 5984 5935
+ 17465 17466
= 17467 1
+ 5924 17463
+ 16817 17466
= 17470 16839
= 17466 1
* 127 1998
* 1 17473
* 142 5935
* 5 17475
= 17476 59
= 17475 1
* 724 127
* 1870 142
= 17480 5976
refl 17479
law 17482
subst 17481 724 1998 5979 17483
= 1 17480
* 142 668
= 6940 17486
spec 6004 17 6005
spec 17487 127 17488
subst 17485 17479 17473 17489 17483
subst 17478 17479 17029 17484 17490
subst 17478 17029 16798 17034 17491
refl 17474
law 17493
subst 17477 17473 16798 17492 17494
spec 5987 1998 5988
subst 17472 17474 16799 17495 17496
refl 17469
law 17498
subst 17471 17463 16799 17497 17499
+ 1 17466
= 17467 17501
= 17465 1
* 5 161
= 17504 59
refl 4813
law 17506
subst 17505 163 5914 12036 17507
spec 5987 5 5988
subst 17503 4813 5924 17508 17509
refl 17464
law 17511
subst 17502 17462 5924 17510 17512
subst 17468 17469 17427 17500 17513
* 5984 25
+ 17465 5985
= 17515 17516
* 1988 8
* 1988 5
* 1988 1
+ 17519 17520
= 17518 17521
all 17522
spec 74 578 2635
spec 17523 5 17524
spec 17517 1998 17525
subst 17461 17464 17427 17514 17526
refl 17458
law 17528
subst 17460 17452 17427 17527 17529
+ 1 17455
= 17456 17531
refl 17453
law 17533
subst 17532 17172 17162 17177 17534
subst 17457 17458 17428 17530 17535
* 17278 1
+ 59 5985
= 17537 17538
spec 79 578 16276
spec 17539 16856 17540
subst 17426 17453 17428 17536 17541
subst 17426 17428 17283 17451 17542
refl 17423
law 17544
subst 17425 17417 17283 17543 17545
+ 1 17420
= 17421 17547
= 17419 1
* 51 1998
+ 373 17550
* 51 5935
+ 13492 17552
= 17553 1
+ 5 17550
+ 17 17552
= 17556 25
spec 56 1998 2635
refl 17555
law 17559
subst 17557 17550 1998 17558 17560
+ 1 17552
= 17553 17562
spec 56 5 2635
refl 17551
law 17565
subst 17563 373 5 17564 17566
subst 17554 17555 16856 17561 17567
* 51 25
+ 13492 55
= 17569 17570
* 51 8
+ 373 55
= 17572 17573
all 17574
spec 74 51 2635
spec 17575 5 17576
spec 17571 1998 17577
subst 17549 17551 16856 17568 17578
refl 17418
law 17580
subst 17548 17416 16856 17579 17581
subst 17422 17423 17284 17546 17582
* 17279 1
+ 55 17537
= 17584 17585
spec 16362 17275 16363
spec 17586 16856 17587
subst 17281 17418 17284 17583 17588
subst 17281 17284 17206 17415 17589
* 17276 814
* 17279 1871
= 17592 17584
refl 17591
law 17594
subst 17593 814 16856 17184 17595
* 1 1871
= 16794 17597
= 945 1
+ 17275 51
+ 17278 51
= 17601 1
+ 51 578
+ 1 17603
+ 5 445
+ 51 8
= 17605 17606
spec 34 1 2635
spec 33 51 17608
spec 17607 578 17609
+ 578 51
+ 1 17611
+ 5984 51
+ 5 17613
= 17614 8
+ 5984 1
+ 1 5984
= 17616 17617
spec 15 578 2635
spec 17618 51 17619
refl 17612
law 17621
subst 17615 17611 17603 17620 17622
+ 17278 1
+ 5 17616
= 17624 17625
spec 22 578 16148
spec 17626 51 17627
subst 17602 17612 17604 17623 17628
subst 17602 17604 17276 17610 17629
s 17275
= 1 17601
+ 17275 0
s 17633
+ 17278 0
s 17635
= 17636 208
add0 17275
law 17638
refl 17634
law 17640
subst 17637 17633 17275 17639 17641
addS 17275 0
law 17643
subst 17602 17634 17631 17642 17644
refl 17600
law 17646
subst 17632 17600 17631 17645 17647
= 945 208
= 261 1
* 12806 1
* 12851 5
= 17652 1
+ 55 668
+ 373 1776
= 17655 1
+ 1 668
+ 5 1776
= 17658 8
refl 17657
law 17660
subst 17659 668 578 5993 17661
+ 1 1776
= 17655 17663
refl 17654
law 17665
subst 17664 55 1 16729 17666
subst 17656 17657 17275 17662 17667
* 12851 1
+ 55 1428
= 17669 17670
spec 16362 127 16363
spec 17671 1 17672
subst 17653 17654 17275 17668 17673
= 261 64
refl 281
law 17676
subst 17675 276 12806 17155 17677
subst 17650 17651 17275 17674 17678
refl 813
law 17680
subst 17649 281 17275 17679 17681
subst 17599 17631 17600 17648 17682
subst 17599 17600 17276 17630 17683
refl 815
law 17685
subst 17598 813 17276 17684 17686
subst 17274 17591 17277 17596 17687
subst 17274 17277 17206 17590 17688
refl 816
law 17690
subst 17273 815 17206 17689 17691
subst 16796 17207 16805 17272 17692
subst 16796 16805 820 17202 17693
gen 17694
gen 17695
gen 17696
gen 17697
mp 825 16793 17698
intro 17699
imp 794 15578
all 17701
imp 17702 89
all 17703
imp 17704 89
imp 219 17705
all 17706
spec 17706 1 2635
spec 107 1 2635
mp 107 17708 17709
intro 17710
imp 293 15578
all 17712
imp 17713 89
all 17714
imp 17715 89
imp 249 17716
imp 17706 17717
all 17718
= 7 0
imp 17720 89
all 17721
imp 17722 89
imp 17723 803
all 17724
imp 17725 89
all 17726
imp 17727 89
imp 112 17728
ind 17706
s 8088
* 17731 1
* 309 0
s 17733
= 17732 17734
imp 17735 89
all 17736
imp 17737 89
imp 17723 17738
all 17739
spec 17726 0 2635
spec 196 1 2635
imp 112 201
imp 391 17743
spec 7160 0 7161
spec 17744 1 17745
mp 17723 17746 2635
mp 112 17747 8304
mp 195 17742 17748
intro 17749
dne 17750
intro 17751
gen 17752
mp 17740 17741 17753
intro 17754
intro 17755
mp 17729 17730 17756
spec 15520 5 15521
mp 117 17758 15523
mp 249 17759 2635
mp 219 2635 17760
* 15014 17
s 17762
= 15588 17763
imp 17764 89
all 17765
imp 17766 89
imp 7141 17767
all 17768
imp 17769 89
all 17770
imp 17771 89
* 755 5
= 17773 15780
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
all 17778
* 869 5
= 17780 15792
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
imp 1838 17787
imp 15726 17788
imp 15012 17789
imp 7211 17790
imp 8079 2369
imp 659 17792
all 17793
* 964 5
s 15818
= 17795 17796
imp 17797 89
all 17798
imp 17799 89
imp 17800 89
all 17801
imp 17802 89
imp 249 17803
imp 7128 17804
imp 17794 17805
imp 7240 17806
all 17807
imp 739 2087
imp 659 17809
all 17810
* 996 5
* 14297 1
s 17813
= 17812 17814
imp 17815 89
all 17816
imp 17817 89
imp 17818 89
all 17819
imp 17820 89
imp 249 17821
imp 750 17822
imp 17811 17823
imp 5633 17824
all 17825
all 17826
spec 771 127 2635
spec 17827 17 17828
spec 17808 17 17829
spec 17791 5 17830
mp 735 17831 2635
mp 746 17832 2635
spec 107 17 2635
mp 7026 17833 17834
mp 1018 17835 2635
* 15923 17
s 17837
= 15951 17838
imp 17839 89
all 17840
imp 17841 89
imp 10289 17842
all 17843
imp 17844 89
all 17845
imp 17846 89
= 7 474
imp 17848 89
all 17849
imp 17850 89
* 15271 1
* 15302 17
s 17853
= 17852 17854
imp 17855 89
all 17856
imp 17857 89
imp 17851 17858
all 17859
imp 17860 89
all 17861
imp 17862 89
* 142 17838
+ 17864 17
* 15923 17865
s 17866
= 15951 17867
imp 17868 89
all 17869
imp 17870 89
imp 10289 17871
all 17872
* 17 15780
+ 17874 1
spec 17861 17875 2635
* 996 1
= 17877 5
imp 17878 89
all 17879
imp 17880 89
s 16026
* 15642 17882
* 127 17882
+ 17884 5
* 15014 17885
s 17886
= 1 17867
* 15923 1
s 17889
* 142 17890
+ 17891 1
* 15923 17892
s 17893
* 15925 17890
= 17894 17895
* 15302 1
s 17897
* 5 17898
+ 17899 1
* 15302 17900
s 17901
* 15302 5
s 17903
* 17904 17898
= 17902 17905
all 17906
spec 782 15014 2635
spec 17907 127 17908
spec 17896 5 17909
refl 17887
law 17911
subst 17888 17887 17883 17910 17912
imp 6402 89
* 15925 17838
= 15951 17915
imp 17916 89
all 17917
imp 17918 89
* 15302 255
s 17920
= 17877 17921
imp 17922 89
all 17923
imp 17924 89
* 17921 5
= 17877 17926
imp 17927 89
all 17928
imp 17929 89
imp 17925 17930
= 15875 17
imp 17932 89
all 17933
imp 17934 89
= 15875 69
imp 17936 89
all 17937
imp 17938 89
imp 17935 17939
all 17940
* 208 392
s 17942
spec 679 17943 2635
spec 17941 15642 17944
spec 17931 17882 17945
= 17852 17921
imp 17947 89
all 17948
imp 17949 89
imp 7607 17950
spec 17951 1 2635
spec 225 1 2635
spec 224 142 17953
spec 681 142 7142
mp 10289 17955 2635
mp 10570 17954 17956
mp 17914 17957 2635
mp 1879 17952 17958
mp 15955 17946 17959
mp 17919 2635 17960
intro 17961
* 15302 127
s 17963
* 17921 17964
= 17852 17965
imp 17966 89
all 17967
imp 17968 89
subst 4047 1 142 2635 4056
* 474 531
s 17971
* 17972 1
= 17973 5
imp 17974 89
all 17975
imp 17976 89
* 17882 15642
= 1 17915
* 15925 1
* 1 15925
= 17980 17981
spec 66 15642 2635
spec 17982 17882 17983
refl 17883
law 17985
subst 17979 17883 17978 17984 17986
* 14267 1
= 17988 17838
imp 17989 89
all 17990
imp 17991 89
= 17973 17964
imp 17993 89
all 17994
imp 17995 89
* 17964 5
= 17973 17997
imp 17998 89
all 17999
imp 18000 89
imp 17996 18001
* 1296 1001
s 18003
* 18004 1
= 18005 17
imp 18006 89
all 18007
imp 18008 89
= 18005 69
imp 18010 89
all 18011
imp 18012 89
imp 18009 18013
all 18014
spec 679 14238 2635
spec 18015 17882 18016
spec 18002 15642 18017
* 14238 17
= 18019 17882
spec 17990 17 2635
mp 18020 18021 2635
intro 18022
mp 17992 18018 18023
subst 17977 17978 17883 17987 18024
subst 17969 142 1 17970 18025
mp 17919 2635 18026
intro 18027
mp 17914 17962 18028
intro 18029
dne 18030
subst 17881 17883 17887 17913 18031
intro 18032
gen 18033
mp 17873 17876 18034
intro 18035
mp 17863 2635 18036
intro 18037
gen 18038
mp 17776 2635 18039
intro 18040
dne 18041
mp 17847 2635 18042
intro 18043
gen 18044
mp 17779 17836 18045
intro 18046
dne 18047
mp 17772 2635 18048
intro 18049
gen 18050
mp 17704 17761 18051
intro 18052
dne 18053
intro 18054
intro 18055
gen 18056
mp 17719 17757 18057
mp 17707 17711 18058
intro 18059
intro 18060
gen 18061
gen 18062
mp 812 17700 18063
intro 18064
s 163
* 17 18066
+ 18067 5
* 127 18068
s 18069
= 18070 1
* 17 17
* 5 18072
* 1 18073
+ 1379 5940
+ 18074 18075
+ 51 18076
s 724
* 18078 18066
= 1 18079
= 18079 1
+ 51 5940
+ 51 1379
* 18082 18083
+ 51 1998
+ 51 5914
* 18085 18086
= 18087 1
+ 18074 5940
+ 18083 18089
* 5 16798
+ 18091 1998
+ 18086 18092
= 18093 1
+ 1379 18089
+ 51 18095
+ 5914 18092
+ 51 18097
= 18098 445
+ 18091 1
+ 5914 18100
+ 5914 1
+ 18091 18102
= 18101 18103
+ 1993 8
+ 1993 1
+ 5 18106
= 18105 18107
all 18108
spec 34 1379 2635
spec 18109 18074 18110
spec 18104 5940 18111
refl 18096
law 18113
subst 18099 18095 18076 18112 18114
+ 18086 1
+ 51 18102
= 18116 18117
+ 16358 1
= 18119 17606
all 18120
spec 23 51 2635
spec 18121 1379 18122
spec 18118 18089 18123
subst 18094 18096 18077 18115 18124
* 51 18083
* 5940 18083
+ 18126 18127
* 51 18086
* 1998 18086
+ 18129 18130
= 18131 1
+ 18083 18127
+ 18086 18130
= 18134 18116
= 18130 1
+ 5940 18074
+ 1998 1
+ 1 1998
= 18138 18139
spec 15 5940 2635
spec 18140 18074 18141
* 5940 1379
+ 17092 18143
* 1998 51
* 1998 5914
+ 18145 18146
= 18147 1
+ 5940 18143
+ 1998 18146
= 18150 18138
= 18146 1
* 1 18072
* 5 18153
* 5 16797
* 17 18155
= 18156 1
* 64 18072
spec 5943 18072 5945
* 59 18072
* 69 16797
* 1 16797
= 18161 18162
refl 18160
law 18164
subst 18163 59 64 5953 18165
= 1 18161
spec 84 18072 5963
subst 18167 18160 18154 18168 18165
subst 18157 18160 18158 18166 18169
subst 18157 18158 18074 18159 18170
* 17 1379
* 5 18172
* 127 5914
* 17 18174
= 18175 70
= 18174 1
* 1379 17
spec 6968 17 6969
* 70 17
* 163 127
= 18181 578
refl 18180
law 18183
subst 18182 70 1379 6594 18184
= 1 18181
spec 5960 17 6980
subst 18186 18180 18172 18187 18184
subst 18177 18180 18178 18185 18188
subst 18177 18178 18153 18179 18189
refl 18173
law 18191
subst 18176 18172 18153 18190 18192
spec 9017 1379 9018
subst 18152 18173 18154 18193 18194
subst 18152 18154 18074 18171 18195
refl 18149
law 18197
subst 18151 18143 18074 18196 18198
+ 1 18146
= 18147 18200
spec 53 5940 2635
refl 18144
law 18203
subst 18201 17092 5940 18202 18204
subst 18148 18149 18137 18199 18205
* 1998 445
+ 18145 6959
= 18207 18208
* 5935 8
+ 6960 6991
= 18210 18211
all 18212
spec 74 5940 2635
spec 18213 51 18214
spec 18209 1379 18215
subst 18136 18144 18137 18206 18216
subst 18136 18137 18089 18142 18217
refl 18133
law 18219
subst 18135 18127 18089 18218 18220
+ 1 18130
= 18131 18222
= 18129 1
* 51 51
* 51 1379
+ 18225 18226
* 51 5914
+ 18225 18228
= 18229 1
+ 51 18226
+ 51 18228
= 18232 445
spec 56 1379 2635
refl 18231
law 18235
subst 18233 18226 1379 18234 18236
+ 1 18228
= 18229 18238
spec 56 51 2635
refl 18227
law 18241
subst 18239 18225 51 18240 18242
subst 18230 18231 18083 18237 18243
* 51 445
+ 18225 55
= 18245 18246
spec 17575 51 17576
spec 18247 1379 18248
subst 18224 18227 18083 18244 18249
refl 18128
law 18251
subst 18223 18126 18083 18250 18252
subst 18132 18133 18090 18221 18253
* 18085 1
+ 55 6959
= 18255 18256
spec 16362 5940 16363
spec 18257 18083 18258
subst 18088 18128 18090 18254 18259
subst 18088 18090 18077 18125 18260
* 18082 773
* 18085 18066
= 18263 18255
= 18066 1
+ 1379 51
+ 1 5914
= 18102 18267
spec 15 1379 2635
spec 18268 51 18269
s 1379
+ 5914 51
= 1 18272
= 18272 1
+ 1379 0
s 18275
+ 5914 0
s 18277
= 18278 208
add0 1379
law 18280
refl 18276
law 18282
subst 18279 18275 1379 18281 18283
addS 1379 0
law 18285
subst 18274 18276 18271 18284 18286
refl 18266
law 18288
subst 18273 18266 18271 18287 18289
= 18066 208
refl 773
law 18292
subst 18291 70 1379 6594 18293
subst 18265 18271 18266 18290 18294
subst 18265 18266 18083 18270 18295
refl 18262
law 18297
subst 18264 773 18083 18296 18298
* 1 18066
= 18079 18300
= 18078 1
+ 5940 51
spec 18140 51 18141
s 5940
+ 1998 51
= 1 18306
= 18306 1
+ 5940 0
s 18309
+ 1998 0
s 18311
= 18312 208
add0 5940
law 18314
refl 18310
law 18316
subst 18313 18309 5940 18315 18317
addS 5940 0
law 18319
subst 18308 18310 18305 18318 18320
refl 18303
law 18322
subst 18307 18303 18305 18321 18323
= 18078 208
refl 778
law 18326
subst 18325 69 5940 6475 18327
subst 18302 18305 18303 18324 18328
subst 18302 18303 18082 18304 18329
refl 779
law 18331
subst 18301 778 18082 18330 18332
subst 18081 18262 18084 18299 18333
subst 18081 18084 18077 18261 18334
subst 18080 779 18077 18335 18332
+ 18076 51
+ 5914 1998
+ 18091 18338
+ 18339 51
= 18340 1
+ 51 18075
+ 18074 18342
+ 18091 445
+ 51 18100
= 18344 18345
* 17 16819
+ 18347 8
+ 18347 1
+ 5 18349
= 18348 18350
all 18351
spec 34 18074 2635
spec 18352 51 18353
spec 18346 18075 18354
+ 18075 51
+ 18074 18356
+ 18338 51
+ 18091 18358
= 18359 18100
= 18358 1
+ 1379 18082
+ 5914 445
= 18363 18117
spec 18109 51 18110
spec 18364 5940 18365
+ 1379 18303
+ 5914 18306
= 18368 18102
refl 18367
law 18370
subst 18369 18303 18082 18304 18371
+ 18338 1
+ 5914 18138
= 18373 18374
+ 1993 5
+ 18376 1
= 18377 18105
all 18378
spec 23 1379 2635
spec 18379 5940 18380
spec 18375 51 18381
subst 18361 18367 18362 18372 18382
subst 18361 18362 18342 18366 18383
refl 18357
law 18385
subst 18360 18356 18342 18384 18386
+ 18339 1
+ 18091 18373
= 18388 18389
+ 18347 5
+ 18391 1
= 18392 18348
all 18393
spec 23 18074 2635
spec 18394 18075 18395
spec 18390 51 18396
subst 18341 18357 18343 18387 18397
subst 18341 18343 18077 18355 18398
s 18076
= 1 18340
+ 18076 0
s 18402
+ 18339 0
s 18404
= 18405 208
add0 18076
law 18407
refl 18403
law 18409
subst 18406 18402 18076 18408 18410
addS 18076 0
law 18412
subst 18341 18403 18400 18411 18413
refl 18337
law 18415
subst 18401 18337 18400 18414 18416
= 18070 208
= 18069 1
* 1 5940
+ 18420 5
+ 1 18421
* 17 18422
+ 5930 17
+ 5 18424
* 127 18425
= 18426 1
* 17 18421
+ 70 18428
* 127 18424
+ 163 18430
= 18431 1
+ 1379 18428
+ 5914 18430
= 18434 18102
= 18430 1
* 17 18420
+ 18437 69
* 127 5930
+ 18439 724
= 18440 1
+ 18074 69
+ 18091 724
= 18443 18100
refl 18442
law 18445
subst 18444 69 5940 6475 18446
+ 1 724
= 18440 18448
= 18439 1
* 17 5940
* 1 18451
* 5 17473
= 18453 59
= 17473 1
* 5940 17
spec 9017 17 9018
* 69 17
= 17479 578
refl 18458
law 18460
subst 18459 69 5940 6475 18461
= 1 17479
spec 9027 17 9028
subst 18463 18458 18451 18464 18461
subst 18455 18458 18456 18462 18465
subst 18455 18456 18073 18457 18466
refl 18452
law 18468
subst 18454 18451 18073 18467 18469
* 1379 5940
spec 6968 5940 6969
* 70 5940
* 163 1998
= 18474 5933
refl 18473
law 18476
subst 18475 70 1379 6594 18477
= 1 18474
spec 5960 5940 6980
subst 18479 18473 18437 18480 18477
subst 18450 18473 18471 18478 18481
subst 18450 18471 18452 18472 18482
subst 18450 18452 18074 18470 18483
refl 18438
law 18485
subst 18449 18437 18074 18484 18486
subst 18441 18442 18089 18447 18487
+ 5930 1
* 127 18489
+ 18439 668
= 18490 18491
spec 17007 18420 17008
spec 18492 5 18493
subst 18436 18438 18089 18488 18494
refl 18433
law 18496
subst 18435 18428 18089 18495 18497
+ 1 18430
= 18431 18499
refl 18429
law 18501
subst 18500 70 1379 6594 18502
subst 18432 18433 18095 18498 18503
spec 17007 1 17008
spec 16213 18421 18505
subst 18427 18429 18095 18504 18506
subst 18427 18095 18076 18112 18507
= 18069 668
= 18068 1
+ 18421 1
+ 18424 5
= 18512 1
+ 18420 13
+ 5930 8
+ 5 18489
= 18515 18516
* 17 5935
+ 18518 8
+ 18518 1
+ 5 18520
= 18519 18521
all 18522
spec 34 18420 2635
spec 18523 1 18524
spec 18517 5 18525
+ 18420 8
+ 5930 18
= 18528 18489
refl 18527
law 18530
subst 18529 8 13 9736 18531
+ 18424 1
+ 5930 25
= 18533 18534
+ 18518 5
+ 18536 1
= 18537 18519
all 18538
spec 23 18420 2635
spec 18539 5 18540
spec 18535 1 18541
subst 18513 18527 18514 18532 18542
subst 18513 18514 18422 18526 18543
= 18068 13
= 18067 1
* 5 18083
* 17 18086
= 18548 1
+ 5 18420
spec 7679 18420 7680
* 5 1379
+ 16198 18552
* 17 5914
+ 6507 18554
= 18555 1
+ 5 18552
+ 17 18554
= 18558 25
= 18554 1
* 64 17
spec 5943 17 5945
* 59 17
* 69 127
= 18564 578
refl 18563
law 18566
subst 18565 59 64 5953 18567
= 1 18564
spec 84 17 5963
subst 18569 18563 18552 18570 18567
subst 18560 18563 18561 18568 18571
subst 18560 18561 18420 18562 18572
refl 18557
law 18574
subst 18559 18552 18420 18573 18575
+ 1 18554
= 18555 18577
refl 18553
law 18579
subst 18578 16198 5 12541 18580
subst 18556 18557 18550 18576 18581
spec 16229 1379 16230
subst 18549 18553 18550 18582 18583
subst 18549 18550 18421 18551 18584
= 18067 70
refl 774
law 18587
subst 18586 773 18083 18296 18588
subst 18546 18547 18421 18585 18589
refl 775
law 18591
subst 18545 774 18421 18590 18592
subst 18510 18511 18422 18544 18593
refl 776
law 18595
subst 18509 775 18422 18594 18596
subst 18419 18423 18076 18508 18597
refl 777
law 18599
subst 18418 776 18076 18598 18600
subst 18071 18400 18337 18417 18601
subst 18071 18337 18077 18399 18602
subst 18071 18077 779 18336 18603
gen 18604
gen 18605
gen 18606
mp 783 18065 18607
intro 18608
* 13590 5
* 14238 1
s 18611
= 18610 18612
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
= 58 255
imp 18620 89
all 18621
spec 15011 208 2635
spec 449 1 2635
mp 449 18623 18624
= 128 142
imp 18626 89
all 18627
imp 18628 89
spec 7149 127 7162
+ 208 5
= 18631 17
spec 792 5 2635
+ 6 17
= 18634 1
+ 51 13
+ 183 5
= 1 18637
= 18637 1
+ 12804 5
= 18640 1
+ 51 18
= 18642 445
refl 17606
law 18644
subst 18643 8 13 9736 18645
+ 12804 1
+ 51 25
= 18647 18648
spec 18121 5 18122
spec 18649 1 18650
subst 18641 17606 18636 18646 18651
= 18637 13
= 183 1
+ 5 51
spec 7679 51 7680
= 1 12824
= 12824 1
s 8798
= 12829 208
refl 18659
law 18661
subst 18660 8798 5 8800 18662
addS 5 0
law 18664
subst 18658 18659 6 18663 18665
refl 18655
law 18667
subst 18657 18655 6 18666 18668
subst 18654 18655 16358 18656 18669
refl 7
law 18671
subst 18653 6 16358 18670 18672
subst 18639 18119 18636 18652 18673
subst 18638 7 18636 18674 18672
+ 445 5
spec 18121 1 18122
spec 18120 5 18677
= 18634 42
= 6 1
+ 1 51
spec 15 1 2635
spec 14 51 18682
= 1 18655
= 18655 1
+ 1 0
s 18686
= 18659 208
add0 1
law 18689
refl 18687
law 18691
subst 18688 18686 1 18690 18692
addS 1 0
law 18694
subst 18685 18687 208 18693 18695
refl 18681
law 18697
subst 18684 18681 208 18696 18698
subst 18680 18681 445 18683 18699
refl 18631
law 18701
subst 18679 208 445 18700 18702
subst 18635 18676 18636 18678 18703
subst 18635 18636 7 18675 18704
subst 18635 7 17 2635 18705
mp 18632 18633 18706
intro 18707
mp 794 18630 18708
mp 18629 18709 2635
mp 1838 18625 18710
* 15153 5
s 17988
= 18712 18713
imp 18714 89
all 18715
imp 18716 89
imp 18717 89
all 18718
imp 18719 89
* 13590 1
* 13589 13589
* 13589 18722
s 18723
= 18721 18724
imp 18725 89
all 18726
= 445 13589
imp 18728 89
all 18729
imp 18730 89
spec 722 751 2635
= 445 261
imp 18733 89
all 18734
imp 18735 89
imp 659 18736
imp 8019 18737
spec 666 183 2635
spec 18738 255 18739
mp 8015 18740 15757
mp 7240 18741 2635
mp 18731 18732 18742
* 256 531
s 18744
* 18745 5
s 17973
= 18746 18747
imp 18748 89
all 18749
imp 18750 89
imp 18751 89
all 18752
imp 18753 89
* 253 17
* 253 15152
* 18755 18756
+ 18757 5
* 15153 18758
= 18759 18713
imp 18760 89
all 18761
imp 18762 89
* 276 13589
* 2643 18764
+ 18765 1
spec 18752 18766 2635
* 13590 18766
* 14238 18765
s 18769
= 18768 18770
spec 18761 18765 2635
= 18759 1
* 13590 18765
+ 18774 18721
* 15153 18757
+ 18776 18712
= 18777 1
+ 18774 18724
* 15152 15152
* 15152 18780
s 18781
+ 18776 18782
= 18783 1
* 868 18765
s 18785
+ 18774 18786
* 14151 18757
s 18788
+ 18776 18789
= 18790 1
+ 13590 868
* 18792 18765
s 18793
+ 15153 14151
* 18795 18757
s 18796
* 1 18757
s 18798
= 18797 18799
= 1 14267
= 14267 1
+ 276 183
* 18803 392
s 18804
+ 253 276
* 18806 479
s 18807
= 18808 1
+ 13589 868
s 18810
= 1 18795
+ 15153 1
+ 15152 1
s 18814
= 18813 18815
spec 11 13589 2635
spec 18816 868 18817
refl 18792
law 18819
subst 18812 18792 18811 18818 18820
= 18808 208
* 18806 1
+ 264 281
= 18823 18824
+ 256 5
* 18826 1
* 256 1
+ 18828 59
= 18827 18829
all 18830
spec 80 276 2635
spec 18831 183 18832
spec 18825 392 18833
refl 18805
law 18835
subst 18822 18804 18810 18834 18836
subst 18809 18811 18792 18821 18837
s 8892
= 14267 18839
+ 276 17
s 18841
= 1 18806
addS 276 17
law 18844
refl 18803
law 18846
subst 18843 18803 18842 18845 18847
= 256 208
+ 253 127
= 1 18850
refl 18841
law 18852
subst 18851 18841 142 2635 18853
refl 253
law 18855
subst 18849 142 18841 18854 18856
subst 16369 18842 18803 18848 18857
refl 14238
law 18859
subst 18840 253 18803 18858 18860
subst 18802 18805 18792 18838 18861
subst 18801 14238 18792 18862 18860
refl 18794
law 18864
subst 18800 18792 14238 18863 18865
+ 18774 18785
s 18867
+ 18776 18788
s 18869
= 18870 208
= 1 18796
* 18795 1
* 15153 1
* 14151 1
+ 18874 18875
= 18873 18876
+ 18745 5
* 18878 1
* 18745 1
+ 18880 59
= 18879 18881
all 18882
spec 80 13590 2635
spec 18883 868 18884
spec 18877 18765 18885
refl 18793
law 18887
subst 18872 18793 18867 18886 18888
refl 18868
law 18890
subst 18871 18867 18793 18889 18891
addS 18774 18785
law 18893
subst 18791 18868 18794 18892 18894
subst 18791 18794 18770 18866 18895
+ 18776 208
= 18783 18897
= 1 18788
= 18788 1
* 183 2643
* 392 18764
* 18901 18902
* 479 18756
* 1 18904
= 18905 18781
* 276 18755
= 1 18907
= 18907 1
* 276 8100
* 276 17
* 253 18911
= 18912 264
refl 18910
law 18914
subst 18913 8100 392 2635 18915
+ 5930 5914
+ 5940 18917
+ 5 18918
= 1 18912
= 18912 1
+ 5 5940
* 12806 18922
* 12851 16800
= 18924 1
+ 18922 18917
+ 16800 1
+ 17 18138
= 18927 18928
spec 16106 5940 16107
spec 18929 18917 18930
* 51 18922
* 127 18922
+ 18932 18933
* 51 16800
* 142 16800
+ 18935 18936
= 18937 1
+ 18922 18933
+ 16800 18936
= 18940 18927
= 18936 1
+ 5914 5930
+ 1 1993
= 18106 18944
spec 15 5914 2635
spec 18945 5930 18946
* 127 5940
+ 163 18948
* 142 1998
+ 161 18950
= 18951 1
+ 5914 18948
+ 1993 18950
= 18954 18106
= 18950 1
* 5 724
* 17 1870
= 18958 70
refl 18957
law 18960
subst 18959 724 1998 5979 18961
* 5914 17
spec 6017 17 6018
* 163 17
* 161 127
= 18966 578
refl 18965
law 18968
subst 18967 163 5914 12036 18969
= 1 18966
spec 12042 17 12043
subst 18971 18965 18948 18972 18969
subst 18956 18965 18963 18970 18973
subst 18956 18963 18957 18964 18974
subst 18956 18957 5930 18962 18975
refl 18953
law 18977
subst 18955 18948 5930 18976 18978
+ 1 18950
= 18951 18980
refl 18949
law 18982
subst 18981 163 5914 12036 18983
subst 18952 18953 18943 18979 18984
* 142 25
+ 161 1428
= 18986 18987
* 255 8
+ 1744 1283
= 18989 18990
all 18991
spec 74 127 2635
spec 18992 5 18993
spec 18988 5940 18994
subst 18942 18949 18943 18985 18995
subst 18942 18943 18917 18947 18996
refl 18939
law 18998
subst 18941 18933 18917 18997 18999
+ 1 18936
= 18937 19001
= 18935 1
* 51 5940
+ 373 19004
+ 13492 17550
= 19006 1
+ 5 19004
+ 17 17550
= 19009 25
spec 56 5940 2635
refl 19008
law 19012
subst 19010 19004 5940 19011 19013
+ 1 17550
= 19006 19015
refl 19005
law 19017
subst 19016 373 5 17564 19018
subst 19007 19008 18922 19014 19019
spec 17571 5940 17577
subst 19003 19005 18922 19020 19021
refl 18934
law 19023
subst 19002 18932 18922 19022 19024
subst 18938 18939 18926 19000 19025
spec 17671 18922 17672
subst 18925 18934 18926 19026 19027
subst 18925 18926 18919 18931 19028
* 12806 8100
* 12851 18911
= 19031 17669
= 18911 1
* 12804 5
* 12806 17
= 19035 1
+ 373 69
+ 13492 724
= 19038 1
+ 5 69
+ 17 724
= 19041 25
refl 19040
law 19043
subst 19042 69 5940 6475 19044
= 19038 18448
refl 19037
law 19047
subst 19046 373 5 17564 19048
subst 19039 19040 18922 19045 19049
= 17651 17654
spec 16362 17 16363
spec 19051 5 19052
subst 19036 19037 18922 19050 19053
= 18911 1379
refl 8100
law 19056
subst 19055 183 12804 12841 19057
subst 19033 19034 18922 19054 19058
refl 19030
law 19060
subst 19032 8100 18922 19059 19061
* 1 18911
= 18912 19063
subst 19064 276 12806 17155 18915
subst 18921 19030 18923 19062 19065
subst 18921 18923 18919 19029 19066
subst 18920 18910 18919 19067 18915
+ 5 5914
* 12804 19069
+ 17 1993
* 12806 19071
= 19072 1
+ 5940 5930
+ 19069 19074
+ 1998 18518
+ 19071 19076
= 19077 1
+ 5914 19074
+ 5 19079
+ 1993 19076
+ 17 19081
= 19082 25
= 19081 1
+ 5940 18943
+ 1993 18518
+ 1998 19086
= 19087 18138
refl 19085
law 19089
subst 19088 18943 18917 18947 19090
+ 1993 18138
+ 1998 18106
= 19092 19093
+ 1051 8
+ 1051 1
+ 5 19096
= 19095 19097
all 19098
spec 34 5914 2635
spec 19099 5940 19100
spec 19094 5930 19101
subst 19084 19085 18918 19091 19102
refl 19080
law 19104
subst 19083 19079 18918 19103 19105
+ 19071 1
+ 17 18106
= 19107 19108
spec 16106 5914 16107
spec 19109 19074 19110
subst 19078 19080 18919 19106 19111
* 51 19069
* 17 19069
+ 19113 19114
* 51 19071
* 127 19071
+ 19116 19117
= 19118 1
+ 19069 19114
+ 19071 19117
= 19121 19107
= 19117 1
+ 69 18554
* 127 1993
+ 724 19125
= 19126 1
+ 5940 18554
+ 1998 19125
= 19129 18138
= 19125 1
* 5940 127
spec 9017 127 9018
* 724 142
= 19134 5976
refl 18564
law 19136
subst 19135 69 5940 6475 19137
= 1 19134
spec 9027 127 9028
subst 19139 18564 18554 19140 19137
subst 19131 18564 19132 19138 19141
subst 19131 19132 5930 19133 19142
refl 19128
law 19144
subst 19130 18554 5930 19143 19145
+ 1 19125
= 19126 19147
refl 19124
law 19149
subst 19148 69 5940 6475 19150
subst 19127 19128 19074 19146 19151
* 127 25
+ 724 668
= 19153 19154
spec 17007 5 17008
spec 19155 5914 19156
subst 19123 19124 19074 19152 19157
refl 19120
law 19159
subst 19122 19114 19074 19158 19160
+ 1 19117
= 19118 19162
= 19116 1
+ 373 18228
* 51 1993
+ 13492 19166
= 19167 1
+ 5 18228
+ 17 19166
= 19170 25
spec 56 5914 2635
refl 19169
law 19173
subst 19171 18228 5914 19172 19174
+ 1 19166
= 19167 19176
refl 19165
law 19178
subst 19177 373 5 17564 19179
subst 19168 19169 19069 19175 19180
spec 17571 5914 17577
subst 19164 19165 19069 19181 19182
refl 19115
law 19184
subst 19163 19113 19069 19183 19185
subst 19119 19120 19075 19161 19186
spec 19051 19069 19052
subst 19073 19115 19075 19187 19188
subst 19073 19075 18919 19112 19189
* 12804 2643
* 12806 18755
= 19192 17651
= 18755 1
* 12806 5
* 12851 17
= 19196 1
+ 373 163
+ 13492 161
= 19199 1
+ 5 163
+ 17 161
= 19202 25
refl 19201
law 19204
subst 19203 163 5914 12036 19205
+ 1 161
= 19199 19207
refl 19198
law 19209
subst 19208 373 5 17564 19210
subst 19200 19201 19069 19206 19211
spec 17671 5 17672
subst 19197 19198 19069 19212 19213
= 18755 1379
refl 2643
law 19216
subst 19215 276 12806 17155 19217
subst 19194 19195 19069 19214 19218
refl 19191
law 19220
subst 19193 2643 19069 19219 19221
* 1 18755
= 18907 19223
refl 18901
law 19225
subst 19224 183 12804 12841 19226
subst 18909 19191 19070 19222 19227
subst 18909 19070 18919 19190 19228
subst 18909 18919 18910 19068 19229
subst 18909 18910 13589 18916 19230
subst 18908 18901 13589 19231 19226
* 15152 1
= 19233 18781
= 1 18904
= 18904 1
* 392 276
* 19237 13589
* 479 253
* 19239 15152
* 1 15152
= 19240 19241
spec 8893 276 8894
refl 19238
law 19244
subst 19242 19237 13589 19243 19245
= 1 19240
* 19239 1
* 479 264
= 19248 19249
spec 8920 276 8921
spec 19250 13589 19251
subst 19247 19238 18902 19252 19245
subst 19236 19238 18722 19246 19253
refl 18902
law 19255
subst 19235 18902 18722 19254 19256
refl 18723
law 19258
subst 19234 18722 18902 19257 19259
subst 18906 13589 18901 19232 19260
* 18755 1
* 14151 19262
* 18907 2142
= 19263 19264
* 14197 59
* 261 2704
= 19266 19267
all 19268
* 256 17
* 19270 59
* 551 70
= 19271 19272
all 19273
all 19274
spec 730 183 2635
spec 19275 392 19276
spec 19269 2643 19277
spec 19265 18764 19278
subst 18900 18903 18723 19261 19279
refl 18785
law 19281
subst 18899 18785 18723 19280 19282
refl 18779
law 19284
subst 18898 18723 18785 19283 19285
subst 18784 18787 18770 18896 19286
+ 18776 1
= 18777 19288
refl 18775
law 19290
subst 19289 18721 18724 2635 19291
subst 18778 18779 18770 19287 19292
+ 18757 1
* 15153 19294
+ 18776 18874
= 19295 19296
* 18745 8
+ 18746 18880
= 19298 19299
all 19300
spec 74 13590 2635
spec 19301 18765 19302
spec 19297 1 19303
subst 18773 18775 18770 19293 19304
mp 18771 18772 19305
intro 19306
mp 18763 18767 19307
intro 19308
mp 18754 2635 19309
intro 19310
gen 19311
mp 18727 18743 19312
intro 19313
dne 19314
mp 18720 2635 19315
intro 19316
gen 19317
mp 18622 18711 19318
intro 19319
dne 19320
mp 18619 2635 19321
intro 19322
gen 19323
mp 248 2635 19324
intro 19325
dne 19326
intro 19327
intro 19328
intro 19329
intro 19330
gen 19331
gen 19332
gen 19333
gen 19334
mp 772 18609 19335
intro 19336
* 1870 69
= 19338 1
* 127 83
* 127 69
* 142 19341
= 19342 1
* 127 5942
* 161 163
= 1 19345
spec 12042 70 12043
refl 726
law 19348
subst 19346 726 19344 19347 19349
= 19342 1428
= 19341 1
* 17 163
= 1 19353
= 19353 1
= 19353 70
refl 5942
law 19357
subst 19356 70 1379 6594 19358
subst 19355 18552 18420 18573 19359
subst 19354 5942 18420 19360 19358
* 17 64
= 18948 1
= 18957 59
refl 2239
law 19365
subst 19364 69 5940 6475 19366
* 1379 5
spec 6968 5 6969
* 70 5
= 18965 1379
refl 19370
law 19372
subst 19371 70 1379 6594 19373
= 1 18965
spec 5960 5 6980
subst 19375 19370 19362 19376 19373
subst 19363 19370 19368 19374 19377
subst 19363 19368 2239 19369 19378
subst 19363 2239 18420 19367 19379
= 19341 668
refl 83
law 19382
subst 19381 59 64 5953 19383
subst 19352 19362 18420 19380 19384
subst 19352 18420 5942 19361 19385
refl 19340
law 19387
subst 19351 83 5942 19386 19388
subst 19343 19344 726 19350 19389
spec 17487 59 17488
subst 19339 19340 726 19390 19391
gen 19392
gen 19393
gen 19394
gen 19395
mp 731 19337 19396
intro 19397
* 17 18072
s 19399
= 8103 19400
imp 19401 89
all 19402
imp 19403 89
s 59
* 6 19405
= 19406 717
spec 19402 19405 2635
s 64
* 208 19409
* 1 1
* 1 19411
s 19412
= 19410 19413
* 6 5
s 19415
* 13829 19416
= 19417 1
+ 19411 19412
+ 19411 19419
+ 19411 19420
+ 1 19421
+ 1 19422
+ 1 19423
+ 51 19424
+ 51 19425
* 208 208
* 208 19427
s 19428
* 6 6
* 6 19430
s 19431
= 1 19432
= 19432 1
+ 19425 51
+ 715 716
+ 715 19436
+ 715 19437
+ 5 19438
+ 5 19439
+ 5 19440
+ 51 19441
+ 19442 51
= 19443 1
+ 19424 51
+ 51 19445
+ 19441 51
+ 51 19447
= 19448 445
= 19447 1
+ 51 19423
+ 1 19451
spec 17607 19423 17609
+ 19423 51
+ 1 19454
+ 19440 51
+ 5 19456
= 19457 8
= 19456 1
+ 51 19422
+ 1 19460
spec 17607 19422 17609
+ 19422 51
+ 1 19463
+ 19439 51
+ 5 19465
= 19466 8
= 19465 1
+ 51 19421
+ 1 19469
spec 17607 19421 17609
+ 19421 51
+ 1 19472
+ 19438 51
+ 5 19474
= 19475 8
= 19474 1
+ 51 19420
+ 19411 19478
+ 715 445
+ 715 1
+ 51 19481
= 19480 19482
+ 18072 8
+ 18072 1
+ 5 19485
= 19484 19486
all 19487
spec 34 19411 2635
spec 19488 51 19489
spec 19483 19420 19490
+ 19420 51
+ 19411 19492
+ 19437 51
+ 715 19494
= 19495 19481
= 19494 1
+ 51 19419
+ 19411 19498
spec 19483 19419 19490
+ 19419 51
+ 19411 19501
+ 19436 51
+ 715 19503
= 19504 19481
= 19503 1
+ 51 19412
+ 19411 19507
spec 19483 19412 19490
+ 19412 51
+ 19411 19510
+ 716 51
+ 715 19512
= 19513 19481
+ 716 1
+ 1 716
= 19515 19516
spec 15 19412 2635
spec 19517 51 19518
refl 19511
law 19520
subst 19514 19510 19507 19519 19521
+ 19436 1
+ 715 19515
= 19523 19524
+ 18072 5
+ 19526 1
= 19527 19484
all 19528
spec 23 19411 2635
spec 19529 19412 19530
spec 19525 51 19531
subst 19506 19511 19508 19522 19532
subst 19506 19508 19498 19509 19533
refl 19502
law 19535
subst 19505 19501 19498 19534 19536
+ 19437 1
+ 715 19523
= 19538 19539
spec 19529 19419 19530
spec 19540 51 19541
subst 19497 19502 19499 19537 19542
subst 19497 19499 19478 19500 19543
refl 19493
law 19545
subst 19496 19492 19478 19544 19546
+ 19438 1
+ 715 19538
= 19548 19549
spec 19529 19420 19530
spec 19550 51 19551
subst 19477 19493 19479 19547 19552
subst 19477 19479 19469 19491 19553
refl 19473
law 19555
subst 19476 19472 19469 19554 19556
+ 19439 1
+ 5 19548
= 19558 19559
spec 22 19421 16148
spec 19560 51 19561
subst 19468 19473 19470 19557 19562
subst 19468 19470 19460 19471 19563
refl 19464
law 19565
subst 19467 19463 19460 19564 19566
+ 19440 1
+ 5 19558
= 19568 19569
spec 22 19422 16148
spec 19570 51 19571
subst 19459 19464 19461 19567 19572
subst 19459 19461 19451 19462 19573
refl 19455
law 19575
subst 19458 19454 19451 19574 19576
+ 19441 1
+ 5 19568
= 19578 19579
spec 22 19423 16148
spec 19580 51 19581
subst 19450 19455 19452 19577 19582
subst 19450 19452 19425 19453 19583
refl 19446
law 19585
subst 19449 19445 19425 19584 19586
+ 19442 1
+ 51 19578
= 19588 19589
spec 18121 19424 18122
spec 19590 51 19591
subst 19444 19446 19426 19587 19592
s 19425
= 1 19443
+ 19425 0
s 19596
+ 19442 0
s 19598
= 19599 208
add0 19425
law 19601
refl 19597
law 19603
subst 19600 19596 19425 19602 19604
addS 19425 0
law 19606
subst 19444 19597 19594 19605 19607
refl 19435
law 19609
subst 19595 19435 19594 19608 19610
= 19432 208
= 19431 1
+ 1 19411
+ 1 19614
+ 51 19615
* 445 19616
+ 5 715
+ 5 19618
+ 51 19619
* 16358 19620
= 19621 1
+ 1 19420
+ 19616 19623
+ 5 19437
+ 19620 19625
= 19626 1
+ 19615 19623
+ 51 19628
+ 19619 19625
+ 51 19630
= 19631 445
= 19630 1
+ 19614 19623
+ 1 19634
+ 19618 19625
+ 5 19636
= 19637 8
= 19636 1
+ 19411 19623
+ 1 19640
+ 715 19625
+ 5 19642
= 19643 8
+ 715 8
+ 5 19481
= 19645 19646
spec 19488 1 19489
spec 19647 19420 19648
refl 19641
law 19650
subst 19644 19640 19422 19649 19651
+ 19618 1
= 19653 19646
spec 22 19411 16148
spec 19654 19623 19655
subst 19639 19641 19423 19652 19656
refl 19635
law 19658
subst 19638 19634 19423 19657 19659
+ 19619 1
+ 5 19653
= 19661 19662
spec 22 19614 16148
spec 19663 19623 19664
subst 19633 19635 19424 19660 19665
refl 19629
law 19667
subst 19632 19628 19424 19666 19668
+ 19620 1
+ 51 19661
= 19670 19671
spec 18121 19615 18122
spec 19672 19623 19673
subst 19627 19629 19425 19669 19674
* 51 19616
* 1 19616
+ 19676 19677
* 51 19620
* 5 19620
+ 19679 19680
= 19681 1
+ 19616 19677
+ 19620 19680
= 19684 19670
= 19680 1
* 1 19615
+ 52 19687
* 5 19619
+ 16198 19689
= 19690 1
+ 1 19687
+ 5 19689
= 19693 8
= 19689 1
* 1 19614
+ 19411 19696
* 5 19618
+ 715 19698
= 19699 19481
* 5 8
+ 715 59
= 19701 19702
spec 73 1 16250
spec 19703 19411 19704
refl 19697
law 19706
subst 19700 19696 19419 19705 19707
spec 19703 19614 19704
subst 19695 19697 19420 19708 19709
refl 19692
law 19711
subst 19694 19687 19420 19710 19712
+ 1 19689
= 19690 19714
refl 19688
law 19716
subst 19715 52 1 16258 19717
subst 19691 19692 19623 19713 19718
spec 16265 19615 16266
subst 19686 19688 19623 19719 19720
refl 19683
law 19722
subst 19685 19677 19623 19721 19723
+ 1 19680
= 19681 19725
= 19679 1
* 51 19615
+ 18225 19728
* 51 19619
+ 18225 19730
= 19731 1
+ 51 19728
+ 51 19730
= 19734 445
= 19730 1
* 51 19614
+ 55 19737
* 51 19618
+ 373 19739
= 19740 1
+ 1 19737
+ 5 19739
= 19743 8
= 19739 1
* 51 19411
+ 55 19746
* 51 715
+ 373 19748
= 19749 1
+ 1 19746
+ 5 19748
= 19752 8
spec 56 19411 2635
refl 19751
law 19755
subst 19753 19746 19411 19754 19756
+ 1 19748
= 19749 19758
refl 19747
law 19760
subst 19759 55 1 16729 19761
subst 19750 19751 19614 19757 19762
spec 17575 1 17576
spec 17574 19411 19764
subst 19745 19747 19614 19763 19765
refl 19742
law 19767
subst 19744 19737 19614 19766 19768
+ 1 19739
= 19740 19770
refl 19738
law 19772
subst 19771 55 1 16729 19773
subst 19741 19742 19615 19769 19774
spec 17574 19614 19764
subst 19736 19738 19615 19775 19776
refl 19733
law 19778
subst 19735 19728 19615 19777 19779
+ 1 19730
= 19731 19781
refl 19729
law 19783
subst 19782 18225 51 18240 19784
subst 19732 19733 19616 19780 19785
spec 18247 19615 18248
subst 19727 19729 19616 19786 19787
refl 19678
law 19789
subst 19726 19676 19616 19788 19790
subst 19682 19683 19624 19724 19791
spec 16362 1 16363
spec 16361 19616 19793
subst 19622 19678 19624 19792 19794
subst 19622 19624 19425 19675 19795
* 445 19427
* 16358 19430
= 19798 16359
= 19430 1
* 445 445
* 16358 16358
= 19802 1
+ 445 19614
spec 18120 19614 18677
* 1 445
+ 18245 19806
* 51 16358
* 5 16358
+ 19808 19809
= 19810 1
+ 445 19806
+ 16358 19809
= 19813 18119
= 19809 1
+ 52 19411
+ 16198 715
+ 1 715
= 19817 19818
refl 19816
law 19820
subst 19819 52 1 16258 19821
spec 16265 1 16266
subst 19815 19816 19614 19822 19823
refl 19812
law 19825
subst 19814 19806 19614 19824 19826
+ 1 19809
= 19810 19828
= 19808 1
+ 18225 373
= 19831 1
+ 51 55
+ 51 373
= 19834 445
refl 19833
law 19836
subst 19835 55 1 16729 19837
+ 1 373
= 19831 19839
refl 18246
law 19841
subst 19840 18225 51 18240 19842
subst 19832 19833 445 19838 19843
spec 18247 1 18248
subst 19830 18246 445 19844 19845
refl 19807
law 19847
subst 19829 18245 445 19846 19848
subst 19811 19812 19804 19827 19849
spec 16361 445 19793
subst 19803 19807 19804 19850 19851
subst 19803 19804 19616 19805 19852
* 445 208
* 16358 6
= 19855 16359
refl 19854
law 19857
subst 19856 208 445 18700 19858
* 1 6
= 19430 19860
refl 19427
law 19862
subst 19861 208 445 18700 19863
subst 19800 19854 19801 19859 19864
subst 19800 19801 19616 19853 19865
refl 19797
law 19867
subst 19799 19427 19616 19866 19868
* 1 19430
= 19431 19870
refl 19428
law 19872
subst 19871 208 445 18700 19873
subst 19613 19797 19617 19869 19874
subst 19613 19617 19425 19796 19875
refl 19429
law 19877
subst 19612 19428 19425 19876 19878
subst 19434 19594 19435 19611 19879
subst 19434 19435 19426 19593 19880
subst 19433 19429 19426 19881 19878
+ 51 445
+ 51 19614
* 19883 19884
+ 51 16358
+ 51 19618
* 19886 19887
= 19888 1
+ 1 19623
+ 51 19890
+ 19884 19891
+ 5 19625
+ 51 19893
+ 19887 19894
= 19895 1
+ 19614 19891
+ 51 19897
+ 19618 19894
+ 51 19899
= 19900 445
= 19899 1
+ 19411 19891
+ 1 19903
+ 715 19894
+ 5 19905
= 19906 8
= 19905 1
+ 19411 19890
+ 51 19909
+ 715 19893
+ 51 19911
= 19912 445
= 19911 1
spec 19647 19623 19648
subst 19914 19641 19423 19652 19915
refl 19910
law 19917
subst 19913 19909 19423 19916 19918
spec 19483 19890 19490
subst 19908 19910 19451 19919 19920
refl 19904
law 19922
subst 19907 19903 19451 19921 19923
spec 19654 19891 19655
subst 19902 19904 19452 19924 19925
subst 19902 19452 19425 19453 19926
refl 19898
law 19928
subst 19901 19897 19425 19927 19929
+ 19887 1
+ 51 19653
= 19931 19932
spec 18121 19614 18122
spec 19933 19891 19934
subst 19896 19898 19426 19930 19935
* 51 19884
* 445 19884
+ 19937 19938
* 51 19887
* 16358 19887
+ 19940 19941
= 19942 1
+ 19884 19938
+ 19887 19941
= 19945 19931
= 19941 1
+ 1 19419
+ 19884 19948
+ 5 19436
+ 19887 19950
= 19951 1
+ 19614 19948
+ 51 19953
+ 19618 19950
+ 51 19955
= 19956 445
= 19955 1
+ 19411 19948
+ 1 19959
+ 715 19950
+ 5 19961
= 19962 8
spec 19647 19419 19648
refl 19960
law 19965
subst 19963 19959 19623 19964 19966
spec 19654 19948 19655
subst 19958 19960 19890 19967 19968
refl 19954
law 19970
subst 19957 19953 19890 19969 19971
spec 19933 19948 19934
subst 19952 19954 19891 19972 19973
* 1 19884
+ 19937 19975
* 5 19887
+ 19940 19977
= 19978 1
+ 19884 19975
+ 19887 19977
= 19981 19931
= 19977 1
+ 52 19696
+ 16198 19698
= 19985 1
+ 1 19696
+ 5 19698
= 19988 8
refl 19987
law 19990
subst 19989 19696 19419 19705 19991
+ 1 19698
= 19985 19993
refl 19984
law 19995
subst 19994 52 1 16258 19996
subst 19986 19987 19948 19992 19997
spec 16265 19614 16266
subst 19983 19984 19948 19998 19999
refl 19980
law 20001
subst 19982 19975 19948 20000 20002
+ 1 19977
= 19978 20004
= 19940 1
+ 18225 19737
+ 18225 19739
= 20008 1
+ 51 19737
+ 51 19739
= 20011 445
refl 20010
law 20013
subst 20012 19737 19614 19766 20014
= 20008 19770
refl 20007
law 20017
subst 20016 18225 51 18240 20018
subst 20009 20010 19884 20015 20019
spec 18247 19614 18248
subst 20006 20007 19884 20020 20021
refl 19976
law 20023
subst 20005 19937 19884 20022 20024
subst 19979 19980 19949 20003 20025
spec 16361 19884 19793
subst 19947 19976 19949 20026 20027
subst 19947 19949 19891 19974 20028
refl 19944
law 20030
subst 19946 19938 19891 20029 20031
+ 1 19941
= 19942 20033
refl 19939
law 20035
subst 20034 19937 19884 20022 20036
subst 19943 19944 19892 20032 20037
* 19886 1
+ 55 16359
= 20039 20040
spec 16362 445 16363
spec 20041 19884 20042
subst 19889 19939 19892 20038 20043
subst 19889 19892 19426 19936 20044
* 208 1
s 20046
* 19883 20047
* 19886 19416
= 20049 20039
= 19416 1
+ 19614 51
+ 19618 51
= 20053 1
+ 51 19411
+ 1 20055
spec 17607 19411 17609
+ 19411 51
+ 1 20058
+ 715 51
+ 5 20060
= 20061 8
= 19481 19818
spec 15 19411 2635
spec 20063 51 20064
refl 20059
law 20066
subst 20062 20058 20055 20065 20067
spec 19654 51 19655
subst 20054 20059 20056 20068 20069
subst 20054 20056 19884 20057 20070
s 19614
= 1 20053
+ 19614 0
s 20074
+ 19618 0
s 20076
= 20077 208
add0 19614
law 20079
refl 20075
law 20081
subst 20078 20074 19614 20080 20082
addS 19614 0
law 20084
subst 20054 20075 20072 20083 20085
refl 20052
law 20087
subst 20073 20052 20072 20086 20088
= 19416 208
= 19415 1
* 445 1
* 16358 5
= 20093 1
+ 55 19411
+ 373 715
= 20096 19818
refl 20095
law 20098
subst 20097 55 1 16729 20099
spec 16361 1 19793
subst 20094 20095 19614 20100 20101
= 19415 64
refl 20046
law 20104
subst 20103 208 445 18700 20105
subst 20091 20092 19614 20102 20106
refl 20047
law 20108
subst 20090 20046 19614 20107 20109
subst 20051 20072 20052 20089 20110
subst 20051 20052 19884 20071 20111
refl 20048
law 20113
subst 20050 20047 19884 20112 20114
* 1 19416
= 19417 20116
s 208
= 13829 1
+ 445 51
+ 16358 51
= 20121 1
+ 51 18681
+ 51 18655
= 20124 445
refl 20123
law 20126
subst 20125 18681 445 18683 20127
spec 18120 51 18677
subst 20122 20123 19883 20128 20129
s 445
= 1 20121
+ 445 0
s 20133
+ 16358 0
s 20135
= 20136 208
add0 445
law 20138
refl 20134
law 20140
subst 20137 20133 445 20139 20141
addS 445 0
law 20143
subst 20122 20134 20131 20142 20144
refl 20120
law 20146
subst 20132 20120 20131 20145 20147
= 13829 208
refl 20118
law 20150
subst 20149 208 445 18700 20151
subst 20119 20131 20120 20148 20152
subst 20119 20120 19883 20130 20153
* 20118 20047
refl 20155
law 20156
subst 20117 20118 19883 20154 20157
subst 19418 20048 19885 20115 20158
subst 19418 19885 19426 20045 20159
subst 19418 19426 19429 19882 20160
subst 19414 208 5 10258 20161
mp 19407 19408 20162
intro 20163
mp 19404 2635 20164
intro 20165
gen 20166
mp 211 10251 20167
intro 20168
dne 20169
intro 20170
gen 20171
mp 723 19398 20172
intro 20173
spec 213 1 2635
mp 207 20175 8372
intro 20176
gen 20177
mp 714 20174 20178
intro 20179
= 8 276
imp 20181 89
all 20182
imp 20183 89
imp 20184 698
imp 659 20185
all 20186
imp 20187 702
imp 20188 89
imp 20189 89
imp 659 20190
imp 20191 89
imp 20192 89
all 20193
imp 20194 89
imp 710 20195
all 20196
imp 1632 698
imp 659 20198
all 20199
imp 20200 215
imp 20201 89
imp 20202 89
imp 659 20203
imp 20204 89
imp 20205 89
all 20206
imp 20207 89
ind 710
= 59 183
imp 20210 89
all 20211
imp 20212 89
imp 1632 20213
imp 659 20214
all 20215
imp 117 89
imp 20216 20217
imp 20218 89
imp 20219 89
imp 449 20220
imp 20221 89
spec 20206 208 2635
mp 449 2635 18624
= 445 0
imp 20225 89
all 20226
imp 20227 89
spec 196 0 2635
spec 8028 1 8029
spec 8027 0 20230
mp 659 20231 2635
mp 1632 20232 2635
mp 20228 20229 20233
intro 20234
dne 20235
intro 20236
intro 20237
gen 20238
mp 20216 2635 20239
mp 117 20240 15523
intro 20241
mp 20219 20224 20242
intro 20243
mp 20222 20223 20244
intro 20245
mp 20208 20209 20246
= 8 253
imp 20248 89
all 20249
imp 20250 89
imp 20251 698
imp 659 20252
all 20253
imp 915 89
imp 20254 20255
imp 20256 89
imp 20257 89
imp 659 20258
imp 20259 89
imp 20260 89
all 20261
imp 20262 89
* 5 183
= 445 20264
imp 20265 89
all 20266
imp 20267 89
* 17 276
= 59 20269
imp 20270 89
all 20271
imp 20272 89
imp 20184 20273
imp 659 20274
all 20275
= 128 20264
imp 20277 89
all 20278
imp 20279 89
imp 20280 89
imp 20276 20281
imp 20282 89
imp 20283 89
imp 20268 20284
imp 20285 89
spec 20261 19860 2635
spec 666 1 2635
spec 665 6 20288
mp 659 20289 2635
spec 449 5 2635
mp 8392 20290 20291
mp 20268 2635 20292
= 1 183
imp 20294 89
spec 6492 183 6494
imp 739 787
imp 659 20297
spec 20298 1 2635
mp 659 20299 2635
spec 681 17 7142
spec 224 183 17953
mp 20184 20302 2635
mp 20295 20303 2635
mp 293 20301 20304
mp 694 20300 20305
mp 698 20296 20306
mp 20273 2635 20307
intro 20308
= 64 20264
spec 20271 5 2635
= 1379 20269
subst 4047 1 183 2635 4056
* 1 276
= 281 20314
spec 66 183 2635
spec 20315 5 20316
subst 20312 183 1 20313 20317
mp 20310 20311 20318
intro 20319
mp 20273 2635 20320
intro 20321
mp 20295 20309 20322
intro 20323
dne 20324
intro 20325
intro 20326
gen 20327
mp 20276 2635 20328
= 8 20264
imp 20330 89
all 20331
imp 20332 89
spec 14677 1 14678
spec 15681 19860 20334
mp 136 20335 2635
spec 689 1 2635
spec 688 6 20337
mp 8392 20338 20291
mp 20333 20336 20339
mp 20280 20329 20340
intro 20341
mp 20283 20293 20342
intro 20343
mp 20286 20287 20344
intro 20345
intro 20346
mp 136 2635 2635
intro 20348
intro 20349
mp 703 2635 20350
intro 20351
dne 20352
mp 136 20347 20353
intro 20354
mp 701 2635 2635
intro 20356
intro 20357
mp 703 2635 20358
intro 20359
dne 20360
mp 701 20355 20361
intro 20362
mp 704 2635 2635
intro 20364
intro 20365
mp 706 2635 20366
intro 20367
dne 20368
mp 704 20363 20369
intro 20370
mp 706 2635 14845
intro 20372
dne 20373
mp 659 20371 20374
intro 20375
mp 707 20376 2635
mp 20263 2635 20377
intro 20378
gen 20379
mp 709 2635 20380
intro 20381
dne 20382
intro 20383
gen 20384
mp 20197 20247 20385
gen 20386
mp 712 20180 20387
intro 20388
+ 6507 1
= 20390 69
imp 20391 89
all 20392
imp 20393 89
= 25 6507
imp 20395 89
all 20396
imp 20397 89
= 128 16995
imp 20399 89
all 20400
imp 20401 89
+ 16995 1
= 20403 5
imp 20404 89
all 20405
imp 20406 89
imp 20407 136
imp 20402 20408
spec 15682 16198 15683
spec 20409 59 20410
= 5 16198
imp 1885 136
spec 125 5 2635
spec 20413 16198 20414
= 1 6507
refl 16198
law 20417
subst 20416 16198 5 12541 20418
mp 20412 20415 20419
mp 20398 20411 20420
= 20403 163
imp 20422 89
all 20423
imp 20424 89
imp 659 20425
imp 7026 20426
= 162 1776
imp 20428 89
all 20429
imp 20430 89
imp 123 20431
imp 15726 20432
all 20433
= 7608 163
imp 20435 89
all 20436
imp 20437 89
imp 123 20438
imp 8071 20439
all 20440
all 20441
spec 172 5 2635
spec 20442 5 20443
spec 20434 51 20444
spec 20427 1 20445
mp 7022 20446 7048
mp 659 20447 2635
mp 20394 20421 20448
intro 20449
gen 20450
gen 20451
mp 690 20389 20452
intro 20453
+ 12824 1
= 20455 18655
imp 20456 89
all 20457
imp 20458 89
= 9773 18
imp 20460 89
all 20461
imp 20462 89
imp 20463 1329
all 20464
spec 181 5 2635
spec 20465 1 20466
spec 179 51 20467
= 184 18655
imp 20469 89
all 20470
imp 20471 89
= 20455 183
imp 20473 89
all 20474
imp 20475 89
+ 12826 1
= 20477 276
imp 20478 89
all 20479
imp 20480 89
= 20477 5
imp 20482 89
all 20483
imp 20484 89
imp 7157 20485
imp 20481 20486
+ 12863 1
= 20488 17
imp 20489 89
all 20490
imp 20491 89
= 20488 5
imp 20493 89
all 20494
imp 20495 89
imp 123 20496
imp 20492 20497
all 20498
spec 140 18655 2635
spec 20499 6 20500
spec 20487 18681 20501
= 18655 6
imp 18658 20485
spec 125 18655 2635
spec 20504 6 20505
refl 6
law 20507
subst 20294 6 16358 18670 20508
subst 18658 16358 6 20509 18656
mp 20503 20506 20510
mp 20476 20502 20511
= 7 18655
imp 20513 89
all 20514
imp 20515 89
imp 201 7157
imp 8087 20517
spec 14930 208 14931
spec 20518 18681 20519
mp 188 20520 2635
= 208 18681
imp 18680 201
spec 125 208 2635
spec 20523 18681 20524
subst 18684 18681 445 18683 18698
subst 18680 445 18681 20526 18700
mp 20522 20525 20527
mp 20516 20521 20528
mp 20472 20512 20529
mp 20459 20468 20530
intro 20531
gen 20532
gen 20533
mp 683 20454 20534
intro 20535
= 1428 724
imp 20537 89
all 20538
imp 20539 89
* 127 64
= 20541 69
spec 20538 64 2635
* 142 5940
= 20544 1
* 668 5
* 1776 17
= 20547 1379
refl 20546
law 20549
subst 20548 668 17 2635 20550
= 1 20547
spec 6000 5 6006
subst 20552 20546 20541 20553 20550
subst 20545 20546 69 20551 20554
mp 20542 20543 20555
intro 20556
mp 20540 2635 20557
intro 20558
gen 20559
mp 671 2635 20560
intro 20561
dne 20562
intro 20563
gen 20564
gen 20565
gen 20566
mp 680 20536 20567
intro 20568
+ 18225 1
= 20570 69
imp 20571 89
all 20572
imp 20573 89
= 445 18225
imp 20575 89
all 20576
imp 20577 89
= 20570 5
imp 20579 89
all 20580
imp 20581 89
imp 20582 659
imp 20578 20583
spec 8028 18225 8029
spec 20584 59 20585
= 51 18225
= 51 1
imp 20588 659
spec 125 51 2635
spec 20589 18225 20590
= 1 18225
refl 18225
law 20593
subst 20592 18225 51 18240 20594
mp 20587 20591 20595
mp 20578 20586 20596
= 20570 163
imp 20598 89
all 20599
imp 20600 89
imp 659 20601
imp 849 20602
= 15737 1776
imp 20604 89
all 20605
imp 20606 89
imp 123 20607
imp 735 20608
all 20609
spec 15752 5 15753
spec 20610 51 20611
spec 20603 1 20612
mp 655 20613 2635
mp 659 20614 2635
mp 20574 20597 20615
intro 20616
intro 20617
gen 20618
gen 20619
mp 667 20569 20620
intro 20621
= 51 380
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
imp 378 20627
imp 20628 89
= 51 315
imp 20630 89
all 20631
imp 20632 89
imp 20633 89
imp 313 20634
imp 20635 89
s 5984
+ 20637 1
= 20638 398
imp 20639 89
all 20640
imp 20641 89
+ 403 5984
= 51 20643
imp 20644 89
all 20645
imp 20646 89
imp 20647 89
imp 20642 20648
imp 20649 89
imp 20636 20650
imp 391 20651
all 20652
all 20653
imp 20629 89
imp 20654 20655
imp 20656 89
imp 20657 89
imp 20629 20658
imp 20659 89
imp 20660 89
all 20661
imp 20662 89
spec 648 51 2635
s 18225
= 372 20665
imp 20666 89
all 20667
imp 20668 89
* 1 20665
+ 20670 51
= 51 20671
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
imp 20669 20676
imp 20677 89
* 183 51
s 20679
= 7 20680
imp 20681 89
all 20682
imp 20683 89
* 1 20680
+ 20685 5
= 51 20686
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
imp 20684 20691
imp 20692 89
s 5914
+ 20694 1
* 396 51
s 20696
= 20695 20697
imp 20698 89
all 20699
imp 20700 89
* 1 20697
+ 20702 5914
= 51 20703
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
imp 20701 20708
imp 20709 89
imp 20693 20710
imp 391 20711
all 20712
all 20713
imp 20678 89
imp 20714 20715
imp 20716 89
imp 20717 89
imp 20678 20718
imp 20719 89
spec 20661 51 2635
+ 371 0
= 20722 20665
spec 20667 0 2635
= 20722 1
+ 51 51
= 1 20665
= 20665 1
= 1 20726
= 20726 1
+ 51 0
s 20731
= 20732 208
add0 51
law 20734
refl 20732
law 20736
subst 20733 20731 51 20735 20737
addS 51 0
law 20739
subst 20730 20732 371 20738 20740
refl 20726
law 20742
subst 20729 20726 371 20741 20743
= 20665 208
refl 20665
law 20746
subst 20745 18225 51 18240 20747
subst 20728 371 20726 20744 20748
subst 20727 20665 20726 20749 20747
+ 20726 0
add0 20726
law 20752
= 20722 18686
refl 20722
law 20755
subst 20754 371 20726 20744 20756
subst 20725 20751 20726 20753 20757
subst 20725 20726 20665 20750 20758
mp 20723 20724 20759
intro 20760
mp 20669 2635 20761
* 0 20665
+ 20763 51
= 51 20764
spec 20673 0 2635
= 1 20764
= 20764 1
+ 0 51
spec 3 51 2635
= 20764 18681
= 20763 1
* 0 20726
spec 49 20726 2635
= 20763 48
refl 20763
law 20776
subst 20775 20665 20726 20749 20777
subst 20772 20773 0 20774 20778
refl 20764
law 20780
subst 20771 20763 0 20779 20781
subst 20768 20769 51 20770 20782
subst 20767 20764 51 20783 20781
mp 20765 20766 20784
intro 20785
mp 20675 20762 20786
intro 20787
mp 20678 2635 20788
mp 20714 2635 14943
mp 20678 20790 20788
intro 20791
mp 20717 20789 20792
intro 20793
mp 20720 20721 20794
intro 20795
mp 20663 20664 20796
intro 20797
gen 20798
mp 651 20622 20799
intro 20800
= 254 12600
imp 20802 89
all 20803
imp 20804 89
+ 12605 142
= 17 20806
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
imp 20805 20811
imp 20812 89
imp 20813 89
imp 13131 20814
imp 20815 89
imp 20816 89
imp 387 20817
imp 20818 89
imp 20819 89
all 20820
imp 20821 89
imp 20822 89
all 20823
imp 20824 89
imp 13142 119
imp 20825 20826
all 20827
all 20828
imp 617 20829
all 20830
imp 391 495
all 20832
all 20833
= 254 374
imp 20835 89
all 20836
imp 20837 89
+ 379 142
= 17 20839
imp 20840 89
all 20841
imp 20842 89
imp 20843 89
imp 20838 20844
imp 20845 89
imp 20846 89
imp 20834 20847
imp 20848 89
imp 20849 89
imp 387 20850
imp 20851 89
imp 20852 89
all 20853
imp 20854 89
imp 20855 89
all 20856
imp 20857 89
imp 20834 429
imp 20859 89
imp 20860 89
imp 387 20861
imp 20862 89
imp 20863 89
all 20864
imp 20865 89
imp 20866 89
all 20867
imp 20868 89
imp 20869 119
imp 20858 20870
all 20871
all 20872
ind 617
imp 12443 441
spec 443 17 2635
spec 20875 1 20876
mp 20869 20877 2635
subst 4047 1 51 20878 4056
spec 20875 5 20876
mp 20858 20880 2635
subst 1885 51 1 20879 20881
intro 20882
intro 20883
gen 20884
gen 20885
mp 20873 20874 20886
imp 1183 1367
imp 20888 89
imp 20889 89
imp 387 20890
imp 20891 89
imp 20892 89
all 20893
imp 20894 89
imp 20895 89
all 20896
imp 20897 89
= 17 5976
imp 20899 89
imp 20898 20900
imp 20901 89
imp 20902 89
all 20903
= 416 11525
imp 20905 89
all 20906
imp 20907 89
+ 11530 127
= 17 20909
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
imp 20908 20914
imp 20915 89
imp 20916 89
imp 13248 20917
imp 20918 89
imp 20919 89
imp 387 20920
imp 20921 89
imp 20922 89
all 20923
imp 20924 89
imp 20925 89
all 20926
imp 20927 89
imp 1323 12586
imp 20929 89
imp 20930 89
all 20931
imp 20932 89
imp 20928 20933
imp 478 1265
all 20935
all 20936
imp 20937 515
imp 20938 89
imp 20939 89
imp 387 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
imp 20945 89
all 20946
imp 20947 89
imp 1586 12627
imp 20949 89
imp 20950 89
all 20951
imp 20952 89
imp 20948 20953
all 20954
spec 588 127 2635
spec 20955 17 20956
spec 20934 5 20957
mp 20825 20958 2635
= 17 8266
imp 20960 89
imp 1323 20961
imp 20962 89
imp 20963 89
all 20964
= 254 11525
imp 20966 89
all 20967
imp 20968 89
+ 11530 142
= 17 20970
imp 20971 89
all 20972
imp 20973 89
imp 20974 89
imp 20969 20975
imp 20976 89
imp 20977 89
imp 13248 20978
imp 20979 89
imp 20980 89
imp 387 20981
imp 20982 89
imp 20983 89
all 20984
imp 20985 89
imp 20986 89
all 20987
imp 20988 89
imp 13311 89
imp 13353 20990
imp 20991 89
imp 20992 89
imp 387 20993
imp 20994 89
imp 20995 89
all 20996
imp 20997 89
imp 20998 89
all 20999
imp 21000 89
imp 11424 12627
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
imp 21001 21006
spec 12656 127 12657
spec 21007 5 21008
mp 20989 21009 2635
= 127 17
= 8873 1
mp 20960 2635 2635
intro 21013
intro 21014
mp 20962 2635 21015
intro 21016
dne 21017
subst 1659 17 8266 21018 8406
= 8873 8899
imp 1295 11271
imp 21021 89
imp 21022 89
imp 387 21023
imp 21024 89
imp 21025 89
all 21026
imp 21027 89
imp 21028 89
all 21029
imp 21030 89
= 3894 2741
imp 21032 89
all 21033
imp 21034 89
+ 2746 255
= 17 21036
imp 21037 89
all 21038
imp 21039 89
imp 21040 89
imp 21035 21041
imp 21042 89
imp 21043 89
imp 11413 21044
imp 21045 89
imp 21046 89
imp 387 21047
imp 21048 89
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
all 21053
imp 21054 89
imp 11424 1885
imp 21055 21056
imp 11599 12184
imp 21058 89
imp 21059 89
imp 387 21060
imp 21061 89
imp 21062 89
all 21063
imp 21064 89
imp 21065 89
all 21066
imp 21067 89
imp 11610 119
imp 21068 21069
all 21070
spec 21071 5 2635
spec 21057 1 21072
= 127 620
imp 21074 89
imp 21031 21075
mp 21031 2635 2635
intro 21077
intro 21078
mp 21076 2635 21079
intro 21080
dne 21081
mp 21031 21073 21082
mp 1323 2635 2635
intro 21084
intro 21085
mp 20962 2635 21086
intro 21087
dne 21088
mp 1323 21083 21089
refl 620
law 21091
subst 21020 5 1 21090 21092
subst 21012 8266 17 21019 21093
mp 21074 2635 2635
intro 21095
intro 21096
mp 21076 2635 21097
intro 21098
dne 21099
subst 9884 620 17 21094 21100
mp 21011 2635 21101
intro 21102
gen 21103
mp 20965 21010 21104
intro 21105
dne 21106
mp 37 2635 21107
intro 21108
gen 21109
mp 20904 20959 21110
intro 21111
dne 21112
intro 21113
intro 21114
gen 21115
gen 21116
intro 21117
gen 21118
mp 20831 20887 21119
gen 21120
mp 619 20801 21121
intro 21122
imp 20904 89
= 127 8266
imp 21125 89
imp 1323 21126
imp 21127 89
imp 21128 89
all 21129
imp 21130 89
s 19270
= 7 21132
imp 21133 89
all 21134
imp 21135 89
* 1 21132
+ 21137 5
= 127 21138
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
imp 21136 21143
imp 21144 89
imp 21145 89
all 21146
imp 13424 89
all 21148
imp 21149 89
all 21150
spec 472 5 2635
spec 21151 1 21152
spec 470 127 21153
= 142 8899
imp 21155 89
imp 11424 21156
imp 21157 89
imp 21158 89
all 21159
imp 21160 89
spec 21159 1 2635
= 142 380
imp 21163 89
all 21164
imp 21165 89
imp 21166 89
imp 378 21167
imp 21168 89
= 392 315
imp 21170 89
all 21171
imp 21172 89
imp 21173 89
imp 313 21174
imp 21175 89
= 392 1107
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
imp 1106 21181
imp 21182 89
imp 21176 21183
imp 1180 21184
all 21185
all 21186
= 184 1185
imp 21188 89
all 21189
imp 21190 89
+ 1190 17
= 142 21192
imp 21193 89
all 21194
imp 21195 89
imp 21196 89
imp 21191 21197
imp 21198 89
imp 21199 89
imp 21187 21200
imp 21201 89
imp 21202 89
imp 21169 21203
imp 21204 89
imp 21205 89
all 21206
imp 21207 89
spec 1321 17 2635
= 372 13493
imp 21210 89
all 21211
imp 21212 89
+ 13498 51
= 127 21214
imp 21215 89
all 21216
imp 21217 89
imp 21218 89
imp 21213 21219
imp 21220 89
* 396 142
s 21222
= 534 21223
imp 21224 89
all 21225
imp 21226 89
* 1 21223
+ 21228 532
= 255 21229
imp 21230 89
all 21231
imp 21232 89
imp 21233 89
imp 21227 21234
imp 21235 89
imp 1025 21236
imp 530 21237
all 21238
all 21239
imp 21240 21146
imp 21241 89
imp 21242 89
imp 21221 21243
imp 21244 89
spec 21206 5 2635
mp 21221 2635 2635
= 416 2451
imp 21248 89
all 21249
imp 21250 89
* 13537 255
s 21252
= 1102 21253
imp 21254 89
all 21255
imp 21256 89
* 1 21253
+ 21258 1100
= 392 21259
imp 21260 89
all 21261
imp 21262 89
imp 21263 89
imp 21257 21264
imp 21265 89
imp 14236 21266
imp 21251 21267
* 396 392
s 21269
= 1252 21270
imp 21271 89
all 21272
imp 21273 89
* 1 21270
+ 21275 1250
= 479 21276
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
imp 21274 21281
imp 21282 89
imp 882 21283
imp 11562 21284
all 21285
spec 21286 5 2635
spec 21268 1 21287
= 2097 1296
imp 21289 89
all 21290
imp 21291 89
imp 14468 7157
imp 7860 21293
spec 14930 392 14931
spec 21294 474 21295
mp 530 21296 2635
spec 117 392 2635
mp 21292 21297 21298
mp 12594 21288 21299
mp 1025 21300 2635
intro 21301
intro 21302
gen 21303
gen 21304
mp 21240 2635 21305
mp 21145 21306 2635
intro 21307
mp 21242 21247 21308
intro 21309
mp 21245 21246 21310
intro 21311
mp 21208 21209 21312
intro 21313
mp 1323 2635 21314
* 12598 17
s 21316
= 395 21317
imp 21318 89
all 21319
imp 21320 89
* 1 21317
+ 21322 393
= 127 21323
imp 21324 89
all 21325
imp 21326 89
imp 21327 89
imp 21321 21328
imp 21329 89
= 254 21317
imp 21331 89
all 21332
imp 21333 89
+ 21322 142
= 127 21335
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
imp 21334 21340
imp 21341 89
* 11523 127
s 21343
= 3894 21344
imp 21345 89
all 21346
imp 21347 89
* 1 21344
+ 21349 255
= 142 21350
imp 21351 89
all 21352
imp 21353 89
imp 21354 89
imp 21348 21355
imp 21356 89
= 7 21344
imp 21358 89
all 21359
imp 21360 89
+ 21349 5
= 142 21362
imp 21363 89
all 21364
imp 21365 89
imp 21366 89
imp 21361 21367
imp 21368 89
imp 21369 9884
imp 21357 21370
* 11569 142
s 21372
= 184 21373
imp 21374 89
all 21375
imp 21376 89
* 1 21373
+ 21378 17
= 255 21379
imp 21380 89
all 21381
imp 21382 89
imp 21383 89
imp 21377 21384
imp 21385 89
= 7 21373
imp 21387 89
all 21388
imp 21389 89
+ 21378 5
= 255 21391
imp 21392 89
all 21393
imp 21394 89
imp 21395 89
imp 21390 21396
imp 21397 89
imp 21398 119
imp 21386 21399
all 21400
imp 14236 119
imp 14224 21402
all 21403
all 21404
= 479 344
imp 21406 89
all 21407
imp 21408 89
imp 21409 89
imp 342 21410
imp 21411 89
= 479 356
imp 21413 89
all 21414
imp 21415 89
imp 21416 89
imp 355 21417
imp 21418 89
imp 21419 119
imp 21412 21420
all 21421
all 21422
all 21423
spec 369 17 2635
spec 21424 5 21425
spec 21405 253 21426
spec 21401 127 21427
spec 21371 8266 21428
mp 21342 21429 2635
= 3894 256
imp 21431 89
all 21432
imp 21433 89
= 8161 474
imp 21435 89
all 21436
imp 21437 89
* 474 127
s 21439
= 7 21440
imp 21441 89
all 21442
imp 21443 89
* 1 21440
+ 21445 5
= 142 21446
imp 21447 89
all 21448
imp 21449 89
imp 21450 89
imp 21444 21451
imp 21452 89
= 482 21344
imp 21454 89
all 21455
imp 21456 89
+ 21349 480
= 142 21458
imp 21459 89
all 21460
imp 21461 89
imp 21462 89
imp 21457 21463
imp 21464 89
imp 21453 21465
imp 21438 21466
imp 12594 21237
all 21468
spec 21469 142 2635
spec 21467 1 21470
spec 107 253 2635
mp 21434 21471 21472
mp 21145 21473 2635
mp 21330 21430 21474
mp 21125 21315 21475
intro 21476
mp 21128 21162 21477
intro 21478
mp 21161 2635 21479
intro 21480
gen 21481
mp 21147 21154 21482
intro 21483
dne 21484
intro 21485
mp 514 2635 2635
intro 21487
intro 21488
mp 516 2635 21489
intro 21490
dne 21491
mp 514 21486 21492
intro 21493
mp 498 2635 2635
intro 21495
intro 21496
mp 516 2635 21497
intro 21498
dne 21499
mp 498 21494 21500
intro 21501
mp 517 2635 2635
intro 21503
intro 21504
mp 519 2635 21505
intro 21506
dne 21507
mp 517 21502 21508
intro 21509
mp 519 2635 14126
intro 21511
dne 21512
mp 387 21510 21513
intro 21514
mp 520 21515 2635
mp 21131 2635 21516
intro 21517
gen 21518
mp 522 2635 21519
intro 21520
dne 21521
mp 21124 2635 21522
intro 21523
gen 21524
mp 525 2635 21525
intro 21526
dne 21527
intro 21528
gen 21529
gen 21530
gen 21531
mp 589 21123 21532
intro 21533
imp 331 89
all 21535
+ 826 5
= 21537 17
imp 21538 89
all 21539
imp 21540 89
imp 21541 89
imp 355 21542
imp 21543 89
imp 21544 89
all 21545
imp 21546 89
* 208 5
spec 461 21548 2635
spec 21547 17 21549
imp 363 89
all 21551
imp 21552 89
spec 21551 1 2635
= 21537 255
imp 21555 89
all 21556
imp 21557 89
imp 21558 89
imp 355 21559
imp 21560 89
imp 21561 363
* 752 1
+ 21563 5
= 21564 392
imp 21565 89
all 21566
imp 21567 89
imp 21568 89
imp 13278 21569
imp 21570 89
imp 21571 13287
all 21572
= 324 479
imp 21574 89
all 21575
imp 21576 89
imp 21577 89
imp 313 21578
imp 21579 89
= 479 315
imp 21581 89
all 21582
imp 21583 89
imp 21584 89
imp 313 21585
imp 21586 89
imp 21580 21587
all 21588
all 21589
spec 466 127 2635
spec 21590 17 21591
spec 21573 5 21592
spec 21562 1 21593
mp 331 21594 2635
mp 322 21554 21595
intro 21596
mp 21553 2635 21597
intro 21598
gen 21599
mp 21536 21550 21600
intro 21601
dne 21602
gen 21603
gen 21604
gen 21605
mp 473 21534 21606
intro 21607
mp 313 2635 2635
intro 21609
intro 21610
mp 330 2635 21611
intro 21612
dne 21613
mp 313 2635 21614
mp 328 2635 2635
intro 21616
intro 21617
mp 330 2635 21618
intro 21619
dne 21620
spec 346 1 2635
+ 15628 17
= 21623 42
= 826 343
spec 66 309 2635
spec 21625 1 21626
refl 324
law 21628
subst 21624 323 314 21627 21629
= 1 21623
subst 21631 324 142 2635 21629
subst 2506 324 315 21630 21632
mp 316 21622 21633
intro 21634
mp 348 2635 21635
intro 21636
gen 21637
mp 327 21621 21638
intro 21639
dne 21640
mp 319 21615 21641
intro 21642
intro 21643
gen 21644
gen 21645
gen 21646
gen 21647
mp 467 21608 21648
intro 21649
= 294 183
imp 21651 89
all 21652
imp 21653 89
imp 21654 89
imp 293 21655
imp 21656 89
imp 21657 89
all 21658
imp 21659 89
imp 460 21660
all 21661
= 10263 0
imp 21663 89
all 21664
imp 21665 89
imp 21666 89
imp 10262 21667
imp 21668 89
imp 21669 89
all 21670
imp 21671 89
ind 460
+ 58 0
= 21674 0
imp 21675 89
all 21676
imp 21677 89
imp 21678 89
imp 449 21679
imp 21680 89
spec 21670 0 2635
* 208 0
+ 21683 0
= 21684 0
spec 21676 0 2635
* 6 0
+ 21687 0
= 21688 1
mul0 208
law 21690
add0 21683
law 21692
subst 21689 21683 0 21691 21693
mp 21685 21686 21694
intro 21695
mp 21678 20224 21696
intro 21697
mp 21681 21682 21698
intro 21699
mp 21672 21673 21700
+ 264 5
= 21702 276
imp 21703 89
all 21704
imp 21705 89
imp 21706 89
imp 7141 21707
imp 21708 89
imp 21709 89
all 21710
imp 21711 89
mp 454 2635 2635
intro 21713
intro 21714
mp 456 2635 21715
intro 21716
dne 21717
+ 18828 5
= 21719 253
imp 21720 89
all 21721
imp 21722 89
imp 21723 89
imp 10289 21724
imp 21725 89
imp 21726 89
all 21727
imp 21728 89
= 6 276
imp 21730 89
= 13532 253
imp 21732 89
all 21733
imp 21734 89
+ 264 183
= 21736 276
imp 21737 89
all 21738
imp 21739 89
imp 21740 89
imp 21735 21741
imp 21742 89
spec 21727 6 2635
imp 18654 89
= 13538 5
imp 21746 89
all 21747
imp 21748 89
imp 21745 21749
imp 7157 21750
spec 225 6 2635
spec 21751 276 21752
mp 14879 21753 2635
mp 21731 21754 2635
mp 21735 2635 21755
+ 281 6
= 21757 183
spec 21738 1 2635
+ 261 183
= 21760 1
s 294
+ 261 17
s 21763
= 21764 208
refl 21762
law 21766
subst 21765 294 17 2635 21767
addS 281 5
law 21769
subst 21761 21762 183 21768 21770
mp 21758 21759 21771
intro 21772
mp 21740 21756 21773
intro 21774
mp 21743 21744 21775
intro 21776
mp 21729 2635 21777
intro 21778
+ 264 0
= 21780 276
imp 21781 89
all 21782
imp 21783 89
imp 21784 89
imp 8019 21785
imp 21786 89
spec 21727 0 2635
spec 449 127 2635
mp 8019 2635 21789
* 276 208
+ 21791 0
= 21792 183
spec 21782 208 2635
* 253 6
+ 21795 0
= 21796 1
+ 281 276
+ 261 253
= 21799 1
+ 64 1
+ 64 183
= 21801 21802
= 1 253
subst 20294 6 276 2635 20508
refl 276
law 21806
subst 21804 276 6 21805 21807
+ 58 6
refl 21809
law 21810
subst 21803 6 276 21808 21811
subst 21800 21757 183 21771 21812
mulS 276 1
law 21814
add0 21791
law 21816
subst 21797 21791 21798 21815 21817
subst 21797 21798 183 21813 21818
mp 21793 21794 21819
intro 21820
mp 21784 21790 21821
intro 21822
mp 21787 21788 21823
intro 21824
mp 21729 2635 21825
intro 21826
mp 21731 21779 21827
intro 21828
dne 21829
mp 21729 2635 21830
intro 21831
gen 21832
mp 453 21718 21833
intro 21834
dne 21835
intro 21836
mp 293 2635 2635
intro 21838
intro 21839
mp 456 2635 21840
intro 21841
dne 21842
mp 293 21837 21843
mp 21712 2635 21844
intro 21845
gen 21846
mp 459 2635 21847
intro 21848
dne 21849
intro 21850
gen 21851
mp 21662 21701 21852
gen 21853
mp 462 21650 21854
intro 21855
gen 8398
mp 450 21856 21857
intro 21858
= 5 51
= 17 51
= 254 13493
imp 21862 89
all 21863
imp 21864 89
+ 13498 142
= 127 21866
imp 21867 89
all 21868
imp 21869 89
imp 21870 89
imp 21865 21871
imp 21872 89
imp 13506 4033
imp 21873 21874
= 184 13455
imp 21876 89
all 21877
imp 21878 89
+ 13460 17
= 142 21880
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
imp 21879 21885
imp 21886 89
= 7 13455
imp 21888 89
all 21889
imp 21890 89
+ 13460 5
= 142 21892
imp 21893 89
all 21894
imp 21895 89
imp 21896 89
imp 21891 21897
imp 21898 89
imp 21899 119
imp 21887 21900
all 21901
= 392 344
imp 21903 89
all 21904
imp 21905 89
imp 21906 89
imp 342 21907
imp 21908 89
= 392 356
imp 21910 89
all 21911
imp 21912 89
imp 21913 89
imp 355 21914
imp 21915 89
imp 21916 119
imp 21909 21917
all 21918
all 21919
all 21920
spec 369 5 2635
spec 21921 1 21922
spec 367 0 21923
spec 21902 17 21924
spec 21875 51 21925
mp 428 21926 2635
mp 387 21927 2635
intro 21928
mp 428 2635 2635
intro 21930
intro 21931
mp 430 2635 21932
intro 21933
dne 21934
mp 428 21929 21935
intro 21936
mp 415 2635 2635
intro 21938
intro 21939
mp 430 2635 21940
intro 21941
dne 21942
mp 415 21937 21943
intro 21944
mp 431 2635 2635
intro 21946
intro 21947
mp 433 2635 21948
intro 21949
dne 21950
mp 431 21945 21951
intro 21952
mp 433 2635 14126
intro 21954
dne 21955
mp 387 21953 21956
intro 21957
mp 434 21958 2635
mp 21861 2635 21959
intro 21960
gen 21961
mp 436 2635 21962
intro 21963
dne 21964
mp 21860 2635 21965
intro 21966
gen 21967
mp 439 2635 21968
intro 21969
dne 21970
intro 21971
gen 21972
gen 21973
mp 444 21859 21974
intro 21975
+ 826 17
= 21977 255
imp 21978 89
all 21979
imp 21980 89
imp 21981 89
imp 342 21982
imp 21983 89
+ 15779 127
= 21985 392
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
imp 15609 21990
imp 21991 89
= 7 14987
imp 21993 89
all 21994
imp 21995 89
+ 15779 5
= 21997 392
imp 21998 89
all 21999
imp 22000 89
imp 22001 89
imp 21996 22002
imp 22003 89
imp 22004 1885
imp 21992 22005
+ 15791 17
= 22007 479
imp 22008 89
all 22009
imp 22010 89
imp 22011 89
imp 15018 22012
imp 22013 89
= 7 15014
imp 22015 89
all 22016
imp 22017 89
+ 15791 5
= 22019 479
imp 22020 89
all 22021
imp 22022 89
imp 22023 89
imp 22018 22024
imp 22025 89
imp 22026 119
imp 22014 22027
all 22028
= 282 531
imp 22030 89
all 22031
imp 22032 89
imp 22033 89
imp 280 22034
imp 22035 89
= 294 531
imp 22037 89
all 22038
imp 22039 89
imp 22040 89
imp 293 22041
imp 22042 89
imp 22043 119
imp 22036 22044
all 22045
all 22046
spec 306 142 2635
spec 22047 308 22048
spec 22029 5 22049
spec 22006 1 22050
+ 14992 5
= 392 22052
imp 22053 89
all 22054
imp 22055 89
imp 22056 89
imp 21996 22057
imp 22058 89
imp 22059 22004
+ 15813 5
= 22061 479
imp 22062 89
all 22063
imp 22064 89
imp 22065 89
imp 873 22066
imp 22067 89
imp 882 22068
all 22069
= 531 315
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
imp 313 22075
imp 22076 89
= 324 531
imp 22078 89
all 22079
imp 22080 89
imp 22081 89
imp 313 22082
imp 22083 89
imp 22077 22084
all 22085
all 22086
spec 335 142 2635
spec 22087 127 22088
spec 22070 17 22089
spec 22060 5 22090
mp 351 22091 2635
mp 21984 22051 22092
spec 22060 1 22090
mp 363 22094 2635
mp 21561 22093 22095
intro 22096
intro 22097
gen 22098
gen 22099
gen 22100
gen 22101
gen 22102
mp 370 21976 22103
intro 22104
mp 321 2635 21611
intro 22106
dne 22107
mp 313 2635 22108
spec 21979 1 2635
= 21623 1
subst 22111 315 142 15553 21630
mp 325 22110 22112
intro 22113
mp 21981 2635 22114
intro 22115
gen 22116
mp 318 15546 22117
intro 22118
dne 22119
mp 328 22109 22120
intro 22121
intro 22122
gen 22123
gen 22124
gen 22125
gen 22126
mp 336 22105 22127
intro 22128
imp 266 89
all 22130
= 262 21763
= 8195 9292
= 142 127
imp 22133 22134
spec 8201 17 8202
spec 22135 261 22136
+ 19270 142
= 22138 1
= 392 1
+ 18828 127
+ 19270 127
= 22141 22142
imp 694 1885
imp 136 22144
spec 229 5 2635
spec 22145 1 22146
= 416 256
imp 22148 89
all 22149
imp 22150 89
= 254 474
imp 22152 89
all 22153
imp 22154 89
+ 551 127
= 22156 392
+ 18828 142
= 22158 392
imp 22159 219
imp 22157 22160
imp 22155 22161
= 3894 1296
imp 22163 89
all 22164
imp 22165 89
+ 1184 142
= 22167 479
* 474 1
+ 22169 255
= 22170 479
imp 22171 219
imp 22168 22172
imp 22166 22173
all 22174
= 8161 2451
imp 22176 89
all 22177
imp 22178 89
+ 1297 255
= 22180 531
* 1296 1
+ 22182 17
= 22183 531
imp 22184 219
imp 22181 22185
imp 22179 22186
all 22187
all 22188
= 254 2966
imp 22190 89
all 22191
imp 22192 89
+ 2740 127
= 22194 1001
* 2451 1
+ 22196 17
= 22197 1001
imp 22198 219
imp 22195 22199
imp 22193 22200
all 22201
all 22202
all 22203
all 8129
spec 274 255 2635
spec 22205 142 22206
spec 22204 17 22207
spec 22189 127 22208
spec 22175 1 22209
spec 22162 5 22210
mp 22151 22211 2635
mp 266 22212 2635
mp 263 22213 2635
mp 123 22147 22214
= 3894 474
imp 22216 89
all 22217
imp 22218 89
= 22138 392
= 22141 392
imp 22221 694
imp 22220 22222
imp 22219 22223
= 8161 1296
imp 22225 89
all 22226
imp 22227 89
+ 1184 255
= 22229 479
+ 22169 142
= 22231 479
imp 22232 219
imp 22230 22233
imp 22228 22234
all 22235
= 2418 2451
imp 22237 89
all 22238
imp 22239 89
+ 1297 392
= 22241 531
imp 22242 22185
imp 22240 22243
all 22244
all 22245
spec 22204 127 22207
spec 22246 17 22247
spec 22236 5 22248
spec 22224 1 22249
mp 260 22250 2635
mp 263 22251 2635
mp 266 22252 2635
mp 219 22215 22253
subst 1622 5 1 22254 4044
subst 4047 1 5 22255 4056
refl 21763
law 22257
subst 22143 5 1 22256 22258
= 1 22156
refl 265
law 22261
subst 22260 265 255 2635 22262
subst 22140 265 21763 22259 22263
subst 22139 255 21763 22264 2635
mp 22132 22137 22265
mp 21011 2635 22266
intro 22267
gen 22268
mp 22131 2635 22269
intro 22270
dne 22271
mp 37 2635 22272
intro 22273
gen 22274
mp 285 2635 22275
intro 22276
dne 22277
intro 22278
mp 298 2635 2635
intro 22280
intro 22281
mp 300 2635 22282
intro 22283
dne 22284
mp 298 22279 22285
intro 22286
mp 300 2635 21840
intro 22288
dne 22289
mp 293 22287 22290
intro 22291
mp 301 22292 2635
intro 22293
mp 286 2635 2635
intro 22295
intro 22296
mp 288 2635 22297
intro 22298
dne 22299
mp 286 22294 22300
intro 22301
intro 10305
intro 22303
mp 288 2635 22304
intro 22305
dne 22306
mp 280 22302 22307
intro 22308
mp 289 22309 2635
intro 22310
intro 22311
gen 22312
gen 22313
gen 22314
gen 22315
mp 307 22129 22316
intro 22317
s 22138
+ 22319 1
= 22320 22138
imp 22321 89
all 22322
imp 22323 89
spec 196 262 2635
+ 22156 1
= 22326 22138
imp 22327 89
all 22328
imp 22329 89
= 22320 22156
imp 22331 89
all 22332
imp 22333 89
+ 21439 255
s 22335
+ 22336 1
* 474 17
+ 22338 142
= 22337 22339
imp 22340 89
all 22341
imp 22342 89
+ 22339 1
= 22344 5
imp 22345 89
all 22346
imp 22347 89
= 22337 5
imp 22349 89
all 22350
imp 22351 89
imp 22348 22352
imp 22343 22353
* 1296 142
+ 22355 392
s 22356
+ 22357 1
= 22358 17
imp 22359 89
all 22360
imp 22361 89
= 22358 5
imp 22363 89
all 22364
imp 22365 89
imp 123 22366
imp 22362 22367
all 22368
s 262
spec 140 22370 2635
spec 22369 265 22371
spec 22354 262 22372
+ 19270 256
+ 22374 1
= 22375 22156
imp 22376 89
all 22377
imp 22378 89
= 22320 22374
imp 22380 89
all 22381
imp 22382 89
+ 21439 474
= 22337 22384
imp 22385 89
all 22386
imp 22387 89
+ 22384 1
= 22389 5
imp 22390 89
all 22391
imp 22392 89
imp 22393 22352
imp 22388 22394
spec 22369 21799 22371
spec 22395 265 22396
+ 19270 253
+ 22398 1
= 22399 22374
imp 22400 89
all 22401
imp 22402 89
= 22320 22398
imp 22404 89
all 22405
imp 22406 89
+ 21439 256
= 22337 22408
imp 22409 89
all 22410
imp 22411 89
+ 22408 1
= 22413 5
imp 22414 89
all 22415
imp 22416 89
imp 22417 22352
imp 22412 22418
+ 261 276
spec 22369 22420 22371
spec 22419 21799 22421
= 22370 22420
= 22319 1
imp 22424 22352
spec 125 22370 2635
spec 22425 22420 22426
= 1 22398
addS 261 127
law 22429
refl 22420
law 22431
subst 22428 22420 22370 22430 22432
mp 22423 22427 22433
mp 22407 22422 22434
+ 19270 1
= 22436 19270
imp 22437 89
all 22438
imp 22439 89
+ 21439 1
= 22441 21439
imp 22442 89
all 22443
imp 22444 89
+ 21439 5
= 22413 22446
imp 22447 89
all 22448
imp 22449 89
imp 8265 22450
imp 22445 22451
+ 22355 1
= 22453 22355
imp 22454 89
all 22455
imp 22456 89
+ 22355 17
+ 22458 1
+ 22355 5
= 22459 22460
imp 22461 89
all 22462
imp 22463 89
imp 123 22464
imp 22457 22465
all 22466
+ 13987 1
= 22468 127
imp 22469 89
all 22470
imp 22471 89
+ 13987 17
+ 22473 1
= 22474 150
imp 22475 89
all 22476
imp 22477 89
imp 123 22478
imp 22472 22479
all 22480
all 22481
spec 159 261 2635
spec 22482 261 22483
spec 22467 276 22484
spec 22452 253 22485
spec 107 261 2635
mp 22440 22486 22487
mp 260 22488 2635
mp 22403 22435 22489
mp 22383 22397 22490
+ 551 1
= 22492 22156
imp 22493 89
all 22494
imp 22495 89
= 22375 551
imp 22497 89
all 22498
imp 22499 89
= 22389 22338
imp 22501 89
all 22502
imp 22503 89
+ 22338 1
= 22505 5
imp 22506 89
all 22507
imp 22508 89
imp 22509 22393
imp 22504 22510
+ 22355 1296
+ 22512 1
= 22513 17
imp 22514 89
all 22515
imp 22516 89
= 22513 5
imp 22518 89
all 22519
imp 22520 89
imp 123 22521
imp 22517 22522
all 22523
spec 140 21799 2635
spec 22524 264 22525
spec 22511 265 22526
* 256 183
+ 22528 1
= 22529 551
imp 22530 89
all 22531
imp 22532 89
= 22375 22528
imp 22534 89
all 22535
imp 22536 89
* 474 276
= 22389 22538
imp 22539 89
all 22540
imp 22541 89
+ 22538 1
= 22543 5
imp 22544 89
all 22545
imp 22546 89
imp 22547 22393
imp 22542 22548
spec 22524 21795 22525
spec 22549 264 22550
= 21799 21795
= 22374 1
imp 22553 22393
spec 125 21799 2635
spec 22554 21795 22555
= 1 22528
mulS 253 5
law 22558
refl 21795
law 22560
subst 22557 21795 21799 22559 22561
mp 22552 22556 22562
mp 22537 22551 22563
= 22543 1184
imp 22565 89
all 22566
imp 22567 89
imp 7157 22568
imp 21438 22569
= 2418 1296
imp 22571 89
all 22572
imp 22573 89
* 1296 17
+ 22575 1
= 22576 1297
imp 22577 89
all 22578
imp 22579 89
imp 123 22580
imp 22574 22581
all 22582
= 2452 127
imp 22584 89
all 22585
imp 22586 89
* 2451 17
+ 22588 1
= 22589 163
imp 22590 89
all 22591
imp 22592 89
imp 123 22593
imp 22587 22594
all 22595
all 22596
spec 172 253 2635
spec 22597 253 22598
spec 22583 6 22599
spec 22570 1 22600
mp 21434 22601 21472
mp 201 22602 2635
mp 22533 22564 22603
mp 22500 22527 22604
= 265 265
spec 22494 17 2635
mp 22606 22607 22262
intro 22608
mp 22496 22605 22609
mp 22379 22491 22610
mp 22334 22373 22611
= 265 262
= 22156 1
imp 22614 22348
spec 125 265 2635
spec 22615 262 22616
= 1 22138
refl 262
law 22619
subst 22618 262 255 2635 22620
subst 22614 255 262 22621 2635
mp 22613 22617 22622
mp 22330 22612 22623
mp 22324 22325 22624
intro 22625
imp 219 89
spec 251 1 2635
spec 250 5 22628
mp 22627 22629 2635
mp 201 22626 22630
intro 22631
dne 22632
intro 22633
intro 22634
intro 22635
gen 22636
gen 22637
gen 22638
gen 22639
gen 22640
gen 22641
mp 275 22318 22642
intro 22643
imp 4047 89
spec 224 5 17953
mp 219 22646 10014
spec 20413 1 20414
subst 4047 1 5 2635 4056
mp 119 22648 22649
mp 123 2635 22650
intro 22651
mp 22645 22647 22652
intro 22653
gen 22654
gen 22655
mp 252 22644 22656
intro 22657
imp 132 89
= 236 235
= 235 12007
imp 22661 7206
imp 18629 22662
= 12007 236
imp 22664 1610
imp 1329 22665
all 22666
spec 241 5 2635
spec 22667 17 22668
spec 22663 1 22669
imp 20255 739
spec 221 17 2635
spec 22671 5 22672
mp 22659 22673 2635
mp 750 22670 22674
* 127 6
= 1 22676
refl 235
law 22678
subst 22677 235 236 2635 22679
mp 22660 22675 22680
subst 1622 5 17 22681 4044
mp 37 2635 22682
intro 22683
= 12007 235
imp 22685 21011
imp 147 22686
* 142 208
= 22688 236
imp 22689 7827
imp 9792 22690
all 22691
spec 241 17 2635
spec 22692 5 22693
spec 22687 1 22694
mp 132 22695 2635
mp 237 22696 2635
mp 37 2635 22697
intro 22698
mp 22659 22684 22699
intro 22700
dne 22701
intro 22702
gen 22703
gen 22704
gen 22705
mp 245 22658 22706
intro 22707
= 19860 0
= 142 143
= 1 16372
refl 7552
law 22712
subst 22711 7552 127 7554 22713
subst 22710 0 1 8370 22714
subst 9884 128 17 2635 22715
intro 22716
= 21801 0
= 16832 0
imp 22719 206
spec 233 64 2635
spec 22720 1 22721
+ 5940 5
= 22723 1
= 1 20264
mulS 1 5
law 22726
refl 19860
law 22728
subst 22725 19860 21801 22727 22729
subst 22724 19860 0 2635 22730
mp 22718 22722 22731
mp 206 22717 22732
intro 22733
+ 22676 19860
+ 22676 0
= 22735 22736
+ 1 20264
= 22738 18686
= 20264 0
imp 22739 22740
+ 1 20269
= 22742 13
= 20269 5
imp 22743 22744
all 22745
spec 46 19860 2635
spec 22746 0 22747
spec 22741 22676 22748
* 142 183
+ 22750 20264
= 22751 1
* 128 6
* 9638 183
= 22754 1
* 17 6
* 127 183
= 22757 1
+ 22750 0
= 1 22759
add0 22676
law 22761
refl 22736
law 22763
subst 22760 22736 22676 22762 22764
= 1 22750
refl 22676
law 22767
subst 22766 22676 22756 2635 22768
subst 22758 22676 22736 22765 22769
* 1 183
= 22754 22771
refl 22753
law 22773
subst 22772 128 17 2635 22774
subst 22755 22756 22736 22770 22775
+ 5914 127
+ 64 22777
+ 1 22778
= 1 22754
* 9292 16358
+ 5 142
* 22782 12804
= 22783 1
+ 1 64
+ 22785 22777
+ 18922 1
+ 5 16832
= 22787 22788
spec 22 64 16148
spec 22789 22777 22790
* 1 16358
* 127 16358
+ 22792 22793
* 5 12804
* 142 12804
+ 22795 22796
= 22797 1
+ 22785 22793
+ 18922 22796
= 22800 22787
= 22796 1
+ 127 5914
spec 8881 5914 8882
+ 16995 163
+ 6539 161
= 22806 1
+ 127 163
+ 142 161
= 22809 143
refl 22808
law 22811
subst 22810 163 5914 12036 22812
= 22806 19207
spec 53 127 2635
refl 22805
law 22816
subst 22814 16995 127 22815 22817
subst 22807 22808 22803 22813 22818
* 142 445
+ 6539 1428
= 22820 22821
spec 18992 51 18993
spec 22822 5 22823
subst 22802 22805 22803 22819 22824
subst 22802 22803 22777 22804 22825
refl 22799
law 22827
subst 22801 22793 22777 22826 22828
+ 1 22796
= 22797 22830
= 22795 1
+ 52 64
+ 16198 5940
+ 1 5940
= 22834 22835
refl 22833
law 22837
subst 22836 52 1 16258 22838
spec 16265 5 16266
subst 22832 22833 22785 22839 22840
refl 22794
law 22842
subst 22831 22792 22785 22841 22843
subst 22798 22799 22786 22829 22844
* 22782 1
+ 59 1428
= 22846 22847
spec 79 127 16276
spec 22848 16358 22849
subst 22784 22794 22786 22845 22850
subst 22784 22786 22779 22791 22851
* 9292 6
* 22782 183
= 22854 22846
refl 22853
law 22856
subst 22855 6 16358 18670 22857
spec 8881 1 8882
subst 22772 128 9292 22859 22774
subst 22755 22853 22781 22858 22860
subst 22755 22781 22779 22852 22861
subst 22780 22753 22779 22862 22774
+ 22777 22785
+ 1993 142
+ 22865 18922
= 22866 1
+ 64 127
+ 1 22868
+ 5914 22869
+ 5940 142
+ 5 22871
+ 1993 22872
= 22873 1
+ 5914 22868
+ 1 22875
+ 1993 22871
+ 5 22877
= 22878 8
+ 1993 16832
+ 5940 18106
= 22880 22881
spec 19099 64 19100
spec 22882 127 22883
refl 22876
law 22885
subst 22879 22875 22778 22884 22886
spec 19099 1 19100
spec 18108 22868 22888
subst 22874 22876 22779 22887 22889
+ 127 22785
+ 5914 22891
+ 142 18922
+ 1993 22893
= 22894 18106
= 22893 1
+ 127 64
+ 1 22897
+ 142 5940
+ 5 22899
= 22900 8
spec 8881 64 8882
refl 22898
law 22903
subst 22901 22897 22868 22902 22904
spec 12858 64 16605
subst 22896 22898 22869 22905 22906
refl 22892
law 22908
subst 22895 22891 22869 22907 22909
+ 22865 1
+ 1993 143
= 22911 22912
+ 1051 5
+ 22914 1
= 22915 19095
all 22916
spec 23 5914 2635
spec 22917 127 22918
spec 22913 22785 22919
subst 22867 22892 22870 22910 22920
subst 22867 22870 22779 22890 22921
+ 22777 19860
+ 22865 20264
= 22924 22911
= 20264 1
= 20264 59
subst 22927 6 16358 18670 22729
subst 22926 22792 22785 22841 22928
refl 22923
law 22930
subst 22925 19860 22785 22929 22931
= 22751 22738
= 22750 1
= 22750 1428
subst 22935 6 16358 18670 22768
subst 22934 22793 22777 22826 22936
refl 22735
law 22938
subst 22933 22676 22777 22937 22939
subst 22752 22923 22864 22932 22940
subst 22752 22864 22779 22922 22941
subst 22752 22779 22753 22863 22942
subst 22752 22753 22736 22776 22943
mp 22737 22749 22944
mp 22709 22734 22945
mp 21011 2635 22946
intro 22947
gen 22948
mp 131 2635 22949
intro 22950
dne 22951
intro 22952
intro 22953
gen 22954
gen 22955
gen 22956
mp 242 22708 22957
intro 22958
+ 5 208
= 22960 0
= 208 0
imp 22961 22962
imp 232 22963
all 22964
= 18686 0
imp 22966 1468
ind 232
mp 22967 22968 8366
= 9 0
nz 8
law 22971
s 18
= 22973 1
+ 17 6
= 1 22975
addS 5 1
law 22977
refl 22960
law 22979
subst 22976 22960 9 22978 22980
subst 22974 22960 0 2635 22981
mp 22970 22972 22982
intro 22983
dne 22984
intro 22985
intro 22986
gen 22987
mp 22965 22969 22988
gen 22989
mp 234 22959 22990
intro 22991
spec 14930 1 14931
spec 7159 5 22993
spec 13810 1 13811
mp 123 22995 2635
mp 202 22996 2635
mp 201 22994 22997
mp 219 22998 2635
mp 14916 14917 22999
intro 23000
dne 23001
intro 23002
intro 23003
gen 23004
gen 23005
mp 230 22992 23006
intro 23007
mp 207 20175 2635
= 254 127
imp 23010 89
all 23011
imp 23012 89
spec 23011 1 2635
+ 253 5
= 23015 1
= 1 148
refl 150
law 23018
subst 23017 150 17 2635 23019
subst 1659 17 150 23020 8406
= 23015 143
+ 51 9292
+ 127 208
+ 142 6
= 1 23025
= 23025 1
+ 142 16358
= 23028 1
+ 51 9638
= 23030 445
refl 12854
law 23032
subst 23031 128 9292 22859 23033
+ 142 445
+ 51 143
= 23035 23036
spec 16597 51 16598
spec 23037 1 23038
subst 23029 12854 23023 23034 23039
= 23025 143
refl 23024
law 23042
subst 23041 208 445 18700 23043
subst 23027 12853 23023 23040 23044
subst 23026 23024 23023 23045 23043
+ 12806 1
+ 12851 5
= 23048 1
+ 12851 1
= 23050 23036
spec 18121 127 18122
spec 23051 1 23052
subst 23049 12854 23023 23034 23053
= 23015 13
refl 416
law 23056
subst 23055 276 12806 17155 23057
subst 23016 23047 23023 23054 23058
subst 23016 23023 23024 23046 23059
subst 23022 208 5 10258 23060
subst 23016 150 17 23021 23061
mp 7150 23014 23062
intro 23063
mp 23013 2635 23064
intro 23065
gen 23066
mp 211 23009 23067
intro 23068
dne 23069
mp 7153 2635 23070
intro 23071
= 127 128
subst 23073 0 1 8370 12579
subst 4033 25 5 2635 23074
mp 37 2635 23075
intro 23076
dne 23077
mp 7153 2635 23078
intro 23079
mp 207 23072 23080
intro 23081
dne 23082
mp 7153 2635 23083
intro 23084
gen 23085
mp 122 2635 23086
intro 23087
dne 23088
intro 23089
intro 23090
gen 23091
gen 23092
mp 226 23008 23093
intro 23094
imp 201 89
= 8 183
imp 23097 89
all 23098
imp 23099 89
imp 23096 23100
all 23101
imp 221 23102
all 23103
imp 112 89
imp 23105 1632
all 23106
ind 221
mp 112 2635 8304
intro 23109
dne 23110
intro 23111
gen 23112
mp 23107 23108 23113
spec 190 1 2635
spec 189 17 23115
spec 22671 1 2635
imp 915 8051
spec 190 17 2635
spec 23118 1 23119
mp 136 23120 2635
subst 8023 208 5 10258 23121
mp 7153 2635 23122
intro 23123
mp 702 23117 23124
mp 694 23116 23125
subst 20251 208 5 10258 23126
mp 7057 2635 23127
intro 23128
gen 23129
mp 211 23009 23130
intro 23131
dne 23132
mp 23100 2635 23133
intro 23134
spec 112 6 2635
subst 20184 0 1 8370 23136
mp 23100 2635 23137
intro 23138
mp 207 23135 23139
intro 23140
dne 23141
intro 23142
gen 23143
intro 23144
gen 23145
mp 23104 23114 23146
mp 222 23095 23147
intro 23148
imp 22962 89
= 6 208
imp 23151 89
all 23152
imp 23153 89
imp 23150 23154
imp 213 23155
all 23156
= 0 208
imp 23158 89
all 23159
imp 23160 89
imp 1481 23161
ind 213
dne 11076
intro 23164
mp 23162 23163 23165
= 208 208
spec 23152 1 2635
refl 208
law 23169
mp 23167 23168 23170
intro 23171
intro 23172
intro 23173
gen 23174
mp 23157 23166 23175
mp 214 23149 23176
intro 23177
mp 201 22994 2635
spec 125 1 2635
spec 124 5 23180
subst 1622 5 1 2635 4044
mp 4047 23181 23182
mp 219 23179 23183
mp 14916 14917 23184
intro 23185
intro 23186
gen 23187
gen 23188
mp 205 23178 23189
intro 23190
nz 1
law 23192
= 22960 8798
+ 1 6
= 23195 18686
= 6 0
imp 23196 23197
+ 1 183
= 23199 13
= 183 5
imp 23200 23201
all 23202
spec 46 208 2635
spec 23203 0 23204
spec 23198 5 23205
= 22975 1
= 1 12573
refl 8798
law 23209
subst 23208 8798 5 8800 23210
subst 18639 5 8798 23211 2635
+ 17 16358
= 23213 1
+ 17 445
= 23215 18648
spec 16441 51 16442
spec 23216 1 23217
subst 23214 17606 18636 18646 23218
= 22975 25
subst 23220 208 445 18700 22980
subst 23207 17605 18636 23219 23221
subst 23207 18636 7 18675 23222
subst 23207 7 8798 23212 23223
mp 23194 23206 23224
mp 22962 23193 23225
mp 89 2635 23226
intro 23227
gen 23228
mp 194 2635 23229
intro 23230
dne 23231
intro 23232
gen 23233
mp 197 23191 23234
intro 23235
spec 8085 1 2635
+ 276 5
= 23238 208
= 1 150
refl 25
law 23241
subst 23240 25 5 2635 23242
subst 1622 5 25 23243 4044
= 23238 1
+ 51 42
s 25
s 150
= 1 23248
= 23248 1
+ 42 51
+ 9257 51
= 23252 1
+ 1 12804
spec 17607 17 17609
+ 1 12824
+ 5 12826
= 23257 8
refl 23256
law 23259
subst 23258 12824 12804 12825 23260
+ 9257 1
= 23262 16439
spec 22 17 16148
spec 23263 51 23264
subst 23253 23256 23254 23261 23265
subst 23253 23254 23246 23255 23266
s 42
= 1 23252
+ 42 0
s 23270
+ 9257 0
s 23272
= 23273 208
add0 42
law 23275
refl 23271
law 23277
subst 23274 23270 42 23276 23278
addS 42 0
law 23280
subst 23253 23271 23268 23279 23281
refl 23251
law 23283
subst 23269 23251 23268 23282 23284
= 23248 208
refl 23247
law 23287
subst 23286 25 42 9295 23288
subst 23250 23268 23251 23285 23289
subst 23250 23251 23246 23267 23290
subst 23249 23247 23246 23291 23288
+ 12806 5
= 23293 1
+ 51 150
= 23295 445
refl 18648
law 23297
subst 23296 25 42 9295 23298
= 23047 12854
spec 18121 17 18122
spec 23300 1 23301
subst 23294 18648 23246 23299 23302
= 23238 13
refl 184
law 23305
subst 23304 183 12804 12841 23306
subst 23245 18647 23246 23303 23307
subst 23245 23246 23247 23292 23308
subst 23239 25 5 23244 23309
mp 185 23237 23310
intro 23311
mp 8087 2635 23312
intro 23313
gen 23314
mp 122 2635 23315
intro 23316
dne 23317
intro 23318
gen 23319
gen 23320
mp 191 23236 23321
intro 23322
spec 145 1 2635
+ 128 5
= 23325 18
= 9773 128
= 9638 127
imp 23327 23328
= 14392 8
= 14391 5
imp 23330 23331
all 23332
spec 40 128 2635
spec 23333 17 23334
spec 23329 5 23335
+ 9638 17
= 23337 1
+ 1 9257
+ 148 5
= 1 23340
= 23340 1
+ 9557 5
= 23343 1
+ 5 9292
spec 32 127 16457
+ 17 9638
= 23347 25
refl 16439
law 23349
subst 23348 128 9292 22859 23350
+ 9557 1
+ 17 143
= 23352 23353
spec 16106 127 16107
spec 23354 1 23355
subst 23344 16439 23345 23351 23356
subst 23344 23345 23339 23346 23357
= 23340 13
refl 174
law 23360
subst 23359 150 9257 9582 23361
subst 23342 23262 23339 23358 23362
subst 23341 174 23339 23363 23361
+ 9292 5
+ 22782 17
= 23366 1
+ 1 150
+ 5 148
= 23369 8
refl 23368
law 23371
subst 23370 150 9257 9582 23372
+ 22782 1
= 23374 12857
spec 22 127 16148
spec 23375 5 23376
subst 23367 23368 23339 23373 23377
= 23337 42
refl 23325
law 23380
subst 23379 128 9292 22859 23381
subst 23338 23365 23339 23378 23382
subst 23338 23339 174 23364 23383
subst 23338 174 18 2635 23384
mp 23326 23336 23385
mp 129 23324 23386
intro 23387
mp 147 2635 23388
intro 23389
gen 23390
mp 177 2635 23391
intro 23392
dne 23393
intro 23394
gen 23395
gen 23396
gen 23397
mp 182 23323 23398
intro 23399
+ 1138 1
= 23401 161
imp 23402 89
all 23403
imp 23404 89
+ 12669 1
= 23406 1138
imp 23407 89
all 23408
imp 23409 89
+ 5914 1428
+ 1138 23411
= 23412 161
spec 23408 23411 2635
+ 1993 64
+ 12669 23415
= 23416 578
= 1 5032
refl 831
law 23419
subst 23418 831 142 2635 23420
subst 7620 142 831 23421 8209
* 5032 5
+ 1993 23423
+ 12669 23424
* 5032 1
= 23425 23426
= 1 9638
refl 128
law 23429
subst 23428 128 17 2635 23430
subst 1659 17 128 23431 8406
= 23425 1
+ 5914 1051
+ 8266 23434
+ 64 23435
* 831 128
* 5032 9638
= 1 23438
= 23438 1
+ 5 255
* 23441 9292
+ 17 392
* 23443 22782
= 23444 1
+ 64 5914
+ 8266 1051
+ 23446 23447
+ 5940 1993
+ 393 6669
+ 23449 23450
= 23451 1
+ 5914 23447
+ 64 23453
+ 1993 23450
+ 5940 23455
= 23456 16832
+ 1993 16076
+ 393 18106
= 23458 23459
spec 19099 8266 19100
spec 23460 1051 23461
refl 23454
law 23463
subst 23457 23453 23435 23462 23464
+ 23449 1
= 23466 22881
spec 16942 5914 16943
spec 23467 23447 23468
subst 23452 23454 23436 23465 23469
* 5 9292
* 255 9292
+ 23471 23472
* 17 22782
* 392 22782
+ 23474 23475
= 23476 1
+ 23446 23472
+ 23449 23475
= 23479 23466
= 23475 1
+ 1283 1138
+ 6818 12669
= 23483 1
+ 8266 1138
+ 393 12669
= 23486 16076
spec 16666 127 16667
refl 23485
law 23489
subst 23487 1138 1051 23488 23490
+ 1 12669
= 23483 23492
refl 23482
law 23494
subst 23493 1283 8266 16668 23495
subst 23484 23485 23447 23491 23496
* 392 8
+ 6818 1554
= 23498 23499
spec 10065 1 10066
spec 23500 127 23501
subst 23481 23482 23447 23497 23502
refl 23478
law 23504
subst 23480 23472 23447 23503 23505
+ 1 23475
= 23476 23507
= 23474 1
+ 59 5914
+ 69 1993
= 23511 18944
refl 23510
law 23513
subst 23512 59 64 5953 23514
spec 16214 1 16215
spec 72 127 23516
subst 23509 23510 23446 23515 23517
refl 23473
law 23519
subst 23508 23471 23446 23518 23520
subst 23477 23478 23448 23506 23521
* 23443 1
+ 70 1554
= 23523 23524
* 150 1
+ 668 59
= 23526 23527
all 23528
spec 80 5 2635
spec 23529 255 23530
spec 23525 9292 23531
subst 23445 23473 23448 23522 23532
subst 23445 23448 23436 23470 23533
* 23441 128
* 23443 9638
= 23536 23523
refl 23535
law 23538
subst 23537 128 9292 22859 23539
* 1 9638
= 23438 23541
spec 9364 5 9365
refl 23437
law 23544
subst 23542 831 23441 23543 23545
subst 23440 23535 23442 23540 23546
subst 23440 23442 23436 23534 23547
subst 23439 23437 23436 23548 23545
+ 8266 5914
+ 64 23550
+ 1051 23551
+ 393 1993
+ 5940 23553
+ 6669 23554
= 23555 1
+ 1051 23550
+ 64 23557
+ 6669 23553
+ 5940 23559
= 23560 16832
= 23559 1
+ 1051 5914
+ 8266 23563
+ 6669 1993
+ 393 23565
= 23566 16076
+ 6669 1
+ 1 6669
= 23568 23569
spec 15 1051 2635
spec 23570 5914 23571
refl 23564
law 23573
subst 23567 23563 23434 23572 23574
+ 6669 16076
+ 393 23568
= 23576 23577
+ 6767 8
+ 6767 1
+ 5 23580
= 23579 23581
all 23582
spec 34 1051 2635
spec 23583 8266 23584
spec 23578 5914 23585
subst 23562 23564 23435 23575 23586
refl 23558
law 23588
subst 23561 23557 23435 23587 23589
+ 6669 16832
+ 5940 23568
= 23591 23592
spec 23583 64 23584
spec 23593 23550 23594
subst 23556 23558 23436 23590 23595
* 831 1
+ 5914 23597
+ 1051 23598
+ 6669 23424
= 23600 23568
= 23424 1
+ 64 8266
+ 5914 23603
+ 5940 393
+ 1993 23605
= 23606 1
+ 5914 8266
+ 64 23608
+ 1993 393
+ 5940 23610
= 23611 16832
spec 18945 8266 18946
refl 23609
law 23614
subst 23612 23608 23550 23613 23615
spec 22882 8266 22883
subst 23607 23609 23551 23616 23617
= 23424 18106
= 23423 1
* 23441 1
* 23443 5
= 23622 1
+ 59 1283
+ 69 6818
= 23625 1
+ 64 1283
+ 5940 6818
= 23628 16832
refl 23627
law 23630
subst 23629 1283 8266 16668 23631
= 23625 10034
refl 23624
law 23634
subst 23633 59 64 5953 23635
subst 23626 23627 23603 23632 23636
spec 23525 1 23531
subst 23623 23624 23603 23637 23638
= 23423 64
refl 23597
law 23641
subst 23640 831 23441 23543 23642
subst 23620 23621 23603 23639 23643
refl 23598
law 23645
subst 23619 23597 23603 23644 23646
subst 23602 23604 23551 23618 23647
refl 23599
law 23649
subst 23601 23598 23551 23648 23650
+ 1 23424
= 23425 23652
+ 1138 23598
refl 23654
law 23655
subst 23653 1138 1051 23488 23656
subst 23433 23599 23552 23651 23657
subst 23433 23552 23436 23596 23658
subst 23433 23436 23437 23549 23659
subst 23427 128 17 23432 23660
subst 23417 831 142 23422 23661
mp 23413 23414 23662
intro 23663
mp 23410 2635 23664
intro 23665
gen 23666
mp 131 2635 23667
intro 23668
dne 23669
mp 23405 2635 23670
intro 23671
gen 23672
mp 146 2635 23673
intro 23674
dne 23675
intro 23676
intro 23677
gen 23678
gen 23679
gen 23680
gen 23681
mp 173 23400 23682
intro 23683
+ 12797 1
= 23685 148
imp 23686 89
all 23687
imp 23688 89
+ 1141 1
= 23690 12797
imp 23691 89
all 23692
imp 23693 89
+ 12797 8
= 23695 148
spec 23692 8 2635
+ 1141 18
= 23698 9292
+ 5032 1
= 23698 23700
= 23698 1
+ 5 12848
+ 1 23703
+ 831 128
+ 5032 9638
= 1 23706
= 23706 1
+ 23441 9292
+ 23443 22782
= 23710 1
+ 1 12848
+ 5 23712
spec 32 12848 16457
+ 255 9292
+ 5 23715
+ 392 22782
+ 17 23717
= 23718 25
= 23717 1
+ 1 12797
+ 5 1141
= 23722 8
spec 9364 127 9365
refl 23721
law 23725
subst 23723 12797 12848 23724 23726
+ 479 8
+ 5 2097
= 23728 23729
all 23730
spec 34 255 2635
spec 23731 1 23732
spec 9248 127 23733
subst 23720 23721 23712 23727 23734
refl 23716
law 23736
subst 23719 23715 23712 23735 23737
+ 23443 1
+ 17 1503
= 23739 23740
spec 16106 255 16107
spec 23741 9292 23742
subst 23711 23716 23713 23738 23743
subst 23711 23713 23704 23714 23744
+ 23441 128
+ 23443 9638
= 23747 23739
refl 23746
law 23749
subst 23748 128 9292 22859 23750
+ 1 9638
= 23706 23752
refl 23705
law 23754
subst 23753 831 23441 23543 23755
subst 23708 23746 23709 23751 23756
subst 23708 23709 23704 23745 23757
subst 23707 23705 23704 23758 23755
+ 12848 13
+ 142 392
+ 23761 9710
= 23762 1
+ 1 23441
+ 127 23764
+ 5 23443
+ 142 23766
= 23767 1
+ 127 23441
+ 1 23769
+ 142 23443
+ 5 23771
= 23772 8
+ 142 25
= 23774 23353
spec 16597 5 16598
spec 23775 255 23776
refl 23770
law 23778
subst 23773 23769 23703 23777 23779
spec 12858 23441 16605
subst 23768 23770 23704 23780 23781
+ 255 13
+ 127 23783
+ 392 9710
+ 142 23785
= 23786 143
= 23785 1
+ 1 831
+ 5 5032
= 23790 8
refl 23789
law 23792
subst 23791 831 23441 23543 23793
spec 9248 5 23733
subst 23788 23789 23764 23794 23795
refl 23784
law 23797
subst 23787 23783 23764 23796 23798
+ 23761 1
+ 142 1503
= 23800 23801
= 9784 16594
all 23803
spec 23 127 2635
spec 23804 255 23805
spec 23802 13 23806
subst 23763 23784 23765 23799 23807
subst 23763 23765 23704 23782 23808
+ 12848 8
+ 23761 18
= 23811 23800
refl 23810
law 23813
subst 23812 8 13 9736 23814
+ 1 18
= 23698 23816
refl 23695
law 23818
subst 23817 12797 12848 23724 23819
subst 23702 23810 23760 23815 23820
subst 23702 23760 23704 23809 23821
subst 23702 23704 23705 23759 23822
subst 23701 128 17 23432 23823
subst 23699 831 142 23422 23824
mp 23696 23697 23825
intro 23826
mp 23694 2635 23827
intro 23828
gen 23829
mp 131 2635 23830
intro 23831
dne 23832
mp 23689 2635 23833
intro 23834
gen 23835
mp 146 2635 23836
intro 23837
dne 23838
intro 23839
intro 23840
gen 23841
gen 23842
gen 23843
gen 23844
mp 160 23684 23845
intro 23846
= 12856 17
spec 8069 8 2635
+ 255 18
= 23850 1
= 23850 13
= 1 14391
subst 23853 9638 127 2635 14513
refl 127
law 23855
subst 6402 127 9638 23854 23856
+ 1 22782
+ 14391 5
= 1 23859
= 23859 1
+ 14681 5
= 23862 1
+ 5 8195
spec 32 142 16457
+ 17 831
= 23866 25
spec 9004 1 9005
refl 12857
law 23869
subst 23867 143 8195 23868 23870
+ 14681 1
+ 17 1344
= 23872 23873
spec 16106 142 16107
spec 23874 1 23875
subst 23863 12857 23864 23871 23876
subst 23863 23864 23858 23865 23877
= 23859 13
spec 9004 5 9005
refl 9773
law 23881
subst 23879 9638 22782 23880 23882
subst 23861 23374 23858 23878 23883
subst 23860 9773 23858 23884 23882
+ 142 13
+ 255 9710
= 23887 1
+ 5 14391
= 23889 8
refl 23752
law 23891
subst 23890 9638 22782 23880 23892
spec 9249 1 9250
spec 16596 5 23894
subst 23888 23752 23858 23893 23895
= 23850 1344
refl 12856
law 23898
subst 23897 8 13 9736 23899
subst 23851 23886 23858 23896 23900
subst 23851 23858 9773 23885 23901
subst 23852 9638 127 23857 23902
subst 23851 128 17 23432 23903
mp 23848 23849 23904
intro 23905
mp 8071 2635 23906
intro 23907
gen 23908
mp 131 2635 23909
intro 23910
dne 23911
mp 1329 2635 23912
intro 23913
gen 23914
mp 131 2635 23915
intro 23916
dne 23917
intro 23918
intro 23919
gen 23920
gen 23921
gen 23922
mp 141 23847 23923
intro 23924
= 8798 1
spec 121 0 2635
= 12573 1
subst 23928 5 1 2635 8800
mp 23926 23927 23929
intro 23930
intro 23931
gen 23932
gen 23933
mp 126 23925 23934
intro 23935
= 18681 208
spec 115 51 2635
= 1 6
subst 23939 208 445 18700 23170
subst 18685 445 208 23940 18683
mp 23937 23938 23941
intro 23942
gen 23943
mp 118 23936 23944
intro 23945
spec 110 1 2635
mp 3 23947 7755
intro 23948
gen 23949
mp 113 23946 23950
intro 23951
= 18686 1
spec 105 0 2635
mp 23953 23954 18690
intro 23955
gen 23956
mp 108 23952 23957
intro 23958
* 1 0
= 23960 0
spec 100 0 2635
mul0 1
law 23963
mp 23961 23962 23964
intro 23965
gen 23966
mp 103 23959 23967
intro 23968
spec 95 1 2635
mp 56 23970 16729
intro 23971
gen 23972
mp 98 23969 23973
intro 23974
spec 90 51 2635
mp 53 23976 16258
intro 23977
gen 23978
mp 93 23975 23979
intro 23980
* 69 208
* 17 236
= 23982 23983
imp 84 23984
all 23985
* 59 0
* 5 23960
= 23987 23988
ind 84
* 69 0
= 23991 1
= 7541 70
= 1 8352
refl 23960
law 23995
subst 23994 23960 0 23964 23996
refl 8352
law 23998
subst 23993 0 23960 23997 23999
= 1 7541
mul0 5
law 24002
subst 24001 8352 0 24003 23999
subst 5625 8352 23988 24000 24004
mul0 59
law 24006
subst 23992 0 23988 24005 24007
mp 23989 23990 24008
* 724 6
= 24010 1
+ 82 69
* 724 5
+ 24013 724
= 24014 1
+ 83 69
+ 19341 724
= 24017 1
+ 59 5
* 17 24019
+ 69 17
* 127 24021
= 24022 668
= 1 22756
mulS 5 1
law 24025
refl 236
law 24027
subst 24024 236 24019 24026 24028
refl 24020
law 24030
subst 24023 24019 236 24029 24031
= 1 24022
* 127 1645
+ 19341 668
= 24034 24035
spec 17007 59 17008
spec 24036 5 24037
subst 24033 24020 24016 24038 24031
subst 24018 24020 23983 24032 24039
= 24014 18448
refl 24012
law 24042
subst 24041 82 83 2635 24043
subst 24015 24016 23983 24040 24044
mulS 69 1
law 24046
subst 24011 24012 23983 24045 24047
intro 24048
gen 24049
mp 23986 24009 24050
gen 24051
gen 24052
mp 87 23981 24053
intro 24054
* 2196 5
= 24056 1
* 1 18
* 5 2196
= 24059 1
+ 1379 64
+ 5914 5940
= 24062 1
+ 70 64
+ 163 5940
= 24065 7501
spec 66 1 2635
spec 65 5 24067
refl 24064
law 24069
subst 24066 64 59 24068 24070
= 24062 22835
spec 65 17 24067
refl 24061
law 24074
subst 24072 1379 70 24073 24075
subst 24063 24064 77 24071 24076
* 5 128
+ 5914 59
= 24078 24079
spec 73 17 16250
spec 24080 5 24081
subst 24060 24061 77 24077 24082
* 2196 1
* 1 2196
= 24084 24085
spec 66 18 2635
spec 24086 1 24087
subst 24057 24058 77 24083 24088
gen 24089
gen 24090
gen 24091
mp 81 24055 24092
intro 24093
* 17 22960
+ 69 235
= 24095 24096
imp 72 24097
all 24098
* 5 18686
+ 59 8352
= 24100 24101
ind 72
* 17 8798
= 24104 1
= 69 1
+ 59 0
+ 69 0
= 24108 1645
refl 24107
law 24110
subst 24109 0 8352 24004 24111
= 1 24108
add0 59
law 24114
subst 24113 24107 59 24115 24111
subst 24106 24107 24101 24112 24116
= 24104 70
refl 24100
law 24119
subst 24118 18686 1 18690 24120
subst 24105 59 24101 24117 24121
mp 24102 24103 24122
* 127 22975
= 24124 1
* 17 9
* 127 22973
= 24127 1
+ 68 17
* 127 18
+ 24130 127
= 24131 1
+ 71 17
+ 724 163
+ 24134 127
= 24135 1
+ 70 17
+ 69 24137
+ 163 127
+ 724 24139
= 24140 1839
mulS 17 1
law 24142
subst 22677 235 24137 24143 22679
refl 24138
law 24145
subst 24141 24137 235 24144 24146
+ 24134 1
+ 724 7501
= 24148 24149
+ 7808 1
+ 1870 8
= 24151 24152
all 24153
spec 23 69 2635
spec 24154 70 24155
spec 24150 17 24156
subst 24136 24138 24096 24147 24157
= 24131 9292
refl 24129
law 24160
subst 24159 68 71 2635 24161
subst 24132 24133 24096 24158 24162
mulS 17 8
law 24164
subst 24128 24129 24096 24163 24165
= 24124 668
refl 24095
law 24168
subst 24167 22960 9 22978 24169
subst 24125 24126 24096 24166 24170
intro 24171
gen 24172
mp 24099 24123 24173
gen 24174
gen 24175
mp 75 24094 24176
intro 24177
= 236 21548
imp 65 24179
all 24180
= 23960 48
ind 65
= 8352 1
= 1 7758
spec 49 1 2635
refl 48
law 24187
subst 24185 48 0 24186 24188
subst 24184 0 48 24189 23964
mp 24182 24183 24190
= 22756 1
= 24021 1
+ 64 5
* 6 17
= 1 24195
spec 62 1 2635
spec 61 5 24197
refl 21548
law 24199
subst 24196 21548 24194 24198 24200
= 24021 42
refl 24019
law 24203
subst 24202 59 64 2635 24204
subst 24193 24194 21548 24201 24205
subst 24192 24019 21548 24206 24026
intro 24207
gen 24208
mp 24181 24191 24209
gen 24210
mp 67 24178 24211
intro 24212
* 6 208
+ 236 208
= 24214 24215
imp 61 24216
all 24217
+ 23960 0
= 21683 24219
ind 61
= 21687 1
+ 8352 0
= 1 24223
add0 23960
law 24225
refl 24219
law 24227
subst 24224 24219 23960 24226 24228
subst 5625 23960 24219 24229 23997
subst 24222 0 24219 24230 21691
mp 24220 24221 24231
* 183 6
= 24233 1
+ 8100 183
= 24235 1
+ 60 6
+ 69 5
+ 24238 183
= 24239 1
+ 60 5
s 24241
+ 24238 17
s 24243
= 24244 1
+ 24019 1
s 24246
+ 24021 5
s 24248
= 24249 1
+ 24019 208
+ 24021 6
= 24252 23195
refl 24251
law 24254
subst 24253 24019 236 24029 24255
= 1 24252
addS 24019 1
law 24258
subst 24257 24251 24247 24259 24255
subst 24250 24251 24215 24256 24260
= 24244 208
+ 24238 1
+ 1645 5
= 24263 24264
+ 814 1
+ 1839 5
= 24266 24267
all 24268
spec 29 59 2635
spec 24269 1 24270
spec 24265 5 24271
refl 24242
law 24273
subst 24262 24241 24246 24272 24274
subst 24245 24247 24215 24261 24275
addS 60 5
law 24277
subst 24240 24242 24215 24276 24278
= 24235 23199
subst 24280 58 60 2635 21811
subst 24236 24237 24215 24279 24281
mulS 6 1
law 24283
subst 24234 21809 24215 24282 24284
intro 24285
gen 24286
mp 24218 24232 24287
gen 24288
mp 63 24213 24289
intro 24290
* 51 208
= 24292 208
imp 56 24293
all 24294
* 51 0
= 24296 0
ind 56
mul0 51
law 24299
mp 24297 24298 24300
* 51 6
= 24302 1
+ 55 51
+ 373 51
= 24305 1
+ 55 0
s 24307
+ 373 0
s 24309
= 24310 1
s 55
= 374 208
refl 24312
law 24314
subst 24313 55 1 2635 24315
= 24310 208
add0 55
law 24318
refl 24308
law 24320
subst 24317 24307 55 24319 24321
subst 24311 24312 208 24316 24322
addS 55 0
law 24324
subst 24306 24308 208 24323 24325
mulS 51 1
law 24327
subst 24303 24304 208 24326 24328
intro 24329
gen 24330
mp 24295 24301 24331
mp 57 24291 24332
intro 24333
= 16198 1
+ 23960 1
+ 8352 5
= 24337 1
= 24337 13
refl 24336
law 24340
subst 24339 23960 0 23964 24341
subst 24338 2 1 7755 24342
mulS 1 0
law 24344
subst 24335 24336 1 24343 24345
gen 24346
mp 54 24334 24347
intro 24348
* 0 208
= 24350 0
imp 49 24351
all 24352
* 0 0
= 24354 0
ind 49
mul0 0
law 24357
mp 24355 24356 24358
* 0 6
= 24360 1
+ 48 0
+ 7758 0
= 24363 1
add0 48
law 24365
subst 24364 48 0 2635 24366
mulS 0 1
law 24368
subst 24361 24362 0 24367 24369
intro 24370
gen 24371
mp 24353 24359 24372
mp 50 24349 24373
intro 24374
= 128 25
imp 24376 21011
= 143 8
imp 24378 7827
all 24379
spec 40 17 2635
spec 24380 5 24381
spec 24377 1 24382
= 150 1
= 9257 1
spec 14 5 18682
subst 24385 13 8 24386 2635
subst 24384 42 8 24387 9295
mp 36 24383 24388
intro 24389
gen 24390
gen 24391
gen 24392
mp 47 24375 24393
intro 24394
+ 17 208
= 24396 22960
imp 24397 37
imp 38 24398
all 24399
= 8798 18686
imp 24401 119
ind 38
subst 23928 18686 1 18690 2635
subst 1885 8798 1 24404 23211
intro 24405
mp 24402 24403 24406
= 23247 9
inj 25 8
law 24409
+ 127 6
= 24411 1
subst 24412 22960 9 22978 2635
= 1 24411
addS 17 1
law 24415
refl 24396
law 24417
subst 24414 24396 23247 24416 24418
subst 23250 24396 9 24413 24419
mp 24408 24410 24420
mp 36 2635 24421
intro 24422
intro 24423
gen 24424
mp 24400 24407 24425
gen 24426
gen 24427
mp 41 24395 24428
intro 24429
+ 127 18
= 24431 1
+ 2196 5
= 24433 1
+ 9710 1
+ 9837 1
= 24436 16859
spec 16106 17 16107
spec 24437 1 24438
= 24433 13
spec 9293 5 9294
refl 19
law 24442
subst 24440 18 9710 24441 24443
subst 24434 24435 31 24439 24444
= 1 24433
+ 2196 1
= 24447 16858
spec 12876 5 12877
spec 24448 1 24449
subst 24446 19 20 24450 24443
subst 24432 19 31 24445 24451
gen 24452
gen 24453
gen 24454
mp 35 24430 24455
intro 24456
+ 17 13
+ 150 17
= 1 24459
spec 12876 1 12877
spec 16105 5 24461
refl 26
law 24463
subst 24460 26 24458 24462 24464
= 24431 128
refl 20
law 24467
subst 24466 8 13 9736 24468
subst 24432 24458 26 24465 24469
subst 24434 20 26 24470 24450
gen 24471
gen 24472
gen 24473
mp 30 24457 24474
intro 24475
+ 18 208
+ 17 22960
= 24477 24478
imp 21 24479
all 24480
+ 8 0
+ 5 18686
= 24482 24483
ind 21
+ 18 0
= 24486 1
= 18 25
= 1 8798
refl 18686
law 24490
subst 24489 18686 1 18690 24491
subst 24488 1 18686 24492 4063
add0 8
law 24494
subst 24487 8 24483 24493 24495
mp 24484 24485 24496
+ 2196 6
= 24498 1
s 19
s 24433
= 24501 1
s 20
s 24431
= 24504 1
+ 17 9
+ 127 22973
= 24507 128
refl 24506
law 24509
subst 24508 9 22960 22981 24510
= 1 24507
addS 17 8
law 24513
subst 24512 24506 24503 24514 24510
subst 24505 24506 24478 24511 24515
= 24501 208
refl 24500
law 24518
subst 24517 19 20 2635 24519
subst 24502 24503 24478 24516 24520
addS 18 1
law 24522
subst 24499 24500 24478 24521 24523
intro 24524
gen 24525
mp 24481 24497 24526
gen 24527
gen 24528
mp 24 24476 24529
intro 24530
= 22960 18631
imp 14 24532
all 24533
= 18686 2
ind 14
= 1 9774
refl 2
law 24538
subst 24537 2 1 7755 24539
subst 23926 1 2 24540 18690
mp 24535 24536 24541
s 13
= 1 18634
spec 11 1 2635
spec 10 5 24545
subst 24544 18631 24543 24546 18702
= 22973 208
refl 9
law 24549
subst 24548 8 13 2635 24550
subst 22974 24543 18631 24547 24551
subst 23207 9 18631 24552 22978
intro 24553
gen 24554
mp 24534 24542 24555
gen 24556
mp 16 24531 24557
intro 24558
+ 6 208
s 22960
= 24560 24561
imp 10 24562
all 24563
+ 208 0
= 24565 18687
ind 10
+ 6 0
= 24568 1
subst 23151 1 18686 24492 23170
add0 208
law 24571
subst 24569 208 18687 24570 24572
mp 24566 24567 24573
+ 183 6
= 24575 1
s 7
s 18637
= 24578 1
s 9
s 22973
= 24581 208
refl 24580
law 24583
subst 24582 9 22960 22981 24584
= 24578 208
refl 24577
law 24587
subst 24586 7 9 2635 24588
subst 24579 24580 24561 24585 24589
addS 6 1
law 24591
subst 24576 24577 24561 24590 24592
intro 24593
gen 24594
mp 24564 24574 24595
gen 24596
mp 12 24559 24597
intro 24598
+ 0 208
= 24600 208
imp 3 24601
all 24602
+ 0 0
= 24604 0
ind 3
mp 24605 24606 4059
+ 0 6
= 24608 1
s 2
s 9774
= 24611 208
refl 24610
law 24613
subst 24612 2 1 2635 24614
addS 0 1
law 24616
subst 24609 24610 208 24615 24617
intro 24618
gen 24619
mp 24603 24607 24620
mp 4 24599 24621"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 11 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 2 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n2) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2)))) → False)) → False) → ((∀ n9 : Nat, ((((((∀ n10 : Nat, (((n2 + n10) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((n0 * n1) = 0) → (n3 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = (n0 * n1)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n2) → False)) → False) → ((((n0 * n1) = 0) → False) → (((∀ n10 : Nat, (((n2 * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n2) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n2) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2)))) → False)) → False) → ((∀ n9 : Nat, ((((((∀ n10 : Nat, (((n2 + n10) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n0 = 0) → (n5 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n5) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n5) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n0) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n10 : Nat, (((n2 * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n2) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n2) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2)))) → False)) → False) → ((∀ n9 : Nat, ((((((∀ n10 : Nat, (((n2 + n10) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → (((((n1 = 0) → (n7 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n1) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n2) → False)) → False) → (((n1 = 0) → False) → (((∀ n10 : Nat, (((n2 * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n2) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2)))) → False)) → False) → False) → (n7 = 0)) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = (n6 * n8))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n2)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n2)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2))))) → (∃ n9 : Nat, (((∃ n10 : Nat, ((n2 + n10) = (Nat.succ 0))) → (n3 = 0)) ∧ ((((n0 * n1) = 0) → (n3 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n10)))))))) ∧ ((n10 * n9) = (n0 * n1)))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n2)) → ((((n0 * n1) = 0) → False) → ((∃ n10 : Nat, ((n2 * n10) = n9)) → False)))))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n2)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n2)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2))))) → False) → (n3 = 0))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n4)))))))) → (((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n2)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n2)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2))))) → (∃ n9 : Nat, (((∃ n10 : Nat, ((n2 + n10) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n0 = 0) → (n5 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n5)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n5) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n10)))))))) ∧ ((n10 * n9) = n0))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n2)) → (((n0 = 0) → False) → ((∃ n10 : Nat, ((n2 * n10) = n9)) → False)))))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n2)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n2)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2))))) → False) → (n5 = 0))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n6)))))))) → (((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n2)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n2)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2))))) → (∃ n9 : Nat, (((∃ n10 : Nat, ((n2 + n10) = (Nat.succ 0))) → (n7 = 0)) ∧ (((n1 = 0) → (n7 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ ((n10 * n9) = n1))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n2)) → (((n1 = 0) → False) → ((∃ n10 : Nat, ((n2 * n10) = n9)) → False)))))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n2)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n2)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n2))))) → False) → (n7 = 0))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))))))) → (n4 = (n6 * n8))))))))))))))))))) :=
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
