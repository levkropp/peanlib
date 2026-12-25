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
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
v n3
= 4 26
imp 27 7
all 28
imp 29 7
v n4
= 11 31
imp 32 7
all 33
imp 34 7
= 3 26
imp 18 36
imp 35 37
all 38
imp 39 7
imp 30 40
imp 41 7
+ 31 3
= 43 1
imp 44 7
all 45
imp 46 7
= 12 0
imp 47 48
= 31 0
imp 50 48
* 1 5
s 52
= 4 53
imp 54 7
all 55
imp 56 7
* 3 53
+ 58 1
= 12 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 57 64
imp 65 7
s 12
+ 67 3
v n8
= 68 69
imp 70 7
all 71
imp 72 7
s 5
+ 74 3
* 67 26
s 76
= 75 77
imp 78 7
all 79
imp 80 7
* 3 77
+ 82 5
= 31 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
v n9
* 5 91
s 92
+ 93 3
s 67
* 95 26
s 96
= 94 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 92
= 31 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 90 110
imp 73 111
all 112
all 113
s 26
+ 115 3
v n6
s 117
* 118 5
s 119
= 116 120
imp 121 7
all 122
imp 123 7
* 3 120
+ 125 26
= 12 126
imp 127 7
all 128
imp 129 7
imp 130 7
imp 124 131
imp 132 7
imp 133 7
imp 114 134
imp 135 7
imp 136 7
imp 66 137
imp 138 7
imp 139 7
all 140
imp 141 7
imp 142 7
all 143
imp 144 7
* 3 5
v n5
= 146 147
imp 148 7
imp 145 149
imp 150 7
imp 151 7
all 152
imp 153 7
= 4 31
imp 155 7
all 156
imp 157 7
imp 50 7
* 31 3
= 160 5
imp 161 7
all 162
imp 163 7
imp 164 7
imp 159 165
imp 158 166
imp 167 7
imp 154 168
imp 169 7
imp 170 7
imp 51 171
imp 172 7
imp 173 7
imp 49 174
imp 175 7
imp 176 7
all 177
imp 178 7
imp 42 179
imp 42 7
= 5 0
imp 181 182
imp 183 7
imp 180 184
imp 185 7
imp 47 182
imp 50 182
v n7
= 68 189
imp 190 7
all 191
imp 192 7
imp 193 111
all 194
all 195
s 147
* 197 5
s 198
= 116 199
imp 200 7
all 201
imp 202 7
* 3 199
+ 204 26
= 12 205
imp 206 7
all 207
imp 208 7
imp 209 7
imp 203 210
imp 211 7
imp 212 7
imp 196 213
imp 214 7
imp 215 7
imp 66 216
imp 217 7
imp 218 7
all 219
imp 220 7
imp 221 7
all 222
imp 223 7
imp 224 149
imp 225 7
imp 226 7
all 227
imp 228 7
imp 229 168
imp 230 7
imp 231 7
imp 188 232
imp 233 7
imp 234 7
imp 187 235
imp 236 7
imp 237 7
all 238
imp 239 7
= 5 3
imp 240 241
imp 186 242
all 243
all 244
imp 25 245
all 246
all 247"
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
= 70 5
imp 909 89
all 910
imp 911 89
= 326 5
imp 913 89
all 914
imp 915 89
imp 912 916
imp 330 917
all 918
all 919
all 920
* 5 584
s 922
+ 923 1
= 924 273
imp 925 89
all 926
imp 927 89
+ 278 922
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 266 936
imp 251 937
all 938
all 939
= 737 234
imp 941 89
all 942
imp 943 89
+ 239 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 940 953
imp 954 89
imp 955 89
imp 247 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 1 51
imp 964 965
all 966
all 967
= 737 874
imp 969 89
all 970
imp 971 89
+ 879 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 868 981
imp 982 89
imp 983 89
imp 247 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 591
imp 993 89
all 994
imp 995 89
* 5 762
s 997
+ 998 1
= 999 273
imp 1000 89
all 1001
imp 1002 89
+ 278 997
= 127 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 266 1011
imp 996 1012
all 1013
all 1014
* 635 5
s 1016
= 737 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 112
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1015 1031
imp 1032 89
imp 1033 89
imp 247 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
* 1 112
= 5 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 992 1050
all 1051
all 1052
all 1053
= 634 1017
imp 1055 89
all 1056
imp 1057 89
+ 1022 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 1066 89
imp 1015 1067
imp 1068 89
imp 1069 89
imp 247 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1042 104
imp 1078 1079
all 1080
all 1081
all 1082
all 1083
* 5 795
s 1085
+ 1086 1
= 1087 273
imp 1088 89
all 1089
imp 1090 89
+ 278 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 266 1099
imp 755 1100
all 1101
all 1102
imp 1103 849
imp 1104 89
imp 1105 89
imp 247 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 762 584
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 267 112
s 1123
+ 1124 1
+ 584 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 247 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 860 1157
all 1158
all 1159
all 1160
= 169 762
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 861 5
s 1169
= 634 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 247 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 996 1100
all 1196
all 1197
imp 1198 1031
imp 1199 89
imp 1200 89
imp 247 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 912
imp 1195 1210
imp 132 1211
all 1212
all 1213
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
imp 1224 912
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
imp 996 1250
all 1251
all 1252
imp 1253 1031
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
imp 1165 1250
all 1337
all 1338
= 737 1170
imp 1340 89
all 1341
imp 1342 89
+ 1175 112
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
imp 1209 1265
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
imp 1209 1403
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
imp 1209 569
all 1441
imp 1429 1442
all 1443
all 1444
all 1445
all 1446
= 113 51
imp 1448 89
all 1449
imp 1450 89
imp 1451 1400
= 0 0
imp 1453 1400
= 64 0
imp 1455 89
imp 1042 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 232 112
imp 1462 89
all 1463
imp 1464 89
imp 1453 89
imp 916 89
imp 1466 1467
imp 1465 1468
imp 1469 89
imp 1461 1470
imp 1471 89
imp 1472 89
imp 1454 1473
imp 1474 89
imp 1475 89
imp 1452 1476
imp 1477 89
imp 1478 1400
all 1479
all 1480
all 1481
imp 1429 1401
all 1483
all 1484
all 1485
all 1486
+ 584 1
= 1488 51
imp 1489 89
all 1490
imp 1491 89
imp 1492 1335
= 127 0
imp 1494 1335
v n11
* 5 1496
s 1497
+ 1498 1
= 1499 273
imp 1500 89
all 1501
imp 1502 89
+ 278 1497
= 127 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 266 1511
imp 1277 1512
all 1513
all 1514
imp 1515 1297
imp 1516 89
imp 1517 89
imp 247 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
= 1043 267
imp 1527 89
imp 1526 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
= 232 584
imp 1534 89
all 1535
imp 1536 89
imp 1494 89
* 584 1
= 1539 112
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1537 1545
imp 1546 89
imp 1533 1547
imp 1548 89
imp 1549 89
imp 1495 1550
imp 1551 89
imp 1552 89
imp 1493 1553
imp 1554 89
imp 1492 1400
imp 1494 1400
imp 996 1512
all 1558
all 1559
imp 1560 1031
imp 1561 89
imp 1562 89
imp 247 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
= 64 267
imp 1572 89
imp 1571 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
= 1539 5
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1538 1583
imp 1537 1584
imp 1585 89
imp 1578 1586
imp 1587 89
imp 1588 89
imp 1557 1589
imp 1590 89
imp 1591 89
imp 1556 1592
imp 1593 89
= 112 5
imp 1594 1595
imp 1555 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
= 64 127
imp 1604 89
imp 1363 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1372 1273
imp 1233 1611
imp 1612 89
imp 1610 1613
imp 1614 89
imp 1615 89
imp 1336 1616
imp 1617 89
imp 1618 89
imp 1334 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1333 1400
imp 1335 1400
imp 1264 1605
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 1613
imp 1632 89
imp 1633 89
imp 1626 1634
imp 1635 89
imp 1636 89
imp 1625 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 104
imp 1624 1643
all 1644
all 1645
all 1646
all 1647
imp 1209 1573
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1538 1418
imp 1412 1654
imp 1655 89
imp 1653 1656
imp 1657 89
imp 1658 89
imp 1557 1659
imp 1660 89
imp 1661 89
imp 1401 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1399 1218
imp 1494 1218
imp 1168 1352
imp 1670 89
imp 1671 89
imp 247 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 1573
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 1656
imp 1686 89
imp 1687 89
imp 1669 1688
imp 1689 89
imp 1690 89
imp 1668 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1333 1335
= 267 0
imp 1698 1335
= 64 584
imp 1700 89
imp 1308 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1698 89
imp 1707 1273
imp 1233 1708
imp 1709 89
imp 1706 1710
imp 1711 89
imp 1712 89
imp 1699 1713
imp 1714 89
imp 1715 89
imp 1697 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1698 1400
imp 1264 1701
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 1710
imp 1728 89
imp 1729 89
imp 1722 1730
imp 1731 89
imp 1732 89
imp 1625 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
= 17 1
imp 1738 1739
imp 1721 1740
imp 1492 1218
= 584 0
imp 1743 1218
imp 1165 1512
all 1745
all 1746
imp 1747 1352
imp 1748 89
imp 1749 89
imp 247 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
= 64 591
imp 1759 89
imp 1758 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1743 89
imp 1766 1583
imp 1537 1767
imp 1768 89
imp 1765 1769
imp 1770 89
imp 1771 89
imp 1744 1772
imp 1773 89
imp 1774 89
imp 1742 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1743 1400
imp 1571 1760
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 1769
imp 1787 89
imp 1788 89
imp 1781 1789
imp 1790 89
imp 1791 89
imp 1556 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 104
imp 1780 1798
all 1799
+ 591 1
= 1801 51
imp 1802 89
all 1803
imp 1804 89
imp 1805 1218
v n12
* 5 1807
s 1808
+ 1809 1
= 1810 273
imp 1811 89
all 1812
imp 1813 89
+ 278 1808
= 127 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
imp 266 1822
imp 1165 1823
all 1824
all 1825
imp 1826 1352
imp 1827 89
imp 1828 89
imp 247 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 1605
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
= 232 591
imp 1843 89
all 1844
imp 1845 89
* 591 1
= 1847 5
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1372 1852
imp 1846 1853
imp 1854 89
imp 1842 1855
imp 1856 89
imp 1857 89
imp 1336 1858
imp 1859 89
imp 1860 89
imp 1806 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1805 1400
imp 996 1823
all 1868
all 1869
imp 1870 1031
imp 1871 89
imp 1872 89
imp 247 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 1605
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 1855
imp 1887 89
imp 1888 89
imp 1626 1889
imp 1890 89
imp 1891 89
imp 1867 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 104
imp 1866 1898
all 1899
all 1900
hyp
spec 1647 17 1902
spec 1901 112 1903
spec 1800 5 1904
spec 1741 1 1905
imp 965 89
= 1 112
imp 1907 1908
imp 569 1909
all 1910
imp 1911 89
imp 1465 1912
imp 1913 89
imp 1914 1696
imp 1914 89
imp 1916 1400
imp 1917 89
imp 1915 1918
mp 1915 1902 1902
intro 1920
intro 1921
mp 1919 1902 1922
intro 1923
dne 1924
mp 1914 1925 1902
mp 1696 1906 1926
mp 1667 1927 1902
intro 1928
intro 1929
gen 1930
gen 1931
intro 1932
gen 1933
gen 1934
intro 1935
imp 1758 1573
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 1586
imp 1942 89
imp 1943 89
imp 1669 1944
imp 1945 89
imp 1946 89
imp 1742 1947
imp 1948 89
imp 1949 89
all 1950
= 112 17
= 1364 267
imp 1953 89
imp 1526 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
= 1539 17
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1538 1964
imp 1537 1965
imp 1966 89
imp 1959 1967
imp 1968 89
imp 1969 89
imp 1495 1970
imp 1971 89
imp 1972 89
imp 1493 1973
imp 1974 89
imp 1805 1494
imp 1698 1494
= 169 1234
imp 1978 89
all 1979
imp 1980 89
imp 1981 1823
all 1982
all 1983
s 762
* 1985 5
s 1986
= 737 1987
imp 1988 89
all 1989
imp 1990 89
* 1 1987
+ 1992 112
= 17 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1991 1998
imp 1999 89
imp 2000 89
imp 1984 2001
imp 2002 89
imp 2003 89
imp 247 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
= 1043 584
imp 2013 89
imp 2012 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
= 1847 112
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 1707 2024
imp 1846 2025
imp 2026 89
imp 2019 2027
imp 2028 89
imp 2029 89
imp 1977 2030
imp 2031 89
imp 2032 89
imp 1976 2033
imp 2034 89
imp 1805 1335
imp 1277 1823
all 2037
all 2038
imp 2039 1297
imp 2040 89
imp 2041 89
imp 247 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 1701
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 1707 1852
imp 1846 2056
imp 2057 89
imp 2055 2058
imp 2059 89
imp 2060 89
imp 1699 2061
imp 2062 89
imp 2063 89
imp 2036 2064
imp 2065 89
= 127 112
imp 2066 2067
imp 2035 2068
+ 762 1
= 2070 51
imp 2071 89
all 2072
imp 2073 89
imp 2074 1698
imp 1743 1698
= 169 1496
imp 2077 89
all 2078
imp 2079 89
v n13
* 5 2081
s 2082
+ 2083 1
= 2084 273
imp 2085 89
all 2086
imp 2087 89
+ 278 2082
= 127 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2088 2094
imp 2095 89
imp 266 2096
imp 2080 2097
all 2098
all 2099
s 795
* 2101 5
s 2102
= 737 2103
imp 2104 89
all 2105
imp 2106 89
* 1 2103
+ 2108 112
= 17 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2107 2114
imp 2115 89
imp 2116 89
imp 2100 2117
imp 2118 89
imp 2119 89
imp 247 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
* 1 127
= 2129 591
imp 2130 89
imp 2128 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
= 232 762
imp 2137 89
all 2138
imp 2139 89
* 762 1
= 2141 127
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 1766 2146
imp 2140 2147
imp 2148 89
imp 2136 2149
imp 2150 89
imp 2151 89
imp 2076 2152
imp 2153 89
imp 2154 89
imp 2075 2155
imp 2156 89
imp 2074 1400
imp 996 2097
all 2159
all 2160
imp 2161 1031
imp 2162 89
imp 2163 89
imp 247 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 1760
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
= 2141 5
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 1766 2182
imp 2140 2183
imp 2184 89
imp 2177 2185
imp 2186 89
imp 2187 89
imp 1781 2188
imp 2189 89
imp 2190 89
imp 2158 2191
imp 2192 89
= 267 5
imp 2193 2194
imp 2157 2195
all 2196
+ 795 1
= 2198 51
imp 2199 89
all 2200
imp 2201 89
imp 2202 1743
= 591 0
imp 2204 1743
= 169 1807
imp 2206 89
all 2207
imp 2208 89
v n14
* 5 2210
s 2211
+ 2212 1
= 2213 273
imp 2214 89
all 2215
imp 2216 89
+ 278 2211
= 127 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2217 2223
imp 2224 89
imp 266 2225
imp 2209 2226
all 2227
all 2228
s 1234
* 2230 5
s 2231
= 737 2232
imp 2233 89
all 2234
imp 2235 89
* 1 2232
+ 2237 112
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2236 2243
imp 2244 89
imp 2245 89
imp 2229 2246
imp 2247 89
imp 2248 89
imp 247 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
= 1043 762
imp 2258 89
imp 2257 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
= 232 795
imp 2265 89
all 2266
imp 2267 89
imp 2204 89
* 795 1
= 2270 112
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2269 2275
imp 2268 2276
imp 2277 89
imp 2264 2278
imp 2279 89
imp 2280 89
imp 2205 2281
imp 2282 89
imp 2283 89
imp 2203 2284
imp 2285 89
imp 2202 1400
imp 2204 1400
imp 996 2226
all 2289
all 2290
imp 2291 1031
imp 2292 89
imp 2293 89
imp 247 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
= 64 762
imp 2303 89
imp 2302 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
= 2270 5
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2269 2314
imp 2268 2315
imp 2316 89
imp 2309 2317
imp 2318 89
imp 2319 89
imp 2288 2320
imp 2321 89
imp 2322 89
imp 2287 2323
imp 2324 89
= 584 5
imp 2325 2326
imp 2286 2327
all 2328
all 2329
+ 1234 1
= 2331 51
imp 2332 89
all 2333
imp 2334 89
imp 2335 1335
= 762 0
imp 2337 1335
v n15
* 5 2339
s 2340
+ 2341 1
= 2342 273
imp 2343 89
all 2344
imp 2345 89
+ 278 2340
= 127 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 2346 2352
imp 2353 89
imp 266 2354
imp 1277 2355
all 2356
all 2357
imp 2358 1297
imp 2359 89
imp 2360 89
imp 247 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
= 1043 795
imp 2370 89
imp 2369 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
= 232 1234
imp 2377 89
all 2378
imp 2379 89
imp 2337 89
* 1234 1
= 2382 112
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2381 2387
imp 2380 2388
imp 2389 89
imp 2376 2390
imp 2391 89
imp 2392 89
imp 2338 2393
imp 2394 89
imp 2395 89
imp 2336 2396
imp 2397 89
imp 2335 1400
imp 2337 1400
imp 996 2355
all 2401
all 2402
imp 2403 1031
imp 2404 89
imp 2405 89
imp 247 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
= 64 795
imp 2415 89
imp 2414 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
= 2382 5
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2381 2426
imp 2380 2427
imp 2428 89
imp 2421 2429
imp 2430 89
imp 2431 89
imp 2400 2432
imp 2433 89
imp 2434 89
imp 2399 2435
imp 2436 89
imp 2437 1595
imp 2398 2438
all 2439
all 2440
all 2441
+ 1496 1
= 2443 51
imp 2444 89
all 2445
imp 2446 89
imp 2447 1335
v n16
* 5 2449
s 2450
+ 2451 1
= 2452 273
imp 2453 89
all 2454
imp 2455 89
+ 278 2450
= 127 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2456 2462
imp 2463 89
imp 266 2464
imp 1277 2465
all 2466
all 2467
imp 2468 1297
imp 2469 89
imp 2470 89
imp 247 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 1528
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
= 232 1496
imp 2485 89
all 2486
imp 2487 89
* 1496 1
= 2489 112
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 1538 2494
imp 2488 2495
imp 2496 89
imp 2484 2497
imp 2498 89
imp 2499 89
imp 1495 2500
imp 2501 89
imp 2502 89
imp 2448 2503
imp 2504 89
imp 2447 1400
imp 996 2465
all 2507
all 2508
imp 2509 1031
imp 2510 89
imp 2511 89
imp 247 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 1573
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
= 2489 5
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 1538 2530
imp 2488 2531
imp 2532 89
imp 2525 2533
imp 2534 89
imp 2535 89
imp 1557 2536
imp 2537 89
imp 2538 89
imp 2506 2539
imp 2540 89
imp 2541 1595
imp 2505 2542
all 2543
all 2544
all 2545
all 2546
spec 1602 267 1902
spec 2547 127 2548
spec 2442 112 2549
spec 2330 5 2550
spec 2197 17 2551
spec 2069 1 2552
mp 1975 2553 1902
mp 1949 2554 1902
mp 1952 1902 2555
intro 2556
gen 2557
mp 1951 1902 2558
intro 2559
dne 2560
mp 37 1902 2561
intro 2562
gen 2563
mp 1623 1902 2564
intro 2565
dne 2566
intro 2567
intro 2568
gen 2569
gen 2570
gen 2571
gen 2572
mp 1648 1936 2573
intro 2574
imp 1492 89
= 25 127
imp 2577 89
all 2578
imp 2579 89
= 1329 5
imp 2581 89
all 2582
imp 2583 89
= 8 267
imp 2585 89
all 2586
imp 2587 89
= 127 1
imp 2588 2589
imp 2584 2590
spec 214 112 1902
spec 2591 5 2592
= 59 584
imp 2594 89
all 2595
imp 2596 89
imp 1526 2597
all 2598
imp 2599 1314
imp 1314 2599
imp 2601 89
imp 2600 2602
imp 1571 1572
all 2604
imp 1837 1700
all 2606
= 59 591
imp 2608 89
all 2609
imp 2610 89
imp 2012 2611
all 2612
= 1329 112
imp 2614 89
all 2615
imp 2616 89
imp 2613 2617
imp 2617 2613
imp 2619 89
imp 2618 2620
imp 2621 89
imp 1852 2622
imp 2607 2623
imp 1707 2624
imp 1846 2625
imp 2172 1759
all 2627
= 59 762
imp 2629 89
all 2630
imp 2631 89
imp 2128 2632
all 2633
= 1488 17
imp 2635 89
all 2636
imp 2637 89
imp 2634 2638
imp 2638 2634
imp 2640 89
imp 2639 2641
imp 2642 89
imp 2182 2643
imp 2628 2644
imp 1766 2645
imp 2140 2646
all 2647
imp 2302 1265
all 2649
imp 2257 569
all 2651
= 1801 17
imp 2653 89
all 2654
imp 2655 89
imp 2652 2656
imp 2656 2652
imp 2658 89
imp 2657 2659
imp 2660 89
imp 2314 2661
imp 2650 2662
imp 1219 2663
imp 2268 2664
all 2665
all 2666
imp 2414 1265
all 2668
imp 2369 569
all 2670
imp 2671 1314
imp 1314 2671
imp 2673 89
imp 2672 2674
imp 2675 89
imp 2426 2676
imp 2669 2677
imp 1219 2678
imp 2380 2679
all 2680
all 2681
all 2682
spec 1327 267 1902
spec 2683 112 2684
spec 2667 127 2685
spec 2648 5 2686
spec 2626 1 2687
= 1801 5
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
= 7 591
imp 2694 89
all 2695
imp 2696 89
imp 2693 2697
spec 631 267 1902
spec 2698 51 2699
mp 2576 2700 1902
mp 1537 2688 2701
mp 1538 2702 1902
imp 1698 1218
imp 1837 1701
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 2058
imp 2710 89
imp 2711 89
imp 2704 2712
imp 2713 89
imp 2714 89
imp 1806 2715
imp 2716 89
imp 2717 2607
imp 2193 2628
all 2719
imp 2302 1403
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 1219 2314
imp 2268 2726
imp 2727 89
imp 2725 2728
imp 2729 89
imp 2730 89
imp 1402 2731
imp 2732 89
imp 2733 89
imp 2287 2734
imp 2735 89
imp 2736 2650
all 2737
all 2738
spec 1434 267 1902
spec 2739 127 2740
spec 2720 5 2741
spec 2718 1 2742
mp 1594 2743 1902
mp 2605 2703 2744
imp 2717 2057
imp 2193 2184
all 2747
imp 2736 2727
all 2749
all 2750
spec 1439 267 1902
spec 2751 127 2752
spec 2748 5 2753
spec 2746 1 2754
mp 1594 2755 1902
mp 1537 2756 2701
mp 1538 2757 1902
mp 1583 2745 2758
mp 2600 1902 1902
intro 2760
intro 2761
mp 2603 2759 2762
intro 2763
dne 2764
imp 2012 1701
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 2058
imp 2771 89
imp 2772 89
imp 1977 2773
imp 2774 89
imp 2775 89
imp 1976 2776
imp 2777 89
imp 2778 2613
imp 2172 2632
all 2780
imp 2193 2781
all 2782
imp 2302 569
all 2784
imp 2736 2785
all 2786
all 2787
spec 1446 267 1902
spec 2788 127 2789
spec 2783 112 2790
spec 2779 17 2791
mp 1555 2792 1902
mp 2599 2765 2793
mp 1314 2593 2794
imp 1571 2597
all 2796
imp 2797 2580
imp 2580 2797
imp 2799 89
imp 2798 2800
imp 1526 1527
all 2802
imp 2012 1700
all 2804
imp 1837 2611
all 2806
= 113 267
imp 2808 89
all 2809
imp 2810 89
imp 2807 2811
imp 2811 2807
imp 2813 89
imp 2812 2814
imp 2815 89
imp 1852 2816
imp 2805 2817
imp 1707 2818
imp 1846 2819
imp 1277 2097
all 2821
all 2822
imp 2823 1297
imp 2824 89
imp 2825 89
imp 247 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 2632
all 2835
imp 2836 1314
imp 1314 2836
imp 2838 89
imp 2837 2839
imp 2840 89
imp 2182 2841
imp 2628 2842
imp 1766 2843
imp 2140 2844
all 2845
imp 1981 2226
all 2847
all 2848
imp 2849 2001
imp 2850 89
imp 2851 89
imp 247 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 569
all 2861
= 1329 17
imp 2863 89
all 2864
imp 2865 89
imp 2862 2866
imp 2866 2862
imp 2868 89
imp 2867 2869
imp 2870 89
imp 2314 2871
imp 2650 2872
imp 1219 2873
imp 2268 2874
all 2875
all 2876
spec 2683 5 2684
spec 2877 127 2878
spec 2846 112 2879
spec 2820 17 2880
mp 1537 2881 2701
mp 1538 2882 1902
imp 2778 2805
spec 2720 112 2741
spec 2884 17 2885
mp 1555 2886 1902
mp 2803 2883 2887
imp 2778 2057
spec 2748 112 2753
spec 2889 17 2890
mp 1555 2891 1902
mp 1537 2892 2701
mp 1538 2893 1902
mp 1544 2888 2894
mp 2798 1902 1902
intro 2896
intro 2897
mp 2801 2895 2898
intro 2899
dne 2900
imp 2717 2807
spec 2783 5 2790
spec 2902 1 2903
mp 1594 2904 1902
mp 2797 2901 2905
mp 2580 2795 2906
mp 1595 1902 2907
intro 2908
= 1 17
imp 1571 1456
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 1466 1583
imp 1537 2916
imp 2917 89
imp 2915 2918
imp 2919 89
imp 2920 89
imp 1454 2921
imp 2922 89
imp 2923 89
imp 1556 2924
imp 2925 89
imp 1453 1218
imp 1837 1456
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 1466 1852
imp 1846 2933
imp 2934 89
imp 2932 2935
imp 2936 89
imp 2937 89
imp 2927 2938
imp 2939 89
imp 2940 89
imp 1806 2941
imp 2942 89
imp 2943 1218
imp 2172 1456
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 1466 2182
imp 2140 2950
imp 2951 89
imp 2949 2952
imp 2953 89
imp 2954 89
imp 1454 2955
imp 2956 89
imp 2957 89
imp 2158 2958
imp 2959 89
imp 2960 1400
all 2961
spec 1481 267 1902
spec 2962 5 2963
spec 2944 1 2964
imp 191 1218
= 1364 5
imp 2967 89
imp 1837 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
= 1847 17
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 192 2978
imp 1846 2979
imp 2980 89
imp 2973 2981
imp 2982 89
imp 2983 89
imp 2966 2984
imp 2985 89
imp 2986 89
imp 1806 2987
imp 2988 89
subst 2989 127 0 1902 1902
mp 2926 2965 2990
refl 5
law 2992
subst 2910 5 0 2991 2993
imp 1453 1335
= 1043 0
imp 2996 89
imp 1526 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 1466 1544
imp 1537 3003
imp 3004 89
imp 3002 3005
imp 3006 89
imp 3007 89
imp 2995 3008
imp 3009 89
imp 3010 89
imp 1493 3011
imp 3012 89
imp 1453 1494
imp 2012 1456
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 2935
imp 3020 89
imp 3021 89
imp 3014 3022
imp 3023 89
imp 3024 89
imp 1976 3025
imp 3026 89
imp 3027 1494
spec 2962 112 2963
spec 3028 17 3029
imp 191 1494
= 2129 5
imp 3032 89
imp 2012 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
= 1847 127
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 192 3043
imp 1846 3044
imp 3045 89
imp 3038 3046
imp 3047 89
imp 3048 89
imp 3031 3049
imp 3050 89
imp 3051 89
imp 1976 3052
imp 3053 89
subst 3054 127 0 1902 1902
mp 3013 3030 3055
subst 2589 0 5 2994 3056
mp 1595 1902 3057
intro 3058
mp 1538 2909 3059
intro 3060
dne 3061
mp 1595 1902 3062
intro 3063
imp 2717 1806
imp 2193 2158
all 3066
imp 2736 2287
all 3068
all 3069
spec 1486 267 1902
spec 3070 127 3071
spec 3067 5 3072
spec 3065 1 3073
mp 1594 3074 1902
mp 1492 3075 1902
subst 2910 5 0 3076 2993
imp 2778 1976
spec 3067 112 3072
spec 3078 17 3079
mp 1555 3080 1902
mp 1492 3081 1902
subst 2589 0 5 3077 3082
mp 1595 1902 3083
intro 3084
mp 2576 3064 3085
intro 3086
dne 3087
intro 3088
intro 3089
gen 3090
gen 3091
gen 3092
gen 3093
gen 3094
gen 3095
mp 1603 2575 3096
intro 3097
mp 1399 1902 1902
intro 3099
mp 1420 1902 1902
intro 3101
intro 3102
mp 1422 1902 3103
intro 3104
dne 3105
mp 1420 3100 3106
intro 3107
mp 1408 1902 1902
intro 3109
intro 3110
mp 1422 1902 3111
intro 3112
dne 3113
mp 1408 3108 3114
intro 3115
mp 1423 1902 1902
intro 3117
intro 3118
mp 1425 1902 3119
intro 3120
dne 3121
mp 1423 3116 3122
intro 3123
mp 1402 1902 1902
intro 3125
intro 3126
mp 1425 1902 3127
intro 3128
dne 3129
mp 1402 3124 3130
intro 3131
mp 1426 1902 1902
intro 3133
intro 3134
mp 1428 1902 3135
intro 3136
dne 3137
mp 1426 3132 3138
intro 3139
mp 1401 1902 1902
intro 3141
intro 3142
mp 1428 1902 3143
intro 3144
dne 3145
mp 1401 3140 3146
intro 3147
mp 1429 3148 1902
intro 3149
intro 3150
gen 3151
gen 3152
gen 3153
gen 3154
mp 1487 3098 3155
intro 3156
refl 0
law 3158
mp 1453 1902 3159
intro 3160
mp 1469 1902 1902
intro 3162
intro 3163
mp 1471 1902 3164
intro 3165
dne 3166
mp 1469 3161 3167
intro 3168
mp 1461 1902 1902
intro 3170
intro 3171
mp 1471 1902 3172
intro 3173
dne 3174
mp 1461 3169 3175
intro 3176
mp 1472 1902 1902
intro 3178
intro 3179
mp 1474 1902 3180
intro 3181
dne 3182
mp 1472 3177 3183
intro 3184
mp 1454 1902 1902
intro 3186
intro 3187
mp 1474 1902 3188
intro 3189
dne 3190
mp 1454 3185 3191
intro 3192
mp 1475 1902 1902
intro 3194
intro 3195
mp 1477 1902 3196
intro 3197
dne 3198
mp 1475 3193 3199
intro 3200
mp 1452 1902 1902
intro 3202
intro 3203
mp 1477 1902 3204
intro 3205
dne 3206
mp 1452 3201 3207
intro 3208
mp 1478 3209 1902
intro 3210
gen 3211
gen 3212
gen 3213
mp 1482 3157 3214
intro 3215
spec 567 5 1902
imp 1363 1365
imp 1555 3218
= 1364 584
imp 3220 89
imp 2012 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 1707 2978
imp 1846 3227
imp 3228 89
imp 3226 3229
imp 3230 89
imp 3231 89
imp 1977 3232
imp 3233 89
imp 3234 89
imp 1976 3235
imp 3236 89
imp 1526 1572
imp 3237 3238
all 3239
imp 2074 1218
imp 1165 2097
all 3242
all 3243
imp 3244 1352
imp 3245 89
imp 3246 89
imp 247 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
= 1364 591
imp 3256 89
imp 3255 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
= 2141 17
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 1766 3267
imp 2140 3268
imp 3269 89
imp 3262 3270
imp 3271 89
imp 3272 89
imp 1744 3273
imp 3274 89
imp 3275 89
imp 3241 3276
imp 3277 89
imp 1881 1700
imp 3278 3279
all 3280
all 3281
imp 2202 1218
imp 1165 2226
all 3284
all 3285
imp 3286 1352
imp 3287 89
imp 3288 89
imp 247 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 1366
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
= 2270 17
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 1372 3307
imp 2268 3308
imp 3309 89
imp 3302 3310
imp 3311 89
imp 3312 89
imp 1336 3313
imp 3314 89
imp 3315 89
imp 3283 3316
imp 3317 89
imp 2172 1265
imp 3318 3319
all 3320
all 3321
all 3322
spec 1394 127 1902
spec 3323 112 3324
spec 3282 17 3325
spec 3240 5 3326
spec 3219 1 3327
mp 1388 3328 1902
mp 1209 3329 1902
mp 1265 3217 3330
intro 3331
intro 3332
gen 3333
intro 3334
gen 3335
gen 3336
gen 3337
gen 3338
mp 1447 3216 3339
intro 3340
mp 1412 1902 1902
mp 1219 3342 1902
intro 3343
mp 1420 3344 3106
intro 3345
mp 1408 3346 3114
intro 3347
mp 1423 3348 3122
intro 3349
mp 1402 3350 3130
intro 3351
mp 1426 3352 3138
intro 3353
mp 1401 3354 3146
intro 3355
mp 1429 3356 1902
intro 3357
intro 3358
intro 3359
gen 3360
gen 3361
gen 3362
gen 3363
mp 1440 3341 3364
intro 3365
intro 3330
gen 3367
intro 3368
gen 3369
gen 3370
gen 3371
gen 3372
mp 1435 3366 3373
intro 3374
* 5 17
= 3376 127
imp 1339 1184
imp 3378 89
imp 3379 89
imp 247 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
= 634 1283
imp 3389 89
all 3390
imp 3391 89
+ 1288 127
= 17 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3392 3398
imp 3399 89
imp 3400 89
imp 1515 3401
imp 3402 89
imp 3403 89
imp 247 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 1526 104
imp 3412 3413
= 634 1987
imp 3415 89
all 3416
imp 3417 89
+ 1992 127
= 17 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3418 3424
imp 3425 89
imp 3426 89
imp 1984 3427
imp 3428 89
imp 3429 89
imp 247 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 2012 104
imp 3438 3439
all 3440
imp 2161 1067
imp 3442 89
imp 3443 89
imp 247 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 2172 104
imp 3452 3453
all 3454
all 3455
spec 1083 267 1902
spec 3456 112 3457
spec 3441 1 3458
spec 3414 5 3459
mp 1363 3460 1902
mp 3388 3461 1902
subst 1527 1 5 3462 1902
intro 3463
mp 1365 1902 1902
intro 3465
intro 3466
mp 1367 1902 3467
intro 3468
dne 3469
mp 1365 3464 3470
intro 3471
mp 1363 1902 1902
intro 3473
intro 3474
mp 1367 1902 3475
intro 3476
dne 3477
mp 1363 3472 3478
intro 3479
mp 1368 3480 1902
mp 3377 1902 3481
intro 3482
gen 3483
mp 1370 1902 3484
intro 3485
dne 3486
intro 3487
mp 1379 1902 1902
intro 3489
intro 3490
mp 1381 1902 3491
intro 3492
dne 3493
mp 1379 3488 3494
intro 3495
mp 1371 1902 1902
intro 3497
intro 3498
mp 1381 1902 3499
intro 3500
dne 3501
mp 1371 3496 3502
intro 3503
mp 1382 1902 1902
intro 3505
intro 3506
mp 1384 1902 3507
intro 3508
dne 3509
mp 1382 3504 3510
intro 3511
mp 1336 1902 1902
intro 3513
intro 3514
mp 1384 1902 3515
intro 3516
dne 3517
mp 1336 3512 3518
intro 3519
mp 1385 1902 1902
intro 3521
intro 3522
mp 1387 1902 3523
intro 3524
dne 3525
mp 1385 3520 3526
intro 3527
mp 1334 1902 1902
intro 3529
intro 3530
mp 1387 1902 3531
intro 3532
dne 3533
mp 1334 3528 3534
intro 3535
mp 1388 3536 1902
intro 3537
intro 3538
gen 3539
gen 3540
gen 3541
gen 3542
gen 3543
mp 1395 3375 3544
intro 3545
imp 1264 89
all 3547
imp 755 1512
all 3549
all 3550
imp 3551 849
imp 3552 89
imp 3553 89
imp 247 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
spec 907 127 1902
spec 3565 5 3566
imp 1981 1512
all 3568
all 3569
imp 3570 2001
imp 3571 89
imp 3572 89
imp 247 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 755 1823
all 3584
all 3585
imp 3586 849
imp 3587 89
imp 3588 89
imp 247 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
spec 907 267 1902
spec 3600 127 3601
* 17 591
* 3603 1
= 3604 267
imp 3605 89
all 3606
imp 3607 89
* 17 112
= 3604 3609
imp 3610 89
all 3611
imp 3612 89
imp 1400 89
* 112 762
* 3615 1
= 3616 148
imp 3617 89
all 3618
imp 3619 89
imp 3620 2181
imp 1219 3621
* 146 1
* 127 5
= 3623 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 912
imp 1372 3629
all 3630
spec 1228 5 1902
spec 3631 584 3632
spec 3622 17 3633
= 267 1
subst 2910 5 0 1902 2993
spec 49 17 1902
subst 2996 0 5 3636 3637
= 1 3609
refl 3376
law 3640
subst 3639 3376 127 1902 3641
subst 3635 3376 0 3638 3642
mp 1494 1902 3643
intro 3644
mp 3614 3634 3645
= 3616 5
imp 3647 89
all 3648
imp 3649 89
subst 3650 127 3376 3642 1902
mp 3613 3646 3651
mp 2023 1902 3652
intro 3653
= 3604 5
imp 3655 89
all 3656
imp 3657 89
= 3616 17
imp 3659 89
all 3660
imp 3661 89
imp 912 3650
imp 3662 3663
* 127 795
* 3665 1
= 3666 17
imp 3667 89
all 3668
imp 3669 89
= 3666 5
imp 3671 89
all 3672
imp 3673 89
imp 912 3674
imp 3670 3675
all 3676
spec 920 922 1902
spec 3677 1 3678
spec 3664 127 3679
= 169 1985
imp 3681 89
all 3682
imp 3683 89
imp 3684 1512
all 3685
all 3686
s 3665
+ 3688 1
s 861
* 3690 5
s 3691
= 3689 3692
imp 3693 89
all 3694
imp 3695 89
* 1 3692
+ 3697 3665
= 17 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3696 3703
imp 3704 89
imp 3705 89
imp 3687 3706
imp 3707 89
imp 3708 89
imp 247 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
= 634 584
imp 3718 89
all 3719
imp 3720 89
+ 635 1
= 3722 591
imp 3723 89
all 3724
imp 3725 89
= 169 2101
imp 3727 89
all 3728
imp 3729 89
imp 3730 1823
all 3731
all 3732
* 267 1234
s 3734
+ 3735 1
s 1281
* 3737 5
s 3738
= 3736 3739
imp 3740 89
all 3741
imp 3742 89
* 1 3739
+ 3744 3734
= 17 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3743 3750
imp 3751 89
imp 3752 89
imp 3733 3753
imp 3754 89
imp 3755 89
imp 247 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 2080 1823
all 3765
all 3766
imp 3767 2117
imp 3768 89
imp 3769 89
imp 247 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 3650
imp 3764 3779
imp 3726 3780
+ 861 1
= 3782 762
imp 3783 89
all 3784
imp 3785 89
= 169 2230
imp 3787 89
all 3788
imp 3789 89
imp 3790 2097
all 3791
all 3792
s 1985
* 3794 5
s 3795
= 634 3796
imp 3797 89
all 3798
imp 3799 89
* 1 3796
+ 3801 127
= 17 3802
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 3800 3807
imp 3808 89
imp 3809 89
imp 3793 3810
imp 3811 89
imp 3812 89
imp 247 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 2209 2097
all 3822
all 3823
imp 3824 2246
imp 3825 89
imp 3826 89
imp 247 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 912
imp 3821 3836
imp 3786 3837
all 3838
+ 1281 1
= 3840 112
imp 3841 89
all 3842
imp 3843 89
s 1496
= 169 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 2226
all 3850
all 3851
s 2101
* 3853 5
s 3854
= 634 3855
imp 3856 89
all 3857
imp 3858 89
* 1 3855
+ 3860 127
= 17 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3859 3866
imp 3867 89
imp 3868 89
imp 3852 3869
imp 3870 89
imp 3871 89
imp 247 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 2302 912
imp 3880 3881
imp 3844 3882
all 3883
all 3884
imp 1165 2355
all 3886
all 3887
imp 3888 1184
imp 3889 89
imp 3890 89
imp 247 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 2414 912
imp 3899 3900
imp 132 3901
all 3902
all 3903
all 3904
spec 1216 584 1902
spec 3905 371 3906
spec 3885 267 3907
spec 3839 922 3908
spec 3781 1 3909
= 1488 127
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
spec 2698 112 2699
mp 3915 3916 1902
mp 3721 3910 3917
imp 1747 1184
imp 3919 89
imp 3920 89
imp 247 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
* 112 1234
s 3930
+ 3931 1
= 3932 3739
imp 3933 89
all 3934
imp 3935 89
+ 3744 3930
= 17 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 3936 3942
imp 3943 89
imp 3944 89
imp 3733 3945
imp 3946 89
imp 3947 89
imp 247 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 2050 3956
imp 755 2097
all 3958
all 3959
imp 3960 849
imp 3961 89
imp 3962 89
imp 247 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 865 2097
all 3972
all 3973
* 112 1496
s 3975
+ 3976 1
= 3977 874
imp 3978 89
all 3979
imp 3980 89
+ 879 3975
= 17 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3981 3987
imp 3988 89
imp 3989 89
imp 3974 3990
imp 3991 89
imp 3992 89
imp 247 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 3971 4001
all 4002
spec 902 584 1902
spec 4003 112 4004
spec 3957 5 4005
mp 3929 4006 1902
mp 3717 3918 4007
mp 3581 4008 1902
mp 3658 3680 4009
imp 3778 2597
spec 4011 1 1902
mp 3581 4012 1902
mp 440 4010 4013
mp 3608 3654 4014
intro 4015
imp 2050 1527
spec 4017 5 1902
mp 3929 4018 1902
mp 3377 4016 4019
mp 89 1902 4020
intro 4021
gen 4022
mp 3583 3602 4023
intro 4024
dne 4025
mp 89 1902 4026
intro 4027
gen 4028
mp 3548 3567 4029
intro 4030
dne 4031
intro 4032
dne 4033
intro 4034
mp 1315 1902 4035
imp 1758 89
all 4037
spec 3600 17 3601
= 70 267
imp 4040 89
all 4041
imp 4042 89
= 1413 17
imp 4044 89
all 4045
imp 4046 89
imp 912 1417
imp 4047 4048
all 4049
spec 920 5 1902
spec 4050 1 4051
spec 918 127 4052
imp 3570 3427
imp 4054 89
imp 4055 89
imp 247 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
= 1801 267
imp 4065 89
all 4066
imp 4067 89
= 3722 2103
imp 4069 89
all 4070
imp 4071 89
+ 2108 267
= 17 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
imp 4080 89
imp 3767 4081
imp 4082 89
imp 4083 89
imp 247 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 2050 916
imp 4092 4093
imp 4068 4094
= 2070 584
imp 4096 89
all 4097
imp 4098 89
= 634 2232
imp 4100 89
all 4101
imp 4102 89
+ 2237 127
= 17 4104
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 4103 4109
imp 4110 89
imp 4111 89
imp 3824 4112
imp 4113 89
imp 4114 89
imp 247 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 1981 2097
all 4124
all 4125
imp 4126 2001
imp 4127 89
imp 4128 89
imp 247 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 912
imp 4123 4138
imp 4099 4139
all 4140
= 2198 112
imp 4142 89
all 4143
imp 4144 89
= 169 2081
imp 4146 89
all 4147
imp 4148 89
imp 4149 2226
all 4150
all 4151
* 3845 5
s 4153
= 634 4154
imp 4155 89
all 4156
imp 4157 89
* 1 4154
+ 4159 127
= 17 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4158 4165
imp 4166 89
imp 4167 89
imp 4152 4168
imp 4169 89
imp 4170 89
imp 247 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 3881
imp 4145 4180
all 4181
all 4182
spec 3905 267 3906
spec 4183 112 4184
spec 4141 5 4185
spec 4095 1 4186
mp 3914 4187 1902
mp 4064 4188 1902
mp 1758 4189 1902
mp 912 4053 4190
spec 438 17 1902
spec 4017 1 1902
mp 1758 4193 1902
mp 1365 4192 4194
intro 4195
mp 440 4191 4196
mp 4043 1902 4197
intro 4198
gen 4199
mp 4038 4039 4200
intro 4201
dne 4202
intro 4203
gen 4204
intro 4205
mp 1316 4036 4206
intro 4207
intro 4208
intro 4209
intro 4210
intro 4211
gen 4212
gen 4213
gen 4214
gen 4215
gen 4216
mp 1328 3546 4217
intro 4218
spec 328 1 1902
= 127 193
imp 4221 89
all 4222
spec 198 112 1902
mp 1372 4224 1902
= 148 17
* 148 193
= 4227 220
* 146 193
* 112 193
= 4229 4230
= 146 112
imp 4231 4232
* 1123 193
= 4234 221
= 1123 5
imp 4235 4236
all 4237
spec 229 148 1902
spec 4238 17 4239
spec 4233 1 4240
= 3623 326
* 146 267
= 4243 1
* 127 112
* 4245 5
* 17 127
* 267 127
* 4248 17
= 4249 1
* 1 267
= 1268 4251
spec 66 127 1902
spec 4252 17 4253
subst 4250 146 4247 4254 1902
* 112 127
* 5 4256
= 1 4249
* 4256 5
* 127 267
* 4260 17
= 4261 1
* 5 127
* 112 4263
* 17 267
* 127 4265
= 4266 1
* 5 112
* 4268 127
* 4247 1
* 17 1413
= 4270 4271
* 148 1
* 112 59
= 4273 4274
all 4275
spec 86 5 1902
spec 4276 112 4277
spec 4272 127 4278
* 148 127
= 4243 4251
= 1413 2129
spec 66 112 1902
spec 4282 5 4283
refl 4280
law 4285
subst 4281 148 4268 4284 4286
= 1 4243
* 127 70
= 3623 4289
* 267 5
* 4291 1
* 267 59
= 4292 4293
all 4294
spec 86 112 1902
spec 4295 5 4296
spec 4290 127 4297
subst 4288 4280 4264 4298 4286
subst 4267 4280 4269 4287 4299
subst 4267 4269 4257 4279 4300
* 112 3624
* 267 17
* 127 4303
= 4304 1413
spec 4252 5 4253
refl 4302
law 4307
subst 4305 3624 4263 4306 4308
* 4260 1
* 127 1268
= 4310 4311
spec 4295 127 4296
spec 4312 5 4313
subst 4262 4302 4264 4309 4314
subst 4262 4264 4257 4301 4315
= 4249 1364
spec 4252 112 4253
refl 4246
law 4319
subst 4317 4245 4256 4318 4320
subst 4250 4259 4257 4316 4321
subst 4258 4246 4257 4322 4320
subst 4244 4269 4257 4279 4287
subst 4244 4257 4246 4323 4324
subst 4244 4246 4247 4255 4325
subst 4242 127 193 1902 4326
mp 4228 4241 4327
mp 4226 1902 4328
intro 4329
gen 4330
mp 4223 4225 4331
intro 4332
dne 4333
mp 909 4220 4334
intro 4335
mp 330 1902 4336
intro 4337
gen 4338
mp 1223 1902 4339
intro 4340
dne 4341
intro 4342
intro 4343
gen 4344
gen 4345
gen 4346
mp 1229 4219 4347
intro 4348
spec 3600 1 3601
= 1413 112
imp 4351 89
all 4352
imp 4353 89
= 3722 1283
imp 4355 89
all 4356
imp 4357 89
+ 1288 267
= 17 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4358 4364
imp 4365 89
imp 4366 89
imp 1515 4367
imp 4368 89
imp 4369 89
imp 247 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
* 584 112
s 4379
+ 4380 1
= 4381 1283
imp 4382 89
all 4383
imp 4384 89
+ 1288 4379
= 17 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 4385 4391
imp 4392 89
imp 4393 89
imp 1515 4394
imp 4395 89
imp 4396 89
imp 247 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
* 591 127
s 4406
+ 4407 1
= 4408 1987
imp 4409 89
all 4410
imp 4411 89
+ 1992 4406
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
imp 4420 89
imp 1984 4421
imp 4422 89
imp 4423 89
imp 247 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
= 3624 1
imp 2012 4433
imp 4432 4434
= 634 2103
imp 4436 89
all 4437
imp 4438 89
+ 2108 127
= 17 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4439 4445
imp 4446 89
imp 4447 89
imp 2100 4448
imp 4449 89
imp 4450 89
imp 247 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 2128 104
imp 4459 4460
all 4461
imp 2291 1067
imp 4463 89
imp 4464 89
imp 247 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 2302 104
imp 4473 4474
all 4475
all 4476
spec 1083 584 1902
spec 4477 127 4478
spec 4462 326 4479
spec 4435 17 4480
imp 583 1823
all 4482
all 4483
* 371 5
s 4485
= 4408 4486
imp 4487 89
all 4488
imp 4489 89
* 1 4486
+ 4491 4406
= 17 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 4490 4497
imp 4498 89
imp 4499 89
imp 4484 4500
imp 4501 89
imp 4502 89
imp 247 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
+ 1496 591
= 169 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 1823
all 4517
all 4518
* 591 112
s 4520
+ 4521 1
+ 795 267
s 4523
* 4524 5
s 4525
= 4522 4526
imp 4527 89
all 4528
imp 4529 89
* 1 4526
+ 4531 4520
= 17 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4530 4537
imp 4538 89
imp 4539 89
imp 4519 4540
imp 4541 89
imp 4542 89
imp 247 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 1881 4551
+ 1807 584
= 169 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 2097
all 4558
all 4559
* 762 112
s 4561
+ 4562 1
+ 1234 127
s 4564
* 4565 5
s 4566
= 4563 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 4561
= 17 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
imp 4580 89
imp 4560 4581
imp 4582 89
imp 4583 89
imp 247 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 3971 4592
all 4593
= 3782 1987
imp 4595 89
all 4596
imp 4597 89
+ 1992 584
= 17 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 4598 4604
imp 4605 89
imp 4606 89
imp 3570 4607
imp 4608 89
imp 4609 89
imp 247 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 755 2226
all 4619
all 4620
imp 4621 849
imp 4622 89
imp 4623 89
imp 247 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
+ 2081 584
= 169 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 2226
all 4638
all 4639
+ 1496 127
s 4641
* 4642 5
s 4643
= 1125 4644
imp 4645 89
all 4646
imp 4647 89
* 1 4644
+ 4649 1123
= 17 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4648 4655
imp 4656 89
imp 4657 89
imp 4640 4658
imp 4659 89
imp 4660 89
imp 247 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4632 4669
all 4670
all 4671
imp 3778 4672
imp 755 2355
all 4674
all 4675
imp 4676 849
imp 4677 89
imp 4678 89
imp 247 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 1119 2355
all 4688
all 4689
imp 4690 1143
imp 4691 89
imp 4692 89
imp 247 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4687 4701
all 4702
all 4703
imp 3971 4704
all 4705
spec 1160 584 1902
spec 4706 267 4707
spec 4673 112 4708
mp 4618 4709 1902
spec 4594 5 4710
spec 4552 1 4711
mp 3562 4712 1902
subst 4511 547 127 1902 4713
mp 4405 4481 4714
mp 4378 4715 1902
= 326 326
= 1413 3624
imp 4718 89
spec 4719 1 1902
refl 326
law 4721
mp 4717 4720 4722
intro 4723
subst 1272 326 17 4716 4724
mp 4354 1902 4725
intro 4726
gen 4727
mp 3564 4350 4728
intro 4729
dne 4730
mp 330 1902 4731
intro 4732
gen 4733
mp 131 1902 4734
intro 4735
dne 4736
intro 4737
intro 4738
intro 4739
gen 4740
gen 4741
gen 4742
gen 4743
gen 4744
mp 1217 4349 4745
intro 4746
imp 865 1100
all 4748
all 4749
imp 4750 981
imp 4751 89
imp 4752 89
imp 247 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
+ 762 861
= 169 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 1100
all 4767
all 4768
+ 584 633
s 4770
* 4771 5
s 4772
= 1125 4773
imp 4774 89
all 4775
imp 4776 89
* 1 4773
+ 4778 1123
= 17 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4777 4784
imp 4785 89
imp 4786 89
imp 4769 4787
imp 4788 89
imp 4789 89
imp 247 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4761 4798
all 4799
imp 1156 4800
all 4801
imp 251 1012
all 4803
all 4804
imp 4805 953
imp 4806 89
imp 4807 89
imp 247 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
+ 591 0
= 169 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 1012
all 4822
all 4823
s 4245
+ 4825 1
+ 267 0
s 4827
* 4828 5
s 4829
= 4826 4830
imp 4831 89
all 4832
imp 4833 89
* 1 4830
+ 4835 4245
= 17 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4834 4841
imp 4842 89
imp 4843 89
imp 4824 4844
imp 4845 89
imp 4846 89
imp 247 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4816 4855
all 4856
ind 1156
+ 762 0
= 169 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 1100
all 4864
all 4865
+ 584 0
s 4867
* 4868 5
s 4869
= 737 4870
imp 4871 89
all 4872
imp 4873 89
* 1 4870
+ 4875 112
= 17 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
imp 4874 4881
imp 4882 89
imp 4883 89
imp 4866 4884
imp 4885 89
imp 4886 89
imp 247 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
= 1 69
= 70 17
= 1 5
imp 251 1100
all 4899
all 4900
imp 4901 953
imp 4902 89
imp 4903 89
imp 247 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 965
spec 967 112 1902
spec 4913 1 4914
mp 4816 4915 1902
refl 1
law 4917
subst 4898 1 51 4916 4918
spec 53 5 1902
subst 4897 51 1 4919 4920
refl 59
law 4922
subst 4896 59 5 4921 4923
imp 583 1100
all 4925
all 4926
= 3722 4486
imp 4928 89
all 4929
imp 4930 89
+ 4491 267
= 17 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4931 4937
imp 4938 89
imp 4939 89
imp 4927 4940
imp 4941 89
imp 4942 89
imp 247 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
+ 17 0
+ 112 0
= 1 4953
add0 17
law 4955
refl 4952
law 4957
subst 4954 4952 17 4956 4958
subst 4951 17 4952 4959 1902
subst 4895 5 59 4924 4960
intro 4961
gen 4962
mp 4857 4858 4963
= 5 4251
imp 4965 89
imp 1264 4966
imp 4967 89
imp 4968 89
all 4969
= 169 1281
imp 4971 89
all 4972
imp 4973 89
imp 4974 1250
all 4975
all 4976
s 635
* 4978 5
s 4979
= 737 4980
imp 4981 89
all 4982
imp 4983 89
* 1 4980
+ 4985 112
= 17 4986
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 4984 4991
imp 4992 89
imp 4993 89
imp 4977 4994
imp 4995 89
imp 4996 89
imp 247 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
* 1 584
= 5 5006
imp 5007 89
imp 1758 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5005 5013
imp 865 1512
all 5015
all 5016
imp 5017 981
imp 5018 89
imp 5019 89
imp 247 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
* 1 591
= 5 5029
imp 5030 89
imp 1881 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5028 5036
all 5037
spec 1053 127 1902
spec 5038 5 5039
spec 5014 1 5040
mp 4761 5041 1902
+ 795 1281
= 169 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 1250
all 5048
all 5049
* 584 127
s 5051
+ 5052 1
+ 591 635
s 5054
* 5055 5
s 5056
= 5053 5057
imp 5058 89
all 5059
imp 5060 89
* 1 5057
+ 5062 5051
= 17 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5061 5068
imp 5069 89
imp 5070 89
imp 5050 5071
imp 5072 89
imp 5073 89
imp 247 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
+ 1234 1985
= 169 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 1512
all 5088
all 5089
s 4762
* 5091 5
s 5092
= 737 5093
imp 5094 89
all 5095
imp 5096 89
* 1 5093
+ 5098 112
= 17 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5097 5104
imp 5105 89
imp 5106 89
imp 5090 5107
imp 5108 89
imp 5109 89
imp 247 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
* 326 267
* 3624 584
= 5120 1
* 112 4251
* 127 922
= 5123 1413
subst 2910 5 4251 1902 2993
refl 5122
law 5126
subst 5124 4251 5 5125 5127
* 1 869
= 1 5123
= 5123 1
* 1043 267
* 4263 1
* 5 1413
= 5133 5134
spec 86 1 1902
spec 85 112 5136
spec 5135 267 5137
= 5120 5006
spec 4282 1 4283
refl 5119
law 5141
subst 5139 326 1043 5140 5142
= 1 5120
* 3624 1
* 127 59
= 5145 5146
spec 4295 1 4296
spec 5147 267 5148
subst 5144 5119 5122 5149 5142
subst 5131 5119 5132 5143 5150
subst 5131 5132 5129 5138 5151
subst 5130 5122 5129 5152 5127
subst 5121 5132 5129 5138 5143
subst 5121 5129 5122 5153 5154
subst 5121 5122 148 5128 5155
imp 583 1512
all 5157
all 5158
* 4406 795
s 5160
+ 5161 1
= 5162 4486
imp 5163 89
all 5164
imp 5165 89
+ 4491 5160
= 17 5167
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 5166 5172
imp 5173 89
imp 5174 89
imp 5159 5175
imp 5176 89
imp 5177 89
imp 247 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
s 133
+ 127 168
+ 267 112
s 5189
= 5190 1
+ 17 127
+ 51 5192
+ 267 371
= 1 5194
= 5194 1
+ 51 17
+ 127 5197
+ 51 112
+ 267 5199
= 5200 1
+ 51 133
+ 51 5189
= 5203 304
+ 1 267
= 1329 5205
spec 15 127 1902
spec 5206 17 5207
refl 5202
law 5209
subst 5204 133 5192 5208 5210
+ 267 304
+ 51 1329
= 5212 5213
+ 584 8
+ 5 1488
= 5215 5216
all 5217
spec 34 127 1902
spec 5218 51 5219
spec 5214 17 5220
subst 5201 5202 5193 5211 5221
= 5194 1329
= 371 1
+ 17 51
+ 1 112
= 113 5226
spec 15 17 1902
spec 5227 51 5228
+ 112 51
= 1 5230
= 5230 1
s 4952
s 4953
= 5234 193
refl 5233
law 5236
subst 5235 4952 17 4956 5237
addS 17 0
law 5239
subst 5232 5233 168 5238 5240
refl 5225
law 5242
subst 5231 5225 168 5241 5243
subst 5224 5225 5197 5229 5244
refl 5188
law 5246
subst 5223 168 5197 5245 5247
subst 5196 5198 5193 5222 5248
subst 5195 5188 5193 5249 5247
+ 5192 51
+ 112 267
+ 5252 51
= 5253 1
+ 51 127
+ 17 5255
+ 112 304
+ 51 113
= 5257 5258
+ 127 8
+ 5 128
= 5260 5261
all 5262
spec 34 17 1902
spec 5263 51 5264
spec 5259 127 5265
+ 127 51
+ 17 5267
+ 267 51
+ 112 5269
= 5270 113
spec 5206 51 5207
refl 5268
law 5273
subst 5271 5267 5255 5272 5274
+ 5252 1
+ 112 1329
= 5276 5277
+ 127 5
+ 5279 1
= 5280 5260
all 5281
spec 23 17 1902
spec 5282 127 5283
spec 5278 51 5284
subst 5254 5268 5256 5275 5285
subst 5254 5256 5193 5266 5286
s 5192
= 1 5253
+ 5192 0
s 5290
+ 5252 0
s 5292
= 5293 193
add0 5192
law 5295
refl 5291
law 5297
subst 5294 5290 5192 5296 5298
addS 5192 0
law 5300
subst 5254 5291 5288 5299 5301
refl 5251
law 5303
subst 5289 5251 5288 5302 5304
= 5190 193
refl 5187
law 5307
subst 5306 133 5192 5208 5308
subst 5191 5288 5251 5305 5309
subst 5191 5251 5193 5287 5310
subst 5191 5193 5188 5250 5311
+ 795 591
= 169 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 1250
all 5318
all 5319
+ 591 267
s 5321
* 5322 5
s 5323
= 4381 5324
imp 5325 89
all 5326
imp 5327 89
* 1 5324
+ 5329 4379
= 17 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5328 5335
imp 5336 89
imp 5337 89
imp 5320 5338
imp 5339 89
imp 5340 89
imp 247 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
+ 1234 762
= 169 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 1512
all 5355
all 5356
s 1115
* 5358 5
s 5359
= 737 5360
imp 5361 89
all 5362
imp 5363 89
* 1 5360
+ 5365 112
= 17 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5364 5371
imp 5372 89
imp 5373 89
imp 5357 5374
imp 5375 89
imp 5376 89
imp 247 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
s 5350
= 169 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 1512
all 5391
all 5392
* 112 795
s 5394
+ 5395 1
s 5358
* 5397 5
s 5398
= 5396 5399
imp 5400 89
all 5401
imp 5402 89
* 1 5399
+ 5404 5394
= 17 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 5403 5410
imp 5411 89
imp 5412 89
imp 5393 5413
imp 5414 89
imp 5415 89
imp 247 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5385 5424
imp 865 1823
all 5426
all 5427
= 3932 874
imp 5429 89
all 5430
imp 5431 89
+ 879 3930
= 17 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 5432 5438
imp 5439 89
imp 5440 89
imp 5428 5441
imp 5442 89
imp 5443 89
imp 247 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 3597 5452
all 5453
spec 902 267 1902
spec 5454 133 5455
spec 5425 326 5456
= 4522 5360
imp 5458 89
all 5459
imp 5460 89
+ 5365 4520
= 17 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5461 5467
imp 5468 89
imp 5469 89
imp 5357 5470
imp 5471 89
imp 5472 89
imp 247 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 1758 5481
spec 5482 1 1902
mp 1264 5483 1902
mp 5349 5457 5484
subst 5186 5187 5188 5312 5485
subst 5118 5119 148 5156 5486
intro 5487
mp 4965 1902 1902
intro 5489
intro 5490
mp 4967 1902 5491
intro 5492
dne 5493
mp 4965 5488 5494
intro 5495
mp 1264 1902 1902
intro 5497
intro 5498
mp 4967 1902 5499
intro 5500
dne 5501
mp 1264 5496 5502
intro 5503
mp 4968 5504 1902
mp 5082 1902 5505
intro 5506
gen 5507
mp 4970 5042 5508
intro 5509
dne 5510
intro 5511
gen 5512
intro 5513
gen 5514
mp 4802 4964 5515
intro 5516
gen 5517
gen 5518
gen 5519
mp 1161 4747 5520
intro 5521
imp 4974 1012
all 5523
all 5524
= 634 4980
imp 5526 89
all 5527
imp 5528 89
+ 4985 127
= 17 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5529 5535
imp 5536 89
imp 5537 89
imp 5525 5538
imp 5539 89
imp 5540 89
imp 247 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5525 4994
imp 5550 89
imp 5551 89
imp 247 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 104
imp 5549 5561
all 5562
all 5563
imp 1082 5564
all 5565
imp 251 845
all 5567
all 5568
= 634 234
imp 5570 89
all 5571
imp 5572 89
+ 239 127
= 17 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5573 5579
imp 5580 89
imp 5581 89
imp 5569 5582
imp 5583 89
imp 5584 89
imp 247 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5569 953
imp 5594 89
imp 5595 89
imp 247 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 104
imp 5593 5605
all 5606
all 5607
ind 1082
imp 4816 965
spec 967 17 1902
spec 5610 1 5611
mp 5604 5612 1902
subst 4898 1 51 5613 4918
spec 5610 5 5611
mp 5593 5615 1902
subst 1739 51 1 5614 5616
intro 5617
intro 5618
gen 5619
gen 5620
mp 5608 5609 5621
= 17 2129
imp 5623 89
imp 1680 5624
imp 5625 89
imp 5626 89
all 5627
imp 3684 1100
all 5629
all 5630
= 737 3692
imp 5632 89
all 5633
imp 5634 89
+ 3697 112
= 17 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5635 5641
imp 5642 89
imp 5643 89
imp 5631 5644
imp 5645 89
imp 5646 89
imp 247 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 1308 4966
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5655 5660
imp 865 1250
all 5662
all 5663
imp 5664 981
imp 5665 89
imp 5666 89
imp 247 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 1571 5008
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5675 5680
all 5681
spec 1053 112 1902
spec 5682 17 5683
spec 5661 5 5684
mp 5549 5685 1902
= 17 4251
imp 5687 89
imp 1308 5688
imp 5689 89
imp 5690 89
all 5691
= 634 3692
imp 5693 89
all 5694
imp 5695 89
+ 3697 127
= 17 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5696 5702
imp 5703 89
imp 5704 89
imp 5631 5705
imp 5706 89
imp 5707 89
imp 247 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 3730 1250
all 5717
all 5718
= 737 3739
imp 5720 89
all 5721
imp 5722 89
+ 3744 112
= 17 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5723 5729
imp 5730 89
imp 5731 89
imp 5719 5732
imp 5733 89
imp 5734 89
imp 247 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 3581 5008
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5743 5748
spec 5038 112 5039
spec 5749 5 5750
mp 5716 5751 1902
* 17 584
= 5753 1
mp 5687 1902 1902
intro 5755
intro 5756
mp 5689 1902 5757
intro 5758
dne 5759
refl 17
law 5761
subst 1908 17 4251 5760 5762
= 5753 5006
imp 1280 3401
imp 5765 89
imp 5766 89
imp 247 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
= 3722 1987
imp 5776 89
all 5777
imp 5778 89
+ 1992 267
= 17 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5779 5785
imp 5786 89
imp 5787 89
imp 3570 5788
imp 5789 89
imp 5790 89
imp 247 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 3581 1739
imp 5799 5800
imp 3767 4448
imp 5802 89
imp 5803 89
imp 247 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 3778 104
imp 5812 5813
all 5814
spec 5815 5 1902
spec 5801 1 5816
= 112 268
imp 5818 89
imp 5775 5819
mp 5775 1902 1902
intro 5821
intro 5822
mp 5820 1902 5823
intro 5824
dne 5825
mp 5775 5817 5826
mp 1308 1902 1902
intro 5828
intro 5829
mp 5689 1902 5830
intro 5831
dne 5832
mp 1308 5827 5833
refl 268
law 5835
subst 5764 5 1 5834 5836
subst 5754 4251 17 5763 5837
mp 5818 1902 1902
intro 5839
intro 5840
mp 5820 1902 5841
intro 5842
dne 5843
subst 2589 268 17 5838 5844
mp 1952 1902 5845
intro 5846
gen 5847
mp 5692 5752 5848
intro 5849
dne 5850
mp 37 1902 5851
intro 5852
gen 5853
mp 5628 5686 5854
intro 5855
dne 5856
intro 5857
intro 5858
gen 5859
gen 5860
intro 5861
gen 5862
mp 5566 5622 5863
gen 5864
mp 1084 5522 5865
intro 5866
imp 5628 89
= 112 4251
imp 5869 89
imp 1308 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
* 635 17
s 5876
= 7 5877
imp 5878 89
all 5879
imp 5880 89
* 1 5877
+ 5882 5
= 112 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5881 5888
imp 5889 89
imp 5890 89
all 5891
= 267 259
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 257 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
all 5902
spec 408 5 1902
spec 5903 1 5904
spec 406 112 5905
= 127 5006
imp 5907 89
imp 3581 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
spec 5911 1 1902
= 127 240
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 238 5919
imp 5920 89
= 584 259
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 257 5926
imp 5927 89
= 584 1092
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 1091 5933
imp 5934 89
imp 5928 5935
imp 1165 5936
all 5937
all 5938
= 169 1170
imp 5940 89
all 5941
imp 5942 89
+ 1175 17
= 127 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5943 5949
imp 5950 89
imp 5951 89
imp 5939 5952
imp 5953 89
imp 5954 89
imp 5921 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
spec 1306 17 1902
* 51 17
s 5962
= 232 5963
imp 5964 89
all 5965
imp 5966 89
* 1 5963
+ 5968 51
= 112 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5967 5974
imp 5975 89
* 271 127
s 5977
= 999 5978
imp 5979 89
all 5980
imp 5981 89
* 1 5978
+ 5983 997
= 267 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 5982 5989
imp 5990 89
imp 819 5991
imp 996 5992
all 5993
all 5994
imp 5995 5891
imp 5996 89
imp 5997 89
imp 5976 5998
imp 5999 89
spec 5958 5 1902
mp 5976 1902 1902
= 737 1985
imp 6003 89
all 6004
imp 6005 89
= 7 456
imp 6007 89
all 6008
imp 6009 89
* 1 456
+ 6011 5
= 584 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6010 6017
imp 6018 89
s 371
* 6020 267
s 6021
= 1087 6022
imp 6023 89
all 6024
imp 6025 89
* 1 6022
+ 6027 1085
= 584 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6026 6033
imp 6034 89
imp 6019 6035
imp 6006 6036
* 271 584
s 6038
= 1237 6039
imp 6040 89
all 6041
imp 6042 89
* 1 6039
+ 6044 1235
= 591 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 6043 6050
imp 6051 89
imp 600 6052
imp 3730 6053
all 6054
spec 6055 5 1902
spec 6037 1 6056
= 1801 1281
imp 6058 89
all 6059
imp 6060 89
= 737 762
imp 6062 89
all 6063
imp 6064 89
= 2070 5
imp 6066 89
all 6067
imp 6068 89
= 737 5
imp 6070 89
all 6071
imp 6072 89
imp 6069 6073
imp 6065 6074
= 634 17
imp 6076 89
all 6077
imp 6078 89
= 634 5
imp 6080 89
all 6081
imp 6082 89
imp 108 6083
imp 6079 6084
all 6085
spec 125 6 1902
spec 6086 584 6087
spec 6075 861 6088
mp 996 6089 1902
spec 102 584 1902
mp 6061 6090 6091
mp 4974 6057 6092
mp 819 6093 1902
intro 6094
intro 6095
gen 6096
gen 6097
mp 5995 1902 6098
mp 5890 6099 1902
intro 6100
mp 5997 6002 6101
intro 6102
mp 6000 6001 6103
intro 6104
mp 5960 5961 6105
intro 6106
mp 1308 1902 6107
* 4978 17
s 6109
= 924 6110
imp 6111 89
all 6112
imp 6113 89
* 1 6110
+ 6115 922
= 112 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6114 6121
imp 6122 89
= 634 6110
imp 6124 89
all 6125
imp 6126 89
+ 6115 127
= 112 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6127 6133
imp 6134 89
* 3690 112
s 6136
= 3722 6137
imp 6138 89
all 6139
imp 6140 89
* 1 6137
+ 6142 267
= 127 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6141 6148
imp 6149 89
= 7 6137
imp 6151 89
all 6152
imp 6153 89
+ 6142 5
= 127 6155
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 6154 6160
imp 6161 89
imp 6162 2589
imp 6150 6163
* 3737 127
s 6165
= 169 6166
imp 6167 89
all 6168
imp 6169 89
* 1 6166
+ 6171 17
= 267 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6170 6177
imp 6178 89
= 7 6166
imp 6180 89
all 6181
imp 6182 89
+ 6171 5
= 267 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6183 6189
imp 6190 89
imp 6191 104
imp 6179 6192
all 6193
= 169 456
imp 6195 89
all 6196
imp 6197 89
+ 6011 17
= 584 6199
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 6198 6204
imp 6205 89
imp 6019 104
imp 6206 6207
all 6208
all 6209
= 591 534
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 532 6215
imp 6216 89
= 591 689
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 688 6222
imp 6223 89
imp 6224 104
imp 6217 6225
all 6226
all 6227
all 6228
spec 702 17 1902
spec 6229 5 6230
spec 6210 633 6231
spec 6194 112 6232
spec 6164 4251 6233
mp 6135 6234 1902
= 3722 635
imp 6236 89
all 6237
imp 6238 89
= 3782 861
imp 6240 89
all 6241
imp 6242 89
* 861 112
s 6244
= 7 6245
imp 6246 89
all 6247
imp 6248 89
* 1 6245
+ 6250 5
= 127 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6249 6256
imp 6257 89
= 832 6137
imp 6259 89
all 6260
imp 6261 89
+ 6142 830
= 127 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6262 6268
imp 6269 89
imp 6258 6270
imp 6243 6271
imp 4974 5992
all 6273
spec 6274 127 1902
spec 6272 1 6275
spec 92 633 1902
mp 6239 6276 6277
mp 5890 6278 1902
mp 6123 6235 6279
mp 5869 6108 6280
intro 6281
mp 5872 5914 6282
intro 6283
mp 5913 1902 6284
intro 6285
gen 6286
mp 5892 5906 6287
intro 6288
dne 6289
intro 6290
mp 980 1902 1902
intro 6292
intro 6293
mp 982 1902 6294
intro 6295
dne 6296
mp 980 6291 6297
intro 6298
mp 868 1902 1902
intro 6300
intro 6301
mp 982 1902 6302
intro 6303
dne 6304
mp 868 6299 6305
intro 6306
mp 983 1902 1902
intro 6308
intro 6309
mp 985 1902 6310
intro 6311
dne 6312
mp 983 6307 6313
intro 6314
mp 247 1902 1902
intro 6316
intro 6317
mp 985 1902 6318
intro 6319
dne 6320
mp 247 6315 6321
intro 6322
mp 986 6323 1902
mp 5875 1902 6324
intro 6325
gen 6326
mp 988 1902 6327
intro 6328
dne 6329
mp 5868 1902 6330
intro 6331
gen 6332
mp 991 1902 6333
intro 6334
dne 6335
intro 6336
gen 6337
gen 6338
gen 6339
mp 1054 5867 6340
intro 6341
= 5 51
= 17 51
= 634 5963
imp 6345 89
all 6346
imp 6347 89
+ 5968 127
= 112 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 6348 6354
imp 6355 89
= 7 5963
imp 6357 89
all 6358
imp 6359 89
+ 5968 5
= 112 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6360 6366
imp 6367 89
= 112 1
imp 6368 6369
imp 6356 6370
* 51 112
s 6372
= 169 6373
imp 6374 89
all 6375
imp 6376 89
* 1 6373
+ 6378 17
= 127 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 6377 6384
imp 6385 89
= 7 6373
imp 6387 89
all 6388
imp 6389 89
+ 6378 5
= 127 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6390 6396
imp 6397 89
imp 6398 104
imp 6386 6399
all 6400
= 584 534
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
imp 532 6406
imp 6407 89
= 584 689
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 688 6413
imp 6414 89
imp 6415 104
imp 6408 6416
all 6417
all 6418
all 6419
spec 702 5 1902
spec 6420 1 6421
spec 700 0 6422
spec 6401 17 6423
spec 6371 51 6424
mp 952 6425 1902
mp 247 6426 1902
intro 6427
mp 952 1902 1902
intro 6429
intro 6430
mp 954 1902 6431
intro 6432
dne 6433
mp 952 6428 6434
intro 6435
mp 940 1902 1902
intro 6437
intro 6438
mp 954 1902 6439
intro 6440
dne 6441
mp 940 6436 6442
intro 6443
mp 955 1902 1902
intro 6445
intro 6446
mp 957 1902 6447
intro 6448
dne 6449
mp 955 6444 6450
intro 6451
mp 957 1902 6318
intro 6453
dne 6454
mp 247 6452 6455
intro 6456
mp 958 6457 1902
mp 6344 1902 6458
intro 6459
gen 6460
mp 960 1902 6461
intro 6462
dne 6463
mp 6343 1902 6464
intro 6465
gen 6466
mp 963 1902 6467
intro 6468
dne 6469
intro 6470
gen 6471
gen 6472
mp 968 6342 6473
intro 6474
= 1268 112
imp 6476 89
all 6477
imp 6478 89
= 5146 17
spec 6477 59 1902
* 267 69
= 6482 1
* 4303 5
= 6484 1
= 6484 64
refl 5145
law 6487
subst 6486 3624 112 1902 6488
subst 6485 326 17 1902 6489
= 1 6484
* 4303 1
* 267 70
= 6492 6493
* 584 5
* 6495 1
* 584 59
= 6496 6497
all 6498
spec 86 127 1902
spec 6499 5 6500
spec 6494 1 6501
subst 6491 5145 5146 6502 6488
subst 6483 5145 17 6490 6503
mp 6480 6481 6504
intro 6505
mp 6479 1902 6506
intro 6507
gen 6508
mp 329 1902 6509
intro 6510
dne 6511
mp 4047 1902 6512
intro 6513
gen 6514
mp 329 1902 6515
intro 6516
dne 6517
intro 6518
intro 6519
gen 6520
gen 6521
gen 6522
mp 921 6475 6523
intro 6524
imp 992 89
all 6526
imp 6527 89
imp 906 6528
all 6529
imp 964 89
all 6531
imp 6532 89
ind 906
spec 6531 51 1902
spec 302 1 1902
mp 302 6535 6536
intro 6537
mp 6533 6534 6538
imp 5560 89
all 6540
imp 6541 89
spec 6540 1364 1902
* 112 584
s 6544
+ 6545 1
= 6546 4980
imp 6547 89
all 6548
imp 6549 89
+ 4985 6544
= 17 6551
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 6550 6556
imp 6557 89
imp 6558 89
imp 5525 6559
imp 6560 89
imp 6561 89
imp 247 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 1042 6570
* 112 591
s 6572
+ 6573 1
= 6574 874
imp 6575 89
all 6576
imp 6577 89
+ 879 6572
= 17 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6578 6584
imp 6585 89
imp 6586 89
imp 4750 6587
imp 6588 89
imp 6589 89
imp 247 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 1114 6598
all 6599
spec 902 17 1902
spec 6600 5 6601
spec 6571 1 6602
mp 860 6603 1902
mp 899 6543 6604
intro 6605
mp 6542 1902 6606
intro 6607
gen 6608
mp 905 1902 6609
intro 6610
dne 6611
intro 6612
gen 6613
mp 6530 6539 6614
gen 6615
mp 908 6525 6616
intro 6617
* 127 584
s 6619
+ 6620 1
= 6621 4980
imp 6622 89
all 6623
imp 6624 89
+ 4985 6619
= 17 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6625 6631
imp 6632 89
imp 6633 89
imp 5525 6634
imp 6635 89
imp 6636 89
imp 247 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
* 267 591
s 6646
+ 6647 1
= 6648 3692
imp 6649 89
all 6650
imp 6651 89
+ 3697 6646
= 17 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6652 6658
imp 6659 89
imp 6660 89
imp 5631 6661
imp 6662 89
imp 6663 89
imp 247 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
= 7 453
imp 6673 89
all 6674
imp 6675 89
* 1 453
+ 6677 5
= 584 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6676 6683
imp 6684 89
imp 6685 266
imp 3684 6686
all 6687
all 6688
imp 6689 89
imp 6660 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 600 266
imp 3730 6698
all 6699
all 6700
imp 6701 89
imp 5731 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
= 795 764
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 761 6715
imp 6716 89
imp 6717 266
imp 755 6718
all 6719
all 6720
imp 6721 89
imp 751 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
all 6730
all 6731
spec 787 5 1902
spec 6732 1 6733
spec 785 371 6734
spec 6710 4247 6735
* 584 762
s 6737
+ 6738 1
= 6739 3739
imp 6740 89
all 6741
imp 6742 89
+ 3744 6737
= 17 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 6743 6749
imp 6750 89
imp 6751 89
imp 5719 6752
imp 6753 89
imp 6754 89
imp 247 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 3790 1512
all 6764
all 6765
* 591 795
s 6767
+ 6768 1
= 6769 3796
imp 6770 89
all 6771
imp 6772 89
+ 3801 6767
= 17 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6773 6779
imp 6780 89
imp 6781 89
imp 6766 6782
imp 6783 89
imp 6784 89
imp 247 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
= 112 240
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 238 6798
imp 6799 89
= 267 1242
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 1241 6805
imp 6806 89
imp 5899 6807
imp 3730 6808
all 6809
all 6810
= 112 6744
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6743 6816
imp 6817 89
imp 6818 89
imp 6811 6819
imp 6820 89
imp 6821 89
imp 6800 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
spec 6791 5 1902
spec 6825 1 1902
= 232 6373
imp 6830 89
all 6831
imp 6832 89
+ 6378 51
= 127 6834
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 6833 6839
imp 6840 89
= 304 861
imp 6842 89
all 6843
imp 6844 89
= 304 1281
imp 6846 89
all 6847
imp 6848 89
* 51 127
s 6850
= 7 6851
imp 6852 89
all 6853
imp 6854 89
* 1 6851
+ 6856 5
= 267 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6855 6862
imp 6863 89
imp 6864 6368
imp 6849 6865
spec 6688 0 1902
spec 6866 51 6867
spec 308 267 1902
mp 6845 6868 6869
mp 6841 6870 1902
mp 247 1902 6871
= 5 591
imp 6873 89
* 271 267
s 6875
= 1087 6876
imp 6877 89
all 6878
imp 6879 89
* 1 6876
+ 6881 1085
= 584 6882
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 6880 6887
imp 6888 89
+ 271 1
= 6890 1985
imp 6891 89
all 6892
imp 6893 89
+ 6020 1
= 6895 2101
imp 6896 89
all 6897
imp 6898 89
* 6020 584
s 6900
= 7 6901
imp 6902 89
all 6903
imp 6904 89
* 1 6901
+ 6906 5
= 591 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6905 6912
imp 6913 89
* 6020 127
s 6915
= 7 6916
imp 6917 89
all 6918
imp 6919 89
* 1 6916
+ 6921 5
= 267 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6920 6927
imp 6928 89
imp 6914 6929
imp 6899 6930
* 1 762
imp 771 6685
imp 3790 6933
all 6934
spec 6935 6 1902
spec 6931 6932 6936
= 6895 6
imp 6938 89
all 6939
imp 6940 89
imp 6073 6941
spec 175 6 1902
spec 6942 591 6943
mp 1165 6944 1902
mp 6894 6937 6945
= 737 795
imp 6947 89
all 6948
imp 6949 89
* 371 584
s 6951
= 7 6952
imp 6953 89
all 6954
imp 6955 89
* 1 6952
+ 6957 5
= 591 6958
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 6956 6963
imp 6964 89
= 1237 6901
imp 6966 89
all 6967
imp 6968 89
+ 6906 1235
= 591 6970
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 6969 6975
imp 6976 89
imp 6965 6977
imp 6950 6978
* 271 591
s 6980
= 1499 6981
imp 6982 89
all 6983
imp 6984 89
* 1 6981
+ 6986 1497
= 762 6987
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 6985 6992
imp 6993 89
imp 771 6994
imp 1981 6995
all 6996
spec 6997 5 1902
spec 6979 1 6998
mp 1165 6999 1902
all 6935
imp 3849 805
all 7002
all 7003
= 737 2101
imp 7005 89
all 7006
imp 7007 89
imp 696 6965
imp 7008 7009
imp 7004 7010
s 1807
= 169 7012
imp 7013 89
all 7014
imp 7015 89
* 168 795
s 7017
= 7 7018
imp 7019 89
all 7020
imp 7021 89
* 1 7018
+ 7023 5
= 1234 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7022 7029
imp 7030 89
imp 7031 771
imp 7016 7032
all 7033
all 7034
imp 6685 771
imp 3790 7036
imp 7035 7037
all 7038
* 168 1234
s 7040
= 7 7041
imp 7042 89
all 7043
imp 7044 89
* 1 7041
+ 7046 5
= 1496 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7045 7052
imp 7053 89
imp 7054 804
imp 583 7055
all 7056
all 7057
imp 600 804
imp 812 7059
imp 7058 7060
all 7061
all 7062
* 168 1496
s 7064
= 7 7065
imp 7066 89
all 7067
imp 7068 89
* 1 7065
+ 7070 5
= 1807 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7069 7076
imp 7077 89
= 1234 593
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 590 7083
imp 7084 89
imp 7078 7085
imp 583 7086
all 7087
all 7088
= 762 715
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 713 7094
imp 7095 89
imp 7096 7031
imp 812 7097
imp 7089 7098
all 7099
all 7100
all 7101
* 168 1807
s 7103
= 7 7104
imp 7105 89
all 7106
imp 7107 89
* 1 7104
+ 7109 5
= 2081 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 7108 7115
imp 7116 89
imp 7117 600
imp 583 7118
all 7119
all 7120
imp 819 7054
imp 812 7122
imp 7121 7123
all 7124
all 7125
all 7126
all 7127
= 2210 797
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 794 7133
imp 7134 89
imp 7135 600
imp 583 7136
all 7137
all 7138
= 1807 593
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 590 7144
imp 7145 89
imp 819 7146
imp 812 7147
imp 7139 7148
all 7149
all 7150
all 7151
all 7152
all 7153
spec 828 267 1902
spec 7154 127 7155
spec 7128 112 7156
spec 7102 17 7157
spec 7063 1281 7158
spec 7039 5 7159
spec 7011 1 7160
mp 7001 7161 1902
mp 3684 7162 1902
mp 266 7163 1902
mp 6685 7000 7164
mp 6889 6946 7165
intro 7166
= 25 762
imp 7168 89
all 7169
imp 7170 89
imp 1739 89
imp 7172 6073
imp 121 7173
spec 210 5 1902
spec 7174 591 7175
= 737 6
imp 7177 89
all 7178
imp 7179 89
imp 7180 121
spec 340 5 1902
spec 7181 591 7182
mp 3684 7183 1902
mp 7171 7176 7184
mp 6874 7185 1902
mp 1165 7167 7186
mp 1099 1902 7187
intro 7188
* 17 1234
s 7190
+ 7191 1
s 6
* 7193 127
s 7194
= 7192 7195
imp 7196 89
all 7197
imp 7198 89
* 1 7195
+ 7200 7190
= 267 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 7199 7206
imp 7207 89
subst 2910 5 591 1902 2993
* 3853 127
s 7210
= 1237 7211
imp 7212 89
all 7213
imp 7214 89
* 1 7211
+ 7216 1235
= 267 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7215 7222
imp 7223 89
* 1985 112
s 7225
= 7 7226
imp 7227 89
all 7228
imp 7229 89
* 1 7226
+ 7231 5
= 127 7232
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 7230 7237
imp 7238 89
= 3840 7226
imp 7240 89
all 7241
imp 7242 89
+ 7231 591
= 127 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7243 7249
imp 7250 89
+ 1985 1
* 2101 127
s 7253
= 7252 7254
imp 7255 89
all 7256
imp 7257 89
* 1 7254
+ 7259 762
= 267 7260
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 7258 7265
imp 7266 89
= 7 7254
imp 7268 89
all 7269
imp 7270 89
+ 7259 5
= 267 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7271 7277
imp 7278 89
= 591 1
imp 7279 7280
imp 7267 7281
* 2230 267
s 7283
= 169 7284
imp 7285 89
all 7286
imp 7287 89
* 1 7284
+ 7289 17
= 584 7290
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 7288 7295
imp 7296 89
= 7 7284
imp 7298 89
all 7299
imp 7300 89
+ 7289 5
= 584 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7301 7307
imp 7308 89
imp 7309 104
imp 7297 7310
all 7311
= 169 6952
imp 7313 89
all 7314
imp 7315 89
+ 6957 17
= 591 7317
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 7316 7322
imp 7323 89
imp 6965 104
imp 7324 7325
all 7326
all 7327
= 762 534
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 532 7333
imp 7334 89
= 762 689
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 688 7340
imp 7341 89
imp 7342 104
imp 7335 7343
all 7344
all 7345
all 7346
spec 702 112 1902
spec 7347 17 7348
spec 7328 591 7349
spec 7312 584 7350
spec 7282 1 7351
* 1985 267
s 7353
= 3840 7354
imp 7355 89
all 7356
imp 7357 89
* 1 7354
+ 7359 591
= 584 7360
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 7358 7365
imp 7366 89
= 7252 1985
imp 7368 89
all 7369
imp 7370 89
+ 2101 1
= 7372 2101
imp 7373 89
all 7374
imp 7375 89
* 2101 584
s 7377
= 7 7378
imp 7379 89
all 7380
imp 7381 89
* 1 7378
+ 7383 5
= 591 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7382 7389
imp 7390 89
imp 7391 7279
imp 7376 7392
spec 6935 591 1902
spec 7393 584 7394
spec 92 1281 1902
mp 7371 7395 7396
mp 7367 7397 1902
mp 7251 7352 7398
= 169 497
imp 7400 89
all 7401
imp 7402 89
* 1 497
+ 7404 17
= 267 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7403 7410
imp 7411 89
subst 7412 5 591 1902 1902
mp 7239 7399 7413
subst 7224 584 1 7414 1902
subst 7208 591 5 7209 7415
mp 1099 1902 7416
intro 7417
mp 6874 7189 7418
intro 7419
dne 7420
intro 7421
intro 7422
gen 7423
gen 7424
mp 5631 1902 7425
mp 6660 7426 1902
intro 7427
mp 6663 6872 7428
intro 7429
mp 6666 6829 7430
intro 7431
mp 6827 6828 7432
intro 7433
intro 7434
mp 6689 1902 1902
intro 7436
intro 7437
mp 6691 1902 7438
intro 7439
dne 7440
mp 6689 7435 7441
intro 7442
mp 6660 1902 1902
intro 7444
intro 7445
mp 6691 1902 7446
intro 7447
dne 7448
mp 6660 7443 7449
intro 7450
mp 6692 7451 1902
mp 6793 1902 7452
intro 7453
gen 7454
mp 6694 1902 7455
intro 7456
dne 7457
mp 6763 1902 7458
intro 7459
gen 7460
mp 6697 6736 7461
intro 7462
dne 7463
intro 7464
mp 751 1902 1902
intro 7466
intro 7467
mp 850 1902 7468
intro 7469
dne 7470
mp 751 7465 7471
intro 7472
mp 848 1902 1902
intro 7474
intro 7475
mp 850 1902 7476
intro 7477
dne 7478
mp 848 7473 7479
intro 7480
mp 851 1902 1902
intro 7482
intro 7483
mp 853 1902 7484
intro 7485
dne 7486
mp 851 7481 7487
intro 7488
mp 853 1902 6318
intro 7490
dne 7491
mp 247 7489 7492
intro 7493
mp 854 7494 1902
mp 6672 1902 7495
intro 7496
gen 7497
mp 856 1902 7498
intro 7499
dne 7500
mp 6645 1902 7501
intro 7502
gen 7503
mp 859 1902 7504
intro 7505
dne 7506
intro 7507
gen 7508
gen 7509
gen 7510
mp 903 6618 7511
intro 7512
* 371 591
s 7514
= 7 7515
imp 7516 89
all 7517
imp 7518 89
* 1 7515
+ 7520 5
= 762 7521
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 7519 7526
imp 7527 89
imp 7528 89
all 7529
imp 804 89
all 7531
imp 7532 89
= 1234 259
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 257 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
all 7543
spec 408 584 1902
spec 7544 267 7545
spec 7533 5 7546
= 169 7515
imp 7548 89
all 7549
imp 7550 89
+ 7520 17
= 762 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7551 7557
imp 7558 89
* 633 762
s 7560
= 7 7561
imp 7562 89
all 7563
imp 7564 89
* 1 7561
+ 7566 5
= 795 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7565 7572
imp 7573 89
* 633 584
s 7575
= 169 7576
imp 7577 89
all 7578
imp 7579 89
* 1 7576
+ 7581 17
= 591 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7580 7587
imp 7588 89
= 7 7576
imp 7590 89
all 7591
imp 7592 89
+ 7581 5
= 591 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7593 7599
imp 7600 89
imp 7601 104
imp 7589 7602
* 635 591
s 7604
= 169 7605
imp 7606 89
all 7607
imp 7608 89
* 1 7605
+ 7610 17
= 762 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7609 7616
imp 7617 89
= 7 7605
imp 7619 89
all 7620
imp 7621 89
+ 7610 5
= 762 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7622 7628
imp 7629 89
imp 7630 104
imp 7618 7631
all 7632
* 371 762
s 7634
= 169 7635
imp 7636 89
all 7637
imp 7638 89
* 1 7635
+ 7640 17
= 795 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7639 7646
imp 7647 89
= 7 7635
imp 7649 89
all 7650
imp 7651 89
+ 7640 5
= 795 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7652 7658
imp 7659 89
imp 7660 104
imp 7648 7661
all 7662
all 7663
= 1234 534
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 532 7669
imp 7670 89
= 1234 689
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
imp 688 7676
imp 7677 89
imp 7678 104
imp 7671 7679
all 7680
all 7681
all 7682
spec 702 267 1902
spec 7683 127 7684
spec 7664 17 7685
spec 7633 1 7686
spec 7603 5 7687
= 737 127
imp 7689 89
all 7690
imp 7691 89
= 634 267
imp 7693 89
all 7694
imp 7695 89
imp 7574 7601
imp 7696 7697
imp 755 7032
all 7699
spec 7700 17 1902
spec 7698 1 7701
mp 7692 7702 1902
mp 7528 7703 1902
mp 6019 7688 7704
mp 6206 7705 1902
subst 7574 1 5 7706 1902
mp 7559 1902 7707
intro 7708
gen 7709
mp 7530 7547 7710
intro 7711
dne 7712
intro 7713
intro 7714
intro 7715
gen 7716
gen 7717
gen 7718
gen 7719
gen 7720
gen 7721
gen 7722
mp 829 7513 7723
intro 7724
imp 436 356
imp 317 7726
all 7727
+ 267 17
+ 7729 1
= 7730 5
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 7728 7735
imp 7736 89
imp 7737 89
imp 317 7738
imp 7739 89
imp 7740 89
all 7741
+ 584 112
+ 7743 1
= 7744 5
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 359 7749
imp 7750 89
imp 7751 89
imp 317 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
spec 369 113 1902
spec 7757 5 7758
imp 804 266
imp 996 7760
all 7761
all 7762
imp 7763 89
imp 1066 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 771 722
imp 755 7773
all 7774
all 7775
imp 7776 89
all 7777
imp 2588 356
imp 317 7779
all 7780
= 1488 5
imp 7782 89
all 7783
imp 7784 89
imp 804 722
imp 996 7786
all 7787
all 7788
imp 7789 89
all 7790
imp 7791 89
imp 7785 7792
imp 7781 7793
imp 317 7794
imp 7031 722
imp 583 7796
all 7797
all 7798
imp 7799 89
all 7800
imp 7801 89
imp 2692 7802
imp 359 7803
imp 317 7804
all 7805
= 1496 593
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 590 7811
imp 7812 89
imp 7813 722
imp 583 7814
all 7815
all 7816
imp 7817 89
all 7818
imp 7819 89
imp 6069 7820
imp 359 7821
imp 317 7822
all 7823
all 7824
spec 735 127 1902
spec 7825 112 7826
spec 7806 17 7827
spec 7795 1 7828
mp 317 7829 1902
mp 7728 7830 1902
= 1329 7729
imp 7832 89
all 7833
imp 7834 89
= 1488 7743
imp 7836 89
all 7837
imp 7838 89
imp 7748 7785
imp 7839 7840
imp 108 2692
imp 2656 7842
all 7843
spec 125 127 1902
spec 7844 5279 7845
spec 7841 1 7846
= 5279 5279
spec 7833 5 1902
refl 5279
law 7850
mp 7848 7849 7851
intro 7852
mp 7835 7847 7853
mp 7734 7854 1902
mp 2584 7831 7855
= 3722 1170
imp 7857 89
all 7858
imp 7859 89
+ 1175 267
= 17 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7860 7866
imp 7867 89
imp 7031 266
imp 1165 7869
all 7870
all 7871
imp 7872 89
imp 7868 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
* 635 112
s 7882
= 634 7883
imp 7884 89
all 7885
imp 7886 89
* 1 7883
+ 7888 127
= 5 7889
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 7887 7894
imp 7895 89
= 127 6678
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 6676 7901
imp 7902 89
= 112 6678
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 6676 7908
imp 7909 89
imp 7903 7910
imp 996 7911
all 7912
all 7913
imp 7914 89
imp 7896 7915
imp 7916 89
imp 7917 89
all 7918
imp 2588 488
imp 317 7920
all 7921
= 8 584
imp 7923 89
all 7924
imp 7925 89
imp 7926 569
imp 317 7927
all 7928
* 861 127
s 7930
= 169 7931
imp 7932 89
all 7933
imp 7934 89
* 1 7931
+ 7936 17
= 5 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7935 7942
imp 7943 89
= 267 593
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 590 7949
imp 7950 89
imp 7951 607
imp 1165 7952
all 7953
all 7954
imp 7955 89
imp 7944 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 352 7961
imp 7929 7962
imp 565 7963
imp 352 440
imp 317 7965
all 7966
= 5 6199
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 6198 7972
imp 7973 89
= 584 764
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 761 7979
imp 7980 89
= 112 764
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 761 7986
imp 7987 89
imp 7981 7988
imp 583 7989
all 7990
all 7991
imp 7992 89
imp 7974 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 436 7998
imp 7967 7999
imp 432 8000
all 8001
spec 623 1 1902
spec 622 5 8003
spec 8002 112 8004
spec 7964 17 8005
mp 313 8006 1902
mp 7922 8007 1902
= 7744 17
imp 8009 89
all 8010
imp 8011 89
= 113 7743
imp 8013 89
all 8014
imp 8015 89
+ 591 127
= 128 8017
imp 8018 89
all 8019
imp 8020 89
+ 8017 1
= 8022 5
imp 8023 89
all 8024
imp 8025 89
imp 8026 707
imp 8021 8027
imp 108 2584
imp 2866 8029
all 8030
spec 125 17 1902
spec 8031 7729 8032
spec 8028 5 8033
+ 17 267
= 8035 7729
spec 8014 267 1902
spec 5227 267 5228
mp 8036 8037 8038
intro 8039
mp 8016 8034 8040
mp 8012 8041 1902
mp 117 8008 8042
= 3782 1283
imp 8044 89
all 8045
imp 8046 89
+ 1288 584
= 17 8048
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 8047 8053
imp 8054 89
imp 7054 266
imp 1277 8056
all 8057
all 8058
imp 8059 89
imp 8055 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
spec 8066 1 1902
imp 804 7910
imp 996 8070
all 8071
all 8072
imp 8073 89
imp 7896 8074
imp 8075 89
spec 7876 17 1902
mp 7896 1902 1902
= 267 6958
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 6956 8083
imp 8084 89
= 127 6958
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 6956 8090
imp 8091 89
imp 8085 8092
imp 6065 8093
= 267 764
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 761 8099
imp 8100 89
imp 7981 8101
imp 1277 8102
all 8103
spec 8104 5 1902
spec 8094 1 8105
mp 996 8106 1902
* 371 795
s 8108
= 7 8109
imp 8110 89
all 8111
imp 8112 89
* 1 8109
+ 8114 5
= 1234 8115
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 8113 8120
imp 8121 89
imp 8122 8085
imp 6065 8123
imp 7054 7981
imp 1277 8125
all 8126
spec 8127 5 1902
spec 8124 1 8128
mp 996 8129 1902
mp 804 8130 1902
mp 7903 8107 8131
intro 8132
intro 8133
gen 8134
gen 8135
mp 8073 8078 8136
intro 8137
mp 8076 8077 8138
intro 8139
mp 7878 8069 8140
intro 8141
intro 8142
mp 7914 1902 1902
intro 8144
intro 8145
mp 7916 1902 8146
intro 8147
dne 8148
mp 7914 8143 8149
intro 8150
intro 8078
intro 8152
mp 7916 1902 8153
intro 8154
dne 8155
mp 7896 8151 8156
intro 8157
mp 7917 8158 1902
mp 8068 1902 8159
intro 8160
gen 8161
mp 7919 8043 8162
intro 8163
dne 8164
mp 7881 1902 8165
intro 8166
gen 8167
mp 7778 7856 8168
intro 8169
dne 8170
intro 8171
mp 7734 1902 1902
intro 8173
intro 8174
mp 7736 1902 8175
intro 8176
dne 8177
mp 7734 8172 8178
intro 8179
mp 7728 1902 1902
intro 8181
intro 8182
mp 7736 1902 8183
intro 8184
dne 8185
mp 7728 8180 8186
intro 8187
mp 7737 1902 1902
intro 8189
intro 8190
mp 7739 1902 8191
intro 8192
dne 8193
mp 7737 8188 8194
intro 8195
mp 317 1902 1902
intro 8197
intro 8198
mp 7739 1902 8199
intro 8200
dne 8201
mp 317 8196 8202
intro 8203
mp 7740 8204 1902
mp 7772 1902 8205
intro 8206
gen 8207
mp 7742 7759 8208
intro 8209
dne 8210
gen 8211
gen 8212
gen 8213
gen 8214
mp 788 7725 8215
intro 8216
= 169 127
imp 8218 89
all 8219
imp 8220 89
imp 771 7910
imp 8221 8222
all 8223
all 8224
imp 8225 89
all 8226
imp 8227 89
imp 352 8228
all 8229
= 25 17
imp 8231 89
all 8232
imp 8233 89
spec 8229 5 1902
spec 92 5 1902
mp 8234 8235 8236
intro 8237
= 169 633
imp 8239 89
all 8240
imp 8241 89
imp 8242 8222
all 8243
all 8244
imp 8245 89
all 8246
imp 8247 89
imp 495 8248
imp 8229 8249
all 8250
= 2 17
imp 8252 89
all 8253
imp 8254 89
imp 251 723
all 8256
all 8257
imp 8258 89
all 8259
imp 8260 89
imp 8255 8261
ind 8229
= 0 259
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 257 8268
imp 8269 89
imp 6685 8270
imp 251 8271
all 8272
all 8273
spec 8259 0 1902
= 169 17
imp 8276 89
all 8277
imp 8278 89
spec 181 5 1902
= 737 0
imp 8281 89
all 8282
imp 8283 89
imp 97 6073
imp 8284 8285
spec 6086 0 6087
spec 8286 5 8287
mp 251 8288 1902
spec 97 5 1902
mp 8255 8289 8290
mp 8279 8280 8291
intro 8292
dne 8293
intro 8294
intro 8295
gen 8296
gen 8297
mp 8274 8275 8298
intro 8299
intro 8300
mp 8262 8263 8301
mp 352 1902 1902
= 169 635
imp 8304 89
all 8305
imp 8306 89
imp 804 607
imp 8307 8308
all 8309
all 8310
imp 8311 89
all 8312
imp 8313 89
imp 6965 89
all 8315
imp 771 89
all 8317
imp 8318 89
= 795 259
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 257 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
all 8329
spec 408 267 1902
spec 8330 127 8331
spec 8319 5 8332
imp 7031 7988
imp 865 8334
all 8335
all 8336
imp 8337 89
all 8338
imp 8339 89
* 633 267
s 8341
= 169 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 17
= 5 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
imp 8101 7988
imp 755 8356
all 8357
all 8358
imp 8359 89
imp 8355 8360
imp 8361 89
imp 8362 89
all 8363
= 304 267
imp 8365 89
all 8366
imp 8367 89
imp 2588 2597
imp 317 8369
all 8370
* 635 584
s 8372
= 169 8373
imp 8374 89
all 8375
imp 8376 89
* 1 8373
+ 8378 17
= 5 8379
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 8377 8384
imp 8385 89
= 584 797
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 794 8391
imp 8392 89
= 112 797
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 794 8398
imp 8399 89
imp 8393 8400
imp 996 8401
all 8402
all 8403
imp 8404 89
imp 8386 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 2588 8410
imp 8371 8411
imp 8368 8412
= 304 584
imp 8414 89
all 8415
imp 8416 89
imp 352 2611
imp 317 8418
all 8419
= 5 7552
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 7551 8425
imp 8426 89
= 591 7024
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 7022 8432
imp 8433 89
= 112 7024
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 7022 8439
imp 8440 89
imp 8434 8441
imp 583 8442
all 8443
all 8444
imp 8445 89
imp 8427 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 7926 8451
imp 8420 8452
imp 8417 8453
all 8454
= 762 593
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 590 8460
imp 8461 89
imp 8462 607
imp 583 8463
all 8464
all 8465
imp 8466 89
imp 579 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 352 8472
imp 572 8473
imp 565 8474
all 8475
all 8476
spec 623 5 1902
spec 8477 112 8478
spec 8455 17 8479
spec 8413 1 8480
mp 432 8481 1902
= 8 591
imp 8483 89
all 8484
imp 8485 89
imp 8486 2597
imp 317 8487
spec 8488 1 1902
mp 317 8489 1902
= 128 584
imp 8491 89
all 8492
imp 8493 89
= 25 267
imp 8495 89
all 8496
imp 8497 89
imp 2584 108
imp 8498 8499
spec 125 1 1902
spec 124 112 8501
spec 8500 267 8502
mp 436 8503 1902
mp 8494 8504 1902
mp 7926 8490 8505
intro 8506
intro 8507
gen 8508
mp 443 8482 8509
= 1801 127
imp 8511 89
all 8512
imp 8513 89
imp 6069 108
imp 7171 8515
spec 124 584 8501
spec 8516 112 8517
* 633 591
s 8519
= 7 8520
imp 8521 89
all 8522
imp 8523 89
* 1 8520
+ 8525 5
= 762 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8524 8531
imp 8532 89
= 8 762
imp 8534 89
all 8535
imp 8536 89
imp 8533 8537
= 8 795
imp 8539 89
all 8540
imp 8541 89
imp 804 8542
all 8543
= 8 1234
imp 8545 89
all 8546
imp 8547 89
imp 7540 8548
all 8549
all 8550
spec 628 584 1902
spec 8551 267 8552
spec 8544 17 8553
spec 8538 1 8554
mp 6965 8555 1902
mp 8486 8518 8556
mp 8514 8557 1902
mp 436 8510 8558
imp 7054 8400
imp 4974 8560
all 8561
all 8562
imp 8563 89
all 8564
imp 8565 89
spec 8564 1 1902
= 5 267
imp 8568 89
= 737 591
imp 8570 89
all 8571
imp 8572 89
= 584 7653
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 7652 8578
imp 8579 89
= 127 7653
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 7652 8585
imp 8586 89
imp 8580 8587
imp 8573 8588
= 267 7024
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
imp 7022 8594
imp 8595 89
imp 8434 8596
imp 1165 8597
all 8598
spec 8599 5 1902
spec 8589 1 8600
mp 755 8601 1902
* 371 1234
s 8603
= 7 8604
imp 8605 89
all 8606
imp 8607 89
* 1 8604
+ 8609 5
= 1496 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 8608 8615
imp 8616 89
imp 8617 8580
imp 8573 8618
imp 7078 8434
imp 1165 8620
all 8621
spec 8622 5 1902
spec 8619 1 8623
mp 755 8624 1902
mp 7031 8625 1902
mp 8101 8602 8626
intro 8627
= 25 584
imp 8629 89
all 8630
imp 8631 89
spec 7174 267 7175
spec 7181 267 7182
mp 865 8634 1902
mp 8632 8633 8635
mp 8569 8636 1902
mp 755 8628 8637
mp 7988 1902 8638
intro 8639
* 6 762
s 8641
= 169 8642
imp 8643 89
all 8644
imp 8645 89
* 1 8642
+ 8647 17
= 127 8648
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 8646 8653
imp 8654 89
subst 2910 5 267 1902 2993
* 861 795
s 8657
= 7 8658
imp 8659 89
all 8660
imp 8661 89
* 1 8658
+ 8663 5
= 1234 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
imp 8662 8669
imp 8670 89
* 1281 762
s 8672
= 7 8673
imp 8674 89
all 8675
imp 8676 89
* 1 8673
+ 8678 5
= 127 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 8677 8684
imp 8685 89
= 634 8658
imp 8687 89
all 8688
imp 8689 89
+ 8663 127
= 1234 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8690 8696
imp 8697 89
* 1281 1234
s 8699
= 3722 8700
imp 8701 89
all 8702
imp 8703 89
* 1 8700
+ 8705 267
= 1496 8706
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
imp 8704 8711
imp 8712 89
= 7 8700
imp 8714 89
all 8715
imp 8716 89
+ 8705 5
= 1496 8718
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
imp 8717 8723
imp 8724 89
imp 8725 2589
imp 8713 8726
* 1985 1496
s 8728
= 169 8729
imp 8730 89
all 8731
imp 8732 89
* 1 8729
+ 8734 17
= 1807 8735
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 8733 8740
imp 8741 89
= 7 8729
imp 8743 89
all 8744
imp 8745 89
+ 8734 5
= 1807 8747
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 8746 8752
imp 8753 89
imp 8754 104
imp 8742 8755
all 8756
* 371 1807
s 8758
= 169 8759
imp 8760 89
all 8761
imp 8762 89
* 1 8759
+ 8764 17
= 2081 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8763 8770
imp 8771 89
= 7 8759
imp 8773 89
all 8774
imp 8775 89
+ 8764 5
= 2081 8777
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 8776 8782
imp 8783 89
imp 8784 104
imp 8772 8785
all 8786
all 8787
= 2210 534
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 532 8793
imp 8794 89
= 2210 689
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 688 8800
imp 8801 89
imp 8802 104
imp 8795 8803
all 8804
all 8805
all 8806
spec 702 795 1902
spec 8807 762 8808
spec 8788 267 8809
spec 8757 112 8810
spec 8727 1 8811
mp 8698 8812 1902
mp 8671 8813 1902
subst 8686 112 1 8814 1902
intro 8815
* 6 1234
s 8817
= 169 8818
imp 8819 89
all 8820
imp 8821 89
* 1 8818
+ 8823 17
= 1496 8824
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
imp 8822 8829
imp 8830 89
= 1 584
refl 267
law 8833
subst 8832 267 5 8656 8834
subst 8831 5 267 8835 1902
mp 8671 8816 8836
subst 8655 267 5 8656 8837
mp 7988 1902 8838
intro 8839
mp 8569 8640 8840
intro 8841
dne 8842
intro 8843
intro 8844
gen 8845
gen 8846
mp 8337 8567 8847
intro 8848
intro 8849
mp 8359 1902 1902
intro 8851
intro 8852
mp 8361 1902 8853
intro 8854
dne 8855
mp 8359 8850 8856
intro 8857
mp 8355 1902 1902
intro 8859
intro 8860
mp 8361 1902 8861
intro 8862
dne 8863
mp 8355 8858 8864
intro 8865
mp 8362 8866 1902
mp 8566 1902 8867
intro 8868
gen 8869
mp 8364 8559 8870
intro 8871
dne 8872
mp 8340 1902 8873
intro 8874
gen 8875
mp 8316 8333 8876
intro 8877
dne 8878
mp 8314 1902 8879
intro 8880
gen 8881
mp 8227 8303 8882
intro 8883
dne 8884
intro 8885
= 25 168
imp 8887 89
all 8888
imp 8889 89
imp 186 108
imp 8890 8891
spec 124 193 8501
spec 8892 17 8893
spec 102 1 1902
mp 102 8894 8895
mp 495 8896 1902
mp 352 8886 8897
intro 8898
intro 8899
gen 8900
mp 8251 8302 8901
mp 8230 8238 8902
intro 8903
intro 8904
intro 8905
gen 8906
gen 8907
gen 8908
gen 8909
mp 736 8217 8910
intro 8911
+ 542 5
= 8913 267
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
imp 688 8918
imp 8919 89
+ 542 17
= 8921 267
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
imp 532 8926
imp 8927 89
= 737 8342
imp 8929 89
all 8930
imp 8931 89
* 8342 1
+ 8933 112
= 8934 584
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8932 8939
imp 8940 89
= 7 8342
imp 8942 89
all 8943
imp 8944 89
+ 8933 5
= 8946 584
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 8945 8951
imp 8952 89
imp 8953 1739
imp 8941 8954
* 8373 1
+ 8956 17
= 8957 591
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 8377 8962
imp 8963 89
= 7 8373
imp 8965 89
all 8966
imp 8967 89
+ 8956 5
= 8969 591
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 8968 8974
imp 8975 89
imp 8976 104
imp 8964 8977
all 8978
= 659 762
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 658 8984
imp 8985 89
= 377 762
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 375 8991
imp 8992 89
imp 8993 104
imp 8986 8994
all 8995
all 8996
spec 678 127 1902
spec 8997 252 8998
spec 8979 5 8999
spec 8955 1 9000
+ 8347 5
= 584 9002
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
imp 8945 9007
imp 9008 89
imp 9009 8953
* 586 1
+ 9011 5
= 9012 591
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 590 9017
imp 9018 89
imp 600 9019
all 9020
= 762 259
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
imp 257 9026
imp 9027 89
= 391 762
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 257 9033
imp 9034 89
imp 9028 9035
all 9036
all 9037
spec 683 127 1902
spec 9038 112 9039
spec 9021 17 9040
spec 9010 5 9041
mp 541 9042 1902
mp 8928 9001 9043
spec 9010 1 9041
mp 696 9045 1902
mp 8920 9044 9046
intro 9047
intro 9048
gen 9049
gen 9050
gen 9051
gen 9052
gen 9053
mp 703 8912 9054
intro 9055
mp 257 1902 1902
intro 9057
intro 9058
mp 265 1902 9059
intro 9060
dne 9061
mp 257 1902 9062
mp 263 1902 1902
intro 9064
intro 9065
mp 265 1902 9066
intro 9067
dne 9068
spec 8923 1 1902
* 500 5
+ 9071 17
= 9072 1
= 1 267
refl 127
law 9075
subst 9074 127 259 1902 9076
= 9072 42
= 542 533
spec 66 253 1902
spec 9079 1 9080
refl 391
law 9082
subst 9078 390 258 9081 9083
subst 9073 259 127 9077 9084
mp 392 9070 9085
intro 9086
mp 8925 1902 9087
intro 9088
gen 9089
mp 262 9069 9090
intro 9091
dne 9092
mp 395 9063 9093
intro 9094
intro 9095
gen 9096
gen 9097
gen 9098
gen 9099
mp 684 9056 9100
intro 9101
imp 645 89
all 9103
+ 640 17
= 641 9105
+ 1 127
= 9107 5226
imp 9108 2067
= 5205 13
imp 9110 2194
all 9111
spec 46 112 1902
spec 9112 17 9113
spec 9109 640 9114
+ 5876 127
= 9116 1
= 584 1
* 635 1
+ 9119 112
+ 5876 112
= 9120 9121
imp 352 1739
imp 121 9123
spec 214 5 1902
spec 9124 1 9125
= 737 635
imp 9127 89
all 9128
imp 9129 89
= 634 861
imp 9131 89
all 9132
imp 9133 89
+ 1016 112
= 9135 584
+ 9119 127
= 9137 584
imp 9138 204
imp 9136 9139
imp 9134 9140
= 3722 1281
imp 9142 89
all 9143
imp 9144 89
+ 1169 127
= 9146 591
* 861 1
+ 9148 267
= 9149 591
imp 9150 204
imp 9147 9151
imp 9145 9152
all 9153
= 3782 1985
imp 9155 89
all 9156
imp 9157 89
+ 1282 267
= 9159 762
* 1281 1
+ 9161 17
= 9162 762
imp 9163 204
imp 9160 9164
imp 9158 9165
all 9166
all 9167
= 634 2101
imp 9169 89
all 9170
imp 9171 89
+ 1986 112
= 9173 795
* 1985 1
+ 9175 17
= 9176 795
imp 9177 204
imp 9174 9178
imp 9172 9179
all 9180
all 9181
all 9182
= 641 1234
= 644 1234
imp 9185 204
imp 9184 9186
imp 639 9187
all 9188
all 9189
all 9190
all 9191
spec 653 267 1902
spec 9192 127 9193
spec 9183 17 9194
spec 9168 112 9195
spec 9154 1 9196
spec 9141 5 9197
mp 9130 9198 1902
mp 645 9199 1902
mp 642 9200 1902
mp 108 9126 9201
= 3722 861
imp 9203 89
all 9204
imp 9205 89
= 9116 584
= 9120 584
imp 9208 352
imp 9207 9209
imp 9206 9210
= 3782 1281
imp 9212 89
all 9213
imp 9214 89
+ 1169 267
= 9216 591
+ 9148 127
= 9218 591
imp 9219 204
imp 9217 9220
imp 9215 9221
all 9222
= 3840 1985
imp 9224 89
all 9225
imp 9226 89
+ 1282 584
= 9228 762
imp 9229 9164
imp 9227 9230
all 9231
all 9232
spec 9183 112 9194
spec 9233 17 9234
spec 9223 5 9235
spec 9211 1 9236
mp 639 9237 1902
mp 642 9238 1902
mp 645 9239 1902
mp 204 9202 9240
subst 2910 5 1 9241 2993
subst 4898 1 5 9242 4918
refl 9105
law 9244
subst 9122 5 1 9243 9245
= 1 9135
refl 644
law 9248
subst 9247 644 267 1902 9249
subst 9118 644 9105 9246 9250
subst 9117 267 9105 9251 1902
mp 9106 9115 9252
mp 1952 1902 9253
intro 9254
gen 9255
mp 9104 1902 9256
intro 9257
dne 9258
mp 37 1902 9259
intro 9260
gen 9261
mp 662 1902 9262
intro 9263
dne 9264
intro 9265
mp 670 1902 1902
intro 9267
intro 9268
mp 672 1902 9269
intro 9270
dne 9271
mp 670 9266 9272
intro 9273
mp 375 1902 1902
intro 9275
intro 9276
mp 672 1902 9277
intro 9278
dne 9279
mp 375 9274 9280
intro 9281
mp 673 9282 1902
intro 9283
mp 663 1902 1902
intro 9285
intro 9286
mp 665 1902 9287
intro 9288
dne 9289
mp 663 9284 9290
intro 9291
mp 658 1902 1902
intro 9293
intro 9294
mp 665 1902 9295
intro 9296
dne 9297
mp 658 9292 9298
intro 9299
mp 666 9300 1902
intro 9301
intro 9302
gen 9303
gen 9304
gen 9305
gen 9306
mp 679 9102 9307
intro 9308
s 9116
+ 9310 1
= 9311 9116
imp 9312 89
all 9313
imp 9314 89
spec 181 641 1902
+ 9135 1
= 9317 9116
imp 9318 89
all 9319
imp 9320 89
= 9311 9135
imp 9322 89
all 9323
imp 9324 89
+ 6244 267
s 9326
+ 9327 1
* 861 17
+ 9329 127
= 9328 9330
imp 9331 89
all 9332
imp 9333 89
+ 9330 1
= 9335 5
imp 9336 89
all 9337
imp 9338 89
= 9328 5
imp 9340 89
all 9341
imp 9342 89
imp 9339 9343
imp 9334 9344
* 1281 127
+ 9346 584
s 9347
+ 9348 1
= 9349 17
imp 9350 89
all 9351
imp 9352 89
= 9349 5
imp 9354 89
all 9355
imp 9356 89
imp 108 9357
imp 9353 9358
all 9359
s 641
spec 125 9361 1902
spec 9360 644 9362
spec 9345 641 9363
+ 5876 635
+ 9365 1
= 9366 9135
imp 9367 89
all 9368
imp 9369 89
= 9311 9365
imp 9371 89
all 9372
imp 9373 89
+ 6244 861
= 9328 9375
imp 9376 89
all 9377
imp 9378 89
+ 9375 1
= 9380 5
imp 9381 89
all 9382
imp 9383 89
imp 9384 9343
imp 9379 9385
+ 640 633
spec 9360 9387 9362
spec 9386 644 9388
+ 5876 633
+ 9390 1
= 9391 9365
imp 9392 89
all 9393
imp 9394 89
= 9311 9390
imp 9396 89
all 9397
imp 9398 89
+ 6244 635
= 9328 9400
imp 9401 89
all 9402
imp 9403 89
+ 9400 1
= 9405 5
imp 9406 89
all 9407
imp 9408 89
imp 9409 9343
imp 9404 9410
+ 640 371
spec 9360 9412 9362
spec 9411 9387 9413
= 9361 9412
= 9310 1
imp 9416 9343
spec 110 9361 1902
spec 9417 9412 9418
= 1 9390
addS 640 112
law 9421
refl 9412
law 9423
subst 9420 9412 9361 9422 9424
mp 9415 9419 9425
mp 9399 9414 9426
+ 5876 1
= 9428 5876
imp 9429 89
all 9430
imp 9431 89
+ 6244 1
= 9433 6244
imp 9434 89
all 9435
imp 9436 89
= 3722 5
imp 9438 89
all 9439
imp 9440 89
+ 6244 5
= 9405 9442
imp 9443 89
all 9444
imp 9445 89
imp 9441 9446
imp 9437 9447
+ 9346 1
= 9449 9346
imp 9450 89
all 9451
imp 9452 89
+ 9346 17
+ 9454 1
+ 9346 5
= 9455 9456
imp 9457 89
all 9458
imp 9459 89
imp 108 9460
imp 9453 9461
all 9462
+ 7353 1
= 9464 112
imp 9465 89
all 9466
imp 9467 89
+ 7353 17
+ 9469 1
= 9470 135
imp 9471 89
all 9472
imp 9473 89
imp 108 9474
imp 9468 9475
all 9476
all 9477
spec 144 640 1902
spec 9478 640 9479
spec 9463 371 9480
spec 9448 633 9481
spec 92 640 1902
mp 9432 9482 9483
mp 639 9484 1902
mp 9395 9427 9485
mp 9374 9389 9486
+ 1016 1
= 9488 9135
imp 9489 89
all 9490
imp 9491 89
= 9366 1016
imp 9493 89
all 9494
imp 9495 89
= 9380 9329
imp 9497 89
all 9498
imp 9499 89
+ 9329 1
= 9501 5
imp 9502 89
all 9503
imp 9504 89
imp 9505 9384
imp 9500 9506
+ 9346 1281
+ 9508 1
= 9509 17
imp 9510 89
all 9511
imp 9512 89
= 9509 5
imp 9514 89
all 9515
imp 9516 89
imp 108 9517
imp 9513 9518
all 9519
spec 125 9387 1902
spec 9520 643 9521
spec 9507 644 9522
* 635 168
+ 9524 1
= 9525 1016
imp 9526 89
all 9527
imp 9528 89
= 9366 9524
imp 9530 89
all 9531
imp 9532 89
* 861 371
= 9380 9534
imp 9535 89
all 9536
imp 9537 89
+ 9534 1
= 9539 5
imp 9540 89
all 9541
imp 9542 89
imp 9543 9384
imp 9538 9544
* 633 6
spec 9520 9546 9521
spec 9545 643 9547
= 9387 9546
= 9365 1
imp 9550 9384
spec 110 9387 1902
spec 9551 9546 9552
= 1 9524
mulS 633 5
law 9555
refl 9546
law 9557
subst 9554 9546 9387 9556 9558
mp 9549 9553 9559
mp 9533 9548 9560
= 9539 1169
imp 9562 89
all 9563
imp 9564 89
imp 6073 9565
imp 6243 9566
= 3840 1281
imp 9568 89
all 9569
imp 9570 89
* 1281 17
+ 9572 1
= 9573 1282
imp 9574 89
all 9575
imp 9576 89
imp 108 9577
imp 9571 9578
all 9579
= 7252 112
imp 9581 89
all 9582
imp 9583 89
* 1985 17
+ 9585 1
= 9586 148
imp 9587 89
all 9588
imp 9589 89
imp 108 9590
imp 9584 9591
all 9592
all 9593
spec 157 633 1902
spec 9594 633 9595
spec 9580 6 9596
spec 9567 1 9597
mp 6239 9598 6277
mp 186 9599 1902
mp 9529 9561 9600
mp 9496 9523 9601
= 644 644
spec 9490 17 1902
mp 9603 9604 9249
intro 9605
mp 9492 9602 9606
mp 9370 9487 9607
mp 9325 9364 9608
= 644 641
= 9135 1
imp 9611 9339
spec 110 644 1902
spec 9612 641 9613
= 1 9116
refl 641
law 9616
subst 9615 641 267 1902 9617
subst 9611 267 641 9618 1902
mp 9610 9614 9619
mp 9321 9609 9620
mp 9315 9316 9621
intro 9622
imp 204 89
spec 631 1 1902
spec 630 5 9625
mp 9624 9626 1902
mp 186 9623 9627
intro 9628
dne 9629
intro 9630
intro 9631
intro 9632
gen 9633
gen 9634
gen 9635
gen 9636
gen 9637
gen 9638
mp 654 9309 9639
intro 9640
imp 4898 89
spec 210 1 1902
spec 209 5 9643
imp 360 352
spec 206 5 1902
spec 9645 1 9646
mp 200 9647 1902
mp 204 9644 9648
imp 1739 121
spec 110 5 1902
spec 9650 1 9651
subst 4898 1 5 1902 4918
mp 104 9652 9653
mp 108 1902 9654
intro 9655
mp 9642 9649 9656
intro 9657
gen 9658
gen 9659
mp 632 9641 9660
intro 9661
+ 5 258
= 9663 127
spec 8496 258 1902
* 5 500
+ 17 9666
= 9667 1
= 25 42
spec 15 5 1902
spec 9669 258 9670
subst 9668 259 127 9077 9671
mp 9664 9665 9672
intro 9673
mp 8498 1902 9674
intro 9675
gen 9676
mp 262 9069 9677
intro 9678
dne 9679
intro 9680
gen 9681
gen 9682
gen 9683
gen 9684
mp 629 9662 9685
intro 9686
= 7 127
imp 9688 89
all 9689
imp 9690 89
* 6 267
s 9692
* 9693 1
* 8342 17
s 9695
= 9694 9696
imp 9697 89
all 9698
imp 9699 89
imp 9691 9700
all 9701
imp 9702 89
all 9703
imp 204 440
imp 317 9705
all 9706
* 6 584
s 9708
* 9709 1
* 6952 17
s 9711
= 9710 9712
imp 9713 89
all 9714
imp 9715 89
imp 495 9716
all 9717
imp 9718 89
all 9719
imp 9720 89
imp 9707 9721
imp 432 9722
spec 514 17 1902
spec 9723 5 9724
mp 565 9725 1902
mp 572 9726 1902
+ 8347 112
= 5 9728
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
imp 8932 9733
imp 9734 89
imp 771 7988
imp 755 9736
all 9737
all 9738
imp 9739 89
imp 9735 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
s 9071
* 499 267
+ 9747 17
* 9746 9748
+ 267 9749
= 9750 534
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 532 9755
imp 9756 89
* 8373 112
s 9758
* 8372 591
+ 9760 127
* 9759 9761
+ 591 9762
= 9763 593
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 590 9768
imp 9769 89
imp 600 9770
imp 583 9771
all 9772
all 9773
imp 9774 89
imp 9757 9775
imp 9776 89
s 390
* 252 127
+ 9779 5
* 9778 9780
+ 127 9781
spec 9743 9782 1902
= 25 499
imp 9784 89
all 9785
imp 9786 89
imp 121 7180
spec 175 5 1902
spec 9788 252 9789
= 128 499
imp 9791 89
all 9792
imp 9793 89
imp 2584 121
imp 2811 9795
imp 108 707
imp 1314 9797
all 9798
spec 125 5 1902
spec 9799 112 9800
spec 9796 252 9801
mp 2580 9802 1902
+ 6850 1
= 9804 499
imp 9805 89
all 9806
imp 9807 89
= 128 6850
imp 9809 89
all 9810
imp 9811 89
* 51 267
= 1329 9813
imp 9814 89
all 9815
imp 9816 89
+ 9813 1
= 9818 5
imp 9819 89
all 9820
imp 9821 89
imp 9822 2584
imp 9817 9823
imp 108 7785
imp 2638 9825
all 9826
spec 125 112 1902
spec 9827 6372 9828
spec 9824 252 9829
= 112 6372
imp 2589 2584
spec 110 112 1902
spec 9832 6372 9833
= 1 6850
spec 56 112 1902
refl 6372
law 9837
subst 9835 6372 112 9836 9838
mp 9831 9834 9839
mp 9812 9830 9840
= 128 127
imp 9842 89
all 9843
imp 9844 89
= 304 371
imp 9846 89
all 9847
imp 9848 89
= 304 633
imp 9850 89
all 9851
imp 9852 89
= 9818 640
imp 9854 89
all 9855
imp 9856 89
imp 2584 9857
imp 9853 9858
= 304 635
imp 9860 89
all 9861
imp 9862 89
+ 5962 1
= 9864 1016
imp 9865 89
all 9866
imp 9867 89
imp 108 9868
imp 9863 9869
all 9870
= 9864 148
imp 9872 89
all 9873
imp 9874 89
imp 108 9875
imp 565 9876
all 9877
all 9878
spec 157 51 1902
spec 9879 168 9880
spec 9871 112 9881
spec 9859 112 9882
spec 308 17 1902
mp 9849 9883 9884
spec 92 112 1902
mp 9845 9885 9886
mp 9808 9841 9887
mp 9794 9803 9888
mp 9787 9790 9889
mp 532 1902 9890
* 1 9780
+ 9892 127
* 9893 253
+ 9894 5
= 9782 9895
spec 9752 9893 1902
s 542
* 9898 9748
+ 267 9899
* 1 9748
+ 9901 267
* 9902 500
+ 9903 17
= 9900 9904
s 8933
* 8341 584
+ 9907 5
* 9906 9908
+ 584 9909
* 1 9908
+ 9911 584
* 9912 8342
+ 9913 5
= 9910 9914
all 9915
s 8956
* 8372 17
+ 9918 5
* 9917 9919
+ 17 9920
* 1 9919
+ 9922 17
* 9923 8373
+ 9924 5
= 9921 9925
all 9926
all 9927
spec 527 252 1902
spec 9928 127 9929
spec 9916 5 9930
spec 9905 1 9931
mp 9896 9897 9932
intro 9933
mp 9754 9891 9934
intro 9935
mp 9757 1902 9936
= 9011 9762
imp 9938 89
all 9939
imp 9940 89
* 7515 1
= 9942 5
imp 9943 89
all 9944
imp 9945 89
+ 762 5
= 9947 7552
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 7551 9952
imp 9953 89
imp 9946 9954
imp 7559 9955
+ 9907 112
* 9696 9957
= 169 7561
imp 9959 89
all 9960
imp 9961 89
+ 7566 17
= 795 9963
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 9962 9968
imp 9969 89
* 7561 1
= 9971 5
imp 9972 89
all 9973
imp 9974 89
+ 795 5
= 9976 9963
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
imp 9962 9981
imp 9982 89
imp 9975 9983
imp 9970 9984
all 9985
= 169 8109
imp 9987 89
all 9988
imp 9989 89
+ 8114 17
= 1234 9991
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 9990 9996
imp 9997 89
* 8109 1
= 9999 5
imp 10000 89
all 10001
imp 10002 89
+ 1234 5
= 10004 9991
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 9990 10009
imp 10010 89
imp 10003 10011
imp 9998 10012
all 10013
all 10014
= 1496 534
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
imp 532 10020
imp 10021 89
+ 1496 5
= 10023 534
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 532 10028
imp 10029 89
imp 546 10030
imp 10022 10031
all 10032
all 10033
all 10034
spec 560 584 1902
spec 10035 267 10036
spec 10015 5 10037
spec 9986 1 10038
spec 9956 9958 10039
mp 600 10040 1902
= 9011 9759
imp 10042 89
all 10043
imp 10044 89
* 861 591
s 10046
* 10047 127
s 10048
= 9942 10049
imp 10050 89
all 10051
imp 10052 89
* 10049 5
= 9942 10054
imp 10055 89
all 10056
imp 10057 89
imp 10053 10058
= 9971 17
imp 10060 89
all 10061
imp 10062 89
= 9971 69
imp 10064 89
all 10065
imp 10066 89
imp 10063 10067
all 10068
spec 337 9693 1902
spec 10069 9696 10070
spec 10059 9957 10071
= 7 584
imp 10073 89
all 10074
imp 10075 89
* 6 591
s 10077
* 10078 1
= 10079 10049
imp 10080 89
all 10081
imp 10082 89
imp 10076 10083
spec 10084 5 1902
mp 583 10085 1902
mp 10045 10072 10086
mp 9941 10041 10087
intro 10088
intro 10089
gen 10090
gen 10091
mp 9774 9937 10092
intro 10093
mp 9777 9783 10094
intro 10095
mp 9745 1902 10096
intro 10097
gen 10098
mp 9704 9727 10099
intro 10100
dne 10101
intro 10102
intro 10103
intro 10104
gen 10105
gen 10106
gen 10107
gen 10108
mp 624 9687 10109
intro 10110
mp 532 1902 1902
intro 10112
intro 10113
mp 540 1902 10114
intro 10115
dne 10116
mp 532 1902 10117
mp 538 1902 1902
intro 10119
intro 10120
mp 540 1902 10121
intro 10122
dne 10123
+ 584 17
= 10125 9728
imp 10126 89
all 10127
imp 10128 89
= 8933 17
imp 10130 89
all 10131
+ 591 112
+ 8378 127
= 10133 10134
imp 10135 89
all 10136
imp 10137 89
* 8 8342
+ 10139 112
= 10125 10140
spec 10136 8 1902
* 18 8373
+ 10143 127
= 5226 10144
* 5 8342
+ 10146 112
= 1 591
refl 584
law 10149
subst 10148 584 10147 1902 10150
* 17 8373
+ 10152 127
+ 10153 1
= 10154 10144
* 8373 5
= 1 10156
refl 8933
law 10158
subst 10157 8933 17 1902 10159
subst 1908 17 8933 10160 5762
+ 10153 10156
= 10162 1
* 1 4260
* 5 4260
+ 268 112
+ 10165 10166
+ 5 10167
+ 4251 10168
+ 10164 10169
+ 1 10170
= 1 10144
= 10144 1
+ 10165 268
+ 5 10174
+ 4251 10175
+ 10164 10176
+ 1 10177
+ 10178 112
* 267 584
* 5 10180
* 17 10180
+ 10182 5753
+ 17 10183
+ 922 10184
+ 10181 10185
+ 5 10186
+ 10187 127
= 10188 1
+ 10177 112
+ 1 10190
+ 10186 127
+ 5 10192
= 10193 8
= 10192 1
+ 10176 112
+ 10164 10196
+ 10185 127
+ 10181 10198
+ 10181 1
= 10199 10200
= 10198 1
+ 10175 112
+ 4251 10203
+ 10184 127
+ 922 10205
+ 922 1
= 10206 10207
= 10205 1
+ 10174 112
+ 5 10210
+ 10183 127
+ 17 10212
= 10213 25
+ 10183 1
+ 5753 1
+ 10182 10216
= 10215 10217
* 584 591
* 112 10219
+ 10220 5
+ 10221 1
+ 10220 8
= 10222 10223
all 10224
spec 23 10165 1902
spec 10225 268 10226
spec 10218 112 10227
refl 10211
law 10229
subst 10214 10210 10167 10228 10230
+ 10184 1
+ 17 10215
= 10232 10233
+ 112 8
= 159 10235
all 10236
spec 23 5 1902
spec 10237 10174 10238
spec 10234 112 10239
subst 10209 10211 10168 10231 10240
refl 10204
law 10242
subst 10208 10203 10168 10241 10243
+ 10185 1
+ 922 10232
= 10245 10246
+ 3603 5
+ 10248 1
+ 3603 8
= 10249 10250
all 10251
spec 23 4251 1902
spec 10252 10175 10253
spec 10247 112 10254
subst 10202 10204 10169 10244 10255
refl 10197
law 10257
subst 10201 10196 10169 10256 10258
+ 10186 1
+ 10181 10245
= 10260 10261
* 17 10219
+ 10263 5
+ 10264 1
+ 10263 8
= 10265 10266
all 10267
spec 23 10164 1902
spec 10268 10176 10269
spec 10262 112 10270
subst 10195 10197 10170 10259 10271
refl 10191
law 10273
subst 10194 10190 10170 10272 10274
+ 10187 1
+ 5 10260
= 10276 10277
spec 23 1 1902
spec 22 10177 10279
spec 10278 112 10280
subst 10189 10191 10171 10275 10281
= 10144 9107
= 10143 1
+ 4260 267
+ 51 10285
* 13 10286
+ 5 17
+ 10180 584
+ 51 10289
* 10288 10290
= 10291 1
+ 10164 4251
+ 1 10293
+ 10294 10175
+ 10181 922
+ 5 10296
+ 10297 10184
= 10298 1
+ 10293 10175
+ 1 10300
+ 10296 10184
+ 5 10302
= 10303 8
+ 10296 1
+ 10181 10207
= 10305 10306
spec 10268 4251 10269
spec 10307 10175 10308
refl 10301
law 10310
subst 10304 10300 10177 10309 10311
+ 10297 1
+ 5 10305
= 10313 10314
spec 22 10293 10279
spec 10315 10175 10316
subst 10299 10301 10178 10312 10317
* 1 10286
* 5 10286
+ 10319 10320
* 5 10290
* 17 10290
+ 10322 10323
= 10324 1
+ 10294 10320
+ 10297 10323
= 10327 10313
= 10323 1
* 5 51
* 5 10285
+ 10330 10331
* 17 51
* 17 10289
+ 10333 10334
= 10335 1
+ 5 10331
+ 17 10334
= 10338 25
+ 10180 1
* 17 10340
+ 10182 70
= 10341 10342
* 112 8
+ 148 326
= 10344 10345
all 10346
spec 74 5 1902
spec 10347 4260 10348
spec 10343 267 10349
refl 10337
law 10351
subst 10339 10331 10174 10350 10352
+ 1 10334
= 10335 10354
refl 10332
law 10356
subst 10355 10330 5 4920 10357
subst 10336 10337 10175 10353 10358
* 17 304
+ 10333 70
= 10360 10361
spec 10347 51 10348
spec 10362 10285 10363
subst 10329 10332 10175 10359 10364
refl 10326
law 10366
subst 10328 10320 10175 10365 10367
+ 1 10323
= 10324 10369
= 10322 1
* 1 10285
+ 52 10372
* 5 10289
+ 10330 10374
= 10375 1
+ 1 10372
+ 5 10374
= 10378 8
* 5 10340
+ 10181 59
= 10380 10381
spec 74 1 1902
spec 73 4260 10383
spec 10382 267 10384
refl 10377
law 10386
subst 10379 10372 10293 10385 10387
+ 1 10374
= 10375 10389
spec 53 1 1902
refl 10373
law 10392
subst 10390 52 1 10391 10393
subst 10376 10377 10294 10388 10394
* 5 304
+ 10330 59
= 10396 10397
spec 73 51 10383
spec 10398 10285 10399
subst 10371 10373 10294 10395 10400
refl 10321
law 10402
subst 10370 10319 10294 10401 10403
subst 10325 10326 10295 10368 10404
* 10288 1
+ 59 70
= 10406 10407
spec 80 1 1902
spec 79 5 10409
spec 10408 10286 10410
subst 10292 10321 10295 10405 10411
subst 10292 10295 10178 10318 10412
* 13 8342
* 10288 8373
= 10415 10406
= 8373 1
+ 10285 51
+ 10289 51
= 10419 1
+ 51 267
+ 4260 10421
+ 10180 304
+ 51 10340
= 10423 10424
+ 10219 8
+ 10219 1
+ 5 10427
= 10426 10428
all 10429
spec 34 4260 1902
spec 10430 51 10431
spec 10425 267 10432
+ 4260 5269
+ 584 51
+ 10180 10435
= 10436 10340
+ 1 584
= 1488 10438
spec 15 267 1902
spec 10439 51 10440
refl 10434
law 10442
subst 10437 5269 10421 10441 10443
+ 10289 1
+ 10180 1488
= 10445 10446
+ 10219 5
+ 10448 1
= 10449 10426
all 10450
spec 23 4260 1902
spec 10451 267 10452
spec 10447 51 10453
subst 10420 10434 10422 10444 10454
subst 10420 10422 10286 10433 10455
s 10285
= 1 10419
+ 10285 0
s 10459
+ 10289 0
s 10461
= 10462 193
add0 10285
law 10464
refl 10460
law 10466
subst 10463 10459 10285 10465 10467
addS 10285 0
law 10469
subst 10420 10460 10457 10468 10470
refl 10418
law 10472
subst 10458 10418 10457 10471 10473
= 8373 193
= 8372 1
* 5255 267
* 10421 584
= 10478 1
+ 267 4260
spec 10439 4260 10440
+ 9813 4260
* 51 584
+ 10483 10180
+ 1 10180
= 10484 10485
spec 56 267 1902
refl 10482
law 10488
subst 10486 9813 267 10487 10489
* 10421 1
+ 55 1268
= 10491 10492
+ 51 5
* 10494 1
+ 55 59
= 10495 10496
all 10497
spec 80 51 1902
spec 10498 127 10499
spec 10493 267 10500
subst 10479 10482 10480 10490 10501
subst 10479 10480 10285 10481 10502
= 8372 5006
= 635 1
= 1 5269
= 5269 1
+ 127 0
s 10508
= 4828 193
add0 127
law 10511
refl 10509
law 10513
subst 10510 10508 127 10512 10514
addS 127 0
law 10516
subst 10507 10509 633 10515 10517
refl 5267
law 10519
subst 10506 5267 633 10518 10520
subst 10505 5267 5255 5272 10521
refl 8341
law 10523
subst 10504 633 5255 10522 10524
subst 10476 10477 10285 10503 10525
refl 8342
law 10527
subst 10475 8341 10285 10526 10528
subst 10417 10457 10418 10474 10529
subst 10417 10418 10286 10456 10530
refl 10414
law 10532
subst 10416 8342 10286 10531 10533
= 10143 8378
spec 9669 1 9670
refl 10139
law 10537
subst 10535 8 13 10536 10538
subst 10284 10414 10287 10534 10539
subst 10284 10287 10178 10413 10540
refl 10140
law 10542
subst 10283 10139 10178 10541 10543
subst 10173 10179 10171 10282 10544
subst 10172 10140 10171 10545 10543
+ 10168 10294
+ 5753 127
+ 10182 10548
+ 17 10549
+ 10550 10297
= 10551 1
+ 4251 10167
+ 10164 10553
+ 1 10554
+ 5 10555
+ 922 10549
+ 10181 10557
+ 5 10558
+ 17 10559
= 10560 1
+ 5 10554
+ 1 10562
+ 17 10558
+ 5 10564
= 10565 8
= 10564 1
+ 5 10553
+ 10164 10568
+ 17 10557
+ 10181 10570
= 10571 10200
+ 17 10207
+ 922 25
= 10573 10574
+ 5 113
= 10235 10576
all 10577
spec 34 5 1902
spec 10578 4251 10579
spec 10575 10167 10580
refl 10569
law 10582
subst 10572 10568 10169 10581 10583
+ 17 10200
+ 10181 25
= 10585 10586
spec 10578 10164 10579
spec 10587 10553 10588
subst 10567 10569 10170 10584 10589
refl 10563
law 10591
subst 10566 10562 10170 10590 10592
spec 10578 1 10579
spec 32 10554 10594
subst 10561 10563 10171 10593 10595
+ 10167 10294
+ 5 10597
+ 10549 10297
+ 17 10599
= 10600 25
= 10599 1
+ 4251 10166
+ 10164 10603
+ 1 10604
+ 10165 10605
+ 922 10548
+ 10181 10607
+ 5 10608
+ 10182 10609
= 10610 1
+ 10165 10604
+ 1 10612
+ 10182 10608
+ 5 10614
= 10615 8
= 10614 1
+ 10165 10603
+ 10164 10618
+ 10182 10607
+ 10181 10620
= 10621 10200
+ 10182 10207
+ 10182 1
+ 922 10624
= 10623 10625
+ 10220 1
+ 5 10627
= 10223 10628
all 10629
spec 34 10165 1902
spec 10630 4251 10631
spec 10626 10166 10632
refl 10619
law 10634
subst 10622 10618 10553 10633 10635
+ 10182 10200
+ 10181 10624
= 10637 10638
spec 10630 10164 10631
spec 10639 10603 10640
subst 10617 10619 10554 10636 10641
refl 10613
law 10643
subst 10616 10612 10554 10642 10644
+ 10182 8
+ 5 10624
= 10646 10647
spec 10630 1 10631
spec 10648 10604 10649
subst 10611 10613 10555 10645 10650
+ 10166 10294
+ 10165 10652
+ 10548 10297
+ 10182 10654
= 10655 10624
= 10654 1
+ 4251 112
+ 10164 10658
+ 1 10659
+ 268 10660
+ 922 127
+ 10181 10662
+ 5 10663
+ 5753 10664
= 10665 1
+ 268 10659
+ 1 10667
+ 5753 10663
+ 5 10669
= 10670 8
= 10669 1
+ 268 10658
+ 10164 10673
+ 5753 10662
+ 10181 10675
= 10676 10200
+ 5753 10207
+ 922 10216
= 10678 10679
+ 6572 8
+ 6572 1
+ 5 10682
= 10681 10683
all 10684
spec 34 268 1902
spec 10685 4251 10686
spec 10680 112 10687
refl 10674
law 10689
subst 10677 10673 10603 10688 10690
+ 5753 10200
+ 10181 10216
= 10692 10693
spec 10685 10164 10686
spec 10694 10658 10695
subst 10672 10674 10604 10691 10696
refl 10668
law 10698
subst 10671 10667 10604 10697 10699
+ 5753 8
+ 5 10216
= 10701 10702
spec 10685 1 10686
spec 10703 10659 10704
subst 10666 10668 10605 10700 10705
+ 112 10294
+ 268 10707
+ 127 10297
+ 5753 10709
= 10710 10216
= 10709 1
+ 112 10293
+ 1 10713
+ 127 10296
+ 5 10715
= 10716 8
= 10715 1
+ 112 4251
+ 10164 10719
+ 127 922
+ 10181 10721
= 10722 10200
= 128 9107
spec 15 112 1902
spec 10724 4251 10725
refl 10720
law 10727
subst 10723 10719 10658 10726 10728
+ 127 10200
+ 10181 128
= 10730 10731
+ 267 8
+ 5 1329
= 10733 10734
all 10735
spec 34 112 1902
spec 10736 10164 10737
spec 10732 4251 10738
subst 10718 10720 10659 10729 10739
refl 10714
law 10741
subst 10717 10713 10659 10740 10742
spec 10736 1 10737
spec 5262 10293 10744
subst 10712 10714 10660 10743 10745
refl 10708
law 10747
subst 10711 10707 10660 10746 10748
+ 10548 1
+ 5753 128
= 10750 10751
+ 6572 5
+ 10753 1
= 10754 10681
all 10755
spec 23 268 1902
spec 10756 112 10757
spec 10752 10294 10758
subst 10657 10708 10661 10749 10759
subst 10657 10661 10605 10706 10760
refl 10653
law 10762
subst 10656 10652 10605 10761 10763
+ 10549 1
+ 10182 10750
= 10765 10766
spec 10225 10166 10226
spec 10767 10294 10768
subst 10602 10653 10606 10764 10769
subst 10602 10606 10555 10651 10770
refl 10598
law 10772
subst 10601 10597 10555 10771 10773
+ 10550 1
+ 17 10765
= 10775 10776
spec 10237 10167 10238
spec 10777 10294 10778
subst 10552 10598 10556 10774 10779
subst 10552 10556 10171 10596 10780
+ 10168 8933
+ 10550 10156
= 10783 10775
= 10156 1
* 10286 1
* 10290 5
= 10787 1
* 10285 1
+ 55 10789
* 10289 5
+ 233 10791
= 10792 1
+ 1 10789
+ 5 10791
= 10795 8
= 10791 1
+ 4310 1268
* 10180 5
+ 10799 6495
= 10800 1
+ 10164 1268
+ 10181 6495
= 10803 10200
= 1539 5006
spec 66 267 1902
spec 10805 1 10806
refl 10802
law 10808
subst 10804 1268 4251 10807 10809
+ 1 6495
= 10800 10811
= 10799 1
* 127 4251
* 267 922
= 10815 1
* 2129 267
* 268 1
* 5 1268
= 10818 10819
spec 85 127 5136
spec 10820 267 10821
* 1413 267
* 4291 584
= 10824 5006
spec 4252 1 4253
refl 10823
law 10827
subst 10825 1413 2129 10826 10828
= 1 10824
spec 6499 1 6500
spec 4294 267 10831
subst 10830 10823 10814 10832 10828
subst 10816 10823 10817 10829 10833
subst 10816 10817 10164 10822 10834
* 267 6495
= 10836 1268
refl 4311
law 10838
subst 10837 1268 4251 10807 10839
* 10180 1
* 267 1539
= 10841 10842
spec 6499 267 6500
spec 10843 1 10844
subst 10813 4311 10814 10840 10845
subst 10813 10814 10164 10835 10846
refl 10798
law 10848
subst 10812 4310 10164 10847 10849
subst 10801 10802 10293 10810 10850
* 10289 1
+ 10841 1539
= 10852 10853
* 10448 1
* 10219 1
+ 10856 59
= 10855 10857
all 10858
spec 80 4260 1902
spec 10859 267 10860
spec 10854 1 10861
subst 10797 10798 10293 10851 10862
refl 10794
law 10864
subst 10796 10789 10293 10863 10865
+ 1 10791
= 10792 10867
spec 56 1 1902
refl 10790
law 10870
subst 10868 55 1 10869 10871
subst 10793 10794 10294 10866 10872
* 10290 1
+ 55 10852
= 10874 10875
spec 10498 10285 10499
spec 10876 1 10877
subst 10788 10790 10294 10873 10878
= 10156 64
subst 10880 8342 10286 10531 10159
subst 10785 10786 10294 10879 10881
refl 10782
law 10883
subst 10784 8933 10294 10882 10884
+ 1 10156
= 10162 10886
= 10153 1
= 10153 9107
= 10152 1
= 10152 70
refl 10146
law 10892
subst 10891 8342 10286 10531 10893
subst 10890 10320 10175 10365 10894
refl 10147
law 10896
subst 10889 10146 10175 10895 10897
subst 10888 10203 10168 10241 10898
+ 10147 8933
refl 10900
law 10901
subst 10887 10147 10168 10899 10902
subst 10163 10782 10547 10885 10903
subst 10163 10547 10171 10781 10904
subst 10163 10171 10140 10546 10905
subst 10155 8933 17 10161 10906
subst 10145 10147 584 10151 10907
mp 10141 10142 10908
intro 10909
mp 10138 1902 10910
intro 10911
gen 10912
mp 10132 1902 10913
intro 10914
dne 10915
mp 10129 1902 10916
intro 10917
gen 10918
mp 537 10124 10919
intro 10920
dne 10921
mp 551 10118 10922
intro 10923
intro 10924
intro 10925
gen 10926
gen 10927
gen 10928
gen 10929
gen 10930
mp 561 10111 10931
intro 10932
+ 4245 17
* 738 10934
+ 112 10935
= 10936 1
* 1 4268
* 1 3609
* 112 112
* 17 10940
* 1 10941
+ 17 3609
+ 5 10943
+ 10942 10944
+ 10939 10945
+ 10938 10946
+ 64 10947
* 5 10934
+ 10949 112
* 10950 633
+ 10951 17
= 1 10952
= 10952 1
+ 10942 10943
+ 10939 10955
+ 10938 10956
+ 64 10957
+ 10958 5
* 5 4247
* 127 127
* 112 10961
* 5 10962
+ 112 4256
+ 10963 10964
+ 4257 10965
+ 10960 10966
+ 3376 10967
+ 10968 17
= 10969 1
+ 10957 5
+ 64 10971
+ 10967 17
+ 3376 10973
+ 3376 1
= 10974 10975
= 10973 1
+ 10956 5
+ 10938 10978
+ 10966 17
+ 10960 10980
+ 10960 1
= 10981 10982
= 10980 1
+ 10955 5
+ 10939 10985
+ 10965 17
+ 4257 10987
+ 4257 1
= 10988 10989
= 10987 1
+ 10943 5
+ 10942 10992
+ 10964 17
+ 10963 10994
+ 10963 1
= 10995 10996
= 10994 1
+ 5 3609
+ 17 10999
+ 112 25
+ 17 113
= 11001 11002
spec 5263 5 5264
spec 11003 3609 11004
+ 3609 5
+ 17 11006
+ 4256 17
+ 112 11008
= 11009 113
+ 4256 1
+ 1 4256
= 11011 11012
spec 15 3609 1902
spec 11013 5 11014
refl 11007
law 11016
subst 11010 11006 10999 11015 11017
+ 10964 1
+ 112 11011
= 11019 11020
spec 5282 3609 5283
spec 11021 5 11022
subst 10998 11007 11000 11018 11023
subst 10998 11000 10944 11005 11024
refl 10993
law 11026
subst 10997 10992 10944 11025 11027
+ 10965 1
+ 10963 11019
= 11029 11030
* 267 267
* 127 11032
* 17 11033
+ 11034 5
+ 11035 1
+ 11034 8
= 11036 11037
all 11038
spec 23 10942 1902
spec 11039 10943 11040
spec 11031 5 11041
subst 10991 10993 10945 11028 11042
refl 10986
law 11044
subst 10990 10985 10945 11043 11045
+ 10966 1
+ 4257 11029
= 11047 11048
* 17 4260
+ 11050 5
+ 11051 1
+ 11050 8
= 11052 11053
all 11054
spec 23 10939 1902
spec 11055 10955 11056
spec 11049 5 11057
subst 10984 10986 10946 11046 11058
refl 10979
law 11060
subst 10983 10978 10946 11059 11061
+ 10967 1
+ 10960 11047
= 11063 11064
* 17 869
+ 11066 5
+ 11067 1
+ 11066 8
= 11068 11069
all 11070
spec 23 10938 1902
spec 11071 10956 11072
spec 11065 5 11073
subst 10977 10979 10947 11062 11074
refl 10972
law 11076
subst 10976 10971 10947 11075 11077
+ 10968 1
+ 3376 11063
= 11079 11080
+ 11006 1
+ 3609 8
= 11082 11083
all 11084
spec 23 64 1902
spec 11085 10957 11086
spec 11081 5 11087
subst 10970 10972 10948 11078 11088
= 10952 42
= 10951 1
+ 10939 17
+ 64 11092
* 11093 5199
+ 4257 112
+ 3376 11095
* 11096 5255
= 11097 1
+ 64 10938
+ 11099 10956
+ 3376 10960
+ 11101 1
+ 3376 10982
= 11102 11103
spec 11085 10938 11086
spec 11104 10956 11105
* 64 5199
* 11092 5199
+ 11107 11108
* 3376 5255
* 11095 5255
+ 11110 11111
= 11112 1
+ 11099 11108
+ 11101 11111
= 11115 11102
= 11111 1
+ 10939 10942
+ 11118 10943
+ 4257 10963
+ 11120 1
+ 4257 10996
= 11121 11122
spec 11055 10942 11056
spec 11123 10943 11124
* 10939 5199
* 17 5199
+ 11126 11127
* 4257 5255
* 112 5255
+ 11129 11130
= 11131 1
+ 11118 11127
+ 11120 11130
= 11134 11121
= 11130 1
+ 10333 3609
* 112 51
+ 11138 4256
= 11139 11012
spec 53 17 1902
refl 11137
law 11142
subst 11140 10333 17 11141 11143
* 112 304
+ 11138 326
= 11145 11146
* 127 8
+ 3624 1413
= 11148 11149
all 11150
spec 74 17 1902
spec 11151 51 11152
spec 11147 112 11153
subst 11136 11137 10943 11144 11154
refl 11133
law 11156
subst 11135 11127 10943 11155 11157
+ 1 11130
= 11131 11159
= 11129 1
* 10939 51
* 10939 112
+ 11162 11163
* 4257 51
* 4257 127
+ 11165 11166
= 11167 1
+ 10939 11163
+ 4257 11166
= 11170 10989
= 11166 1
* 3609 112
* 1 11173
* 4256 127
* 5 11175
= 11176 59
* 4256 1
* 112 1413
= 11178 11179
all 5147
spec 86 17 1902
spec 11181 112 11182
spec 11180 112 11183
refl 11174
law 11185
subst 11177 11173 10941 11184 11186
* 4257 1
* 5 11178
= 11188 11189
spec 85 3609 5136
spec 11190 112 11191
subst 11172 11174 10942 11187 11192
refl 11169
law 11194
subst 11171 11163 10942 11193 11195
+ 1 11166
= 11167 11197
spec 53 10939 1902
refl 11164
law 11200
subst 11198 11162 10939 11199 11201
subst 11168 11169 11118 11196 11202
* 4257 304
+ 11165 11188
= 11204 11205
* 11050 8
* 11050 5
* 11050 1
+ 11208 11209
= 11207 11210
all 11211
spec 74 10939 1902
spec 11212 51 11213
spec 11206 112 11214
subst 11161 11164 11118 11203 11215
refl 11128
law 11217
subst 11160 11126 11118 11216 11218
subst 11132 11133 11119 11158 11219
* 11095 1
+ 11188 326
= 11221 11222
* 11051 1
+ 11209 59
= 11224 11225
all 11226
spec 80 10939 1902
spec 11227 17 11228
spec 11223 5199 11229
subst 11117 11128 11119 11220 11230
subst 11117 11119 10956 11125 11231
refl 11114
law 11233
subst 11116 11108 10956 11232 11234
+ 1 11111
= 11112 11236
= 11110 1
* 64 51
* 64 112
+ 11239 11240
* 3376 51
* 3376 127
+ 11242 11243
= 11244 1
+ 64 11240
+ 3376 11243
= 11247 10975
* 3376 1
* 5 70
= 11249 11250
spec 85 5 5136
spec 11251 112 11252
refl 11246
law 11254
subst 11248 11240 10938 11253 11255
+ 1 11243
= 11244 11257
spec 53 64 1902
refl 11241
law 11260
subst 11258 11239 64 11259 11261
subst 11245 11246 11099 11256 11262
* 3376 304
+ 11242 11249
= 11264 11265
* 3609 8
* 3609 5
* 3609 1
+ 11268 11269
= 11267 11270
all 11271
spec 74 64 1902
spec 11272 51 11273
spec 11266 112 11274
subst 11238 11241 11099 11263 11275
refl 11109
law 11277
subst 11237 11107 11099 11276 11278
subst 11113 11114 11100 11235 11279
* 11096 1
+ 11249 11221
= 11281 11282
* 11006 1
+ 11269 59
= 11284 11285
all 11286
spec 80 64 1902
spec 11287 11092 11288
spec 11283 5199 11289
subst 11098 11109 11100 11280 11290
subst 11098 11100 10958 11106 11291
* 11093 371
* 11096 633
= 11294 11281
= 633 1
spec 10724 51 10725
= 1 5267
= 5267 1
= 10509 193
add0 112
law 11301
refl 5234
law 11303
subst 11300 4953 112 11302 11304
addS 112 0
law 11306
subst 11299 5234 371 11305 11307
refl 5230
law 11309
subst 11298 5230 371 11308 11310
subst 11296 5230 5199 11297 11311
refl 11293
law 11313
subst 11295 371 5199 11312 11314
* 1 633
= 10951 11316
= 10950 1
+ 64 10939
+ 11319 17
+ 3376 4257
+ 11321 1
+ 3376 10989
= 11322 11323
spec 11085 10939 11086
spec 11324 17 11325
= 10950 5226
= 10949 1
* 1 10999
* 5 25
+ 3376 59
= 11330 11331
spec 73 5 10383
spec 11332 3609 11333
= 10949 59
= 10934 1
= 10934 42
spec 4282 17 4283
refl 517
law 11339
subst 11337 421 3609 11338 11340
subst 11336 11006 10999 11015 11341
refl 520
law 11343
subst 11335 517 10999 11342 11344
subst 11328 11329 11319 11334 11345
refl 521
law 11347
subst 11327 520 11319 11346 11348
subst 11318 11320 11093 11326 11349
refl 522
law 11351
subst 11317 521 11093 11350 11352
subst 11091 11293 11094 11315 11353
subst 11091 11094 10958 11292 11354
refl 523
law 11356
subst 11090 522 10958 11355 11357
subst 10954 10959 10948 11089 11358
subst 10953 523 10948 11359 11357
+ 10942 10999
+ 10939 11361
+ 10938 11362
+ 64 11363
+ 17 11364
+ 17 4256
+ 10963 11366
+ 4257 11367
+ 10960 11368
+ 3376 11369
+ 112 11370
= 11371 1
+ 17 11363
+ 64 11373
+ 112 11369
+ 3376 11375
= 11376 10975
= 11375 1
+ 17 11362
+ 10938 11379
+ 112 11368
+ 10960 11381
= 11382 10982
= 11381 1
+ 17 11361
+ 10939 11385
+ 112 11367
+ 4257 11387
= 11388 10989
= 11387 1
+ 10942 11000
+ 112 11366
+ 10963 11392
= 11393 10996
refl 11391
law 11395
subst 11394 11000 10944 11005 11396
+ 112 10996
+ 10963 113
= 11398 11399
spec 5263 10942 5264
spec 11400 10999 11401
subst 11390 11391 10945 11397 11402
refl 11386
law 11404
subst 11389 11385 10945 11403 11405
+ 112 10989
+ 4257 113
= 11407 11408
spec 5263 10939 5264
spec 11409 11361 11410
subst 11384 11386 10946 11406 11411
refl 11380
law 11413
subst 11383 11379 10946 11412 11414
+ 112 10982
+ 10960 113
= 11416 11417
spec 5263 10938 5264
spec 11418 11362 11419
subst 11378 11380 10947 11415 11420
refl 11374
law 11422
subst 11377 11373 10947 11421 11423
+ 112 10975
+ 3376 113
= 11425 11426
spec 5263 64 5264
spec 11427 11363 11428
subst 11372 11374 10948 11424 11429
= 10936 113
= 10935 1
+ 1 1043
+ 51 11433
* 11434 10999
+ 5 4263
+ 51 11436
* 11437 11366
= 11438 1
+ 10938 11118
+ 64 11440
+ 10999 11441
+ 10960 11120
+ 3376 11443
+ 11366 11444
= 11445 1
+ 10942 3609
+ 10939 11447
+ 10938 11448
+ 64 11449
+ 5 11450
+ 10963 4256
+ 4257 11452
+ 10960 11453
+ 3376 11454
+ 17 11455
= 11456 1
+ 5 11449
+ 64 11458
+ 17 11454
+ 3376 11460
= 11461 10975
= 11460 1
+ 5 11448
+ 10938 11464
+ 17 11453
+ 10960 11466
= 11467 10982
= 11466 1
+ 5 11447
+ 10939 11470
+ 17 11452
+ 4257 11472
= 11473 10989
+ 17 10996
+ 10963 25
= 11475 11476
spec 10578 10942 10579
spec 11477 3609 11478
refl 11471
law 11480
subst 11474 11470 11361 11479 11481
+ 17 10989
+ 4257 25
= 11483 11484
spec 10578 10939 10579
spec 11485 11447 11486
subst 11469 11471 11362 11482 11487
refl 11465
law 11489
subst 11468 11464 11362 11488 11490
+ 17 10982
+ 10960 25
= 11492 11493
spec 10578 10938 10579
spec 11494 11448 11495
subst 11463 11465 11363 11491 11496
refl 11459
law 11498
subst 11462 11458 11363 11497 11499
+ 17 10975
+ 3376 25
= 11501 11502
spec 10578 64 10579
spec 11503 11449 11504
subst 11457 11459 11364 11500 11505
+ 3609 11441
+ 5 11507
+ 4256 11444
+ 17 11509
= 11510 25
= 11509 1
+ 3609 11440
+ 64 11513
+ 4256 11443
+ 3376 11515
= 11516 10975
= 11515 1
+ 3609 11118
+ 10938 11519
+ 4256 11120
+ 10960 11521
= 11522 10982
= 11521 1
+ 3609 10942
+ 10939 11525
+ 4256 10963
+ 4257 11527
= 11528 10989
spec 11013 10942 11014
refl 11526
law 11531
subst 11529 11525 11447 11530 11532
+ 4256 10989
+ 4257 11011
= 11534 11535
+ 4260 8
+ 4260 1
+ 5 11538
= 11537 11539
all 11540
spec 34 3609 1902
spec 11541 10939 11542
spec 11536 10942 11543
subst 11524 11526 11448 11533 11544
refl 11520
law 11546
subst 11523 11519 11448 11545 11547
+ 4256 10982
+ 10960 11011
= 11549 11550
spec 11541 10938 11542
spec 11551 11118 11552
subst 11518 11520 11449 11548 11553
refl 11514
law 11555
subst 11517 11513 11449 11554 11556
+ 4256 10975
+ 3376 11011
= 11558 11559
spec 11541 64 11542
spec 11560 11440 11561
subst 11512 11514 11450 11557 11562
refl 11508
law 11564
subst 11511 11507 11450 11563 11565
+ 11366 1
+ 17 11011
= 11567 11568
spec 10237 3609 10238
spec 11569 11441 11570
subst 11446 11508 11451 11566 11571
subst 11446 11451 11364 11506 11572
* 51 10999
* 11433 10999
+ 11574 11575
* 51 11366
* 11436 11366
+ 11577 11578
= 11579 1
+ 10999 11575
+ 11366 11578
= 11582 11567
= 11578 1
+ 10938 10942
+ 11319 11585
+ 10960 10963
+ 11321 11587
= 11588 1
+ 10939 11585
+ 64 11590
+ 4257 11587
+ 3376 11592
= 11593 10975
+ 4257 10982
+ 10960 10989
= 11595 11596
+ 11050 1
+ 5 11598
= 11053 11599
all 11600
spec 34 10939 1902
spec 11601 10938 11602
spec 11597 10942 11603
refl 11591
law 11605
subst 11594 11590 11440 11604 11606
spec 11324 11585 11325
subst 11589 11591 11441 11607 11608
* 1043 10999
+ 11329 11610
* 5 11366
* 4263 11366
+ 11612 11613
= 11614 1
+ 11319 11610
+ 11321 11613
= 11617 11322
= 11613 1
* 1043 5
* 1043 3609
+ 11620 11621
* 4263 17
* 4263 4256
+ 11623 11624
= 11625 1
+ 10938 11621
+ 10960 11624
= 11628 10982
= 11624 1
* 112 3609
* 1 11631
* 127 4256
* 5 11633
= 11634 59
= 11633 1
* 421 112
* 4245 127
= 11638 2129
refl 11637
law 11640
subst 11639 421 3609 11338 11641
= 1 11638
* 4245 1
* 127 326
= 11644 11645
spec 4295 17 4296
spec 11646 112 11647
subst 11643 11637 11631 11648 11641
subst 11636 11637 11173 11642 11649
subst 11636 11173 10941 11184 11650
refl 11632
law 11652
subst 11635 11631 10941 11651 11653
spec 5135 3609 5137
subst 11630 11632 10942 11654 11655
refl 11627
law 11657
subst 11629 11621 10942 11656 11658
+ 1 11624
= 11625 11660
= 11623 1
* 1 148
* 5 146
= 11664 59
refl 11663
law 11666
subst 11665 148 4268 4284 11667
spec 5135 5 5137
subst 11662 11663 10938 11668 11669
refl 11622
law 11671
subst 11661 11620 10938 11670 11672
subst 11626 11627 11585 11659 11673
* 4263 25
+ 11623 5133
= 11675 11676
* 4265 8
* 4265 5
* 4265 1
+ 11679 11680
= 11678 11681
all 11682
spec 74 1043 1902
spec 11683 5 11684
spec 11677 3609 11685
subst 11619 11622 11585 11674 11686
refl 11616
law 11688
subst 11618 11610 11585 11687 11689
+ 1 11613
= 11614 11691
refl 11611
law 11693
subst 11692 11329 11319 11334 11694
subst 11615 11616 11586 11690 11695
* 11436 1
+ 59 5133
= 11697 11698
spec 79 1043 10409
spec 11699 10999 11700
subst 11584 11611 11586 11696 11701
subst 11584 11586 11441 11609 11702
refl 11581
law 11704
subst 11583 11575 11441 11703 11705
+ 1 11578
= 11579 11707
= 11577 1
* 51 3609
+ 233 11710
* 51 4256
+ 5962 11712
= 11713 1
+ 5 11710
+ 17 11712
= 11716 25
spec 56 3609 1902
refl 11715
law 11719
subst 11717 11710 3609 11718 11720
+ 1 11712
= 11713 11722
spec 56 5 1902
refl 11711
law 11725
subst 11723 233 5 11724 11726
subst 11714 11715 10999 11721 11727
* 51 25
+ 5962 55
= 11729 11730
* 51 8
+ 233 55
= 11732 11733
all 11734
spec 74 51 1902
spec 11735 5 11736
spec 11731 3609 11737
subst 11709 11711 10999 11728 11738
refl 11576
law 11740
subst 11708 11574 10999 11739 11741
subst 11580 11581 11442 11706 11742
* 11437 1
+ 55 11697
= 11744 11745
spec 10498 11433 10499
spec 11746 10999 11747
subst 11439 11576 11442 11743 11748
subst 11439 11442 11364 11573 11749
* 11434 517
* 11437 10934
= 11752 11744
refl 11751
law 11754
subst 11753 517 10999 11342 11755
* 1 10934
= 10935 11757
= 738 1
+ 11433 51
+ 11436 51
= 11761 1
+ 51 1043
+ 1 11763
+ 5 304
+ 51 8
= 11765 11766
spec 34 1 1902
spec 33 51 11768
spec 11767 1043 11769
+ 1043 51
+ 1 11771
+ 4263 51
+ 5 11773
= 11774 8
+ 4263 1
+ 1 4263
= 11776 11777
spec 15 1043 1902
spec 11778 51 11779
refl 11772
law 11781
subst 11775 11771 11763 11780 11782
+ 11436 1
+ 5 11776
= 11784 11785
spec 22 1043 10279
spec 11786 51 11787
subst 11762 11772 11764 11783 11788
subst 11762 11764 11434 11770 11789
s 11433
= 1 11761
+ 11433 0
s 11793
+ 11436 0
s 11795
= 11796 193
add0 11433
law 11798
refl 11794
law 11800
subst 11797 11793 11433 11799 11801
addS 11433 0
law 11803
subst 11762 11794 11791 11802 11804
refl 11760
law 11806
subst 11792 11760 11791 11805 11807
= 738 193
= 640 1
* 5199 1
* 5255 5
= 11812 1
+ 55 326
+ 233 3624
= 11815 1
+ 1 326
+ 5 3624
= 11818 8
refl 11817
law 11820
subst 11819 326 1043 5140 11821
+ 1 3624
= 11815 11823
refl 11814
law 11825
subst 11824 55 1 10869 11826
subst 11816 11817 11433 11822 11827
* 5255 1
+ 55 1413
= 11829 11830
spec 10498 112 10499
spec 11831 1 11832
subst 11813 11814 11433 11828 11833
= 640 64
refl 376
law 11836
subst 11835 371 5199 11312 11837
subst 11810 11811 11433 11834 11838
refl 516
law 11840
subst 11809 376 11433 11839 11841
subst 11759 11791 11760 11808 11842
subst 11759 11760 11434 11790 11843
refl 518
law 11845
subst 11758 516 11434 11844 11846
subst 11432 11751 11435 11756 11847
subst 11432 11435 11364 11750 11848
refl 519
law 11850
subst 11431 518 11364 11849 11851
subst 10937 11365 10948 11430 11852
subst 10937 10948 523 11360 11853
gen 11854
gen 11855
gen 11856
gen 11857
mp 528 10933 11858
intro 11859
imp 495 9700
all 11861
imp 11862 89
all 11863
imp 11864 89
imp 204 11865
all 11866
spec 11866 1 1902
spec 92 1 1902
mp 92 11868 11869
intro 11870
imp 375 9700
all 11872
imp 11873 89
all 11874
imp 11875 89
imp 451 11876
imp 11866 11877
all 11878
= 7 0
imp 11880 89
all 11881
imp 11882 89
imp 11883 506
all 11884
imp 11885 89
all 11886
imp 11887 89
imp 97 11888
ind 11866
* 6 112
s 11891
* 11892 1
* 253 0
s 11894
= 11893 11895
imp 11896 89
all 11897
imp 11898 89
imp 11883 11899
all 11900
spec 11886 0 1902
spec 181 1 1902
imp 97 186
imp 251 11904
= 737 17
imp 11906 89
all 11907
imp 11908 89
imp 108 6073
imp 11909 11910
all 11911
spec 125 193 1902
spec 11912 0 11913
spec 11905 1 11914
mp 11883 11915 1902
spec 97 1 1902
mp 97 11916 11917
mp 180 11903 11918
intro 11919
dne 11920
intro 11921
gen 11922
mp 11901 11902 11923
intro 11924
intro 11925
mp 11889 11890 11926
spec 8892 5 8893
mp 102 11928 8895
mp 451 11929 1902
mp 204 1902 11930
= 7 633
imp 11932 89
all 11933
imp 11934 89
* 8373 17
s 11936
= 9710 11937
imp 11938 89
all 11939
imp 11940 89
imp 11935 11941
all 11942
imp 11943 89
all 11944
imp 11945 89
* 456 5
= 11947 9906
imp 11948 89
all 11949
imp 11950 89
imp 11951 89
all 11952
= 113 112
imp 11954 89
all 11955
imp 11956 89
* 586 5
= 11958 9917
imp 11959 89
all 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
imp 9691 11965
imp 9845 11966
imp 8371 11967
imp 8368 11968
imp 7926 2611
imp 317 11970
all 11971
* 757 5
s 9942
= 11973 11974
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 451 11981
imp 8498 11982
imp 11972 11983
imp 8417 11984
all 11985
= 304 591
imp 11987 89
all 11988
imp 11989 89
imp 436 2632
imp 317 11991
all 11992
* 790 5
* 7635 1
s 11995
= 11994 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 451 12003
imp 447 12004
imp 11993 12005
imp 11990 12006
all 12007
all 12008
spec 472 112 1902
spec 12009 17 12010
spec 11986 17 12011
spec 11969 5 12012
mp 432 12013 1902
mp 443 12014 1902
spec 92 17 1902
mp 11957 12015 12016
mp 812 12017 1902
= 7 635
imp 12019 89
all 12020
imp 12021 89
* 10047 17
s 12023
= 10079 12024
imp 12025 89
all 12026
imp 12027 89
imp 12022 12028
all 12029
imp 12030 89
all 12031
imp 12032 89
= 7 861
imp 12034 89
all 12035
imp 12036 89
* 8642 1
* 8673 17
s 12039
= 12038 12040
imp 12041 89
all 12042
imp 12043 89
imp 12037 12044
all 12045
imp 12046 89
all 12047
imp 12048 89
* 127 12024
+ 12050 17
* 10047 12051
s 12052
= 10079 12053
imp 12054 89
all 12055
imp 12056 89
imp 12022 12057
all 12058
* 17 9906
+ 12060 1
spec 12047 12061 1902
* 790 1
= 12063 5
imp 12064 89
all 12065
imp 12066 89
s 10156
* 9759 12068
* 112 12068
+ 12070 5
* 8373 12071
s 12072
= 1 12053
* 10047 1
s 12075
* 127 12076
+ 12077 1
* 10047 12078
s 12079
* 10049 12076
= 12080 12081
* 8673 1
s 12083
* 5 12084
+ 12085 1
* 8673 12086
s 12087
* 8673 5
s 12089
* 12090 12084
= 12088 12091
all 12092
spec 483 8373 1902
spec 12093 112 12094
spec 12082 5 12095
refl 12073
law 12097
subst 12074 12073 12069 12096 12098
= 1 127
imp 12100 89
* 10049 12024
= 10079 12102
imp 12103 89
all 12104
imp 12105 89
* 8673 267
s 12107
= 12063 12108
imp 12109 89
all 12110
imp 12111 89
* 12108 5
= 12063 12113
imp 12114 89
all 12115
imp 12116 89
imp 12112 12117
= 9999 17
imp 12119 89
all 12120
imp 12121 89
= 9999 69
imp 12123 89
all 12124
imp 12125 89
imp 12122 12126
all 12127
* 193 584
s 12129
spec 337 12130 1902
spec 12128 9759 12131
spec 12118 12068 12132
= 7 267
imp 12134 89
all 12135
imp 12136 89
= 12038 12108
imp 12138 89
all 12139
imp 12140 89
imp 10076 12141
spec 12142 1 1902
spec 209 127 9643
spec 340 1 1902
spec 339 127 12145
mp 12022 12146 1902
mp 2588 12144 12147
mp 12101 12148 1902
mp 12137 12143 12149
mp 10083 12133 12150
mp 12106 1902 12151
intro 12152
* 8673 112
s 12154
* 12108 12155
= 12038 12156
imp 12157 89
all 12158
imp 12159 89
subst 4898 1 127 1902 4918
* 861 762
s 12162
* 12163 1
= 12164 5
imp 12165 89
all 12166
imp 12167 89
* 12068 9759
= 1 12102
* 10049 1
* 1 10049
= 12171 12172
spec 66 9759 1902
spec 12173 12068 12174
refl 12069
law 12176
subst 12170 12069 12169 12175 12177
* 7605 1
= 12179 12024
imp 12180 89
all 12181
imp 12182 89
= 12164 12155
imp 12184 89
all 12185
imp 12186 89
* 12155 5
= 12164 12188
imp 12189 89
all 12190
imp 12191 89
imp 12187 12192
* 1281 795
s 12194
* 12195 1
= 12196 17
imp 12197 89
all 12198
imp 12199 89
= 12196 69
imp 12201 89
all 12202
imp 12203 89
imp 12200 12204
all 12205
spec 337 7576 1902
spec 12206 12068 12207
spec 12193 9759 12208
* 7576 17
= 12210 12068
spec 12181 17 1902
mp 12211 12212 1902
intro 12213
mp 12183 12209 12214
subst 12168 12169 12069 12178 12215
subst 12160 127 1 12161 12216
mp 12106 1902 12217
intro 12218
mp 12101 12153 12219
intro 12220
dne 12221
subst 12067 12069 12073 12099 12222
intro 12223
gen 12224
mp 12059 12062 12225
intro 12226
mp 12049 1902 12227
intro 12228
gen 12229
mp 11950 1902 12230
intro 12231
dne 12232
mp 12033 1902 12233
intro 12234
gen 12235
mp 11953 12018 12236
intro 12237
dne 12238
mp 11946 1902 12239
intro 12240
gen 12241
mp 11864 11931 12242
intro 12243
dne 12244
intro 12245
intro 12246
gen 12247
mp 11879 11927 12248
mp 11867 11871 12249
intro 12250
intro 12251
gen 12252
gen 12253
mp 515 11860 12254
intro 12255
s 148
* 17 12257
+ 12258 5
* 112 12259
s 12260
= 12261 1
* 17 17
* 5 12263
* 1 12264
+ 1364 3376
+ 12265 12266
+ 51 12267
s 421
* 12269 12257
= 1 12270
= 12270 1
+ 51 3376
+ 51 1364
* 12273 12274
+ 51 3609
+ 51 4268
* 12276 12277
= 12278 1
+ 12265 3376
+ 12274 12280
* 5 10941
+ 12282 3609
+ 12277 12283
= 12284 1
+ 1364 12280
+ 51 12286
+ 4268 12283
+ 51 12288
= 12289 304
+ 12282 1
+ 4268 12291
+ 4268 1
+ 12282 12293
= 12292 12294
+ 4247 8
+ 4247 1
+ 5 12297
= 12296 12298
all 12299
spec 34 1364 1902
spec 12300 12265 12301
spec 12295 3376 12302
refl 12287
law 12304
subst 12290 12286 12267 12303 12305
+ 12277 1
+ 51 12293
= 12307 12308
+ 10494 1
= 12310 11766
all 12311
spec 23 51 1902
spec 12312 1364 12313
spec 12309 12280 12314
subst 12285 12287 12268 12306 12315
* 51 12274
* 3376 12274
+ 12317 12318
* 51 12277
* 3609 12277
+ 12320 12321
= 12322 1
+ 12274 12318
+ 12277 12321
= 12325 12307
= 12321 1
+ 3376 12265
+ 3609 1
+ 1 3609
= 12329 12330
spec 15 3376 1902
spec 12331 12265 12332
* 3376 1364
+ 11242 12334
* 3609 51
* 3609 4268
+ 12336 12337
= 12338 1
+ 3376 12334
+ 3609 12337
= 12341 12329
= 12337 1
* 1 12263
* 5 12344
* 5 10940
* 17 12346
= 12347 1
* 64 12263
spec 11251 12263 11252
* 59 12263
* 69 10940
* 1 10940
= 12352 12353
= 70 1364
spec 66 5 1902
spec 12355 1 12356
refl 12351
law 12358
subst 12354 59 64 12357 12359
= 1 12352
spec 4276 1 4277
spec 84 12263 12362
subst 12361 12351 12345 12363 12359
subst 12348 12351 12349 12360 12364
subst 12348 12349 12265 12350 12365
* 17 1364
* 5 12367
* 112 4268
* 17 12369
= 12370 70
= 12369 1
* 1364 17
* 4268 1
* 5 326
= 12374 12375
spec 85 17 5136
spec 12376 17 12377
* 70 17
* 148 112
= 12380 1043
= 326 1043
spec 66 17 1902
spec 12382 1 12383
refl 12379
law 12385
subst 12381 70 1364 12384 12386
= 1 12380
spec 11181 1 11182
spec 4275 17 12389
subst 12388 12379 12367 12390 12386
subst 12372 12379 12373 12387 12391
subst 12372 12373 12344 12378 12392
refl 12368
law 12394
subst 12371 12367 12344 12393 12395
* 17 326
= 11269 12397
spec 4276 17 4277
spec 12398 1364 12399
subst 12343 12368 12345 12396 12400
subst 12343 12345 12265 12366 12401
refl 12340
law 12403
subst 12342 12334 12265 12402 12404
+ 1 12337
= 12338 12406
spec 53 3376 1902
refl 12335
law 12409
subst 12407 11242 3376 12408 12410
subst 12339 12340 12328 12405 12411
* 3609 304
+ 12336 11269
= 12413 12414
* 4256 8
+ 4259 11178
= 12416 12417
all 12418
spec 74 3376 1902
spec 12419 51 12420
spec 12415 1364 12421
subst 12327 12335 12328 12412 12422
subst 12327 12328 12280 12333 12423
refl 12324
law 12425
subst 12326 12318 12280 12424 12426
+ 1 12321
= 12322 12428
= 12320 1
* 51 51
* 51 1364
+ 12431 12432
* 51 4268
+ 12431 12434
= 12435 1
+ 51 12432
+ 51 12434
= 12438 304
spec 56 1364 1902
refl 12437
law 12441
subst 12439 12432 1364 12440 12442
+ 1 12434
= 12435 12444
spec 56 51 1902
refl 12433
law 12447
subst 12445 12431 51 12446 12448
subst 12436 12437 12274 12443 12449
* 51 304
+ 12431 55
= 12451 12452
spec 11735 51 11736
spec 12453 1364 12454
subst 12430 12433 12274 12450 12455
refl 12319
law 12457
subst 12429 12317 12274 12456 12458
subst 12323 12324 12281 12427 12459
* 12276 1
+ 55 11269
= 12461 12462
spec 10498 3376 10499
spec 12463 12274 12464
subst 12279 12319 12281 12460 12465
subst 12279 12281 12268 12316 12466
* 12273 474
* 12276 12257
= 12469 12461
= 12257 1
+ 1364 51
+ 1 4268
= 12293 12473
spec 15 1364 1902
spec 12474 51 12475
s 1364
+ 4268 51
= 1 12478
= 12478 1
+ 1364 0
s 12481
+ 4268 0
s 12483
= 12484 193
add0 1364
law 12486
refl 12482
law 12488
subst 12485 12481 1364 12487 12489
addS 1364 0
law 12491
subst 12480 12482 12477 12490 12492
refl 12472
law 12494
subst 12479 12472 12477 12493 12495
= 12257 193
refl 474
law 12498
subst 12497 70 1364 12384 12499
subst 12471 12477 12472 12496 12500
subst 12471 12472 12274 12476 12501
refl 12468
law 12503
subst 12470 474 12274 12502 12504
* 1 12257
= 12270 12506
= 12269 1
+ 3376 51
spec 12331 51 12332
s 3376
+ 3609 51
= 1 12512
= 12512 1
+ 3376 0
s 12515
+ 3609 0
s 12517
= 12518 193
add0 3376
law 12520
refl 12516
law 12522
subst 12519 12515 3376 12521 12523
addS 3376 0
law 12525
subst 12514 12516 12511 12524 12526
refl 12509
law 12528
subst 12513 12509 12511 12527 12529
= 12269 193
spec 12382 5 12383
refl 479
law 12533
subst 12531 69 3376 12532 12534
subst 12508 12511 12509 12530 12535
subst 12508 12509 12273 12510 12536
refl 480
law 12538
subst 12507 479 12273 12537 12539
subst 12272 12468 12275 12505 12540
subst 12272 12275 12268 12467 12541
subst 12271 480 12268 12542 12539
+ 12267 51
+ 4268 3609
+ 12282 12545
+ 12546 51
= 12547 1
+ 51 12266
+ 12265 12549
+ 12282 304
+ 51 12291
= 12551 12552
* 17 10962
+ 12554 8
+ 12554 1
+ 5 12556
= 12555 12557
all 12558
spec 34 12265 1902
spec 12559 51 12560
spec 12553 12266 12561
+ 12266 51
+ 12265 12563
+ 12545 51
+ 12282 12565
= 12566 12291
= 12565 1
+ 1364 12273
+ 4268 304
= 12570 12308
spec 12300 51 12301
spec 12571 3376 12572
+ 1364 12509
+ 4268 12512
= 12575 12293
refl 12574
law 12577
subst 12576 12509 12273 12510 12578
+ 12545 1
+ 4268 12329
= 12580 12581
+ 4247 5
+ 12583 1
= 12584 12296
all 12585
spec 23 1364 1902
spec 12586 3376 12587
spec 12582 51 12588
subst 12568 12574 12569 12579 12589
subst 12568 12569 12549 12573 12590
refl 12564
law 12592
subst 12567 12563 12549 12591 12593
+ 12546 1
+ 12282 12580
= 12595 12596
+ 12554 5
+ 12598 1
= 12599 12555
all 12600
spec 23 12265 1902
spec 12601 12266 12602
spec 12597 51 12603
subst 12548 12564 12550 12594 12604
subst 12548 12550 12268 12562 12605
s 12267
= 1 12547
+ 12267 0
s 12609
+ 12546 0
s 12611
= 12612 193
add0 12267
law 12614
refl 12610
law 12616
subst 12613 12609 12267 12615 12617
addS 12267 0
law 12619
subst 12548 12610 12607 12618 12620
refl 12544
law 12622
subst 12608 12544 12607 12621 12623
= 12261 193
= 12260 1
* 1 3376
+ 12627 5
+ 1 12628
* 17 12629
* 5 3609
+ 12631 17
+ 5 12632
* 112 12633
= 12634 1
* 17 12628
+ 70 12636
* 112 12632
+ 148 12638
= 12639 1
+ 1364 12636
+ 4268 12638
= 12642 12293
= 12638 1
* 17 12627
+ 12645 69
* 112 12631
+ 12647 421
= 12648 1
+ 12265 69
+ 12282 421
= 12651 12291
refl 12650
law 12653
subst 12652 69 3376 12532 12654
+ 1 421
= 12648 12656
= 12647 1
* 17 3376
* 1 12659
* 5 11631
= 12661 59
= 11631 1
* 3376 17
spec 12398 17 12399
* 69 17
= 11637 1043
refl 12666
law 12668
subst 12667 69 3376 12532 12669
= 1 11637
* 112 70
= 1220 12672
spec 11181 5 11182
spec 12673 17 12674
subst 12671 12666 12659 12675 12669
subst 12663 12666 12664 12670 12676
subst 12663 12664 12264 12665 12677
refl 12660
law 12679
subst 12662 12659 12264 12678 12680
* 1364 3376
spec 12376 3376 12377
* 70 3376
* 148 3609
= 12685 10939
refl 12684
law 12687
subst 12686 70 1364 12384 12688
= 1 12685
spec 4275 3376 12389
subst 12690 12684 12645 12691 12688
subst 12658 12684 12682 12689 12692
subst 12658 12682 12660 12683 12693
subst 12658 12660 12265 12681 12694
refl 12646
law 12696
subst 12657 12645 12265 12695 12697
subst 12649 12650 12280 12655 12698
+ 12631 1
* 112 12700
+ 12647 326
= 12701 12702
spec 11151 12627 11152
spec 12703 5 12704
subst 12644 12646 12280 12699 12705
refl 12641
law 12707
subst 12643 12636 12280 12706 12708
+ 1 12638
= 12639 12710
refl 12637
law 12712
subst 12711 70 1364 12384 12713
subst 12640 12641 12286 12709 12714
spec 11151 1 11152
spec 10346 12628 12716
subst 12635 12637 12286 12715 12717
subst 12635 12286 12267 12303 12718
= 12260 326
= 12259 1
+ 12628 1
+ 12632 5
= 12723 1
+ 12627 13
+ 12631 8
+ 5 12700
= 12726 12727
* 17 4256
+ 12729 8
+ 12729 1
+ 5 12731
= 12730 12732
all 12733
spec 34 12627 1902
spec 12734 1 12735
spec 12728 5 12736
+ 12627 8
+ 12631 18
= 12739 12700
refl 12738
law 12741
subst 12740 8 13 10536 12742
+ 12632 1
+ 12631 25
= 12744 12745
+ 12729 5
+ 12747 1
= 12748 12730
all 12749
spec 23 12627 1902
spec 12750 5 12751
spec 12746 1 12752
subst 12724 12738 12725 12743 12753
subst 12724 12725 12629 12737 12754
= 12259 13
= 12258 1
* 5 12274
* 17 12277
= 12759 1
+ 5 12627
spec 9669 12627 9670
* 5 1364
+ 10330 12763
* 17 4268
+ 10333 12765
= 12766 1
+ 5 12763
+ 17 12765
= 12769 25
= 12765 1
* 64 17
spec 11251 17 11252
* 59 17
* 69 112
= 12775 1043
refl 12774
law 12777
subst 12776 59 64 12357 12778
= 1 12775
spec 84 17 12362
subst 12780 12774 12763 12781 12778
subst 12771 12774 12772 12779 12782
subst 12771 12772 12627 12773 12783
refl 12768
law 12785
subst 12770 12763 12627 12784 12786
+ 1 12765
= 12766 12788
refl 12764
law 12790
subst 12789 10330 5 4920 12791
subst 12767 12768 12761 12787 12792
spec 10362 1364 10363
subst 12760 12764 12761 12793 12794
subst 12760 12761 12628 12762 12795
= 12258 70
refl 475
law 12798
subst 12797 474 12274 12502 12799
subst 12757 12758 12628 12796 12800
refl 476
law 12802
subst 12756 475 12628 12801 12803
subst 12721 12722 12629 12755 12804
refl 477
law 12806
subst 12720 476 12629 12805 12807
subst 12626 12630 12267 12719 12808
refl 478
law 12810
subst 12625 477 12267 12809 12811
subst 12262 12607 12544 12624 12812
subst 12262 12544 12268 12606 12813
subst 12262 12268 480 12543 12814
gen 12815
gen 12816
gen 12817
mp 484 12256 12818
intro 12819
* 6952 5
* 7576 1
s 12822
= 12821 12823
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
= 58 267
imp 12831 89
all 12832
spec 8370 193 1902
spec 308 1 1902
mp 308 12834 12835
= 113 127
imp 12837 89
all 12838
imp 12839 89
imp 707 186
imp 8221 12841
spec 11912 17 11913
spec 12842 112 12843
+ 193 5
= 12845 17
spec 493 5 1902
+ 6 17
= 12848 1
+ 51 13
+ 168 5
= 1 12851
= 12851 1
+ 5197 5
= 12854 1
+ 51 18
= 12856 304
refl 11766
law 12858
subst 12857 8 13 10536 12859
+ 5197 1
+ 51 25
= 12861 12862
spec 12312 5 12313
spec 12863 1 12864
subst 12855 11766 12850 12860 12865
= 12851 13
= 168 1
+ 5 51
spec 9669 51 9670
= 1 5225
= 5225 1
+ 5 0
s 12873
= 5233 193
add0 5
law 12876
refl 12874
law 12878
subst 12875 12873 5 12877 12879
addS 5 0
law 12881
subst 12872 12874 6 12880 12882
refl 12869
law 12884
subst 12871 12869 6 12883 12885
subst 12868 12869 10494 12870 12886
refl 7
law 12888
subst 12867 6 10494 12887 12889
subst 12853 12310 12850 12866 12890
subst 12852 7 12850 12891 12889
+ 304 5
spec 12312 1 12313
spec 12311 5 12894
= 12848 42
= 6 1
+ 1 51
spec 15 1 1902
spec 14 51 12899
= 1 12869
= 12869 1
+ 1 0
s 12903
= 12874 193
add0 1
law 12906
refl 12904
law 12908
subst 12905 12903 1 12907 12909
addS 1 0
law 12911
subst 12902 12904 193 12910 12912
refl 12898
law 12914
subst 12901 12898 193 12913 12915
subst 12897 12898 304 12900 12916
refl 12845
law 12918
subst 12896 193 304 12917 12919
subst 12849 12893 12850 12895 12920
subst 12849 12850 7 12892 12921
subst 12849 7 17 1902 12922
mp 12846 12847 12923
intro 12924
mp 495 12844 12925
mp 12840 12926 1902
mp 9691 12836 12927
* 8520 5
s 12179
= 12929 12930
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
* 6952 1
* 6951 6951
* 6951 12939
s 12940
= 12938 12941
imp 12942 89
all 12943
= 304 6951
imp 12945 89
all 12946
imp 12947 89
spec 419 452 1902
= 304 640
imp 12950 89
all 12951
imp 12952 89
imp 317 12953
imp 9853 12954
spec 324 168 1902
spec 12955 267 12956
mp 9849 12957 9884
mp 8417 12958 1902
mp 12948 12949 12959
* 635 762
s 12961
* 12962 5
s 12164
= 12963 12964
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
* 633 17
* 633 8519
* 12972 12973
+ 12974 5
* 8520 12975
= 12976 12930
imp 12977 89
all 12978
imp 12979 89
* 371 6951
* 4485 12981
+ 12982 1
spec 12969 12983 1902
* 6952 12983
* 7576 12982
s 12986
= 12985 12987
spec 12978 12982 1902
= 12976 1
* 6952 12982
+ 12991 12938
* 8520 12974
+ 12993 12929
= 12994 1
+ 12991 12941
* 8519 8519
* 8519 12997
s 12998
+ 12993 12999
= 13000 1
* 585 12982
s 13002
+ 12991 13003
* 7514 12974
s 13005
+ 12993 13006
= 13007 1
+ 6952 585
* 13009 12982
s 13010
+ 8520 7514
* 13012 12974
s 13013
* 1 12974
s 13015
= 13014 13016
= 1 7605
= 7605 1
+ 371 168
* 13020 584
s 13021
+ 633 371
* 13023 591
s 13024
= 13025 1
+ 6951 585
s 13027
= 1 13012
+ 8520 1
+ 8519 1
s 13031
= 13030 13032
spec 11 6951 1902
spec 13033 585 13034
refl 13009
law 13036
subst 13029 13009 13028 13035 13037
= 13025 193
* 13023 1
+ 643 376
= 13040 13041
+ 635 5
* 13043 1
+ 9119 59
= 13044 13045
all 13046
spec 80 371 1902
spec 13047 168 13048
spec 13042 584 13049
refl 13022
law 13051
subst 13039 13021 13027 13050 13052
subst 13026 13028 13009 13038 13053
s 5029
= 7605 13055
+ 371 17
s 13057
= 1 13023
addS 371 17
law 13060
refl 13020
law 13062
subst 13059 13020 13058 13061 13063
= 635 193
+ 633 112
= 1 13066
refl 13057
law 13068
subst 13067 13057 127 1902 13069
refl 633
law 13071
subst 13065 127 13057 13070 13072
subst 10505 13058 13020 13064 13073
refl 7576
law 13075
subst 13056 633 13020 13074 13076
subst 13019 13022 13009 13054 13077
subst 13018 7576 13009 13078 13076
refl 13011
law 13080
subst 13017 13009 7576 13079 13081
+ 12991 13002
s 13083
+ 12993 13005
s 13085
= 13086 193
= 1 13013
* 13012 1
* 8520 1
* 7514 1
+ 13090 13091
= 13089 13092
+ 12962 5
* 13094 1
* 12962 1
+ 13096 59
= 13095 13097
all 13098
spec 80 6952 1902
spec 13099 585 13100
spec 13093 12982 13101
refl 13010
law 13103
subst 13088 13010 13083 13102 13104
refl 13084
law 13106
subst 13087 13083 13010 13105 13107
addS 12991 13002
law 13109
subst 13008 13084 13011 13108 13110
subst 13008 13011 12987 13082 13111
+ 12993 193
= 13000 13113
= 1 13005
= 13005 1
* 168 4485
* 584 12981
* 13117 13118
* 591 12973
* 1 13120
= 13121 12998
* 371 12972
= 1 13123
= 13123 1
* 168 5
* 371 13126
* 371 17
* 633 13128
= 13129 643
refl 13127
law 13131
subst 13130 13126 584 1902 13132
+ 12631 4268
+ 3376 13134
+ 5 13135
= 1 13129
= 13129 1
+ 5 3376
* 5199 13139
* 5255 10943
= 13141 1
+ 13139 13134
+ 10943 1
+ 17 12329
= 13144 13145
spec 10237 3376 10238
spec 13146 13134 13147
* 51 13139
* 112 13139
+ 13149 13150
* 51 10943
* 127 10943
+ 13152 13153
= 13154 1
+ 13139 13150
+ 10943 13153
= 13157 13144
= 13153 1
+ 4268 12631
+ 1 4247
= 12297 13161
spec 15 4268 1902
spec 13162 12631 13163
* 112 3376
+ 148 13165
* 127 3609
+ 146 13167
= 13168 1
+ 4268 13165
+ 4247 13167
= 13171 12297
= 13167 1
* 5 421
* 17 4245
= 13175 70
refl 13174
law 13177
subst 13176 421 3609 11338 13178
* 4268 17
spec 4272 17 4278
* 148 17
* 146 112
= 13183 1043
refl 13182
law 13185
subst 13184 148 4268 4284 13186
= 1 13183
spec 4290 17 4297
subst 13188 13182 13165 13189 13186
subst 13173 13182 13180 13187 13190
subst 13173 13180 13174 13181 13191
subst 13173 13174 12631 13179 13192
refl 13170
law 13194
subst 13172 13165 12631 13193 13195
+ 1 13167
= 13168 13197
refl 13166
law 13199
subst 13198 148 4268 4284 13200
subst 13169 13170 13160 13196 13201
* 127 25
+ 146 1413
= 13203 13204
* 267 8
+ 4291 1268
= 13206 13207
all 13208
spec 74 112 1902
spec 13209 5 13210
spec 13205 3376 13211
subst 13159 13166 13160 13202 13212
subst 13159 13160 13134 13164 13213
refl 13156
law 13215
subst 13158 13150 13134 13214 13216
+ 1 13153
= 13154 13218
= 13152 1
* 51 3376
+ 233 13221
+ 5962 11710
= 13223 1
+ 5 13221
+ 17 11710
= 13226 25
spec 56 3376 1902
refl 13225
law 13229
subst 13227 13221 3376 13228 13230
+ 1 11710
= 13223 13232
refl 13222
law 13234
subst 13233 233 5 11724 13235
subst 13224 13225 13139 13231 13236
spec 11731 3376 11737
subst 13220 13222 13139 13237 13238
refl 13151
law 13240
subst 13219 13149 13139 13239 13241
subst 13155 13156 13143 13217 13242
spec 11831 13139 11832
subst 13142 13151 13143 13243 13244
subst 13142 13143 13136 13148 13245
* 5199 13126
* 5255 13128
= 13248 11829
= 13128 1
* 5197 5
* 5199 17
= 13252 1
+ 233 69
+ 5962 421
= 13255 1
+ 5 69
+ 17 421
= 13258 25
refl 13257
law 13260
subst 13259 69 3376 12532 13261
= 13255 12656
refl 13254
law 13264
subst 13263 233 5 11724 13265
subst 13256 13257 13139 13262 13266
= 11811 11814
spec 10498 17 10499
spec 13268 5 13269
subst 13253 13254 13139 13267 13270
= 13128 1364
refl 13126
law 13273
subst 13272 168 5197 5245 13274
subst 13250 13251 13139 13271 13275
refl 13247
law 13277
subst 13249 13126 13139 13276 13278
* 1 13128
= 13129 13280
subst 13281 371 5199 11312 13132
subst 13138 13247 13140 13279 13282
subst 13138 13140 13136 13246 13283
subst 13137 13127 13136 13284 13132
+ 5 4268
* 5197 13286
+ 17 4247
* 5199 13288
= 13289 1
+ 3376 12631
+ 13286 13291
+ 3609 12729
+ 13288 13293
= 13294 1
+ 4268 13291
+ 5 13296
+ 4247 13293
+ 17 13298
= 13299 25
= 13298 1
+ 3376 13160
+ 4247 12729
+ 3609 13303
= 13304 12329
refl 13302
law 13306
subst 13305 13160 13134 13164 13307
+ 4247 12329
+ 3609 12297
= 13309 13310
+ 869 8
+ 869 1
+ 5 13313
= 13312 13314
all 13315
spec 34 4268 1902
spec 13316 3376 13317
spec 13311 12631 13318
subst 13301 13302 13135 13308 13319
refl 13297
law 13321
subst 13300 13296 13135 13320 13322
+ 13288 1
+ 17 12297
= 13324 13325
spec 10237 4268 10238
spec 13326 13291 13327
subst 13295 13297 13136 13323 13328
* 51 13286
* 17 13286
+ 13330 13331
* 51 13288
* 112 13288
+ 13333 13334
= 13335 1
+ 13286 13331
+ 13288 13334
= 13338 13324
= 13334 1
+ 69 12765
* 112 4247
+ 421 13342
= 13343 1
+ 3376 12765
+ 3609 13342
= 13346 12329
= 13342 1
* 3376 112
spec 12398 112 12399
* 421 127
= 13351 2129
refl 12775
law 13353
subst 13352 69 3376 12532 13354
= 1 13351
spec 12673 112 12674
subst 13356 12775 12765 13357 13354
subst 13348 12775 13349 13355 13358
subst 13348 13349 12631 13350 13359
refl 13345
law 13361
subst 13347 12765 12631 13360 13362
+ 1 13342
= 13343 13364
refl 13341
law 13366
subst 13365 69 3376 12532 13367
subst 13344 13345 13291 13363 13368
* 112 25
+ 421 326
= 13370 13371
spec 11151 5 11152
spec 13372 4268 13373
subst 13340 13341 13291 13369 13374
refl 13337
law 13376
subst 13339 13331 13291 13375 13377
+ 1 13334
= 13335 13379
= 13333 1
+ 233 12434
* 51 4247
+ 5962 13383
= 13384 1
+ 5 12434
+ 17 13383
= 13387 25
spec 56 4268 1902
refl 13386
law 13390
subst 13388 12434 4268 13389 13391
+ 1 13383
= 13384 13393
refl 13382
law 13395
subst 13394 233 5 11724 13396
subst 13385 13386 13286 13392 13397
spec 11731 4268 11737
subst 13381 13382 13286 13398 13399
refl 13332
law 13401
subst 13380 13330 13286 13400 13402
subst 13336 13337 13292 13378 13403
spec 13268 13286 13269
subst 13290 13332 13292 13404 13405
subst 13290 13292 13136 13329 13406
* 5197 4485
* 5199 12972
= 13409 11811
= 12972 1
* 5199 5
* 5255 17
= 13413 1
+ 233 148
+ 5962 146
= 13416 1
+ 5 148
+ 17 146
= 13419 25
refl 13418
law 13421
subst 13420 148 4268 4284 13422
+ 1 146
= 13416 13424
refl 13415
law 13426
subst 13425 233 5 11724 13427
subst 13417 13418 13286 13423 13428
spec 11831 5 11832
subst 13414 13415 13286 13429 13430
= 12972 1364
refl 4485
law 13433
subst 13432 371 5199 11312 13434
subst 13411 13412 13286 13431 13435
refl 13408
law 13437
subst 13410 4485 13286 13436 13438
* 1 12972
= 13123 13440
refl 13117
law 13442
subst 13441 168 5197 5245 13443
subst 13125 13408 13287 13439 13444
subst 13125 13287 13136 13407 13445
subst 13125 13136 13127 13285 13446
subst 13125 13127 6951 13133 13447
subst 13124 13117 6951 13448 13443
* 8519 1
= 13450 12998
= 1 13120
= 13120 1
* 584 371
* 13454 6951
* 591 633
* 13456 8519
* 1 8519
= 13457 13458
= 1847 5029
spec 66 584 1902
spec 13460 371 13461
refl 13455
law 13463
subst 13459 13454 6951 13462 13464
= 1 13457
* 13456 1
* 591 643
= 13467 13468
* 762 5
* 13470 1
* 762 59
= 13471 13472
all 13473
spec 86 584 1902
spec 13474 371 13475
spec 13469 6951 13476
subst 13466 13455 13118 13477 13464
subst 13453 13455 12939 13465 13478
refl 13118
law 13480
subst 13452 13118 12939 13479 13481
refl 12940
law 13483
subst 13451 12939 13118 13482 13484
subst 13122 6951 13117 13449 13485
* 12972 1
* 7514 13487
* 13123 1847
= 13488 13489
* 7560 59
* 640 2141
= 13491 13492
all 13493
* 5876 59
* 1016 70
= 13495 13496
all 13497
all 13498
spec 427 168 1902
spec 13499 584 13500
spec 13494 4485 13501
spec 13490 12981 13502
subst 13116 13119 12940 13486 13503
refl 13002
law 13505
subst 13115 13002 12940 13504 13506
refl 12996
law 13508
subst 13114 12940 13002 13507 13509
subst 13001 13004 12987 13112 13510
+ 12993 1
= 12994 13512
refl 12992
law 13514
subst 13513 12938 12941 1902 13515
subst 12995 12996 12987 13511 13516
+ 12974 1
* 8520 13518
+ 12993 13090
= 13519 13520
* 12962 8
+ 12963 13096
= 13522 13523
all 13524
spec 74 6952 1902
spec 13525 12982 13526
spec 13521 1 13527
subst 12990 12992 12987 13517 13528
mp 12988 12989 13529
intro 13530
mp 12980 12984 13531
intro 13532
mp 12971 1902 13533
intro 13534
gen 13535
mp 12944 12960 13536
intro 13537
dne 13538
mp 12937 1902 13539
intro 13540
gen 13541
mp 12833 12928 13542
intro 13543
dne 13544
mp 12830 1902 13545
intro 13546
gen 13547
mp 450 1902 13548
intro 13549
dne 13550
intro 13551
intro 13552
intro 13553
intro 13554
gen 13555
gen 13556
gen 13557
gen 13558
mp 473 12820 13559
intro 13560
* 4245 69
= 13562 1
* 112 83
* 112 69
* 127 13565
= 13566 1
* 112 11250
* 146 148
= 1 13569
spec 4290 70 4297
refl 423
law 13572
subst 13570 423 13568 13571 13573
= 13566 1413
= 13565 1
* 17 148
= 1 13577
= 13577 1
= 13577 70
refl 11250
law 13581
subst 13580 70 1364 12384 13582
subst 13579 12763 12627 12784 13583
subst 13578 11250 12627 13584 13582
* 17 64
= 13165 1
* 1 69
= 13174 59
refl 13588
law 13590
subst 13589 69 3376 12532 13591
* 1364 5
spec 12376 5 12377
* 70 5
= 13182 1364
refl 13595
law 13597
subst 13596 70 1364 12384 13598
= 1 13182
spec 4275 5 12389
subst 13600 13595 13586 13601 13598
subst 13587 13595 13593 13599 13602
subst 13587 13593 13588 13594 13603
subst 13587 13588 12627 13592 13604
= 13565 326
refl 83
law 13607
subst 13606 59 64 12357 13608
subst 13576 13586 12627 13605 13609
subst 13576 12627 11250 13585 13610
refl 13564
law 13612
subst 13575 83 11250 13611 13613
subst 13567 13568 423 13574 13614
spec 11646 59 11647
subst 13563 13564 423 13615 13616
gen 13617
gen 13618
gen 13619
gen 13620
mp 428 13561 13621
intro 13622
spec 410 1 1902
mp 317 13624 1902
* 168 1
* 17 12263
s 13627
= 13626 13628
imp 13629 89
all 13630
imp 13631 89
s 59
* 6 13633
= 13634 414
spec 13630 13633 1902
s 64
* 193 13637
* 1 1
* 1 13639
s 13640
= 13638 13641
subst 2910 5 193 1902 2993
* 6 5
s 13644
* 7193 13645
= 13646 1
+ 13639 13640
+ 13639 13648
+ 13639 13649
+ 1 13650
+ 1 13651
+ 1 13652
+ 51 13653
+ 51 13654
* 193 193
* 193 13656
s 13657
* 6 6
* 6 13659
s 13660
= 1 13661
= 13661 1
+ 13654 51
+ 412 413
+ 412 13665
+ 412 13666
+ 5 13667
+ 5 13668
+ 5 13669
+ 51 13670
+ 13671 51
= 13672 1
+ 13653 51
+ 51 13674
+ 13670 51
+ 51 13676
= 13677 304
= 13676 1
+ 51 13652
+ 1 13680
spec 11767 13652 11769
+ 13652 51
+ 1 13683
+ 13669 51
+ 5 13685
= 13686 8
= 13685 1
+ 51 13651
+ 1 13689
spec 11767 13651 11769
+ 13651 51
+ 1 13692
+ 13668 51
+ 5 13694
= 13695 8
= 13694 1
+ 51 13650
+ 1 13698
spec 11767 13650 11769
+ 13650 51
+ 1 13701
+ 13667 51
+ 5 13703
= 13704 8
= 13703 1
+ 51 13649
+ 13639 13707
+ 412 304
+ 412 1
+ 51 13710
= 13709 13711
+ 12263 8
+ 12263 1
+ 5 13714
= 13713 13715
all 13716
spec 34 13639 1902
spec 13717 51 13718
spec 13712 13649 13719
+ 13649 51
+ 13639 13721
+ 13666 51
+ 412 13723
= 13724 13710
= 13723 1
+ 51 13648
+ 13639 13727
spec 13712 13648 13719
+ 13648 51
+ 13639 13730
+ 13665 51
+ 412 13732
= 13733 13710
= 13732 1
+ 51 13640
+ 13639 13736
spec 13712 13640 13719
+ 13640 51
+ 13639 13739
+ 413 51
+ 412 13741
= 13742 13710
+ 413 1
+ 1 413
= 13744 13745
spec 15 13640 1902
spec 13746 51 13747
refl 13740
law 13749
subst 13743 13739 13736 13748 13750
+ 13665 1
+ 412 13744
= 13752 13753
+ 12263 5
+ 13755 1
= 13756 13713
all 13757
spec 23 13639 1902
spec 13758 13640 13759
spec 13754 51 13760
subst 13735 13740 13737 13751 13761
subst 13735 13737 13727 13738 13762
refl 13731
law 13764
subst 13734 13730 13727 13763 13765
+ 13666 1
+ 412 13752
= 13767 13768
spec 13758 13648 13759
spec 13769 51 13770
subst 13726 13731 13728 13766 13771
subst 13726 13728 13707 13729 13772
refl 13722
law 13774
subst 13725 13721 13707 13773 13775
+ 13667 1
+ 412 13767
= 13777 13778
spec 13758 13649 13759
spec 13779 51 13780
subst 13706 13722 13708 13776 13781
subst 13706 13708 13698 13720 13782
refl 13702
law 13784
subst 13705 13701 13698 13783 13785
+ 13668 1
+ 5 13777
= 13787 13788
spec 22 13650 10279
spec 13789 51 13790
subst 13697 13702 13699 13786 13791
subst 13697 13699 13689 13700 13792
refl 13693
law 13794
subst 13696 13692 13689 13793 13795
+ 13669 1
+ 5 13787
= 13797 13798
spec 22 13651 10279
spec 13799 51 13800
subst 13688 13693 13690 13796 13801
subst 13688 13690 13680 13691 13802
refl 13684
law 13804
subst 13687 13683 13680 13803 13805
+ 13670 1
+ 5 13797
= 13807 13808
spec 22 13652 10279
spec 13809 51 13810
subst 13679 13684 13681 13806 13811
subst 13679 13681 13654 13682 13812
refl 13675
law 13814
subst 13678 13674 13654 13813 13815
+ 13671 1
+ 51 13807
= 13817 13818
spec 12312 13653 12313
spec 13819 51 13820
subst 13673 13675 13655 13816 13821
s 13654
= 1 13672
+ 13654 0
s 13825
+ 13671 0
s 13827
= 13828 193
add0 13654
law 13830
refl 13826
law 13832
subst 13829 13825 13654 13831 13833
addS 13654 0
law 13835
subst 13673 13826 13823 13834 13836
refl 13664
law 13838
subst 13824 13664 13823 13837 13839
= 13661 193
= 13660 1
+ 1 13639
+ 1 13843
+ 51 13844
* 304 13845
+ 5 412
+ 5 13847
+ 51 13848
* 10494 13849
= 13850 1
+ 1 13649
+ 13845 13852
+ 5 13666
+ 13849 13854
= 13855 1
+ 13844 13852
+ 51 13857
+ 13848 13854
+ 51 13859
= 13860 304
= 13859 1
+ 13843 13852
+ 1 13863
+ 13847 13854
+ 5 13865
= 13866 8
= 13865 1
+ 13639 13852
+ 1 13869
+ 412 13854
+ 5 13871
= 13872 8
+ 412 8
+ 5 13710
= 13874 13875
spec 13717 1 13718
spec 13876 13649 13877
refl 13870
law 13879
subst 13873 13869 13651 13878 13880
+ 13847 1
= 13882 13875
spec 22 13639 10279
spec 13883 13852 13884
subst 13868 13870 13652 13881 13885
refl 13864
law 13887
subst 13867 13863 13652 13886 13888
+ 13848 1
+ 5 13882
= 13890 13891
spec 22 13843 10279
spec 13892 13852 13893
subst 13862 13864 13653 13889 13894
refl 13858
law 13896
subst 13861 13857 13653 13895 13897
+ 13849 1
+ 51 13890
= 13899 13900
spec 12312 13844 12313
spec 13901 13852 13902
subst 13856 13858 13654 13898 13903
* 51 13845
* 1 13845
+ 13905 13906
* 51 13849
* 5 13849
+ 13908 13909
= 13910 1
+ 13845 13906
+ 13849 13909
= 13913 13899
= 13909 1
* 1 13844
+ 52 13916
* 5 13848
+ 10330 13918
= 13919 1
+ 1 13916
+ 5 13918
= 13922 8
= 13918 1
* 1 13843
+ 13639 13925
* 5 13847
+ 412 13927
= 13928 13710
* 5 8
+ 412 59
= 13930 13931
spec 73 1 10383
spec 13932 13639 13933
refl 13926
law 13935
subst 13929 13925 13648 13934 13936
spec 13932 13843 13933
subst 13924 13926 13649 13937 13938
refl 13921
law 13940
subst 13923 13916 13649 13939 13941
+ 1 13918
= 13919 13943
refl 13917
law 13945
subst 13944 52 1 10391 13946
subst 13920 13921 13852 13942 13947
spec 10398 13844 10399
subst 13915 13917 13852 13948 13949
refl 13912
law 13951
subst 13914 13906 13852 13950 13952
+ 1 13909
= 13910 13954
= 13908 1
* 51 13844
+ 12431 13957
* 51 13848
+ 12431 13959
= 13960 1
+ 51 13957
+ 51 13959
= 13963 304
= 13959 1
* 51 13843
+ 55 13966
* 51 13847
+ 233 13968
= 13969 1
+ 1 13966
+ 5 13968
= 13972 8
= 13968 1
* 51 13639
+ 55 13975
* 51 412
+ 233 13977
= 13978 1
+ 1 13975
+ 5 13977
= 13981 8
spec 56 13639 1902
refl 13980
law 13984
subst 13982 13975 13639 13983 13985
+ 1 13977
= 13978 13987
refl 13976
law 13989
subst 13988 55 1 10869 13990
subst 13979 13980 13843 13986 13991
spec 11735 1 11736
spec 11734 13639 13993
subst 13974 13976 13843 13992 13994
refl 13971
law 13996
subst 13973 13966 13843 13995 13997
+ 1 13968
= 13969 13999
refl 13967
law 14001
subst 14000 55 1 10869 14002
subst 13970 13971 13844 13998 14003
spec 11734 13843 13993
subst 13965 13967 13844 14004 14005
refl 13962
law 14007
subst 13964 13957 13844 14006 14008
+ 1 13959
= 13960 14010
refl 13958
law 14012
subst 14011 12431 51 12446 14013
subst 13961 13962 13845 14009 14014
spec 12453 13844 12454
subst 13956 13958 13845 14015 14016
refl 13907
law 14018
subst 13955 13905 13845 14017 14019
subst 13911 13912 13853 13953 14020
spec 10498 1 10499
spec 10497 13845 14022
subst 13851 13907 13853 14021 14023
subst 13851 13853 13654 13904 14024
* 304 13656
* 10494 13659
= 14027 10495
= 13659 1
* 304 304
* 10494 10494
= 14031 1
+ 304 13843
spec 12311 13843 12894
* 1 304
+ 12451 14035
* 51 10494
* 5 10494
+ 14037 14038
= 14039 1
+ 304 14035
+ 10494 14038
= 14042 12310
= 14038 1
+ 52 13639
+ 10330 412
+ 1 412
= 14046 14047
refl 14045
law 14049
subst 14048 52 1 10391 14050
spec 10398 1 10399
subst 14044 14045 13843 14051 14052
refl 14041
law 14054
subst 14043 14035 13843 14053 14055
+ 1 14038
= 14039 14057
= 14037 1
+ 12431 233
= 14060 1
+ 51 55
+ 51 233
= 14063 304
refl 14062
law 14065
subst 14064 55 1 10869 14066
+ 1 233
= 14060 14068
refl 12452
law 14070
subst 14069 12431 51 12446 14071
subst 14061 14062 304 14067 14072
spec 12453 1 12454
subst 14059 12452 304 14073 14074
refl 14036
law 14076
subst 14058 12451 304 14075 14077
subst 14040 14041 14033 14056 14078
spec 10497 304 14022
subst 14032 14036 14033 14079 14080
subst 14032 14033 13845 14034 14081
* 304 193
* 10494 6
= 14084 10495
refl 14083
law 14086
subst 14085 193 304 12917 14087
* 1 6
= 13659 14089
refl 13656
law 14091
subst 14090 193 304 12917 14092
subst 14029 14083 14030 14088 14093
subst 14029 14030 13845 14082 14094
refl 14026
law 14096
subst 14028 13656 13845 14095 14097
* 1 13659
= 13660 14099
refl 13657
law 14101
subst 14100 193 304 12917 14102
subst 13842 14026 13846 14098 14103
subst 13842 13846 13654 14025 14104
refl 13658
law 14106
subst 13841 13657 13654 14105 14107
subst 13663 13823 13664 13840 14108
subst 13663 13664 13655 13822 14109
subst 13662 13658 13655 14110 14107
+ 51 304
+ 51 13843
* 14112 14113
+ 51 10494
+ 51 13847
* 14115 14116
= 14117 1
+ 1 13852
+ 51 14119
+ 14113 14120
+ 5 13854
+ 51 14122
+ 14116 14123
= 14124 1
+ 13843 14120
+ 51 14126
+ 13847 14123
+ 51 14128
= 14129 304
= 14128 1
+ 13639 14120
+ 1 14132
+ 412 14123
+ 5 14134
= 14135 8
= 14134 1
+ 13639 14119
+ 51 14138
+ 412 14122
+ 51 14140
= 14141 304
= 14140 1
spec 13876 13852 13877
subst 14143 13870 13652 13881 14144
refl 14139
law 14146
subst 14142 14138 13652 14145 14147
spec 13712 14119 13719
subst 14137 14139 13680 14148 14149
refl 14133
law 14151
subst 14136 14132 13680 14150 14152
spec 13883 14120 13884
subst 14131 14133 13681 14153 14154
subst 14131 13681 13654 13682 14155
refl 14127
law 14157
subst 14130 14126 13654 14156 14158
+ 14116 1
+ 51 13882
= 14160 14161
spec 12312 13843 12313
spec 14162 14120 14163
subst 14125 14127 13655 14159 14164
* 51 14113
* 304 14113
+ 14166 14167
* 51 14116
* 10494 14116
+ 14169 14170
= 14171 1
+ 14113 14167
+ 14116 14170
= 14174 14160
= 14170 1
+ 1 13648
+ 14113 14177
+ 5 13665
+ 14116 14179
= 14180 1
+ 13843 14177
+ 51 14182
+ 13847 14179
+ 51 14184
= 14185 304
= 14184 1
+ 13639 14177
+ 1 14188
+ 412 14179
+ 5 14190
= 14191 8
spec 13876 13648 13877
refl 14189
law 14194
subst 14192 14188 13852 14193 14195
spec 13883 14177 13884
subst 14187 14189 14119 14196 14197
refl 14183
law 14199
subst 14186 14182 14119 14198 14200
spec 14162 14177 14163
subst 14181 14183 14120 14201 14202
* 1 14113
+ 14166 14204
* 5 14116
+ 14169 14206
= 14207 1
+ 14113 14204
+ 14116 14206
= 14210 14160
= 14206 1
+ 52 13925
+ 10330 13927
= 14214 1
+ 1 13925
+ 5 13927
= 14217 8
refl 14216
law 14219
subst 14218 13925 13648 13934 14220
+ 1 13927
= 14214 14222
refl 14213
law 14224
subst 14223 52 1 10391 14225
subst 14215 14216 14177 14221 14226
spec 10398 13843 10399
subst 14212 14213 14177 14227 14228
refl 14209
law 14230
subst 14211 14204 14177 14229 14231
+ 1 14206
= 14207 14233
= 14169 1
+ 12431 13966
+ 12431 13968
= 14237 1
+ 51 13966
+ 51 13968
= 14240 304
refl 14239
law 14242
subst 14241 13966 13843 13995 14243
= 14237 13999
refl 14236
law 14246
subst 14245 12431 51 12446 14247
subst 14238 14239 14113 14244 14248
spec 12453 13843 12454
subst 14235 14236 14113 14249 14250
refl 14205
law 14252
subst 14234 14166 14113 14251 14253
subst 14208 14209 14178 14232 14254
spec 10497 14113 14022
subst 14176 14205 14178 14255 14256
subst 14176 14178 14120 14203 14257
refl 14173
law 14259
subst 14175 14167 14120 14258 14260
+ 1 14170
= 14171 14262
refl 14168
law 14264
subst 14263 14166 14113 14251 14265
subst 14172 14173 14121 14261 14266
* 14115 1
+ 55 10495
= 14268 14269
spec 10498 304 10499
spec 14270 14113 14271
subst 14118 14168 14121 14267 14272
subst 14118 14121 13655 14165 14273
* 193 1
s 14275
* 14112 14276
* 14115 13645
= 14278 14268
= 13645 1
+ 13843 51
+ 13847 51
= 14282 1
+ 51 13639
+ 1 14284
spec 11767 13639 11769
+ 13639 51
+ 1 14287
+ 412 51
+ 5 14289
= 14290 8
= 13710 14047
spec 15 13639 1902
spec 14292 51 14293
refl 14288
law 14295
subst 14291 14287 14284 14294 14296
spec 13883 51 13884
subst 14283 14288 14285 14297 14298
subst 14283 14285 14113 14286 14299
s 13843
= 1 14282
+ 13843 0
s 14303
+ 13847 0
s 14305
= 14306 193
add0 13843
law 14308
refl 14304
law 14310
subst 14307 14303 13843 14309 14311
addS 13843 0
law 14313
subst 14283 14304 14301 14312 14314
refl 14281
law 14316
subst 14302 14281 14301 14315 14317
= 13645 193
= 13644 1
* 304 1
* 10494 5
= 14322 1
+ 55 13639
+ 233 412
= 14325 14047
refl 14324
law 14327
subst 14326 55 1 10869 14328
spec 10497 1 14022
subst 14323 14324 13843 14329 14330
= 13644 64
refl 14275
law 14333
subst 14332 193 304 12917 14334
subst 14320 14321 13843 14331 14335
refl 14276
law 14337
subst 14319 14275 13843 14336 14338
subst 14280 14301 14281 14318 14339
subst 14280 14281 14113 14300 14340
refl 14277
law 14342
subst 14279 14276 14113 14341 14343
* 1 13645
= 13646 14345
s 193
= 7193 1
+ 304 51
+ 10494 51
= 14350 1
+ 51 12898
+ 51 12869
= 14353 304
refl 14352
law 14355
subst 14354 12898 304 12900 14356
spec 12311 51 12894
subst 14351 14352 14112 14357 14358
s 304
= 1 14350
+ 304 0
s 14362
+ 10494 0
s 14364
= 14365 193
add0 304
law 14367
refl 14363
law 14369
subst 14366 14362 304 14368 14370
addS 304 0
law 14372
subst 14351 14363 14360 14371 14373
refl 14349
law 14375
subst 14361 14349 14360 14374 14376
= 7193 193
refl 14347
law 14379
subst 14378 193 304 12917 14380
subst 14348 14360 14349 14377 14381
subst 14348 14349 14112 14359 14382
* 14347 14276
refl 14384
law 14385
subst 14346 14347 14112 14383 14386
subst 13647 14277 14114 14344 14387
subst 13647 14114 13655 14274 14388
subst 13647 13655 13658 14111 14389
subst 13642 193 5 13643 14390
mp 13635 13636 14391
intro 14392
mp 13632 1902 14393
intro 14394
gen 14395
mp 196 13625 14396
intro 14397
dne 14398
intro 14399
gen 14400
mp 420 13623 14401
intro 14402
spec 198 1 1902
= 0 1
imp 14405 89
imp 317 14406
spec 189 0 1902
spec 14407 1 14408
mp 317 14409 1902
subst 4898 1 0 1902 4918
mp 14405 14410 14411
intro 14412
mp 192 14404 14413
intro 14414
gen 14415
mp 411 14403 14416
intro 14417
imp 398 89
all 14419
= 8913 17
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 688 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
* 193 5
spec 388 14431 1902
spec 14430 17 14432
imp 696 89
all 14434
imp 14435 89
spec 14434 1 1902
imp 8920 696
* 453 1
+ 14439 5
= 14440 584
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
imp 6676 14445
imp 14446 89
imp 14447 6685
all 14448
= 391 591
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 257 14454
imp 14455 89
= 591 259
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
imp 257 14461
imp 14462 89
imp 14456 14463
all 14464
all 14465
spec 402 112 1902
spec 14466 17 14467
spec 14449 5 14468
spec 14438 1 14469
mp 398 14470 1902
mp 266 14437 14471
intro 14472
mp 14436 1902 14473
intro 14474
gen 14475
mp 14420 14433 14476
intro 14477
dne 14478
gen 14479
gen 14480
gen 14481
mp 409 14418 14482
intro 14483
mp 397 1902 9059
intro 14485
dne 14486
mp 257 1902 14487
mp 395 1902 1902
intro 14489
intro 14490
mp 397 1902 14491
intro 14492
dne 14493
spec 536 1 1902
= 1 9072
subst 14496 391 127 1902 9083
subst 3635 391 259 9084 14497
mp 260 14495 14498
intro 14499
mp 538 1902 14500
intro 14501
gen 14502
mp 394 14494 14503
intro 14504
dne 14505
mp 263 14488 14506
intro 14507
intro 14508
gen 14509
gen 14510
gen 14511
gen 14512
mp 403 14484 14513
intro 14514
= 377 168
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 375 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 387 14525
all 14526
= 7 168
imp 14528 89
all 14529
imp 14530 89
+ 13626 5
= 14532 0
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 14531 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
ind 387
+ 58 0
= 14544 0
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
imp 308 14549
imp 14550 89
spec 14540 0 1902
mp 308 1902 12835
* 193 0
+ 14554 0
= 14555 0
spec 14546 0 1902
* 6 0
+ 14558 0
= 14559 1
mul0 193
law 14561
add0 14554
law 14563
subst 14560 14554 0 14562 14564
mp 14556 14557 14565
intro 14566
mp 14548 14553 14567
intro 14568
mp 14551 14552 14569
intro 14570
mp 14542 14543 14571
+ 643 5
= 14573 371
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
imp 11935 14578
imp 14579 89
imp 14580 89
all 14581
imp 14582 89
mp 381 1902 1902
intro 14584
intro 14585
mp 383 1902 14586
intro 14587
dne 14588
+ 9119 5
= 14590 633
imp 14591 89
all 14592
imp 14593 89
imp 14594 89
imp 12022 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
= 6 371
imp 14601 89
= 6890 633
imp 14603 89
all 14604
imp 14605 89
+ 643 168
= 14607 371
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
imp 14606 14612
imp 14613 89
spec 14598 6 1902
imp 12868 89
= 6895 5
imp 14617 89
all 14618
imp 14619 89
imp 14616 14620
imp 6073 14621
spec 210 6 1902
spec 14622 371 14623
mp 8242 14624 1902
mp 14602 14625 1902
mp 14606 1902 14626
+ 376 6
= 14628 168
spec 14609 1 1902
+ 640 168
= 14631 1
s 377
s 9105
= 14634 193
refl 14633
law 14636
subst 14635 377 17 1902 14637
addS 376 5
law 14639
subst 14632 14633 168 14638 14640
mp 14629 14630 14641
intro 14642
mp 14611 14627 14643
intro 14644
mp 14614 14615 14645
intro 14646
mp 14600 1902 14647
intro 14648
+ 643 0
= 14650 371
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
imp 9853 14655
imp 14656 89
spec 14598 0 1902
spec 308 112 1902
mp 9853 1902 14659
* 371 193
+ 14661 0
= 14662 168
spec 14652 193 1902
+ 9546 0
= 14665 1
+ 376 371
= 9387 1
+ 64 1
+ 64 168
= 14669 14670
= 1 633
= 1 168
refl 6
law 14674
subst 14673 6 371 1902 14675
refl 371
law 14677
subst 14672 371 6 14676 14678
+ 58 6
refl 14680
law 14681
subst 14671 6 371 14679 14682
subst 14668 14628 168 14641 14683
mulS 371 1
law 14685
add0 14661
law 14687
subst 14666 14661 14667 14686 14688
subst 14666 14667 168 14684 14689
mp 14663 14664 14690
intro 14691
mp 14654 14660 14692
intro 14693
mp 14657 14658 14694
intro 14695
mp 14600 1902 14696
intro 14697
mp 14602 14649 14698
intro 14699
dne 14700
mp 14600 1902 14701
intro 14702
gen 14703
mp 380 14589 14704
intro 14705
dne 14706
intro 14707
mp 383 1902 9277
intro 14709
dne 14710
mp 375 14708 14711
mp 14583 1902 14712
intro 14713
gen 14714
mp 386 1902 14715
intro 14716
dne 14717
intro 14718
gen 14719
mp 14527 14572 14720
gen 14721
mp 389 14515 14722
intro 14723
= 8 371
imp 14725 89
all 14726
imp 14727 89
imp 14728 356
imp 317 14729
all 14730
imp 14731 360
imp 14732 89
imp 14733 89
imp 317 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 368 14739
all 14740
imp 216 89
all 14742
imp 14743 89
imp 14744 356
imp 317 14745
all 14746
imp 14747 200
imp 14748 89
imp 14749 89
imp 317 14750
imp 14751 89
imp 14752 89
all 14753
imp 14754 89
ind 368
= 59 168
imp 14757 89
all 14758
imp 14759 89
imp 14744 14760
imp 317 14761
all 14762
imp 102 89
imp 14763 14764
imp 14765 89
imp 14766 89
imp 308 14767
imp 14768 89
spec 14753 193 1902
= 304 0
imp 14771 89
all 14772
imp 14773 89
spec 181 0 1902
imp 108 317
imp 313 14776
all 14777
spec 125 51 1902
spec 14778 1 14779
spec 14777 0 14780
mp 317 14781 1902
mp 14744 14782 1902
mp 14774 14775 14783
intro 14784
dne 14785
intro 14786
intro 14787
gen 14788
mp 14763 1902 14789
mp 102 14790 8895
intro 14791
mp 14766 14553 14792
intro 14793
mp 14769 14770 14794
intro 14795
mp 14755 14756 14796
= 8 633
imp 14798 89
all 14799
imp 14800 89
imp 14801 356
imp 317 14802
all 14803
imp 707 89
imp 14804 14805
imp 14806 89
imp 14807 89
imp 317 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
* 5 168
= 304 14814
imp 14815 89
all 14816
imp 14817 89
* 17 371
= 59 14819
imp 14820 89
all 14821
imp 14822 89
imp 14728 14823
imp 317 14824
all 14825
= 113 14814
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 14826 14831
imp 14832 89
imp 14833 89
imp 14818 14834
imp 14835 89
spec 14811 14089 1902
= 304 168
imp 14838 89
all 14839
imp 14840 89
spec 324 1 1902
spec 323 6 14842
mp 317 14843 1902
spec 308 5 1902
mp 14841 14844 14845
mp 14818 1902 14846
imp 14673 89
= 70 112
imp 14849 89
all 14850
imp 14851 89
= 70 148
imp 14853 89
all 14854
imp 14855 89
imp 14852 14856
spec 337 1 1902
spec 336 5 14858
spec 14857 168 14859
imp 436 488
imp 317 14861
spec 14862 1 1902
mp 317 14863 1902
spec 339 17 12145
spec 209 168 9643
mp 14728 14866 1902
mp 14848 14867 1902
mp 375 14865 14868
mp 352 14864 14869
mp 356 14860 14870
mp 14823 1902 14871
intro 14872
= 64 14814
spec 14821 5 1902
= 1364 14819
subst 4898 1 168 1902 4918
* 1 371
= 376 14878
spec 66 168 1902
spec 14879 5 14880
subst 14876 168 1 14877 14881
mp 14874 14875 14882
intro 14883
mp 14823 1902 14884
intro 14885
mp 14848 14873 14886
intro 14887
dne 14888
intro 14889
intro 14890
gen 14891
mp 14826 1902 14892
= 8 14814
imp 14894 89
all 14895
imp 14896 89
spec 8031 1 8032
spec 9798 14089 14898
mp 121 14899 1902
spec 347 1 1902
spec 346 6 14901
mp 14841 14902 14845
mp 14897 14900 14903
mp 14830 14893 14904
intro 14905
mp 14833 14847 14906
intro 14907
mp 14836 14837 14908
intro 14909
intro 14910
mp 121 1902 1902
intro 14912
intro 14913
mp 361 1902 14914
intro 14915
dne 14916
mp 121 14911 14917
intro 14918
mp 359 1902 1902
intro 14920
intro 14921
mp 361 1902 14922
intro 14923
dne 14924
mp 359 14919 14925
intro 14926
mp 362 1902 1902
intro 14928
intro 14929
mp 364 1902 14930
intro 14931
dne 14932
mp 362 14927 14933
intro 14934
mp 364 1902 8199
intro 14936
dne 14937
mp 317 14935 14938
intro 14939
mp 365 14940 1902
mp 14813 1902 14941
intro 14942
gen 14943
mp 367 1902 14944
intro 14945
dne 14946
intro 14947
gen 14948
mp 14741 14797 14949
gen 14950
mp 370 14724 14951
intro 14952
+ 10333 1
= 14954 69
imp 14955 89
all 14956
imp 14957 89
= 25 10333
imp 14959 89
all 14960
imp 14961 89
= 113 11138
imp 14963 89
all 14964
imp 14965 89
+ 11138 1
= 14967 5
imp 14968 89
all 14969
imp 14970 89
imp 14971 121
imp 14966 14972
spec 9799 10330 9800
spec 14973 59 14974
= 5 10330
spec 9650 10330 9651
= 1 10333
refl 10330
law 14979
subst 14978 10330 5 4920 14980
mp 14976 14977 14981
mp 14962 14975 14982
= 14967 148
imp 14984 89
all 14985
imp 14986 89
imp 317 14987
imp 11957 14988
= 147 3624
imp 14990 89
all 14991
imp 14992 89
imp 108 14993
imp 9845 14994
all 14995
+ 4303 1
= 14997 148
imp 14998 89
all 14999
imp 15000 89
imp 108 15001
imp 2617 15002
all 15003
all 15004
spec 157 5 1902
spec 15005 5 15006
spec 14996 51 15007
spec 14989 1 15008
mp 8234 15009 8236
mp 317 15010 1902
mp 14958 14983 15011
intro 15012
gen 15013
gen 15014
mp 348 14953 15015
intro 15016
+ 5225 1
= 15018 12869
imp 15019 89
all 15020
imp 15021 89
= 5280 18
imp 15023 89
all 15024
imp 15025 89
imp 15026 1314
all 15027
spec 166 5 1902
spec 15028 1 15029
spec 164 51 15030
= 169 12869
imp 15032 89
all 15033
imp 15034 89
= 15018 168
imp 15036 89
all 15037
imp 15038 89
+ 5230 1
= 15040 371
imp 15041 89
all 15042
imp 15043 89
= 15040 5
imp 15045 89
all 15046
imp 15047 89
imp 6073 15048
imp 15044 15049
+ 5267 1
= 15051 17
imp 15052 89
all 15053
imp 15054 89
= 15051 5
imp 15056 89
all 15057
imp 15058 89
imp 108 15059
imp 15055 15060
all 15061
spec 125 12869 1902
spec 15062 6 15063
spec 15050 12898 15064
= 12869 6
imp 12872 15048
spec 110 12869 1902
spec 15067 6 15068
subst 14673 6 10494 12887 14675
subst 12872 10494 6 15070 12870
mp 15066 15069 15071
mp 15039 15065 15072
= 7 12869
imp 15074 89
all 15075
imp 15076 89
= 737 168
imp 15078 89
all 15079
imp 15080 89
imp 186 6073
imp 15081 15082
spec 6086 193 6087
spec 15083 12898 15084
mp 173 15085 1902
= 193 12898
imp 12897 186
spec 110 193 1902
spec 15088 12898 15089
subst 12901 12898 304 12900 12915
subst 12897 304 12898 15091 12917
mp 15087 15090 15092
mp 15077 15086 15093
mp 15035 15073 15094
mp 15022 15031 15095
intro 15096
gen 15097
gen 15098
mp 341 15017 15099
intro 15100
= 1413 421
imp 15102 89
all 15103
imp 15104 89
* 112 64
= 15106 69
spec 15103 64 1902
* 127 3376
= 15109 1
* 326 5
* 3624 17
= 15112 1364
refl 15111
law 15114
subst 15113 326 17 1902 15115
= 1 15112
spec 5147 5 5148
subst 15117 15111 15106 15118 15115
subst 15110 15111 69 15116 15119
mp 15107 15108 15120
intro 15121
mp 15105 1902 15122
intro 15123
gen 15124
mp 329 1902 15125
intro 15126
dne 15127
intro 15128
gen 15129
gen 15130
gen 15131
mp 338 15101 15132
intro 15133
+ 12431 1
= 15135 69
imp 15136 89
all 15137
imp 15138 89
= 304 12431
imp 15140 89
all 15141
imp 15142 89
= 15135 5
imp 15144 89
all 15145
imp 15146 89
imp 15147 317
imp 15143 15148
spec 14778 12431 14779
spec 15149 59 15150
= 51 12431
= 51 1
imp 15153 317
spec 110 51 1902
spec 15154 12431 15155
= 1 12431
refl 12431
law 15158
subst 15157 12431 51 12446 15159
mp 15152 15156 15160
mp 15143 15151 15161
= 15135 148
imp 15163 89
all 15164
imp 15165 89
imp 317 15166
imp 565 15167
= 9864 3624
imp 15169 89
all 15170
imp 15171 89
imp 108 15172
imp 432 15173
all 15174
spec 9879 5 9880
spec 15175 51 15176
spec 15168 1 15177
mp 313 15178 1902
mp 317 15179 1902
mp 15139 15162 15180
intro 15181
intro 15182
gen 15183
gen 15184
mp 325 15134 15185
intro 15186
imp 97 308
spec 175 0 1902
spec 15188 1 15189
mp 97 15190 11917
gen 15191
mp 309 15187 15192
intro 15193
= 51 240
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 238 15199
imp 15200 89
= 51 259
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
imp 257 15206
imp 15207 89
s 4263
+ 15209 1
= 15210 273
imp 15211 89
all 15212
imp 15213 89
+ 278 4263
= 51 15215
imp 15216 89
all 15217
imp 15218 89
imp 15219 89
imp 15214 15220
imp 15221 89
imp 15208 15222
imp 251 15223
all 15224
all 15225
imp 15201 89
imp 15226 15227
imp 15228 89
imp 15229 89
imp 15201 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
spec 300 51 1902
s 12431
= 232 15237
imp 15238 89
all 15239
imp 15240 89
* 1 15237
+ 15242 51
= 51 15243
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
imp 15241 15248
imp 15249 89
* 168 51
s 15251
= 7 15252
imp 15253 89
all 15254
imp 15255 89
* 1 15252
+ 15257 5
= 51 15258
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
imp 15256 15263
imp 15264 89
s 4268
+ 15266 1
* 271 51
s 15268
= 15267 15269
imp 15270 89
all 15271
imp 15272 89
* 1 15269
+ 15274 4268
= 51 15275
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
imp 15273 15280
imp 15281 89
imp 15265 15282
imp 251 15283
all 15284
all 15285
imp 15250 89
imp 15286 15287
imp 15288 89
imp 15289 89
imp 15250 15290
imp 15291 89
spec 15233 51 1902
+ 231 0
= 15294 15237
spec 15239 0 1902
= 15294 1
+ 51 51
= 1 15237
= 15237 1
= 1 15298
= 15298 1
+ 51 0
s 15303
= 15304 193
add0 51
law 15306
refl 15304
law 15308
subst 15305 15303 51 15307 15309
addS 51 0
law 15311
subst 15302 15304 231 15310 15312
refl 15298
law 15314
subst 15301 15298 231 15313 15315
= 15237 193
refl 15237
law 15318
subst 15317 12431 51 12446 15319
subst 15300 231 15298 15316 15320
subst 15299 15237 15298 15321 15319
+ 15298 0
add0 15298
law 15324
= 15294 12903
refl 15294
law 15327
subst 15326 231 15298 15316 15328
subst 15297 15323 15298 15325 15329
subst 15297 15298 15237 15322 15330
mp 15295 15296 15331
intro 15332
mp 15241 1902 15333
* 0 15237
+ 15335 51
= 51 15336
spec 15245 0 1902
= 1 15336
= 15336 1
+ 0 51
spec 3 51 1902
= 15336 12898
= 15335 1
* 0 15298
spec 49 15298 1902
= 15335 48
refl 15335
law 15348
subst 15347 15237 15298 15321 15349
subst 15344 15345 0 15346 15350
refl 15336
law 15352
subst 15343 15335 0 15351 15353
subst 15340 15341 51 15342 15354
subst 15339 15336 51 15355 15353
mp 15337 15338 15356
intro 15357
mp 15247 15334 15358
intro 15359
mp 15250 1902 15360
mp 15286 1902 8298
mp 15250 15362 15360
intro 15363
mp 15289 15361 15364
intro 15365
mp 15292 15293 15366
intro 15367
mp 15235 15236 15368
intro 15369
gen 15370
mp 303 15194 15371
intro 15372
imp 117 89
= 221 220
= 220 4230
= 17 112
imp 15376 15377
imp 12840 15378
= 4230 221
imp 15380 1595
imp 1314 15381
all 15382
spec 226 5 1902
spec 15383 17 15384
spec 15379 1 15385
imp 14805 436
spec 206 17 1902
spec 15387 5 15388
mp 15374 15389 1902
mp 447 15386 15390
* 112 6
= 1 15392
refl 220
law 15394
subst 15393 220 221 1902 15395
mp 15375 15391 15396
subst 2910 5 17 15397 2993
mp 37 1902 15398
intro 15399
= 4230 220
imp 15401 1952
imp 132 15402
* 127 193
= 15404 221
= 127 5
imp 15405 15406
imp 2866 15407
all 15408
spec 226 17 1902
spec 15409 5 15410
spec 15403 1 15411
mp 117 15412 1902
mp 222 15413 1902
mp 37 1902 15414
intro 15415
mp 15374 15400 15416
intro 15417
dne 15418
intro 15419
gen 15420
gen 15421
gen 15422
mp 230 15373 15423
intro 15424
= 14089 0
= 127 128
= 1 10508
refl 4953
law 15429
subst 15428 4953 112 11302 15430
subst 15427 0 1 14411 15431
subst 2589 113 17 1902 15432
intro 15433
= 14669 0
= 10975 0
imp 15436 191
spec 218 64 1902
spec 15437 1 15438
+ 3376 5
= 15440 1
= 1 14814
mulS 1 5
law 15443
refl 14089
law 15445
subst 15442 14089 14669 15444 15446
subst 15441 14089 0 1902 15447
mp 15435 15439 15448
mp 191 15434 15449
intro 15450
+ 15392 14089
+ 15392 0
= 15452 15453
+ 1 14814
= 15455 12903
= 14814 0
imp 15456 15457
+ 1 14819
= 15459 13
= 14819 5
imp 15460 15461
all 15462
spec 46 14089 1902
spec 15463 0 15464
spec 15458 15392 15465
* 127 168
+ 15467 14814
= 15468 1
* 113 6
* 5279 168
= 15471 1
* 17 6
* 112 168
= 15474 1
+ 15467 0
= 1 15476
add0 15392
law 15478
refl 15453
law 15480
subst 15477 15453 15392 15479 15481
= 1 15467
refl 15392
law 15484
subst 15483 15392 15473 1902 15485
subst 15475 15392 15453 15482 15486
* 1 168
= 15471 15488
refl 15470
law 15490
subst 15489 113 17 1902 15491
subst 15472 15473 15453 15487 15492
+ 4268 112
+ 64 15494
+ 1 15495
= 1 15471
* 5226 10494
+ 5 127
* 15499 5197
= 15500 1
+ 1 64
+ 15502 15494
+ 13139 1
+ 5 10975
= 15504 15505
spec 22 64 10279
spec 15506 15494 15507
* 1 10494
* 112 10494
+ 15509 15510
* 5 5197
* 127 5197
+ 15512 15513
= 15514 1
+ 15502 15510
+ 13139 15513
= 15517 15504
= 15513 1
+ 112 4268
spec 10724 4268 10725
+ 11138 148
* 127 51
+ 15523 146
= 15524 1
+ 112 148
+ 127 146
= 15527 128
refl 15526
law 15529
subst 15528 148 4268 4284 15530
= 15524 13424
spec 53 112 1902
refl 15522
law 15534
subst 15532 11138 112 15533 15535
subst 15525 15526 15520 15531 15536
* 127 304
+ 15523 1413
= 15538 15539
spec 13209 51 13210
spec 15540 5 15541
subst 15519 15522 15520 15537 15542
subst 15519 15520 15494 15521 15543
refl 15516
law 15545
subst 15518 15510 15494 15544 15546
+ 1 15513
= 15514 15548
= 15512 1
+ 52 64
+ 10330 3376
+ 1 3376
= 15552 15553
refl 15551
law 15555
subst 15554 52 1 10391 15556
spec 10398 5 10399
subst 15550 15551 15502 15557 15558
refl 15511
law 15560
subst 15549 15509 15502 15559 15561
subst 15515 15516 15503 15547 15562
* 15499 1
+ 59 1413
= 15564 15565
spec 79 112 10409
spec 15566 10494 15567
subst 15501 15511 15503 15563 15568
subst 15501 15503 15496 15508 15569
* 5226 6
* 15499 168
= 15572 15564
refl 15571
law 15574
subst 15573 6 10494 12887 15575
spec 10724 1 10725
subst 15489 113 5226 15577 15491
subst 15472 15571 15498 15576 15578
subst 15472 15498 15496 15570 15579
subst 15497 15470 15496 15580 15491
+ 15494 15502
+ 4247 127
+ 15583 13139
= 15584 1
+ 64 112
+ 1 15586
+ 4268 15587
+ 3376 127
+ 5 15589
+ 4247 15590
= 15591 1
+ 4268 15586
+ 1 15593
+ 4247 15589
+ 5 15595
= 15596 8
+ 4247 10975
+ 3376 12297
= 15598 15599
spec 13316 64 13317
spec 15600 112 15601
refl 15594
law 15603
subst 15597 15593 15495 15602 15604
spec 13316 1 13317
spec 12299 15586 15606
subst 15592 15594 15496 15605 15607
+ 112 15502
+ 4268 15609
+ 127 13139
+ 4247 15611
= 15612 12297
= 15611 1
+ 112 64
+ 1 15615
+ 127 3376
+ 5 15617
= 15618 8
spec 10724 64 10725
refl 15616
law 15621
subst 15619 15615 15586 15620 15622
spec 5262 64 10744
subst 15614 15616 15587 15623 15624
refl 15610
law 15626
subst 15613 15609 15587 15625 15627
+ 15583 1
+ 4247 128
= 15629 15630
+ 869 5
+ 15632 1
= 15633 13312
all 15634
spec 23 4268 1902
spec 15635 112 15636
spec 15631 15502 15637
subst 15585 15610 15588 15628 15638
subst 15585 15588 15496 15608 15639
+ 15494 14089
+ 15583 14814
= 15642 15629
= 14814 1
= 14814 59
subst 15645 6 10494 12887 15446
subst 15644 15509 15502 15559 15646
refl 15641
law 15648
subst 15643 14089 15502 15647 15649
= 15468 15455
= 15467 1
= 15467 1413
subst 15653 6 10494 12887 15485
subst 15652 15510 15494 15544 15654
refl 15452
law 15656
subst 15651 15392 15494 15655 15657
subst 15469 15641 15582 15650 15658
subst 15469 15582 15496 15640 15659
subst 15469 15496 15470 15581 15660
subst 15469 15470 15453 15493 15661
mp 15454 15466 15662
mp 15426 15451 15663
mp 1952 1902 15664
intro 15665
gen 15666
mp 116 1902 15667
intro 15668
dne 15669
intro 15670
intro 15671
gen 15672
gen 15673
gen 15674
mp 227 15425 15675
intro 15676
+ 5 193
= 15678 0
= 193 0
imp 15679 15680
imp 217 15681
all 15682
= 12903 0
imp 15684 1453
ind 217
intro 3159
mp 15685 15686 15687
= 9 0
nz 8
law 15690
s 18
= 15692 1
+ 17 6
= 1 15694
addS 5 1
law 15696
refl 15678
law 15698
subst 15695 15678 9 15697 15699
subst 15693 15678 0 1902 15700
mp 15689 15691 15701
intro 15702
dne 15703
intro 15704
intro 15705
gen 15706
mp 15683 15688 15707
gen 15708
mp 219 15677 15709
intro 15710
spec 6086 1 6087
spec 11911 5 15712
spec 7174 1 7175
mp 108 15714 1902
mp 187 15715 1902
mp 186 15713 15716
mp 204 15717 1902
mp 8279 8280 15718
intro 15719
dne 15720
intro 15721
intro 15722
gen 15723
gen 15724
mp 215 15711 15725
intro 15726
mp 192 14404 1902
= 634 112
imp 15729 89
all 15730
imp 15731 89
spec 15730 1 1902
+ 633 5
= 15734 1
= 1 133
refl 135
law 15737
subst 15736 135 17 1902 15738
subst 1908 17 135 15739 5762
= 15734 128
+ 51 5226
+ 112 193
+ 127 6
= 1 15744
= 15744 1
+ 127 10494
= 15747 1
+ 51 5279
= 15749 304
refl 5258
law 15751
subst 15750 113 5226 15577 15752
+ 127 304
+ 51 128
= 15754 15755
spec 10736 51 10737
spec 15756 1 15757
subst 15748 5258 15742 15753 15758
= 15744 128
refl 15743
law 15761
subst 15760 193 304 12917 15762
subst 15746 5257 15742 15759 15763
subst 15745 15743 15742 15764 15762
+ 5199 1
+ 5255 5
= 15767 1
+ 5255 1
= 15769 15755
spec 12312 112 12313
spec 15770 1 15771
subst 15768 5258 15742 15753 15772
= 15734 13
refl 737
law 15775
subst 15774 371 5199 11312 15776
subst 15735 15766 15742 15773 15777
subst 15735 15742 15743 15765 15778
subst 15741 193 5 13643 15779
subst 15735 135 17 15740 15780
mp 11906 15733 15781
intro 15782
mp 15732 1902 15783
intro 15784
gen 15785
mp 196 15728 15786
intro 15787
dne 15788
mp 11909 1902 15789
intro 15790
= 112 113
subst 15792 0 1 14411 4959
subst 6369 25 5 1902 15793
mp 37 1902 15794
intro 15795
dne 15796
mp 11909 1902 15797
intro 15798
mp 192 15791 15799
intro 15800
dne 15801
mp 11909 1902 15802
intro 15803
gen 15804
mp 107 1902 15805
intro 15806
dne 15807
intro 15808
intro 15809
gen 15810
gen 15811
mp 211 15727 15812
intro 15813
imp 186 89
= 8 168
imp 15816 89
all 15817
imp 15818 89
imp 15815 15819
all 15820
imp 206 15821
all 15822
imp 97 89
imp 15824 14744
all 15825
ind 206
mp 97 1902 11917
intro 15828
dne 15829
intro 15830
gen 15831
mp 15826 15827 15832
= 25 371
imp 15834 89
all 15835
imp 15836 89
spec 175 1 1902
spec 174 17 15838
spec 15387 1 1902
= 634 6
imp 15841 89
all 15842
imp 15843 89
imp 707 15844
spec 175 17 1902
spec 15845 1 15846
mp 121 15847 1902
subst 6083 193 5 13643 15848
mp 11909 1902 15849
intro 15850
mp 360 15840 15851
mp 352 15839 15852
subst 14801 193 5 13643 15853
mp 15837 1902 15854
intro 15855
gen 15856
mp 196 15728 15857
intro 15858
dne 15859
mp 15819 1902 15860
intro 15861
spec 97 6 1902
subst 14728 0 1 14411 15863
mp 15819 1902 15864
intro 15865
mp 192 15862 15866
intro 15867
dne 15868
intro 15869
gen 15870
intro 15871
gen 15872
mp 15823 15833 15873
mp 207 15814 15874
intro 15875
imp 15680 89
= 6 193
imp 15878 89
all 15879
imp 15880 89
imp 15877 15881
imp 198 15882
all 15883
= 0 193
imp 15885 89
all 15886
imp 15887 89
imp 1466 15888
ind 198
dne 3161
intro 15891
mp 15889 15890 15892
= 193 193
spec 15879 1 1902
refl 193
law 15896
mp 15894 15895 15897
intro 15898
intro 15899
intro 15900
gen 15901
mp 15884 15893 15902
mp 199 15876 15903
intro 15904
mp 186 15713 1902
spec 110 1 1902
spec 109 5 15907
subst 2910 5 1 1902 2993
mp 4898 15908 15909
mp 204 15906 15910
mp 8279 8280 15911
intro 15912
intro 15913
gen 15914
gen 15915
mp 190 15905 15916
intro 15917
nz 1
law 15919
= 15678 12873
+ 1 6
= 15922 12903
= 6 0
imp 15923 15924
+ 1 168
= 15926 13
= 168 5
imp 15927 15928
all 15929
spec 46 193 1902
spec 15930 0 15931
spec 15925 5 15932
= 15694 1
= 1 4952
refl 12873
law 15936
subst 15935 12873 5 12877 15937
subst 12853 5 12873 15938 1902
+ 17 10494
= 15940 1
+ 17 304
= 15942 12862
spec 10578 51 10579
spec 15943 1 15944
subst 15941 11766 12850 12860 15945
= 15694 25
subst 15947 193 304 12917 15699
subst 15934 11765 12850 15946 15948
subst 15934 12850 7 12892 15949
subst 15934 7 12873 15939 15950
mp 15921 15933 15951
mp 15680 15920 15952
mp 89 1902 15953
intro 15954
gen 15955
mp 179 1902 15956
intro 15957
dne 15958
intro 15959
gen 15960
mp 182 15918 15961
intro 15962
spec 15079 1 1902
+ 371 5
= 15965 193
= 1 135
refl 25
law 15968
subst 15967 25 5 1902 15969
subst 2910 5 25 15970 2993
= 15965 1
+ 51 42
s 25
s 135
= 1 15975
= 15975 1
+ 42 51
+ 5 112
+ 15979 51
= 15980 1
+ 1 5197
spec 11767 17 11769
+ 1 5225
+ 5 5230
= 15985 8
refl 15984
law 15987
subst 15986 5225 5197 5229 15988
+ 15979 1
= 15990 10576
spec 22 17 10279
spec 15991 51 15992
subst 15981 15984 15982 15989 15993
subst 15981 15982 15973 15983 15994
s 42
= 1 15980
+ 42 0
s 15998
+ 15979 0
s 16000
= 16001 193
add0 42
law 16003
refl 15999
law 16005
subst 16002 15998 42 16004 16006
addS 42 0
law 16008
subst 15981 15999 15996 16007 16009
refl 15978
law 16011
subst 15997 15978 15996 16010 16012
= 15975 193
spec 5227 1 5228
refl 15974
law 16016
subst 16014 25 42 16015 16017
subst 15977 15996 15978 16013 16018
subst 15977 15978 15973 15995 16019
subst 15976 15974 15973 16020 16017
+ 5199 5
= 16022 1
+ 51 135
= 16024 304
refl 12862
law 16026
subst 16025 25 42 16015 16027
= 15766 5258
spec 12312 17 12313
spec 16029 1 16030
subst 16023 12862 15973 16028 16031
= 15965 13
refl 169
law 16034
subst 16033 168 5197 5245 16035
subst 15972 12861 15973 16032 16036
subst 15972 15973 15974 16021 16037
subst 15966 25 5 15971 16038
mp 170 15964 16039
intro 16040
mp 15081 1902 16041
intro 16042
gen 16043
mp 107 1902 16044
intro 16045
dne 16046
intro 16047
gen 16048
gen 16049
mp 176 15963 16050
intro 16051
spec 130 1 1902
+ 113 5
= 16054 18
= 5280 113
= 5279 112
imp 16056 16057
= 7730 8
= 7729 5
imp 16059 16060
all 16061
spec 40 113 1902
spec 16062 17 16063
spec 16058 5 16064
+ 5279 17
= 16066 1
+ 1 15979
+ 133 5
= 1 16069
= 16069 1
+ 5192 5
= 16072 1
+ 5 5226
spec 32 112 10594
+ 17 5279
= 16076 25
refl 10576
law 16078
subst 16077 113 5226 15577 16079
+ 5192 1
+ 17 128
= 16081 16082
spec 10237 112 10238
spec 16083 1 16084
subst 16073 10576 16074 16080 16085
subst 16073 16074 16068 16075 16086
= 16069 13
spec 10724 5 10725
refl 159
law 16090
subst 16088 135 15979 16089 16091
subst 16071 15990 16068 16087 16092
subst 16070 159 16068 16093 16091
+ 5226 5
+ 15499 17
= 16096 1
+ 1 135
+ 5 133
= 16099 8
refl 16098
law 16101
subst 16100 135 15979 16089 16102
+ 15499 1
= 16104 5261
spec 22 112 10279
spec 16105 5 16106
subst 16097 16098 16068 16103 16107
= 16066 42
refl 16054
law 16110
subst 16109 113 5226 15577 16111
subst 16067 16095 16068 16108 16112
subst 16067 16068 159 16094 16113
subst 16067 159 18 1902 16114
mp 16055 16065 16115
mp 114 16053 16116
intro 16117
mp 132 1902 16118
intro 16119
gen 16120
mp 162 1902 16121
intro 16122
dne 16123
intro 16124
gen 16125
gen 16126
gen 16127
mp 167 16052 16128
intro 16129
+ 1123 1
= 16131 146
imp 16132 89
all 16133
imp 16134 89
+ 5051 1
= 16136 1123
imp 16137 89
all 16138
imp 16139 89
+ 4268 1413
+ 1123 16141
= 16142 146
spec 16138 16141 1902
+ 4247 64
+ 5051 16145
= 16146 1043
= 1 10125
refl 547
law 16149
subst 16148 547 127 1902 16150
subst 9074 127 547 16151 9076
* 10125 5
+ 4247 16153
+ 5051 16154
* 10125 1
= 16155 16156
= 1 5279
refl 113
law 16159
subst 16158 113 17 1902 16160
subst 1908 17 113 16161 5762
= 16155 1
+ 4268 869
+ 4251 16164
+ 64 16165
* 547 113
* 10125 5279
= 1 16168
= 16168 1
+ 5 267
* 16171 5226
+ 17 584
* 16173 15499
= 16174 1
+ 64 4268
+ 4251 869
+ 16176 16177
+ 3376 4247
+ 922 6619
+ 16179 16180
= 16181 1
+ 4268 16177
+ 64 16183
+ 4247 16180
+ 3376 16185
= 16186 10975
+ 4247 10207
+ 922 12297
= 16188 16189
spec 13316 4251 13317
spec 16190 869 16191
refl 16184
law 16193
subst 16187 16183 16165 16192 16194
+ 16179 1
= 16196 15599
spec 11085 4268 11086
spec 16197 16177 16198
subst 16182 16184 16166 16195 16199
* 5 5226
* 267 5226
+ 16201 16202
* 17 15499
* 584 15499
+ 16204 16205
= 16206 1
+ 16176 16202
+ 16179 16205
= 16209 16196
= 16205 1
+ 1268 1123
+ 6495 5051
= 16213 1
+ 4251 1123
+ 922 5051
= 16216 10207
spec 10805 112 10806
refl 16215
law 16219
subst 16217 1123 869 16218 16220
+ 1 5051
= 16213 16222
refl 16212
law 16224
subst 16223 1268 4251 10807 16225
subst 16214 16215 16177 16221 16226
* 584 8
+ 6495 1539
= 16228 16229
* 591 8
* 591 5
+ 16232 1847
= 16231 16233
all 16234
spec 74 267 1902
spec 16235 1 16236
spec 16230 112 16237
subst 16211 16212 16177 16227 16238
refl 16208
law 16240
subst 16210 16202 16177 16239 16241
+ 1 16205
= 16206 16243
= 16204 1
+ 59 4268
+ 69 4247
= 16247 13161
refl 16246
law 16249
subst 16248 59 64 12357 16250
spec 10347 1 10348
spec 72 112 16252
subst 16245 16246 16176 16251 16253
refl 16203
law 16255
subst 16244 16201 16176 16254 16256
subst 16207 16208 16178 16242 16257
* 16173 1
+ 70 1539
= 16259 16260
* 135 1
+ 326 59
= 16262 16263
all 16264
spec 80 5 1902
spec 16265 267 16266
spec 16261 5226 16267
subst 16175 16203 16178 16258 16268
subst 16175 16178 16166 16200 16269
* 16171 113
* 16173 5279
= 16272 16259
refl 16271
law 16274
subst 16273 113 5226 15577 16275
* 1 5279
= 16168 16277
spec 10439 5 10440
refl 16167
law 16280
subst 16278 547 16171 16279 16281
subst 16170 16271 16172 16276 16282
subst 16170 16172 16166 16270 16283
subst 16169 16167 16166 16284 16281
+ 4251 4268
+ 64 16286
+ 869 16287
+ 922 4247
+ 3376 16289
+ 6619 16290
= 16291 1
+ 869 16286
+ 64 16293
+ 6619 16289
+ 3376 16295
= 16296 10975
= 16295 1
+ 869 4268
+ 4251 16299
+ 6619 4247
+ 922 16301
= 16302 10207
+ 6619 1
+ 1 6619
= 16304 16305
spec 15 869 1902
spec 16306 4268 16307
refl 16300
law 16309
subst 16303 16299 16164 16308 16310
+ 6619 10207
+ 922 16304
= 16312 16313
+ 6646 8
+ 6646 1
+ 5 16316
= 16315 16317
all 16318
spec 34 869 1902
spec 16319 4251 16320
spec 16314 4268 16321
subst 16298 16300 16165 16311 16322
refl 16294
law 16324
subst 16297 16293 16165 16323 16325
+ 6619 10975
+ 3376 16304
= 16327 16328
spec 16319 64 16320
spec 16329 16286 16330
subst 16292 16294 16166 16326 16331
* 547 1
+ 4268 16333
+ 869 16334
+ 6619 16154
= 16336 16304
= 16154 1
+ 64 4251
+ 4268 16339
+ 3376 922
+ 4247 16341
= 16342 1
+ 4268 4251
+ 64 16344
+ 4247 922
+ 3376 16346
= 16347 10975
spec 13162 4251 13163
refl 16345
law 16350
subst 16348 16344 16286 16349 16351
spec 15600 4251 15601
subst 16343 16345 16287 16352 16353
= 16154 12297
= 16153 1
* 16171 1
* 16173 5
= 16358 1
+ 59 1268
+ 69 6495
= 16361 1
+ 64 1268
+ 3376 6495
= 16364 10975
refl 16363
law 16366
subst 16365 1268 4251 10807 16367
= 16361 10811
refl 16360
law 16370
subst 16369 59 64 12357 16371
subst 16362 16363 16339 16368 16372
spec 16261 1 16267
subst 16359 16360 16339 16373 16374
= 16153 64
refl 16333
law 16377
subst 16376 547 16171 16279 16378
subst 16356 16357 16339 16375 16379
refl 16334
law 16381
subst 16355 16333 16339 16380 16382
subst 16338 16340 16287 16354 16383
refl 16335
law 16385
subst 16337 16334 16287 16384 16386
+ 1 16154
= 16155 16388
+ 1123 16334
refl 16390
law 16391
subst 16389 1123 869 16218 16392
subst 16163 16335 16288 16387 16393
subst 16163 16288 16166 16332 16394
subst 16163 16166 16167 16285 16395
subst 16157 113 17 16162 16396
subst 16147 547 127 16152 16397
mp 16143 16144 16398
intro 16399
mp 16140 1902 16400
intro 16401
gen 16402
mp 116 1902 16403
intro 16404
dne 16405
mp 16135 1902 16406
intro 16407
gen 16408
mp 131 1902 16409
intro 16410
dne 16411
intro 16412
intro 16413
gen 16414
gen 16415
gen 16416
gen 16417
mp 158 16130 16418
intro 16419
+ 5189 1
= 16421 133
imp 16422 89
all 16423
imp 16424 89
+ 1126 1
= 16426 5189
imp 16427 89
all 16428
imp 16429 89
+ 5189 8
= 16431 133
spec 16428 8 1902
+ 1126 18
= 16434 5226
+ 10125 1
= 16434 16436
= 16434 1
+ 5 5252
+ 1 16439
+ 547 113
+ 10125 5279
= 1 16442
= 16442 1
+ 16171 5226
+ 16173 15499
= 16446 1
+ 1 5252
+ 5 16448
spec 32 5252 10594
+ 267 5226
+ 5 16451
+ 584 15499
+ 17 16453
= 16454 25
= 16453 1
+ 1 5189
+ 5 1126
= 16458 8
spec 10439 112 10440
refl 16457
law 16461
subst 16459 5189 5252 16460 16462
+ 591 8
+ 5 1801
= 16464 16465
all 16466
spec 34 267 1902
spec 16467 1 16468
spec 5217 112 16469
subst 16456 16457 16448 16463 16470
refl 16452
law 16472
subst 16455 16451 16448 16471 16473
+ 16173 1
+ 17 1488
= 16475 16476
spec 10237 267 10238
spec 16477 5226 16478
subst 16447 16452 16449 16474 16479
subst 16447 16449 16440 16450 16480
+ 16171 113
+ 16173 5279
= 16483 16475
refl 16482
law 16485
subst 16484 113 5226 15577 16486
+ 1 5279
= 16442 16488
refl 16441
law 16490
subst 16489 547 16171 16279 16491
subst 16444 16482 16445 16487 16492
subst 16444 16445 16440 16481 16493
subst 16443 16441 16440 16494 16491
+ 5252 13
+ 127 584
+ 16497 10288
= 16498 1
+ 1 16171
+ 112 16500
+ 5 16173
+ 127 16502
= 16503 1
+ 112 16171
+ 1 16505
+ 127 16173
+ 5 16507
= 16508 8
+ 127 25
= 16510 16082
spec 10736 5 10737
spec 16511 267 16512
refl 16506
law 16514
subst 16509 16505 16439 16513 16515
spec 5262 16171 10744
subst 16504 16506 16440 16516 16517
+ 267 13
+ 112 16519
+ 584 10288
+ 127 16521
= 16522 128
= 16521 1
+ 1 547
+ 5 10125
= 16526 8
refl 16525
law 16528
subst 16527 547 16171 16279 16529
spec 5217 5 16469
subst 16524 16525 16500 16530 16531
refl 16520
law 16533
subst 16523 16519 16500 16532 16534
+ 16497 1
+ 127 1488
= 16536 16537
+ 547 1
= 16539 10733
all 16540
spec 23 112 1902
spec 16541 267 16542
spec 16538 13 16543
subst 16499 16520 16501 16535 16544
subst 16499 16501 16440 16518 16545
+ 5252 8
+ 16497 18
= 16548 16536
refl 16547
law 16550
subst 16549 8 13 10536 16551
+ 1 18
= 16434 16553
refl 16431
law 16555
subst 16554 5189 5252 16460 16556
subst 16438 16547 16496 16552 16557
subst 16438 16496 16440 16546 16558
subst 16438 16440 16441 16495 16559
subst 16437 113 17 16162 16560
subst 16435 547 127 16152 16561
mp 16432 16433 16562
intro 16563
mp 16430 1902 16564
intro 16565
gen 16566
mp 116 1902 16567
intro 16568
dne 16569
mp 16425 1902 16570
intro 16571
gen 16572
mp 131 1902 16573
intro 16574
dne 16575
intro 16576
intro 16577
gen 16578
gen 16579
gen 16580
gen 16581
mp 145 16420 16582
intro 16583
= 5260 17
spec 2615 8 1902
+ 267 18
= 16587 1
= 16587 13
= 1 7729
subst 16590 5279 112 1902 7851
refl 112
law 16592
subst 12100 112 5279 16591 16593
+ 1 15499
+ 7729 5
= 1 16596
= 16596 1
+ 8035 5
= 16599 1
+ 5 9107
spec 32 127 10594
+ 17 547
= 16603 25
spec 5206 1 5207
refl 5261
law 16606
subst 16604 128 9107 16605 16607
+ 8035 1
+ 17 1329
= 16609 16610
spec 10237 127 10238
spec 16611 1 16612
subst 16600 5261 16601 16608 16613
subst 16600 16601 16595 16602 16614
= 16596 13
spec 5206 5 5207
refl 5280
law 16618
subst 16616 5279 15499 16617 16619
subst 16598 16104 16595 16615 16620
subst 16597 5280 16595 16621 16619
+ 127 13
+ 267 10288
= 16624 1
+ 5 7729
= 16626 8
refl 16488
law 16628
subst 16627 5279 15499 16617 16629
spec 5218 1 5219
spec 10735 5 16631
subst 16625 16488 16595 16630 16632
= 16587 1329
refl 5260
law 16635
subst 16634 8 13 10536 16636
subst 16588 16623 16595 16633 16637
subst 16588 16595 5280 16622 16638
subst 16589 5279 112 16594 16639
subst 16588 113 17 16162 16640
mp 16585 16586 16641
intro 16642
mp 2617 1902 16643
intro 16644
gen 16645
mp 116 1902 16646
intro 16647
dne 16648
mp 1314 1902 16649
intro 16650
gen 16651
mp 116 1902 16652
intro 16653
dne 16654
intro 16655
intro 16656
gen 16657
gen 16658
gen 16659
mp 126 16584 16660
intro 16661
= 12873 1
spec 106 0 1902
= 4952 1
subst 16665 5 1 1902 12877
mp 16663 16664 16666
intro 16667
intro 16668
gen 16669
gen 16670
mp 111 16662 16671
intro 16672
= 12898 193
spec 100 51 1902
= 1 6
subst 16676 193 304 12917 15897
subst 12902 304 193 16677 12900
mp 16674 16675 16678
intro 16679
gen 16680
mp 103 16673 16681
intro 16682
spec 95 1 1902
spec 3 1 1902
mp 3 16684 16685
intro 16686
gen 16687
mp 98 16683 16688
intro 16689
= 12903 1
spec 90 0 1902
mp 16691 16692 12907
intro 16693
gen 16694
mp 93 16690 16695
intro 16696
* 69 193
* 17 221
= 16698 16699
imp 84 16700
all 16701
* 59 0
* 1 0
* 5 16704
= 16703 16705
ind 84
* 69 0
= 16708 1
* 5 0
* 17 0
= 16711 70
= 1 16710
mul0 1
law 16714
refl 16704
law 16716
subst 16713 16704 0 16715 16717
refl 16710
law 16719
subst 16712 0 16704 16718 16720
= 1 16711
mul0 5
law 16723
subst 16722 16710 0 16724 16720
subst 14405 16710 16705 16721 16725
mul0 59
law 16727
subst 16709 0 16705 16726 16728
mp 16706 16707 16729
* 421 6
= 16731 1
+ 82 69
* 421 5
+ 16734 421
= 16735 1
+ 83 69
+ 13565 421
= 16738 1
+ 59 5
* 17 16740
+ 69 17
* 112 16742
= 16743 326
= 1 15473
mulS 5 1
law 16746
refl 221
law 16748
subst 16745 221 16740 16747 16749
refl 16741
law 16751
subst 16744 16740 221 16750 16752
= 1 16743
+ 69 1
* 112 16755
+ 13565 326
= 16756 16757
spec 11151 59 11152
spec 16758 5 16759
subst 16754 16741 16737 16760 16752
subst 16739 16741 16699 16753 16761
= 16735 12656
refl 16733
law 16764
subst 16763 82 83 1902 16765
subst 16736 16737 16699 16762 16766
mulS 69 1
law 16768
subst 16732 16733 16699 16767 16769
intro 16770
gen 16771
mp 16702 16730 16772
gen 16773
gen 16774
mp 87 16697 16775
intro 16776
+ 112 17
* 16778 5
= 16779 1
* 1 18
* 5 16778
= 16782 1
+ 1364 64
+ 4268 3376
= 16785 1
+ 70 64
+ 148 3376
+ 148 1
= 16788 16789
spec 66 1 1902
spec 65 5 16791
refl 16787
law 16793
subst 16790 64 59 16792 16794
= 16785 15553
spec 65 17 16791
refl 16784
law 16798
subst 16796 1364 70 16797 16799
subst 16786 16787 77 16795 16800
* 5 113
+ 4268 59
= 16802 16803
spec 73 17 10383
spec 16804 5 16805
subst 16783 16784 77 16801 16806
* 16778 1
* 1 16778
= 16808 16809
spec 66 18 1902
spec 16810 1 16811
subst 16780 16781 77 16807 16812
gen 16813
gen 16814
gen 16815
mp 81 16777 16816
intro 16817
* 17 15678
+ 69 220
= 16819 16820
imp 72 16821
all 16822
* 5 12903
+ 59 16710
= 16824 16825
ind 72
* 17 12873
= 16828 1
= 69 1
+ 59 0
+ 69 0
= 16832 16755
refl 16831
law 16834
subst 16833 0 16710 16725 16835
= 1 16832
add0 59
law 16838
subst 16837 16831 59 16839 16835
subst 16830 16831 16825 16836 16840
= 16828 70
refl 16824
law 16843
subst 16842 12903 1 12907 16844
subst 16829 59 16825 16841 16845
mp 16826 16827 16846
* 112 15694
= 16848 1
* 17 9
* 112 15692
= 16851 1
+ 68 17
* 112 18
+ 16854 112
= 16855 1
+ 71 17
+ 421 148
+ 16858 112
= 16859 1
+ 70 17
+ 69 16861
+ 148 112
+ 421 16863
+ 421 1
= 16864 16865
mulS 17 1
law 16867
subst 15393 220 16861 16868 15395
refl 16862
law 16870
subst 16866 16861 220 16869 16871
+ 16858 1
+ 421 16789
= 16873 16874
+ 4245 5
+ 16876 1
+ 4245 8
= 16877 16878
all 16879
spec 23 69 1902
spec 16880 70 16881
spec 16875 17 16882
subst 16860 16862 16820 16872 16883
= 16855 5226
refl 16853
law 16886
subst 16885 68 71 1902 16887
subst 16856 16857 16820 16884 16888
mulS 17 8
law 16890
subst 16852 16853 16820 16889 16891
= 16848 326
refl 16819
law 16894
subst 16893 15678 9 15697 16895
subst 16849 16850 16820 16892 16896
intro 16897
gen 16898
mp 16823 16847 16899
gen 16900
gen 16901
mp 75 16818 16902
intro 16903
= 221 14431
imp 65 16905
all 16906
= 16704 48
ind 65
= 16710 1
* 0 5
= 1 16911
spec 49 1 1902
refl 48
law 16914
subst 16912 48 0 16913 16915
subst 16910 0 48 16916 16715
mp 16908 16909 16917
= 15473 1
= 16742 1
+ 64 5
* 6 17
= 1 16922
spec 62 1 1902
spec 61 5 16924
refl 14431
law 16926
subst 16923 14431 16921 16925 16927
= 16742 42
refl 16740
law 16930
subst 16929 59 64 1902 16931
subst 16920 16921 14431 16928 16932
subst 16919 16740 14431 16933 16747
intro 16934
gen 16935
mp 16907 16918 16936
gen 16937
mp 67 16904 16938
intro 16939
* 6 193
+ 221 193
= 16941 16942
imp 61 16943
all 16944
+ 16704 0
= 14554 16946
ind 61
= 14558 1
+ 16710 0
= 1 16950
add0 16704
law 16952
refl 16946
law 16954
subst 16951 16946 16704 16953 16955
subst 14405 16704 16946 16956 16718
subst 16949 0 16946 16957 14562
mp 16947 16948 16958
* 168 6
= 16960 1
+ 13126 168
= 16962 1
+ 60 6
+ 69 5
+ 16965 168
= 16966 1
+ 60 5
s 16968
+ 16965 17
s 16970
= 16971 1
+ 16740 1
s 16973
+ 16742 5
s 16975
= 16976 1
+ 16740 193
+ 16742 6
= 16979 15922
refl 16978
law 16981
subst 16980 16740 221 16750 16982
= 1 16979
addS 16740 1
law 16985
subst 16984 16978 16974 16986 16982
subst 16977 16978 16942 16983 16987
= 16971 193
+ 16965 1
+ 16755 5
= 16990 16991
+ 517 1
+ 16865 5
= 16993 16994
all 16995
spec 29 59 1902
spec 16996 1 16997
spec 16992 5 16998
refl 16969
law 17000
subst 16989 16968 16973 16999 17001
subst 16972 16974 16942 16988 17002
addS 60 5
law 17004
subst 16967 16969 16942 17003 17005
= 16962 15926
subst 17007 58 60 1902 14682
subst 16963 16964 16942 17006 17008
mulS 6 1
law 17010
subst 16961 14680 16942 17009 17011
intro 17012
gen 17013
mp 16945 16959 17014
gen 17015
mp 63 16940 17016
intro 17017
* 51 193
= 17019 193
imp 56 17020
all 17021
* 51 0
= 17023 0
ind 56
mul0 51
law 17026
mp 17024 17025 17027
* 51 6
= 17029 1
+ 55 51
+ 233 51
= 17032 1
+ 55 0
s 17034
+ 233 0
s 17036
= 17037 1
s 55
= 234 193
refl 17039
law 17041
subst 17040 55 1 1902 17042
= 17037 193
add0 55
law 17045
refl 17035
law 17047
subst 17044 17034 55 17046 17048
subst 17038 17039 193 17043 17049
addS 55 0
law 17051
subst 17033 17035 193 17050 17052
mulS 51 1
law 17054
subst 17030 17031 193 17053 17055
intro 17056
gen 17057
mp 17022 17028 17058
mp 57 17018 17059
intro 17060
= 10330 1
+ 16704 1
+ 16710 5
= 17064 1
= 17064 13
refl 17063
law 17067
subst 17066 16704 0 16715 17068
subst 17065 2 1 16685 17069
mulS 1 0
law 17071
subst 17062 17063 1 17070 17072
gen 17073
mp 54 17061 17074
intro 17075
* 0 193
= 17077 0
imp 49 17078
all 17079
* 0 0
= 17081 0
ind 49
mul0 0
law 17084
mp 17082 17083 17085
* 0 6
= 17087 1
+ 48 0
+ 16911 0
= 17090 1
add0 48
law 17092
subst 17091 48 0 1902 17093
mulS 0 1
law 17095
subst 17088 17089 0 17094 17096
intro 17097
gen 17098
mp 17080 17086 17099
mp 50 17076 17100
intro 17101
= 113 25
imp 17103 1952
= 128 8
imp 17105 15406
all 17106
spec 40 17 1902
spec 17107 5 17108
spec 17104 1 17109
= 135 1
= 15979 1
spec 14 5 12899
subst 17112 13 8 17113 1902
subst 17111 42 8 17114 16015
mp 36 17110 17115
intro 17116
gen 17117
gen 17118
gen 17119
mp 47 17102 17120
intro 17121
+ 17 193
= 17123 15678
imp 17124 37
imp 38 17125
all 17126
= 12873 12903
imp 17128 104
ind 38
subst 16665 12903 1 12907 1902
subst 1739 12873 1 17131 15938
intro 17132
mp 17129 17130 17133
= 15974 9
inj 25 8
law 17136
+ 112 6
= 17138 1
subst 17139 15678 9 15697 1902
= 1 17138
addS 17 1
law 17142
refl 17123
law 17144
subst 17141 17123 15974 17143 17145
subst 15977 17123 9 17140 17146
mp 17135 17137 17147
mp 36 1902 17148
intro 17149
intro 17150
gen 17151
mp 17127 17134 17152
gen 17153
gen 17154
mp 41 17122 17155
intro 17156
+ 112 18
= 17158 1
+ 16778 5
= 17160 1
+ 10288 1
+ 17 112
+ 17163 1
= 17164 11002
spec 10237 17 10238
spec 17165 1 17166
= 17160 13
spec 5227 5 5228
refl 19
law 17170
subst 17168 18 10288 17169 17171
subst 17161 17162 31 17167 17172
= 1 17160
+ 16778 1
= 17175 11001
spec 5282 5 5283
spec 17176 1 17177
subst 17174 19 20 17178 17171
subst 17159 19 31 17173 17179
gen 17180
gen 17181
gen 17182
mp 35 17157 17183
intro 17184
+ 17 13
+ 135 17
= 1 17187
spec 5282 1 5283
spec 10236 5 17189
refl 26
law 17191
subst 17188 26 17186 17190 17192
= 17158 113
refl 20
law 17195
subst 17194 8 13 10536 17196
subst 17159 17186 26 17193 17197
subst 17161 20 26 17198 17178
gen 17199
gen 17200
gen 17201
mp 30 17185 17202
intro 17203
+ 18 193
+ 17 15678
= 17205 17206
imp 21 17207
all 17208
+ 8 0
+ 5 12903
= 17210 17211
ind 21
+ 18 0
= 17214 1
= 18 25
= 1 12873
refl 12903
law 17218
subst 17217 12903 1 12907 17219
refl 8
law 17221
subst 17216 1 12903 17220 17222
add0 8
law 17224
subst 17215 8 17211 17223 17225
mp 17212 17213 17226
+ 16778 6
= 17228 1
s 19
s 17160
= 17231 1
s 20
s 17158
= 17234 1
+ 17 9
+ 112 15692
= 17237 113
refl 17236
law 17239
subst 17238 9 15678 15700 17240
= 1 17237
addS 17 8
law 17243
subst 17242 17236 17233 17244 17240
subst 17235 17236 17206 17241 17245
= 17231 193
refl 17230
law 17248
subst 17247 19 20 1902 17249
subst 17232 17233 17206 17246 17250
addS 18 1
law 17252
subst 17229 17230 17206 17251 17253
intro 17254
gen 17255
mp 17209 17227 17256
gen 17257
gen 17258
mp 24 17204 17259
intro 17260
= 15678 12845
imp 14 17262
all 17263
= 12903 2
ind 14
+ 0 5
= 1 17267
refl 2
law 17269
subst 17268 2 1 16685 17270
subst 16663 1 2 17271 12907
mp 17265 17266 17272
s 13
= 1 12848
spec 11 1 1902
spec 10 5 17276
subst 17275 12845 17274 17277 12919
= 15692 193
refl 9
law 17280
subst 17279 8 13 1902 17281
subst 15693 17274 12845 17278 17282
subst 15934 9 12845 17283 15697
intro 17284
gen 17285
mp 17264 17273 17286
gen 17287
mp 16 17261 17288
intro 17289
+ 6 193
s 15678
= 17291 17292
imp 10 17293
all 17294
+ 193 0
= 17296 12904
ind 10
+ 6 0
= 17299 1
subst 15878 1 12903 17220 15897
add0 193
law 17302
subst 17300 193 12904 17301 17303
mp 17297 17298 17304
+ 168 6
= 17306 1
s 7
s 12851
= 17309 1
s 9
s 15692
= 17312 193
refl 17311
law 17314
subst 17313 9 15678 15700 17315
= 17309 193
refl 17308
law 17318
subst 17317 7 9 1902 17319
subst 17310 17311 17292 17316 17320
addS 6 1
law 17322
subst 17307 17308 17292 17321 17323
intro 17324
gen 17325
mp 17295 17305 17326
gen 17327
mp 12 17290 17328
intro 17329
+ 0 193
= 17331 193
imp 3 17332
all 17333
+ 0 0
= 17335 0
ind 3
add0 0
law 17338
mp 17336 17337 17339
+ 0 6
= 17341 1
s 2
s 17267
= 17344 193
refl 17343
law 17346
subst 17345 2 1 1902 17347
addS 0 1
law 17349
subst 17342 17343 193 17348 17350
intro 17351
gen 17352
mp 17334 17340 17353
mp 4 17330 17354"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n0) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n0) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n4) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((n0 = 0) → False) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → False) → (n2 = 0))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((n0 = 0) → False) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → False))))))) → (n2 = n3)))))))) :=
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
