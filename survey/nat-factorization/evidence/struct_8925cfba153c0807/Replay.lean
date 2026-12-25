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
= 4 12
imp 26 7
all 27
imp 28 7
v n3
= 11 30
imp 31 7
all 32
imp 33 7
= 3 12
imp 18 35
imp 34 36
all 37
imp 38 7
imp 29 39
imp 40 7
+ 30 3
= 42 1
imp 43 7
all 44
imp 45 7
= 5 0
imp 46 47
= 12 0
imp 49 47
* 1 5
s 51
= 4 52
imp 53 7
all 54
imp 55 7
* 3 52
+ 57 1
= 12 58
imp 59 7
all 60
imp 61 7
imp 62 7
imp 56 63
imp 64 7
s 12
+ 66 3
v n7
= 67 68
imp 69 7
all 70
imp 71 7
s 5
+ 73 3
* 66 30
s 75
= 74 76
imp 77 7
all 78
imp 79 7
v n4
* 3 76
+ 82 5
= 81 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 80 88
imp 89 7
v n8
* 5 91
s 92
+ 93 3
s 66
* 95 30
s 96
= 94 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 92
= 81 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 90 110
imp 72 111
all 112
all 113
s 30
+ 115 3
v n5
s 117
* 118 5
s 119
= 116 120
imp 121 7
all 122
imp 123 7
* 3 120
+ 125 30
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
imp 65 137
imp 138 7
imp 139 7
all 140
imp 141 7
imp 142 7
all 143
imp 144 7
* 3 5
= 146 30
imp 147 7
imp 145 148
imp 149 7
imp 150 7
all 151
imp 152 7
= 4 30
imp 154 7
all 155
imp 156 7
imp 49 7
* 30 3
= 159 5
imp 160 7
all 161
imp 162 7
imp 163 7
imp 158 164
imp 157 165
imp 166 7
imp 153 167
imp 168 7
imp 169 7
imp 50 170
imp 171 7
imp 172 7
imp 48 173
imp 174 7
imp 175 7
all 176
imp 177 7
imp 41 178
imp 41 7
= 3 0
imp 180 181
imp 182 7
imp 179 183
imp 184 7
imp 185 17
all 186
imp 25 187
all 188"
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
imp 1599 89
all 1609
imp 1610 89
= 1 17
imp 1611 1612
all 1613
imp 1434 1614
all 1615
all 1616
all 1617
all 1618
imp 865 322
all 1620
all 1621
imp 322 1622
all 1623
imp 197 113
imp 917 1625
all 1626
all 1627
= 48 5
imp 1629 89
all 1630
imp 1631 89
imp 1632 196
all 1633
imp 361 109
imp 917 1635
all 1636
all 1637
= 59 51
imp 1639 89
all 1640
imp 1641 89
imp 1642 970
all 1643
imp 196 1405
= 52 5
imp 1646 89
imp 1047 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 331 51
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 197 1657
imp 1470 1658
imp 1659 89
imp 1652 1660
imp 1661 89
imp 1662 89
imp 1645 1663
imp 1664 89
imp 1665 89
imp 1457 1666
imp 1667 89
imp 865 1668
imp 1470 1669
all 1670
all 1671
all 1672
= 237 17
imp 1674 89
all 1675
imp 1676 89
imp 1338 1405
imp 1269 1408
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1224 1278
imp 1238 1684
imp 1685 89
imp 1683 1686
imp 1687 89
imp 1688 89
imp 1407 1689
imp 1690 89
imp 1691 89
imp 1678 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 1612
imp 1083 1698
all 1699
all 1700
imp 1677 1701
all 1702
all 1703
= 174 51
imp 1705 89
all 1706
imp 1707 89
imp 1708 292
all 1709
all 1710
* 236 5
s 1712
= 742 1713
imp 1714 89
all 1715
imp 1716 89
* 1 1713
+ 1718 117
= 17 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1717 1724
imp 1725 89
imp 1726 89
imp 1711 1727
imp 1728 89
imp 1729 89
imp 252 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
all 1738
= 237 5
imp 1740 89
all 1741
imp 1742 89
imp 1047 1408
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1224 1472
imp 1470 1749
imp 1750 89
imp 1748 1751
imp 1752 89
imp 1753 89
imp 1407 1754
imp 1755 89
imp 1756 89
imp 1457 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 970
all 1763
imp 1743 1764
all 1765
imp 1340 1405
= 64 132
imp 1768 89
imp 1214 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1377 1423
imp 1417 1775
imp 1776 89
imp 1774 1777
imp 1778 89
imp 1779 89
imp 1767 1780
imp 1781 89
imp 1782 89
imp 1406 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 970
hyp
spec 1765 5 1790
imp 970 89
imp 1792 1612
imp 493 1793
all 1794
imp 1795 89
imp 1677 1796
mp 1677 1790 1790
intro 1798
intro 1799
mp 1797 1790 1800
intro 1801
dne 1802
mp 1677 1791 1803
spec 1789 1 1804
imp 1797 89
imp 1806 1762
imp 1806 89
imp 1808 196
imp 1809 89
imp 1807 1810
mp 1807 1790 1790
intro 1812
intro 1813
mp 1811 1790 1814
intro 1815
dne 1816
mp 1806 1817 1790
mp 1762 1805 1818
intro 1819
gen 1820
intro 1821
gen 1822
intro 1823
imp 1708 942
all 1825
all 1826
= 639 1713
imp 1828 89
all 1829
imp 1830 89
+ 1718 132
= 17 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1831 1837
imp 1838 89
imp 1839 89
imp 1827 1840
imp 1841 89
imp 1842 89
imp 252 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1708 850
all 1852
all 1853
+ 640 1
= 1855 1713
imp 1856 89
all 1857
imp 1858 89
+ 1718 272
= 17 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1859 1865
imp 1866 89
imp 1867 89
imp 1854 1868
imp 1869 89
imp 1870 89
imp 252 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 1789
imp 1708 1017
all 1881
all 1882
imp 1883 1840
imp 1884 89
imp 1885 89
imp 252 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1697 970
imp 1894 1895
all 1896
imp 1203 1072
imp 1898 89
imp 1899 89
imp 252 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1576 1408
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1224 1588
imp 1542 1914
imp 1915 89
imp 1913 1916
imp 1917 89
imp 1918 89
imp 1407 1919
imp 1920 89
imp 1921 89
imp 1561 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 1612
imp 1908 1928
all 1929
all 1930
imp 1470 1931
spec 1703 5 1790
spec 1932 51 1933
mp 1677 1934 1790
spec 1897 5 1935
spec 1880 1 1936
spec 1738 5 1790
mp 1851 1937 1938
mp 1762 1939 1790
intro 1940
gen 1941
intro 1942
gen 1943
mp 1766 1824 1944
intro 1945
imp 1827 1727
imp 1947 89
imp 1948 89
imp 252 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
spec 56 1 1790
* 117 132
s 1959
+ 1960 1
= 1961 1713
imp 1962 89
all 1963
imp 1964 89
+ 1718 1959
= 17 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1965 1971
imp 1972 89
imp 1973 89
imp 1827 1974
imp 1975 89
imp 1976 89
imp 252 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 969 1985
spec 907 1 1790
spec 906 0 1987
spec 1986 51 1988
spec 307 1 1790
mp 307 1989 1990
subst 1957 55 1 1958 1991
gen 1992
mp 1739 1946 1993
intro 1994
imp 1576 1769
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 1377 1588
imp 1542 2001
imp 2002 89
imp 2000 2003
imp 2004 89
imp 2005 89
imp 1767 2006
imp 2007 89
imp 2008 89
imp 1561 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
= 1 117
imp 2014 2015
imp 1404 1223
imp 1405 1223
imp 1173 1357
imp 2019 89
imp 2020 89
imp 252 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
= 52 17
imp 2030 89
imp 2029 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 1405 89
= 1418 51
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2037 2042
imp 1417 2043
imp 2044 89
imp 2036 2045
imp 2046 89
imp 2047 89
imp 2018 2048
imp 2049 89
imp 2050 89
imp 2017 2051
imp 2052 89
imp 1338 1340
imp 1223 1340
imp 1313 1408
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 1686
imp 2061 89
imp 2062 89
imp 2055 2063
imp 2064 89
imp 2065 89
imp 2054 2066
imp 2067 89
+ 596 1
= 2069 51
imp 2070 89
all 2071
imp 2072 89
imp 2073 1405
v n12
* 5 2075
s 2076
+ 2077 1
= 2078 278
imp 2079 89
all 2080
imp 2081 89
+ 283 2076
= 132 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2082 2088
imp 2089 89
imp 271 2090
imp 1001 2091
all 2092
all 2093
imp 2094 1036
imp 2095 89
imp 2096 89
imp 252 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 1578
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
= 237 596
imp 2111 89
all 2112
imp 2113 89
* 596 1
= 2115 5
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 1543 2120
imp 2114 2121
imp 2122 89
imp 2110 2123
imp 2124 89
imp 2125 89
imp 1562 2126
imp 2127 89
imp 2128 89
imp 2074 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
= 1 132
imp 2134 2135
all 2136
imp 2068 2137
+ 767 1
= 2139 51
imp 2140 89
all 2141
imp 2142 89
imp 2143 1405
= 272 0
imp 2145 1405
v n13
* 5 2147
s 2148
+ 2149 1
= 2150 278
imp 2151 89
all 2152
imp 2153 89
+ 283 2148
= 132 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 271 2162
imp 1001 2163
all 2164
all 2165
imp 2166 1036
imp 2167 89
imp 2168 89
imp 252 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
= 64 589
imp 2178 89
imp 2177 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
= 237 767
imp 2185 89
all 2186
imp 2187 89
imp 2145 89
* 767 1
= 2190 5
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2189 2195
imp 2188 2196
imp 2197 89
imp 2184 2198
imp 2199 89
imp 2200 89
imp 2146 2201
imp 2202 89
imp 2203 89
imp 2144 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 1612
all 2210
imp 2011 2211
all 2212
imp 2105 1408
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 1224 2120
imp 2114 2219
imp 2220 89
imp 2218 2221
imp 2222 89
imp 2223 89
imp 1407 2224
imp 2225 89
imp 2226 89
imp 2074 2227
imp 2228 89
+ 800 1
= 2230 51
imp 2231 89
all 2232
imp 2233 89
imp 2234 1405
v n14
* 5 2236
s 2237
+ 2238 1
= 2239 278
imp 2240 89
all 2241
imp 2242 89
+ 283 2237
= 132 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2243 2249
imp 2250 89
imp 271 2251
imp 1001 2252
all 2253
all 2254
imp 2255 1036
imp 2256 89
imp 2257 89
imp 252 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 1578
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
= 237 800
imp 2272 89
all 2273
imp 2274 89
* 800 1
= 2276 5
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 1543 2281
imp 2275 2282
imp 2283 89
imp 2271 2284
imp 2285 89
imp 2286 89
imp 1562 2287
imp 2288 89
imp 2289 89
imp 2235 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 1612
all 2296
imp 2229 2297
all 2298
all 2299
spec 1618 117 1790
spec 2300 5 2301
spec 2213 17 2302
spec 2138 51 2303
imp 196 1340
imp 1313 1647
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
= 1273 51
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 197 2315
imp 1238 2316
imp 2317 89
imp 2310 2318
imp 2319 89
imp 2320 89
imp 2305 2321
imp 2322 89
imp 2323 89
imp 2054 2324
imp 2325 89
imp 2029 2326
imp 1238 2327
imp 760 1255
all 2329
all 2330
imp 2331 854
imp 2332 89
imp 2333 89
imp 252 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 1576 1647
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
= 1544 51
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 197 2352
imp 1542 2353
imp 2354 89
imp 2347 2355
imp 2356 89
imp 2357 89
imp 1645 2358
imp 2359 89
imp 2360 89
imp 1561 2361
imp 2362 89
imp 2342 2363
imp 1542 2364
all 2365
spec 1672 117 1790
spec 2366 17 2367
spec 2328 5 2368
mp 1417 2369 1790
mp 1083 2370 1790
mp 2053 2304 2371
spec 2016 1 2372
mp 1697 2373 1790
intro 2374
intro 2375
gen 2376
gen 2377
intro 2378
gen 2379
gen 2380
mp 1704 1995 2381
intro 2382
= 237 51
imp 2384 89
all 2385
imp 2386 89
spec 186 51 1790
imp 712 1743
imp 1417 2389
imp 113 1743
imp 1677 2391
all 2392
spec 130 236 1790
spec 2393 17 2394
spec 2390 51 2395
mp 1470 2396 1790
mp 1456 2397 1790
mp 2387 2388 2398
intro 2399
dne 2400
intro 2401
mp 1457 1790 2402
= 0 1
imp 2404 89
imp 322 2405
spec 194 0 1790
spec 2406 1 2407
imp 1047 322
imp 1119 322
all 2410
spec 1623 17 1790
= 309 236
imp 2413 89
all 2414
imp 2415 89
imp 1743 322
imp 2416 2417
imp 113 322
imp 318 2419
all 2420
spec 130 51 1790
spec 2421 236 2422
spec 2418 17 2423
spec 107 51 1790
mp 2416 2424 2425
mp 1470 2426 1790
mp 570 2412 2427
spec 2411 5 2428
spec 2409 1 2429
mp 865 2430 1790
mp 322 2408 2431
= 1 5
refl 1
law 2434
subst 2433 1 0 1790 2435
mp 2404 2432 2436
intro 2437
mp 196 2438 1790
intro 2439
dne 2440
intro 2441
mp 1645 1790 2442
imp 53 89
imp 865 2444
imp 2445 89
spec 1650 1 1790
mp 865 1790 1790
spec 53 1 1790
mp 53 2448 2449
intro 2450
mp 2446 2447 2451
intro 2452
mp 1652 1790 2453
= 17 51
= 51 17
= 51 1
imp 2457 89
imp 1743 2458
spec 194 51 1790
spec 2459 17 2460
mp 1470 2461 1790
refl 17
law 2463
subst 2015 17 51 1790 2464
mp 2456 2462 2465
intro 2466
spec 1643 17 1790
mp 1656 2468 1790
mp 2455 2467 2469
intro 2470
intro 2471
intro 2472
mp 1659 2454 2473
intro 2474
mp 1662 2443 2475
intro 2476
mp 1665 2403 2477
intro 2478
intro 2479
intro 2480
gen 2481
gen 2482
gen 2483
mp 1673 2383 2484
intro 2485
spec 1637 1 1790
spec 1636 51 2487
mp 1642 2488 1790
spec 92 1 1790
mp 92 2489 2490
intro 2491
gen 2492
mp 1644 2486 2493
intro 2494
= 17 1
imp 357 2496
imp 126 2497
spec 219 5 1790
spec 2498 1 2499
imp 197 126
imp 921 2501
spec 1627 5 1790
spec 2502 1 2503
mp 917 2504 1790
mp 197 2505 1790
mp 113 2500 2506
spec 1627 1 1790
spec 1626 5 2508
mp 361 2509 1790
mp 2037 2510 1790
mp 209 2507 2511
mp 109 1790 2512
intro 2513
refl 5
law 2515
subst 1612 5 0 1790 2516
subst 109 0 5 2517 1790
intro 2518
= 48 17
imp 2520 89
all 2521
imp 2522 89
spec 1633 5 1790
subst 493 1 0 1790 1790
mp 2523 2524 2525
mp 1405 2519 2526
subst 2433 1 5 2527 2435
mp 109 1790 2528
intro 2529
mp 197 2514 2530
intro 2531
dne 2532
mp 109 1790 2533
intro 2534
subst 2496 0 1 2436 1790
intro 2536
spec 1633 1 1790
subst 361 5 0 1790 1790
mp 1632 2538 2539
mp 196 2537 2540
mp 109 1790 2541
intro 2542
mp 2037 2535 2543
intro 2544
dne 2545
intro 2546
intro 2547
gen 2548
gen 2549
mp 1638 2495 2550
intro 2551
spec 49 1 1790
* 0 5
= 1 2554
refl 48
law 2556
subst 2555 48 5 1790 2557
subst 2496 48 0 2553 2558
mp 1405 1790 2559
intro 2560
gen 2561
mp 1631 1790 2562
intro 2563
dne 2564
intro 2565
gen 2566
mp 1634 2552 2567
intro 2568
+ 153 1
= 2570 17
imp 2571 89
all 2572
imp 2573 89
= 118 153
imp 2575 89
all 2576
imp 2577 89
= 133 151
imp 2579 89
all 2580
imp 2581 89
= 152 5
imp 2583 89
all 2584
imp 2585 89
imp 2586 712
imp 2582 2587
= 1334 17
imp 2589 89
all 2590
imp 2591 89
= 1334 5
imp 2593 89
all 2594
imp 2595 89
imp 113 2596
imp 2592 2597
all 2598
spec 130 17 1790
spec 2599 70 2600
spec 2588 5 2601
* 132 5
= 133 2603
imp 2604 89
all 2605
imp 2606 89
imp 322 2607
spec 352 17 1790
spec 2608 1 2609
imp 2405 322
imp 102 2611
spec 215 0 1790
spec 2612 1 2613
spec 102 1 1790
mp 102 2614 2615
refl 0
law 2617
subst 196 0 1 1790 2618
mp 196 1790 2619
intro 2620
mp 2405 2616 2621
mp 322 2610 2622
mp 2578 2602 2623
= 153 1
imp 2625 2586
spec 115 70 1790
spec 2626 5 2627
mp 914 2628 1790
mp 2574 2624 2629
intro 2630
* 17 0
mul0 17
law 2633
= 153 331
refl 70
law 2636
subst 2635 1 0 1790 2637
subst 2625 2632 0 2634 2638
= 1 153
subst 2640 70 5 1790 2637
subst 2496 70 0 2639 2641
mp 1405 1790 2642
intro 2643
mp 197 2631 2644
mp 122 1790 2645
intro 2646
gen 2647
mp 916 1790 2648
intro 2649
dne 2650
intro 2651
intro 2652
gen 2653
gen 2654
mp 1628 2569 2655
intro 2656
imp 997 322
all 2658
imp 1621 2659
all 2660
imp 969 322
all 2662
ind 1621
imp 256 850
all 2665
all 2666
imp 2667 958
imp 2668 89
imp 2669 89
imp 252 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 970
spec 972 5 1790
spec 2679 1 2680
mp 969 2681 1790
subst 2433 1 51 2682 2435
spec 97 51 1790
subst 322 51 1 2683 2684
intro 2685
gen 2686
mp 2663 2664 2687
= 174 1286
imp 2689 89
all 2690
imp 2691 89
imp 2692 1017
all 2693
all 2694
s 640
* 2696 5
s 2697
= 742 2698
imp 2699 89
all 2700
imp 2701 89
* 1 2698
+ 2703 117
= 17 2704
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
imp 2702 2709
imp 2710 89
imp 2711 89
imp 2695 2712
imp 2713 89
imp 2714 89
imp 252 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
* 1 132
= 5 2724
imp 2725 89
imp 2029 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2723 2731
imp 870 1105
all 2733
all 2734
imp 2735 986
imp 2736 89
imp 2737 89
imp 252 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
* 1 272
= 5 2747
imp 2748 89
imp 1269 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2746 2754
all 2755
spec 1058 17 1790
spec 2756 5 2757
spec 2732 1 2758
mp 997 2759 1790
mp 1049 1790 1790
intro 2761
intro 2762
mp 1051 1790 2763
intro 2764
dne 2765
subst 1612 5 1048 2766 2516
spec 329 1 1790
spec 328 117 2768
imp 2029 322
spec 2770 1 1790
mp 1047 1790 1790
intro 2772
intro 2773
mp 1051 1790 2774
intro 2775
dne 2776
mp 1047 2771 2777
mp 322 2769 2778
mp 437 2779 1790
subst 322 1048 5 2767 2780
mp 318 1790 2781
intro 2782
gen 2783
mp 1054 2760 2784
intro 2785
dne 2786
intro 2787
gen 2788
intro 2789
gen 2790
mp 2661 2688 2791
intro 2792
gen 2793
mp 1624 2657 2794
intro 2795
= 5 117
imp 2073 1223
imp 2145 1223
imp 1170 2091
all 2800
all 2801
imp 2802 1357
imp 2803 89
imp 2804 89
imp 252 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
= 1369 589
imp 2814 89
imp 2813 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
= 2115 17
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2189 2825
imp 2114 2826
imp 2827 89
imp 2820 2828
imp 2829 89
imp 2830 89
imp 2799 2831
imp 2832 89
imp 2833 89
imp 2798 2834
imp 2835 89
imp 2073 1499
imp 2145 1499
= 174 1239
imp 2839 89
all 2840
imp 2841 89
imp 2842 2091
all 2843
all 2844
s 767
* 2846 5
s 2847
= 742 2848
imp 2849 89
all 2850
imp 2851 89
* 1 2848
+ 2853 117
= 17 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2852 2859
imp 2860 89
imp 2861 89
imp 2845 2862
imp 2863 89
imp 2864 89
imp 252 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 2179
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2189 2120
imp 2114 2879
imp 2880 89
imp 2878 2881
imp 2882 89
imp 2883 89
imp 2838 2884
imp 2885 89
imp 2886 89
imp 2837 2887
imp 2888 89
= 17 132
imp 2889 2890
imp 2836 2891
imp 2143 1340
= 589 0
imp 2894 1340
imp 1282 2163
all 2896
all 2897
imp 2898 1302
imp 2899 89
imp 2900 89
imp 252 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
= 1048 596
imp 2910 89
imp 2909 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2894 89
= 2190 117
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2917 2922
imp 2188 2923
imp 2924 89
imp 2916 2925
imp 2926 89
imp 2927 89
imp 2895 2928
imp 2929 89
imp 2930 89
imp 2893 2931
imp 2932 89
imp 2894 1405
= 64 596
imp 2935 89
imp 2177 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2917 2195
imp 2188 2942
imp 2943 89
imp 2941 2944
imp 2945 89
imp 2946 89
imp 2934 2947
imp 2948 89
imp 2949 89
imp 2144 2950
imp 2951 89
imp 2952 1600
imp 2933 2953
all 2954
imp 2234 1499
= 596 0
imp 2957 1499
imp 2842 2252
all 2959
all 2960
imp 2961 2862
imp 2962 89
imp 2963 89
imp 252 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
= 1048 767
imp 2973 89
imp 2972 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2957 89
= 2276 117
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2980 2985
imp 2275 2986
imp 2987 89
imp 2979 2988
imp 2989 89
imp 2990 89
imp 2958 2991
imp 2992 89
imp 2993 89
imp 2956 2994
imp 2995 89
imp 2957 1405
= 64 767
imp 2998 89
imp 2266 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2980 2281
imp 2275 3005
imp 3006 89
imp 3004 3007
imp 3008 89
imp 3009 89
imp 2997 3010
imp 3011 89
imp 3012 89
imp 2235 3013
imp 3014 89
= 132 5
imp 3015 3016
imp 2996 3017
all 3018
all 3019
+ 1239 1
= 3021 51
imp 3022 89
all 3023
imp 3024 89
imp 3025 1340
= 767 0
imp 3027 1340
v n15
* 5 3029
s 3030
+ 3031 1
= 3032 278
imp 3033 89
all 3034
imp 3035 89
+ 283 3030
= 132 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3036 3042
imp 3043 89
imp 271 3044
imp 1282 3045
all 3046
all 3047
imp 3048 1302
imp 3049 89
imp 3050 89
imp 252 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
= 1048 800
imp 3060 89
imp 3059 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
= 237 1239
imp 3067 89
all 3068
imp 3069 89
imp 3027 89
* 1239 1
= 3072 117
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3071 3077
imp 3070 3078
imp 3079 89
imp 3066 3080
imp 3081 89
imp 3082 89
imp 3028 3083
imp 3084 89
imp 3085 89
imp 3026 3086
imp 3087 89
imp 3025 1405
imp 3027 1405
imp 1001 3045
all 3091
all 3092
imp 3093 1036
imp 3094 89
imp 3095 89
imp 252 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
= 64 800
imp 3105 89
imp 3104 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
= 3072 5
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3071 3116
imp 3070 3117
imp 3118 89
imp 3111 3119
imp 3120 89
imp 3121 89
imp 3090 3122
imp 3123 89
imp 3124 89
imp 3089 3125
imp 3126 89
imp 3127 1600
imp 3088 3128
all 3129
all 3130
all 3131
+ 1501 1
= 3133 51
imp 3134 89
all 3135
imp 3136 89
imp 3137 1340
v n16
* 5 3139
s 3140
+ 3141 1
= 3142 278
imp 3143 89
all 3144
imp 3145 89
+ 283 3140
= 132 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3146 3152
imp 3153 89
imp 271 3154
imp 1282 3155
all 3156
all 3157
imp 3158 1302
imp 3159 89
imp 3160 89
imp 252 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 1533
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
= 237 1501
imp 3175 89
all 3176
imp 3177 89
* 1501 1
= 3179 117
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 1543 3184
imp 3178 3185
imp 3186 89
imp 3174 3187
imp 3188 89
imp 3189 89
imp 1500 3190
imp 3191 89
imp 3192 89
imp 3138 3193
imp 3194 89
imp 3137 1405
imp 1001 3155
all 3197
all 3198
imp 3199 1036
imp 3200 89
imp 3201 89
imp 252 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 1578
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
= 3179 5
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 1543 3220
imp 3178 3221
imp 3222 89
imp 3215 3223
imp 3224 89
imp 3225 89
imp 1562 3226
imp 3227 89
imp 3228 89
imp 3196 3229
imp 3230 89
imp 3231 1600
imp 3195 3232
all 3233
all 3234
all 3235
all 3236
spec 1607 272 1790
spec 3237 132 3238
spec 3132 5 3239
spec 3020 1 3240
spec 2955 117 3241
spec 2892 17 3242
mp 1599 3243 1790
mp 1560 3244 1790
mp 2797 1790 3245
intro 3246
gen 3247
mp 1610 1790 3248
intro 3249
dne 3250
intro 3251
gen 3252
intro 3253
gen 3254
gen 3255
gen 3256
gen 3257
mp 1619 2796 3258
intro 3259
imp 1497 89
= 25 132
imp 3262 89
all 3263
imp 3264 89
= 8 272
imp 3266 89
all 3267
imp 3268 89
= 132 1
imp 3269 3270
imp 2596 3271
spec 219 117 1790
spec 3272 5 3273
= 59 589
imp 3275 89
all 3276
imp 3277 89
imp 1531 3278
all 3279
imp 3280 1319
imp 1319 3280
imp 3282 89
imp 3281 3283
imp 1576 1577
all 3285
imp 2813 2178
all 3287
= 59 596
imp 3289 89
all 3290
imp 3291 89
imp 2873 3292
all 3293
= 1334 117
imp 3295 89
all 3296
imp 3297 89
imp 3294 3298
imp 3298 3294
imp 3300 89
imp 3299 3301
imp 3302 89
imp 2120 3303
imp 3288 3304
imp 2189 3305
imp 2114 3306
imp 2177 2935
all 3308
= 174 1501
imp 3310 89
all 3311
imp 3312 89
imp 3313 2163
all 3314
all 3315
s 800
* 3317 5
s 3318
= 742 3319
imp 3320 89
all 3321
imp 3322 89
* 1 3319
+ 3324 117
= 17 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3323 3330
imp 3331 89
imp 3332 89
imp 3316 3333
imp 3334 89
imp 3335 89
imp 252 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
= 59 767
imp 3345 89
all 3346
imp 3347 89
imp 3344 3348
all 3349
= 1493 17
imp 3351 89
all 3352
imp 3353 89
imp 3350 3354
imp 3354 3350
imp 3356 89
imp 3355 3357
imp 3358 89
imp 2195 3359
imp 3309 3360
imp 2917 3361
imp 2188 3362
all 3363
imp 2266 1270
all 3365
= 174 2075
imp 3367 89
all 3368
imp 3369 89
imp 3370 2252
all 3371
all 3372
s 1239
* 3374 5
s 3375
= 742 3376
imp 3377 89
all 3378
imp 3379 89
* 1 3376
+ 3381 117
= 17 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 3380 3387
imp 3388 89
imp 3389 89
imp 3373 3390
imp 3391 89
imp 3392 89
imp 252 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 574
all 3402
= 2069 17
imp 3404 89
all 3405
imp 3406 89
imp 3403 3407
imp 3407 3403
imp 3409 89
imp 3408 3410
imp 3411 89
imp 2281 3412
imp 3366 3413
imp 1224 3414
imp 2275 3415
all 3416
all 3417
imp 3104 1270
all 3419
imp 3059 574
all 3421
imp 3422 1319
imp 1319 3422
imp 3424 89
imp 3423 3425
imp 3426 89
imp 3116 3427
imp 3420 3428
imp 1224 3429
imp 3070 3430
all 3431
all 3432
all 3433
spec 1332 272 1790
spec 3434 117 3435
spec 3418 132 3436
spec 3364 5 3437
spec 3307 1 3438
= 2069 5
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
= 7 596
imp 3445 89
all 3446
imp 3447 89
imp 3444 3448
spec 636 272 1790
spec 3449 51 3450
mp 3261 3451 1790
mp 1542 3439 3452
mp 1543 3453 1790
imp 2813 2179
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 2881
imp 3460 89
imp 3461 89
imp 2799 3462
imp 3463 89
imp 3464 89
imp 2798 3465
imp 3466 89
imp 3467 3288
imp 2952 3309
all 3469
imp 2266 1408
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 1224 2281
imp 2275 3476
imp 3477 89
imp 3475 3478
imp 3479 89
imp 3480 89
imp 1407 3481
imp 3482 89
imp 3483 89
imp 2235 3484
imp 3485 89
imp 3486 3366
all 3487
all 3488
spec 1439 272 1790
spec 3489 132 3490
spec 3470 5 3491
spec 3468 1 3492
mp 1599 3493 1790
mp 3286 3454 3494
imp 3467 2880
imp 2952 2943
all 3497
imp 3486 3477
all 3499
all 3500
spec 1444 272 1790
spec 3501 132 3502
spec 3498 5 3503
spec 3496 1 3504
mp 1599 3505 1790
mp 1542 3506 3452
mp 1543 3507 1790
mp 1588 3495 3508
mp 3281 1790 1790
intro 3510
intro 3511
mp 3284 3509 3512
intro 3513
dne 3514
imp 2889 3294
imp 2177 3348
all 3517
imp 2952 3518
all 3519
imp 2266 574
all 3521
imp 3486 3522
all 3523
all 3524
spec 1451 272 1790
spec 3525 132 3526
spec 3520 117 3527
spec 3516 17 3528
mp 1560 3529 1790
mp 3280 3515 3530
mp 1319 3274 3531
imp 1576 3278
all 3533
imp 3534 3265
imp 3265 3534
imp 3536 89
imp 3535 3537
imp 1531 1532
all 3539
imp 2873 2178
all 3541
imp 2813 3292
all 3543
= 118 272
imp 3545 89
all 3546
imp 3547 89
imp 3544 3548
imp 3548 3544
imp 3550 89
imp 3549 3551
imp 3552 89
imp 2120 3553
imp 3542 3554
imp 2189 3555
imp 2114 3556
imp 2909 3348
all 3558
imp 3559 1319
imp 1319 3559
imp 3561 89
imp 3560 3562
imp 3563 89
imp 2195 3564
imp 3309 3565
imp 2917 3566
imp 2188 3567
all 3568
imp 2972 574
all 3570
imp 3571 2592
imp 2592 3571
imp 3573 89
imp 3572 3574
imp 3575 89
imp 2281 3576
imp 3366 3577
imp 1224 3578
imp 2275 3579
all 3580
all 3581
spec 3434 5 3435
spec 3582 132 3583
spec 3569 117 3584
spec 3557 17 3585
mp 1542 3586 3452
mp 1543 3587 1790
imp 2889 3542
spec 3470 117 3491
spec 3589 17 3590
mp 1560 3591 1790
mp 3540 3588 3592
imp 2889 2880
spec 3498 117 3503
spec 3594 17 3595
mp 1560 3596 1790
mp 1542 3597 3452
mp 1543 3598 1790
mp 1549 3593 3599
mp 3535 1790 1790
intro 3601
intro 3602
mp 3538 3600 3603
intro 3604
dne 3605
imp 3467 3544
spec 3520 5 3527
spec 3607 1 3608
mp 1599 3609 1790
mp 3534 3606 3610
mp 3265 3532 3611
mp 1600 1790 3612
intro 3613
imp 1576 1461
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 1471 1588
imp 1542 3620
imp 3621 89
imp 3619 3622
imp 3623 89
imp 3624 89
imp 1459 3625
imp 3626 89
imp 3627 89
imp 1561 3628
imp 3629 89
imp 1458 1223
imp 2813 1461
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 1471 2120
imp 2114 3637
imp 3638 89
imp 3636 3639
imp 3640 89
imp 3641 89
imp 3631 3642
imp 3643 89
imp 3644 89
imp 2798 3645
imp 3646 89
imp 3647 1223
imp 2177 1461
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 1471 2195
imp 2188 3654
imp 3655 89
imp 3653 3656
imp 3657 89
imp 3658 89
imp 1459 3659
imp 3660 89
imp 3661 89
imp 2144 3662
imp 3663 89
imp 3664 1405
all 3665
spec 1486 272 1790
spec 3666 5 3667
spec 3648 1 3668
imp 196 1223
= 1369 5
imp 3671 89
imp 2813 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 197 2825
imp 2114 3678
imp 3679 89
imp 3677 3680
imp 3681 89
imp 3682 89
imp 3670 3683
imp 3684 89
imp 3685 89
imp 2798 3686
imp 3687 89
subst 3688 132 0 1790 1790
mp 3630 3669 3689
subst 1612 5 0 3690 2516
imp 1458 1340
= 1048 0
imp 3693 89
imp 1531 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 1471 1549
imp 1542 3700
imp 3701 89
imp 3699 3702
imp 3703 89
imp 3704 89
imp 3692 3705
imp 3706 89
imp 3707 89
imp 1498 3708
imp 3709 89
imp 1458 1499
imp 2873 1461
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 3639
imp 3717 89
imp 3718 89
imp 3711 3719
imp 3720 89
imp 3721 89
imp 2837 3722
imp 3723 89
imp 3724 1499
spec 3666 117 3667
spec 3725 17 3726
imp 196 1499
= 2724 5
imp 3729 89
imp 2873 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
= 2115 132
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 197 3740
imp 2114 3741
imp 3742 89
imp 3735 3743
imp 3744 89
imp 3745 89
imp 3728 3746
imp 3747 89
imp 3748 89
imp 2837 3749
imp 3750 89
subst 3751 132 0 1790 1790
mp 3710 3727 3752
subst 3270 0 5 3691 3753
mp 1600 1790 3754
intro 3755
mp 1543 3614 3756
intro 3757
dne 3758
mp 1600 1790 3759
intro 3760
imp 3467 2798
imp 2952 2144
all 3763
imp 3486 2235
all 3765
all 3766
spec 1491 272 1790
spec 3767 132 3768
spec 3764 5 3769
spec 3762 1 3770
mp 1599 3771 1790
mp 1497 3772 1790
subst 1612 5 0 3773 2516
imp 2889 2837
spec 3764 117 3769
spec 3775 17 3776
mp 1560 3777 1790
mp 1497 3778 1790
subst 3270 0 5 3774 3779
mp 1600 1790 3780
intro 3781
mp 3261 3761 3782
intro 3783
dne 3784
intro 3785
intro 3786
gen 3787
gen 3788
gen 3789
gen 3790
gen 3791
gen 3792
mp 1608 3260 3793
intro 3794
mp 1404 1790 1790
intro 3796
mp 1425 1790 1790
intro 3798
intro 3799
mp 1427 1790 3800
intro 3801
dne 3802
mp 1425 3797 3803
intro 3804
mp 1413 1790 1790
intro 3806
intro 3807
mp 1427 1790 3808
intro 3809
dne 3810
mp 1413 3805 3811
intro 3812
mp 1428 1790 1790
intro 3814
intro 3815
mp 1430 1790 3816
intro 3817
dne 3818
mp 1428 3813 3819
intro 3820
mp 1407 1790 1790
intro 3822
intro 3823
mp 1430 1790 3824
intro 3825
dne 3826
mp 1407 3821 3827
intro 3828
mp 1431 1790 1790
intro 3830
intro 3831
mp 1433 1790 3832
intro 3833
dne 3834
mp 1431 3829 3835
intro 3836
mp 1406 1790 1790
intro 3838
intro 3839
mp 1433 1790 3840
intro 3841
dne 3842
mp 1406 3837 3843
intro 3844
mp 1434 3845 1790
intro 3846
intro 3847
gen 3848
gen 3849
gen 3850
gen 3851
mp 1492 3795 3852
intro 3853
mp 1458 1790 2618
intro 3855
mp 1474 1790 1790
intro 3857
intro 3858
mp 1476 1790 3859
intro 3860
dne 3861
mp 1474 3856 3862
intro 3863
mp 1466 1790 1790
intro 3865
intro 3866
mp 1476 1790 3867
intro 3868
dne 3869
mp 1466 3864 3870
intro 3871
mp 1477 1790 1790
intro 3873
intro 3874
mp 1479 1790 3875
intro 3876
dne 3877
mp 1477 3872 3878
intro 3879
mp 1459 1790 1790
intro 3881
intro 3882
mp 1479 1790 3883
intro 3884
dne 3885
mp 1459 3880 3886
intro 3887
mp 1480 1790 1790
intro 3889
intro 3890
mp 1482 1790 3891
intro 3892
dne 3893
mp 1480 3888 3894
intro 3895
mp 1457 1790 1790
intro 3897
intro 3898
mp 1482 1790 3899
intro 3900
dne 3901
mp 1457 3896 3902
intro 3903
mp 1483 3904 1790
intro 3905
gen 3906
gen 3907
gen 3908
mp 1487 3854 3909
intro 3910
spec 572 5 1790
imp 1368 1370
imp 1560 3913
imp 2873 2815
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 2828
imp 3920 89
imp 3921 89
imp 2838 3922
imp 3923 89
imp 3924 89
imp 2837 3925
imp 3926 89
imp 1531 1577
imp 3927 3928
all 3929
imp 2143 1223
imp 2894 1223
imp 1170 2163
all 3933
all 3934
imp 3935 1357
imp 3936 89
imp 3937 89
imp 252 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
= 1369 596
imp 3947 89
imp 3946 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
= 2190 17
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 2917 3958
imp 2188 3959
imp 3960 89
imp 3953 3961
imp 3962 89
imp 3963 89
imp 3932 3964
imp 3965 89
imp 3966 89
imp 3931 3967
imp 3968 89
imp 2105 2178
imp 3969 3970
all 3971
all 3972
imp 2234 1223
imp 1170 2252
all 3975
all 3976
imp 3977 1357
imp 3978 89
imp 3979 89
imp 252 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 1371
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
= 2276 17
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 1377 3998
imp 2275 3999
imp 4000 89
imp 3993 4001
imp 4002 89
imp 4003 89
imp 1341 4004
imp 4005 89
imp 4006 89
imp 3974 4007
imp 4008 89
imp 2177 1270
imp 4009 4010
all 4011
all 4012
all 4013
spec 1399 132 1790
spec 4014 117 4015
spec 3973 17 4016
spec 3930 5 4017
spec 3914 1 4018
mp 1393 4019 1790
mp 1214 4020 1790
mp 1270 3912 4021
intro 4022
intro 4023
gen 4024
intro 4025
gen 4026
gen 4027
gen 4028
gen 4029
mp 1452 3911 4030
intro 4031
mp 1417 1790 1790
mp 1224 4033 1790
intro 4034
mp 1425 4035 3803
intro 4036
mp 1413 4037 3811
intro 4038
mp 1428 4039 3819
intro 4040
mp 1407 4041 3827
intro 4042
mp 1431 4043 3835
intro 4044
mp 1406 4045 3843
intro 4046
mp 1434 4047 1790
intro 4048
intro 4049
intro 4050
gen 4051
gen 4052
gen 4053
gen 4054
mp 1445 4032 4055
intro 4056
intro 4021
gen 4058
intro 4059
gen 4060
gen 4061
gen 4062
gen 4063
mp 1440 4057 4064
intro 4065
* 5 17
= 4067 132
imp 1344 1189
imp 4069 89
imp 4070 89
imp 252 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
= 639 1288
imp 4080 89
all 4081
imp 4082 89
+ 1293 132
= 17 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4083 4089
imp 4090 89
imp 4091 89
imp 1520 4092
imp 4093 89
imp 4094 89
imp 252 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 1531 109
imp 4103 4104
= 639 2848
imp 4106 89
all 4107
imp 4108 89
+ 2853 132
= 17 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4109 4115
imp 4116 89
imp 4117 89
imp 2845 4118
imp 4119 89
imp 4120 89
imp 252 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 2873 109
imp 4129 4130
all 4131
imp 2166 1072
imp 4133 89
imp 4134 89
imp 252 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 2177 109
imp 4143 4144
all 4145
all 4146
spec 1088 272 1790
spec 4147 117 4148
spec 4132 1 4149
spec 4105 5 4150
mp 1368 4151 1790
mp 4079 4152 1790
subst 1532 1 5 4153 1790
intro 4154
mp 1370 1790 1790
intro 4156
intro 4157
mp 1372 1790 4158
intro 4159
dne 4160
mp 1370 4155 4161
intro 4162
mp 1368 1790 1790
intro 4164
intro 4165
mp 1372 1790 4166
intro 4167
dne 4168
mp 1368 4163 4169
intro 4170
mp 1373 4171 1790
mp 4068 1790 4172
intro 4173
gen 4174
mp 1375 1790 4175
intro 4176
dne 4177
intro 4178
mp 1384 1790 1790
intro 4180
intro 4181
mp 1386 1790 4182
intro 4183
dne 4184
mp 1384 4179 4185
intro 4186
mp 1376 1790 1790
intro 4188
intro 4189
mp 1386 1790 4190
intro 4191
dne 4192
mp 1376 4187 4193
intro 4194
mp 1387 1790 1790
intro 4196
intro 4197
mp 1389 1790 4198
intro 4199
dne 4200
mp 1387 4195 4201
intro 4202
mp 1341 1790 1790
intro 4204
intro 4205
mp 1389 1790 4206
intro 4207
dne 4208
mp 1341 4203 4209
intro 4210
mp 1390 1790 1790
intro 4212
intro 4213
mp 1392 1790 4214
intro 4215
dne 4216
mp 1390 4211 4217
intro 4218
mp 1339 1790 1790
intro 4220
intro 4221
mp 1392 1790 4222
intro 4223
dne 4224
mp 1339 4219 4225
intro 4226
mp 1393 4227 1790
intro 4228
intro 4229
gen 4230
gen 4231
gen 4232
gen 4233
gen 4234
mp 1400 4066 4235
intro 4236
imp 1269 89
all 4238
imp 760 1517
all 4240
all 4241
imp 4242 854
imp 4243 89
imp 4244 89
imp 252 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
spec 912 132 1790
spec 4256 5 4257
imp 2842 1517
all 4259
all 4260
imp 4261 2862
imp 4262 89
imp 4263 89
imp 252 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 760 2091
all 4275
all 4276
imp 4277 854
imp 4278 89
imp 4279 89
imp 252 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
spec 912 272 1790
spec 4291 132 4292
* 17 596
* 4294 1
= 4295 272
imp 4296 89
all 4297
imp 4298 89
= 2115 117
imp 4300 89
all 4301
imp 4302 89
* 17 117
= 4295 4304
imp 4305 89
all 4306
imp 4307 89
* 117 767
* 4309 1
= 4310 153
imp 4311 89
all 4312
imp 4313 89
imp 4314 2194
imp 1224 4315
* 151 1
= 4317 2603
imp 4318 89
all 4319
imp 4320 89
imp 4321 917
imp 1377 4322
all 4323
spec 1233 5 1790
spec 4324 589 4325
spec 4316 17 4326
= 272 1
spec 49 17 1790
subst 3693 0 5 2517 4329
= 1 4304
refl 4067
law 4332
subst 4331 4067 132 1790 4333
subst 4328 4067 0 4330 4334
mp 1499 1790 4335
intro 4336
mp 2037 4327 4337
= 4310 5
imp 4339 89
all 4340
imp 4341 89
subst 4342 132 4067 4334 1790
mp 4308 4338 4343
mp 4303 1790 4344
intro 4345
= 4295 5
imp 4347 89
all 4348
imp 4349 89
= 4310 17
imp 4351 89
all 4352
imp 4353 89
imp 917 4342
imp 4354 4355
* 132 800
* 4357 1
= 4358 17
imp 4359 89
all 4360
imp 4361 89
= 4358 5
imp 4363 89
all 4364
imp 4365 89
imp 917 4366
imp 4362 4367
all 4368
spec 925 927 1790
spec 4369 1 4370
spec 4356 132 4371
= 174 2846
imp 4373 89
all 4374
imp 4375 89
imp 4376 1517
all 4377
all 4378
s 4357
+ 4380 1
s 866
* 4382 5
s 4383
= 4381 4384
imp 4385 89
all 4386
imp 4387 89
* 1 4384
+ 4389 4357
= 17 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 4388 4395
imp 4396 89
imp 4397 89
imp 4379 4398
imp 4399 89
imp 4400 89
imp 252 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
= 639 589
imp 4410 89
all 4411
imp 4412 89
= 1855 596
imp 4414 89
all 4415
imp 4416 89
= 174 3317
imp 4418 89
all 4419
imp 4420 89
imp 4421 2091
all 4422
all 4423
* 272 1239
s 4425
+ 4426 1
s 1286
* 4428 5
s 4429
= 4427 4430
imp 4431 89
all 4432
imp 4433 89
* 1 4430
+ 4435 4425
= 17 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4434 4441
imp 4442 89
imp 4443 89
imp 4424 4444
imp 4445 89
imp 4446 89
imp 252 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 3313 2091
all 4456
all 4457
imp 4458 3333
imp 4459 89
imp 4460 89
imp 252 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 4342
imp 4455 4470
imp 4417 4471
+ 866 1
= 4473 767
imp 4474 89
all 4475
imp 4476 89
= 174 3374
imp 4478 89
all 4479
imp 4480 89
imp 4481 2163
all 4482
all 4483
s 2846
* 4485 5
s 4486
= 639 4487
imp 4488 89
all 4489
imp 4490 89
* 1 4487
+ 4492 132
= 17 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4491 4498
imp 4499 89
imp 4500 89
imp 4484 4501
imp 4502 89
imp 4503 89
imp 252 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 3370 2163
all 4513
all 4514
imp 4515 3390
imp 4516 89
imp 4517 89
imp 252 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 917
imp 4512 4527
imp 4477 4528
all 4529
+ 1286 1
= 4531 117
imp 4532 89
all 4533
imp 4534 89
s 1501
= 174 4536
imp 4537 89
all 4538
imp 4539 89
imp 4540 2252
all 4541
all 4542
s 3317
* 4544 5
s 4545
= 639 4546
imp 4547 89
all 4548
imp 4549 89
* 1 4546
+ 4551 132
= 17 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 4550 4557
imp 4558 89
imp 4559 89
imp 4543 4560
imp 4561 89
imp 4562 89
imp 252 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 2266 917
imp 4571 4572
imp 4535 4573
all 4574
all 4575
imp 1170 3045
all 4577
all 4578
imp 4579 1189
imp 4580 89
imp 4581 89
imp 252 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 3104 917
imp 4590 4591
imp 137 4592
all 4593
all 4594
all 4595
spec 1221 589 1790
spec 4596 376 4597
spec 4576 272 4598
spec 4530 927 4599
spec 4472 1 4600
= 1493 132
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
spec 3449 117 3450
mp 4606 4607 1790
mp 4413 4601 4608
imp 1170 1517
all 4610
all 4611
imp 4612 1189
imp 4613 89
imp 4614 89
imp 252 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 1282 2091
all 4624
all 4625
imp 4626 1302
imp 4627 89
imp 4628 89
imp 252 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
* 117 1239
s 4638
+ 4639 1
= 4640 4430
imp 4641 89
all 4642
imp 4643 89
+ 4435 4638
= 17 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 4644 4650
imp 4651 89
imp 4652 89
imp 4424 4653
imp 4654 89
imp 4655 89
imp 252 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4637 4664
imp 760 2163
all 4666
all 4667
imp 4668 854
imp 4669 89
imp 4670 89
imp 252 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 870 2163
all 4680
all 4681
* 117 1501
s 4683
+ 4684 1
= 4685 879
imp 4686 89
all 4687
imp 4688 89
+ 884 4683
= 17 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4689 4695
imp 4696 89
imp 4697 89
imp 4682 4698
imp 4699 89
imp 4700 89
imp 252 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4679 4709
all 4710
spec 907 589 1790
spec 4711 117 4712
spec 4665 5 4713
mp 4623 4714 1790
mp 4409 4609 4715
mp 4272 4716 1790
mp 4350 4372 4717
imp 4469 3278
spec 4719 1 1790
mp 4272 4720 1790
mp 445 4718 4721
mp 4299 4346 4722
intro 4723
imp 4637 1532
spec 4725 5 1790
mp 4623 4726 1790
mp 4068 4724 4727
mp 89 1790 4728
intro 4729
gen 4730
mp 4274 4293 4731
intro 4732
dne 4733
mp 89 1790 4734
intro 4735
gen 4736
mp 4239 4258 4737
intro 4738
dne 4739
intro 4740
dne 4741
intro 4742
mp 1320 1790 4743
imp 4612 1357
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
imp 4755 89
all 4756
spec 4291 17 4292
= 70 272
imp 4759 89
all 4760
imp 4761 89
= 1418 17
imp 4763 89
all 4764
imp 4765 89
imp 917 1422
imp 4766 4767
all 4768
spec 925 5 1790
spec 4769 1 4770
spec 923 132 4771
imp 4261 4118
imp 4773 89
imp 4774 89
imp 252 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
= 2069 272
imp 4784 89
all 4785
imp 4786 89
= 1855 3319
imp 4788 89
all 4789
imp 4790 89
+ 3324 272
= 17 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4791 4797
imp 4798 89
imp 4799 89
imp 4458 4800
imp 4801 89
imp 4802 89
imp 252 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4637 921
imp 4811 4812
imp 4787 4813
= 2139 589
imp 4815 89
all 4816
imp 4817 89
= 639 3376
imp 4819 89
all 4820
imp 4821 89
+ 3381 132
= 17 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 4822 4828
imp 4829 89
imp 4830 89
imp 4515 4831
imp 4832 89
imp 4833 89
imp 252 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 2842 2163
all 4843
all 4844
imp 4845 2862
imp 4846 89
imp 4847 89
imp 252 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 917
imp 4842 4857
imp 4818 4858
all 4859
= 2230 117
imp 4861 89
all 4862
imp 4863 89
= 174 2147
imp 4865 89
all 4866
imp 4867 89
imp 4868 2252
all 4869
all 4870
* 4536 5
s 4872
= 639 4873
imp 4874 89
all 4875
imp 4876 89
* 1 4873
+ 4878 132
= 17 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4877 4884
imp 4885 89
imp 4886 89
imp 4871 4887
imp 4888 89
imp 4889 89
imp 252 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 4572
imp 4864 4899
all 4900
all 4901
spec 4596 272 4597
spec 4902 117 4903
spec 4860 5 4904
spec 4814 1 4905
mp 4605 4906 1790
mp 4783 4907 1790
mp 4755 4908 1790
mp 917 4772 4909
spec 443 17 1790
spec 4725 1 1790
mp 4755 4912 1790
mp 1370 4911 4913
intro 4914
mp 445 4910 4915
mp 4762 1790 4916
intro 4917
gen 4918
mp 4757 4758 4919
intro 4920
dne 4921
intro 4922
gen 4923
intro 4924
mp 1321 4744 4925
intro 4926
intro 4927
intro 4928
intro 4929
intro 4930
gen 4931
gen 4932
gen 4933
gen 4934
gen 4935
mp 1333 4237 4936
intro 4937
spec 333 1 1790
= 132 198
imp 4940 89
all 4941
spec 203 117 1790
mp 1377 4943 1790
= 153 17
* 153 198
= 4946 225
* 151 198
* 117 198
= 4948 4949
= 151 117
imp 4950 4951
* 1128 198
= 4953 226
= 1128 5
imp 4954 4955
all 4956
spec 234 153 1790
spec 4957 17 4958
spec 4952 1 4959
= 4317 331
* 151 272
= 4962 1
* 132 117
* 4964 5
* 17 132
* 272 132
* 4967 17
= 4968 1
= 1273 2747
spec 66 132 1790
spec 4970 17 4971
subst 4969 151 4966 4972 1790
* 5 1959
= 1 4968
* 1959 5
* 132 272
* 4977 17
= 4978 1
* 5 132
* 117 4980
* 17 272
* 132 4982
= 4983 1
* 5 117
* 4985 132
* 4966 1
* 17 1418
= 4987 4988
* 153 1
* 117 59
= 4990 4991
all 4992
spec 86 5 1790
spec 4993 117 4994
spec 4989 132 4995
* 153 132
= 4962 2747
= 1418 2724
spec 66 117 1790
spec 4999 5 5000
refl 4997
law 5002
subst 4998 153 4985 5001 5003
= 1 4962
* 132 70
= 4317 5006
* 272 5
* 5008 1
* 272 59
= 5009 5010
all 5011
spec 86 117 1790
spec 5012 5 5013
spec 5007 132 5014
subst 5005 4997 4981 5015 5003
subst 4984 4997 4986 5004 5016
subst 4984 4986 4974 4996 5017
* 117 2603
* 272 17
* 132 5020
= 5021 1418
spec 4970 5 4971
refl 5019
law 5024
subst 5022 2603 4980 5023 5025
* 4977 1
* 132 1273
= 5027 5028
spec 5012 132 5013
spec 5029 5 5030
subst 4979 5019 4981 5026 5031
subst 4979 4981 4974 5018 5032
= 4968 1369
spec 4970 117 4971
refl 4965
law 5036
subst 5034 4964 1959 5035 5037
subst 4969 4976 4974 5033 5038
subst 4975 4965 4974 5039 5037
subst 4963 4986 4974 4996 5004
subst 4963 4974 4965 5040 5041
subst 4963 4965 4966 4973 5042
subst 4961 132 198 1790 5043
mp 4947 4960 5044
mp 4945 1790 5045
intro 5046
gen 5047
mp 4942 4944 5048
intro 5049
dne 5050
mp 914 4939 5051
intro 5052
mp 335 1790 5053
intro 5054
gen 5055
mp 1228 1790 5056
intro 5057
dne 5058
intro 5059
intro 5060
gen 5061
gen 5062
gen 5063
mp 1234 4938 5064
intro 5065
spec 4291 1 4292
= 1418 117
imp 5068 89
all 5069
imp 5070 89
= 1855 1288
imp 5072 89
all 5073
imp 5074 89
+ 1293 272
= 17 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5075 5081
imp 5082 89
imp 5083 89
imp 1520 5084
imp 5085 89
imp 5086 89
imp 252 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
* 589 117
s 5096
+ 5097 1
= 5098 1288
imp 5099 89
all 5100
imp 5101 89
+ 1293 5096
= 17 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 5102 5108
imp 5109 89
imp 5110 89
imp 1520 5111
imp 5112 89
imp 5113 89
imp 252 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
* 596 132
s 5123
+ 5124 1
= 5125 2848
imp 5126 89
all 5127
imp 5128 89
+ 2853 5123
= 17 5130
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 5129 5135
imp 5136 89
imp 5137 89
imp 2845 5138
imp 5139 89
imp 5140 89
imp 252 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
= 2603 1
imp 2873 5150
imp 5149 5151
= 639 3319
imp 5153 89
all 5154
imp 5155 89
+ 3324 132
= 17 5157
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 5156 5162
imp 5163 89
imp 5164 89
imp 3316 5165
imp 5166 89
imp 5167 89
imp 252 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 3344 109
imp 5176 5177
all 5178
imp 2255 1072
imp 5180 89
imp 5181 89
imp 252 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 2266 109
imp 5190 5191
all 5192
all 5193
spec 1088 589 1790
spec 5194 132 5195
spec 5179 331 5196
spec 5152 17 5197
imp 588 2091
all 5199
all 5200
* 376 5
s 5202
= 5125 5203
imp 5204 89
all 5205
imp 5206 89
* 1 5203
+ 5208 5123
= 17 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5207 5214
imp 5215 89
imp 5216 89
imp 5201 5217
imp 5218 89
imp 5219 89
imp 252 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
+ 1501 596
= 174 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 2091
all 5234
all 5235
* 596 117
s 5237
+ 5238 1
+ 800 272
s 5240
* 5241 5
s 5242
= 5239 5243
imp 5244 89
all 5245
imp 5246 89
* 1 5243
+ 5248 5237
= 17 5249
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 5247 5254
imp 5255 89
imp 5256 89
imp 5236 5257
imp 5258 89
imp 5259 89
imp 252 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 2105 5268
+ 2075 589
= 174 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 2163
all 5275
all 5276
* 767 117
s 5278
+ 5279 1
+ 1239 132
s 5281
* 5282 5
s 5283
= 5280 5284
imp 5285 89
all 5286
imp 5287 89
* 1 5284
+ 5289 5278
= 17 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5288 5295
imp 5296 89
imp 5297 89
imp 5277 5298
imp 5299 89
imp 5300 89
imp 252 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 4679 5309
all 5310
= 4473 2848
imp 5312 89
all 5313
imp 5314 89
+ 2853 589
= 17 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5315 5321
imp 5322 89
imp 5323 89
imp 4261 5324
imp 5325 89
imp 5326 89
imp 252 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 760 2252
all 5336
all 5337
imp 5338 854
imp 5339 89
imp 5340 89
imp 252 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
+ 2147 589
= 174 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 2252
all 5355
all 5356
+ 1501 132
s 5358
* 5359 5
s 5360
= 1130 5361
imp 5362 89
all 5363
imp 5364 89
* 1 5361
+ 5366 1128
= 17 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5365 5372
imp 5373 89
imp 5374 89
imp 5357 5375
imp 5376 89
imp 5377 89
imp 252 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5349 5386
all 5387
all 5388
imp 4469 5389
imp 760 3045
all 5391
all 5392
imp 5393 854
imp 5394 89
imp 5395 89
imp 252 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 1124 3045
all 5405
all 5406
imp 5407 1148
imp 5408 89
imp 5409 89
imp 252 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5404 5418
all 5419
all 5420
imp 4679 5421
all 5422
spec 1165 589 1790
spec 5423 272 5424
spec 5390 117 5425
mp 5335 5426 1790
spec 5311 5 5427
spec 5269 1 5428
mp 4253 5429 1790
subst 5228 552 132 1790 5430
mp 5122 5198 5431
mp 5095 5432 1790
= 331 331
= 1418 2603
imp 5435 89
spec 5436 1 1790
refl 331
law 5438
mp 5434 5437 5439
intro 5440
subst 1277 331 17 5433 5441
mp 5071 1790 5442
intro 5443
gen 5444
mp 4255 5067 5445
intro 5446
dne 5447
mp 335 1790 5448
intro 5449
gen 5450
mp 136 1790 5451
intro 5452
dne 5453
intro 5454
intro 5455
intro 5456
gen 5457
gen 5458
gen 5459
gen 5460
gen 5461
mp 1222 5066 5462
intro 5463
+ 767 866
= 174 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 1105
all 5470
all 5471
+ 589 638
s 5473
* 5474 5
s 5475
= 1130 5476
imp 5477 89
all 5478
imp 5479 89
* 1 5476
+ 5481 1128
= 17 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5480 5487
imp 5488 89
imp 5489 89
imp 5472 5490
imp 5491 89
imp 5492 89
imp 252 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 2746 5501
all 5502
imp 1161 5503
all 5504
imp 256 1017
all 5506
all 5507
imp 5508 958
imp 5509 89
imp 5510 89
imp 252 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
+ 596 0
= 174 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 1017
all 5525
all 5526
s 4964
+ 5528 1
+ 272 0
s 5530
* 5531 5
s 5532
= 5529 5533
imp 5534 89
all 5535
imp 5536 89
* 1 5533
+ 5538 4964
= 17 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5537 5544
imp 5545 89
imp 5546 89
imp 5527 5547
imp 5548 89
imp 5549 89
imp 252 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5519 5558
all 5559
ind 1161
+ 767 0
= 174 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 1105
all 5567
all 5568
+ 589 0
s 5570
* 5571 5
s 5572
= 742 5573
imp 5574 89
all 5575
imp 5576 89
* 1 5573
+ 5578 117
= 17 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5577 5584
imp 5585 89
imp 5586 89
imp 5569 5587
imp 5588 89
imp 5589 89
imp 252 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
= 1 69
= 70 17
imp 256 1105
all 5601
all 5602
imp 5603 958
imp 5604 89
imp 5605 89
imp 252 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 970
spec 972 117 1790
spec 5615 1 5616
mp 5519 5617 1790
subst 2433 1 51 5618 2435
spec 53 5 1790
subst 5600 51 1 5619 5620
refl 59
law 5622
subst 5599 59 5 5621 5623
imp 588 1105
all 5625
all 5626
= 1855 5203
imp 5628 89
all 5629
imp 5630 89
+ 5208 272
= 17 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5631 5637
imp 5638 89
imp 5639 89
imp 5627 5640
imp 5641 89
imp 5642 89
imp 252 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
+ 17 0
+ 117 0
= 1 5653
add0 17
law 5655
refl 5652
law 5657
subst 5654 5652 17 5656 5658
subst 5651 17 5652 5659 1790
subst 5598 5 59 5624 5660
intro 5661
gen 5662
mp 5560 5561 5663
imp 2692 1255
all 5665
all 5666
imp 5667 2712
imp 5668 89
imp 5669 89
imp 252 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
* 1 589
= 5 5679
imp 5680 89
imp 4755 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5678 5686
imp 870 1517
all 5688
all 5689
imp 5690 986
imp 5691 89
imp 5692 89
imp 252 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
* 1 596
= 5 5702
imp 5703 89
imp 2105 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5701 5709
all 5710
spec 1058 132 1790
spec 5711 5 5712
spec 5687 1 5713
mp 2746 5714 1790
+ 800 1286
= 174 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 1255
all 5721
all 5722
* 589 132
s 5724
+ 5725 1
+ 596 640
s 5727
* 5728 5
s 5729
= 5726 5730
imp 5731 89
all 5732
imp 5733 89
* 1 5730
+ 5735 5724
= 17 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 5734 5741
imp 5742 89
imp 5743 89
imp 5723 5744
imp 5745 89
imp 5746 89
imp 252 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
+ 1239 2846
= 174 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 1517
all 5761
all 5762
s 5465
* 5764 5
s 5765
= 742 5766
imp 5767 89
all 5768
imp 5769 89
* 1 5766
+ 5771 117
= 17 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 5770 5777
imp 5778 89
imp 5779 89
imp 5763 5780
imp 5781 89
imp 5782 89
imp 252 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
* 331 272
* 2603 589
= 5793 1
* 117 2747
* 132 927
= 5796 1418
subst 1612 5 2747 1790 2516
refl 5795
law 5799
subst 5797 2747 5 5798 5800
* 1 874
= 1 5796
= 5796 1
* 1048 272
* 4980 1
* 5 1418
= 5806 5807
spec 86 1 1790
spec 85 117 5809
spec 5808 272 5810
= 5793 5679
spec 4999 1 5000
refl 5792
law 5814
subst 5812 331 1048 5813 5815
= 1 5793
* 2603 1
* 132 59
= 5818 5819
spec 5012 1 5013
spec 5820 272 5821
subst 5817 5792 5795 5822 5815
subst 5804 5792 5805 5816 5823
subst 5804 5805 5802 5811 5824
subst 5803 5795 5802 5825 5800
subst 5794 5805 5802 5811 5816
subst 5794 5802 5795 5826 5827
subst 5794 5795 153 5801 5828
imp 588 1517
all 5830
all 5831
* 5123 800
s 5833
+ 5834 1
= 5835 5203
imp 5836 89
all 5837
imp 5838 89
+ 5208 5833
= 17 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 5839 5845
imp 5846 89
imp 5847 89
imp 5832 5848
imp 5849 89
imp 5850 89
imp 252 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
s 138
+ 132 173
+ 272 117
s 5862
= 5863 1
+ 17 132
+ 51 5865
+ 272 376
= 1 5867
= 5867 1
+ 51 17
+ 132 5870
+ 51 117
+ 272 5872
= 5873 1
+ 51 138
+ 51 5862
= 5876 309
+ 1 272
= 1334 5878
spec 15 132 1790
spec 5879 17 5880
refl 5875
law 5882
subst 5877 138 5865 5881 5883
+ 272 309
+ 51 1334
= 5885 5886
+ 589 8
+ 5 1493
= 5888 5889
all 5890
spec 34 132 1790
spec 5891 51 5892
spec 5887 17 5893
subst 5874 5875 5866 5884 5894
= 5867 1334
= 376 1
+ 17 51
+ 1 117
= 118 5899
spec 15 17 1790
spec 5900 51 5901
+ 117 51
= 1 5903
= 5903 1
s 5652
s 5653
= 5907 198
refl 5906
law 5909
subst 5908 5652 17 5656 5910
addS 17 0
law 5912
subst 5905 5906 173 5911 5913
refl 5898
law 5915
subst 5904 5898 173 5914 5916
subst 5897 5898 5870 5902 5917
refl 5861
law 5919
subst 5896 173 5870 5918 5920
subst 5869 5871 5866 5895 5921
subst 5868 5861 5866 5922 5920
+ 5865 51
+ 117 272
+ 5925 51
= 5926 1
+ 51 132
+ 17 5928
+ 117 309
+ 51 118
= 5930 5931
+ 132 8
+ 5 133
= 5933 5934
all 5935
spec 34 17 1790
spec 5936 51 5937
spec 5932 132 5938
+ 132 51
+ 17 5940
+ 272 51
+ 117 5942
= 5943 118
spec 5879 51 5880
refl 5941
law 5946
subst 5944 5940 5928 5945 5947
+ 5925 1
+ 117 1334
= 5949 5950
+ 132 5
+ 5952 1
= 5953 5933
all 5954
spec 23 17 1790
spec 5955 132 5956
spec 5951 51 5957
subst 5927 5941 5929 5948 5958
subst 5927 5929 5866 5939 5959
s 5865
= 1 5926
+ 5865 0
s 5963
+ 5925 0
s 5965
= 5966 198
add0 5865
law 5968
refl 5964
law 5970
subst 5967 5963 5865 5969 5971
addS 5865 0
law 5973
subst 5927 5964 5961 5972 5974
refl 5924
law 5976
subst 5962 5924 5961 5975 5977
= 5863 198
refl 5860
law 5980
subst 5979 138 5865 5881 5981
subst 5864 5961 5924 5978 5982
subst 5864 5924 5866 5960 5983
subst 5864 5866 5861 5923 5984
+ 800 596
= 174 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 1255
all 5991
all 5992
+ 596 272
s 5994
* 5995 5
s 5996
= 5098 5997
imp 5998 89
all 5999
imp 6000 89
* 1 5997
+ 6002 5096
= 17 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6001 6008
imp 6009 89
imp 6010 89
imp 5993 6011
imp 6012 89
imp 6013 89
imp 252 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
+ 1239 767
= 174 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 1517
all 6028
all 6029
s 1120
* 6031 5
s 6032
= 742 6033
imp 6034 89
all 6035
imp 6036 89
* 1 6033
+ 6038 117
= 17 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6037 6044
imp 6045 89
imp 6046 89
imp 6030 6047
imp 6048 89
imp 6049 89
imp 252 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
s 6023
= 174 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 1517
all 6064
all 6065
* 117 800
s 6067
+ 6068 1
s 6031
* 6070 5
s 6071
= 6069 6072
imp 6073 89
all 6074
imp 6075 89
* 1 6072
+ 6077 6067
= 17 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6076 6083
imp 6084 89
imp 6085 89
imp 6066 6086
imp 6087 89
imp 6088 89
imp 252 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6058 6097
imp 870 2091
all 6099
all 6100
= 4640 879
imp 6102 89
all 6103
imp 6104 89
+ 884 4638
= 17 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6105 6111
imp 6112 89
imp 6113 89
imp 6101 6114
imp 6115 89
imp 6116 89
imp 252 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 4288 6125
all 6126
spec 907 272 1790
spec 6127 138 6128
spec 6098 331 6129
= 5239 6033
imp 6131 89
all 6132
imp 6133 89
+ 6038 5237
= 17 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6134 6140
imp 6141 89
imp 6142 89
imp 6030 6143
imp 6144 89
imp 6145 89
imp 252 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 4755 6154
spec 6155 1 1790
mp 1269 6156 1790
mp 6022 6130 6157
subst 5859 5860 5861 5985 6158
subst 5791 5792 153 5829 6159
intro 6160
mp 2748 1790 1790
intro 6162
intro 6163
mp 2750 1790 6164
intro 6165
dne 6166
mp 2748 6161 6167
intro 6168
mp 1269 1790 1790
intro 6170
intro 6171
mp 2750 1790 6172
intro 6173
dne 6174
mp 1269 6169 6175
intro 6176
mp 2751 6177 1790
mp 5755 1790 6178
intro 6179
gen 6180
mp 2753 5715 6181
intro 6182
dne 6183
intro 6184
gen 6185
intro 6186
gen 6187
mp 5505 5664 6188
intro 6189
gen 6190
gen 6191
gen 6192
mp 1166 5464 6193
intro 6194
= 639 2698
imp 6196 89
all 6197
imp 6198 89
+ 2703 132
= 17 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6199 6205
imp 6206 89
imp 6207 89
imp 2695 6208
imp 6209 89
imp 6210 89
imp 252 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 2723 109
imp 6219 6220
all 6221
all 6222
imp 1087 6223
all 6224
= 639 239
imp 6226 89
all 6227
imp 6228 89
+ 244 132
= 17 6230
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 6229 6235
imp 6236 89
imp 6237 89
imp 2667 6238
imp 6239 89
imp 6240 89
imp 252 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 2678 109
imp 6249 6250
all 6251
all 6252
ind 1087
imp 5519 970
spec 972 17 1790
spec 6255 1 6256
mp 2678 6257 1790
subst 2433 1 51 6258 2435
spec 6255 5 6256
mp 6249 6260 1790
subst 2496 51 1 6259 6261
intro 6262
intro 6263
gen 6264
gen 6265
mp 6253 6254 6266
= 17 2724
imp 6268 89
imp 2029 6269
imp 6270 89
imp 6271 89
all 6272
imp 4376 1105
all 6274
all 6275
= 742 4384
imp 6277 89
all 6278
imp 6279 89
+ 4389 117
= 17 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6280 6286
imp 6287 89
imp 6288 89
imp 6276 6289
imp 6290 89
imp 6291 89
imp 252 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 1313 2749
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6300 6305
imp 870 1255
all 6307
all 6308
imp 6309 986
imp 6310 89
imp 6311 89
imp 252 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 1576 5681
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6320 6325
all 6326
spec 1058 117 1790
spec 6327 17 6328
spec 6306 5 6329
mp 6219 6330 1790
= 17 2747
imp 6332 89
imp 1313 6333
imp 6334 89
imp 6335 89
all 6336
= 639 4384
imp 6338 89
all 6339
imp 6340 89
+ 4389 132
= 17 6342
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 6341 6347
imp 6348 89
imp 6349 89
imp 6276 6350
imp 6351 89
imp 6352 89
imp 252 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 4421 1255
all 6362
all 6363
= 742 4430
imp 6365 89
all 6366
imp 6367 89
+ 4435 117
= 17 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
imp 6368 6374
imp 6375 89
imp 6376 89
imp 6364 6377
imp 6378 89
imp 6379 89
imp 252 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 4272 5681
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6388 6393
spec 5711 117 5712
spec 6394 5 6395
mp 6361 6396 1790
= 117 17
* 17 589
= 6399 1
mp 6332 1790 1790
intro 6401
intro 6402
mp 6334 1790 6403
intro 6404
dne 6405
subst 2015 17 2747 6406 2464
= 6399 5679
imp 1285 4092
imp 6409 89
imp 6410 89
imp 252 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
= 1855 2848
imp 6420 89
all 6421
imp 6422 89
+ 2853 272
= 17 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6423 6429
imp 6430 89
imp 6431 89
imp 4261 6432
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
imp 4272 2496
imp 6443 6444
imp 4458 5165
imp 6446 89
imp 6447 89
imp 252 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 4469 109
imp 6456 6457
all 6458
spec 6459 5 1790
spec 6445 1 6460
= 117 273
imp 6462 89
imp 6419 6463
mp 6419 1790 1790
intro 6465
intro 6466
mp 6464 1790 6467
intro 6468
dne 6469
mp 6419 6461 6470
mp 1313 1790 1790
intro 6472
intro 6473
mp 6334 1790 6474
intro 6475
dne 6476
mp 1313 6471 6477
refl 273
law 6479
subst 6408 5 1 6478 6480
subst 6400 2747 17 6407 6481
mp 6462 1790 1790
intro 6483
intro 6484
mp 6464 1790 6485
intro 6486
dne 6487
subst 3270 273 17 6482 6488
mp 6398 1790 6489
intro 6490
gen 6491
mp 6337 6397 6492
intro 6493
dne 6494
mp 37 1790 6495
intro 6496
gen 6497
mp 6273 6331 6498
intro 6499
dne 6500
intro 6501
intro 6502
gen 6503
gen 6504
intro 6505
gen 6506
mp 6225 6267 6507
gen 6508
mp 1089 6195 6509
intro 6510
imp 6273 89
= 117 2747
imp 6513 89
imp 1313 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
* 640 17
s 6520
= 7 6521
imp 6522 89
all 6523
imp 6524 89
* 1 6521
+ 6526 5
= 117 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6525 6532
imp 6533 89
imp 6534 89
all 6535
= 272 264
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 262 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
all 6546
spec 413 5 1790
spec 6547 1 6548
spec 411 117 6549
= 132 5679
imp 6551 89
imp 4272 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
spec 6555 1 1790
= 132 245
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 243 6563
imp 6564 89
= 589 264
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 262 6570
imp 6571 89
= 589 1097
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 1096 6577
imp 6578 89
imp 6572 6579
imp 1170 6580
all 6581
all 6582
= 174 1175
imp 6584 89
all 6585
imp 6586 89
+ 1180 17
= 132 6588
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 6587 6593
imp 6594 89
imp 6595 89
imp 6583 6596
imp 6597 89
imp 6598 89
imp 6565 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
spec 1311 17 1790
* 51 17
s 6606
= 237 6607
imp 6608 89
all 6609
imp 6610 89
* 1 6607
+ 6612 51
= 117 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6611 6618
imp 6619 89
* 276 132
s 6621
= 1004 6622
imp 6623 89
all 6624
imp 6625 89
* 1 6622
+ 6627 1002
= 272 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6626 6633
imp 6634 89
imp 824 6635
imp 1001 6636
all 6637
all 6638
imp 6639 6535
imp 6640 89
imp 6641 89
imp 6620 6642
imp 6643 89
spec 6602 5 1790
mp 6620 1790 1790
= 742 2846
imp 6647 89
all 6648
imp 6649 89
= 7 461
imp 6651 89
all 6652
imp 6653 89
* 1 461
+ 6655 5
= 589 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6654 6661
imp 6662 89
s 376
* 6664 272
s 6665
= 1092 6666
imp 6667 89
all 6668
imp 6669 89
* 1 6666
+ 6671 1090
= 589 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6670 6677
imp 6678 89
imp 6663 6679
imp 6650 6680
* 276 589
s 6682
= 1242 6683
imp 6684 89
all 6685
imp 6686 89
* 1 6683
+ 6688 1240
= 596 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 6687 6694
imp 6695 89
imp 605 6696
imp 4421 6697
all 6698
spec 6699 5 1790
spec 6681 1 6700
= 2069 1286
imp 6702 89
all 6703
imp 6704 89
= 742 767
imp 6706 89
all 6707
imp 6708 89
= 2139 5
imp 6710 89
all 6711
imp 6712 89
= 742 5
imp 6714 89
all 6715
imp 6716 89
imp 6713 6717
imp 6709 6718
= 639 17
imp 6720 89
all 6721
imp 6722 89
= 639 5
imp 6724 89
all 6725
imp 6726 89
imp 113 6727
imp 6723 6728
all 6729
spec 130 6 1790
spec 6730 589 6731
spec 6719 866 6732
mp 1001 6733 1790
spec 107 589 1790
mp 6705 6734 6735
mp 2692 6701 6736
mp 824 6737 1790
intro 6738
intro 6739
gen 6740
gen 6741
mp 6639 1790 6742
mp 6534 6743 1790
intro 6744
mp 6641 6646 6745
intro 6746
mp 6644 6645 6747
intro 6748
mp 6604 6605 6749
intro 6750
mp 1313 1790 6751
* 2696 17
s 6753
= 929 6754
imp 6755 89
all 6756
imp 6757 89
* 1 6754
+ 6759 927
= 117 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6758 6765
imp 6766 89
= 639 6754
imp 6768 89
all 6769
imp 6770 89
+ 6759 132
= 117 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 6771 6777
imp 6778 89
* 4382 117
s 6780
= 1855 6781
imp 6782 89
all 6783
imp 6784 89
* 1 6781
+ 6786 272
= 132 6787
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 6785 6792
imp 6793 89
= 7 6781
imp 6795 89
all 6796
imp 6797 89
+ 6786 5
= 132 6799
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 6798 6804
imp 6805 89
imp 6806 3270
imp 6794 6807
* 4428 132
s 6809
= 174 6810
imp 6811 89
all 6812
imp 6813 89
* 1 6810
+ 6815 17
= 272 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6814 6821
imp 6822 89
= 7 6810
imp 6824 89
all 6825
imp 6826 89
+ 6815 5
= 272 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6827 6833
imp 6834 89
imp 6835 109
imp 6823 6836
all 6837
= 174 461
imp 6839 89
all 6840
imp 6841 89
+ 6655 17
= 589 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 6842 6848
imp 6849 89
imp 6663 109
imp 6850 6851
all 6852
all 6853
= 596 539
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 537 6859
imp 6860 89
= 596 694
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 693 6866
imp 6867 89
imp 6868 109
imp 6861 6869
all 6870
all 6871
all 6872
spec 707 17 1790
spec 6873 5 6874
spec 6854 638 6875
spec 6838 117 6876
spec 6808 2747 6877
mp 6779 6878 1790
= 1855 640
imp 6880 89
all 6881
imp 6882 89
= 4473 866
imp 6884 89
all 6885
imp 6886 89
* 866 117
s 6888
= 7 6889
imp 6890 89
all 6891
imp 6892 89
* 1 6889
+ 6894 5
= 132 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6893 6900
imp 6901 89
= 837 6781
imp 6903 89
all 6904
imp 6905 89
+ 6786 835
= 132 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6906 6912
imp 6913 89
imp 6902 6914
imp 6887 6915
imp 2692 6636
all 6917
spec 6918 132 1790
spec 6916 1 6919
spec 97 638 1790
mp 6883 6920 6921
mp 6534 6922 1790
mp 6767 6879 6923
mp 6513 6752 6924
intro 6925
mp 6516 6558 6926
intro 6927
mp 6557 1790 6928
intro 6929
gen 6930
mp 6536 6550 6931
intro 6932
dne 6933
intro 6934
mp 985 1790 1790
intro 6936
intro 6937
mp 987 1790 6938
intro 6939
dne 6940
mp 985 6935 6941
intro 6942
mp 873 1790 1790
intro 6944
intro 6945
mp 987 1790 6946
intro 6947
dne 6948
mp 873 6943 6949
intro 6950
mp 988 1790 1790
intro 6952
intro 6953
mp 990 1790 6954
intro 6955
dne 6956
mp 988 6951 6957
intro 6958
mp 252 1790 1790
intro 6960
intro 6961
mp 990 1790 6962
intro 6963
dne 6964
mp 252 6959 6965
intro 6966
mp 991 6967 1790
mp 6519 1790 6968
intro 6969
gen 6970
mp 993 1790 6971
intro 6972
dne 6973
mp 6512 1790 6974
intro 6975
gen 6976
mp 996 1790 6977
intro 6978
dne 6979
intro 6980
gen 6981
gen 6982
gen 6983
mp 1059 6511 6984
intro 6985
= 5 51
= 639 6607
imp 6988 89
all 6989
imp 6990 89
+ 6612 132
= 117 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6991 6997
imp 6998 89
= 7 6607
imp 7000 89
all 7001
imp 7002 89
+ 6612 5
= 117 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7003 7009
imp 7010 89
= 117 1
imp 7011 7012
imp 6999 7013
* 51 117
s 7015
= 174 7016
imp 7017 89
all 7018
imp 7019 89
* 1 7016
+ 7021 17
= 132 7022
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 7020 7027
imp 7028 89
= 7 7016
imp 7030 89
all 7031
imp 7032 89
+ 7021 5
= 132 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7033 7039
imp 7040 89
imp 7041 109
imp 7029 7042
all 7043
= 589 539
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 537 7049
imp 7050 89
= 589 694
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 693 7056
imp 7057 89
imp 7058 109
imp 7051 7059
all 7060
all 7061
all 7062
spec 707 5 1790
spec 7063 1 7064
spec 705 0 7065
spec 7044 17 7066
spec 7014 51 7067
mp 957 7068 1790
mp 252 7069 1790
intro 7070
mp 957 1790 1790
intro 7072
intro 7073
mp 959 1790 7074
intro 7075
dne 7076
mp 957 7071 7077
intro 7078
mp 945 1790 1790
intro 7080
intro 7081
mp 959 1790 7082
intro 7083
dne 7084
mp 945 7079 7085
intro 7086
mp 960 1790 1790
intro 7088
intro 7089
mp 962 1790 7090
intro 7091
dne 7092
mp 960 7087 7093
intro 7094
mp 962 1790 6962
intro 7096
dne 7097
mp 252 7095 7098
intro 7099
mp 963 7100 1790
mp 2455 1790 7101
intro 7102
gen 7103
mp 965 1790 7104
intro 7105
dne 7106
mp 6987 1790 7107
intro 7108
gen 7109
mp 968 1790 7110
intro 7111
dne 7112
intro 7113
gen 7114
gen 7115
mp 973 6986 7116
intro 7117
= 1273 117
imp 7119 89
all 7120
imp 7121 89
= 5819 17
spec 7120 59 1790
* 272 69
= 7125 1
* 5020 5
= 7127 1
= 7127 64
refl 5818
law 7130
subst 7129 2603 117 1790 7131
subst 7128 331 17 1790 7132
= 1 7127
* 5020 1
* 272 70
= 7135 7136
* 589 5
* 7138 1
* 589 59
= 7139 7140
all 7141
spec 86 132 1790
spec 7142 5 7143
spec 7137 1 7144
subst 7134 5818 5819 7145 7131
subst 7126 5818 17 7133 7146
mp 7123 7124 7147
intro 7148
mp 7122 1790 7149
intro 7150
gen 7151
mp 334 1790 7152
intro 7153
dne 7154
mp 4766 1790 7155
intro 7156
gen 7157
mp 334 1790 7158
intro 7159
dne 7160
intro 7161
intro 7162
gen 7163
gen 7164
gen 7165
mp 926 7118 7166
intro 7167
imp 997 89
all 7169
imp 7170 89
imp 911 7171
all 7172
imp 969 89
all 7174
imp 7175 89
ind 911
spec 7174 51 1790
mp 307 7178 1990
intro 7179
mp 7176 7177 7180
imp 2723 89
all 7182
imp 7183 89
spec 7182 1369 1790
* 117 589
s 7186
+ 7187 1
= 7188 2698
imp 7189 89
all 7190
imp 7191 89
+ 2703 7186
= 17 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 7192 7198
imp 7199 89
imp 7200 89
imp 2695 7201
imp 7202 89
imp 7203 89
imp 252 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 1047 7212
* 117 596
s 7214
+ 7215 1
= 7216 879
imp 7217 89
all 7218
imp 7219 89
+ 884 7214
= 17 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7220 7226
imp 7227 89
imp 7228 89
imp 2735 7229
imp 7230 89
imp 7231 89
imp 252 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 1119 7240
all 7241
spec 907 17 1790
spec 7242 5 7243
spec 7213 1 7244
mp 865 7245 1790
mp 904 7185 7246
intro 7247
mp 7184 1790 7248
intro 7249
gen 7250
mp 910 1790 7251
intro 7252
dne 7253
intro 7254
gen 7255
mp 7173 7181 7256
gen 7257
mp 913 7168 7258
intro 7259
* 132 589
s 7261
+ 7262 1
= 7263 2698
imp 7264 89
all 7265
imp 7266 89
+ 2703 7261
= 17 7268
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 7267 7273
imp 7274 89
imp 7275 89
imp 2695 7276
imp 7277 89
imp 7278 89
imp 252 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
* 272 596
s 7288
+ 7289 1
= 7290 4384
imp 7291 89
all 7292
imp 7293 89
+ 4389 7288
= 17 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7294 7300
imp 7301 89
imp 7302 89
imp 6276 7303
imp 7304 89
imp 7305 89
imp 252 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
= 7 458
imp 7315 89
all 7316
imp 7317 89
* 1 458
+ 7319 5
= 589 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7318 7325
imp 7326 89
imp 7327 271
imp 4376 7328
all 7329
all 7330
imp 7331 89
imp 7302 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 605 271
imp 4421 7340
all 7341
all 7342
imp 7343 89
imp 6376 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
= 800 769
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 766 7357
imp 7358 89
imp 7359 271
imp 760 7360
all 7361
all 7362
imp 7363 89
imp 756 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
all 7372
all 7373
spec 792 5 1790
spec 7374 1 7375
spec 790 376 7376
spec 7352 4966 7377
* 589 767
s 7379
+ 7380 1
= 7381 4430
imp 7382 89
all 7383
imp 7384 89
+ 4435 7379
= 17 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 7385 7391
imp 7392 89
imp 7393 89
imp 6364 7394
imp 7395 89
imp 7396 89
imp 252 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 4481 1517
all 7406
all 7407
* 596 800
s 7409
+ 7410 1
= 7411 4487
imp 7412 89
all 7413
imp 7414 89
+ 4492 7409
= 17 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 7415 7421
imp 7422 89
imp 7423 89
imp 7408 7424
imp 7425 89
imp 7426 89
imp 252 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
= 117 245
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 243 7440
imp 7441 89
= 272 1247
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 1246 7447
imp 7448 89
imp 6543 7449
imp 4421 7450
all 7451
all 7452
= 117 7386
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7385 7458
imp 7459 89
imp 7460 89
imp 7453 7461
imp 7462 89
imp 7463 89
imp 7442 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
spec 7433 5 1790
spec 7467 1 1790
= 237 7016
imp 7472 89
all 7473
imp 7474 89
+ 7021 51
= 132 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 7475 7481
imp 7482 89
= 309 866
imp 7484 89
all 7485
imp 7486 89
= 309 1286
imp 7488 89
all 7489
imp 7490 89
* 51 132
s 7492
= 7 7493
imp 7494 89
all 7495
imp 7496 89
* 1 7493
+ 7498 5
= 272 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7497 7504
imp 7505 89
imp 7506 7011
imp 7491 7507
spec 7330 0 1790
spec 7508 51 7509
spec 313 272 1790
mp 7487 7510 7511
mp 7483 7512 1790
mp 252 1790 7513
= 5 596
imp 7515 89
* 276 272
s 7517
= 1092 7518
imp 7519 89
all 7520
imp 7521 89
* 1 7518
+ 7523 1090
= 589 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7522 7529
imp 7530 89
+ 276 1
= 7532 2846
imp 7533 89
all 7534
imp 7535 89
+ 6664 1
= 7537 3317
imp 7538 89
all 7539
imp 7540 89
* 6664 589
s 7542
= 7 7543
imp 7544 89
all 7545
imp 7546 89
* 1 7543
+ 7548 5
= 596 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 7547 7554
imp 7555 89
* 6664 132
s 7557
= 7 7558
imp 7559 89
all 7560
imp 7561 89
* 1 7558
+ 7563 5
= 272 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7562 7569
imp 7570 89
imp 7556 7571
imp 7541 7572
* 1 767
imp 776 7327
imp 4481 7575
all 7576
spec 7577 6 1790
spec 7573 7574 7578
= 7537 6
imp 7580 89
all 7581
imp 7582 89
imp 6717 7583
spec 180 6 1790
spec 7584 596 7585
mp 1170 7586 1790
mp 7536 7579 7587
= 742 800
imp 7589 89
all 7590
imp 7591 89
* 376 589
s 7593
= 7 7594
imp 7595 89
all 7596
imp 7597 89
* 1 7594
+ 7599 5
= 596 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7598 7605
imp 7606 89
= 1242 7543
imp 7608 89
all 7609
imp 7610 89
+ 7548 1240
= 596 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 7611 7617
imp 7618 89
imp 7607 7619
imp 7592 7620
* 276 596
s 7622
= 1504 7623
imp 7624 89
all 7625
imp 7626 89
* 1 7623
+ 7628 1502
= 767 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 7627 7634
imp 7635 89
imp 776 7636
imp 2842 7637
all 7638
spec 7639 5 1790
spec 7621 1 7640
mp 1170 7641 1790
all 7577
imp 4540 810
all 7644
all 7645
= 742 3317
imp 7647 89
all 7648
imp 7649 89
imp 701 7607
imp 7650 7651
imp 7646 7652
s 2075
= 174 7654
imp 7655 89
all 7656
imp 7657 89
* 173 800
s 7659
= 7 7660
imp 7661 89
all 7662
imp 7663 89
* 1 7660
+ 7665 5
= 1239 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7664 7671
imp 7672 89
imp 7673 776
imp 7658 7674
all 7675
all 7676
imp 7327 776
imp 4481 7678
imp 7677 7679
all 7680
* 173 1239
s 7682
= 7 7683
imp 7684 89
all 7685
imp 7686 89
* 1 7683
+ 7688 5
= 1501 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 7687 7694
imp 7695 89
imp 7696 809
imp 588 7697
all 7698
all 7699
imp 605 809
imp 817 7701
imp 7700 7702
all 7703
all 7704
* 173 1501
s 7706
= 7 7707
imp 7708 89
all 7709
imp 7710 89
* 1 7707
+ 7712 5
= 2075 7713
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 7711 7718
imp 7719 89
= 1239 598
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 595 7725
imp 7726 89
imp 7720 7727
imp 588 7728
all 7729
all 7730
= 767 720
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 718 7736
imp 7737 89
imp 7738 7673
imp 817 7739
imp 7731 7740
all 7741
all 7742
all 7743
* 173 2075
s 7745
= 7 7746
imp 7747 89
all 7748
imp 7749 89
* 1 7746
+ 7751 5
= 2147 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 7750 7757
imp 7758 89
imp 7759 605
imp 588 7760
all 7761
all 7762
imp 824 7696
imp 817 7764
imp 7763 7765
all 7766
all 7767
all 7768
all 7769
= 2236 802
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 799 7775
imp 7776 89
imp 7777 605
imp 588 7778
all 7779
all 7780
= 2075 598
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 595 7786
imp 7787 89
imp 824 7788
imp 817 7789
imp 7781 7790
all 7791
all 7792
all 7793
all 7794
all 7795
spec 833 272 1790
spec 7796 132 7797
spec 7770 117 7798
spec 7744 17 7799
spec 7705 1286 7800
spec 7681 5 7801
spec 7653 1 7802
mp 7643 7803 1790
mp 4376 7804 1790
mp 271 7805 1790
mp 7327 7642 7806
mp 7531 7588 7807
intro 7808
= 25 767
imp 7810 89
all 7811
imp 7812 89
imp 2496 89
imp 7814 6717
imp 126 7815
spec 215 5 1790
spec 7816 596 7817
= 742 6
imp 7819 89
all 7820
imp 7821 89
imp 7822 126
spec 345 5 1790
spec 7823 596 7824
mp 4376 7825 1790
mp 7813 7818 7826
mp 7516 7827 1790
mp 1170 7809 7828
mp 1104 1790 7829
intro 7830
* 17 1239
s 7832
+ 7833 1
s 6
* 7835 132
s 7836
= 7834 7837
imp 7838 89
all 7839
imp 7840 89
* 1 7837
+ 7842 7832
= 272 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7841 7848
imp 7849 89
subst 1612 5 596 1790 2516
* 4544 132
s 7852
= 1242 7853
imp 7854 89
all 7855
imp 7856 89
* 1 7853
+ 7858 1240
= 272 7859
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 7857 7864
imp 7865 89
* 2846 117
s 7867
= 7 7868
imp 7869 89
all 7870
imp 7871 89
* 1 7868
+ 7873 5
= 132 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7872 7879
imp 7880 89
= 4531 7868
imp 7882 89
all 7883
imp 7884 89
+ 7873 596
= 132 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7885 7891
imp 7892 89
+ 2846 1
* 3317 132
s 7895
= 7894 7896
imp 7897 89
all 7898
imp 7899 89
* 1 7896
+ 7901 767
= 272 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 7900 7907
imp 7908 89
= 7 7896
imp 7910 89
all 7911
imp 7912 89
+ 7901 5
= 272 7914
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7913 7919
imp 7920 89
= 596 1
imp 7921 7922
imp 7909 7923
* 3374 272
s 7925
= 174 7926
imp 7927 89
all 7928
imp 7929 89
* 1 7926
+ 7931 17
= 589 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7930 7937
imp 7938 89
= 7 7926
imp 7940 89
all 7941
imp 7942 89
+ 7931 5
= 589 7944
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 7943 7949
imp 7950 89
imp 7951 109
imp 7939 7952
all 7953
= 174 7594
imp 7955 89
all 7956
imp 7957 89
+ 7599 17
= 596 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7958 7964
imp 7965 89
imp 7607 109
imp 7966 7967
all 7968
all 7969
= 767 539
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 537 7975
imp 7976 89
= 767 694
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 693 7982
imp 7983 89
imp 7984 109
imp 7977 7985
all 7986
all 7987
all 7988
spec 707 117 1790
spec 7989 17 7990
spec 7970 596 7991
spec 7954 589 7992
spec 7924 1 7993
* 2846 272
s 7995
= 4531 7996
imp 7997 89
all 7998
imp 7999 89
* 1 7996
+ 8001 596
= 589 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8000 8007
imp 8008 89
= 7894 2846
imp 8010 89
all 8011
imp 8012 89
+ 3317 1
= 8014 3317
imp 8015 89
all 8016
imp 8017 89
* 3317 589
s 8019
= 7 8020
imp 8021 89
all 8022
imp 8023 89
* 1 8020
+ 8025 5
= 596 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 8024 8031
imp 8032 89
imp 8033 7921
imp 8018 8034
spec 7577 596 1790
spec 8035 589 8036
spec 97 1286 1790
mp 8013 8037 8038
mp 8009 8039 1790
mp 7893 7994 8040
= 174 502
imp 8042 89
all 8043
imp 8044 89
* 1 502
+ 8046 17
= 272 8047
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 8045 8052
imp 8053 89
subst 8054 5 596 1790 1790
mp 7881 8041 8055
subst 7866 589 1 8056 1790
subst 7850 596 5 7851 8057
mp 1104 1790 8058
intro 8059
mp 7516 7831 8060
intro 8061
dne 8062
intro 8063
intro 8064
gen 8065
gen 8066
mp 6276 1790 8067
mp 7302 8068 1790
intro 8069
mp 7305 7514 8070
intro 8071
mp 7308 7471 8072
intro 8073
mp 7469 7470 8074
intro 8075
intro 8076
mp 7331 1790 1790
intro 8078
intro 8079
mp 7333 1790 8080
intro 8081
dne 8082
mp 7331 8077 8083
intro 8084
mp 7302 1790 1790
intro 8086
intro 8087
mp 7333 1790 8088
intro 8089
dne 8090
mp 7302 8085 8091
intro 8092
mp 7334 8093 1790
mp 7435 1790 8094
intro 8095
gen 8096
mp 7336 1790 8097
intro 8098
dne 8099
mp 7405 1790 8100
intro 8101
gen 8102
mp 7339 7378 8103
intro 8104
dne 8105
intro 8106
mp 756 1790 1790
intro 8108
intro 8109
mp 855 1790 8110
intro 8111
dne 8112
mp 756 8107 8113
intro 8114
mp 853 1790 1790
intro 8116
intro 8117
mp 855 1790 8118
intro 8119
dne 8120
mp 853 8115 8121
intro 8122
mp 856 1790 1790
intro 8124
intro 8125
mp 858 1790 8126
intro 8127
dne 8128
mp 856 8123 8129
intro 8130
mp 858 1790 6962
intro 8132
dne 8133
mp 252 8131 8134
intro 8135
mp 859 8136 1790
mp 7314 1790 8137
intro 8138
gen 8139
mp 861 1790 8140
intro 8141
dne 8142
mp 7287 1790 8143
intro 8144
gen 8145
mp 864 1790 8146
intro 8147
dne 8148
intro 8149
gen 8150
gen 8151
gen 8152
mp 908 7260 8153
intro 8154
* 376 596
s 8156
= 7 8157
imp 8158 89
all 8159
imp 8160 89
* 1 8157
+ 8162 5
= 767 8163
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 8161 8168
imp 8169 89
imp 8170 89
all 8171
imp 809 89
all 8173
imp 8174 89
= 1239 264
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 262 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
all 8185
spec 413 589 1790
spec 8186 272 8187
spec 8175 5 8188
= 174 8157
imp 8190 89
all 8191
imp 8192 89
+ 8162 17
= 767 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8193 8199
imp 8200 89
* 638 767
s 8202
= 7 8203
imp 8204 89
all 8205
imp 8206 89
* 1 8203
+ 8208 5
= 800 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8207 8214
imp 8215 89
* 638 589
s 8217
= 174 8218
imp 8219 89
all 8220
imp 8221 89
* 1 8218
+ 8223 17
= 596 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 8222 8229
imp 8230 89
= 7 8218
imp 8232 89
all 8233
imp 8234 89
+ 8223 5
= 596 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 8235 8241
imp 8242 89
imp 8243 109
imp 8231 8244
* 640 596
s 8246
= 174 8247
imp 8248 89
all 8249
imp 8250 89
* 1 8247
+ 8252 17
= 767 8253
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
imp 8251 8258
imp 8259 89
= 7 8247
imp 8261 89
all 8262
imp 8263 89
+ 8252 5
= 767 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8264 8270
imp 8271 89
imp 8272 109
imp 8260 8273
all 8274
* 376 767
s 8276
= 174 8277
imp 8278 89
all 8279
imp 8280 89
* 1 8277
+ 8282 17
= 800 8283
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 8281 8288
imp 8289 89
= 7 8277
imp 8291 89
all 8292
imp 8293 89
+ 8282 5
= 800 8295
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 8294 8300
imp 8301 89
imp 8302 109
imp 8290 8303
all 8304
all 8305
= 1239 539
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 537 8311
imp 8312 89
= 1239 694
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 693 8318
imp 8319 89
imp 8320 109
imp 8313 8321
all 8322
all 8323
all 8324
spec 707 272 1790
spec 8325 132 8326
spec 8306 17 8327
spec 8275 1 8328
spec 8245 5 8329
= 742 132
imp 8331 89
all 8332
imp 8333 89
= 639 272
imp 8335 89
all 8336
imp 8337 89
imp 8216 8243
imp 8338 8339
imp 760 7674
all 8341
spec 8342 17 1790
spec 8340 1 8343
mp 8334 8344 1790
mp 8170 8345 1790
mp 6663 8330 8346
mp 6850 8347 1790
subst 8216 1 5 8348 1790
mp 8201 1790 8349
intro 8350
gen 8351
mp 8172 8189 8352
intro 8353
dne 8354
intro 8355
intro 8356
intro 8357
gen 8358
gen 8359
gen 8360
gen 8361
gen 8362
gen 8363
gen 8364
mp 834 8155 8365
intro 8366
imp 441 361
imp 322 8368
all 8369
+ 272 17
+ 8371 1
= 8372 5
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
imp 8370 8377
imp 8378 89
imp 8379 89
imp 322 8380
imp 8381 89
imp 8382 89
all 8383
+ 589 117
+ 8385 1
= 8386 5
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 364 8391
imp 8392 89
imp 8393 89
imp 322 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
spec 374 118 1790
spec 8399 5 8400
imp 809 271
imp 1001 8402
all 8403
all 8404
imp 8405 89
imp 1071 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 776 727
imp 760 8415
all 8416
all 8417
imp 8418 89
all 8419
imp 3269 361
imp 322 8421
all 8422
= 1493 5
imp 8424 89
all 8425
imp 8426 89
imp 809 727
imp 1001 8428
all 8429
all 8430
imp 8431 89
all 8432
imp 8433 89
imp 8427 8434
imp 8423 8435
imp 322 8436
imp 7673 727
imp 588 8438
all 8439
all 8440
imp 8441 89
all 8442
imp 8443 89
imp 3443 8444
imp 364 8445
imp 322 8446
all 8447
= 1501 598
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 595 8453
imp 8454 89
imp 8455 727
imp 588 8456
all 8457
all 8458
imp 8459 89
all 8460
imp 8461 89
imp 6713 8462
imp 364 8463
imp 322 8464
all 8465
all 8466
spec 740 132 1790
spec 8467 117 8468
spec 8448 17 8469
spec 8437 1 8470
mp 322 8471 1790
mp 8370 8472 1790
= 1334 8371
imp 8474 89
all 8475
imp 8476 89
= 1493 8385
imp 8478 89
all 8479
imp 8480 89
imp 8390 8427
imp 8481 8482
imp 113 3443
imp 3407 8484
all 8485
spec 130 132 1790
spec 8486 5952 8487
spec 8483 1 8488
= 5952 5952
spec 8475 5 1790
refl 5952
law 8492
mp 8490 8491 8493
intro 8494
mp 8477 8489 8495
mp 8376 8496 1790
mp 2596 8473 8497
= 1855 1175
imp 8499 89
all 8500
imp 8501 89
+ 1180 272
= 17 8503
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 8502 8508
imp 8509 89
imp 7673 271
imp 1170 8511
all 8512
all 8513
imp 8514 89
imp 8510 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
* 640 117
s 8524
= 639 8525
imp 8526 89
all 8527
imp 8528 89
* 1 8525
+ 8530 132
= 5 8531
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 8529 8536
imp 8537 89
= 132 7320
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
imp 7318 8543
imp 8544 89
= 117 7320
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 7318 8550
imp 8551 89
imp 8545 8552
imp 1001 8553
all 8554
all 8555
imp 8556 89
imp 8538 8557
imp 8558 89
imp 8559 89
all 8560
imp 3269 493
imp 322 8562
all 8563
= 8 589
imp 8565 89
all 8566
imp 8567 89
imp 8568 574
imp 322 8569
all 8570
* 866 132
s 8572
= 174 8573
imp 8574 89
all 8575
imp 8576 89
* 1 8573
+ 8578 17
= 5 8579
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 8577 8584
imp 8585 89
= 272 598
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 595 8591
imp 8592 89
imp 8593 612
imp 1170 8594
all 8595
all 8596
imp 8597 89
imp 8586 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 357 8603
imp 8571 8604
imp 570 8605
imp 357 445
imp 322 8607
all 8608
= 5 6843
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 6842 8614
imp 8615 89
= 589 769
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 766 8621
imp 8622 89
= 117 769
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 766 8628
imp 8629 89
imp 8623 8630
imp 588 8631
all 8632
all 8633
imp 8634 89
imp 8616 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
imp 441 8640
imp 8609 8641
imp 437 8642
all 8643
spec 628 1 1790
spec 627 5 8645
spec 8644 117 8646
spec 8606 17 8647
mp 318 8648 1790
mp 8564 8649 1790
= 8386 17
imp 8651 89
all 8652
imp 8653 89
= 118 8385
imp 8655 89
all 8656
imp 8657 89
+ 596 132
= 133 8659
imp 8660 89
all 8661
imp 8662 89
+ 8659 1
= 8664 5
imp 8665 89
all 8666
imp 8667 89
imp 8668 712
imp 8663 8669
spec 2599 8371 2600
spec 8670 5 8671
+ 17 272
= 8673 8371
spec 8656 272 1790
spec 5900 272 5901
mp 8674 8675 8676
intro 8677
mp 8658 8672 8678
mp 8654 8679 1790
mp 122 8650 8680
= 4473 1288
imp 8682 89
all 8683
imp 8684 89
+ 1293 589
= 17 8686
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
imp 8685 8691
imp 8692 89
imp 7696 271
imp 1282 8694
all 8695
all 8696
imp 8697 89
imp 8693 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
spec 8704 1 1790
imp 809 8552
imp 1001 8708
all 8709
all 8710
imp 8711 89
imp 8538 8712
imp 8713 89
spec 8518 17 1790
mp 8538 1790 1790
= 272 7600
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 7598 8721
imp 8722 89
= 132 7600
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
imp 7598 8728
imp 8729 89
imp 8723 8730
imp 6709 8731
= 272 769
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 766 8737
imp 8738 89
imp 8623 8739
imp 1282 8740
all 8741
spec 8742 5 1790
spec 8732 1 8743
mp 1001 8744 1790
* 376 800
s 8746
= 7 8747
imp 8748 89
all 8749
imp 8750 89
* 1 8747
+ 8752 5
= 1239 8753
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 8751 8758
imp 8759 89
imp 8760 8723
imp 6709 8761
imp 7696 8623
imp 1282 8763
all 8764
spec 8765 5 1790
spec 8762 1 8766
mp 1001 8767 1790
mp 809 8768 1790
mp 8545 8745 8769
intro 8770
intro 8771
gen 8772
gen 8773
mp 8711 8716 8774
intro 8775
mp 8714 8715 8776
intro 8777
mp 8520 8707 8778
intro 8779
intro 8780
mp 8556 1790 1790
intro 8782
intro 8783
mp 8558 1790 8784
intro 8785
dne 8786
mp 8556 8781 8787
intro 8788
intro 8716
intro 8790
mp 8558 1790 8791
intro 8792
dne 8793
mp 8538 8789 8794
intro 8795
mp 8559 8796 1790
mp 8706 1790 8797
intro 8798
gen 8799
mp 8561 8681 8800
intro 8801
dne 8802
mp 8523 1790 8803
intro 8804
gen 8805
mp 8420 8498 8806
intro 8807
dne 8808
intro 8809
mp 8376 1790 1790
intro 8811
intro 8812
mp 8378 1790 8813
intro 8814
dne 8815
mp 8376 8810 8816
intro 8817
mp 8370 1790 1790
intro 8819
intro 8820
mp 8378 1790 8821
intro 8822
dne 8823
mp 8370 8818 8824
intro 8825
mp 8379 1790 1790
intro 8827
intro 8828
mp 8381 1790 8829
intro 8830
dne 8831
mp 8379 8826 8832
intro 8833
mp 322 1790 1790
intro 8835
intro 8836
mp 8381 1790 8837
intro 8838
dne 8839
mp 322 8834 8840
intro 8841
mp 8382 8842 1790
mp 8414 1790 8843
intro 8844
gen 8845
mp 8384 8401 8846
intro 8847
dne 8848
gen 8849
gen 8850
gen 8851
gen 8852
mp 793 8367 8853
intro 8854
= 174 132
imp 8856 89
all 8857
imp 8858 89
imp 776 8552
imp 8859 8860
all 8861
all 8862
imp 8863 89
all 8864
imp 8865 89
imp 357 8866
all 8867
= 25 17
imp 8869 89
all 8870
imp 8871 89
spec 8867 5 1790
spec 97 5 1790
mp 8872 8873 8874
intro 8875
= 174 638
imp 8877 89
all 8878
imp 8879 89
imp 8880 8860
all 8881
all 8882
imp 8883 89
all 8884
imp 8885 89
imp 500 8886
imp 8867 8887
all 8888
= 2 17
imp 8890 89
all 8891
imp 8892 89
imp 256 728
all 8894
all 8895
imp 8896 89
all 8897
imp 8898 89
imp 8893 8899
ind 8867
= 0 264
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 262 8906
imp 8907 89
imp 7327 8908
imp 256 8909
all 8910
all 8911
spec 8897 0 1790
= 174 17
imp 8914 89
all 8915
imp 8916 89
spec 186 5 1790
= 742 0
imp 8919 89
all 8920
imp 8921 89
imp 102 6717
imp 8922 8923
spec 6730 0 6731
spec 8924 5 8925
mp 256 8926 1790
spec 102 5 1790
mp 8893 8927 8928
mp 8917 8918 8929
intro 8930
dne 8931
intro 8932
intro 8933
gen 8934
gen 8935
mp 8912 8913 8936
intro 8937
intro 8938
mp 8900 8901 8939
mp 357 1790 1790
= 174 640
imp 8942 89
all 8943
imp 8944 89
imp 809 612
imp 8945 8946
all 8947
all 8948
imp 8949 89
all 8950
imp 8951 89
imp 7607 89
all 8953
imp 776 89
all 8955
imp 8956 89
= 800 264
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 262 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
all 8967
spec 413 272 1790
spec 8968 132 8969
spec 8957 5 8970
imp 7673 8630
imp 870 8972
all 8973
all 8974
imp 8975 89
all 8976
imp 8977 89
* 638 272
s 8979
= 174 8980
imp 8981 89
all 8982
imp 8983 89
* 1 8980
+ 8985 17
= 5 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8984 8991
imp 8992 89
imp 8739 8630
imp 760 8994
all 8995
all 8996
imp 8997 89
imp 8993 8998
imp 8999 89
imp 9000 89
all 9001
= 309 272
imp 9003 89
all 9004
imp 9005 89
imp 3269 3278
imp 322 9007
all 9008
* 640 589
s 9010
= 174 9011
imp 9012 89
all 9013
imp 9014 89
* 1 9011
+ 9016 17
= 5 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 9015 9022
imp 9023 89
= 589 802
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 799 9029
imp 9030 89
= 117 802
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 799 9036
imp 9037 89
imp 9031 9038
imp 1001 9039
all 9040
all 9041
imp 9042 89
imp 9024 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 3269 9048
imp 9009 9049
imp 9006 9050
= 309 589
imp 9052 89
all 9053
imp 9054 89
imp 357 3292
imp 322 9056
all 9057
= 5 8194
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 8193 9063
imp 9064 89
= 596 7666
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
imp 7664 9070
imp 9071 89
= 117 7666
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
imp 7664 9077
imp 9078 89
imp 9072 9079
imp 588 9080
all 9081
all 9082
imp 9083 89
imp 9065 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 8568 9089
imp 9058 9090
imp 9055 9091
all 9092
= 767 598
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 595 9098
imp 9099 89
imp 9100 612
imp 588 9101
all 9102
all 9103
imp 9104 89
imp 584 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 357 9110
imp 577 9111
imp 570 9112
all 9113
all 9114
spec 628 5 1790
spec 9115 117 9116
spec 9093 17 9117
spec 9051 1 9118
mp 437 9119 1790
= 8 596
imp 9121 89
all 9122
imp 9123 89
imp 9124 3278
imp 322 9125
spec 9126 1 1790
mp 322 9127 1790
= 133 589
imp 9129 89
all 9130
imp 9131 89
= 25 272
imp 9133 89
all 9134
imp 9135 89
imp 2596 113
imp 9136 9137
spec 130 1 1790
spec 129 117 9139
spec 9138 272 9140
mp 441 9141 1790
mp 9132 9142 1790
mp 8568 9128 9143
intro 9144
intro 9145
gen 9146
mp 448 9120 9147
= 2069 132
imp 9149 89
all 9150
imp 9151 89
imp 6713 113
imp 7813 9153
spec 129 589 9139
spec 9154 117 9155
* 638 596
s 9157
= 7 9158
imp 9159 89
all 9160
imp 9161 89
* 1 9158
+ 9163 5
= 767 9164
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
imp 9162 9169
imp 9170 89
= 8 767
imp 9172 89
all 9173
imp 9174 89
imp 9171 9175
= 8 800
imp 9177 89
all 9178
imp 9179 89
imp 809 9180
all 9181
= 8 1239
imp 9183 89
all 9184
imp 9185 89
imp 8182 9186
all 9187
all 9188
spec 633 589 1790
spec 9189 272 9190
spec 9182 17 9191
spec 9176 1 9192
mp 7607 9193 1790
mp 9124 9156 9194
mp 9152 9195 1790
mp 441 9148 9196
imp 7696 9038
imp 2692 9198
all 9199
all 9200
imp 9201 89
all 9202
imp 9203 89
spec 9202 1 1790
= 5 272
imp 9206 89
= 742 596
imp 9208 89
all 9209
imp 9210 89
= 589 8295
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 8294 9216
imp 9217 89
= 132 8295
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 8294 9223
imp 9224 89
imp 9218 9225
imp 9211 9226
= 272 7666
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 7664 9232
imp 9233 89
imp 9072 9234
imp 1170 9235
all 9236
spec 9237 5 1790
spec 9227 1 9238
mp 760 9239 1790
* 376 1239
s 9241
= 7 9242
imp 9243 89
all 9244
imp 9245 89
* 1 9242
+ 9247 5
= 1501 9248
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 9246 9253
imp 9254 89
imp 9255 9218
imp 9211 9256
imp 7720 9072
imp 1170 9258
all 9259
spec 9260 5 1790
spec 9257 1 9261
mp 760 9262 1790
mp 7673 9263 1790
mp 8739 9240 9264
intro 9265
= 25 589
imp 9267 89
all 9268
imp 9269 89
spec 7816 272 7817
spec 7823 272 7824
mp 870 9272 1790
mp 9270 9271 9273
mp 9207 9274 1790
mp 760 9266 9275
mp 8630 1790 9276
intro 9277
* 6 767
s 9279
= 174 9280
imp 9281 89
all 9282
imp 9283 89
* 1 9280
+ 9285 17
= 132 9286
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 9284 9291
imp 9292 89
subst 1612 5 272 1790 2516
* 866 800
s 9295
= 7 9296
imp 9297 89
all 9298
imp 9299 89
* 1 9296
+ 9301 5
= 1239 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9300 9307
imp 9308 89
* 1286 767
s 9310
= 7 9311
imp 9312 89
all 9313
imp 9314 89
* 1 9311
+ 9316 5
= 132 9317
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 9315 9322
imp 9323 89
= 639 9296
imp 9325 89
all 9326
imp 9327 89
+ 9301 132
= 1239 9329
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 9328 9334
imp 9335 89
* 1286 1239
s 9337
= 1855 9338
imp 9339 89
all 9340
imp 9341 89
* 1 9338
+ 9343 272
= 1501 9344
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 9342 9349
imp 9350 89
= 7 9338
imp 9352 89
all 9353
imp 9354 89
+ 9343 5
= 1501 9356
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 9355 9361
imp 9362 89
imp 9363 3270
imp 9351 9364
* 2846 1501
s 9366
= 174 9367
imp 9368 89
all 9369
imp 9370 89
* 1 9367
+ 9372 17
= 2075 9373
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 9371 9378
imp 9379 89
= 7 9367
imp 9381 89
all 9382
imp 9383 89
+ 9372 5
= 2075 9385
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
imp 9384 9390
imp 9391 89
imp 9392 109
imp 9380 9393
all 9394
* 376 2075
s 9396
= 174 9397
imp 9398 89
all 9399
imp 9400 89
* 1 9397
+ 9402 17
= 2147 9403
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
imp 9401 9408
imp 9409 89
= 7 9397
imp 9411 89
all 9412
imp 9413 89
+ 9402 5
= 2147 9415
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 9414 9420
imp 9421 89
imp 9422 109
imp 9410 9423
all 9424
all 9425
= 2236 539
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
imp 537 9431
imp 9432 89
= 2236 694
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 693 9438
imp 9439 89
imp 9440 109
imp 9433 9441
all 9442
all 9443
all 9444
spec 707 800 1790
spec 9445 767 9446
spec 9426 272 9447
spec 9395 117 9448
spec 9365 1 9449
mp 9336 9450 1790
mp 9309 9451 1790
subst 9324 117 1 9452 1790
intro 9453
* 6 1239
s 9455
= 174 9456
imp 9457 89
all 9458
imp 9459 89
* 1 9456
+ 9461 17
= 1501 9462
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
imp 9460 9467
imp 9468 89
= 1 589
refl 272
law 9471
subst 9470 272 5 9294 9472
subst 9469 5 272 9473 1790
mp 9309 9454 9474
subst 9293 272 5 9294 9475
mp 8630 1790 9476
intro 9477
mp 9207 9278 9478
intro 9479
dne 9480
intro 9481
intro 9482
gen 9483
gen 9484
mp 8975 9205 9485
intro 9486
intro 9487
mp 8997 1790 1790
intro 9489
intro 9490
mp 8999 1790 9491
intro 9492
dne 9493
mp 8997 9488 9494
intro 9495
mp 8993 1790 1790
intro 9497
intro 9498
mp 8999 1790 9499
intro 9500
dne 9501
mp 8993 9496 9502
intro 9503
mp 9000 9504 1790
mp 9204 1790 9505
intro 9506
gen 9507
mp 9002 9197 9508
intro 9509
dne 9510
mp 8978 1790 9511
intro 9512
gen 9513
mp 8954 8971 9514
intro 9515
dne 9516
mp 8952 1790 9517
intro 9518
gen 9519
mp 8865 8941 9520
intro 9521
dne 9522
intro 9523
= 25 173
imp 9525 89
all 9526
imp 9527 89
imp 191 113
imp 9528 9529
spec 129 198 9139
spec 9530 17 9531
spec 107 1 1790
mp 107 9532 9533
mp 500 9534 1790
mp 357 9524 9535
intro 9536
intro 9537
gen 9538
mp 8889 8940 9539
mp 8868 8876 9540
intro 9541
intro 9542
intro 9543
gen 9544
gen 9545
gen 9546
gen 9547
mp 741 8855 9548
intro 9549
+ 547 5
= 9551 272
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 693 9556
imp 9557 89
+ 547 17
= 9559 272
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
imp 537 9564
imp 9565 89
= 742 8980
imp 9567 89
all 9568
imp 9569 89
* 8980 1
+ 9571 117
= 9572 589
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 9570 9577
imp 9578 89
= 7 8980
imp 9580 89
all 9581
imp 9582 89
+ 9571 5
= 9584 589
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 9583 9589
imp 9590 89
imp 9591 2496
imp 9579 9592
* 9011 1
+ 9594 17
= 9595 596
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
imp 9015 9600
imp 9601 89
= 7 9011
imp 9603 89
all 9604
imp 9605 89
+ 9594 5
= 9607 596
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
imp 9606 9612
imp 9613 89
imp 9614 109
imp 9602 9615
all 9616
= 664 767
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 663 9622
imp 9623 89
= 382 767
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
imp 380 9629
imp 9630 89
imp 9631 109
imp 9624 9632
all 9633
all 9634
spec 683 132 1790
spec 9635 257 9636
spec 9617 5 9637
spec 9593 1 9638
+ 8985 5
= 589 9640
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 9583 9645
imp 9646 89
imp 9647 9591
* 591 1
+ 9649 5
= 9650 596
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 595 9655
imp 9656 89
imp 605 9657
all 9658
= 767 264
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
imp 262 9664
imp 9665 89
= 396 767
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 262 9671
imp 9672 89
imp 9666 9673
all 9674
all 9675
spec 688 132 1790
spec 9676 117 9677
spec 9659 17 9678
spec 9648 5 9679
mp 546 9680 1790
mp 9566 9639 9681
spec 9648 1 9679
mp 701 9683 1790
mp 9558 9682 9684
intro 9685
intro 9686
gen 9687
gen 9688
gen 9689
gen 9690
gen 9691
mp 708 9550 9692
intro 9693
mp 262 1790 1790
intro 9695
intro 9696
mp 270 1790 9697
intro 9698
dne 9699
mp 262 1790 9700
mp 268 1790 1790
intro 9702
intro 9703
mp 270 1790 9704
intro 9705
dne 9706
spec 9561 1 1790
* 505 5
+ 9709 17
= 9710 1
= 1 272
refl 132
law 9713
subst 9712 132 264 1790 9714
= 9710 42
= 547 538
spec 66 258 1790
spec 9717 1 9718
refl 396
law 9720
subst 9716 395 263 9719 9721
subst 9711 264 132 9715 9722
mp 397 9708 9723
intro 9724
mp 9563 1790 9725
intro 9726
gen 9727
mp 267 9707 9728
intro 9729
dne 9730
mp 400 9701 9731
intro 9732
intro 9733
gen 9734
gen 9735
gen 9736
gen 9737
mp 689 9694 9738
intro 9739
imp 650 89
all 9741
+ 645 17
= 646 9743
+ 1 132
= 9745 5899
= 132 117
imp 9746 9747
= 5878 13
= 272 5
imp 9749 9750
all 9751
spec 46 117 1790
spec 9752 17 9753
spec 9748 645 9754
+ 6520 132
= 9756 1
= 589 1
* 640 1
+ 9759 117
+ 6520 117
= 9760 9761
= 742 640
imp 9763 89
all 9764
imp 9765 89
= 639 866
imp 9767 89
all 9768
imp 9769 89
+ 1021 117
= 9771 589
+ 9759 132
= 9773 589
imp 9774 209
imp 9772 9775
imp 9770 9776
= 1855 1286
imp 9778 89
all 9779
imp 9780 89
+ 1174 132
= 9782 596
* 866 1
+ 9784 272
= 9785 596
imp 9786 209
imp 9783 9787
imp 9781 9788
all 9789
= 4473 2846
imp 9791 89
all 9792
imp 9793 89
+ 1287 272
= 9795 767
* 1286 1
+ 9797 17
= 9798 767
imp 9799 209
imp 9796 9800
imp 9794 9801
all 9802
all 9803
= 639 3317
imp 9805 89
all 9806
imp 9807 89
+ 2847 117
= 9809 800
* 2846 1
+ 9811 17
= 9812 800
imp 9813 209
imp 9810 9814
imp 9808 9815
all 9816
all 9817
all 9818
= 646 1239
= 649 1239
imp 9821 209
imp 9820 9822
imp 644 9823
all 9824
all 9825
all 9826
all 9827
spec 658 272 1790
spec 9828 132 9829
spec 9819 17 9830
spec 9804 117 9831
spec 9790 1 9832
spec 9777 5 9833
mp 9766 9834 1790
mp 650 9835 1790
mp 647 9836 1790
mp 113 2500 9837
= 1855 866
imp 9839 89
all 9840
imp 9841 89
= 9756 589
= 9760 589
imp 9844 357
imp 9843 9845
imp 9842 9846
= 4473 1286
imp 9848 89
all 9849
imp 9850 89
+ 1174 272
= 9852 596
+ 9784 132
= 9854 596
imp 9855 209
imp 9853 9856
imp 9851 9857
all 9858
= 4531 2846
imp 9860 89
all 9861
imp 9862 89
+ 1287 589
= 9864 767
imp 9865 9800
imp 9863 9866
all 9867
all 9868
spec 9819 117 9830
spec 9869 17 9870
spec 9859 5 9871
spec 9847 1 9872
mp 644 9873 1790
mp 647 9874 1790
mp 650 9875 1790
mp 209 9838 9876
subst 1612 5 1 9877 2516
subst 2433 1 5 9878 2435
refl 9743
law 9880
subst 9762 5 1 9879 9881
= 1 9771
refl 649
law 9884
subst 9883 649 272 1790 9885
subst 9758 649 9743 9882 9886
subst 9757 272 9743 9887 1790
mp 9744 9755 9888
mp 6398 1790 9889
intro 9890
gen 9891
mp 9742 1790 9892
intro 9893
dne 9894
mp 37 1790 9895
intro 9896
gen 9897
mp 667 1790 9898
intro 9899
dne 9900
intro 9901
mp 675 1790 1790
intro 9903
intro 9904
mp 677 1790 9905
intro 9906
dne 9907
mp 675 9902 9908
intro 9909
mp 380 1790 1790
intro 9911
intro 9912
mp 677 1790 9913
intro 9914
dne 9915
mp 380 9910 9916
intro 9917
mp 678 9918 1790
intro 9919
mp 668 1790 1790
intro 9921
intro 9922
mp 670 1790 9923
intro 9924
dne 9925
mp 668 9920 9926
intro 9927
mp 663 1790 1790
intro 9929
intro 9930
mp 670 1790 9931
intro 9932
dne 9933
mp 663 9928 9934
intro 9935
mp 671 9936 1790
intro 9937
intro 9938
gen 9939
gen 9940
gen 9941
gen 9942
mp 684 9740 9943
intro 9944
s 9756
+ 9946 1
= 9947 9756
imp 9948 89
all 9949
imp 9950 89
spec 186 646 1790
+ 9771 1
= 9953 9756
imp 9954 89
all 9955
imp 9956 89
= 9947 9771
imp 9958 89
all 9959
imp 9960 89
+ 6888 272
s 9962
+ 9963 1
* 866 17
+ 9965 132
= 9964 9966
imp 9967 89
all 9968
imp 9969 89
+ 9966 1
= 9971 5
imp 9972 89
all 9973
imp 9974 89
= 9964 5
imp 9976 89
all 9977
imp 9978 89
imp 9975 9979
imp 9970 9980
* 1286 132
+ 9982 589
s 9983
+ 9984 1
= 9985 17
imp 9986 89
all 9987
imp 9988 89
= 9985 5
imp 9990 89
all 9991
imp 9992 89
imp 113 9993
imp 9989 9994
all 9995
s 646
spec 130 9997 1790
spec 9996 649 9998
spec 9981 646 9999
+ 6520 640
+ 10001 1
= 10002 9771
imp 10003 89
all 10004
imp 10005 89
= 9947 10001
imp 10007 89
all 10008
imp 10009 89
+ 6888 866
= 9964 10011
imp 10012 89
all 10013
imp 10014 89
+ 10011 1
= 10016 5
imp 10017 89
all 10018
imp 10019 89
imp 10020 9979
imp 10015 10021
+ 645 638
spec 9996 10023 9998
spec 10022 649 10024
+ 6520 638
+ 10026 1
= 10027 10001
imp 10028 89
all 10029
imp 10030 89
= 9947 10026
imp 10032 89
all 10033
imp 10034 89
+ 6888 640
= 9964 10036
imp 10037 89
all 10038
imp 10039 89
+ 10036 1
= 10041 5
imp 10042 89
all 10043
imp 10044 89
imp 10045 9979
imp 10040 10046
+ 645 376
spec 9996 10048 9998
spec 10047 10023 10049
= 9997 10048
= 9946 1
imp 10052 9979
spec 115 9997 1790
spec 10053 10048 10054
= 1 10026
addS 645 117
law 10057
refl 10048
law 10059
subst 10056 10048 9997 10058 10060
mp 10051 10055 10061
mp 10035 10050 10062
+ 6520 1
= 10064 6520
imp 10065 89
all 10066
imp 10067 89
+ 6888 1
= 10069 6888
imp 10070 89
all 10071
imp 10072 89
= 1855 5
imp 10074 89
all 10075
imp 10076 89
+ 6888 5
= 10041 10078
imp 10079 89
all 10080
imp 10081 89
imp 10077 10082
imp 10073 10083
+ 9982 1
= 10085 9982
imp 10086 89
all 10087
imp 10088 89
+ 9982 17
+ 10090 1
+ 9982 5
= 10091 10092
imp 10093 89
all 10094
imp 10095 89
imp 113 10096
imp 10089 10097
all 10098
+ 7995 1
= 10100 117
imp 10101 89
all 10102
imp 10103 89
+ 7995 17
+ 10105 1
= 10106 140
imp 10107 89
all 10108
imp 10109 89
imp 113 10110
imp 10104 10111
all 10112
all 10113
spec 149 645 1790
spec 10114 645 10115
spec 10099 376 10116
spec 10084 638 10117
spec 97 645 1790
mp 10068 10118 10119
mp 644 10120 1790
mp 10031 10063 10121
mp 10010 10025 10122
+ 1021 1
= 10124 9771
imp 10125 89
all 10126
imp 10127 89
= 10002 1021
imp 10129 89
all 10130
imp 10131 89
= 10016 9965
imp 10133 89
all 10134
imp 10135 89
+ 9965 1
= 10137 5
imp 10138 89
all 10139
imp 10140 89
imp 10141 10020
imp 10136 10142
+ 9982 1286
+ 10144 1
= 10145 17
imp 10146 89
all 10147
imp 10148 89
= 10145 5
imp 10150 89
all 10151
imp 10152 89
imp 113 10153
imp 10149 10154
all 10155
spec 130 10023 1790
spec 10156 648 10157
spec 10143 649 10158
* 640 173
+ 10160 1
= 10161 1021
imp 10162 89
all 10163
imp 10164 89
= 10002 10160
imp 10166 89
all 10167
imp 10168 89
* 866 376
= 10016 10170
imp 10171 89
all 10172
imp 10173 89
+ 10170 1
= 10175 5
imp 10176 89
all 10177
imp 10178 89
imp 10179 10020
imp 10174 10180
* 638 6
spec 10156 10182 10157
spec 10181 648 10183
= 10023 10182
= 10001 1
imp 10186 10020
spec 115 10023 1790
spec 10187 10182 10188
= 1 10160
mulS 638 5
law 10191
refl 10182
law 10193
subst 10190 10182 10023 10192 10194
mp 10185 10189 10195
mp 10169 10184 10196
= 10175 1174
imp 10198 89
all 10199
imp 10200 89
imp 6717 10201
imp 6887 10202
= 4531 1286
imp 10204 89
all 10205
imp 10206 89
* 1286 17
+ 10208 1
= 10209 1287
imp 10210 89
all 10211
imp 10212 89
imp 113 10213
imp 10207 10214
all 10215
= 7894 117
imp 10217 89
all 10218
imp 10219 89
* 2846 17
+ 10221 1
= 10222 153
imp 10223 89
all 10224
imp 10225 89
imp 113 10226
imp 10220 10227
all 10228
all 10229
spec 162 638 1790
spec 10230 638 10231
spec 10216 6 10232
spec 10203 1 10233
mp 6883 10234 6921
mp 191 10235 1790
mp 10165 10197 10236
mp 10132 10159 10237
= 649 649
spec 10126 17 1790
mp 10239 10240 9885
intro 10241
mp 10128 10238 10242
mp 10006 10123 10243
mp 9961 10000 10244
= 649 646
= 9771 1
imp 10247 9975
spec 115 649 1790
spec 10248 646 10249
= 1 9756
refl 646
law 10252
subst 10251 646 272 1790 10253
subst 10247 272 646 10254 1790
mp 10246 10250 10255
mp 9957 10245 10256
mp 9951 9952 10257
intro 10258
imp 209 89
spec 636 1 1790
spec 635 5 10261
mp 10260 10262 1790
mp 191 10259 10263
intro 10264
dne 10265
intro 10266
intro 10267
intro 10268
gen 10269
gen 10270
gen 10271
gen 10272
gen 10273
gen 10274
mp 659 9945 10275
intro 10276
imp 2433 89
spec 215 1 1790
spec 214 5 10279
imp 365 357
spec 211 5 1790
spec 10281 1 10282
mp 205 10283 1790
mp 209 10280 10284
imp 2496 126
spec 115 5 1790
spec 10286 1 10287
subst 2433 1 5 1790 2435
mp 109 10288 10289
mp 113 1790 10290
intro 10291
mp 10278 10285 10292
intro 10293
gen 10294
gen 10295
mp 637 10277 10296
intro 10297
+ 5 263
= 10299 132
spec 9134 263 1790
* 5 505
+ 17 10302
= 10303 1
= 25 42
spec 15 5 1790
spec 10305 263 10306
subst 10304 264 132 9715 10307
mp 10300 10301 10308
intro 10309
mp 9136 1790 10310
intro 10311
gen 10312
mp 267 9707 10313
intro 10314
dne 10315
intro 10316
gen 10317
gen 10318
gen 10319
gen 10320
mp 634 10298 10321
intro 10322
= 7 132
imp 10324 89
all 10325
imp 10326 89
* 6 272
s 10328
* 10329 1
* 8980 17
s 10331
= 10330 10332
imp 10333 89
all 10334
imp 10335 89
imp 10327 10336
all 10337
imp 10338 89
all 10339
imp 209 445
imp 322 10341
all 10342
* 6 589
s 10344
* 10345 1
* 7594 17
s 10347
= 10346 10348
imp 10349 89
all 10350
imp 10351 89
imp 500 10352
all 10353
imp 10354 89
all 10355
imp 10356 89
imp 10343 10357
imp 437 10358
spec 519 17 1790
spec 10359 5 10360
mp 570 10361 1790
mp 577 10362 1790
+ 8985 117
= 5 10364
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
imp 9570 10369
imp 10370 89
imp 776 8630
imp 760 10372
all 10373
all 10374
imp 10375 89
imp 10371 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
s 9709
* 504 272
+ 10383 17
* 10382 10384
+ 272 10385
= 10386 539
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 537 10391
imp 10392 89
* 9011 117
s 10394
* 9010 596
+ 10396 132
* 10395 10397
+ 596 10398
= 10399 598
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 595 10404
imp 10405 89
imp 605 10406
imp 588 10407
all 10408
all 10409
imp 10410 89
imp 10393 10411
imp 10412 89
s 395
* 257 132
+ 10415 5
* 10414 10416
+ 132 10417
spec 10379 10418 1790
= 25 504
imp 10420 89
all 10421
imp 10422 89
imp 126 7822
spec 180 5 1790
spec 10424 257 10425
= 133 504
imp 10427 89
all 10428
imp 10429 89
imp 2596 126
imp 3548 10431
imp 113 712
imp 1319 10433
all 10434
spec 130 5 1790
spec 10435 117 10436
spec 10432 257 10437
mp 3265 10438 1790
+ 7492 1
= 10440 504
imp 10441 89
all 10442
imp 10443 89
= 133 7492
imp 10445 89
all 10446
imp 10447 89
* 51 272
= 1334 10449
imp 10450 89
all 10451
imp 10452 89
+ 10449 1
= 10454 5
imp 10455 89
all 10456
imp 10457 89
imp 10458 2596
imp 10453 10459
imp 113 8427
imp 3354 10461
all 10462
spec 130 117 1790
spec 10463 7015 10464
spec 10460 257 10465
= 117 7015
imp 3270 2596
spec 115 117 1790
spec 10468 7015 10469
= 1 7492
spec 56 117 1790
refl 7015
law 10473
subst 10471 7015 117 10472 10474
mp 10467 10470 10475
mp 10448 10466 10476
= 133 132
imp 10478 89
all 10479
imp 10480 89
= 309 376
imp 10482 89
all 10483
imp 10484 89
= 309 638
imp 10486 89
all 10487
imp 10488 89
= 10454 645
imp 10490 89
all 10491
imp 10492 89
imp 2596 10493
imp 10489 10494
= 309 640
imp 10496 89
all 10497
imp 10498 89
+ 6606 1
= 10500 1021
imp 10501 89
all 10502
imp 10503 89
imp 113 10504
imp 10499 10505
all 10506
= 10500 153
imp 10508 89
all 10509
imp 10510 89
imp 113 10511
imp 570 10512
all 10513
all 10514
spec 162 51 1790
spec 10515 173 10516
spec 10507 117 10517
spec 10495 117 10518
spec 313 17 1790
mp 10485 10519 10520
spec 97 117 1790
mp 10481 10521 10522
mp 10444 10477 10523
mp 10430 10439 10524
mp 10423 10426 10525
mp 537 1790 10526
* 1 10416
+ 10528 132
* 10529 258
+ 10530 5
= 10418 10531
spec 10388 10529 1790
s 547
* 10534 10384
+ 272 10535
* 1 10384
+ 10537 272
* 10538 505
+ 10539 17
= 10536 10540
s 9571
* 8979 589
+ 10543 5
* 10542 10544
+ 589 10545
* 1 10544
+ 10547 589
* 10548 8980
+ 10549 5
= 10546 10550
all 10551
s 9594
* 9010 17
+ 10554 5
* 10553 10555
+ 17 10556
* 1 10555
+ 10558 17
* 10559 9011
+ 10560 5
= 10557 10561
all 10562
all 10563
spec 532 257 1790
spec 10564 132 10565
spec 10552 5 10566
spec 10541 1 10567
mp 10532 10533 10568
intro 10569
mp 10390 10527 10570
intro 10571
mp 10393 1790 10572
= 9649 10398
imp 10574 89
all 10575
imp 10576 89
* 8157 1
= 10578 5
imp 10579 89
all 10580
imp 10581 89
+ 767 5
= 10583 8194
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 8193 10588
imp 10589 89
imp 10582 10590
imp 8201 10591
+ 10543 117
* 10332 10593
= 174 8203
imp 10595 89
all 10596
imp 10597 89
+ 8208 17
= 800 10599
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
imp 10598 10604
imp 10605 89
* 8203 1
= 10607 5
imp 10608 89
all 10609
imp 10610 89
+ 800 5
= 10612 10599
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
imp 10598 10617
imp 10618 89
imp 10611 10619
imp 10606 10620
all 10621
= 174 8747
imp 10623 89
all 10624
imp 10625 89
+ 8752 17
= 1239 10627
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 10626 10632
imp 10633 89
* 8747 1
= 10635 5
imp 10636 89
all 10637
imp 10638 89
+ 1239 5
= 10640 10627
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10626 10645
imp 10646 89
imp 10639 10647
imp 10634 10648
all 10649
all 10650
= 1501 539
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
imp 537 10656
imp 10657 89
+ 1501 5
= 10659 539
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
imp 537 10664
imp 10665 89
imp 551 10666
imp 10658 10667
all 10668
all 10669
all 10670
spec 565 589 1790
spec 10671 272 10672
spec 10651 5 10673
spec 10622 1 10674
spec 10592 10594 10675
mp 605 10676 1790
= 9649 10395
imp 10678 89
all 10679
imp 10680 89
* 866 596
s 10682
* 10683 132
s 10684
= 10578 10685
imp 10686 89
all 10687
imp 10688 89
* 10685 5
= 10578 10690
imp 10691 89
all 10692
imp 10693 89
imp 10689 10694
= 10607 17
imp 10696 89
all 10697
imp 10698 89
= 10607 69
imp 10700 89
all 10701
imp 10702 89
imp 10699 10703
all 10704
spec 342 10329 1790
spec 10705 10332 10706
spec 10695 10593 10707
= 7 589
imp 10709 89
all 10710
imp 10711 89
* 6 596
s 10713
* 10714 1
= 10715 10685
imp 10716 89
all 10717
imp 10718 89
imp 10712 10719
spec 10720 5 1790
mp 588 10721 1790
mp 10681 10708 10722
mp 10577 10677 10723
intro 10724
intro 10725
gen 10726
gen 10727
mp 10410 10573 10728
intro 10729
mp 10413 10419 10730
intro 10731
mp 10381 1790 10732
intro 10733
gen 10734
mp 10340 10363 10735
intro 10736
dne 10737
intro 10738
intro 10739
intro 10740
gen 10741
gen 10742
gen 10743
gen 10744
mp 629 10323 10745
intro 10746
mp 537 1790 1790
intro 10748
intro 10749
mp 545 1790 10750
intro 10751
dne 10752
mp 537 1790 10753
mp 543 1790 1790
intro 10755
intro 10756
mp 545 1790 10757
intro 10758
dne 10759
+ 589 17
= 10761 10364
imp 10762 89
all 10763
imp 10764 89
= 9571 17
imp 10766 89
all 10767
+ 596 117
+ 9016 132
= 10769 10770
imp 10771 89
all 10772
imp 10773 89
* 8 8980
+ 10775 117
= 10761 10776
spec 10772 8 1790
* 18 9011
+ 10779 132
= 5899 10780
* 5 8980
+ 10782 117
= 1 596
refl 589
law 10785
subst 10784 589 10783 1790 10786
* 17 9011
+ 10788 132
+ 10789 1
= 10790 10780
* 9011 5
= 1 10792
refl 9571
law 10794
subst 10793 9571 17 1790 10795
subst 2015 17 9571 10796 2464
+ 10789 10792
= 10798 1
* 1 4977
* 5 4977
+ 273 117
+ 10801 10802
+ 5 10803
+ 2747 10804
+ 10800 10805
+ 1 10806
= 1 10780
= 10780 1
+ 10801 273
+ 5 10810
+ 2747 10811
+ 10800 10812
+ 1 10813
+ 10814 117
* 272 589
* 5 10816
* 17 10816
+ 10818 6399
+ 17 10819
+ 927 10820
+ 10817 10821
+ 5 10822
+ 10823 132
= 10824 1
+ 10813 117
+ 1 10826
+ 10822 132
+ 5 10828
= 10829 8
= 10828 1
+ 10812 117
+ 10800 10832
+ 10821 132
+ 10817 10834
+ 10817 1
= 10835 10836
= 10834 1
+ 10811 117
+ 2747 10839
+ 10820 132
+ 927 10841
+ 927 1
= 10842 10843
= 10841 1
+ 10810 117
+ 5 10846
+ 10819 132
+ 17 10848
= 10849 25
+ 10819 1
+ 6399 1
+ 10818 10852
= 10851 10853
* 589 596
* 117 10855
+ 10856 5
+ 10857 1
+ 10856 8
= 10858 10859
all 10860
spec 23 10801 1790
spec 10861 273 10862
spec 10854 117 10863
refl 10847
law 10865
subst 10850 10846 10803 10864 10866
+ 10820 1
+ 17 10851
= 10868 10869
+ 117 8
= 164 10871
all 10872
spec 23 5 1790
spec 10873 10810 10874
spec 10870 117 10875
subst 10845 10847 10804 10867 10876
refl 10840
law 10878
subst 10844 10839 10804 10877 10879
+ 10821 1
+ 927 10868
= 10881 10882
+ 4294 5
+ 10884 1
+ 4294 8
= 10885 10886
all 10887
spec 23 2747 1790
spec 10888 10811 10889
spec 10883 117 10890
subst 10838 10840 10805 10880 10891
refl 10833
law 10893
subst 10837 10832 10805 10892 10894
+ 10822 1
+ 10817 10881
= 10896 10897
* 17 10855
+ 10899 5
+ 10900 1
+ 10899 8
= 10901 10902
all 10903
spec 23 10800 1790
spec 10904 10812 10905
spec 10898 117 10906
subst 10831 10833 10806 10895 10907
refl 10827
law 10909
subst 10830 10826 10806 10908 10910
+ 10823 1
+ 5 10896
= 10912 10913
spec 23 1 1790
spec 22 10813 10915
spec 10914 117 10916
subst 10825 10827 10807 10911 10917
= 10780 9745
= 10779 1
+ 4977 272
+ 51 10921
* 13 10922
+ 5 17
+ 10816 589
+ 51 10925
* 10924 10926
= 10927 1
+ 10800 2747
+ 1 10929
+ 10930 10811
+ 10817 927
+ 5 10932
+ 10933 10820
= 10934 1
+ 10929 10811
+ 1 10936
+ 10932 10820
+ 5 10938
= 10939 8
+ 10932 1
+ 10817 10843
= 10941 10942
spec 10904 2747 10905
spec 10943 10811 10944
refl 10937
law 10946
subst 10940 10936 10813 10945 10947
+ 10933 1
+ 5 10941
= 10949 10950
spec 22 10929 10915
spec 10951 10811 10952
subst 10935 10937 10814 10948 10953
* 1 10922
* 5 10922
+ 10955 10956
* 5 10926
* 17 10926
+ 10958 10959
= 10960 1
+ 10930 10956
+ 10933 10959
= 10963 10949
= 10959 1
* 5 51
* 5 10921
+ 10966 10967
* 17 51
* 17 10925
+ 10969 10970
= 10971 1
+ 5 10967
+ 17 10970
= 10974 25
+ 10816 1
* 17 10976
+ 10818 70
= 10977 10978
* 117 8
+ 153 331
= 10980 10981
all 10982
spec 74 5 1790
spec 10983 4977 10984
spec 10979 272 10985
refl 10973
law 10987
subst 10975 10967 10810 10986 10988
+ 1 10970
= 10971 10990
refl 10968
law 10992
subst 10991 10966 5 5620 10993
subst 10972 10973 10811 10989 10994
* 17 309
+ 10969 70
= 10996 10997
spec 10983 51 10984
spec 10998 10921 10999
subst 10965 10968 10811 10995 11000
refl 10962
law 11002
subst 10964 10956 10811 11001 11003
+ 1 10959
= 10960 11005
= 10958 1
* 1 10921
+ 52 11008
* 5 10925
+ 10966 11010
= 11011 1
+ 1 11008
+ 5 11010
= 11014 8
* 5 10976
+ 10817 59
= 11016 11017
spec 74 1 1790
spec 73 4977 11019
spec 11018 272 11020
refl 11013
law 11022
subst 11015 11008 10929 11021 11023
+ 1 11010
= 11011 11025
refl 11009
law 11027
subst 11026 52 1 2449 11028
subst 11012 11013 10930 11024 11029
* 5 309
+ 10966 59
= 11031 11032
spec 73 51 11019
spec 11033 10921 11034
subst 11007 11009 10930 11030 11035
refl 10957
law 11037
subst 11006 10955 10930 11036 11038
subst 10961 10962 10931 11004 11039
* 10924 1
+ 59 70
= 11041 11042
spec 80 1 1790
spec 79 5 11044
spec 11043 10922 11045
subst 10928 10957 10931 11040 11046
subst 10928 10931 10814 10954 11047
* 13 8980
* 10924 9011
= 11050 11041
= 9011 1
+ 10921 51
+ 10925 51
= 11054 1
+ 51 272
+ 4977 11056
+ 10816 309
+ 51 10976
= 11058 11059
+ 10855 8
+ 10855 1
+ 5 11062
= 11061 11063
all 11064
spec 34 4977 1790
spec 11065 51 11066
spec 11060 272 11067
+ 4977 5942
+ 589 51
+ 10816 11070
= 11071 10976
+ 1 589
= 1493 11073
spec 15 272 1790
spec 11074 51 11075
refl 11069
law 11077
subst 11072 5942 11056 11076 11078
+ 10925 1
+ 10816 1493
= 11080 11081
+ 10855 5
+ 11083 1
= 11084 11061
all 11085
spec 23 4977 1790
spec 11086 272 11087
spec 11082 51 11088
subst 11055 11069 11057 11079 11089
subst 11055 11057 10922 11068 11090
s 10921
= 1 11054
+ 10921 0
s 11094
+ 10925 0
s 11096
= 11097 198
add0 10921
law 11099
refl 11095
law 11101
subst 11098 11094 10921 11100 11102
addS 10921 0
law 11104
subst 11055 11095 11092 11103 11105
refl 11053
law 11107
subst 11093 11053 11092 11106 11108
= 9011 198
= 9010 1
* 5928 272
* 11056 589
= 11113 1
+ 272 4977
spec 11074 4977 11075
+ 10449 4977
* 51 589
+ 11118 10816
+ 1 10816
= 11119 11120
spec 56 272 1790
refl 11117
law 11123
subst 11121 10449 272 11122 11124
* 11056 1
+ 55 1273
= 11126 11127
+ 51 5
* 11129 1
+ 55 59
= 11130 11131
all 11132
spec 80 51 1790
spec 11133 132 11134
spec 11128 272 11135
subst 11114 11117 11115 11125 11136
subst 11114 11115 10921 11116 11137
= 9010 5679
= 640 1
= 1 5942
= 5942 1
+ 132 0
s 11143
= 5531 198
add0 132
law 11146
refl 11144
law 11148
subst 11145 11143 132 11147 11149
addS 132 0
law 11151
subst 11142 11144 638 11150 11152
refl 5940
law 11154
subst 11141 5940 638 11153 11155
subst 11140 5940 5928 5945 11156
refl 8979
law 11158
subst 11139 638 5928 11157 11159
subst 11111 11112 10921 11138 11160
refl 8980
law 11162
subst 11110 8979 10921 11161 11163
subst 11052 11092 11053 11109 11164
subst 11052 11053 10922 11091 11165
refl 11049
law 11167
subst 11051 8980 10922 11166 11168
= 10779 9016
spec 10305 1 10306
refl 10775
law 11172
subst 11170 8 13 11171 11173
subst 10920 11049 10923 11169 11174
subst 10920 10923 10814 11048 11175
refl 10776
law 11177
subst 10919 10775 10814 11176 11178
subst 10809 10815 10807 10918 11179
subst 10808 10776 10807 11180 11178
+ 10804 10930
+ 6399 132
+ 10818 11183
+ 17 11184
+ 11185 10933
= 11186 1
+ 2747 10803
+ 10800 11188
+ 1 11189
+ 5 11190
+ 927 11184
+ 10817 11192
+ 5 11193
+ 17 11194
= 11195 1
+ 5 11189
+ 1 11197
+ 17 11193
+ 5 11199
= 11200 8
= 11199 1
+ 5 11188
+ 10800 11203
+ 17 11192
+ 10817 11205
= 11206 10836
+ 17 10843
+ 927 25
= 11208 11209
+ 5 118
= 10871 11211
all 11212
spec 34 5 1790
spec 11213 2747 11214
spec 11210 10803 11215
refl 11204
law 11217
subst 11207 11203 10805 11216 11218
+ 17 10836
+ 10817 25
= 11220 11221
spec 11213 10800 11214
spec 11222 11188 11223
subst 11202 11204 10806 11219 11224
refl 11198
law 11226
subst 11201 11197 10806 11225 11227
spec 11213 1 11214
spec 32 11189 11229
subst 11196 11198 10807 11228 11230
+ 10803 10930
+ 5 11232
+ 11184 10933
+ 17 11234
= 11235 25
= 11234 1
+ 2747 10802
+ 10800 11238
+ 1 11239
+ 10801 11240
+ 927 11183
+ 10817 11242
+ 5 11243
+ 10818 11244
= 11245 1
+ 10801 11239
+ 1 11247
+ 10818 11243
+ 5 11249
= 11250 8
= 11249 1
+ 10801 11238
+ 10800 11253
+ 10818 11242
+ 10817 11255
= 11256 10836
+ 10818 10843
+ 10818 1
+ 927 11259
= 11258 11260
+ 10856 1
+ 5 11262
= 10859 11263
all 11264
spec 34 10801 1790
spec 11265 2747 11266
spec 11261 10802 11267
refl 11254
law 11269
subst 11257 11253 11188 11268 11270
+ 10818 10836
+ 10817 11259
= 11272 11273
spec 11265 10800 11266
spec 11274 11238 11275
subst 11252 11254 11189 11271 11276
refl 11248
law 11278
subst 11251 11247 11189 11277 11279
+ 10818 8
+ 5 11259
= 11281 11282
spec 11265 1 11266
spec 11283 11239 11284
subst 11246 11248 11190 11280 11285
+ 10802 10930
+ 10801 11287
+ 11183 10933
+ 10818 11289
= 11290 11259
= 11289 1
+ 2747 117
+ 10800 11293
+ 1 11294
+ 273 11295
+ 927 132
+ 10817 11297
+ 5 11298
+ 6399 11299
= 11300 1
+ 273 11294
+ 1 11302
+ 6399 11298
+ 5 11304
= 11305 8
= 11304 1
+ 273 11293
+ 10800 11308
+ 6399 11297
+ 10817 11310
= 11311 10836
+ 6399 10843
+ 927 10852
= 11313 11314
+ 7214 8
+ 7214 1
+ 5 11317
= 11316 11318
all 11319
spec 34 273 1790
spec 11320 2747 11321
spec 11315 117 11322
refl 11309
law 11324
subst 11312 11308 11238 11323 11325
+ 6399 10836
+ 10817 10852
= 11327 11328
spec 11320 10800 11321
spec 11329 11293 11330
subst 11307 11309 11239 11326 11331
refl 11303
law 11333
subst 11306 11302 11239 11332 11334
+ 6399 8
+ 5 10852
= 11336 11337
spec 11320 1 11321
spec 11338 11294 11339
subst 11301 11303 11240 11335 11340
+ 117 10930
+ 273 11342
+ 132 10933
+ 6399 11344
= 11345 10852
= 11344 1
+ 117 10929
+ 1 11348
+ 132 10932
+ 5 11350
= 11351 8
= 11350 1
+ 117 2747
+ 10800 11354
+ 132 927
+ 10817 11356
= 11357 10836
= 133 9745
spec 15 117 1790
spec 11359 2747 11360
refl 11355
law 11362
subst 11358 11354 11293 11361 11363
+ 132 10836
+ 10817 133
= 11365 11366
+ 272 8
+ 5 1334
= 11368 11369
all 11370
spec 34 117 1790
spec 11371 10800 11372
spec 11367 2747 11373
subst 11353 11355 11294 11364 11374
refl 11349
law 11376
subst 11352 11348 11294 11375 11377
spec 11371 1 11372
spec 5935 10929 11379
subst 11347 11349 11295 11378 11380
refl 11343
law 11382
subst 11346 11342 11295 11381 11383
+ 11183 1
+ 6399 133
= 11385 11386
+ 7214 5
+ 11388 1
= 11389 11316
all 11390
spec 23 273 1790
spec 11391 117 11392
spec 11387 10930 11393
subst 11292 11343 11296 11384 11394
subst 11292 11296 11240 11341 11395
refl 11288
law 11397
subst 11291 11287 11240 11396 11398
+ 11184 1
+ 10818 11385
= 11400 11401
spec 10861 10802 10862
spec 11402 10930 11403
subst 11237 11288 11241 11399 11404
subst 11237 11241 11190 11286 11405
refl 11233
law 11407
subst 11236 11232 11190 11406 11408
+ 11185 1
+ 17 11400
= 11410 11411
spec 10873 10803 10874
spec 11412 10930 11413
subst 11187 11233 11191 11409 11414
subst 11187 11191 10807 11231 11415
+ 10804 9571
+ 11185 10792
= 11418 11410
= 10792 1
* 10922 1
* 10926 5
= 11422 1
* 10921 1
+ 55 11424
* 10925 5
+ 238 11426
= 11427 1
+ 1 11424
+ 5 11426
= 11430 8
= 11426 1
+ 5027 1273
* 10816 5
+ 11434 7138
= 11435 1
+ 10800 1273
+ 10817 7138
= 11438 10836
= 1544 5679
spec 66 272 1790
spec 11440 1 11441
refl 11437
law 11443
subst 11439 1273 2747 11442 11444
+ 1 7138
= 11435 11446
= 11434 1
* 132 2747
* 272 927
= 11450 1
* 2724 272
* 273 1
* 5 1273
= 11453 11454
spec 85 132 5809
spec 11455 272 11456
* 1418 272
* 5008 589
= 11459 5679
spec 4970 1 4971
refl 11458
law 11462
subst 11460 1418 2724 11461 11463
= 1 11459
spec 7142 1 7143
spec 5011 272 11466
subst 11465 11458 11449 11467 11463
subst 11451 11458 11452 11464 11468
subst 11451 11452 10800 11457 11469
* 272 7138
= 11471 1273
refl 5028
law 11473
subst 11472 1273 2747 11442 11474
* 10816 1
* 272 1544
= 11476 11477
spec 7142 272 7143
spec 11478 1 11479
subst 11448 5028 11449 11475 11480
subst 11448 11449 10800 11470 11481
refl 11433
law 11483
subst 11447 5027 10800 11482 11484
subst 11436 11437 10929 11445 11485
* 10925 1
+ 11476 1544
= 11487 11488
* 11083 1
* 10855 1
+ 11491 59
= 11490 11492
all 11493
spec 80 4977 1790
spec 11494 272 11495
spec 11489 1 11496
subst 11432 11433 10929 11486 11497
refl 11429
law 11499
subst 11431 11424 10929 11498 11500
+ 1 11426
= 11427 11502
refl 11425
law 11504
subst 11503 55 1 1958 11505
subst 11428 11429 10930 11501 11506
* 10926 1
+ 55 11487
= 11508 11509
spec 11133 10921 11134
spec 11510 1 11511
subst 11423 11425 10930 11507 11512
= 10792 64
subst 11514 8980 10922 11166 10795
subst 11420 11421 10930 11513 11515
refl 11417
law 11517
subst 11419 9571 10930 11516 11518
+ 1 10792
= 10798 11520
= 10789 1
= 10789 9745
= 10788 1
= 10788 70
refl 10782
law 11526
subst 11525 8980 10922 11166 11527
subst 11524 10956 10811 11001 11528
refl 10783
law 11530
subst 11523 10782 10811 11529 11531
subst 11522 10839 10804 10877 11532
+ 10783 9571
refl 11534
law 11535
subst 11521 10783 10804 11533 11536
subst 10799 11417 11182 11519 11537
subst 10799 11182 10807 11416 11538
subst 10799 10807 10776 11181 11539
subst 10791 9571 17 10797 11540
subst 10781 10783 589 10787 11541
mp 10777 10778 11542
intro 11543
mp 10774 1790 11544
intro 11545
gen 11546
mp 10768 1790 11547
intro 11548
dne 11549
mp 10765 1790 11550
intro 11551
gen 11552
mp 542 10760 11553
intro 11554
dne 11555
mp 556 10754 11556
intro 11557
intro 11558
intro 11559
gen 11560
gen 11561
gen 11562
gen 11563
gen 11564
mp 566 10747 11565
intro 11566
+ 4964 17
* 743 11568
+ 117 11569
= 11570 1
* 1 4985
* 1 4304
* 117 117
* 17 11574
* 1 11575
+ 17 4304
+ 5 11577
+ 11576 11578
+ 11573 11579
+ 11572 11580
+ 64 11581
* 5 11568
+ 11583 117
* 11584 638
+ 11585 17
= 1 11586
= 11586 1
+ 11576 11577
+ 11573 11589
+ 11572 11590
+ 64 11591
+ 11592 5
* 5 4966
* 132 132
* 117 11595
* 5 11596
+ 117 1959
+ 11597 11598
+ 4974 11599
+ 11594 11600
+ 4067 11601
+ 11602 17
= 11603 1
+ 11591 5
+ 64 11605
+ 11601 17
+ 4067 11607
+ 4067 1
= 11608 11609
= 11607 1
+ 11590 5
+ 11572 11612
+ 11600 17
+ 11594 11614
+ 11594 1
= 11615 11616
= 11614 1
+ 11589 5
+ 11573 11619
+ 11599 17
+ 4974 11621
+ 4974 1
= 11622 11623
= 11621 1
+ 11577 5
+ 11576 11626
+ 11598 17
+ 11597 11628
+ 11597 1
= 11629 11630
= 11628 1
+ 5 4304
+ 17 11633
+ 117 25
+ 17 118
= 11635 11636
spec 5936 5 5937
spec 11637 4304 11638
+ 4304 5
+ 17 11640
+ 1959 17
+ 117 11642
= 11643 118
+ 1959 1
+ 1 1959
= 11645 11646
spec 15 4304 1790
spec 11647 5 11648
refl 11641
law 11650
subst 11644 11640 11633 11649 11651
+ 11598 1
+ 117 11645
= 11653 11654
spec 5955 4304 5956
spec 11655 5 11656
subst 11632 11641 11634 11652 11657
subst 11632 11634 11578 11639 11658
refl 11627
law 11660
subst 11631 11626 11578 11659 11661
+ 11599 1
+ 11597 11653
= 11663 11664
* 272 272
* 132 11666
* 17 11667
+ 11668 5
+ 11669 1
+ 11668 8
= 11670 11671
all 11672
spec 23 11576 1790
spec 11673 11577 11674
spec 11665 5 11675
subst 11625 11627 11579 11662 11676
refl 11620
law 11678
subst 11624 11619 11579 11677 11679
+ 11600 1
+ 4974 11663
= 11681 11682
* 17 4977
+ 11684 5
+ 11685 1
+ 11684 8
= 11686 11687
all 11688
spec 23 11573 1790
spec 11689 11589 11690
spec 11683 5 11691
subst 11618 11620 11580 11680 11692
refl 11613
law 11694
subst 11617 11612 11580 11693 11695
+ 11601 1
+ 11594 11681
= 11697 11698
* 17 874
+ 11700 5
+ 11701 1
+ 11700 8
= 11702 11703
all 11704
spec 23 11572 1790
spec 11705 11590 11706
spec 11699 5 11707
subst 11611 11613 11581 11696 11708
refl 11606
law 11710
subst 11610 11605 11581 11709 11711
+ 11602 1
+ 4067 11697
= 11713 11714
+ 11640 1
+ 4304 8
= 11716 11717
all 11718
spec 23 64 1790
spec 11719 11591 11720
spec 11715 5 11721
subst 11604 11606 11582 11712 11722
= 11586 42
= 11585 1
+ 11573 17
+ 64 11726
* 11727 5872
+ 4974 117
+ 4067 11729
* 11730 5928
= 11731 1
+ 64 11572
+ 11733 11590
+ 4067 11594
+ 11735 1
+ 4067 11616
= 11736 11737
spec 11719 11572 11720
spec 11738 11590 11739
* 64 5872
* 11726 5872
+ 11741 11742
* 4067 5928
* 11729 5928
+ 11744 11745
= 11746 1
+ 11733 11742
+ 11735 11745
= 11749 11736
= 11745 1
+ 11573 11576
+ 11752 11577
+ 4974 11597
+ 11754 1
+ 4974 11630
= 11755 11756
spec 11689 11576 11690
spec 11757 11577 11758
* 11573 5872
* 17 5872
+ 11760 11761
* 4974 5928
* 117 5928
+ 11763 11764
= 11765 1
+ 11752 11761
+ 11754 11764
= 11768 11755
= 11764 1
+ 10969 4304
* 117 51
+ 11772 1959
= 11773 11646
spec 53 17 1790
refl 11771
law 11776
subst 11774 10969 17 11775 11777
* 117 309
+ 11772 331
= 11779 11780
* 132 8
+ 2603 1418
= 11782 11783
all 11784
spec 74 17 1790
spec 11785 51 11786
spec 11781 117 11787
subst 11770 11771 11577 11778 11788
refl 11767
law 11790
subst 11769 11761 11577 11789 11791
+ 1 11764
= 11765 11793
= 11763 1
* 11573 51
* 11573 117
+ 11796 11797
* 4974 51
* 4974 132
+ 11799 11800
= 11801 1
+ 11573 11797
+ 4974 11800
= 11804 11623
= 11800 1
* 4304 117
* 1 11807
* 1959 132
* 5 11809
= 11810 59
* 1959 1
* 117 1418
= 11812 11813
all 5820
spec 86 17 1790
spec 11815 117 11816
spec 11814 117 11817
refl 11808
law 11819
subst 11811 11807 11575 11818 11820
* 4974 1
* 5 11812
= 11822 11823
spec 85 4304 5809
spec 11824 117 11825
subst 11806 11808 11576 11821 11826
refl 11803
law 11828
subst 11805 11797 11576 11827 11829
+ 1 11800
= 11801 11831
spec 53 11573 1790
refl 11798
law 11834
subst 11832 11796 11573 11833 11835
subst 11802 11803 11752 11830 11836
* 4974 309
+ 11799 11822
= 11838 11839
* 11684 8
* 11684 5
* 11684 1
+ 11842 11843
= 11841 11844
all 11845
spec 74 11573 1790
spec 11846 51 11847
spec 11840 117 11848
subst 11795 11798 11752 11837 11849
refl 11762
law 11851
subst 11794 11760 11752 11850 11852
subst 11766 11767 11753 11792 11853
* 11729 1
+ 11822 331
= 11855 11856
* 11685 1
+ 11843 59
= 11858 11859
all 11860
spec 80 11573 1790
spec 11861 17 11862
spec 11857 5872 11863
subst 11751 11762 11753 11854 11864
subst 11751 11753 11590 11759 11865
refl 11748
law 11867
subst 11750 11742 11590 11866 11868
+ 1 11745
= 11746 11870
= 11744 1
* 64 51
* 64 117
+ 11873 11874
* 4067 51
* 4067 132
+ 11876 11877
= 11878 1
+ 64 11874
+ 4067 11877
= 11881 11609
* 4067 1
* 5 70
= 11883 11884
spec 85 5 5809
spec 11885 117 11886
refl 11880
law 11888
subst 11882 11874 11572 11887 11889
+ 1 11877
= 11878 11891
spec 53 64 1790
refl 11875
law 11894
subst 11892 11873 64 11893 11895
subst 11879 11880 11733 11890 11896
* 4067 309
+ 11876 11883
= 11898 11899
* 4304 8
* 4304 5
* 4304 1
+ 11902 11903
= 11901 11904
all 11905
spec 74 64 1790
spec 11906 51 11907
spec 11900 117 11908
subst 11872 11875 11733 11897 11909
refl 11743
law 11911
subst 11871 11741 11733 11910 11912
subst 11747 11748 11734 11869 11913
* 11730 1
+ 11883 11855
= 11915 11916
* 11640 1
+ 11903 59
= 11918 11919
all 11920
spec 80 64 1790
spec 11921 11726 11922
spec 11917 5872 11923
subst 11732 11743 11734 11914 11924
subst 11732 11734 11592 11740 11925
* 11727 376
* 11730 638
= 11928 11915
= 638 1
spec 11359 51 11360
= 1 5940
= 5940 1
= 11144 198
add0 117
law 11935
refl 5907
law 11937
subst 11934 5653 117 11936 11938
addS 117 0
law 11940
subst 11933 5907 376 11939 11941
refl 5903
law 11943
subst 11932 5903 376 11942 11944
subst 11930 5903 5872 11931 11945
refl 11927
law 11947
subst 11929 376 5872 11946 11948
* 1 638
= 11585 11950
= 11584 1
+ 64 11573
+ 11953 17
+ 4067 4974
+ 11955 1
+ 4067 11623
= 11956 11957
spec 11719 11573 11720
spec 11958 17 11959
= 11584 5899
= 11583 1
* 1 11633
* 5 25
+ 4067 59
= 11964 11965
spec 73 5 11019
spec 11966 4304 11967
= 11583 59
= 11568 1
= 11568 42
spec 4999 17 5000
refl 522
law 11973
subst 11971 426 4304 11972 11974
subst 11970 11640 11633 11649 11975
refl 525
law 11977
subst 11969 522 11633 11976 11978
subst 11962 11963 11953 11968 11979
refl 526
law 11981
subst 11961 525 11953 11980 11982
subst 11952 11954 11727 11960 11983
refl 527
law 11985
subst 11951 526 11727 11984 11986
subst 11725 11927 11728 11949 11987
subst 11725 11728 11592 11926 11988
refl 528
law 11990
subst 11724 527 11592 11989 11991
subst 11588 11593 11582 11723 11992
subst 11587 528 11582 11993 11991
+ 11576 11633
+ 11573 11995
+ 11572 11996
+ 64 11997
+ 17 11998
+ 17 1959
+ 11597 12000
+ 4974 12001
+ 11594 12002
+ 4067 12003
+ 117 12004
= 12005 1
+ 17 11997
+ 64 12007
+ 117 12003
+ 4067 12009
= 12010 11609
= 12009 1
+ 17 11996
+ 11572 12013
+ 117 12002
+ 11594 12015
= 12016 11616
= 12015 1
+ 17 11995
+ 11573 12019
+ 117 12001
+ 4974 12021
= 12022 11623
= 12021 1
+ 11576 11634
+ 117 12000
+ 11597 12026
= 12027 11630
refl 12025
law 12029
subst 12028 11634 11578 11639 12030
+ 117 11630
+ 11597 118
= 12032 12033
spec 5936 11576 5937
spec 12034 11633 12035
subst 12024 12025 11579 12031 12036
refl 12020
law 12038
subst 12023 12019 11579 12037 12039
+ 117 11623
+ 4974 118
= 12041 12042
spec 5936 11573 5937
spec 12043 11995 12044
subst 12018 12020 11580 12040 12045
refl 12014
law 12047
subst 12017 12013 11580 12046 12048
+ 117 11616
+ 11594 118
= 12050 12051
spec 5936 11572 5937
spec 12052 11996 12053
subst 12012 12014 11581 12049 12054
refl 12008
law 12056
subst 12011 12007 11581 12055 12057
+ 117 11609
+ 4067 118
= 12059 12060
spec 5936 64 5937
spec 12061 11997 12062
subst 12006 12008 11582 12058 12063
= 11570 118
= 11569 1
+ 1 1048
+ 51 12067
* 12068 11633
+ 5 4980
+ 51 12070
* 12071 12000
= 12072 1
+ 11572 11752
+ 64 12074
+ 11633 12075
+ 11594 11754
+ 4067 12077
+ 12000 12078
= 12079 1
+ 11576 4304
+ 11573 12081
+ 11572 12082
+ 64 12083
+ 5 12084
+ 11597 1959
+ 4974 12086
+ 11594 12087
+ 4067 12088
+ 17 12089
= 12090 1
+ 5 12083
+ 64 12092
+ 17 12088
+ 4067 12094
= 12095 11609
= 12094 1
+ 5 12082
+ 11572 12098
+ 17 12087
+ 11594 12100
= 12101 11616
= 12100 1
+ 5 12081
+ 11573 12104
+ 17 12086
+ 4974 12106
= 12107 11623
+ 17 11630
+ 11597 25
= 12109 12110
spec 11213 11576 11214
spec 12111 4304 12112
refl 12105
law 12114
subst 12108 12104 11995 12113 12115
+ 17 11623
+ 4974 25
= 12117 12118
spec 11213 11573 11214
spec 12119 12081 12120
subst 12103 12105 11996 12116 12121
refl 12099
law 12123
subst 12102 12098 11996 12122 12124
+ 17 11616
+ 11594 25
= 12126 12127
spec 11213 11572 11214
spec 12128 12082 12129
subst 12097 12099 11997 12125 12130
refl 12093
law 12132
subst 12096 12092 11997 12131 12133
+ 17 11609
+ 4067 25
= 12135 12136
spec 11213 64 11214
spec 12137 12083 12138
subst 12091 12093 11998 12134 12139
+ 4304 12075
+ 5 12141
+ 1959 12078
+ 17 12143
= 12144 25
= 12143 1
+ 4304 12074
+ 64 12147
+ 1959 12077
+ 4067 12149
= 12150 11609
= 12149 1
+ 4304 11752
+ 11572 12153
+ 1959 11754
+ 11594 12155
= 12156 11616
= 12155 1
+ 4304 11576
+ 11573 12159
+ 1959 11597
+ 4974 12161
= 12162 11623
spec 11647 11576 11648
refl 12160
law 12165
subst 12163 12159 12081 12164 12166
+ 1959 11623
+ 4974 11645
= 12168 12169
+ 4977 8
+ 4977 1
+ 5 12172
= 12171 12173
all 12174
spec 34 4304 1790
spec 12175 11573 12176
spec 12170 11576 12177
subst 12158 12160 12082 12167 12178
refl 12154
law 12180
subst 12157 12153 12082 12179 12181
+ 1959 11616
+ 11594 11645
= 12183 12184
spec 12175 11572 12176
spec 12185 11752 12186
subst 12152 12154 12083 12182 12187
refl 12148
law 12189
subst 12151 12147 12083 12188 12190
+ 1959 11609
+ 4067 11645
= 12192 12193
spec 12175 64 12176
spec 12194 12074 12195
subst 12146 12148 12084 12191 12196
refl 12142
law 12198
subst 12145 12141 12084 12197 12199
+ 12000 1
+ 17 11645
= 12201 12202
spec 10873 4304 10874
spec 12203 12075 12204
subst 12080 12142 12085 12200 12205
subst 12080 12085 11998 12140 12206
* 51 11633
* 12067 11633
+ 12208 12209
* 51 12000
* 12070 12000
+ 12211 12212
= 12213 1
+ 11633 12209
+ 12000 12212
= 12216 12201
= 12212 1
+ 11572 11576
+ 11953 12219
+ 11594 11597
+ 11955 12221
= 12222 1
+ 11573 12219
+ 64 12224
+ 4974 12221
+ 4067 12226
= 12227 11609
+ 4974 11616
+ 11594 11623
= 12229 12230
+ 11684 1
+ 5 12232
= 11687 12233
all 12234
spec 34 11573 1790
spec 12235 11572 12236
spec 12231 11576 12237
refl 12225
law 12239
subst 12228 12224 12074 12238 12240
spec 11958 12219 11959
subst 12223 12225 12075 12241 12242
* 1048 11633
+ 11963 12244
* 5 12000
* 4980 12000
+ 12246 12247
= 12248 1
+ 11953 12244
+ 11955 12247
= 12251 11956
= 12247 1
* 1048 5
* 1048 4304
+ 12254 12255
* 4980 17
* 4980 1959
+ 12257 12258
= 12259 1
+ 11572 12255
+ 11594 12258
= 12262 11616
= 12258 1
* 117 4304
* 1 12265
* 132 1959
* 5 12267
= 12268 59
= 12267 1
* 426 117
* 4964 132
= 12272 2724
refl 12271
law 12274
subst 12273 426 4304 11972 12275
= 1 12272
* 4964 1
* 132 331
= 12278 12279
spec 5012 17 5013
spec 12280 117 12281
subst 12277 12271 12265 12282 12275
subst 12270 12271 11807 12276 12283
subst 12270 11807 11575 11818 12284
refl 12266
law 12286
subst 12269 12265 11575 12285 12287
spec 5808 4304 5810
subst 12264 12266 11576 12288 12289
refl 12261
law 12291
subst 12263 12255 11576 12290 12292
+ 1 12258
= 12259 12294
= 12257 1
* 1 153
* 5 151
= 12298 59
refl 12297
law 12300
subst 12299 153 4985 5001 12301
spec 5808 5 5810
subst 12296 12297 11572 12302 12303
refl 12256
law 12305
subst 12295 12254 11572 12304 12306
subst 12260 12261 12219 12293 12307
* 4980 25
+ 12257 5806
= 12309 12310
* 4982 8
* 4982 5
* 4982 1
+ 12313 12314
= 12312 12315
all 12316
spec 74 1048 1790
spec 12317 5 12318
spec 12311 4304 12319
subst 12253 12256 12219 12308 12320
refl 12250
law 12322
subst 12252 12244 12219 12321 12323
+ 1 12247
= 12248 12325
refl 12245
law 12327
subst 12326 11963 11953 11968 12328
subst 12249 12250 12220 12324 12329
* 12070 1
+ 59 5806
= 12331 12332
spec 79 1048 11044
spec 12333 11633 12334
subst 12218 12245 12220 12330 12335
subst 12218 12220 12075 12243 12336
refl 12215
law 12338
subst 12217 12209 12075 12337 12339
+ 1 12212
= 12213 12341
= 12211 1
* 51 4304
+ 238 12344
* 51 1959
+ 6606 12346
= 12347 1
+ 5 12344
+ 17 12346
= 12350 25
spec 56 4304 1790
refl 12349
law 12353
subst 12351 12344 4304 12352 12354
+ 1 12346
= 12347 12356
spec 56 5 1790
refl 12345
law 12359
subst 12357 238 5 12358 12360
subst 12348 12349 11633 12355 12361
* 51 25
+ 6606 55
= 12363 12364
* 51 8
+ 238 55
= 12366 12367
all 12368
spec 74 51 1790
spec 12369 5 12370
spec 12365 4304 12371
subst 12343 12345 11633 12362 12372
refl 12210
law 12374
subst 12342 12208 11633 12373 12375
subst 12214 12215 12076 12340 12376
* 12071 1
+ 55 12331
= 12378 12379
spec 11133 12067 11134
spec 12380 11633 12381
subst 12073 12210 12076 12377 12382
subst 12073 12076 11998 12207 12383
* 12068 522
* 12071 11568
= 12386 12378
refl 12385
law 12388
subst 12387 522 11633 11976 12389
* 1 11568
= 11569 12391
= 743 1
+ 12067 51
+ 12070 51
= 12395 1
+ 51 1048
+ 1 12397
+ 5 309
+ 51 8
= 12399 12400
spec 34 1 1790
spec 33 51 12402
spec 12401 1048 12403
+ 1048 51
+ 1 12405
+ 4980 51
+ 5 12407
= 12408 8
+ 4980 1
+ 1 4980
= 12410 12411
spec 15 1048 1790
spec 12412 51 12413
refl 12406
law 12415
subst 12409 12405 12397 12414 12416
+ 12070 1
+ 5 12410
= 12418 12419
spec 22 1048 10915
spec 12420 51 12421
subst 12396 12406 12398 12417 12422
subst 12396 12398 12068 12404 12423
s 12067
= 1 12395
+ 12067 0
s 12427
+ 12070 0
s 12429
= 12430 198
add0 12067
law 12432
refl 12428
law 12434
subst 12431 12427 12067 12433 12435
addS 12067 0
law 12437
subst 12396 12428 12425 12436 12438
refl 12394
law 12440
subst 12426 12394 12425 12439 12441
= 743 198
= 645 1
* 5872 1
* 5928 5
= 12446 1
+ 55 331
+ 238 2603
= 12449 1
+ 1 331
+ 5 2603
= 12452 8
refl 12451
law 12454
subst 12453 331 1048 5813 12455
+ 1 2603
= 12449 12457
refl 12448
law 12459
subst 12458 55 1 1958 12460
subst 12450 12451 12067 12456 12461
* 5928 1
+ 55 1418
= 12463 12464
spec 11133 117 11134
spec 12465 1 12466
subst 12447 12448 12067 12462 12467
= 645 64
refl 381
law 12470
subst 12469 376 5872 11946 12471
subst 12444 12445 12067 12468 12472
refl 521
law 12474
subst 12443 381 12067 12473 12475
subst 12393 12425 12394 12442 12476
subst 12393 12394 12068 12424 12477
refl 523
law 12479
subst 12392 521 12068 12478 12480
subst 12066 12385 12069 12390 12481
subst 12066 12069 11998 12384 12482
refl 524
law 12484
subst 12065 523 11998 12483 12485
subst 11571 11999 11582 12064 12486
subst 11571 11582 528 11994 12487
gen 12488
gen 12489
gen 12490
gen 12491
mp 533 11567 12492
intro 12493
imp 500 10336
all 12495
imp 12496 89
all 12497
imp 12498 89
imp 209 12499
all 12500
spec 12500 1 1790
spec 97 1 1790
mp 97 12502 12503
intro 12504
imp 380 10336
all 12506
imp 12507 89
all 12508
imp 12509 89
imp 456 12510
imp 12500 12511
all 12512
= 7 0
imp 12514 89
all 12515
imp 12516 89
imp 12517 511
all 12518
imp 12519 89
all 12520
imp 12521 89
imp 102 12522
ind 12500
* 6 117
s 12525
* 12526 1
* 258 0
s 12528
= 12527 12529
imp 12530 89
all 12531
imp 12532 89
imp 12517 12533
all 12534
spec 12520 0 1790
spec 186 1 1790
imp 102 191
imp 256 12538
= 742 17
imp 12540 89
all 12541
imp 12542 89
imp 113 6717
imp 12543 12544
all 12545
spec 130 198 1790
spec 12546 0 12547
spec 12539 1 12548
mp 12517 12549 1790
mp 102 12550 2615
mp 185 12537 12551
intro 12552
dne 12553
intro 12554
gen 12555
mp 12535 12536 12556
intro 12557
intro 12558
mp 12523 12524 12559
spec 9530 5 9531
mp 107 12561 9533
mp 456 12562 1790
mp 209 1790 12563
= 7 638
imp 12565 89
all 12566
imp 12567 89
* 9011 17
s 12569
= 10346 12570
imp 12571 89
all 12572
imp 12573 89
imp 12568 12574
all 12575
imp 12576 89
all 12577
imp 12578 89
* 461 5
= 12580 10542
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
all 12585
= 118 117
imp 12587 89
all 12588
imp 12589 89
* 591 5
= 12591 10553
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
imp 10327 12598
imp 10481 12599
imp 9009 12600
imp 9006 12601
imp 8568 3292
imp 322 12603
all 12604
* 762 5
s 10578
= 12606 12607
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 456 12614
imp 9136 12615
imp 12605 12616
imp 9055 12617
all 12618
= 309 596
imp 12620 89
all 12621
imp 12622 89
imp 441 3348
imp 322 12624
all 12625
* 795 5
* 8277 1
s 12628
= 12627 12629
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 456 12636
imp 452 12637
imp 12626 12638
imp 12623 12639
all 12640
all 12641
spec 477 117 1790
spec 12642 17 12643
spec 12619 17 12644
spec 12602 5 12645
mp 437 12646 1790
mp 448 12647 1790
spec 97 17 1790
mp 12590 12648 12649
mp 817 12650 1790
= 7 640
imp 12652 89
all 12653
imp 12654 89
* 10683 17
s 12656
= 10715 12657
imp 12658 89
all 12659
imp 12660 89
imp 12655 12661
all 12662
imp 12663 89
all 12664
imp 12665 89
= 7 866
imp 12667 89
all 12668
imp 12669 89
* 9280 1
* 9311 17
s 12672
= 12671 12673
imp 12674 89
all 12675
imp 12676 89
imp 12670 12677
all 12678
imp 12679 89
all 12680
imp 12681 89
* 132 12657
+ 12683 17
* 10683 12684
s 12685
= 10715 12686
imp 12687 89
all 12688
imp 12689 89
imp 12655 12690
all 12691
* 17 10542
+ 12693 1
spec 12680 12694 1790
* 795 1
= 12696 5
imp 12697 89
all 12698
imp 12699 89
s 10792
* 10395 12701
* 117 12701
+ 12703 5
* 9011 12704
s 12705
= 1 12686
* 10683 1
s 12708
* 132 12709
+ 12710 1
* 10683 12711
s 12712
* 10685 12709
= 12713 12714
* 9311 1
s 12716
* 5 12717
+ 12718 1
* 9311 12719
s 12720
* 9311 5
s 12722
* 12723 12717
= 12721 12724
all 12725
spec 488 9011 1790
spec 12726 117 12727
spec 12715 5 12728
refl 12706
law 12730
subst 12707 12706 12702 12729 12731
imp 2135 89
* 10685 12657
= 10715 12734
imp 12735 89
all 12736
imp 12737 89
* 9311 272
s 12739
= 12696 12740
imp 12741 89
all 12742
imp 12743 89
* 12740 5
= 12696 12745
imp 12746 89
all 12747
imp 12748 89
imp 12744 12749
= 10635 17
imp 12751 89
all 12752
imp 12753 89
= 10635 69
imp 12755 89
all 12756
imp 12757 89
imp 12754 12758
all 12759
* 198 589
s 12761
spec 342 12762 1790
spec 12760 10395 12763
spec 12750 12701 12764
= 7 272
imp 12766 89
all 12767
imp 12768 89
= 12671 12740
imp 12770 89
all 12771
imp 12772 89
imp 10712 12773
spec 12774 1 1790
spec 214 132 10279
spec 345 1 1790
spec 344 132 12777
mp 12655 12778 1790
mp 3269 12776 12779
mp 12733 12780 1790
mp 12769 12775 12781
mp 10719 12765 12782
mp 12738 1790 12783
intro 12784
* 9311 117
s 12786
* 12740 12787
= 12671 12788
imp 12789 89
all 12790
imp 12791 89
subst 2433 1 132 1790 2435
* 866 767
s 12794
* 12795 1
= 12796 5
imp 12797 89
all 12798
imp 12799 89
* 12701 10395
= 1 12734
* 10685 1
* 1 10685
= 12803 12804
spec 66 10395 1790
spec 12805 12701 12806
refl 12702
law 12808
subst 12802 12702 12801 12807 12809
* 8247 1
= 12811 12657
imp 12812 89
all 12813
imp 12814 89
= 12796 12787
imp 12816 89
all 12817
imp 12818 89
* 12787 5
= 12796 12820
imp 12821 89
all 12822
imp 12823 89
imp 12819 12824
* 1286 800
s 12826
* 12827 1
= 12828 17
imp 12829 89
all 12830
imp 12831 89
= 12828 69
imp 12833 89
all 12834
imp 12835 89
imp 12832 12836
all 12837
spec 342 8218 1790
spec 12838 12701 12839
spec 12825 10395 12840
* 8218 17
= 12842 12701
spec 12813 17 1790
mp 12843 12844 1790
intro 12845
mp 12815 12841 12846
subst 12800 12801 12702 12810 12847
subst 12792 132 1 12793 12848
mp 12738 1790 12849
intro 12850
mp 12733 12785 12851
intro 12852
dne 12853
subst 12700 12702 12706 12732 12854
intro 12855
gen 12856
mp 12692 12695 12857
intro 12858
mp 12682 1790 12859
intro 12860
gen 12861
mp 12583 1790 12862
intro 12863
dne 12864
mp 12666 1790 12865
intro 12866
gen 12867
mp 12586 12651 12868
intro 12869
dne 12870
mp 12579 1790 12871
intro 12872
gen 12873
mp 12498 12564 12874
intro 12875
dne 12876
intro 12877
intro 12878
gen 12879
mp 12513 12560 12880
mp 12501 12505 12881
intro 12882
intro 12883
gen 12884
gen 12885
mp 520 12494 12886
intro 12887
s 153
* 17 12889
+ 12890 5
* 117 12891
s 12892
= 12893 1
* 17 17
* 5 12895
* 1 12896
+ 1369 4067
+ 12897 12898
+ 51 12899
s 426
* 12901 12889
= 1 12902
= 12902 1
+ 51 4067
+ 51 1369
* 12905 12906
+ 51 4304
+ 51 4985
* 12908 12909
= 12910 1
+ 12897 4067
+ 12906 12912
* 5 11575
+ 12914 4304
+ 12909 12915
= 12916 1
+ 1369 12912
+ 51 12918
+ 4985 12915
+ 51 12920
= 12921 309
+ 12914 1
+ 4985 12923
+ 4985 1
+ 12914 12925
= 12924 12926
+ 4966 8
+ 4966 1
+ 5 12929
= 12928 12930
all 12931
spec 34 1369 1790
spec 12932 12897 12933
spec 12927 4067 12934
refl 12919
law 12936
subst 12922 12918 12899 12935 12937
+ 12909 1
+ 51 12925
= 12939 12940
+ 11129 1
= 12942 12400
all 12943
spec 23 51 1790
spec 12944 1369 12945
spec 12941 12912 12946
subst 12917 12919 12900 12938 12947
* 51 12906
* 4067 12906
+ 12949 12950
* 51 12909
* 4304 12909
+ 12952 12953
= 12954 1
+ 12906 12950
+ 12909 12953
= 12957 12939
= 12953 1
+ 4067 12897
+ 4304 1
+ 1 4304
= 12961 12962
spec 15 4067 1790
spec 12963 12897 12964
* 4067 1369
+ 11876 12966
* 4304 51
* 4304 4985
+ 12968 12969
= 12970 1
+ 4067 12966
+ 4304 12969
= 12973 12961
= 12969 1
* 1 12895
* 5 12976
* 5 11574
* 17 12978
= 12979 1
* 64 12895
spec 11885 12895 11886
* 59 12895
* 69 11574
* 1 11574
= 12984 12985
= 70 1369
spec 66 5 1790
spec 12987 1 12988
refl 12983
law 12990
subst 12986 59 64 12989 12991
= 1 12984
spec 4993 1 4994
spec 84 12895 12994
subst 12993 12983 12977 12995 12991
subst 12980 12983 12981 12992 12996
subst 12980 12981 12897 12982 12997
* 17 1369
* 5 12999
* 117 4985
* 17 13001
= 13002 70
= 13001 1
* 1369 17
* 4985 1
* 5 331
= 13006 13007
spec 85 17 5809
spec 13008 17 13009
* 70 17
* 153 117
= 13012 1048
= 331 1048
spec 66 17 1790
spec 13014 1 13015
refl 13011
law 13017
subst 13013 70 1369 13016 13018
= 1 13012
spec 11815 1 11816
spec 4992 17 13021
subst 13020 13011 12999 13022 13018
subst 13004 13011 13005 13019 13023
subst 13004 13005 12976 13010 13024
refl 13000
law 13026
subst 13003 12999 12976 13025 13027
* 17 331
= 11903 13029
spec 4993 17 4994
spec 13030 1369 13031
subst 12975 13000 12977 13028 13032
subst 12975 12977 12897 12998 13033
refl 12972
law 13035
subst 12974 12966 12897 13034 13036
+ 1 12969
= 12970 13038
spec 53 4067 1790
refl 12967
law 13041
subst 13039 11876 4067 13040 13042
subst 12971 12972 12960 13037 13043
* 4304 309
+ 12968 11903
= 13045 13046
* 1959 8
+ 4976 11812
= 13048 13049
all 13050
spec 74 4067 1790
spec 13051 51 13052
spec 13047 1369 13053
subst 12959 12967 12960 13044 13054
subst 12959 12960 12912 12965 13055
refl 12956
law 13057
subst 12958 12950 12912 13056 13058
+ 1 12953
= 12954 13060
= 12952 1
* 51 51
* 51 1369
+ 13063 13064
* 51 4985
+ 13063 13066
= 13067 1
+ 51 13064
+ 51 13066
= 13070 309
spec 56 1369 1790
refl 13069
law 13073
subst 13071 13064 1369 13072 13074
+ 1 13066
= 13067 13076
spec 56 51 1790
refl 13065
law 13079
subst 13077 13063 51 13078 13080
subst 13068 13069 12906 13075 13081
* 51 309
+ 13063 55
= 13083 13084
spec 12369 51 12370
spec 13085 1369 13086
subst 13062 13065 12906 13082 13087
refl 12951
law 13089
subst 13061 12949 12906 13088 13090
subst 12955 12956 12913 13059 13091
* 12908 1
+ 55 11903
= 13093 13094
spec 11133 4067 11134
spec 13095 12906 13096
subst 12911 12951 12913 13092 13097
subst 12911 12913 12900 12948 13098
* 12905 479
* 12908 12889
= 13101 13093
= 12889 1
+ 1369 51
+ 1 4985
= 12925 13105
spec 15 1369 1790
spec 13106 51 13107
s 1369
+ 4985 51
= 1 13110
= 13110 1
+ 1369 0
s 13113
+ 4985 0
s 13115
= 13116 198
add0 1369
law 13118
refl 13114
law 13120
subst 13117 13113 1369 13119 13121
addS 1369 0
law 13123
subst 13112 13114 13109 13122 13124
refl 13104
law 13126
subst 13111 13104 13109 13125 13127
= 12889 198
refl 479
law 13130
subst 13129 70 1369 13016 13131
subst 13103 13109 13104 13128 13132
subst 13103 13104 12906 13108 13133
refl 13100
law 13135
subst 13102 479 12906 13134 13136
* 1 12889
= 12902 13138
= 12901 1
+ 4067 51
spec 12963 51 12964
s 4067
+ 4304 51
= 1 13144
= 13144 1
+ 4067 0
s 13147
+ 4304 0
s 13149
= 13150 198
add0 4067
law 13152
refl 13148
law 13154
subst 13151 13147 4067 13153 13155
addS 4067 0
law 13157
subst 13146 13148 13143 13156 13158
refl 13141
law 13160
subst 13145 13141 13143 13159 13161
= 12901 198
spec 13014 5 13015
refl 484
law 13165
subst 13163 69 4067 13164 13166
subst 13140 13143 13141 13162 13167
subst 13140 13141 12905 13142 13168
refl 485
law 13170
subst 13139 484 12905 13169 13171
subst 12904 13100 12907 13137 13172
subst 12904 12907 12900 13099 13173
subst 12903 485 12900 13174 13171
+ 12899 51
+ 4985 4304
+ 12914 13177
+ 13178 51
= 13179 1
+ 51 12898
+ 12897 13181
+ 12914 309
+ 51 12923
= 13183 13184
* 17 11596
+ 13186 8
+ 13186 1
+ 5 13188
= 13187 13189
all 13190
spec 34 12897 1790
spec 13191 51 13192
spec 13185 12898 13193
+ 12898 51
+ 12897 13195
+ 13177 51
+ 12914 13197
= 13198 12923
= 13197 1
+ 1369 12905
+ 4985 309
= 13202 12940
spec 12932 51 12933
spec 13203 4067 13204
+ 1369 13141
+ 4985 13144
= 13207 12925
refl 13206
law 13209
subst 13208 13141 12905 13142 13210
+ 13177 1
+ 4985 12961
= 13212 13213
+ 4966 5
+ 13215 1
= 13216 12928
all 13217
spec 23 1369 1790
spec 13218 4067 13219
spec 13214 51 13220
subst 13200 13206 13201 13211 13221
subst 13200 13201 13181 13205 13222
refl 13196
law 13224
subst 13199 13195 13181 13223 13225
+ 13178 1
+ 12914 13212
= 13227 13228
+ 13186 5
+ 13230 1
= 13231 13187
all 13232
spec 23 12897 1790
spec 13233 12898 13234
spec 13229 51 13235
subst 13180 13196 13182 13226 13236
subst 13180 13182 12900 13194 13237
s 12899
= 1 13179
+ 12899 0
s 13241
+ 13178 0
s 13243
= 13244 198
add0 12899
law 13246
refl 13242
law 13248
subst 13245 13241 12899 13247 13249
addS 12899 0
law 13251
subst 13180 13242 13239 13250 13252
refl 13176
law 13254
subst 13240 13176 13239 13253 13255
= 12893 198
= 12892 1
* 1 4067
+ 13259 5
+ 1 13260
* 17 13261
* 5 4304
+ 13263 17
+ 5 13264
* 117 13265
= 13266 1
* 17 13260
+ 70 13268
* 117 13264
+ 153 13270
= 13271 1
+ 1369 13268
+ 4985 13270
= 13274 12925
= 13270 1
* 17 13259
+ 13277 69
* 117 13263
+ 13279 426
= 13280 1
+ 12897 69
+ 12914 426
= 13283 12923
refl 13282
law 13285
subst 13284 69 4067 13164 13286
+ 1 426
= 13280 13288
= 13279 1
* 17 4067
* 1 13291
* 5 12265
= 13293 59
= 12265 1
* 4067 17
spec 13030 17 13031
* 69 17
= 12271 1048
refl 13298
law 13300
subst 13299 69 4067 13164 13301
= 1 12271
* 117 70
= 1225 13304
spec 11815 5 11816
spec 13305 17 13306
subst 13303 13298 13291 13307 13301
subst 13295 13298 13296 13302 13308
subst 13295 13296 12896 13297 13309
refl 13292
law 13311
subst 13294 13291 12896 13310 13312
* 1369 4067
spec 13008 4067 13009
* 70 4067
* 153 4304
= 13317 11573
refl 13316
law 13319
subst 13318 70 1369 13016 13320
= 1 13317
spec 4992 4067 13021
subst 13322 13316 13277 13323 13320
subst 13290 13316 13314 13321 13324
subst 13290 13314 13292 13315 13325
subst 13290 13292 12897 13313 13326
refl 13278
law 13328
subst 13289 13277 12897 13327 13329
subst 13281 13282 12912 13287 13330
+ 13263 1
* 117 13332
+ 13279 331
= 13333 13334
spec 11785 13259 11786
spec 13335 5 13336
subst 13276 13278 12912 13331 13337
refl 13273
law 13339
subst 13275 13268 12912 13338 13340
+ 1 13270
= 13271 13342
refl 13269
law 13344
subst 13343 70 1369 13016 13345
subst 13272 13273 12918 13341 13346
spec 11785 1 11786
spec 10982 13260 13348
subst 13267 13269 12918 13347 13349
subst 13267 12918 12899 12935 13350
= 12892 331
= 12891 1
+ 13260 1
+ 13264 5
= 13355 1
+ 13259 13
+ 13263 8
+ 5 13332
= 13358 13359
* 17 1959
+ 13361 8
+ 13361 1
+ 5 13363
= 13362 13364
all 13365
spec 34 13259 1790
spec 13366 1 13367
spec 13360 5 13368
+ 13259 8
+ 13263 18
= 13371 13332
refl 13370
law 13373
subst 13372 8 13 11171 13374
+ 13264 1
+ 13263 25
= 13376 13377
+ 13361 5
+ 13379 1
= 13380 13362
all 13381
spec 23 13259 1790
spec 13382 5 13383
spec 13378 1 13384
subst 13356 13370 13357 13375 13385
subst 13356 13357 13261 13369 13386
= 12891 13
= 12890 1
* 5 12906
* 17 12909
= 13391 1
+ 5 13259
spec 10305 13259 10306
* 5 1369
+ 10966 13395
* 17 4985
+ 10969 13397
= 13398 1
+ 5 13395
+ 17 13397
= 13401 25
= 13397 1
* 64 17
spec 11885 17 11886
* 59 17
* 69 117
= 13407 1048
refl 13406
law 13409
subst 13408 59 64 12989 13410
= 1 13407
spec 84 17 12994
subst 13412 13406 13395 13413 13410
subst 13403 13406 13404 13411 13414
subst 13403 13404 13259 13405 13415
refl 13400
law 13417
subst 13402 13395 13259 13416 13418
+ 1 13397
= 13398 13420
refl 13396
law 13422
subst 13421 10966 5 5620 13423
subst 13399 13400 13393 13419 13424
spec 10998 1369 10999
subst 13392 13396 13393 13425 13426
subst 13392 13393 13260 13394 13427
= 12890 70
refl 480
law 13430
subst 13429 479 12906 13134 13431
subst 13389 13390 13260 13428 13432
refl 481
law 13434
subst 13388 480 13260 13433 13435
subst 13353 13354 13261 13387 13436
refl 482
law 13438
subst 13352 481 13261 13437 13439
subst 13258 13262 12899 13351 13440
refl 483
law 13442
subst 13257 482 12899 13441 13443
subst 12894 13239 13176 13256 13444
subst 12894 13176 12900 13238 13445
subst 12894 12900 485 13175 13446
gen 13447
gen 13448
gen 13449
mp 489 12888 13450
intro 13451
* 7594 5
* 8218 1
s 13454
= 13453 13455
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
= 58 272
imp 13463 89
all 13464
spec 9008 198 1790
spec 313 1 1790
mp 313 13466 13467
= 118 132
imp 13469 89
all 13470
imp 13471 89
imp 712 191
imp 8859 13473
spec 12546 17 12547
spec 13474 117 13475
+ 198 5
= 13477 17
spec 498 5 1790
+ 6 17
= 13480 1
+ 51 13
+ 173 5
= 1 13483
= 13483 1
+ 5870 5
= 13486 1
+ 51 18
= 13488 309
refl 12400
law 13490
subst 13489 8 13 11171 13491
+ 5870 1
+ 51 25
= 13493 13494
spec 12944 5 12945
spec 13495 1 13496
subst 13487 12400 13482 13492 13497
= 13483 13
= 173 1
+ 5 51
spec 10305 51 10306
= 1 5898
= 5898 1
+ 5 0
s 13505
= 5906 198
add0 5
law 13508
refl 13506
law 13510
subst 13507 13505 5 13509 13511
addS 5 0
law 13513
subst 13504 13506 6 13512 13514
refl 13501
law 13516
subst 13503 13501 6 13515 13517
subst 13500 13501 11129 13502 13518
refl 7
law 13520
subst 13499 6 11129 13519 13521
subst 13485 12942 13482 13498 13522
subst 13484 7 13482 13523 13521
+ 309 5
spec 12944 1 12945
spec 12943 5 13526
= 13480 42
= 6 1
+ 1 51
spec 15 1 1790
spec 14 51 13531
= 1 13501
= 13501 1
+ 1 0
s 13535
= 13506 198
add0 1
law 13538
refl 13536
law 13540
subst 13537 13535 1 13539 13541
addS 1 0
law 13543
subst 13534 13536 198 13542 13544
refl 13530
law 13546
subst 13533 13530 198 13545 13547
subst 13529 13530 309 13532 13548
refl 13477
law 13550
subst 13528 198 309 13549 13551
subst 13481 13525 13482 13527 13552
subst 13481 13482 7 13524 13553
subst 13481 7 17 1790 13554
mp 13478 13479 13555
intro 13556
mp 500 13476 13557
mp 13472 13558 1790
mp 10327 13468 13559
* 9158 5
s 12811
= 13561 13562
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
* 7594 1
* 7593 7593
* 7593 13571
s 13572
= 13570 13573
imp 13574 89
all 13575
= 309 7593
imp 13577 89
all 13578
imp 13579 89
spec 424 457 1790
= 309 645
imp 13582 89
all 13583
imp 13584 89
imp 322 13585
imp 10489 13586
spec 329 173 1790
spec 13587 272 13588
mp 10485 13589 10520
mp 9055 13590 1790
mp 13580 13581 13591
* 640 767
s 13593
* 13594 5
s 12796
= 13595 13596
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
* 638 17
* 638 9157
* 13604 13605
+ 13606 5
* 9158 13607
= 13608 13562
imp 13609 89
all 13610
imp 13611 89
* 376 7593
* 5202 13613
+ 13614 1
spec 13601 13615 1790
* 7594 13615
* 8218 13614
s 13618
= 13617 13619
spec 13610 13614 1790
= 13608 1
* 7594 13614
+ 13623 13570
* 9158 13606
+ 13625 13561
= 13626 1
+ 13623 13573
* 9157 9157
* 9157 13629
s 13630
+ 13625 13631
= 13632 1
* 590 13614
s 13634
+ 13623 13635
* 8156 13606
s 13637
+ 13625 13638
= 13639 1
+ 7594 590
* 13641 13614
s 13642
+ 9158 8156
* 13644 13606
s 13645
* 1 13606
s 13647
= 13646 13648
= 1 8247
= 8247 1
+ 376 173
* 13652 589
s 13653
+ 638 376
* 13655 596
s 13656
= 13657 1
+ 7593 590
s 13659
= 1 13644
+ 9158 1
+ 9157 1
s 13663
= 13662 13664
spec 11 7593 1790
spec 13665 590 13666
refl 13641
law 13668
subst 13661 13641 13660 13667 13669
= 13657 198
* 13655 1
+ 648 381
= 13672 13673
+ 640 5
* 13675 1
+ 9759 59
= 13676 13677
all 13678
spec 80 376 1790
spec 13679 173 13680
spec 13674 589 13681
refl 13654
law 13683
subst 13671 13653 13659 13682 13684
subst 13658 13660 13641 13670 13685
s 5702
= 8247 13687
+ 376 17
s 13689
= 1 13655
addS 376 17
law 13692
refl 13652
law 13694
subst 13691 13652 13690 13693 13695
= 640 198
+ 638 117
= 1 13698
refl 13689
law 13700
subst 13699 13689 132 1790 13701
refl 638
law 13703
subst 13697 132 13689 13702 13704
subst 11140 13690 13652 13696 13705
refl 8218
law 13707
subst 13688 638 13652 13706 13708
subst 13651 13654 13641 13686 13709
subst 13650 8218 13641 13710 13708
refl 13643
law 13712
subst 13649 13641 8218 13711 13713
+ 13623 13634
s 13715
+ 13625 13637
s 13717
= 13718 198
= 1 13645
* 13644 1
* 9158 1
* 8156 1
+ 13722 13723
= 13721 13724
+ 13594 5
* 13726 1
* 13594 1
+ 13728 59
= 13727 13729
all 13730
spec 80 7594 1790
spec 13731 590 13732
spec 13725 13614 13733
refl 13642
law 13735
subst 13720 13642 13715 13734 13736
refl 13716
law 13738
subst 13719 13715 13642 13737 13739
addS 13623 13634
law 13741
subst 13640 13716 13643 13740 13742
subst 13640 13643 13619 13714 13743
+ 13625 198
= 13632 13745
= 1 13637
= 13637 1
* 173 5202
* 589 13613
* 13749 13750
* 596 13605
* 1 13752
= 13753 13630
* 376 13604
= 1 13755
= 13755 1
* 173 5
* 376 13758
* 376 17
* 638 13760
= 13761 648
refl 13759
law 13763
subst 13762 13758 589 1790 13764
+ 13263 4985
+ 4067 13766
+ 5 13767
= 1 13761
= 13761 1
+ 5 4067
* 5872 13771
* 5928 11577
= 13773 1
+ 13771 13766
+ 11577 1
+ 17 12961
= 13776 13777
spec 10873 4067 10874
spec 13778 13766 13779
* 51 13771
* 117 13771
+ 13781 13782
* 51 11577
* 132 11577
+ 13784 13785
= 13786 1
+ 13771 13782
+ 11577 13785
= 13789 13776
= 13785 1
+ 4985 13263
+ 1 4966
= 12929 13793
spec 15 4985 1790
spec 13794 13263 13795
* 117 4067
+ 153 13797
* 132 4304
+ 151 13799
= 13800 1
+ 4985 13797
+ 4966 13799
= 13803 12929
= 13799 1
* 5 426
* 17 4964
= 13807 70
refl 13806
law 13809
subst 13808 426 4304 11972 13810
* 4985 17
spec 4989 17 4995
* 153 17
* 151 117
= 13815 1048
refl 13814
law 13817
subst 13816 153 4985 5001 13818
= 1 13815
spec 5007 17 5014
subst 13820 13814 13797 13821 13818
subst 13805 13814 13812 13819 13822
subst 13805 13812 13806 13813 13823
subst 13805 13806 13263 13811 13824
refl 13802
law 13826
subst 13804 13797 13263 13825 13827
+ 1 13799
= 13800 13829
refl 13798
law 13831
subst 13830 153 4985 5001 13832
subst 13801 13802 13792 13828 13833
* 132 25
+ 151 1418
= 13835 13836
* 272 8
+ 5008 1273
= 13838 13839
all 13840
spec 74 117 1790
spec 13841 5 13842
spec 13837 4067 13843
subst 13791 13798 13792 13834 13844
subst 13791 13792 13766 13796 13845
refl 13788
law 13847
subst 13790 13782 13766 13846 13848
+ 1 13785
= 13786 13850
= 13784 1
* 51 4067
+ 238 13853
+ 6606 12344
= 13855 1
+ 5 13853
+ 17 12344
= 13858 25
spec 56 4067 1790
refl 13857
law 13861
subst 13859 13853 4067 13860 13862
+ 1 12344
= 13855 13864
refl 13854
law 13866
subst 13865 238 5 12358 13867
subst 13856 13857 13771 13863 13868
spec 12365 4067 12371
subst 13852 13854 13771 13869 13870
refl 13783
law 13872
subst 13851 13781 13771 13871 13873
subst 13787 13788 13775 13849 13874
spec 12465 13771 12466
subst 13774 13783 13775 13875 13876
subst 13774 13775 13768 13780 13877
* 5872 13758
* 5928 13760
= 13880 12463
= 13760 1
* 5870 5
* 5872 17
= 13884 1
+ 238 69
+ 6606 426
= 13887 1
+ 5 69
+ 17 426
= 13890 25
refl 13889
law 13892
subst 13891 69 4067 13164 13893
= 13887 13288
refl 13886
law 13896
subst 13895 238 5 12358 13897
subst 13888 13889 13771 13894 13898
= 12445 12448
spec 11133 17 11134
spec 13900 5 13901
subst 13885 13886 13771 13899 13902
= 13760 1369
refl 13758
law 13905
subst 13904 173 5870 5918 13906
subst 13882 13883 13771 13903 13907
refl 13879
law 13909
subst 13881 13758 13771 13908 13910
* 1 13760
= 13761 13912
subst 13913 376 5872 11946 13764
subst 13770 13879 13772 13911 13914
subst 13770 13772 13768 13878 13915
subst 13769 13759 13768 13916 13764
+ 5 4985
* 5870 13918
+ 17 4966
* 5872 13920
= 13921 1
+ 4067 13263
+ 13918 13923
+ 4304 13361
+ 13920 13925
= 13926 1
+ 4985 13923
+ 5 13928
+ 4966 13925
+ 17 13930
= 13931 25
= 13930 1
+ 4067 13792
+ 4966 13361
+ 4304 13935
= 13936 12961
refl 13934
law 13938
subst 13937 13792 13766 13796 13939
+ 4966 12961
+ 4304 12929
= 13941 13942
+ 874 8
+ 874 1
+ 5 13945
= 13944 13946
all 13947
spec 34 4985 1790
spec 13948 4067 13949
spec 13943 13263 13950
subst 13933 13934 13767 13940 13951
refl 13929
law 13953
subst 13932 13928 13767 13952 13954
+ 13920 1
+ 17 12929
= 13956 13957
spec 10873 4985 10874
spec 13958 13923 13959
subst 13927 13929 13768 13955 13960
* 51 13918
* 17 13918
+ 13962 13963
* 51 13920
* 117 13920
+ 13965 13966
= 13967 1
+ 13918 13963
+ 13920 13966
= 13970 13956
= 13966 1
+ 69 13397
* 117 4966
+ 426 13974
= 13975 1
+ 4067 13397
+ 4304 13974
= 13978 12961
= 13974 1
* 4067 117
spec 13030 117 13031
* 426 132
= 13983 2724
refl 13407
law 13985
subst 13984 69 4067 13164 13986
= 1 13983
spec 13305 117 13306
subst 13988 13407 13397 13989 13986
subst 13980 13407 13981 13987 13990
subst 13980 13981 13263 13982 13991
refl 13977
law 13993
subst 13979 13397 13263 13992 13994
+ 1 13974
= 13975 13996
refl 13973
law 13998
subst 13997 69 4067 13164 13999
subst 13976 13977 13923 13995 14000
* 117 25
+ 426 331
= 14002 14003
spec 11785 5 11786
spec 14004 4985 14005
subst 13972 13973 13923 14001 14006
refl 13969
law 14008
subst 13971 13963 13923 14007 14009
+ 1 13966
= 13967 14011
= 13965 1
+ 238 13066
* 51 4966
+ 6606 14015
= 14016 1
+ 5 13066
+ 17 14015
= 14019 25
spec 56 4985 1790
refl 14018
law 14022
subst 14020 13066 4985 14021 14023
+ 1 14015
= 14016 14025
refl 14014
law 14027
subst 14026 238 5 12358 14028
subst 14017 14018 13918 14024 14029
spec 12365 4985 12371
subst 14013 14014 13918 14030 14031
refl 13964
law 14033
subst 14012 13962 13918 14032 14034
subst 13968 13969 13924 14010 14035
spec 13900 13918 13901
subst 13922 13964 13924 14036 14037
subst 13922 13924 13768 13961 14038
* 5870 5202
* 5872 13604
= 14041 12445
= 13604 1
* 5872 5
* 5928 17
= 14045 1
+ 238 153
+ 6606 151
= 14048 1
+ 5 153
+ 17 151
= 14051 25
refl 14050
law 14053
subst 14052 153 4985 5001 14054
+ 1 151
= 14048 14056
refl 14047
law 14058
subst 14057 238 5 12358 14059
subst 14049 14050 13918 14055 14060
spec 12465 5 12466
subst 14046 14047 13918 14061 14062
= 13604 1369
refl 5202
law 14065
subst 14064 376 5872 11946 14066
subst 14043 14044 13918 14063 14067
refl 14040
law 14069
subst 14042 5202 13918 14068 14070
* 1 13604
= 13755 14072
refl 13749
law 14074
subst 14073 173 5870 5918 14075
subst 13757 14040 13919 14071 14076
subst 13757 13919 13768 14039 14077
subst 13757 13768 13759 13917 14078
subst 13757 13759 7593 13765 14079
subst 13756 13749 7593 14080 14075
* 9157 1
= 14082 13630
= 1 13752
= 13752 1
* 589 376
* 14086 7593
* 596 638
* 14088 9157
* 1 9157
= 14089 14090
= 2115 5702
spec 66 589 1790
spec 14092 376 14093
refl 14087
law 14095
subst 14091 14086 7593 14094 14096
= 1 14089
* 14088 1
* 596 648
= 14099 14100
* 767 5
* 14102 1
* 767 59
= 14103 14104
all 14105
spec 86 589 1790
spec 14106 376 14107
spec 14101 7593 14108
subst 14098 14087 13750 14109 14096
subst 14085 14087 13571 14097 14110
refl 13750
law 14112
subst 14084 13750 13571 14111 14113
refl 13572
law 14115
subst 14083 13571 13750 14114 14116
subst 13754 7593 13749 14081 14117
* 13604 1
* 8156 14119
* 13755 2115
= 14120 14121
* 8202 59
* 645 2190
= 14123 14124
all 14125
* 6520 59
* 1021 70
= 14127 14128
all 14129
all 14130
spec 432 173 1790
spec 14131 589 14132
spec 14126 5202 14133
spec 14122 13613 14134
subst 13748 13751 13572 14118 14135
refl 13634
law 14137
subst 13747 13634 13572 14136 14138
refl 13628
law 14140
subst 13746 13572 13634 14139 14141
subst 13633 13636 13619 13744 14142
+ 13625 1
= 13626 14144
refl 13624
law 14146
subst 14145 13570 13573 1790 14147
subst 13627 13628 13619 14143 14148
+ 13606 1
* 9158 14150
+ 13625 13722
= 14151 14152
* 13594 8
+ 13595 13728
= 14154 14155
all 14156
spec 74 7594 1790
spec 14157 13614 14158
spec 14153 1 14159
subst 13622 13624 13619 14149 14160
mp 13620 13621 14161
intro 14162
mp 13612 13616 14163
intro 14164
mp 13603 1790 14165
intro 14166
gen 14167
mp 13576 13592 14168
intro 14169
dne 14170
mp 13569 1790 14171
intro 14172
gen 14173
mp 13465 13560 14174
intro 14175
dne 14176
mp 13462 1790 14177
intro 14178
gen 14179
mp 455 1790 14180
intro 14181
dne 14182
intro 14183
intro 14184
intro 14185
intro 14186
gen 14187
gen 14188
gen 14189
gen 14190
mp 478 13452 14191
intro 14192
* 4964 69
= 14194 1
* 117 83
* 117 69
* 132 14197
= 14198 1
* 117 11884
* 151 153
= 1 14201
spec 5007 70 5014
refl 428
law 14204
subst 14202 428 14200 14203 14205
= 14198 1418
= 14197 1
* 17 153
= 1 14209
= 14209 1
= 14209 70
refl 11884
law 14213
subst 14212 70 1369 13016 14214
subst 14211 13395 13259 13416 14215
subst 14210 11884 13259 14216 14214
* 17 64
= 13797 1
* 1 69
= 13806 59
refl 14220
law 14222
subst 14221 69 4067 13164 14223
* 1369 5
spec 13008 5 13009
* 70 5
= 13814 1369
refl 14227
law 14229
subst 14228 70 1369 13016 14230
= 1 13814
spec 4992 5 13021
subst 14232 14227 14218 14233 14230
subst 14219 14227 14225 14231 14234
subst 14219 14225 14220 14226 14235
subst 14219 14220 13259 14224 14236
= 14197 331
refl 83
law 14239
subst 14238 59 64 12989 14240
subst 14208 14218 13259 14237 14241
subst 14208 13259 11884 14217 14242
refl 14196
law 14244
subst 14207 83 11884 14243 14245
subst 14199 14200 428 14206 14246
spec 12280 59 12281
subst 14195 14196 428 14247 14248
gen 14249
gen 14250
gen 14251
gen 14252
mp 433 14193 14253
intro 14254
spec 415 1 1790
mp 322 14256 1790
* 173 1
* 17 12895
s 14259
= 14258 14260
imp 14261 89
all 14262
imp 14263 89
s 59
* 6 14265
= 14266 419
spec 14262 14265 1790
s 64
* 198 14269
* 1 1
* 1 14271
s 14272
= 14270 14273
subst 1612 5 198 1790 2516
* 6 5
s 14276
* 7835 14277
= 14278 1
+ 14271 14272
+ 14271 14280
+ 14271 14281
+ 1 14282
+ 1 14283
+ 1 14284
+ 51 14285
+ 51 14286
* 198 198
* 198 14288
s 14289
* 6 6
* 6 14291
s 14292
= 1 14293
= 14293 1
+ 14286 51
+ 417 418
+ 417 14297
+ 417 14298
+ 5 14299
+ 5 14300
+ 5 14301
+ 51 14302
+ 14303 51
= 14304 1
+ 14285 51
+ 51 14306
+ 14302 51
+ 51 14308
= 14309 309
= 14308 1
+ 51 14284
+ 1 14312
spec 12401 14284 12403
+ 14284 51
+ 1 14315
+ 14301 51
+ 5 14317
= 14318 8
= 14317 1
+ 51 14283
+ 1 14321
spec 12401 14283 12403
+ 14283 51
+ 1 14324
+ 14300 51
+ 5 14326
= 14327 8
= 14326 1
+ 51 14282
+ 1 14330
spec 12401 14282 12403
+ 14282 51
+ 1 14333
+ 14299 51
+ 5 14335
= 14336 8
= 14335 1
+ 51 14281
+ 14271 14339
+ 417 309
+ 417 1
+ 51 14342
= 14341 14343
+ 12895 8
+ 12895 1
+ 5 14346
= 14345 14347
all 14348
spec 34 14271 1790
spec 14349 51 14350
spec 14344 14281 14351
+ 14281 51
+ 14271 14353
+ 14298 51
+ 417 14355
= 14356 14342
= 14355 1
+ 51 14280
+ 14271 14359
spec 14344 14280 14351
+ 14280 51
+ 14271 14362
+ 14297 51
+ 417 14364
= 14365 14342
= 14364 1
+ 51 14272
+ 14271 14368
spec 14344 14272 14351
+ 14272 51
+ 14271 14371
+ 418 51
+ 417 14373
= 14374 14342
+ 418 1
+ 1 418
= 14376 14377
spec 15 14272 1790
spec 14378 51 14379
refl 14372
law 14381
subst 14375 14371 14368 14380 14382
+ 14297 1
+ 417 14376
= 14384 14385
+ 12895 5
+ 14387 1
= 14388 14345
all 14389
spec 23 14271 1790
spec 14390 14272 14391
spec 14386 51 14392
subst 14367 14372 14369 14383 14393
subst 14367 14369 14359 14370 14394
refl 14363
law 14396
subst 14366 14362 14359 14395 14397
+ 14298 1
+ 417 14384
= 14399 14400
spec 14390 14280 14391
spec 14401 51 14402
subst 14358 14363 14360 14398 14403
subst 14358 14360 14339 14361 14404
refl 14354
law 14406
subst 14357 14353 14339 14405 14407
+ 14299 1
+ 417 14399
= 14409 14410
spec 14390 14281 14391
spec 14411 51 14412
subst 14338 14354 14340 14408 14413
subst 14338 14340 14330 14352 14414
refl 14334
law 14416
subst 14337 14333 14330 14415 14417
+ 14300 1
+ 5 14409
= 14419 14420
spec 22 14282 10915
spec 14421 51 14422
subst 14329 14334 14331 14418 14423
subst 14329 14331 14321 14332 14424
refl 14325
law 14426
subst 14328 14324 14321 14425 14427
+ 14301 1
+ 5 14419
= 14429 14430
spec 22 14283 10915
spec 14431 51 14432
subst 14320 14325 14322 14428 14433
subst 14320 14322 14312 14323 14434
refl 14316
law 14436
subst 14319 14315 14312 14435 14437
+ 14302 1
+ 5 14429
= 14439 14440
spec 22 14284 10915
spec 14441 51 14442
subst 14311 14316 14313 14438 14443
subst 14311 14313 14286 14314 14444
refl 14307
law 14446
subst 14310 14306 14286 14445 14447
+ 14303 1
+ 51 14439
= 14449 14450
spec 12944 14285 12945
spec 14451 51 14452
subst 14305 14307 14287 14448 14453
s 14286
= 1 14304
+ 14286 0
s 14457
+ 14303 0
s 14459
= 14460 198
add0 14286
law 14462
refl 14458
law 14464
subst 14461 14457 14286 14463 14465
addS 14286 0
law 14467
subst 14305 14458 14455 14466 14468
refl 14296
law 14470
subst 14456 14296 14455 14469 14471
= 14293 198
= 14292 1
+ 1 14271
+ 1 14475
+ 51 14476
* 309 14477
+ 5 417
+ 5 14479
+ 51 14480
* 11129 14481
= 14482 1
+ 1 14281
+ 14477 14484
+ 5 14298
+ 14481 14486
= 14487 1
+ 14476 14484
+ 51 14489
+ 14480 14486
+ 51 14491
= 14492 309
= 14491 1
+ 14475 14484
+ 1 14495
+ 14479 14486
+ 5 14497
= 14498 8
= 14497 1
+ 14271 14484
+ 1 14501
+ 417 14486
+ 5 14503
= 14504 8
+ 417 8
+ 5 14342
= 14506 14507
spec 14349 1 14350
spec 14508 14281 14509
refl 14502
law 14511
subst 14505 14501 14283 14510 14512
+ 14479 1
= 14514 14507
spec 22 14271 10915
spec 14515 14484 14516
subst 14500 14502 14284 14513 14517
refl 14496
law 14519
subst 14499 14495 14284 14518 14520
+ 14480 1
+ 5 14514
= 14522 14523
spec 22 14475 10915
spec 14524 14484 14525
subst 14494 14496 14285 14521 14526
refl 14490
law 14528
subst 14493 14489 14285 14527 14529
+ 14481 1
+ 51 14522
= 14531 14532
spec 12944 14476 12945
spec 14533 14484 14534
subst 14488 14490 14286 14530 14535
* 51 14477
* 1 14477
+ 14537 14538
* 51 14481
* 5 14481
+ 14540 14541
= 14542 1
+ 14477 14538
+ 14481 14541
= 14545 14531
= 14541 1
* 1 14476
+ 52 14548
* 5 14480
+ 10966 14550
= 14551 1
+ 1 14548
+ 5 14550
= 14554 8
= 14550 1
* 1 14475
+ 14271 14557
* 5 14479
+ 417 14559
= 14560 14342
* 5 8
+ 417 59
= 14562 14563
spec 73 1 11019
spec 14564 14271 14565
refl 14558
law 14567
subst 14561 14557 14280 14566 14568
spec 14564 14475 14565
subst 14556 14558 14281 14569 14570
refl 14553
law 14572
subst 14555 14548 14281 14571 14573
+ 1 14550
= 14551 14575
refl 14549
law 14577
subst 14576 52 1 2449 14578
subst 14552 14553 14484 14574 14579
spec 11033 14476 11034
subst 14547 14549 14484 14580 14581
refl 14544
law 14583
subst 14546 14538 14484 14582 14584
+ 1 14541
= 14542 14586
= 14540 1
* 51 14476
+ 13063 14589
* 51 14480
+ 13063 14591
= 14592 1
+ 51 14589
+ 51 14591
= 14595 309
= 14591 1
* 51 14475
+ 55 14598
* 51 14479
+ 238 14600
= 14601 1
+ 1 14598
+ 5 14600
= 14604 8
= 14600 1
* 51 14271
+ 55 14607
* 51 417
+ 238 14609
= 14610 1
+ 1 14607
+ 5 14609
= 14613 8
spec 56 14271 1790
refl 14612
law 14616
subst 14614 14607 14271 14615 14617
+ 1 14609
= 14610 14619
refl 14608
law 14621
subst 14620 55 1 1958 14622
subst 14611 14612 14475 14618 14623
spec 12369 1 12370
spec 12368 14271 14625
subst 14606 14608 14475 14624 14626
refl 14603
law 14628
subst 14605 14598 14475 14627 14629
+ 1 14600
= 14601 14631
refl 14599
law 14633
subst 14632 55 1 1958 14634
subst 14602 14603 14476 14630 14635
spec 12368 14475 14625
subst 14597 14599 14476 14636 14637
refl 14594
law 14639
subst 14596 14589 14476 14638 14640
+ 1 14591
= 14592 14642
refl 14590
law 14644
subst 14643 13063 51 13078 14645
subst 14593 14594 14477 14641 14646
spec 13085 14476 13086
subst 14588 14590 14477 14647 14648
refl 14539
law 14650
subst 14587 14537 14477 14649 14651
subst 14543 14544 14485 14585 14652
spec 11133 1 11134
spec 11132 14477 14654
subst 14483 14539 14485 14653 14655
subst 14483 14485 14286 14536 14656
* 309 14288
* 11129 14291
= 14659 11130
= 14291 1
* 309 309
* 11129 11129
= 14663 1
+ 309 14475
spec 12943 14475 13526
* 1 309
+ 13083 14667
* 51 11129
* 5 11129
+ 14669 14670
= 14671 1
+ 309 14667
+ 11129 14670
= 14674 12942
= 14670 1
+ 52 14271
+ 10966 417
+ 1 417
= 14678 14679
refl 14677
law 14681
subst 14680 52 1 2449 14682
spec 11033 1 11034
subst 14676 14677 14475 14683 14684
refl 14673
law 14686
subst 14675 14667 14475 14685 14687
+ 1 14670
= 14671 14689
= 14669 1
+ 13063 238
= 14692 1
+ 51 55
+ 51 238
= 14695 309
refl 14694
law 14697
subst 14696 55 1 1958 14698
+ 1 238
= 14692 14700
refl 13084
law 14702
subst 14701 13063 51 13078 14703
subst 14693 14694 309 14699 14704
spec 13085 1 13086
subst 14691 13084 309 14705 14706
refl 14668
law 14708
subst 14690 13083 309 14707 14709
subst 14672 14673 14665 14688 14710
spec 11132 309 14654
subst 14664 14668 14665 14711 14712
subst 14664 14665 14477 14666 14713
* 309 198
* 11129 6
= 14716 11130
refl 14715
law 14718
subst 14717 198 309 13549 14719
* 1 6
= 14291 14721
refl 14288
law 14723
subst 14722 198 309 13549 14724
subst 14661 14715 14662 14720 14725
subst 14661 14662 14477 14714 14726
refl 14658
law 14728
subst 14660 14288 14477 14727 14729
* 1 14291
= 14292 14731
refl 14289
law 14733
subst 14732 198 309 13549 14734
subst 14474 14658 14478 14730 14735
subst 14474 14478 14286 14657 14736
refl 14290
law 14738
subst 14473 14289 14286 14737 14739
subst 14295 14455 14296 14472 14740
subst 14295 14296 14287 14454 14741
subst 14294 14290 14287 14742 14739
+ 51 309
+ 51 14475
* 14744 14745
+ 51 11129
+ 51 14479
* 14747 14748
= 14749 1
+ 1 14484
+ 51 14751
+ 14745 14752
+ 5 14486
+ 51 14754
+ 14748 14755
= 14756 1
+ 14475 14752
+ 51 14758
+ 14479 14755
+ 51 14760
= 14761 309
= 14760 1
+ 14271 14752
+ 1 14764
+ 417 14755
+ 5 14766
= 14767 8
= 14766 1
+ 14271 14751
+ 51 14770
+ 417 14754
+ 51 14772
= 14773 309
= 14772 1
spec 14508 14484 14509
subst 14775 14502 14284 14513 14776
refl 14771
law 14778
subst 14774 14770 14284 14777 14779
spec 14344 14751 14351
subst 14769 14771 14312 14780 14781
refl 14765
law 14783
subst 14768 14764 14312 14782 14784
spec 14515 14752 14516
subst 14763 14765 14313 14785 14786
subst 14763 14313 14286 14314 14787
refl 14759
law 14789
subst 14762 14758 14286 14788 14790
+ 14748 1
+ 51 14514
= 14792 14793
spec 12944 14475 12945
spec 14794 14752 14795
subst 14757 14759 14287 14791 14796
* 51 14745
* 309 14745
+ 14798 14799
* 51 14748
* 11129 14748
+ 14801 14802
= 14803 1
+ 14745 14799
+ 14748 14802
= 14806 14792
= 14802 1
+ 1 14280
+ 14745 14809
+ 5 14297
+ 14748 14811
= 14812 1
+ 14475 14809
+ 51 14814
+ 14479 14811
+ 51 14816
= 14817 309
= 14816 1
+ 14271 14809
+ 1 14820
+ 417 14811
+ 5 14822
= 14823 8
spec 14508 14280 14509
refl 14821
law 14826
subst 14824 14820 14484 14825 14827
spec 14515 14809 14516
subst 14819 14821 14751 14828 14829
refl 14815
law 14831
subst 14818 14814 14751 14830 14832
spec 14794 14809 14795
subst 14813 14815 14752 14833 14834
* 1 14745
+ 14798 14836
* 5 14748
+ 14801 14838
= 14839 1
+ 14745 14836
+ 14748 14838
= 14842 14792
= 14838 1
+ 52 14557
+ 10966 14559
= 14846 1
+ 1 14557
+ 5 14559
= 14849 8
refl 14848
law 14851
subst 14850 14557 14280 14566 14852
+ 1 14559
= 14846 14854
refl 14845
law 14856
subst 14855 52 1 2449 14857
subst 14847 14848 14809 14853 14858
spec 11033 14475 11034
subst 14844 14845 14809 14859 14860
refl 14841
law 14862
subst 14843 14836 14809 14861 14863
+ 1 14838
= 14839 14865
= 14801 1
+ 13063 14598
+ 13063 14600
= 14869 1
+ 51 14598
+ 51 14600
= 14872 309
refl 14871
law 14874
subst 14873 14598 14475 14627 14875
= 14869 14631
refl 14868
law 14878
subst 14877 13063 51 13078 14879
subst 14870 14871 14745 14876 14880
spec 13085 14475 13086
subst 14867 14868 14745 14881 14882
refl 14837
law 14884
subst 14866 14798 14745 14883 14885
subst 14840 14841 14810 14864 14886
spec 11132 14745 14654
subst 14808 14837 14810 14887 14888
subst 14808 14810 14752 14835 14889
refl 14805
law 14891
subst 14807 14799 14752 14890 14892
+ 1 14802
= 14803 14894
refl 14800
law 14896
subst 14895 14798 14745 14883 14897
subst 14804 14805 14753 14893 14898
* 14747 1
+ 55 11130
= 14900 14901
spec 11133 309 11134
spec 14902 14745 14903
subst 14750 14800 14753 14899 14904
subst 14750 14753 14287 14797 14905
* 198 1
s 14907
* 14744 14908
* 14747 14277
= 14910 14900
= 14277 1
+ 14475 51
+ 14479 51
= 14914 1
+ 51 14271
+ 1 14916
spec 12401 14271 12403
+ 14271 51
+ 1 14919
+ 417 51
+ 5 14921
= 14922 8
= 14342 14679
spec 15 14271 1790
spec 14924 51 14925
refl 14920
law 14927
subst 14923 14919 14916 14926 14928
spec 14515 51 14516
subst 14915 14920 14917 14929 14930
subst 14915 14917 14745 14918 14931
s 14475
= 1 14914
+ 14475 0
s 14935
+ 14479 0
s 14937
= 14938 198
add0 14475
law 14940
refl 14936
law 14942
subst 14939 14935 14475 14941 14943
addS 14475 0
law 14945
subst 14915 14936 14933 14944 14946
refl 14913
law 14948
subst 14934 14913 14933 14947 14949
= 14277 198
= 14276 1
* 309 1
* 11129 5
= 14954 1
+ 55 14271
+ 238 417
= 14957 14679
refl 14956
law 14959
subst 14958 55 1 1958 14960
spec 11132 1 14654
subst 14955 14956 14475 14961 14962
= 14276 64
refl 14907
law 14965
subst 14964 198 309 13549 14966
subst 14952 14953 14475 14963 14967
refl 14908
law 14969
subst 14951 14907 14475 14968 14970
subst 14912 14933 14913 14950 14971
subst 14912 14913 14745 14932 14972
refl 14909
law 14974
subst 14911 14908 14745 14973 14975
* 1 14277
= 14278 14977
s 198
= 7835 1
+ 309 51
+ 11129 51
= 14982 1
+ 51 13530
+ 51 13501
= 14985 309
refl 14984
law 14987
subst 14986 13530 309 13532 14988
spec 12943 51 13526
subst 14983 14984 14744 14989 14990
s 309
= 1 14982
+ 309 0
s 14994
+ 11129 0
s 14996
= 14997 198
add0 309
law 14999
refl 14995
law 15001
subst 14998 14994 309 15000 15002
addS 309 0
law 15004
subst 14983 14995 14992 15003 15005
refl 14981
law 15007
subst 14993 14981 14992 15006 15008
= 7835 198
refl 14979
law 15011
subst 15010 198 309 13549 15012
subst 14980 14992 14981 15009 15013
subst 14980 14981 14744 14991 15014
* 14979 14908
refl 15016
law 15017
subst 14978 14979 14744 15015 15018
subst 14279 14909 14746 14976 15019
subst 14279 14746 14287 14906 15020
subst 14279 14287 14290 14743 15021
subst 14274 198 5 14275 15022
mp 14267 14268 15023
intro 15024
mp 14264 1790 15025
intro 15026
gen 15027
mp 201 14257 15028
intro 15029
dne 15030
intro 15031
gen 15032
mp 425 14255 15033
intro 15034
spec 203 1 1790
mp 322 2408 1790
mp 2404 15037 2436
intro 15038
mp 197 15036 15039
intro 15040
gen 15041
mp 416 15035 15042
intro 15043
imp 403 89
all 15045
= 9551 17
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 693 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
* 198 5
spec 393 15057 1790
spec 15056 17 15058
imp 701 89
all 15060
imp 15061 89
spec 15060 1 1790
imp 9558 701
* 458 1
+ 15065 5
= 15066 589
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
imp 7318 15071
imp 15072 89
imp 15073 7327
all 15074
= 396 596
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
imp 262 15080
imp 15081 89
= 596 264
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
imp 262 15087
imp 15088 89
imp 15082 15089
all 15090
all 15091
spec 407 117 1790
spec 15092 17 15093
spec 15075 5 15094
spec 15064 1 15095
mp 403 15096 1790
mp 271 15063 15097
intro 15098
mp 15062 1790 15099
intro 15100
gen 15101
mp 15046 15059 15102
intro 15103
dne 15104
gen 15105
gen 15106
gen 15107
mp 414 15044 15108
intro 15109
mp 402 1790 9697
intro 15111
dne 15112
mp 262 1790 15113
mp 400 1790 1790
intro 15115
intro 15116
mp 402 1790 15117
intro 15118
dne 15119
spec 541 1 1790
= 1 9710
subst 15122 396 132 1790 9721
subst 4328 396 264 9722 15123
mp 265 15121 15124
intro 15125
mp 543 1790 15126
intro 15127
gen 15128
mp 399 15120 15129
intro 15130
dne 15131
mp 268 15114 15132
intro 15133
intro 15134
gen 15135
gen 15136
gen 15137
gen 15138
mp 408 15110 15139
intro 15140
= 382 173
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
imp 380 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 392 15151
all 15152
= 7 173
imp 15154 89
all 15155
imp 15156 89
+ 14258 5
= 15158 0
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
imp 15157 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
ind 392
+ 58 0
= 15170 0
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
imp 313 15175
imp 15176 89
spec 15166 0 1790
mp 313 1790 13467
* 198 0
+ 15180 0
= 15181 0
spec 15172 0 1790
* 6 0
+ 15184 0
= 15185 1
mul0 198
law 15187
add0 15180
law 15189
subst 15186 15180 0 15188 15190
mp 15182 15183 15191
intro 15192
mp 15174 15179 15193
intro 15194
mp 15177 15178 15195
intro 15196
mp 15168 15169 15197
+ 648 5
= 15199 376
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
imp 12568 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
mp 386 1790 1790
intro 15210
intro 15211
mp 388 1790 15212
intro 15213
dne 15214
+ 9759 5
= 15216 638
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
imp 12655 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
= 6 376
imp 15227 89
= 7532 638
imp 15229 89
all 15230
imp 15231 89
+ 648 173
= 15233 376
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
imp 15232 15238
imp 15239 89
spec 15224 6 1790
imp 13500 89
= 7537 5
imp 15243 89
all 15244
imp 15245 89
imp 15242 15246
imp 6717 15247
spec 215 6 1790
spec 15248 376 15249
mp 8880 15250 1790
mp 15228 15251 1790
mp 15232 1790 15252
+ 381 6
= 15254 173
spec 15235 1 1790
+ 645 173
= 15257 1
s 382
s 9743
= 15260 198
refl 15259
law 15262
subst 15261 382 17 1790 15263
addS 381 5
law 15265
subst 15258 15259 173 15264 15266
mp 15255 15256 15267
intro 15268
mp 15237 15253 15269
intro 15270
mp 15240 15241 15271
intro 15272
mp 15226 1790 15273
intro 15274
+ 648 0
= 15276 376
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
imp 10489 15281
imp 15282 89
spec 15224 0 1790
spec 313 117 1790
mp 10489 1790 15285
* 376 198
+ 15287 0
= 15288 173
spec 15278 198 1790
+ 10182 0
= 15291 1
+ 381 376
= 10023 1
+ 64 1
+ 64 173
= 15295 15296
= 1 638
= 1 173
refl 6
law 15300
subst 15299 6 376 1790 15301
refl 376
law 15303
subst 15298 376 6 15302 15304
+ 58 6
refl 15306
law 15307
subst 15297 6 376 15305 15308
subst 15294 15254 173 15267 15309
mulS 376 1
law 15311
add0 15287
law 15313
subst 15292 15287 15293 15312 15314
subst 15292 15293 173 15310 15315
mp 15289 15290 15316
intro 15317
mp 15280 15286 15318
intro 15319
mp 15283 15284 15320
intro 15321
mp 15226 1790 15322
intro 15323
mp 15228 15275 15324
intro 15325
dne 15326
mp 15226 1790 15327
intro 15328
gen 15329
mp 385 15215 15330
intro 15331
dne 15332
intro 15333
mp 388 1790 9913
intro 15335
dne 15336
mp 380 15334 15337
mp 15209 1790 15338
intro 15339
gen 15340
mp 391 1790 15341
intro 15342
dne 15343
intro 15344
gen 15345
mp 15153 15198 15346
gen 15347
mp 394 15141 15348
intro 15349
= 8 376
imp 15351 89
all 15352
imp 15353 89
imp 15354 361
imp 322 15355
all 15356
imp 15357 365
imp 15358 89
imp 15359 89
imp 322 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 373 15365
all 15366
imp 221 89
all 15368
imp 15369 89
imp 15370 361
imp 322 15371
all 15372
imp 15373 205
imp 15374 89
imp 15375 89
imp 322 15376
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
ind 373
= 59 173
imp 15383 89
all 15384
imp 15385 89
imp 15370 15386
imp 322 15387
all 15388
imp 107 89
imp 15389 15390
imp 15391 89
imp 15392 89
imp 313 15393
imp 15394 89
spec 15379 198 1790
= 309 0
imp 15397 89
all 15398
imp 15399 89
spec 186 0 1790
spec 2421 1 2422
spec 2420 0 15402
mp 322 15403 1790
mp 15370 15404 1790
mp 15400 15401 15405
intro 15406
dne 15407
intro 15408
intro 15409
gen 15410
mp 15389 1790 15411
mp 107 15412 9533
intro 15413
mp 15392 15179 15414
intro 15415
mp 15395 15396 15416
intro 15417
mp 15381 15382 15418
= 8 638
imp 15420 89
all 15421
imp 15422 89
imp 15423 361
imp 322 15424
all 15425
imp 712 89
imp 15426 15427
imp 15428 89
imp 15429 89
imp 322 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
* 5 173
= 309 15436
imp 15437 89
all 15438
imp 15439 89
* 17 376
= 59 15441
imp 15442 89
all 15443
imp 15444 89
imp 15354 15445
imp 322 15446
all 15447
= 118 15436
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 15448 15453
imp 15454 89
imp 15455 89
imp 15440 15456
imp 15457 89
spec 15433 14721 1790
= 309 173
imp 15460 89
all 15461
imp 15462 89
spec 328 6 2768
mp 322 15464 1790
spec 313 5 1790
mp 15463 15465 15466
mp 15440 1790 15467
imp 15299 89
= 70 117
imp 15470 89
all 15471
imp 15472 89
= 70 153
imp 15474 89
all 15475
imp 15476 89
imp 15473 15477
spec 342 1 1790
spec 341 5 15479
spec 15478 173 15480
imp 441 493
imp 322 15482
spec 15483 1 1790
mp 322 15484 1790
spec 344 17 12777
spec 214 173 10279
mp 15354 15487 1790
mp 15469 15488 1790
mp 380 15486 15489
mp 357 15485 15490
mp 361 15481 15491
mp 15445 1790 15492
intro 15493
= 64 15436
spec 15443 5 1790
= 1369 15441
subst 2433 1 173 1790 2435
* 1 376
= 381 15499
spec 66 173 1790
spec 15500 5 15501
subst 15497 173 1 15498 15502
mp 15495 15496 15503
intro 15504
mp 15445 1790 15505
intro 15506
mp 15469 15494 15507
intro 15508
dne 15509
intro 15510
intro 15511
gen 15512
mp 15448 1790 15513
= 8 15436
imp 15515 89
all 15516
imp 15517 89
spec 2599 1 2600
spec 10434 14721 15519
mp 126 15520 1790
spec 352 1 1790
spec 351 6 15522
mp 15463 15523 15466
mp 15518 15521 15524
mp 15452 15514 15525
intro 15526
mp 15455 15468 15527
intro 15528
mp 15458 15459 15529
intro 15530
intro 15531
mp 126 1790 1790
intro 15533
intro 15534
mp 366 1790 15535
intro 15536
dne 15537
mp 126 15532 15538
intro 15539
mp 364 1790 1790
intro 15541
intro 15542
mp 366 1790 15543
intro 15544
dne 15545
mp 364 15540 15546
intro 15547
mp 367 1790 1790
intro 15549
intro 15550
mp 369 1790 15551
intro 15552
dne 15553
mp 367 15548 15554
intro 15555
mp 369 1790 8837
intro 15557
dne 15558
mp 322 15556 15559
intro 15560
mp 370 15561 1790
mp 15435 1790 15562
intro 15563
gen 15564
mp 372 1790 15565
intro 15566
dne 15567
intro 15568
gen 15569
mp 15367 15419 15570
gen 15571
mp 375 15350 15572
intro 15573
+ 10969 1
= 15575 69
imp 15576 89
all 15577
imp 15578 89
= 25 10969
imp 15580 89
all 15581
imp 15582 89
= 118 11772
imp 15584 89
all 15585
imp 15586 89
+ 11772 1
= 15588 5
imp 15589 89
all 15590
imp 15591 89
imp 15592 126
imp 15587 15593
spec 10435 10966 10436
spec 15594 59 15595
= 5 10966
spec 10286 10966 10287
= 1 10969
refl 10966
law 15600
subst 15599 10966 5 5620 15601
mp 15597 15598 15602
mp 15583 15596 15603
= 15588 153
imp 15605 89
all 15606
imp 15607 89
imp 322 15608
imp 12590 15609
= 152 2603
imp 15611 89
all 15612
imp 15613 89
imp 113 15614
imp 10481 15615
all 15616
+ 5020 1
= 15618 153
imp 15619 89
all 15620
imp 15621 89
imp 113 15622
imp 3298 15623
all 15624
all 15625
spec 162 5 1790
spec 15626 5 15627
spec 15617 51 15628
spec 15610 1 15629
mp 8872 15630 8874
mp 322 15631 1790
mp 15579 15604 15632
intro 15633
gen 15634
gen 15635
mp 353 15574 15636
intro 15637
+ 5898 1
= 15639 13501
imp 15640 89
all 15641
imp 15642 89
= 5953 18
imp 15644 89
all 15645
imp 15646 89
imp 15647 1319
all 15648
spec 171 5 1790
spec 15649 1 15650
spec 169 51 15651
= 174 13501
imp 15653 89
all 15654
imp 15655 89
= 15639 173
imp 15657 89
all 15658
imp 15659 89
+ 5903 1
= 15661 376
imp 15662 89
all 15663
imp 15664 89
= 15661 5
imp 15666 89
all 15667
imp 15668 89
imp 6717 15669
imp 15665 15670
+ 5940 1
= 15672 17
imp 15673 89
all 15674
imp 15675 89
= 15672 5
imp 15677 89
all 15678
imp 15679 89
imp 113 15680
imp 15676 15681
all 15682
spec 130 13501 1790
spec 15683 6 15684
spec 15671 13530 15685
= 13501 6
imp 13504 15669
spec 115 13501 1790
spec 15688 6 15689
subst 15299 6 11129 13519 15301
subst 13504 11129 6 15691 13502
mp 15687 15690 15692
mp 15660 15686 15693
= 7 13501
imp 15695 89
all 15696
imp 15697 89
= 742 173
imp 15699 89
all 15700
imp 15701 89
imp 191 6717
imp 15702 15703
spec 6730 198 6731
spec 15704 13530 15705
mp 178 15706 1790
= 198 13530
imp 13529 191
spec 115 198 1790
spec 15709 13530 15710
subst 13533 13530 309 13532 13547
subst 13529 309 13530 15712 13549
mp 15708 15711 15713
mp 15698 15707 15714
mp 15656 15694 15715
mp 15643 15652 15716
intro 15717
gen 15718
gen 15719
mp 346 15638 15720
intro 15721
= 1418 426
imp 15723 89
all 15724
imp 15725 89
* 117 64
= 15727 69
spec 15724 64 1790
* 132 4067
= 15730 1
* 331 5
* 2603 17
= 15733 1369
refl 15732
law 15735
subst 15734 331 17 1790 15736
= 1 15733
spec 5820 5 5821
subst 15738 15732 15727 15739 15736
subst 15731 15732 69 15737 15740
mp 15728 15729 15741
intro 15742
mp 15726 1790 15743
intro 15744
gen 15745
mp 334 1790 15746
intro 15747
dne 15748
intro 15749
gen 15750
gen 15751
gen 15752
mp 343 15722 15753
intro 15754
+ 13063 1
= 15756 69
imp 15757 89
all 15758
imp 15759 89
= 309 13063
imp 15761 89
all 15762
imp 15763 89
= 15756 5
imp 15765 89
all 15766
imp 15767 89
imp 15768 322
imp 15764 15769
spec 2421 13063 2422
spec 15770 59 15771
= 51 13063
imp 2457 322
spec 115 51 1790
spec 15774 13063 15775
= 1 13063
refl 13063
law 15778
subst 15777 13063 51 13078 15779
mp 15773 15776 15780
mp 15764 15772 15781
= 15756 153
imp 15783 89
all 15784
imp 15785 89
imp 322 15786
imp 570 15787
= 10500 2603
imp 15789 89
all 15790
imp 15791 89
imp 113 15792
imp 437 15793
all 15794
spec 10515 5 10516
spec 15795 51 15796
spec 15788 1 15797
mp 318 15798 1790
mp 322 15799 1790
mp 15760 15782 15800
intro 15801
intro 15802
gen 15803
gen 15804
mp 330 15755 15805
intro 15806
imp 102 313
spec 180 0 1790
spec 15808 1 15809
mp 102 15810 2615
gen 15811
mp 314 15807 15812
intro 15813
= 51 245
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
imp 243 15819
imp 15820 89
= 51 264
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
imp 262 15826
imp 15827 89
s 4980
+ 15829 1
= 15830 278
imp 15831 89
all 15832
imp 15833 89
+ 283 4980
= 51 15835
imp 15836 89
all 15837
imp 15838 89
imp 15839 89
imp 15834 15840
imp 15841 89
imp 15828 15842
imp 256 15843
all 15844
all 15845
imp 15821 89
imp 15846 15847
imp 15848 89
imp 15849 89
imp 15821 15850
imp 15851 89
imp 15852 89
all 15853
imp 15854 89
spec 305 51 1790
s 13063
= 237 15857
imp 15858 89
all 15859
imp 15860 89
* 1 15857
+ 15862 51
= 51 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15861 15868
imp 15869 89
* 173 51
s 15871
= 7 15872
imp 15873 89
all 15874
imp 15875 89
* 1 15872
+ 15877 5
= 51 15878
imp 15879 89
all 15880
imp 15881 89
imp 15882 89
imp 15876 15883
imp 15884 89
s 4985
+ 15886 1
* 276 51
s 15888
= 15887 15889
imp 15890 89
all 15891
imp 15892 89
* 1 15889
+ 15894 4985
= 51 15895
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
imp 15893 15900
imp 15901 89
imp 15885 15902
imp 256 15903
all 15904
all 15905
imp 15870 89
imp 15906 15907
imp 15908 89
imp 15909 89
imp 15870 15910
imp 15911 89
spec 15853 51 1790
+ 236 0
= 15914 15857
spec 15859 0 1790
= 15914 1
+ 51 51
= 1 15857
= 15857 1
= 1 15918
= 15918 1
+ 51 0
s 15923
= 15924 198
add0 51
law 15926
refl 15924
law 15928
subst 15925 15923 51 15927 15929
addS 51 0
law 15931
subst 15922 15924 236 15930 15932
refl 15918
law 15934
subst 15921 15918 236 15933 15935
= 15857 198
refl 15857
law 15938
subst 15937 13063 51 13078 15939
subst 15920 236 15918 15936 15940
subst 15919 15857 15918 15941 15939
+ 15918 0
add0 15918
law 15944
= 15914 13535
refl 15914
law 15947
subst 15946 236 15918 15936 15948
subst 15917 15943 15918 15945 15949
subst 15917 15918 15857 15942 15950
mp 15915 15916 15951
intro 15952
mp 15861 1790 15953
* 0 15857
+ 15955 51
= 51 15956
spec 15865 0 1790
= 1 15956
= 15956 1
+ 0 51
spec 3 51 1790
= 15956 13530
= 15955 1
* 0 15918
spec 49 15918 1790
= 15955 48
refl 15955
law 15968
subst 15967 15857 15918 15941 15969
subst 15964 15965 0 15966 15970
refl 15956
law 15972
subst 15963 15955 0 15971 15973
subst 15960 15961 51 15962 15974
subst 15959 15956 51 15975 15973
mp 15957 15958 15976
intro 15977
mp 15867 15954 15978
intro 15979
mp 15870 1790 15980
mp 15906 1790 8936
mp 15870 15982 15980
intro 15983
mp 15909 15981 15984
intro 15985
mp 15912 15913 15986
intro 15987
mp 15855 15856 15988
intro 15989
gen 15990
mp 308 15814 15991
intro 15992
imp 122 89
= 226 225
= 225 4949
= 17 117
imp 15996 15997
imp 13472 15998
= 4949 226
imp 16000 1600
imp 1319 16001
all 16002
spec 231 5 1790
spec 16003 17 16004
spec 15999 1 16005
imp 15427 441
spec 211 17 1790
spec 16007 5 16008
mp 15994 16009 1790
mp 452 16006 16010
* 117 6
= 1 16012
refl 225
law 16014
subst 16013 225 226 1790 16015
mp 15995 16011 16016
subst 1612 5 17 16017 2516
mp 37 1790 16018
intro 16019
= 4949 225
imp 16021 6398
imp 137 16022
* 132 198
= 16024 226
imp 16025 3016
imp 2592 16026
all 16027
spec 231 17 1790
spec 16028 5 16029
spec 16023 1 16030
mp 122 16031 1790
mp 227 16032 1790
mp 37 1790 16033
intro 16034
mp 15994 16020 16035
intro 16036
dne 16037
intro 16038
gen 16039
gen 16040
gen 16041
mp 235 15993 16042
intro 16043
= 14721 0
= 132 133
= 1 11143
refl 5653
law 16048
subst 16047 5653 117 11936 16049
subst 16046 0 1 2436 16050
subst 3270 118 17 1790 16051
intro 16052
= 15295 0
= 11609 0
imp 16055 196
spec 223 64 1790
spec 16056 1 16057
+ 4067 5
= 16059 1
= 1 15436
mulS 1 5
law 16062
refl 14721
law 16064
subst 16061 14721 15295 16063 16065
subst 16060 14721 0 1790 16066
mp 16054 16058 16067
mp 196 16053 16068
intro 16069
+ 16012 14721
+ 16012 0
= 16071 16072
+ 1 15436
= 16074 13535
= 15436 0
imp 16075 16076
+ 1 15441
= 16078 13
= 15441 5
imp 16079 16080
all 16081
spec 46 14721 1790
spec 16082 0 16083
spec 16077 16012 16084
* 132 173
+ 16086 15436
= 16087 1
* 118 6
* 5952 173
= 16090 1
* 17 6
* 117 173
= 16093 1
+ 16086 0
= 1 16095
add0 16012
law 16097
refl 16072
law 16099
subst 16096 16072 16012 16098 16100
= 1 16086
refl 16012
law 16103
subst 16102 16012 16092 1790 16104
subst 16094 16012 16072 16101 16105
* 1 173
= 16090 16107
refl 16089
law 16109
subst 16108 118 17 1790 16110
subst 16091 16092 16072 16106 16111
+ 4985 117
+ 64 16113
+ 1 16114
= 1 16090
* 5899 11129
+ 5 132
* 16118 5870
= 16119 1
+ 1 64
+ 16121 16113
+ 13771 1
+ 5 11609
= 16123 16124
spec 22 64 10915
spec 16125 16113 16126
* 1 11129
* 117 11129
+ 16128 16129
* 5 5870
* 132 5870
+ 16131 16132
= 16133 1
+ 16121 16129
+ 13771 16132
= 16136 16123
= 16132 1
+ 117 4985
spec 11359 4985 11360
+ 11772 153
* 132 51
+ 16142 151
= 16143 1
+ 117 153
+ 132 151
= 16146 133
refl 16145
law 16148
subst 16147 153 4985 5001 16149
= 16143 14056
spec 53 117 1790
refl 16141
law 16153
subst 16151 11772 117 16152 16154
subst 16144 16145 16139 16150 16155
* 132 309
+ 16142 1418
= 16157 16158
spec 13841 51 13842
spec 16159 5 16160
subst 16138 16141 16139 16156 16161
subst 16138 16139 16113 16140 16162
refl 16135
law 16164
subst 16137 16129 16113 16163 16165
+ 1 16132
= 16133 16167
= 16131 1
+ 52 64
+ 10966 4067
+ 1 4067
= 16171 16172
refl 16170
law 16174
subst 16173 52 1 2449 16175
spec 11033 5 11034
subst 16169 16170 16121 16176 16177
refl 16130
law 16179
subst 16168 16128 16121 16178 16180
subst 16134 16135 16122 16166 16181
* 16118 1
+ 59 1418
= 16183 16184
spec 79 117 11044
spec 16185 11129 16186
subst 16120 16130 16122 16182 16187
subst 16120 16122 16115 16127 16188
* 5899 6
* 16118 173
= 16191 16183
refl 16190
law 16193
subst 16192 6 11129 13519 16194
spec 11359 1 11360
subst 16108 118 5899 16196 16110
subst 16091 16190 16117 16195 16197
subst 16091 16117 16115 16189 16198
subst 16116 16089 16115 16199 16110
+ 16113 16121
+ 4966 132
+ 16202 13771
= 16203 1
+ 64 117
+ 1 16205
+ 4985 16206
+ 4067 132
+ 5 16208
+ 4966 16209
= 16210 1
+ 4985 16205
+ 1 16212
+ 4966 16208
+ 5 16214
= 16215 8
+ 4966 11609
+ 4067 12929
= 16217 16218
spec 13948 64 13949
spec 16219 117 16220
refl 16213
law 16222
subst 16216 16212 16114 16221 16223
spec 13948 1 13949
spec 12931 16205 16225
subst 16211 16213 16115 16224 16226
+ 117 16121
+ 4985 16228
+ 132 13771
+ 4966 16230
= 16231 12929
= 16230 1
+ 117 64
+ 1 16234
+ 132 4067
+ 5 16236
= 16237 8
spec 11359 64 11360
refl 16235
law 16240
subst 16238 16234 16205 16239 16241
spec 5935 64 11379
subst 16233 16235 16206 16242 16243
refl 16229
law 16245
subst 16232 16228 16206 16244 16246
+ 16202 1
+ 4966 133
= 16248 16249
+ 874 5
+ 16251 1
= 16252 13944
all 16253
spec 23 4985 1790
spec 16254 117 16255
spec 16250 16121 16256
subst 16204 16229 16207 16247 16257
subst 16204 16207 16115 16227 16258
+ 16113 14721
+ 16202 15436
= 16261 16248
= 15436 1
= 15436 59
subst 16264 6 11129 13519 16065
subst 16263 16128 16121 16178 16265
refl 16260
law 16267
subst 16262 14721 16121 16266 16268
= 16087 16074
= 16086 1
= 16086 1418
subst 16272 6 11129 13519 16104
subst 16271 16129 16113 16163 16273
refl 16071
law 16275
subst 16270 16012 16113 16274 16276
subst 16088 16260 16201 16269 16277
subst 16088 16201 16115 16259 16278
subst 16088 16115 16089 16200 16279
subst 16088 16089 16072 16112 16280
mp 16073 16085 16281
mp 16045 16070 16282
mp 6398 1790 16283
intro 16284
gen 16285
mp 121 1790 16286
intro 16287
dne 16288
intro 16289
intro 16290
gen 16291
gen 16292
gen 16293
mp 232 16044 16294
intro 16295
+ 5 198
= 16297 0
= 198 0
imp 16298 16299
imp 222 16300
all 16301
= 13535 0
imp 16303 1458
ind 222
intro 2618
mp 16304 16305 16306
= 9 0
nz 8
law 16309
s 18
= 16311 1
+ 17 6
= 1 16313
addS 5 1
law 16315
refl 16297
law 16317
subst 16314 16297 9 16316 16318
subst 16312 16297 0 1790 16319
mp 16308 16310 16320
intro 16321
dne 16322
intro 16323
intro 16324
gen 16325
mp 16302 16307 16326
gen 16327
mp 224 16296 16328
intro 16329
spec 6730 1 6731
spec 12545 5 16331
spec 7816 1 7817
mp 113 16333 1790
mp 192 16334 1790
mp 191 16332 16335
mp 209 16336 1790
mp 8917 8918 16337
intro 16338
dne 16339
intro 16340
intro 16341
gen 16342
gen 16343
mp 220 16330 16344
intro 16345
mp 197 15036 1790
= 639 117
imp 16348 89
all 16349
imp 16350 89
spec 16349 1 1790
+ 638 5
= 16353 1
= 1 138
refl 140
law 16356
subst 16355 140 17 1790 16357
subst 2015 17 140 16358 2464
= 16353 133
+ 51 5899
+ 117 198
+ 132 6
= 1 16363
= 16363 1
+ 132 11129
= 16366 1
+ 51 5952
= 16368 309
refl 5931
law 16370
subst 16369 118 5899 16196 16371
+ 132 309
+ 51 133
= 16373 16374
spec 11371 51 11372
spec 16375 1 16376
subst 16367 5931 16361 16372 16377
= 16363 133
refl 16362
law 16380
subst 16379 198 309 13549 16381
subst 16365 5930 16361 16378 16382
subst 16364 16362 16361 16383 16381
+ 5872 1
+ 5928 5
= 16386 1
+ 5928 1
= 16388 16374
spec 12944 117 12945
spec 16389 1 16390
subst 16387 5931 16361 16372 16391
= 16353 13
refl 742
law 16394
subst 16393 376 5872 11946 16395
subst 16354 16385 16361 16392 16396
subst 16354 16361 16362 16384 16397
subst 16360 198 5 14275 16398
subst 16354 140 17 16359 16399
mp 12540 16352 16400
intro 16401
mp 16351 1790 16402
intro 16403
gen 16404
mp 201 16347 16405
intro 16406
dne 16407
mp 12543 1790 16408
intro 16409
= 117 118
subst 16411 0 1 2436 5659
subst 7012 25 5 1790 16412
mp 37 1790 16413
intro 16414
dne 16415
mp 12543 1790 16416
intro 16417
mp 197 16410 16418
intro 16419
dne 16420
mp 12543 1790 16421
intro 16422
gen 16423
mp 112 1790 16424
intro 16425
dne 16426
intro 16427
intro 16428
gen 16429
gen 16430
mp 216 16346 16431
intro 16432
imp 191 89
= 8 173
imp 16435 89
all 16436
imp 16437 89
imp 16434 16438
all 16439
imp 211 16440
all 16441
imp 102 89
imp 16443 15370
all 16444
ind 211
mp 102 1790 2615
intro 16447
dne 16448
intro 16449
gen 16450
mp 16445 16446 16451
= 25 376
imp 16453 89
all 16454
imp 16455 89
spec 180 1 1790
spec 179 17 16457
spec 16007 1 1790
= 639 6
imp 16460 89
all 16461
imp 16462 89
imp 712 16463
spec 180 17 1790
spec 16464 1 16465
mp 126 16466 1790
subst 6727 198 5 14275 16467
mp 12543 1790 16468
intro 16469
mp 365 16459 16470
mp 357 16458 16471
subst 15423 198 5 14275 16472
mp 16456 1790 16473
intro 16474
gen 16475
mp 201 16347 16476
intro 16477
dne 16478
mp 16438 1790 16479
intro 16480
spec 102 6 1790
subst 15354 0 1 2436 16482
mp 16438 1790 16483
intro 16484
mp 197 16481 16485
intro 16486
dne 16487
intro 16488
gen 16489
intro 16490
gen 16491
mp 16442 16452 16492
mp 212 16433 16493
intro 16494
imp 16299 89
= 6 198
imp 16497 89
all 16498
imp 16499 89
imp 16496 16500
imp 203 16501
all 16502
= 0 198
imp 16504 89
all 16505
imp 16506 89
imp 1471 16507
ind 203
dne 3856
intro 16510
mp 16508 16509 16511
= 198 198
spec 16498 1 1790
refl 198
law 16515
mp 16513 16514 16516
intro 16517
intro 16518
intro 16519
gen 16520
mp 16503 16512 16521
mp 204 16495 16522
intro 16523
mp 191 16332 1790
spec 115 1 1790
spec 114 5 16526
subst 1612 5 1 1790 2516
mp 2433 16527 16528
mp 209 16525 16529
mp 8917 8918 16530
intro 16531
intro 16532
gen 16533
gen 16534
mp 195 16524 16535
intro 16536
nz 1
law 16538
= 16297 13505
+ 1 6
= 16541 13535
= 6 0
imp 16542 16543
+ 1 173
= 16545 13
= 173 5
imp 16546 16547
all 16548
spec 46 198 1790
spec 16549 0 16550
spec 16544 5 16551
= 16313 1
= 1 5652
refl 13505
law 16555
subst 16554 13505 5 13509 16556
subst 13485 5 13505 16557 1790
+ 17 11129
= 16559 1
+ 17 309
= 16561 13494
spec 11213 51 11214
spec 16562 1 16563
subst 16560 12400 13482 13492 16564
= 16313 25
subst 16566 198 309 13549 16318
subst 16553 12399 13482 16565 16567
subst 16553 13482 7 13524 16568
subst 16553 7 13505 16558 16569
mp 16540 16552 16570
mp 16299 16539 16571
mp 89 1790 16572
intro 16573
gen 16574
mp 184 1790 16575
intro 16576
dne 16577
intro 16578
gen 16579
mp 187 16537 16580
intro 16581
spec 15700 1 1790
+ 376 5
= 16584 198
= 1 140
refl 25
law 16587
subst 16586 25 5 1790 16588
subst 1612 5 25 16589 2516
= 16584 1
+ 51 42
s 25
s 140
= 1 16594
= 16594 1
+ 42 51
+ 5 117
+ 16598 51
= 16599 1
+ 1 5870
spec 12401 17 12403
+ 1 5898
+ 5 5903
= 16604 8
refl 16603
law 16606
subst 16605 5898 5870 5902 16607
+ 16598 1
= 16609 11211
spec 22 17 10915
spec 16610 51 16611
subst 16600 16603 16601 16608 16612
subst 16600 16601 16592 16602 16613
s 42
= 1 16599
+ 42 0
s 16617
+ 16598 0
s 16619
= 16620 198
add0 42
law 16622
refl 16618
law 16624
subst 16621 16617 42 16623 16625
addS 42 0
law 16627
subst 16600 16618 16615 16626 16628
refl 16597
law 16630
subst 16616 16597 16615 16629 16631
= 16594 198
spec 5900 1 5901
refl 16593
law 16635
subst 16633 25 42 16634 16636
subst 16596 16615 16597 16632 16637
subst 16596 16597 16592 16614 16638
subst 16595 16593 16592 16639 16636
+ 5872 5
= 16641 1
+ 51 140
= 16643 309
refl 13494
law 16645
subst 16644 25 42 16634 16646
= 16385 5931
spec 12944 17 12945
spec 16648 1 16649
subst 16642 13494 16592 16647 16650
= 16584 13
refl 174
law 16653
subst 16652 173 5870 5918 16654
subst 16591 13493 16592 16651 16655
subst 16591 16592 16593 16640 16656
subst 16585 25 5 16590 16657
mp 175 16583 16658
intro 16659
mp 15702 1790 16660
intro 16661
gen 16662
mp 112 1790 16663
intro 16664
dne 16665
intro 16666
gen 16667
gen 16668
mp 181 16582 16669
intro 16670
spec 135 1 1790
+ 118 5
= 16673 18
= 5953 118
= 5952 117
imp 16675 16676
= 8372 8
= 8371 5
imp 16678 16679
all 16680
spec 40 118 1790
spec 16681 17 16682
spec 16677 5 16683
+ 5952 17
= 16685 1
+ 1 16598
+ 138 5
= 1 16688
= 16688 1
+ 5865 5
= 16691 1
+ 5 5899
spec 32 117 11229
+ 17 5952
= 16695 25
refl 11211
law 16697
subst 16696 118 5899 16196 16698
+ 5865 1
+ 17 133
= 16700 16701
spec 10873 117 10874
spec 16702 1 16703
subst 16692 11211 16693 16699 16704
subst 16692 16693 16687 16694 16705
= 16688 13
spec 11359 5 11360
refl 164
law 16709
subst 16707 140 16598 16708 16710
subst 16690 16609 16687 16706 16711
subst 16689 164 16687 16712 16710
+ 5899 5
+ 16118 17
= 16715 1
+ 1 140
+ 5 138
= 16718 8
refl 16717
law 16720
subst 16719 140 16598 16708 16721
+ 16118 1
= 16723 5934
spec 22 117 10915
spec 16724 5 16725
subst 16716 16717 16687 16722 16726
= 16685 42
refl 16673
law 16729
subst 16728 118 5899 16196 16730
subst 16686 16714 16687 16727 16731
subst 16686 16687 164 16713 16732
subst 16686 164 18 1790 16733
mp 16674 16684 16734
mp 119 16672 16735
intro 16736
mp 137 1790 16737
intro 16738
gen 16739
mp 167 1790 16740
intro 16741
dne 16742
intro 16743
gen 16744
gen 16745
gen 16746
mp 172 16671 16747
intro 16748
+ 1128 1
= 16750 151
imp 16751 89
all 16752
imp 16753 89
+ 5724 1
= 16755 1128
imp 16756 89
all 16757
imp 16758 89
+ 4985 1418
+ 1128 16760
= 16761 151
spec 16757 16760 1790
+ 4966 64
+ 5724 16764
= 16765 1048
= 1 10761
refl 552
law 16768
subst 16767 552 132 1790 16769
subst 9712 132 552 16770 9714
* 10761 5
+ 4966 16772
+ 5724 16773
* 10761 1
= 16774 16775
= 1 5952
refl 118
law 16778
subst 16777 118 17 1790 16779
subst 2015 17 118 16780 2464
= 16774 1
+ 4985 874
+ 2747 16783
+ 64 16784
* 552 118
* 10761 5952
= 1 16787
= 16787 1
+ 5 272
* 16790 5899
+ 17 589
* 16792 16118
= 16793 1
+ 64 4985
+ 2747 874
+ 16795 16796
+ 4067 4966
+ 927 7261
+ 16798 16799
= 16800 1
+ 4985 16796
+ 64 16802
+ 4966 16799
+ 4067 16804
= 16805 11609
+ 4966 10843
+ 927 12929
= 16807 16808
spec 13948 2747 13949
spec 16809 874 16810
refl 16803
law 16812
subst 16806 16802 16784 16811 16813
+ 16798 1
= 16815 16218
spec 11719 4985 11720
spec 16816 16796 16817
subst 16801 16803 16785 16814 16818
* 5 5899
* 272 5899
+ 16820 16821
* 17 16118
* 589 16118
+ 16823 16824
= 16825 1
+ 16795 16821
+ 16798 16824
= 16828 16815
= 16824 1
+ 1273 1128
+ 7138 5724
= 16832 1
+ 2747 1128
+ 927 5724
= 16835 10843
spec 11440 117 11441
refl 16834
law 16838
subst 16836 1128 874 16837 16839
+ 1 5724
= 16832 16841
refl 16831
law 16843
subst 16842 1273 2747 11442 16844
subst 16833 16834 16796 16840 16845
* 589 8
+ 7138 1544
= 16847 16848
* 596 8
* 596 5
+ 16851 2115
= 16850 16852
all 16853
spec 74 272 1790
spec 16854 1 16855
spec 16849 117 16856
subst 16830 16831 16796 16846 16857
refl 16827
law 16859
subst 16829 16821 16796 16858 16860
+ 1 16824
= 16825 16862
= 16823 1
+ 59 4985
+ 69 4966
= 16866 13793
refl 16865
law 16868
subst 16867 59 64 12989 16869
spec 10983 1 10984
spec 72 117 16871
subst 16864 16865 16795 16870 16872
refl 16822
law 16874
subst 16863 16820 16795 16873 16875
subst 16826 16827 16797 16861 16876
* 16792 1
+ 70 1544
= 16878 16879
* 140 1
+ 331 59
= 16881 16882
all 16883
spec 80 5 1790
spec 16884 272 16885
spec 16880 5899 16886
subst 16794 16822 16797 16877 16887
subst 16794 16797 16785 16819 16888
* 16790 118
* 16792 5952
= 16891 16878
refl 16890
law 16893
subst 16892 118 5899 16196 16894
* 1 5952
= 16787 16896
spec 11074 5 11075
refl 16786
law 16899
subst 16897 552 16790 16898 16900
subst 16789 16890 16791 16895 16901
subst 16789 16791 16785 16889 16902
subst 16788 16786 16785 16903 16900
+ 2747 4985
+ 64 16905
+ 874 16906
+ 927 4966
+ 4067 16908
+ 7261 16909
= 16910 1
+ 874 16905
+ 64 16912
+ 7261 16908
+ 4067 16914
= 16915 11609
= 16914 1
+ 874 4985
+ 2747 16918
+ 7261 4966
+ 927 16920
= 16921 10843
+ 7261 1
+ 1 7261
= 16923 16924
spec 15 874 1790
spec 16925 4985 16926
refl 16919
law 16928
subst 16922 16918 16783 16927 16929
+ 7261 10843
+ 927 16923
= 16931 16932
+ 7288 8
+ 7288 1
+ 5 16935
= 16934 16936
all 16937
spec 34 874 1790
spec 16938 2747 16939
spec 16933 4985 16940
subst 16917 16919 16784 16930 16941
refl 16913
law 16943
subst 16916 16912 16784 16942 16944
+ 7261 11609
+ 4067 16923
= 16946 16947
spec 16938 64 16939
spec 16948 16905 16949
subst 16911 16913 16785 16945 16950
* 552 1
+ 4985 16952
+ 874 16953
+ 7261 16773
= 16955 16923
= 16773 1
+ 64 2747
+ 4985 16958
+ 4067 927
+ 4966 16960
= 16961 1
+ 4985 2747
+ 64 16963
+ 4966 927
+ 4067 16965
= 16966 11609
spec 13794 2747 13795
refl 16964
law 16969
subst 16967 16963 16905 16968 16970
spec 16219 2747 16220
subst 16962 16964 16906 16971 16972
= 16773 12929
= 16772 1
* 16790 1
* 16792 5
= 16977 1
+ 59 1273
+ 69 7138
= 16980 1
+ 64 1273
+ 4067 7138
= 16983 11609
refl 16982
law 16985
subst 16984 1273 2747 11442 16986
= 16980 11446
refl 16979
law 16989
subst 16988 59 64 12989 16990
subst 16981 16982 16958 16987 16991
spec 16880 1 16886
subst 16978 16979 16958 16992 16993
= 16772 64
refl 16952
law 16996
subst 16995 552 16790 16898 16997
subst 16975 16976 16958 16994 16998
refl 16953
law 17000
subst 16974 16952 16958 16999 17001
subst 16957 16959 16906 16973 17002
refl 16954
law 17004
subst 16956 16953 16906 17003 17005
+ 1 16773
= 16774 17007
+ 1128 16953
refl 17009
law 17010
subst 17008 1128 874 16837 17011
subst 16782 16954 16907 17006 17012
subst 16782 16907 16785 16951 17013
subst 16782 16785 16786 16904 17014
subst 16776 118 17 16781 17015
subst 16766 552 132 16771 17016
mp 16762 16763 17017
intro 17018
mp 16759 1790 17019
intro 17020
gen 17021
mp 121 1790 17022
intro 17023
dne 17024
mp 16754 1790 17025
intro 17026
gen 17027
mp 136 1790 17028
intro 17029
dne 17030
intro 17031
intro 17032
gen 17033
gen 17034
gen 17035
gen 17036
mp 163 16749 17037
intro 17038
+ 5862 1
= 17040 138
imp 17041 89
all 17042
imp 17043 89
+ 1131 1
= 17045 5862
imp 17046 89
all 17047
imp 17048 89
+ 5862 8
= 17050 138
spec 17047 8 1790
+ 1131 18
= 17053 5899
+ 10761 1
= 17053 17055
= 17053 1
+ 5 5925
+ 1 17058
+ 552 118
+ 10761 5952
= 1 17061
= 17061 1
+ 16790 5899
+ 16792 16118
= 17065 1
+ 1 5925
+ 5 17067
spec 32 5925 11229
+ 272 5899
+ 5 17070
+ 589 16118
+ 17 17072
= 17073 25
= 17072 1
+ 1 5862
+ 5 1131
= 17077 8
spec 11074 117 11075
refl 17076
law 17080
subst 17078 5862 5925 17079 17081
+ 596 8
+ 5 2069
= 17083 17084
all 17085
spec 34 272 1790
spec 17086 1 17087
spec 5890 117 17088
subst 17075 17076 17067 17082 17089
refl 17071
law 17091
subst 17074 17070 17067 17090 17092
+ 16792 1
+ 17 1493
= 17094 17095
spec 10873 272 10874
spec 17096 5899 17097
subst 17066 17071 17068 17093 17098
subst 17066 17068 17059 17069 17099
+ 16790 118
+ 16792 5952
= 17102 17094
refl 17101
law 17104
subst 17103 118 5899 16196 17105
+ 1 5952
= 17061 17107
refl 17060
law 17109
subst 17108 552 16790 16898 17110
subst 17063 17101 17064 17106 17111
subst 17063 17064 17059 17100 17112
subst 17062 17060 17059 17113 17110
+ 5925 13
+ 132 589
+ 17116 10924
= 17117 1
+ 1 16790
+ 117 17119
+ 5 16792
+ 132 17121
= 17122 1
+ 117 16790
+ 1 17124
+ 132 16792
+ 5 17126
= 17127 8
+ 132 25
= 17129 16701
spec 11371 5 11372
spec 17130 272 17131
refl 17125
law 17133
subst 17128 17124 17058 17132 17134
spec 5935 16790 11379
subst 17123 17125 17059 17135 17136
+ 272 13
+ 117 17138
+ 589 10924
+ 132 17140
= 17141 133
= 17140 1
+ 1 552
+ 5 10761
= 17145 8
refl 17144
law 17147
subst 17146 552 16790 16898 17148
spec 5890 5 17088
subst 17143 17144 17119 17149 17150
refl 17139
law 17152
subst 17142 17138 17119 17151 17153
+ 17116 1
+ 132 1493
= 17155 17156
+ 552 1
= 17158 11368
all 17159
spec 23 117 1790
spec 17160 272 17161
spec 17157 13 17162
subst 17118 17139 17120 17154 17163
subst 17118 17120 17059 17137 17164
+ 5925 8
+ 17116 18
= 17167 17155
refl 17166
law 17169
subst 17168 8 13 11171 17170
+ 1 18
= 17053 17172
refl 17050
law 17174
subst 17173 5862 5925 17079 17175
subst 17057 17166 17115 17171 17176
subst 17057 17115 17059 17165 17177
subst 17057 17059 17060 17114 17178
subst 17056 118 17 16781 17179
subst 17054 552 132 16771 17180
mp 17051 17052 17181
intro 17182
mp 17049 1790 17183
intro 17184
gen 17185
mp 121 1790 17186
intro 17187
dne 17188
mp 17044 1790 17189
intro 17190
gen 17191
mp 136 1790 17192
intro 17193
dne 17194
intro 17195
intro 17196
gen 17197
gen 17198
gen 17199
gen 17200
mp 150 17039 17201
intro 17202
= 5933 17
spec 3296 8 1790
+ 272 18
= 17206 1
= 17206 13
= 1 8371
subst 17209 5952 117 1790 8493
refl 117
law 17211
subst 2135 117 5952 17210 17212
+ 1 16118
+ 8371 5
= 1 17215
= 17215 1
+ 8673 5
= 17218 1
+ 5 9745
spec 32 132 11229
+ 17 552
= 17222 25
spec 5879 1 5880
refl 5934
law 17225
subst 17223 133 9745 17224 17226
+ 8673 1
+ 17 1334
= 17228 17229
spec 10873 132 10874
spec 17230 1 17231
subst 17219 5934 17220 17227 17232
subst 17219 17220 17214 17221 17233
= 17215 13
spec 5879 5 5880
refl 5953
law 17237
subst 17235 5952 16118 17236 17238
subst 17217 16723 17214 17234 17239
subst 17216 5953 17214 17240 17238
+ 132 13
+ 272 10924
= 17243 1
+ 5 8371
= 17245 8
refl 17107
law 17247
subst 17246 5952 16118 17236 17248
spec 5891 1 5892
spec 11370 5 17250
subst 17244 17107 17214 17249 17251
= 17206 1334
refl 5933
law 17254
subst 17253 8 13 11171 17255
subst 17207 17242 17214 17252 17256
subst 17207 17214 5953 17241 17257
subst 17208 5952 117 17213 17258
subst 17207 118 17 16781 17259
mp 17204 17205 17260
intro 17261
mp 3298 1790 17262
intro 17263
gen 17264
mp 121 1790 17265
intro 17266
dne 17267
mp 1319 1790 17268
intro 17269
gen 17270
mp 121 1790 17271
intro 17272
dne 17273
intro 17274
intro 17275
gen 17276
gen 17277
gen 17278
mp 131 17203 17279
intro 17280
= 13505 1
spec 111 0 1790
= 5652 1
subst 17284 5 1 1790 13509
mp 17282 17283 17285
intro 17286
intro 17287
gen 17288
gen 17289
mp 116 17281 17290
intro 17291
= 13530 198
spec 105 51 1790
= 1 6
subst 17295 198 309 13549 16516
subst 13534 309 198 17296 13532
mp 17293 17294 17297
intro 17298
gen 17299
mp 108 17292 17300
intro 17301
spec 100 1 1790
spec 3 1 1790
mp 3 17303 17304
intro 17305
gen 17306
mp 103 17302 17307
intro 17308
= 13535 1
spec 95 0 1790
mp 17310 17311 13539
intro 17312
gen 17313
mp 98 17309 17314
intro 17315
spec 90 1 1790
mp 56 17317 1958
intro 17318
gen 17319
mp 93 17316 17320
intro 17321
* 69 198
* 17 226
= 17323 17324
imp 84 17325
all 17326
* 59 0
* 1 0
* 5 17329
= 17328 17330
ind 84
* 69 0
= 17333 1
* 5 0
= 2632 70
= 1 17335
mul0 1
law 17338
refl 17329
law 17340
subst 17337 17329 0 17339 17341
refl 17335
law 17343
subst 17336 0 17329 17342 17344
= 1 2632
mul0 5
law 17347
subst 17346 17335 0 17348 17344
subst 2404 17335 17330 17345 17349
mul0 59
law 17351
subst 17334 0 17330 17350 17352
mp 17331 17332 17353
* 426 6
= 17355 1
+ 82 69
* 426 5
+ 17358 426
= 17359 1
+ 83 69
+ 14197 426
= 17362 1
+ 59 5
* 17 17364
+ 69 17
* 117 17366
= 17367 331
= 1 16092
mulS 5 1
law 17370
refl 226
law 17372
subst 17369 226 17364 17371 17373
refl 17365
law 17375
subst 17368 17364 226 17374 17376
= 1 17367
+ 69 1
* 117 17379
+ 14197 331
= 17380 17381
spec 11785 59 11786
spec 17382 5 17383
subst 17378 17365 17361 17384 17376
subst 17363 17365 17324 17377 17385
= 17359 13288
refl 17357
law 17388
subst 17387 82 83 1790 17389
subst 17360 17361 17324 17386 17390
mulS 69 1
law 17392
subst 17356 17357 17324 17391 17393
intro 17394
gen 17395
mp 17327 17354 17396
gen 17397
gen 17398
mp 87 17322 17399
intro 17400
+ 117 17
* 17402 5
= 17403 1
* 1 18
* 5 17402
= 17406 1
+ 1369 64
+ 4985 4067
= 17409 1
+ 70 64
+ 153 4067
= 17412 2570
spec 66 1 1790
spec 65 5 17414
refl 17411
law 17416
subst 17413 64 59 17415 17417
= 17409 16172
spec 65 17 17414
refl 17408
law 17421
subst 17419 1369 70 17420 17422
subst 17410 17411 77 17418 17423
* 5 118
+ 4985 59
= 17425 17426
spec 73 17 11019
spec 17427 5 17428
subst 17407 17408 77 17424 17429
* 17402 1
* 1 17402
= 17431 17432
spec 66 18 1790
spec 17433 1 17434
subst 17404 17405 77 17430 17435
gen 17436
gen 17437
gen 17438
mp 81 17401 17439
intro 17440
* 17 16297
+ 69 225
= 17442 17443
imp 72 17444
all 17445
* 5 13535
+ 59 17335
= 17447 17448
ind 72
* 17 13505
= 17451 1
= 69 1
+ 59 0
+ 69 0
= 17455 17379
refl 17454
law 17457
subst 17456 0 17335 17349 17458
= 1 17455
add0 59
law 17461
subst 17460 17454 59 17462 17458
subst 17453 17454 17448 17459 17463
= 17451 70
refl 17447
law 17466
subst 17465 13535 1 13539 17467
subst 17452 59 17448 17464 17468
mp 17449 17450 17469
* 117 16313
= 17471 1
* 17 9
* 117 16311
= 17474 1
+ 68 17
* 117 18
+ 17477 117
= 17478 1
+ 71 17
+ 426 153
+ 17481 117
= 17482 1
+ 70 17
+ 69 17484
+ 153 117
+ 426 17486
+ 426 1
= 17487 17488
mulS 17 1
law 17490
subst 16013 225 17484 17491 16015
refl 17485
law 17493
subst 17489 17484 225 17492 17494
+ 17481 1
+ 426 2570
= 17496 17497
+ 4964 5
+ 17499 1
+ 4964 8
= 17500 17501
all 17502
spec 23 69 1790
spec 17503 70 17504
spec 17498 17 17505
subst 17483 17485 17443 17495 17506
= 17478 5899
refl 17476
law 17509
subst 17508 68 71 1790 17510
subst 17479 17480 17443 17507 17511
mulS 17 8
law 17513
subst 17475 17476 17443 17512 17514
= 17471 331
refl 17442
law 17517
subst 17516 16297 9 16316 17518
subst 17472 17473 17443 17515 17519
intro 17520
gen 17521
mp 17446 17470 17522
gen 17523
gen 17524
mp 75 17441 17525
intro 17526
= 226 15057
imp 65 17528
all 17529
= 17329 48
ind 65
= 17335 1
subst 2555 48 0 2553 2557
subst 17533 0 48 17534 17339
mp 17531 17532 17535
= 16092 1
= 17366 1
+ 64 5
* 6 17
= 1 17540
spec 62 1 1790
spec 61 5 17542
refl 15057
law 17544
subst 17541 15057 17539 17543 17545
= 17366 42
refl 17364
law 17548
subst 17547 59 64 1790 17549
subst 17538 17539 15057 17546 17550
subst 17537 17364 15057 17551 17371
intro 17552
gen 17553
mp 17530 17536 17554
gen 17555
mp 67 17527 17556
intro 17557
* 6 198
+ 226 198
= 17559 17560
imp 61 17561
all 17562
+ 17329 0
= 15180 17564
ind 61
= 15184 1
+ 17335 0
= 1 17568
add0 17329
law 17570
refl 17564
law 17572
subst 17569 17564 17329 17571 17573
subst 2404 17329 17564 17574 17342
subst 17567 0 17564 17575 15188
mp 17565 17566 17576
* 173 6
= 17578 1
+ 13758 173
= 17580 1
+ 60 6
+ 69 5
+ 17583 173
= 17584 1
+ 60 5
s 17586
+ 17583 17
s 17588
= 17589 1
+ 17364 1
s 17591
+ 17366 5
s 17593
= 17594 1
+ 17364 198
+ 17366 6
= 17597 16541
refl 17596
law 17599
subst 17598 17364 226 17374 17600
= 1 17597
addS 17364 1
law 17603
subst 17602 17596 17592 17604 17600
subst 17595 17596 17560 17601 17605
= 17589 198
+ 17583 1
+ 17379 5
= 17608 17609
+ 522 1
+ 17488 5
= 17611 17612
all 17613
spec 29 59 1790
spec 17614 1 17615
spec 17610 5 17616
refl 17587
law 17618
subst 17607 17586 17591 17617 17619
subst 17590 17592 17560 17606 17620
addS 60 5
law 17622
subst 17585 17587 17560 17621 17623
= 17580 16545
subst 17625 58 60 1790 15308
subst 17581 17582 17560 17624 17626
mulS 6 1
law 17628
subst 17579 15306 17560 17627 17629
intro 17630
gen 17631
mp 17563 17577 17632
gen 17633
mp 63 17558 17634
intro 17635
* 51 198
= 17637 198
imp 56 17638
all 17639
* 51 0
= 17641 0
ind 56
mul0 51
law 17644
mp 17642 17643 17645
* 51 6
= 17647 1
+ 55 51
+ 238 51
= 17650 1
+ 55 0
s 17652
+ 238 0
s 17654
= 17655 1
s 55
= 239 198
refl 17657
law 17659
subst 17658 55 1 1790 17660
= 17655 198
add0 55
law 17663
refl 17653
law 17665
subst 17662 17652 55 17664 17666
subst 17656 17657 198 17661 17667
addS 55 0
law 17669
subst 17651 17653 198 17668 17670
mulS 51 1
law 17672
subst 17648 17649 198 17671 17673
intro 17674
gen 17675
mp 17640 17646 17676
mp 57 17636 17677
intro 17678
= 10966 1
+ 17329 1
+ 17335 5
= 17682 1
= 17682 13
refl 17681
law 17685
subst 17684 17329 0 17339 17686
subst 17683 2 1 17304 17687
mulS 1 0
law 17689
subst 17680 17681 1 17688 17690
gen 17691
mp 54 17679 17692
intro 17693
* 0 198
= 17695 0
imp 49 17696
all 17697
* 0 0
= 17699 0
ind 49
mul0 0
law 17702
mp 17700 17701 17703
* 0 6
= 17705 1
+ 48 0
+ 2554 0
= 17708 1
add0 48
law 17710
subst 17709 48 0 1790 17711
mulS 0 1
law 17713
subst 17706 17707 0 17712 17714
intro 17715
gen 17716
mp 17698 17704 17717
mp 50 17694 17718
intro 17719
= 118 25
imp 17721 6398
= 133 8
imp 17723 3016
all 17724
spec 40 17 1790
spec 17725 5 17726
spec 17722 1 17727
= 140 1
= 16598 1
spec 14 5 13531
subst 17730 13 8 17731 1790
subst 17729 42 8 17732 16634
mp 36 17728 17733
intro 17734
gen 17735
gen 17736
gen 17737
mp 47 17720 17738
intro 17739
+ 17 198
= 17741 16297
imp 17742 37
imp 38 17743
all 17744
= 13505 13535
imp 17746 109
ind 38
subst 17284 13535 1 13539 1790
subst 2496 13505 1 17749 16557
intro 17750
mp 17747 17748 17751
= 16593 9
inj 25 8
law 17754
+ 117 6
= 17756 1
subst 17757 16297 9 16316 1790
= 1 17756
addS 17 1
law 17760
refl 17741
law 17762
subst 17759 17741 16593 17761 17763
subst 16596 17741 9 17758 17764
mp 17753 17755 17765
mp 36 1790 17766
intro 17767
intro 17768
gen 17769
mp 17745 17752 17770
gen 17771
gen 17772
mp 41 17740 17773
intro 17774
+ 117 18
= 17776 1
+ 17402 5
= 17778 1
+ 10924 1
+ 17 117
+ 17781 1
= 17782 11636
spec 10873 17 10874
spec 17783 1 17784
= 17778 13
spec 5900 5 5901
refl 19
law 17788
subst 17786 18 10924 17787 17789
subst 17779 17780 31 17785 17790
= 1 17778
+ 17402 1
= 17793 11635
spec 5955 5 5956
spec 17794 1 17795
subst 17792 19 20 17796 17789
subst 17777 19 31 17791 17797
gen 17798
gen 17799
gen 17800
mp 35 17775 17801
intro 17802
+ 17 13
+ 140 17
= 1 17805
spec 5955 1 5956
spec 10872 5 17807
refl 26
law 17809
subst 17806 26 17804 17808 17810
= 17776 118
refl 20
law 17813
subst 17812 8 13 11171 17814
subst 17777 17804 26 17811 17815
subst 17779 20 26 17816 17796
gen 17817
gen 17818
gen 17819
mp 30 17803 17820
intro 17821
+ 18 198
+ 17 16297
= 17823 17824
imp 21 17825
all 17826
+ 8 0
+ 5 13535
= 17828 17829
ind 21
+ 18 0
= 17832 1
= 18 25
= 1 13505
refl 13535
law 17836
subst 17835 13535 1 13539 17837
refl 8
law 17839
subst 17834 1 13535 17838 17840
add0 8
law 17842
subst 17833 8 17829 17841 17843
mp 17830 17831 17844
+ 17402 6
= 17846 1
s 19
s 17778
= 17849 1
s 20
s 17776
= 17852 1
+ 17 9
+ 117 16311
= 17855 118
refl 17854
law 17857
subst 17856 9 16297 16319 17858
= 1 17855
addS 17 8
law 17861
subst 17860 17854 17851 17862 17858
subst 17853 17854 17824 17859 17863
= 17849 198
refl 17848
law 17866
subst 17865 19 20 1790 17867
subst 17850 17851 17824 17864 17868
addS 18 1
law 17870
subst 17847 17848 17824 17869 17871
intro 17872
gen 17873
mp 17827 17845 17874
gen 17875
gen 17876
mp 24 17822 17877
intro 17878
= 16297 13477
imp 14 17880
all 17881
= 13535 2
ind 14
+ 0 5
= 1 17885
refl 2
law 17887
subst 17886 2 1 17304 17888
subst 17282 1 2 17889 13539
mp 17883 17884 17890
s 13
= 1 13480
spec 11 1 1790
spec 10 5 17894
subst 17893 13477 17892 17895 13551
= 16311 198
refl 9
law 17898
subst 17897 8 13 1790 17899
subst 16312 17892 13477 17896 17900
subst 16553 9 13477 17901 16316
intro 17902
gen 17903
mp 17882 17891 17904
gen 17905
mp 16 17879 17906
intro 17907
+ 6 198
s 16297
= 17909 17910
imp 10 17911
all 17912
+ 198 0
= 17914 13536
ind 10
+ 6 0
= 17917 1
subst 16497 1 13535 17838 16516
add0 198
law 17920
subst 17918 198 13536 17919 17921
mp 17915 17916 17922
+ 173 6
= 17924 1
s 7
s 13483
= 17927 1
s 9
s 16311
= 17930 198
refl 17929
law 17932
subst 17931 9 16297 16319 17933
= 17927 198
refl 17926
law 17936
subst 17935 7 9 1790 17937
subst 17928 17929 17910 17934 17938
addS 6 1
law 17940
subst 17925 17926 17910 17939 17941
intro 17942
gen 17943
mp 17913 17923 17944
gen 17945
mp 12 17908 17946
intro 17947
+ 0 198
= 17949 198
imp 3 17950
all 17951
+ 0 0
= 17953 0
ind 3
add0 0
law 17956
mp 17954 17955 17957
+ 0 6
= 17959 1
s 2
s 17885
= 17962 198
refl 17961
law 17964
subst 17963 2 1 1790 17965
addS 0 1
law 17967
subst 17960 17961 198 17966 17968
intro 17969
gen 17970
mp 17952 17958 17971
mp 4 17948 17972"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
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
    (link Peanis.Theory.pa target part9.rest 11 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, ((((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → ((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((n0 = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = n0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → False) → (n1 = 0)) → False)) → False) → (n1 = (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ (((n0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = n0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((n0 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False)))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → False) → (n1 = 0))) → (n1 = (Nat.succ 0)))))) :=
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
