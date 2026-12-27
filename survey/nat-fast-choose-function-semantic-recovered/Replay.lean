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
  peanis_table% "v n6
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n8
+ 19 10
v n9
= 20 21
s 11
s 23
+ 24 2
v n1
* 23 26
s 27
= 25 28
imp 29 6
all 30
imp 31 6
v n2
* 2 28
+ 34 23
= 33 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 32 40
imp 41 6
s 33
+ 43 2
v n14
= 44 45
imp 46 6
all 47
imp 48 6
s 26
+ 50 2
* 43 10
s 52
= 51 53
imp 54 6
all 55
imp 56 6
v n4
* 2 53
+ 59 26
= 58 60
imp 61 6
all 62
imp 63 6
imp 64 6
imp 57 65
imp 66 6
* 43 26
s 68
+ 69 2
s 43
* 71 10
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 2 73
+ 78 68
= 58 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 67 86
imp 49 87
all 88
all 89
s 4
+ 91 2
v n12
s 93
* 94 26
s 95
= 92 96
imp 97 6
all 98
imp 99 6
* 2 96
+ 101 4
= 33 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 109 6
imp 90 110
imp 111 6
imp 112 6
imp 42 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
v n13
= 44 122
imp 123 6
all 124
imp 125 6
imp 126 87
all 127
all 128
s 58
+ 130 2
v n11
s 132
* 133 26
s 134
= 131 135
imp 136 6
all 137
imp 138 6
* 2 135
+ 140 58
= 33 141
imp 142 6
all 143
imp 144 6
imp 145 6
imp 139 146
imp 147 6
imp 148 6
imp 129 149
imp 150 6
imp 151 6
imp 42 152
imp 153 6
imp 154 6
all 155
imp 156 6
imp 157 6
all 158
imp 159 6
= 44 19
imp 161 6
all 162
imp 163 6
imp 164 87
all 165
all 166
s 10
+ 168 2
* 1 26
s 170
= 169 171
imp 172 6
all 173
imp 174 6
* 2 171
+ 176 10
= 33 177
imp 178 6
all 179
imp 180 6
imp 181 6
imp 175 182
imp 183 6
imp 184 6
imp 167 185
imp 186 6
imp 187 6
imp 42 188
imp 189 6
imp 190 6
all 191
imp 192 6
imp 193 6
all 194
imp 195 6
* 26 2
v n7
* 197 198
= 199 33
imp 200 6
imp 196 201
imp 202 6
imp 203 6
imp 160 204
imp 205 6
imp 206 6
imp 121 207
imp 208 6
imp 209 6
imp 22 210
imp 211 6
imp 212 6
all 213
imp 214 6
imp 215 6
all 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
all 222
imp 223 6
imp 18 224
imp 225 6
imp 13 226
imp 227 6
= 44 132
imp 229 6
all 230
imp 231 6
imp 232 87
all 233
all 234
s 21
* 236 26
s 237
= 131 238
imp 239 6
all 240
imp 241 6
* 2 238
+ 243 58
= 33 244
imp 245 6
all 246
imp 247 6
imp 248 6
imp 242 249
imp 250 6
imp 251 6
imp 235 252
imp 253 6
imp 254 6
imp 42 255
imp 256 6
imp 257 6
all 258
imp 259 6
imp 260 6
all 261
imp 262 6
s 19
+ 264 2
= 265 198
imp 266 6
all 267
imp 268 6
= 2 11
imp 269 270
+ 198 2
= 272 19
imp 273 6
all 274
imp 275 6
v n10
+ 277 10
= 278 132
v n16
= 44 280
imp 281 6
all 282
imp 283 6
imp 284 87
all 285
all 286
s 45
* 288 26
s 289
= 92 290
imp 291 6
all 292
imp 293 6
* 2 290
+ 295 4
= 33 296
imp 297 6
all 298
imp 299 6
imp 300 6
imp 294 301
imp 302 6
imp 303 6
imp 287 304
imp 305 6
imp 306 6
imp 42 307
imp 308 6
imp 309 6
all 310
imp 311 6
imp 312 6
all 313
imp 314 6
v n15
= 44 316
imp 317 6
all 318
imp 319 6
imp 320 87
all 321
all 322
s 122
* 324 26
s 325
= 131 326
imp 327 6
all 328
imp 329 6
* 2 326
+ 331 58
= 33 332
imp 333 6
all 334
imp 335 6
imp 336 6
imp 330 337
imp 338 6
imp 339 6
imp 323 340
imp 341 6
imp 342 6
imp 42 343
imp 344 6
imp 345 6
all 346
imp 347 6
imp 348 6
all 349
imp 350 6
* 197 58
= 352 33
imp 353 6
imp 196 354
imp 355 6
imp 356 6
imp 351 357
imp 358 6
imp 359 6
imp 315 360
imp 361 6
imp 362 6
imp 279 363
imp 364 6
imp 365 6
all 366
imp 367 6
imp 368 6
all 369
imp 370 6
imp 371 6
all 372
imp 373 6
imp 374 6
all 375
imp 376 6
imp 276 377
imp 378 6
imp 271 379
imp 380 6
= 58 197
imp 382 6
imp 381 383
imp 384 6
imp 385 6
imp 263 386
imp 387 6
imp 388 6
all 389
imp 390 6
imp 391 6
all 392
imp 393 6
= 44 21
imp 395 6
all 396
imp 397 6
imp 398 87
all 399
all 400
s 198
* 402 26
s 403
= 131 404
imp 405 6
all 406
imp 407 6
* 2 404
+ 409 58
= 33 410
imp 411 6
all 412
imp 413 6
imp 414 6
imp 408 415
imp 416 6
imp 417 6
imp 401 418
imp 419 6
imp 420 6
imp 42 421
imp 422 6
imp 423 6
all 424
imp 425 6
imp 426 6
all 427
imp 428 6
= 26 11
imp 430 270
+ 23 2
= 432 33
imp 433 6
all 434
imp 435 6
= 51 10
imp 437 6
all 438
imp 439 6
* 33 26
+ 441 2
= 442 10
imp 443 6
imp 440 444
imp 445 6
imp 446 6
all 447
imp 448 6
imp 436 449
imp 450 6
imp 431 451
imp 452 6
= 10 2
imp 453 454
imp 429 455
imp 394 456
imp 228 457
all 458
all 459
all 460
all 461
all 462
all 463"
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
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
= 7 17
imp 238 89
all 239
imp 240 89
imp 200 241
all 242
all 243
s 127
+ 245 1
v n5
s 247
= 246 248
imp 249 89
all 250
imp 251 89
* 245 5
+ 253 112
= 254 247
* 245 1
+ 256 17
= 257 247
imp 258 204
imp 255 259
imp 252 260
all 261
all 262
all 263
all 264
all 265
all 266
s 112
+ 268 1
= 269 247
imp 270 89
all 271
imp 272 89
* 127 112
+ 274 17
= 275 247
imp 276 89
imp 273 277
imp 278 89
= 7 247
imp 280 89
all 281
imp 282 89
* 127 5
+ 284 1
= 285 247
imp 286 89
imp 283 287
imp 288 89
= 112 5
= 17 1
imp 291 89
imp 290 292
imp 293 89
imp 289 294
imp 279 295
all 296
all 297
all 298
all 299
all 300
all 301
= 17 0
= 5 0
imp 303 304
= 231 112
imp 306 89
all 307
imp 308 89
= 7 127
imp 310 89
all 311
imp 312 89
* 112 17
+ 314 1
= 315 127
imp 316 89
imp 313 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 309 322
imp 323 89
imp 305 324
imp 325 89
imp 303 191
+ 148 1
= 328 127
imp 329 89
imp 313 330
imp 331 89
imp 332 89
all 333
imp 334 89
imp 309 335
imp 336 89
imp 327 337
imp 338 89
imp 339 104
imp 326 340
all 341
all 342
all 343
all 344
= 7 112
imp 346 89
all 347
imp 348 89
+ 69 1
= 350 112
imp 351 89
imp 349 352
imp 353 89
imp 354 326
all 355
all 356
all 357
all 358
= 169 268
imp 360 89
all 361
imp 362 89
* 268 1
+ 364 17
= 365 127
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 7 268
imp 373 89
all 374
imp 375 89
+ 364 5
= 377 127
imp 378 89
all 379
imp 380 89
imp 381 89
imp 376 382
imp 383 89
imp 384 104
imp 372 385
all 386
all 387
all 388
all 389
* 168 112
s 391
= 7 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 5
= 127 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
* 392 1
+ 406 5
= 407 127
imp 408 89
all 409
imp 410 89
imp 411 89
imp 396 412
imp 413 89
imp 405 414
all 415
all 416
all 417
all 418
* 268 127
s 420
= 169 421
imp 422 89
all 423
imp 424 89
* 1 421
+ 426 17
= 247 427
imp 428 89
all 429
imp 430 89
imp 431 89
imp 425 432
imp 433 89
= 7 421
imp 435 89
all 436
imp 437 89
+ 426 5
= 247 439
imp 440 89
all 441
imp 442 89
imp 443 89
imp 438 444
imp 445 89
imp 446 104
imp 434 447
all 448
all 449
all 450
all 451
all 452
s 51
+ 454 1
* 51 5
s 456
= 455 457
imp 458 89
all 459
imp 460 89
* 1 457
+ 462 51
= 17 463
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
= 169 0
imp 471 89
all 472
imp 473 89
* 168 5
s 475
+ 476 1
s 168
* 478 112
s 479
= 477 480
imp 481 89
all 482
imp 483 89
* 1 480
+ 485 475
= 127 486
imp 487 89
all 488
imp 489 89
imp 490 89
imp 484 491
imp 492 89
imp 405 493
imp 474 494
all 495
all 496
= 269 457
imp 498 89
all 499
imp 500 89
+ 462 112
= 17 502
imp 503 89
all 504
imp 505 89
imp 506 89
imp 501 507
imp 508 89
imp 509 89
imp 497 510
imp 511 89
imp 512 89
imp 470 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 518 89
all 519
imp 520 89
= 1 51
imp 521 522
all 523
= 231 6
imp 525 89
all 526
imp 527 89
all 528
= 377 17
imp 530 89
all 531
imp 532 89
imp 533 89
imp 376 534
imp 535 89
imp 536 89
all 537
imp 538 89
all 539
all 540
imp 414 405
all 542
all 543
all 544
all 545
imp 405 89
all 547
imp 548 89
all 549
all 550
all 551
v n6
s 553
= 169 554
imp 555 89
all 556
imp 557 89
imp 558 494
all 559
all 560
s 245
* 562 5
s 563
= 269 564
imp 565 89
all 566
imp 567 89
* 1 564
+ 569 112
= 17 570
imp 571 89
all 572
imp 573 89
imp 574 89
imp 568 575
imp 576 89
imp 577 89
imp 561 578
imp 579 89
imp 580 89
imp 470 581
imp 582 89
imp 583 89
all 584
imp 585 89
imp 586 89
all 587
imp 588 89
v n7
= 169 590
imp 591 89
all 592
imp 593 89
imp 594 494
all 595
all 596
* 248 5
s 598
= 269 599
imp 600 89
all 601
imp 602 89
* 1 599
+ 604 112
= 17 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 603 610
imp 611 89
imp 612 89
imp 597 613
imp 614 89
imp 615 89
imp 470 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 621 89
all 622
imp 623 89
* 168 1
= 5 625
imp 626 89
imp 624 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 589 632
all 633
all 634
= 231 17
imp 636 89
all 637
imp 638 89
= 231 69
imp 640 89
all 641
imp 642 89
imp 235 643
imp 639 644
all 645
all 646
= 169 553
imp 648 89
all 649
imp 650 89
imp 651 494
all 652
all 653
s 253
= 269 655
imp 656 89
all 657
imp 658 89
* 1 655
+ 660 112
= 17 661
imp 662 89
all 663
imp 664 89
imp 665 89
imp 659 666
imp 667 89
imp 668 89
imp 654 669
imp 670 89
imp 671 89
imp 470 672
imp 673 89
imp 674 89
all 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 680 235
all 681
all 682
= 246 599
imp 684 89
all 685
imp 686 89
+ 604 127
= 17 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 89
imp 597 696
imp 697 89
imp 698 89
imp 470 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 704 89
all 705
imp 706 89
imp 624 104
imp 707 708
all 709
all 710
all 711
imp 186 89
imp 713 204
all 714
all 715
imp 470 89
imp 497 717
imp 718 89
imp 719 89
imp 470 720
imp 721 89
imp 722 89
all 723
imp 724 89
imp 725 89
all 726
imp 727 89
* 112 1
= 729 17
imp 730 89
all 731
imp 732 89
= 729 69
imp 734 89
all 735
imp 736 89
imp 733 737
all 738
all 739
all 740
imp 173 108
all 742
all 743
= 25 69
imp 745 89
all 746
imp 747 89
imp 235 748
all 749
all 750
= 8 112
imp 752 89
all 753
imp 754 89
= 59 17
imp 756 89
all 757
imp 758 89
imp 755 759
imp 235 760
all 761
imp 121 89
imp 762 763
imp 764 89
imp 765 89
imp 235 766
imp 767 89
imp 768 89
all 769
imp 770 89
all 771
all 772
* 5 5
* 5 774
s 775
= 58 776
imp 777 89
all 778
imp 779 89
imp 235 780
all 781
* 314 59
* 148 70
= 783 784
all 785
all 786
all 787
all 788
= 231 127
imp 790 89
all 791
imp 792 89
= 8 127
imp 794 89
all 795
imp 796 89
= 59 247
imp 798 89
all 799
imp 800 89
imp 797 801
imp 235 802
all 803
= 25 112
imp 805 89
all 806
imp 807 89
* 168 247
s 809
* 810 5
* 268 247
s 812
* 813 1
s 814
= 811 815
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
imp 241 822
imp 808 823
imp 804 824
imp 793 825
all 826
all 827
all 828
all 829
s 70
* 5 831
+ 832 1
* 17 833
s 834
s 69
* 836 831
= 835 837
all 838
all 839
all 840
= 59 112
imp 842 89
all 843
imp 844 89
imp 204 845
imp 235 846
all 847
* 6 127
s 849
* 850 1
* 421 17
s 852
= 851 853
imp 854 89
all 855
imp 856 89
imp 349 857
all 858
imp 859 89
all 860
imp 861 89
imp 848 862
imp 639 863
all 864
all 865
s 364
+ 314 5
* 867 868
+ 17 869
* 1 868
+ 871 17
* 872 268
+ 873 5
= 870 874
all 875
all 876
all 877
all 878
* 421 1
= 880 5
imp 881 89
all 882
imp 883 89
+ 247 5
= 885 427
imp 886 89
all 887
imp 888 89
imp 889 89
imp 425 890
imp 891 89
imp 884 892
imp 434 893
all 894
all 895
all 896
all 897
all 898
= 59 127
imp 900 89
all 901
imp 902 89
imp 755 903
imp 235 904
all 905
= 5 427
imp 907 89
all 908
imp 909 89
imp 910 89
imp 425 911
imp 912 89
= 169 247
imp 914 89
all 915
imp 916 89
* 168 553
s 918
= 7 919
imp 920 89
all 921
imp 922 89
* 1 919
+ 924 5
= 590 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 923 930
imp 931 89
= 112 925
imp 933 89
all 934
imp 935 89
imp 936 89
imp 923 937
imp 938 89
imp 932 939
imp 917 940
all 941
all 942
imp 943 89
imp 913 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 755 949
imp 906 950
imp 309 951
all 952
all 953
all 954
all 955
imp 405 797
all 957
all 958
all 959
all 960
= 128 5
imp 962 89
all 963
imp 964 89
* 168 127
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 112 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 932 980
imp 917 981
all 982
all 983
imp 984 89
all 985
imp 986 89
imp 965 987
imp 762 988
imp 235 989
all 990
all 991
all 992
all 993
* 168 590
s 995
= 7 996
imp 997 89
all 998
imp 999 89
v n8
* 1 996
+ 1002 5
= 1001 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1000 1008
imp 1009 89
imp 1010 405
imp 651 1011
all 1012
all 1013
imp 1014 89
imp 668 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
all 1023
all 1024
all 1025
all 1026
* 168 1001
s 1028
= 7 1029
imp 1030 89
all 1031
imp 1032 89
v n9
* 1 1029
+ 1035 5
= 1034 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1033 1041
imp 1042 89
imp 1043 932
imp 917 1044
all 1045
all 1046
= 169 112
imp 1048 89
all 1049
imp 1050 89
= 247 973
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 971 1056
imp 1057 89
imp 1058 932
imp 1051 1059
imp 1047 1060
all 1061
all 1062
all 1063
all 1064
all 1065
all 1066
all 1067
* 245 112
s 1069
+ 1070 1
= 1071 564
imp 1072 89
all 1073
imp 1074 89
+ 569 1069
= 17 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1075 1081
imp 1082 89
imp 1083 89
imp 561 1084
imp 1085 89
imp 1086 89
imp 470 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 680 1095
all 1096
all 1097
imp 680 89
all 1099
imp 1100 89
all 1101
s 590
+ 1103 1
= 1104 553
imp 1105 89
all 1106
imp 1107 89
= 127 0
imp 1108 1109
+ 553 1
= 1111 590
imp 1112 89
all 1113
imp 1114 89
+ 1034 112
v n10
= 1116 1117
v n15
= 169 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 494
all 1124
all 1125
+ 248 1
v n13
s 1128
* 1129 5
s 1130
= 1127 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 247
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1126 1145
imp 1146 89
imp 1147 89
imp 470 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
v n14
= 169 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 494
all 1162
all 1163
v n12
s 1165
* 1166 5
s 1167
= 246 1168
imp 1169 89
all 1170
imp 1171 89
* 1 1168
+ 1173 127
= 17 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1172 1179
imp 1180 89
imp 1181 89
imp 1164 1182
imp 1183 89
imp 1184 89
imp 470 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
= 169 1001
imp 1194 89
all 1195
imp 1196 89
imp 1197 494
all 1198
all 1199
* 554 5
s 1201
= 269 1202
imp 1203 89
all 1204
imp 1205 89
* 1 1202
+ 1207 112
= 17 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1206 1213
imp 1214 89
imp 1215 89
imp 1200 1216
imp 1217 89
imp 1218 89
imp 470 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
* 59 1001
= 1228 17
imp 1229 89
imp 1227 1230
imp 1231 89
imp 1232 89
imp 1193 1233
imp 1234 89
imp 1235 89
imp 1156 1236
imp 1237 89
imp 1238 89
imp 1118 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1115 1253
imp 1254 89
imp 1110 1255
imp 1256 89
+ 247 112
= 1258 553
v n11
= 169 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 494
all 1265
all 1266
s 1034
* 1268 5
s 1269
= 1127 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 247
= 17 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
imp 1283 89
imp 1267 1284
imp 1285 89
imp 1286 89
imp 470 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
= 169 1117
imp 1296 89
all 1297
imp 1298 89
imp 1299 494
all 1300
all 1301
s 1001
* 1303 5
s 1304
= 246 1305
imp 1306 89
all 1307
imp 1308 89
* 1 1305
+ 1310 127
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1309 1316
imp 1317 89
imp 1318 89
imp 1302 1319
imp 1320 89
imp 1321 89
imp 470 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
* 59 127
= 1331 17
imp 1227 1332
imp 1330 1333
imp 1295 1334
imp 1259 1335
imp 1257 1336
all 1337
all 1338
all 1339
all 1340
all 1341
all 1342
all 1343
= 269 17
imp 1345 89
all 1346
imp 1347 89
imp 1348 191
imp 1332 89
imp 1227 1350
imp 1351 89
imp 1352 89
imp 1330 1353
imp 1354 89
imp 1355 89
imp 1295 1356
imp 1357 89
imp 1358 89
imp 1259 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 808 1373
imp 1374 89
imp 1349 1375
imp 1376 89
imp 1377 191
imp 1348 1378
all 1379
all 1380
all 1381
= 246 112
imp 1383 89
all 1384
imp 1385 89
imp 1386 304
= 113 127
imp 1388 89
all 1389
imp 1390 89
+ 553 112
= 1392 590
= 169 1165
imp 1394 89
all 1395
imp 1396 89
imp 1397 494
all 1398
all 1399
s 1117
* 1401 5
s 1402
= 1127 1403
imp 1404 89
all 1405
imp 1406 89
* 1 1403
+ 1408 247
= 17 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1407 1414
imp 1415 89
imp 1416 89
imp 1400 1417
imp 1418 89
imp 1419 89
imp 470 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
= 246 1270
imp 1429 89
all 1430
imp 1431 89
+ 1275 127
= 17 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1432 1438
imp 1439 89
imp 1440 89
imp 1267 1441
imp 1442 89
imp 1443 89
imp 470 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
* 59 247
= 1453 17
imp 1454 89
imp 1227 1455
imp 1456 89
imp 1457 89
imp 1452 1458
imp 1459 89
imp 1460 89
imp 1428 1461
imp 1462 89
imp 1463 89
imp 1393 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1391 1478
imp 1479 89
imp 1387 1480
imp 1481 89
imp 1386 191
imp 1452 1353
imp 1484 89
imp 1485 89
imp 1428 1486
imp 1487 89
imp 1488 89
imp 1393 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1391 1503
imp 1504 89
imp 1483 1505
imp 1506 89
imp 1507 104
imp 1482 1508
all 1509
all 1510
all 1511
all 1512
imp 1108 191
imp 1193 1353
imp 1515 89
imp 1516 89
imp 1156 1517
imp 1518 89
imp 1519 89
imp 1118 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1115 1534
imp 1535 89
imp 1514 1536
imp 1537 89
= 127 59
imp 1539 89
imp 1538 1540
imp 1541 89
imp 1542 89
imp 1330 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
= 246 1202
imp 1552 89
all 1553
imp 1554 89
+ 1207 127
= 17 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1555 1561
imp 1562 89
imp 1563 89
imp 1200 1564
imp 1565 89
imp 1566 89
imp 470 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
= 1127 127
imp 1576 89
all 1577
imp 1578 89
imp 1579 191
= 128 247
imp 1581 89
all 1582
imp 1583 89
+ 590 112
= 1585 1001
= 169 1128
imp 1587 89
all 1588
imp 1589 89
imp 1590 494
all 1591
all 1592
s 1260
* 1594 5
s 1595
= 1127 1596
imp 1597 89
all 1598
imp 1599 89
* 1 1596
+ 1601 247
= 17 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1600 1607
imp 1608 89
imp 1609 89
imp 1593 1610
imp 1611 89
imp 1612 89
imp 470 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
= 246 1403
imp 1622 89
all 1623
imp 1624 89
+ 1408 127
= 17 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1625 1631
imp 1632 89
imp 1633 89
imp 1400 1634
imp 1635 89
imp 1636 89
imp 470 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 1353
imp 1646 89
imp 1647 89
imp 1621 1648
imp 1649 89
imp 1650 89
imp 1586 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1584 1665
imp 1666 89
imp 1580 1667
imp 1668 89
= 17 59
imp 1669 1670
imp 1575 1671
imp 1551 1672
all 1673
all 1674
all 1675
all 1676
all 1677
imp 304 191
imp 354 89
all 1680
imp 1681 89
imp 639 1682
imp 1683 89
imp 1679 1684
imp 1685 89
= 112 0
imp 304 1687
* 17 127
+ 1689 1
= 1690 112
imp 1691 89
imp 349 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 639 1697
imp 1698 89
imp 1688 1699
imp 1700 89
imp 303 1109
* 112 247
+ 1703 1
= 1704 127
imp 1705 89
imp 313 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 309 1711
imp 1712 89
imp 1702 1713
imp 1714 89
= 127 1
imp 339 1716
imp 1715 1717
imp 1687 304
= 147 247
imp 1720 89
imp 283 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 793 1726
imp 1727 89
imp 1719 1728
imp 1729 89
imp 1687 191
imp 289 89
all 1732
imp 1733 89
imp 793 1734
imp 1735 89
imp 1731 1736
imp 1737 89
imp 1738 104
imp 1730 1739
all 1740
= 315 553
imp 1742 89
imp 313 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 309 1748
imp 1749 89
imp 305 1750
imp 1751 89
= 328 553
imp 1753 89
imp 313 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 309 1759
imp 1760 89
imp 327 1761
imp 1762 89
imp 1763 104
imp 1752 1764
all 1765
all 1766
hyp
spec 344 17 1768
spec 1767 5 1769
spec 1741 112 1770
spec 1718 1 1771
* 5 112
+ 1773 0
= 1774 17
imp 1775 89
imp 639 1776
imp 1777 89
imp 1694 1715
imp 332 1730
all 1780
= 350 247
imp 1782 89
imp 349 1783
imp 1784 89
imp 1785 1752
all 1786
all 1787
spec 358 17 1768
spec 1788 5 1789
spec 1781 112 1790
spec 1779 0 1791
= 169 1034
imp 1793 89
all 1794
imp 1795 89
imp 1796 494
all 1797
all 1798
* 1103 5
s 1800
= 246 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 127
= 17 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
imp 1814 89
imp 1799 1815
imp 1816 89
imp 1817 89
imp 470 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
= 269 1305
imp 1827 89
all 1828
imp 1829 89
+ 1310 112
= 17 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1830 1836
imp 1837 89
imp 1838 89
imp 1302 1839
imp 1840 89
imp 1841 89
imp 470 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 235
spec 682 127 1768
spec 1851 5 1852
mp 1826 1853 1768
mp 639 1768 1854
+ 1689 0
= 1856 1
= 1 112
+ 554 1
= 1859 247
imp 1860 89
all 1861
imp 1862 89
imp 1863 1687
+ 247 1
= 1865 553
imp 1866 89
all 1867
imp 1868 89
+ 1001 112
= 1870 1034
= 1127 1168
imp 1872 89
all 1873
imp 1874 89
+ 1173 247
= 17 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1875 1881
imp 1882 89
imp 1883 89
imp 1164 1884
imp 1885 89
imp 1886 89
imp 470 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
= 246 1596
imp 1896 89
all 1897
imp 1898 89
+ 1601 127
= 17 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1899 1905
imp 1906 89
imp 1907 89
imp 1593 1908
imp 1909 89
imp 1910 89
imp 470 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
* 59 590
= 1920 17
imp 1921 89
imp 1227 1922
imp 1923 89
imp 1924 89
imp 1919 1925
imp 1926 89
imp 1927 89
imp 1895 1928
imp 1929 89
imp 1930 89
imp 1871 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1869 1945
imp 1946 89
imp 1864 1947
imp 1948 89
+ 1303 1
= 1950 590
imp 1951 89
all 1952
imp 1953 89
imp 1954 191
+ 590 1
= 1956 1001
imp 1957 89
all 1958
imp 1959 89
+ 1117 112
= 1961 1260
v n16
= 169 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 494
all 1968
all 1969
s 1157
* 1971 5
s 1972
= 1127 1973
imp 1974 89
all 1975
imp 1976 89
* 1 1973
+ 1978 247
= 17 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1977 1984
imp 1985 89
imp 1986 89
imp 1970 1987
imp 1988 89
imp 1989 89
imp 470 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
= 246 1131
imp 1999 89
all 2000
imp 2001 89
+ 1136 127
= 17 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
imp 2010 89
imp 1126 2011
imp 2012 89
imp 2013 89
imp 470 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 1353
imp 2023 89
imp 2024 89
imp 1998 2025
imp 2026 89
imp 2027 89
imp 1962 2028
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
imp 1960 2042
imp 2043 89
imp 1955 2044
imp 2045 89
imp 2046 1540
imp 2047 89
imp 2048 89
imp 1452 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
+ 1268 1
= 2058 1001
imp 2059 89
all 2060
imp 2061 89
imp 2062 191
+ 1001 1
= 2064 1034
imp 2065 89
all 2066
imp 2067 89
+ 1260 112
= 2069 1165
v n17
= 169 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 494
all 2076
all 2077
s 1119
* 2079 5
s 2080
= 1127 2081
imp 2082 89
all 2083
imp 2084 89
* 1 2081
+ 2086 247
= 17 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
imp 2094 89
imp 2078 2095
imp 2096 89
imp 2097 89
imp 470 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
= 246 1973
imp 2107 89
all 2108
imp 2109 89
+ 1978 127
= 17 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2110 2116
imp 2117 89
imp 2118 89
imp 1970 2119
imp 2120 89
imp 2121 89
imp 470 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 1353
imp 2131 89
imp 2132 89
imp 2106 2133
imp 2134 89
imp 2135 89
imp 2070 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2068 2150
imp 2151 89
imp 2063 2152
imp 2153 89
= 247 59
imp 2155 89
imp 2154 2156
imp 2157 89
imp 2158 89
imp 1645 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
= 1127 1305
imp 2168 89
all 2169
imp 2170 89
+ 1310 247
= 17 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2171 2177
imp 2178 89
imp 2179 89
imp 1302 2180
imp 2181 89
imp 2182 89
imp 470 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
= 112 70
imp 1538 2192
imp 2191 2193
imp 2167 2194
+ 1401 1
= 2196 1034
imp 2197 89
all 2198
imp 2199 89
imp 2200 191
+ 1034 1
= 2202 1117
imp 2203 89
all 2204
imp 2205 89
+ 1165 112
= 2207 1128
v n18
= 169 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 494
all 2214
all 2215
s 1963
* 2217 5
s 2218
= 1127 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 247
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
imp 2232 89
imp 2216 2233
imp 2234 89
imp 2235 89
imp 470 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
= 246 2081
imp 2245 89
all 2246
imp 2247 89
+ 2086 127
= 17 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2248 2254
imp 2255 89
imp 2256 89
imp 2078 2257
imp 2258 89
imp 2259 89
imp 470 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 1353
imp 2269 89
imp 2270 89
imp 2244 2271
imp 2272 89
imp 2273 89
imp 2208 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2206 2288
imp 2289 89
imp 2201 2290
imp 2291 89
= 553 59
imp 2293 89
imp 2292 2294
imp 2295 89
imp 2296 89
imp 1919 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2046 1539
imp 1452 2306
imp 2305 2307
all 2308
+ 1594 1
= 2310 1117
imp 2311 89
all 2312
imp 2313 89
imp 2314 191
+ 1117 1
= 2316 1260
imp 2317 89
all 2318
imp 2319 89
+ 1128 112
= 2321 1157
v n19
= 169 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 494
all 2328
all 2329
s 2071
* 2331 5
s 2332
= 1127 2333
imp 2334 89
all 2335
imp 2336 89
* 1 2333
+ 2338 247
= 17 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2337 2344
imp 2345 89
imp 2346 89
imp 2330 2347
imp 2348 89
imp 2349 89
imp 470 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
= 246 2219
imp 2359 89
all 2360
imp 2361 89
+ 2224 127
= 17 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2362 2368
imp 2369 89
imp 2370 89
imp 2216 2371
imp 2372 89
imp 2373 89
imp 470 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 1353
imp 2383 89
imp 2384 89
imp 2358 2385
imp 2386 89
imp 2387 89
imp 2322 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2320 2402
imp 2403 89
imp 2315 2404
imp 2405 89
imp 2406 1540
imp 2407 89
imp 2408 89
imp 1193 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2154 1670
imp 1645 2418
imp 2417 2419
all 2420
all 2421
+ 1166 1
= 2423 553
imp 2424 89
all 2425
imp 2426 89
imp 2427 191
= 1111 1165
imp 2429 89
all 2430
imp 2431 89
= 1116 1119
v n20
= 169 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 494
all 2439
all 2440
s 2209
* 2442 5
s 2443
= 1127 2444
imp 2445 89
all 2446
imp 2447 89
* 1 2444
+ 2449 247
= 17 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2448 2455
imp 2456 89
imp 2457 89
imp 2441 2458
imp 2459 89
imp 2460 89
imp 470 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 1517
imp 2470 89
imp 2471 89
imp 2433 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2432 2486
imp 2487 89
imp 2428 2488
imp 2489 89
imp 2490 1540
imp 2491 89
imp 2492 89
imp 1330 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
= 2196 127
imp 2502 89
all 2503
imp 2504 89
imp 2505 191
= 128 1117
imp 2507 89
all 2508
imp 2509 89
= 1585 1128
imp 2244 1648
imp 2512 89
imp 2513 89
imp 2511 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2510 2528
imp 2529 89
imp 2506 2530
imp 2531 89
imp 2532 1670
imp 1575 2533
imp 2501 2534
all 2535
all 2536
all 2537
spec 1677 247 1768
spec 2538 127 2539
spec 2422 17 2540
spec 2309 5 2541
spec 2195 112 2542
mp 2057 2543 1768
mp 1826 2544 1768
mp 1949 2545 1768
refl 17
law 2547
subst 1858 17 1773 2546 2548
add0 1773
law 2550
subst 1857 1773 17 2549 2551
mp 1775 1855 2552
intro 2553
mp 1778 1792 2554
mp 1701 1772 2555
mp 1686 2556 1768
intro 2557
intro 2558
intro 2559
intro 2560
gen 2561
gen 2562
gen 2563
gen 2564
gen 2565
gen 2566
intro 2567
= 112 69
= 127 314
= 247 1
= 64 274
= 1 17
= 1859 1305
imp 2574 89
all 2575
imp 2576 89
+ 1310 553
= 17 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2577 2583
imp 2584 89
imp 2585 89
imp 1302 2586
imp 2587 89
imp 2588 89
imp 470 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
= 269 1270
imp 2598 89
all 2599
imp 2600 89
+ 1275 112
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
imp 1267 2610
imp 2611 89
imp 2612 89
imp 470 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 291
imp 1295 2622
= 269 1403
imp 2624 89
all 2625
imp 2626 89
+ 1408 112
= 17 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2627 2633
imp 2634 89
imp 2635 89
imp 1400 2636
imp 2637 89
imp 2638 89
imp 470 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 104
imp 1645 2648
all 2649
spec 711 247 1768
spec 2650 5 2651
spec 2623 112 2652
mp 1330 2653 1768
mp 2597 2654 1768
refl 5
law 2656
subst 2573 5 112 2655 2657
* 127 1
= 2659 274
= 1 5
imp 1108 303
* 59 553
= 2663 17
imp 2664 89
imp 1227 2665
imp 2666 89
imp 2667 89
imp 1193 2668
imp 2669 89
imp 2670 89
imp 1156 2671
imp 2672 89
imp 2673 89
imp 1118 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 1115 2688
imp 2689 89
imp 2662 2690
imp 2691 89
imp 1954 304
imp 2022 1458
imp 2694 89
imp 2695 89
imp 1998 2696
imp 2697 89
imp 2698 89
imp 1962 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 1960 2713
imp 2714 89
imp 2693 2715
imp 2716 89
imp 2046 104
imp 2717 2718
imp 2062 304
imp 2130 1458
imp 2721 89
imp 2722 89
imp 2106 2723
imp 2724 89
imp 2725 89
imp 2070 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2068 2740
imp 2741 89
imp 2720 2742
imp 2743 89
imp 2154 104
imp 2744 2745
all 2746
= 2196 112
imp 2748 89
all 2749
imp 2750 89
imp 2751 304
= 113 1117
imp 2753 89
all 2754
imp 2755 89
= 1392 1128
imp 2244 1461
imp 2758 89
imp 2759 89
imp 2757 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2756 2774
imp 2775 89
imp 2752 2776
imp 2777 89
imp 2751 191
imp 2244 1486
imp 2780 89
imp 2781 89
imp 2757 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2756 2796
imp 2797 89
imp 2779 2798
imp 2799 89
imp 2800 104
imp 2778 2801
all 2802
all 2803
spec 1512 553 1768
spec 2804 247 2805
spec 2747 1 2806
spec 2719 17 2807
mp 1538 2808 1768
mp 2692 2809 1768
refl 1
law 2811
subst 2661 1 17 2810 2812
refl 314
law 2814
subst 2660 17 1 2813 2815
subst 2572 112 5 2658 2816
subst 2571 59 314 2817 1768
intro 2818
mp 1539 1768 1768
intro 2820
intro 2821
mp 1541 1768 2822
intro 2823
dne 2824
mp 1539 2819 2825
intro 2826
mp 1538 1768 1768
intro 2828
intro 2829
mp 1541 1768 2830
intro 2831
dne 2832
mp 1538 2827 2833
intro 2834
mp 1542 1768 1768
intro 2836
intro 2837
mp 1544 1768 2838
intro 2839
dne 2840
mp 1542 2835 2841
intro 2842
mp 1330 1768 1768
intro 2844
intro 2845
mp 1544 1768 2846
intro 2847
dne 2848
mp 1330 2843 2849
intro 2850
mp 1545 2851 1768
mp 2570 1768 2852
intro 2853
gen 2854
mp 1547 1768 2855
intro 2856
dne 2857
mp 2569 1768 2858
intro 2859
gen 2860
mp 1550 1768 2861
intro 2862
dne 2863
intro 2864
intro 2865
intro 2866
gen 2867
gen 2868
gen 2869
gen 2870
gen 2871
mp 1678 2568 2872
intro 2873
imp 1386 89
= 1127 5
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
= 8 247
imp 2881 89
all 2882
imp 2883 89
imp 2880 2884
spec 715 112 1768
spec 2885 17 2886
mp 2875 2887 1768
imp 1850 89
all 2889
spec 1101 127 1768
= 112 17
= 127 112
imp 1227 89
all 2894
spec 1101 17 1768
= 247 127
= 69 193
imp 2898 89
all 2899
= 59 0
imp 2901 89
spec 198 59 1768
= 0 59
= 0 1
imp 2905 89
imp 235 2906
spec 189 0 1768
spec 2907 59 2908
= 231 148
imp 2910 89
all 2911
imp 2912 89
imp 235 2913
imp 309 2914
spec 646 5 1768
spec 2915 1 2916
imp 2647 235
spec 682 553 1768
spec 2918 5 2919
mp 1452 2920 1768
mp 639 2917 2921
= 269 1801
imp 2923 89
all 2924
imp 2925 89
+ 1806 112
= 17 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2926 2932
imp 2933 89
imp 2934 89
imp 1799 2935
imp 2936 89
imp 2937 89
imp 470 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 235
spec 682 112 1768
spec 2947 1 2948
mp 1227 2949 1768
mp 235 2922 2950
mp 643 2909 2951
= 1 69
refl 59
law 2954
subst 2953 59 0 1768 2955
mp 2904 2952 2956
intro 2957
mp 2902 2903 2958
= 553 247
* 553 193
* 247 193
= 2961 2962
* 590 193
= 2964 2961
= 590 553
imp 2965 2966
* 1001 193
= 2968 221
= 1001 5
imp 2969 2970
all 2971
spec 229 553 1768
spec 2972 247 2973
spec 2967 1 2974
* 590 1
* 553 1
= 2976 2977
* 590 314
= 2979 1
* 69 553
* 247 69
* 314 590
= 2983 1
* 69 247
* 314 553
= 2986 1
* 17 247
* 5 2988
* 553 314
= 1 2990
= 2990 1
* 5 17
* 247 2993
* 17 112
* 553 2995
= 2996 1
* 247 17
* 5 2998
* 553 112
* 17 3000
= 3001 70
* 1 553
= 2977 3003
spec 66 247 1768
spec 3004 17 3005
refl 2999
law 3007
subst 3002 2998 2988 3006 3008
* 5 247
* 3010 17
* 17 553
* 3012 1
* 17 2977
= 3013 3014
* 148 1
* 112 59
= 3016 3017
all 3018
spec 86 5 1768
spec 3019 247 3020
spec 3015 17 3021
* 247 5
* 3023 17
* 553 17
* 3025 112
* 1 112
= 3026 3027
spec 3004 5 3005
refl 3024
law 3030
subst 3028 3023 3010 3029 3031
= 1 3026
* 3025 1
* 553 70
= 3034 3035
* 590 5
* 3037 1
* 590 59
= 3038 3039
all 3040
spec 86 247 1768
spec 3041 5 3042
spec 3036 17 3043
subst 3033 3024 2994 3044 3031
subst 2997 3024 3011 3032 3045
subst 2997 3011 2999 3022 3046
subst 2997 2999 2989 3009 3047
= 2990 2977
= 729 3027
spec 66 17 1768
spec 3050 5 3051
refl 2982
law 3053
subst 3049 69 2993 3052 3054
subst 2992 2994 2989 3048 3055
subst 2991 2982 2989 3056 3054
* 2993 247
* 2995 1
* 17 729
= 3059 3060
spec 3019 17 3020
spec 3061 247 3062
= 2986 3003
refl 2985
law 3065
subst 3064 69 2993 3052 3066
subst 2987 3058 2989 3063 3067
subst 2987 2989 2982 3057 3068
= 1 2986
= 1859 1596
imp 3071 89
all 3072
imp 3073 89
+ 1601 553
= 17 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3074 3080
imp 3081 89
imp 3082 89
imp 1593 3083
imp 3084 89
imp 3085 89
imp 470 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
+ 590 127
= 3095 1001
= 247 0
imp 2062 3097
* 59 1034
= 3099 17
imp 3100 89
imp 1227 3101
imp 3102 89
imp 3103 89
imp 2130 3104
imp 3105 89
imp 3106 89
imp 2106 3107
imp 3108 89
imp 3109 89
imp 2070 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 2068 3124
imp 3125 89
imp 3098 3126
imp 3127 89
= 553 0
imp 2200 3129
* 59 1117
= 3131 17
imp 3132 89
imp 1227 3133
imp 3134 89
imp 3135 89
imp 2268 3136
imp 3137 89
imp 3138 89
imp 2244 3139
imp 3140 89
imp 3141 89
imp 2208 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 2206 3156
imp 3157 89
imp 3130 3158
imp 3159 89
+ 1001 247
= 3161 1034
= 1104 1168
imp 3163 89
all 3164
imp 3165 89
+ 1173 590
= 17 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 3166 3172
imp 3173 89
imp 3174 89
imp 1164 3175
imp 3176 89
imp 3177 89
imp 470 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
* 729 553
= 3187 127
imp 1850 3188
imp 3094 3189
imp 3186 3190
imp 3162 3191
imp 3160 3192
= 590 0
imp 2314 3194
* 59 1260
= 3196 17
imp 3197 89
imp 1227 3198
imp 3199 89
imp 3200 89
imp 2382 3201
imp 3202 89
imp 3203 89
imp 2358 3204
imp 3205 89
imp 3206 89
imp 2322 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 2320 3221
imp 3222 89
imp 3195 3223
imp 3224 89
+ 1034 553
= 3226 1117
= 1950 1131
imp 3228 89
all 3229
imp 3230 89
+ 1136 1001
= 17 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3231 3237
imp 3238 89
imp 3239 89
imp 1126 3240
imp 3241 89
imp 3242 89
imp 470 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
= 1920 247
imp 2621 3252
imp 1193 3253
imp 3251 3254
imp 3227 3255
imp 3225 3256
all 3257
= 2423 1260
imp 3259 89
all 3260
imp 3261 89
= 1001 0
imp 3262 3263
+ 1260 1
= 3265 1165
imp 3266 89
all 3267
imp 3268 89
+ 1157 112
= 3270 1119
= 246 2333
imp 3272 89
all 3273
imp 3274 89
+ 2338 127
= 17 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3275 3281
imp 3282 89
imp 3283 89
imp 2330 3284
imp 3285 89
imp 3286 89
imp 470 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
* 59 1165
= 3296 17
imp 3297 89
imp 1227 3298
imp 3299 89
imp 3300 89
imp 3295 3301
imp 3302 89
imp 3303 89
imp 2469 3304
imp 3305 89
imp 3306 89
imp 3271 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3269 3321
imp 3322 89
imp 3264 3323
imp 3324 89
+ 1117 590
= 3326 1260
imp 2647 1229
imp 2022 3328
imp 1998 3329
imp 3327 3330
imp 3325 3331
all 3332
all 3333
+ 1129 1
= 3335 1165
imp 3336 89
all 3337
imp 3338 89
= 1034 0
imp 3339 3340
+ 1165 1
= 3342 1128
imp 3343 89
all 3344
imp 3345 89
+ 1119 112
= 3347 1963
v n21
= 169 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 494
all 3354
all 3355
s 2323
* 3357 5
s 3358
= 1127 3359
imp 3360 89
all 3361
imp 3362 89
* 1 3359
+ 3364 247
= 17 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3363 3370
imp 3371 89
imp 3372 89
imp 3356 3373
imp 3374 89
imp 3375 89
imp 470 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
= 246 2444
imp 3385 89
all 3386
imp 3387 89
+ 2449 127
= 17 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3388 3394
imp 3395 89
imp 3396 89
imp 2441 3397
imp 3398 89
imp 3399 89
imp 470 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
* 59 1128
= 3409 17
imp 3410 89
imp 1227 3411
imp 3412 89
imp 3413 89
imp 3408 3414
imp 3415 89
imp 3416 89
imp 3384 3417
imp 3418 89
imp 3419 89
imp 3348 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3346 3434
imp 3435 89
imp 3341 3436
imp 3437 89
imp 1227 3100
imp 2130 3439
imp 2106 3440
imp 2070 3441
imp 3438 3442
all 3443
all 3444
all 3445
+ 1971 1
= 3447 1128
imp 3448 89
all 3449
imp 3450 89
imp 3451 1109
+ 1128 1
= 3453 1157
imp 3454 89
all 3455
imp 3456 89
+ 1963 112
= 3458 2071
v n22
= 169 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 494
all 3465
all 3466
s 2434
* 3468 5
s 3469
= 1127 3470
imp 3471 89
all 3472
imp 3473 89
* 1 3470
+ 3475 247
= 17 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 3474 3481
imp 3482 89
imp 3483 89
imp 3467 3484
imp 3485 89
imp 3486 89
imp 470 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
= 246 3359
imp 3496 89
all 3497
imp 3498 89
+ 3364 127
= 17 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3499 3505
imp 3506 89
imp 3507 89
imp 3356 3508
imp 3509 89
imp 3510 89
imp 470 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 1233
imp 3520 89
imp 3521 89
imp 3495 3522
imp 3523 89
imp 3524 89
imp 3459 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3457 3539
imp 3540 89
imp 3452 3541
imp 3542 89
imp 2268 1333
imp 2244 3544
imp 2208 3545
imp 3543 3546
all 3547
all 3548
all 3549
all 3550
+ 2079 1
= 3552 553
imp 3553 89
all 3554
imp 3555 89
imp 3556 1109
= 1111 1119
imp 3558 89
all 3559
imp 3560 89
= 1116 2209
v n23
= 169 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 494
all 3568
all 3569
s 3349
* 3571 5
s 3572
= 1127 3573
imp 3574 89
all 3575
imp 3576 89
* 1 3573
+ 3578 247
= 17 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
imp 3586 89
imp 3570 3587
imp 3588 89
imp 3589 89
imp 470 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 1236
imp 3599 89
imp 3600 89
imp 3562 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3561 3615
imp 3616 89
imp 3557 3617
imp 3618 89
= 1258 1157
imp 2358 1334
imp 3620 3621
imp 3619 3622
all 3623
all 3624
all 3625
all 3626
all 3627
spec 1343 1001 1768
spec 3628 590 3629
spec 3551 247 3630
spec 3446 127 3631
spec 3334 112 3632
spec 3258 17 3633
spec 3193 5 3634
mp 3128 3635 1768
mp 3096 3636 1768
mp 3094 3637 1768
mp 1428 3638 1768
mp 1826 3639 1768
subst 3070 2985 112 3640 3066
subst 1716 2985 2982 3069 3641
imp 2062 3129
imp 2130 3136
imp 3644 89
imp 3645 89
imp 2106 3646
imp 3647 89
imp 3648 89
imp 2070 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 2068 3663
imp 3664 89
imp 3643 3665
imp 3666 89
imp 2200 3194
imp 2268 3201
imp 3669 89
imp 3670 89
imp 2244 3671
imp 3672 89
imp 3673 89
imp 2208 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 2206 3688
imp 3689 89
imp 3668 3690
imp 3691 89
* 729 590
= 3693 127
imp 1850 3694
imp 3094 3695
imp 3186 3696
imp 3162 3697
imp 3692 3698
imp 2314 3263
imp 2382 3301
imp 3701 89
imp 3702 89
imp 2358 3703
imp 3704 89
imp 3705 89
imp 2322 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 2320 3720
imp 3721 89
imp 3700 3722
imp 3723 89
= 1228 247
imp 2621 3725
imp 1193 3726
imp 3251 3727
imp 3227 3728
imp 3724 3729
all 3730
imp 3262 3340
imp 3295 3414
imp 3733 89
imp 3734 89
imp 2469 3735
imp 3736 89
imp 3737 89
imp 3271 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3269 3752
imp 3753 89
imp 3732 3754
imp 3755 89
imp 2647 3100
imp 2022 3757
imp 1998 3758
imp 3327 3759
imp 3756 3760
all 3761
all 3762
= 1117 0
imp 3339 3764
* 59 1157
= 3766 17
imp 3767 89
imp 1227 3768
imp 3769 89
imp 3770 89
imp 3408 3771
imp 3772 89
imp 3773 89
imp 3384 3774
imp 3775 89
imp 3776 89
imp 3348 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3346 3791
imp 3792 89
imp 3765 3793
imp 3794 89
imp 1227 3132
imp 2130 3796
imp 2106 3797
imp 2070 3798
imp 3795 3799
all 3800
all 3801
all 3802
spec 3551 553 3630
spec 3803 127 3804
spec 3763 112 3805
spec 3731 17 3806
spec 3699 5 3807
mp 3667 3808 1768
mp 3096 3809 1768
mp 3094 3810 1768
mp 1428 3811 1768
mp 1826 3812 1768
subst 2984 112 2982 3642 3813
* 5 3012
= 1 2983
* 2993 553
spec 3061 553 3062
* 1 590
= 2983 3819
refl 2981
law 3821
subst 3820 69 2993 3052 3822
subst 2984 3817 3815 3818 3823
subst 3816 2981 3815 3824 3822
* 553 2993
* 590 2995
= 3827 1
* 5 3025
* 590 112
* 17 3830
= 3831 70
= 2976 3819
spec 66 553 1768
spec 3833 17 3834
refl 3829
law 3836
subst 3832 3025 3012 3835 3837
* 5 553
* 3839 17
* 17 590
* 3841 1
* 17 2976
= 3842 3843
spec 3019 553 3020
spec 3844 17 3845
* 553 5
* 3847 17
* 590 17
* 3849 112
= 3850 3027
spec 3833 5 3834
refl 3848
law 3853
subst 3851 3847 3839 3852 3854
= 1 3850
* 3849 1
* 590 70
= 3857 3858
* 1001 5
* 3860 1
* 1001 59
= 3861 3862
all 3863
spec 86 553 1768
spec 3864 5 3865
spec 3859 17 3866
subst 3856 3848 3826 3867 3854
subst 3828 3848 3840 3855 3868
subst 3828 3840 3829 3846 3869
subst 3828 3829 3815 3838 3870
= 2979 2976
* 553 69
refl 3873
law 3874
subst 3872 69 2993 3052 3875
subst 2980 3826 3815 3871 3876
subst 2980 3815 2981 3825 3877
subst 2980 2981 2982 3814 3878
subst 2978 69 193 1768 3879
mp 2963 2975 3880
mp 2960 1768 3881
intro 3882
gen 3883
mp 2900 2959 3884
intro 3885
dne 3886
mp 2897 1768 3887
intro 3888
gen 3889
mp 2895 2896 3890
intro 3891
dne 3892
mp 2893 1768 3893
intro 3894
gen 3895
mp 2890 2891 3896
intro 3897
dne 3898
mp 2892 1768 3899
intro 3900
gen 3901
mp 2890 2891 3902
intro 3903
dne 3904
mp 37 1768 3905
intro 3906
gen 3907
mp 1390 2888 3908
intro 3909
dne 3910
mp 104 1768 3911
intro 3912
imp 1669 191
imp 1579 3914
= 1859 17
imp 3916 89
all 3917
imp 3918 89
imp 3919 191
= 25 553
imp 3921 89
all 3922
imp 3923 89
= 1258 1034
imp 1895 1356
imp 3926 89
imp 3927 89
imp 3925 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3924 3942
imp 3943 89
imp 3920 3944
imp 3945 89
imp 3946 191
imp 3919 3947
all 3948
spec 1381 112 1768
spec 3949 17 3950
spec 3915 1 3951
mp 1386 3952 1768
mp 1507 3953 1768
subst 2661 1 0 3954 2812
spec 3915 5 3951
mp 1386 3956 1768
mp 1482 3957 1768
subst 291 0 1 3955 3958
mp 104 1768 3959
intro 3960
mp 2875 3913 3961
intro 3962
dne 3963
intro 3964
intro 3965
gen 3966
gen 3967
gen 3968
gen 3969
mp 1513 2874 3970
intro 3971
mp 1349 1768 1768
intro 3973
intro 3974
mp 1376 1768 3975
intro 3976
dne 3977
mp 1348 3978 1768
intro 3979
intro 3980
gen 3981
gen 3982
gen 3983
mp 1382 3972 3984
intro 3985
mp 1254 1768 1768
intro 3987
intro 3988
mp 1256 1768 3989
intro 3990
dne 3991
spec 1113 112 1768
mp 1259 3993 1768
intro 3994
mp 1115 3992 3995
= 2985 112
= 2986 127
* 274 590
= 3999 247
* 247 127
* 4001 1001
= 4002 553
* 553 247
* 4004 1034
= 4005 1
= 1 590
= 2058 1131
imp 4008 89
all 4009
imp 4010 89
+ 1136 1034
= 17 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4011 4017
imp 4018 89
imp 4019 89
imp 1126 4020
imp 4021 89
imp 4022 89
imp 470 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
= 2196 1973
imp 4032 89
all 4033
imp 4034 89
+ 1978 1117
= 17 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 4035 4041
imp 4042 89
imp 4043 89
imp 1970 4044
imp 4045 89
imp 4046 89
imp 470 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
= 269 1973
imp 4056 89
all 4057
imp 4058 89
+ 1978 112
= 17 4060
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 4059 4065
imp 4066 89
imp 4067 89
imp 1970 4068
imp 4069 89
imp 4070 89
imp 470 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
= 590 1
imp 4079 4080
imp 4055 4081
= 269 2081
imp 4083 89
all 4084
imp 4085 89
+ 2086 112
= 17 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 4086 4092
imp 4093 89
imp 4094 89
imp 2078 4095
imp 4096 89
imp 4097 89
imp 470 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 104
imp 2268 4107
all 4108
spec 711 1117 1768
spec 4109 553 4110
spec 4082 17 4111
mp 4031 4112 1768
mp 1156 4113 1768
refl 553
law 4115
subst 4007 553 17 4114 4116
* 1 247
* 4118 1034
= 4119 112
= 1 553
= 1950 1168
imp 4122 89
all 4123
imp 4124 89
+ 1173 1001
= 17 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4125 4131
imp 4132 89
imp 4133 89
imp 1164 4134
imp 4135 89
imp 4136 89
imp 470 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
= 269 1131
imp 4146 89
all 4147
imp 4148 89
+ 1136 112
= 17 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4149 4155
imp 4156 89
imp 4157 89
imp 1126 4158
imp 4159 89
imp 4160 89
imp 470 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
= 553 1
imp 4169 4170
imp 4031 4171
imp 4079 104
imp 2130 4173
all 4174
spec 711 1034 1768
spec 4175 247 4176
spec 4172 5 4177
mp 4145 4178 1768
mp 1193 4179 1768
refl 247
law 4181
subst 4121 247 5 4180 4182
* 70 1034
= 4184 112
= 1 247
= 1104 1403
imp 4187 89
all 4188
imp 4189 89
+ 1408 590
= 17 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 4190 4196
imp 4197 89
imp 4198 89
imp 1400 4199
imp 4200 89
imp 4201 89
imp 470 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
= 1950 1596
imp 4211 89
all 4212
imp 4213 89
+ 1601 1001
= 17 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4214 4220
imp 4221 89
imp 4222 89
imp 1593 4223
imp 4224 89
imp 4225 89
imp 470 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
= 269 1596
imp 4235 89
all 4236
imp 4237 89
+ 1601 112
= 17 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4238 4244
imp 4245 89
imp 4246 89
imp 1593 4247
imp 4248 89
imp 4249 89
imp 470 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 2571
imp 4234 4259
= 269 1168
imp 4261 89
all 4262
imp 4263 89
+ 1173 112
= 17 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4264 4270
imp 4271 89
imp 4272 89
imp 1164 4273
imp 4274 89
imp 4275 89
imp 470 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 104
imp 1193 4285
all 4286
spec 711 590 1768
spec 4287 127 4288
spec 4260 1 4289
mp 4210 4290 1768
imp 917 494
all 4292
all 4293
* 268 5
s 4295
= 246 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 127
= 17 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
imp 4309 89
imp 4294 4310
imp 4311 89
imp 4312 89
imp 470 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
+ 1034 590
= 1116 4322
+ 1 127
+ 1 1001
= 4324 4325
= 127 1001
imp 4326 4327
+ 1 247
= 4329 13
= 247 5
imp 4330 4331
all 4332
spec 46 112 1768
spec 4333 590 4334
spec 4328 1034 4335
+ 1117 127
= 4337 1
+ 1117 1001
= 1 4339
refl 4322
law 4341
subst 4340 4322 1117 1768 4342
subst 4338 1117 4322 4343 1768
mp 4323 4336 4344
subst 4321 112 590 4345 1768
mp 2647 4291 4346
refl 127
law 4348
subst 4186 127 1 4347 4349
subst 4185 1 127 4350 1768
subst 4120 5 247 4183 4351
subst 4006 17 553 4117 4352
intro 4353
mp 1229 1768 1768
intro 4355
intro 4356
mp 1231 1768 4357
intro 4358
dne 4359
mp 1229 4354 4360
intro 4361
mp 1227 1768 1768
intro 4363
intro 4364
mp 1231 1768 4365
intro 4366
dne 4367
mp 1227 4362 4368
intro 4369
mp 1232 1768 1768
intro 4371
intro 4372
mp 1234 1768 4373
intro 4374
dne 4375
mp 1232 4370 4376
intro 4377
mp 1193 1768 1768
intro 4379
intro 4380
mp 1234 1768 4381
intro 4382
dne 4383
mp 1193 4378 4384
intro 4385
mp 1235 1768 1768
intro 4387
intro 4388
mp 1237 1768 4389
intro 4390
dne 4391
mp 1235 4386 4392
intro 4393
mp 1156 1768 1768
intro 4395
intro 4396
mp 1237 1768 4397
intro 4398
dne 4399
mp 1156 4394 4400
intro 4401
mp 1238 1768 1768
intro 4403
intro 4404
mp 1240 1768 4405
intro 4406
dne 4407
mp 1238 4402 4408
intro 4409
mp 1118 1768 1768
intro 4411
intro 4412
mp 1240 1768 4413
intro 4414
dne 4415
mp 1118 4410 4416
intro 4417
mp 1241 4418 1768
mp 4003 1768 4419
intro 4420
gen 4421
mp 1243 1768 4422
intro 4423
dne 4424
mp 4000 1768 4425
intro 4426
gen 4427
mp 1246 1768 4428
intro 4429
dne 4430
mp 3998 1768 4431
intro 4432
gen 4433
mp 1249 1768 4434
intro 4435
dne 4436
mp 3997 1768 4437
intro 4438
gen 4439
mp 1252 3996 4440
intro 4441
dne 4442
intro 4443
intro 4444
intro 4445
intro 4446
intro 4447
gen 4448
gen 4449
gen 4450
gen 4451
gen 4452
gen 4453
gen 4454
mp 1344 3986 4455
intro 4456
imp 589 89
all 4458
imp 4459 89
imp 1101 4460
all 4461
imp 521 89
all 4463
imp 4464 89
ind 1101
spec 4463 51 1768
mp 728 4467 1768
intro 4468
mp 4465 4466 4469
= 169 1103
imp 4471 89
all 4472
imp 4473 89
imp 4474 494
all 4475
all 4476
s 248
* 4478 5
s 4479
= 269 4480
imp 4481 89
all 4482
imp 4483 89
* 1 4480
+ 4485 112
= 17 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4484 4491
imp 4492 89
imp 4493 89
imp 4477 4494
imp 4495 89
imp 4496 89
imp 470 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
spec 4506 58 1768
* 248 112
s 4510
+ 4511 1
= 4512 4480
imp 4513 89
all 4514
imp 4515 89
+ 4485 4510
= 17 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4516 4522
imp 4523 89
imp 4524 89
imp 4477 4525
imp 4526 89
imp 4527 89
imp 470 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 624 4536
spec 1097 5 1768
spec 4537 1 4538
mp 680 4539 1768
mp 1095 4509 4540
intro 4541
mp 4508 1768 4542
intro 4543
gen 4544
mp 1100 1768 4545
intro 4546
dne 4547
intro 4548
gen 4549
mp 4462 4470 4550
mp 1102 4457 4551
intro 4552
* 248 127
s 4554
+ 4555 1
= 4556 4480
imp 4557 89
all 4558
imp 4559 89
+ 4485 4554
= 17 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4560 4566
imp 4567 89
imp 4568 89
imp 4477 4569
imp 4570 89
imp 4571 89
imp 470 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
= 169 1303
imp 4581 89
all 4582
imp 4583 89
imp 4584 494
all 4585
all 4586
* 554 247
s 4588
+ 4589 1
s 554
* 4591 5
s 4592
= 4590 4593
imp 4594 89
all 4595
imp 4596 89
* 1 4593
+ 4598 4588
= 17 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 4597 4604
imp 4605 89
imp 4606 89
imp 4587 4607
imp 4608 89
imp 4609 89
imp 470 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
= 7 810
imp 4619 89
all 4620
imp 4621 89
* 1 810
+ 4623 5
= 553 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 4622 4629
imp 4630 89
imp 4631 405
imp 4584 4632
all 4633
all 4634
imp 4635 89
imp 4606 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
s 1103
* 4644 5
s 4645
= 269 4646
imp 4647 89
all 4648
imp 4649 89
* 1 4646
+ 4651 112
= 17 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4650 4657
imp 4658 89
= 169 1268
imp 4660 89
all 4661
imp 4662 89
imp 932 405
imp 4663 4664
all 4665
all 4666
imp 4667 89
imp 4659 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
* 268 17
= 1034 1003
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 1000 4682
imp 4683 89
imp 4684 405
imp 651 4685
all 4686
all 4687
imp 4688 89
imp 668 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
all 4697
all 4698
spec 1026 5 1768
spec 4699 1 4700
spec 1024 268 4701
spec 4676 4677 4702
imp 4663 494
all 4704
all 4705
* 1103 553
s 4707
+ 4708 1
= 4709 4646
imp 4710 89
all 4711
imp 4712 89
+ 4651 4707
= 17 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4713 4719
imp 4720 89
imp 4721 89
imp 4706 4722
imp 4723 89
imp 4724 89
imp 470 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
= 169 1401
imp 4734 89
all 4735
imp 4736 89
imp 4737 494
all 4738
all 4739
* 1303 590
s 4741
+ 4742 1
s 1303
* 4744 5
s 4745
= 4743 4746
imp 4747 89
all 4748
imp 4749 89
* 1 4746
+ 4751 4741
= 17 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4750 4757
imp 4758 89
imp 4759 89
imp 4740 4760
imp 4761 89
imp 4762 89
imp 470 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
= 112 463
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 461 4776
imp 4777 89
= 247 398
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 396 4783
imp 4784 89
= 247 486
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 484 4790
imp 4791 89
imp 4785 4792
imp 4663 4793
all 4794
all 4795
= 112 4714
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 4713 4801
imp 4802 89
imp 4803 89
imp 4796 4804
imp 4805 89
imp 4806 89
imp 4778 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
spec 4769 5 1768
spec 4810 1 1768
* 51 112
s 4815
= 455 4816
imp 4817 89
all 4818
imp 4819 89
* 1 4816
+ 4821 51
= 127 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4820 4827
imp 4828 89
= 231 554
imp 4830 89
all 4831
imp 4832 89
= 231 1103
imp 4834 89
all 4835
imp 4836 89
* 51 127
s 4838
= 7 4839
imp 4840 89
all 4841
imp 4842 89
* 1 4839
+ 4844 5
= 247 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4843 4850
imp 4851 89
* 51 17
s 4853
= 7 4854
imp 4855 89
all 4856
imp 4857 89
* 1 4854
+ 4859 5
= 112 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4858 4865
imp 4866 89
imp 4852 4867
imp 4837 4868
spec 4634 0 1768
spec 4869 51 4870
spec 528 247 1768
mp 4833 4871 4872
mp 4829 4873 1768
mp 470 1768 4874
= 5 590
imp 4876 89
* 478 247
s 4878
= 477 4879
imp 4880 89
all 4881
imp 4882 89
* 1 4879
+ 4884 475
= 553 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4883 4890
imp 4891 89
+ 478 1
= 4893 1303
imp 4894 89
all 4895
imp 4896 89
s 268
+ 4898 1
= 4899 1268
imp 4900 89
all 4901
imp 4902 89
* 4898 553
s 4904
= 7 4905
imp 4906 89
all 4907
imp 4908 89
* 1 4905
+ 4910 5
= 590 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4909 4916
imp 4917 89
* 4898 127
s 4919
= 7 4920
imp 4921 89
all 4922
imp 4923 89
* 1 4920
+ 4925 5
= 247 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4924 4931
imp 4932 89
imp 4918 4933
imp 4903 4934
imp 1010 4631
imp 4737 4936
all 4937
spec 4938 6 1768
spec 4935 58 4939
= 269 5
imp 4941 89
all 4942
imp 4943 89
= 4899 6
imp 4945 89
all 4946
imp 4947 89
imp 4944 4948
spec 175 6 1768
spec 4949 590 4950
mp 1197 4951 1768
mp 4897 4940 4952
= 269 1034
imp 4954 89
all 4955
imp 4956 89
* 268 553
s 4958
= 7 4959
imp 4960 89
all 4961
imp 4962 89
* 1 4959
+ 4964 5
= 590 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4963 4970
imp 4971 89
+ 4296 1
= 4973 4905
imp 4974 89
all 4975
imp 4976 89
+ 4910 4295
= 590 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4977 4983
imp 4984 89
imp 4972 4985
imp 4957 4986
* 478 590
s 4988
= 477 4989
imp 4990 89
all 4991
imp 4992 89
* 1 4989
+ 4994 475
= 1001 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4993 5000
imp 5001 89
imp 1010 5002
imp 1299 5003
all 5004
spec 5005 5 1768
spec 4987 1 5006
mp 1197 5007 1768
all 4938
= 169 1594
imp 5010 89
all 5011
imp 5012 89
imp 5013 1044
all 5014
all 5015
= 269 1268
imp 5017 89
all 5018
imp 5019 89
imp 446 4972
imp 5020 5021
imp 5016 5022
= 169 1166
imp 5024 89
all 5025
imp 5026 89
* 168 1034
s 5028
= 7 5029
imp 5030 89
all 5031
imp 5032 89
* 1 5029
+ 5034 5
= 1117 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 5033 5040
imp 5041 89
imp 5042 1010
imp 5027 5043
all 5044
all 5045
imp 4631 1010
imp 4737 5047
imp 5046 5048
all 5049
* 168 1117
s 5051
= 7 5052
imp 5053 89
all 5054
imp 5055 89
* 1 5052
+ 5057 5
= 1260 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5056 5063
imp 5064 89
imp 5065 1043
imp 917 5066
all 5067
all 5068
imp 932 1043
imp 1051 5070
imp 5069 5071
all 5072
all 5073
* 168 1260
s 5075
= 7 5076
imp 5077 89
all 5078
imp 5079 89
* 1 5076
+ 5081 5
= 1165 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 5080 5087
imp 5088 89
= 1117 925
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 923 5094
imp 5095 89
imp 5089 5096
imp 917 5097
all 5098
all 5099
= 1001 973
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 971 5105
imp 5106 89
imp 5107 5042
imp 1051 5108
imp 5100 5109
all 5110
all 5111
all 5112
* 168 1165
s 5114
= 7 5115
imp 5116 89
all 5117
imp 5118 89
* 1 5115
+ 5120 5
= 1128 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 5119 5126
imp 5127 89
imp 5128 932
imp 917 5129
all 5130
all 5131
imp 1058 5065
imp 1051 5133
imp 5132 5134
all 5135
all 5136
all 5137
all 5138
= 1157 1036
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 1033 5144
imp 5145 89
imp 5146 932
imp 917 5147
all 5148
all 5149
= 1165 925
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 923 5155
imp 5156 89
imp 1058 5157
imp 1051 5158
imp 5150 5159
all 5160
all 5161
all 5162
all 5163
all 5164
spec 1067 247 1768
spec 5165 127 5166
spec 5139 112 5167
spec 5113 17 5168
spec 5074 1103 5169
spec 5050 5 5170
spec 5023 1 5171
mp 5009 5172 1768
mp 4584 5173 1768
mp 405 5174 1768
mp 4631 5008 5175
mp 4892 4953 5176
intro 5177
= 25 1001
imp 5179 89
all 5180
imp 5181 89
imp 292 4944
imp 121 5183
spec 210 5 1768
spec 5184 590 5185
= 269 6
imp 5187 89
all 5188
imp 5189 89
imp 5190 121
spec 743 5 1768
spec 5191 590 5192
mp 4584 5193 1768
mp 5182 5186 5194
mp 4877 5195 1768
mp 1197 5178 5196
mp 493 1768 5197
intro 5198
* 6 17
s 5200
+ 5201 1
s 6
* 5203 127
s 5204
= 5202 5205
imp 5206 89
all 5207
imp 5208 89
* 1 5205
+ 5210 5200
= 247 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5209 5216
imp 5217 89
subst 2573 5 590 1768 2657
+ 1270 1
s 1268
* 5221 127
s 5222
= 5220 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 1269
= 247 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
* 1303 112
s 5237
= 7 5238
imp 5239 89
all 5240
imp 5241 89
* 1 5238
+ 5243 5
= 127 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5242 5249
imp 5250 89
= 1104 5238
imp 5252 89
all 5253
imp 5254 89
+ 5243 590
= 127 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
* 1268 127
s 5264
= 1950 5265
imp 5266 89
all 5267
imp 5268 89
* 1 5265
+ 5270 1001
= 247 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5269 5276
imp 5277 89
= 7 5265
imp 5279 89
all 5280
imp 5281 89
+ 5270 5
= 247 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 5282 5288
imp 5289 89
imp 5290 4080
imp 5278 5291
* 1401 247
s 5293
= 169 5294
imp 5295 89
all 5296
imp 5297 89
* 1 5294
+ 5299 17
= 553 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5298 5305
imp 5306 89
= 7 5294
imp 5308 89
all 5309
imp 5310 89
+ 5299 5
= 553 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5311 5317
imp 5318 89
imp 5319 104
imp 5307 5320
all 5321
= 169 4959
imp 5323 89
all 5324
imp 5325 89
+ 4964 17
= 590 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5326 5332
imp 5333 89
imp 4972 104
imp 5334 5335
all 5336
all 5337
= 1001 427
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 425 5343
imp 5344 89
= 1001 439
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 438 5350
imp 5351 89
imp 5352 104
imp 5345 5353
all 5354
all 5355
all 5356
spec 452 112 1768
spec 5357 17 5358
spec 5338 590 5359
spec 5322 553 5360
spec 5292 1 5361
* 1303 247
s 5363
= 1104 5364
imp 5365 89
all 5366
imp 5367 89
* 1 5364
+ 5369 590
= 553 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5368 5375
imp 5376 89
= 1950 1303
imp 5378 89
all 5379
imp 5380 89
= 2058 1268
imp 5382 89
all 5383
imp 5384 89
* 1268 553
s 5386
= 7 5387
imp 5388 89
all 5389
imp 5390 89
* 1 5387
+ 5392 5
= 590 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5391 5398
imp 5399 89
imp 5400 5290
imp 5385 5401
spec 4938 590 1768
spec 5402 553 5403
spec 92 1103 1768
mp 5381 5404 5405
mp 5377 5406 1768
mp 5263 5362 5407
= 169 850
imp 5409 89
all 5410
imp 5411 89
* 1 850
+ 5413 17
= 247 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5412 5419
imp 5420 89
subst 5421 5 590 1768 1768
mp 5251 5408 5422
subst 5236 553 1 5423 1768
subst 5218 590 5 5219 5424
mp 493 1768 5425
intro 5426
mp 4877 5199 5427
intro 5428
dne 5429
intro 5430
intro 5431
gen 5432
gen 5433
mp 4587 1768 5434
mp 4606 5435 1768
intro 5436
mp 4609 4875 5437
intro 5438
mp 4612 4814 5439
intro 5440
mp 4812 4813 5441
intro 5442
intro 5443
mp 4635 1768 1768
intro 5445
intro 5446
mp 4637 1768 5447
intro 5448
dne 5449
mp 4635 5444 5450
intro 5451
mp 4606 1768 1768
intro 5453
intro 5454
mp 4637 1768 5455
intro 5456
dne 5457
mp 4606 5452 5458
intro 5459
mp 4638 5460 1768
mp 4771 1768 5461
intro 5462
gen 5463
mp 4640 1768 5464
intro 5465
dne 5466
mp 4733 1768 5467
intro 5468
gen 5469
mp 4643 4703 5470
intro 5471
dne 5472
intro 5473
mp 668 1768 1768
intro 5475
intro 5476
mp 670 1768 5477
intro 5478
dne 5479
mp 668 5474 5480
intro 5481
mp 654 1768 1768
intro 5483
intro 5484
mp 670 1768 5485
intro 5486
dne 5487
mp 654 5482 5488
intro 5489
mp 671 1768 1768
intro 5491
intro 5492
mp 673 1768 5493
intro 5494
dne 5495
mp 671 5490 5496
intro 5497
mp 470 1768 1768
intro 5499
intro 5500
mp 673 1768 5501
intro 5502
dne 5503
mp 470 5498 5504
intro 5505
mp 674 5506 1768
mp 4618 1768 5507
intro 5508
gen 5509
mp 676 1768 5510
intro 5511
dne 5512
mp 4580 1768 5513
intro 5514
gen 5515
mp 679 1768 5516
intro 5517
dne 5518
intro 5519
gen 5520
gen 5521
mp 1098 4553 5522
intro 5523
* 268 590
s 5525
= 7 5526
imp 5527 89
all 5528
imp 5529 89
* 1 5526
+ 5531 5
= 1001 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5530 5537
imp 5538 89
imp 5539 89
all 5540
imp 1043 89
all 5542
imp 5543 89
= 1117 398
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 396 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
all 5554
spec 551 553 1768
spec 5555 247 5556
spec 5544 5 5557
= 169 5526
imp 5559 89
all 5560
imp 5561 89
+ 5531 17
= 1001 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5562 5568
imp 5569 89
* 245 1001
s 5571
= 7 5572
imp 5573 89
all 5574
imp 5575 89
* 1 5572
+ 5577 5
= 1034 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5576 5583
imp 5584 89
= 169 813
imp 5586 89
all 5587
imp 5588 89
* 1 813
+ 5590 17
= 553 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 5589 5596
imp 5597 89
= 7 813
imp 5599 89
all 5600
imp 5601 89
+ 5590 5
= 553 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 5602 5608
imp 5609 89
* 245 553
s 5611
= 169 5612
imp 5613 89
all 5614
imp 5615 89
* 1 5612
+ 5617 17
= 590 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5616 5623
imp 5624 89
= 7 5612
imp 5626 89
all 5627
imp 5628 89
+ 5617 5
= 590 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5629 5635
imp 5636 89
imp 5637 104
imp 5625 5638
* 248 590
s 5640
= 169 5641
imp 5642 89
all 5643
imp 5644 89
* 1 5641
+ 5646 17
= 1001 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 5645 5652
imp 5653 89
= 7 5641
imp 5655 89
all 5656
imp 5657 89
+ 5646 5
= 1001 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5658 5664
imp 5665 89
imp 5666 104
imp 5654 5667
all 5668
* 268 1001
s 5670
= 169 5671
imp 5672 89
all 5673
imp 5674 89
* 1 5671
+ 5676 17
= 1034 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5675 5682
imp 5683 89
= 7 5671
imp 5685 89
all 5686
imp 5687 89
+ 5676 5
= 1034 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5688 5694
imp 5695 89
imp 5696 104
imp 5684 5697
all 5698
all 5699
= 1117 427
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 425 5705
imp 5706 89
= 1117 439
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 438 5712
imp 5713 89
imp 5714 104
imp 5707 5715
all 5716
all 5717
all 5718
spec 452 247 1768
spec 5719 127 5720
spec 5700 17 5721
spec 5669 1 5722
spec 5639 5 5723
= 269 127
imp 5725 89
all 5726
imp 5727 89
= 246 247
imp 5729 89
all 5730
imp 5731 89
imp 5585 5637
imp 5732 5733
imp 651 5043
all 5735
spec 5736 17 1768
spec 5734 1 5737
mp 5728 5738 1768
mp 5539 5739 1768
mp 5610 5724 5740
mp 5598 5741 1768
subst 5585 1 5 5742 1768
mp 5570 1768 5743
intro 5744
gen 5745
mp 5541 5558 5746
intro 5747
dne 5748
intro 5749
intro 5750
intro 5751
gen 5752
gen 5753
gen 5754
gen 5755
gen 5756
gen 5757
gen 5758
mp 1068 5524 5759
intro 5760
imp 797 759
imp 235 5762
all 5763
+ 247 17
+ 5765 1
= 5766 5
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
imp 5773 89
imp 235 5774
imp 5775 89
imp 5776 89
all 5777
+ 1392 1
= 5779 5
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 762 5784
imp 5785 89
imp 5786 89
imp 235 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
spec 772 113 1768
spec 5792 5 5793
imp 1043 405
imp 594 5795
all 5796
all 5797
imp 5798 89
imp 695 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 1010 980
imp 651 5808
all 5809
all 5810
imp 5811 89
all 5812
= 1865 5
imp 5814 89
all 5815
imp 5816 89
imp 2884 759
imp 235 5818
all 5819
= 1111 5
imp 5821 89
all 5822
imp 5823 89
imp 1043 980
imp 594 5825
all 5826
all 5827
imp 5828 89
all 5829
imp 5830 89
imp 5824 5831
imp 5820 5832
imp 235 5833
= 1956 5
imp 5835 89
all 5836
imp 5837 89
imp 5042 980
imp 917 5839
all 5840
all 5841
imp 5842 89
all 5843
imp 5844 89
imp 5838 5845
imp 762 5846
imp 235 5847
all 5848
= 2064 5
imp 5850 89
all 5851
imp 5852 89
= 1260 925
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 923 5858
imp 5859 89
imp 5860 980
imp 917 5861
all 5862
all 5863
imp 5864 89
all 5865
imp 5866 89
imp 5853 5867
imp 762 5868
imp 235 5869
all 5870
all 5871
spec 993 127 1768
spec 5872 112 5873
spec 5849 17 5874
spec 5834 1 5875
mp 235 5876 1768
mp 5764 5877 1768
= 1865 5765
imp 5879 89
all 5880
imp 5881 89
= 1111 1392
imp 5883 89
all 5884
imp 5885 89
imp 5783 5824
imp 5886 5887
= 1956 17
imp 5889 89
all 5890
imp 5891 89
imp 108 5838
imp 5892 5893
all 5894
+ 127 5
spec 125 127 1768
spec 5895 5896 5897
spec 5888 1 5898
= 5896 5896
spec 5880 5 1768
refl 5896
law 5902
mp 5900 5901 5903
intro 5904
mp 5882 5899 5905
mp 5770 5906 1768
mp 5817 5878 5907
= 1127 1202
imp 5909 89
all 5910
imp 5911 89
+ 1207 247
= 17 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5912 5918
imp 5919 89
imp 5042 405
imp 1197 5921
all 5922
all 5923
imp 5924 89
imp 5920 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
= 246 4511
imp 5934 89
all 5935
imp 5936 89
* 1 4511
+ 5938 127
= 5 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5937 5944
imp 5945 89
= 127 4624
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 4622 5951
imp 5952 89
= 112 4624
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 4622 5958
imp 5959 89
imp 5953 5960
imp 594 5961
all 5962
all 5963
imp 5964 89
imp 5946 5965
imp 5966 89
imp 5967 89
all 5968
imp 2884 845
imp 235 5970
all 5971
= 8 553
imp 5973 89
all 5974
imp 5975 89
imp 5976 903
imp 235 5977
all 5978
* 554 127
s 5980
= 169 5981
imp 5982 89
all 5983
imp 5984 89
* 1 5981
+ 5986 17
= 5 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5985 5992
imp 5993 89
= 247 925
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 923 5999
imp 6000 89
imp 6001 939
imp 1197 6002
all 6003
all 6004
imp 6005 89
imp 5994 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 755 6011
imp 5979 6012
imp 309 6013
imp 755 801
imp 235 6015
all 6016
= 5 5591
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 5589 6022
imp 6023 89
= 553 1003
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 1000 6029
imp 6030 89
= 112 1003
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 1000 6036
imp 6037 89
imp 6031 6038
imp 917 6039
all 6040
all 6041
imp 6042 89
imp 6024 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 797 6048
imp 6017 6049
imp 793 6050
all 6051
spec 955 1 1768
spec 954 5 6053
spec 6052 112 6054
spec 6014 17 6055
mp 639 6056 1768
mp 5972 6057 1768
= 5779 17
imp 6059 89
all 6060
imp 6061 89
= 113 1392
imp 6063 89
all 6064
imp 6065 89
= 128 3095
imp 6067 89
all 6068
imp 6069 89
+ 3095 1
= 6071 5
imp 6072 89
all 6073
imp 6074 89
imp 6075 965
imp 6070 6076
= 1865 17
imp 6078 89
all 6079
imp 6080 89
imp 108 5817
imp 6081 6082
all 6083
spec 125 17 1768
spec 6084 5765 6085
spec 6077 5 6086
+ 17 247
= 6088 5765
spec 6064 247 1768
+ 1 112
= 113 6091
spec 15 17 1768
spec 6092 247 6093
mp 6089 6090 6094
intro 6095
mp 6066 6087 6096
mp 6062 6097 1768
mp 117 6058 6098
= 1859 1801
imp 6100 89
all 6101
imp 6102 89
+ 1806 553
= 17 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6103 6109
imp 6110 89
imp 5065 405
imp 1796 6112
all 6113
all 6114
imp 6115 89
imp 6111 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
spec 6122 1 1768
imp 1043 5960
imp 594 6126
all 6127
all 6128
imp 6129 89
imp 5946 6130
imp 6131 89
spec 5928 17 1768
mp 5946 1768 1768
= 269 1001
imp 6135 89
all 6136
imp 6137 89
= 247 4965
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 4963 6143
imp 6144 89
= 127 4965
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 4963 6150
imp 6151 89
imp 6145 6152
imp 6138 6153
= 247 1003
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 1000 6159
imp 6160 89
imp 6031 6161
imp 1796 6162
all 6163
spec 6164 5 1768
spec 6154 1 6165
mp 594 6166 1768
* 268 1034
s 6168
= 7 6169
imp 6170 89
all 6171
imp 6172 89
* 1 6169
+ 6174 5
= 1117 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6173 6180
imp 6181 89
imp 6182 6145
imp 6138 6183
imp 5065 6031
imp 1796 6185
all 6186
spec 6187 5 1768
spec 6184 1 6188
mp 594 6189 1768
mp 1043 6190 1768
mp 5953 6167 6191
intro 6192
intro 6193
gen 6194
gen 6195
mp 6129 6134 6196
intro 6197
mp 6132 6133 6198
intro 6199
mp 5930 6125 6200
intro 6201
intro 6202
mp 5964 1768 1768
intro 6204
intro 6205
mp 5966 1768 6206
intro 6207
dne 6208
mp 5964 6203 6209
intro 6210
intro 6134
intro 6212
mp 5966 1768 6213
intro 6214
dne 6215
mp 5946 6211 6216
intro 6217
mp 5967 6218 1768
mp 6124 1768 6219
intro 6220
gen 6221
mp 5969 6099 6222
intro 6223
dne 6224
mp 5933 1768 6225
intro 6226
gen 6227
mp 5813 5908 6228
intro 6229
dne 6230
intro 6231
mp 5770 1768 1768
intro 6233
intro 6234
mp 5772 1768 6235
intro 6236
dne 6237
mp 5770 6232 6238
intro 6239
mp 5764 1768 1768
intro 6241
intro 6242
mp 5772 1768 6243
intro 6244
dne 6245
mp 5764 6240 6246
intro 6247
mp 5773 1768 1768
intro 6249
intro 6250
mp 5775 1768 6251
intro 6252
dne 6253
mp 5773 6248 6254
intro 6255
mp 235 1768 1768
intro 6257
intro 6258
mp 5775 1768 6259
intro 6260
dne 6261
mp 235 6256 6262
intro 6263
mp 5776 6264 1768
mp 5807 1768 6265
intro 6266
gen 6267
mp 5778 5794 6268
intro 6269
dne 6270
gen 6271
gen 6272
gen 6273
gen 6274
mp 1027 5761 6275
intro 6276
= 169 127
imp 6278 89
all 6279
imp 6280 89
imp 1010 5960
imp 6281 6282
all 6283
all 6284
imp 6285 89
all 6286
imp 6287 89
imp 755 6288
all 6289
= 25 17
imp 6291 89
all 6292
imp 6293 89
spec 6289 5 1768
spec 92 5 1768
mp 6294 6295 6296
intro 6297
= 169 245
imp 6299 89
all 6300
imp 6301 89
imp 6302 6282
all 6303
all 6304
imp 6305 89
all 6306
imp 6307 89
imp 349 6308
imp 6289 6309
all 6310
= 2 17
imp 6312 89
all 6313
imp 6314 89
imp 474 981
all 6316
all 6317
imp 6318 89
all 6319
imp 6320 89
imp 6315 6321
ind 6289
= 0 398
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 396 6328
imp 6329 89
imp 4631 6330
imp 474 6331
all 6332
all 6333
spec 6319 0 1768
= 169 17
imp 6336 89
all 6337
imp 6338 89
spec 181 5 1768
= 269 0
imp 6341 89
all 6342
imp 6343 89
imp 97 4944
imp 6344 6345
= 246 17
imp 6347 89
all 6348
imp 6349 89
= 246 5
imp 6351 89
all 6352
imp 6353 89
imp 108 6354
imp 6350 6355
all 6356
spec 125 6 1768
spec 6357 0 6358
spec 6346 5 6359
mp 474 6360 1768
spec 97 5 1768
mp 6315 6361 6362
mp 6339 6340 6363
intro 6364
dne 6365
intro 6366
intro 6367
gen 6368
gen 6369
mp 6334 6335 6370
intro 6371
intro 6372
mp 6322 6323 6373
mp 755 1768 1768
= 169 248
imp 6376 89
all 6377
imp 6378 89
imp 1043 939
imp 6379 6380
all 6381
all 6382
imp 6383 89
all 6384
imp 6385 89
imp 4972 89
all 6387
imp 1010 89
all 6389
imp 6390 89
= 1034 398
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 396 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
all 6401
spec 551 247 1768
spec 6402 127 6403
spec 6391 5 6404
imp 5042 6038
imp 558 6406
all 6407
all 6408
imp 6409 89
all 6410
imp 6411 89
* 245 247
s 6413
= 169 6414
imp 6415 89
all 6416
imp 6417 89
* 1 6414
+ 6419 17
= 5 6420
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 6418 6425
imp 6426 89
imp 6161 6038
imp 651 6428
all 6429
all 6430
imp 6431 89
imp 6427 6432
imp 6433 89
imp 6434 89
all 6435
= 231 247
imp 6437 89
all 6438
imp 6439 89
= 59 553
imp 6441 89
all 6442
imp 6443 89
imp 2884 6444
imp 235 6445
all 6446
* 248 553
s 6448
= 169 6449
imp 6450 89
all 6451
imp 6452 89
* 1 6449
+ 6454 17
= 5 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6453 6460
imp 6461 89
= 553 1036
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 1033 6467
imp 6468 89
= 112 1036
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 1033 6474
imp 6475 89
imp 6469 6476
imp 594 6477
all 6478
all 6479
imp 6480 89
imp 6462 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 2884 6486
imp 6447 6487
imp 6440 6488
= 231 553
imp 6490 89
all 6491
imp 6492 89
= 59 590
imp 6494 89
all 6495
imp 6496 89
imp 755 6497
imp 235 6498
all 6499
= 5 5563
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 5562 6505
imp 6506 89
= 590 5035
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 5033 6512
imp 6513 89
= 112 5035
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 5033 6519
imp 6520 89
imp 6514 6521
imp 917 6522
all 6523
all 6524
imp 6525 89
imp 6507 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 5976 6531
imp 6500 6532
imp 6493 6533
all 6534
= 1001 925
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 923 6540
imp 6541 89
imp 6542 939
imp 917 6543
all 6544
all 6545
imp 6546 89
imp 913 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 755 6552
imp 906 6553
imp 309 6554
all 6555
all 6556
spec 955 5 1768
spec 6557 112 6558
spec 6535 17 6559
spec 6489 1 6560
mp 793 6561 1768
= 8 590
imp 6563 89
all 6564
imp 6565 89
imp 6566 6444
imp 235 6567
spec 6568 1 1768
mp 235 6569 1768
= 128 553
imp 6571 89
all 6572
imp 6573 89
= 25 247
imp 6575 89
all 6576
imp 6577 89
imp 5817 108
imp 6578 6579
spec 125 1 1768
spec 124 112 6581
spec 6580 247 6582
mp 797 6583 1768
mp 6574 6584 1768
mp 5976 6570 6585
intro 6586
intro 6587
gen 6588
mp 804 6562 6589
= 1956 127
imp 6591 89
all 6592
imp 6593 89
imp 5853 108
imp 5182 6595
spec 124 553 6581
spec 6596 112 6597
* 245 590
s 6599
= 7 6600
imp 6601 89
all 6602
imp 6603 89
* 1 6600
+ 6605 5
= 1001 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6604 6611
imp 6612 89
= 8 1001
imp 6614 89
all 6615
imp 6616 89
imp 6613 6617
= 8 1034
imp 6619 89
all 6620
imp 6621 89
imp 1043 6622
all 6623
= 8 1117
imp 6625 89
all 6626
imp 6627 89
imp 5551 6628
all 6629
all 6630
spec 960 553 1768
spec 6631 247 6632
spec 6624 17 6633
spec 6618 1 6634
mp 4972 6635 1768
mp 6566 6598 6636
mp 6594 6637 1768
mp 797 6590 6638
imp 5065 6476
imp 4474 6640
all 6641
all 6642
imp 6643 89
all 6644
imp 6645 89
spec 6644 1 1768
= 5 247
imp 6648 89
= 269 590
imp 6650 89
all 6651
imp 6652 89
= 553 5689
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 5688 6658
imp 6659 89
= 127 5689
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 5688 6665
imp 6666 89
imp 6660 6667
imp 6653 6668
= 247 5035
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 5033 6674
imp 6675 89
imp 6514 6676
imp 1197 6677
all 6678
spec 6679 5 1768
spec 6669 1 6680
mp 651 6681 1768
* 268 1117
s 6683
= 7 6684
imp 6685 89
all 6686
imp 6687 89
* 1 6684
+ 6689 5
= 1260 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6688 6695
imp 6696 89
imp 6697 6660
imp 6653 6698
imp 5089 6514
imp 1197 6700
all 6701
spec 6702 5 1768
spec 6699 1 6703
mp 651 6704 1768
mp 5042 6705 1768
mp 6161 6682 6706
intro 6707
spec 5184 247 5185
spec 5191 247 5192
mp 558 6710 1768
mp 3924 6709 6711
mp 6649 6712 1768
mp 651 6708 6713
mp 6038 1768 6714
intro 6715
* 6 1001
s 6717
= 169 6718
imp 6719 89
all 6720
imp 6721 89
* 1 6718
+ 6723 17
= 127 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6722 6729
imp 6730 89
subst 2573 5 247 1768 2657
* 554 1034
s 6733
= 7 6734
imp 6735 89
all 6736
imp 6737 89
* 1 6734
+ 6739 5
= 1117 6740
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 6738 6745
imp 6746 89
* 1103 1001
s 6748
= 7 6749
imp 6750 89
all 6751
imp 6752 89
* 1 6749
+ 6754 5
= 127 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6753 6760
imp 6761 89
= 246 6734
imp 6763 89
all 6764
imp 6765 89
+ 6739 127
= 1117 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 6766 6772
imp 6773 89
* 1103 1117
s 6775
= 1127 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 247
= 1260 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
= 7 6776
imp 6790 89
all 6791
imp 6792 89
+ 6781 5
= 1260 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6793 6799
imp 6800 89
imp 6801 1716
imp 6789 6802
* 1303 1260
s 6804
= 169 6805
imp 6806 89
all 6807
imp 6808 89
* 1 6805
+ 6810 17
= 1165 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6809 6816
imp 6817 89
= 7 6805
imp 6819 89
all 6820
imp 6821 89
+ 6810 5
= 1165 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6822 6828
imp 6829 89
imp 6830 104
imp 6818 6831
all 6832
* 268 1165
s 6834
= 169 6835
imp 6836 89
all 6837
imp 6838 89
* 1 6835
+ 6840 17
= 1128 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6839 6846
imp 6847 89
= 7 6835
imp 6849 89
all 6850
imp 6851 89
+ 6840 5
= 1128 6853
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 6852 6858
imp 6859 89
imp 6860 104
imp 6848 6861
all 6862
all 6863
= 1157 427
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 425 6869
imp 6870 89
= 1157 439
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 438 6876
imp 6877 89
imp 6878 104
imp 6871 6879
all 6880
all 6881
all 6882
spec 452 1034 1768
spec 6883 1001 6884
spec 6864 247 6885
spec 6833 112 6886
spec 6803 1 6887
mp 6774 6888 1768
mp 6747 6889 1768
subst 6762 112 1 6890 1768
intro 6891
* 6 1117
s 6893
= 169 6894
imp 6895 89
all 6896
imp 6897 89
* 1 6894
+ 6899 17
= 1260 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6898 6905
imp 6906 89
subst 4121 247 5 6732 4182
subst 6907 5 247 6908 1768
mp 6747 6892 6909
subst 6731 247 5 6732 6910
mp 6038 1768 6911
intro 6912
mp 6649 6716 6913
intro 6914
dne 6915
intro 6916
intro 6917
gen 6918
gen 6919
mp 6409 6647 6920
intro 6921
intro 6922
mp 6431 1768 1768
intro 6924
intro 6925
mp 6433 1768 6926
intro 6927
dne 6928
mp 6431 6923 6929
intro 6930
mp 6427 1768 1768
intro 6932
intro 6933
mp 6433 1768 6934
intro 6935
dne 6936
mp 6427 6931 6937
intro 6938
mp 6434 6939 1768
mp 6646 1768 6940
intro 6941
gen 6942
mp 6436 6639 6943
intro 6944
dne 6945
mp 6412 1768 6946
intro 6947
gen 6948
mp 6388 6405 6949
intro 6950
dne 6951
mp 6386 1768 6952
intro 6953
gen 6954
mp 6287 6375 6955
intro 6956
dne 6957
intro 6958
= 25 168
imp 6960 89
all 6961
imp 6962 89
imp 186 108
imp 6963 6964
spec 124 193 6581
spec 6965 17 6966
spec 102 1 1768
mp 102 6967 6968
mp 349 6969 1768
mp 755 6959 6970
intro 6971
intro 6972
gen 6973
mp 6311 6374 6974
mp 6290 6298 6975
intro 6976
intro 6977
intro 6978
gen 6979
gen 6980
gen 6981
gen 6982
mp 994 6277 6983
intro 6984
mp 402 1768 1768
intro 6986
intro 6987
mp 404 1768 6988
intro 6989
dne 6990
+ 5 397
= 6992 127
spec 6576 397 1768
* 5 421
+ 17 6995
= 6996 1
subst 4186 127 398 1768 4349
= 25 42
spec 15 5 1768
spec 6999 397 7000
subst 6997 398 127 6998 7001
mp 6993 6994 7002
intro 7003
mp 6578 1768 7004
intro 7005
gen 7006
mp 401 6991 7007
intro 7008
dne 7009
intro 7010
gen 7011
gen 7012
gen 7013
gen 7014
mp 961 6985 7015
intro 7016
* 6 247
s 7018
* 7019 1
* 6414 17
s 7021
= 7020 7022
imp 7023 89
all 7024
imp 7025 89
imp 313 7026
all 7027
imp 7028 89
all 7029
imp 204 801
imp 235 7031
all 7032
* 6 553
s 7034
* 7035 1
* 4959 17
s 7037
= 7036 7038
imp 7039 89
all 7040
imp 7041 89
imp 349 7042
all 7043
imp 7044 89
all 7045
imp 7046 89
imp 7033 7047
imp 793 7048
spec 865 17 1768
spec 7049 5 7050
mp 309 7051 1768
mp 906 7052 1768
= 269 6414
imp 7054 89
all 7055
imp 7056 89
+ 6419 112
= 5 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7057 7063
imp 7064 89
imp 1010 6038
imp 651 7066
all 7067
all 7068
imp 7069 89
imp 7065 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
* 421 5
s 7076
* 420 247
+ 7078 17
* 7077 7079
+ 247 7080
= 7081 427
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 425 7086
imp 7087 89
* 6449 112
s 7089
* 6448 590
+ 7091 127
* 7090 7092
+ 590 7093
= 7094 925
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 923 7099
imp 7100 89
imp 932 7101
imp 917 7102
all 7103
all 7104
imp 7105 89
imp 7088 7106
imp 7107 89
s 406
* 391 127
+ 7110 5
* 7109 7111
+ 127 7112
spec 7073 7113 1768
= 25 420
imp 7115 89
all 7116
imp 7117 89
imp 121 5190
spec 175 5 1768
spec 7119 391 7120
= 128 420
imp 7122 89
all 7123
imp 7124 89
= 25 127
imp 7126 89
all 7127
imp 7128 89
= 113 247
imp 7130 89
all 7131
imp 7132 89
imp 5817 121
imp 7133 7134
= 128 17
imp 7136 89
all 7137
imp 7138 89
imp 108 965
imp 7139 7140
all 7141
spec 125 5 1768
spec 7142 112 7143
spec 7135 391 7144
mp 7129 7145 1768
+ 4838 1
= 7147 420
imp 7148 89
all 7149
imp 7150 89
= 128 4838
imp 7152 89
all 7153
imp 7154 89
* 51 247
= 1865 7156
imp 7157 89
all 7158
imp 7159 89
+ 7156 1
= 7161 5
imp 7162 89
all 7163
imp 7164 89
imp 7165 5817
imp 7160 7166
= 1111 17
imp 7168 89
all 7169
imp 7170 89
imp 108 5824
imp 7171 7172
all 7173
spec 125 112 1768
spec 7174 4815 7175
spec 7167 391 7176
= 112 4815
imp 1716 5817
spec 110 112 1768
spec 7179 4815 7180
= 1 4838
spec 56 112 1768
refl 4815
law 7184
subst 7182 4815 112 7183 7185
mp 7178 7181 7186
mp 7155 7177 7187
= 128 127
imp 7189 89
all 7190
imp 7191 89
= 231 268
imp 7193 89
all 7194
imp 7195 89
= 231 245
imp 7197 89
all 7198
imp 7199 89
= 7161 253
imp 7201 89
all 7202
imp 7203 89
imp 5817 7204
imp 7200 7205
= 231 248
imp 7207 89
all 7208
imp 7209 89
+ 4853 1
= 7211 598
imp 7212 89
all 7213
imp 7214 89
imp 108 7215
imp 7210 7216
all 7217
= 7211 148
imp 7219 89
all 7220
imp 7221 89
imp 108 7222
imp 309 7223
all 7224
all 7225
spec 157 51 1768
spec 7226 168 7227
spec 7218 112 7228
spec 7206 112 7229
spec 528 17 1768
mp 7196 7230 7231
spec 92 112 1768
mp 7192 7232 7233
mp 7151 7188 7234
mp 7125 7146 7235
mp 7118 7121 7236
mp 425 1768 7237
* 1 7111
+ 7239 127
* 7240 392
+ 7241 5
= 7113 7242
spec 7083 7240 1768
s 880
* 7245 7079
+ 247 7246
* 1 7079
+ 7248 247
* 7249 421
+ 7250 17
= 7247 7251
* 6414 1
s 7253
* 6413 553
+ 7255 5
* 7254 7256
+ 553 7257
* 1 7256
+ 7259 553
* 7260 6414
+ 7261 5
= 7258 7262
all 7263
* 6449 1
s 7265
* 6448 17
+ 7267 5
* 7266 7268
+ 17 7269
* 1 7268
+ 7271 17
* 7272 6449
+ 7273 5
= 7270 7274
all 7275
all 7276
spec 878 391 1768
spec 7277 127 7278
spec 7264 5 7279
spec 7252 1 7280
mp 7243 7244 7281
intro 7282
mp 7085 7238 7283
intro 7284
mp 7088 1768 7285
* 919 1
= 7287 7093
imp 7288 89
all 7289
imp 7290 89
* 5526 1
= 7292 5
imp 7293 89
all 7294
imp 7295 89
+ 1001 5
= 7297 5563
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 5562 7302
imp 7303 89
imp 7296 7304
imp 5570 7305
+ 7255 112
* 7022 7307
= 169 5572
imp 7309 89
all 7310
imp 7311 89
+ 5577 17
= 1034 7313
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 7312 7318
imp 7319 89
* 5572 1
= 7321 5
imp 7322 89
all 7323
imp 7324 89
+ 1034 5
= 7326 7313
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 7312 7331
imp 7332 89
imp 7325 7333
imp 7320 7334
all 7335
= 169 6169
imp 7337 89
all 7338
imp 7339 89
+ 6174 17
= 1117 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7340 7346
imp 7347 89
* 6169 1
= 7349 5
imp 7350 89
all 7351
imp 7352 89
+ 1117 5
= 7354 7341
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 7340 7359
imp 7360 89
imp 7353 7361
imp 7348 7362
all 7363
all 7364
= 1260 427
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 425 7370
imp 7371 89
+ 1260 5
= 7373 427
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 425 7378
imp 7379 89
imp 884 7380
imp 7372 7381
all 7382
all 7383
all 7384
spec 898 553 1768
spec 7385 247 7386
spec 7365 5 7387
spec 7336 1 7388
spec 7306 7308 7389
mp 932 7390 1768
= 7287 7090
imp 7392 89
all 7393
imp 7394 89
* 554 590
s 7396
* 7397 127
s 7398
= 7292 7399
imp 7400 89
all 7401
imp 7402 89
* 7399 5
= 7292 7404
imp 7405 89
all 7406
imp 7407 89
imp 7403 7408
= 7321 17
imp 7410 89
all 7411
imp 7412 89
= 7321 69
imp 7414 89
all 7415
imp 7416 89
imp 7413 7417
all 7418
spec 740 7019 1768
spec 7419 7022 7420
spec 7409 7307 7421
= 7 553
imp 7423 89
all 7424
imp 7425 89
* 6 590
s 7427
* 7428 1
= 7429 7399
imp 7430 89
all 7431
imp 7432 89
imp 7426 7433
spec 7434 5 1768
mp 917 7435 1768
mp 7395 7422 7436
mp 7291 7391 7437
intro 7438
intro 7439
gen 7440
gen 7441
mp 7105 7286 7442
intro 7443
mp 7108 7114 7444
intro 7445
mp 7075 1768 7446
intro 7447
gen 7448
mp 7030 7053 7449
intro 7450
dne 7451
intro 7452
intro 7453
intro 7454
gen 7455
gen 7456
gen 7457
gen 7458
mp 956 7017 7459
intro 7460
mp 425 1768 1768
intro 7462
intro 7463
mp 433 1768 7464
intro 7465
dne 7466
mp 425 1768 7467
mp 431 1768 1768
intro 7469
intro 7470
mp 433 1768 7471
intro 7472
dne 7473
+ 553 17
= 7475 7058
imp 7476 89
all 7477
imp 7478 89
= 7253 17
imp 7480 89
all 7481
+ 6454 127
= 1585 7483
imp 7484 89
all 7485
imp 7486 89
* 8 6414
+ 7488 112
= 7475 7489
spec 7485 8 1768
* 18 6449
+ 7492 127
= 6091 7493
* 5 6414
+ 7495 112
subst 4007 553 7496 1768 4116
* 17 6449
+ 7498 127
+ 7499 1
= 7500 7493
* 6449 5
= 1 7502
refl 7253
law 7504
subst 7503 7253 17 1768 7505
subst 1858 17 7253 7506 2548
+ 7499 7502
= 7508 1
* 127 247
* 1 7510
* 5 7510
+ 3010 112
+ 7512 7513
+ 5 7514
+ 4118 7515
+ 7511 7516
+ 1 7517
= 1 7493
= 7493 1
+ 7512 3010
+ 5 7521
+ 4118 7522
+ 7511 7523
+ 1 7524
+ 7525 112
* 247 553
* 5 7527
* 17 7527
+ 7529 3012
+ 17 7530
+ 3839 7531
+ 7528 7532
+ 5 7533
+ 7534 127
= 7535 1
+ 7524 112
+ 1 7537
+ 7533 127
+ 5 7539
= 7540 8
= 7539 1
+ 7523 112
+ 7511 7543
+ 7532 127
+ 7528 7545
+ 7528 1
= 7546 7547
= 7545 1
+ 7522 112
+ 4118 7550
+ 7531 127
+ 3839 7552
+ 3839 1
= 7553 7554
= 7552 1
+ 7521 112
+ 5 7557
+ 7530 127
+ 17 7559
= 7560 25
+ 7530 1
+ 3012 1
+ 7529 7563
= 7562 7564
* 553 590
* 112 7566
+ 7567 5
+ 7568 1
+ 7567 8
= 7569 7570
all 7571
spec 23 7512 1768
spec 7572 3010 7573
spec 7565 112 7574
refl 7558
law 7576
subst 7561 7557 7514 7575 7577
+ 7531 1
+ 17 7562
= 7579 7580
+ 112 8
= 159 7582
all 7583
spec 23 5 1768
spec 7584 7521 7585
spec 7581 112 7586
subst 7556 7558 7515 7578 7587
refl 7551
law 7589
subst 7555 7550 7515 7588 7590
+ 7532 1
+ 3839 7579
= 7592 7593
+ 3841 5
+ 7595 1
+ 3841 8
= 7596 7597
all 7598
spec 23 4118 1768
spec 7599 7522 7600
spec 7594 112 7601
subst 7549 7551 7516 7591 7602
refl 7544
law 7604
subst 7548 7543 7516 7603 7605
+ 7533 1
+ 7528 7592
= 7607 7608
* 17 7566
+ 7610 5
+ 7611 1
+ 7610 8
= 7612 7613
all 7614
spec 23 7511 1768
spec 7615 7523 7616
spec 7609 112 7617
subst 7542 7544 7517 7606 7618
refl 7538
law 7620
subst 7541 7537 7517 7619 7621
+ 7534 1
+ 5 7607
= 7623 7624
spec 23 1 1768
spec 22 7524 7626
spec 7625 112 7627
subst 7536 7538 7518 7622 7628
= 7493 4324
= 7492 1
+ 7510 247
+ 51 7632
* 13 7633
+ 5 17
+ 7527 553
+ 51 7636
* 7635 7637
= 7638 1
+ 7511 4118
+ 1 7640
+ 7641 7522
+ 7528 3839
+ 5 7643
+ 7644 7531
= 7645 1
+ 7640 7522
+ 1 7647
+ 7643 7531
+ 5 7649
= 7650 8
+ 7643 1
+ 7528 7554
= 7652 7653
spec 7615 4118 7616
spec 7654 7522 7655
refl 7648
law 7657
subst 7651 7647 7524 7656 7658
+ 7644 1
+ 5 7652
= 7660 7661
spec 22 7640 7626
spec 7662 7522 7663
subst 7646 7648 7525 7659 7664
* 1 7633
* 5 7633
+ 7666 7667
* 5 7637
* 17 7637
+ 7669 7670
= 7671 1
+ 7641 7667
+ 7644 7670
= 7674 7660
= 7670 1
* 5 51
* 5 7632
+ 7677 7678
* 17 51
* 17 7636
+ 7680 7681
= 7682 1
+ 5 7678
+ 17 7681
= 7685 25
+ 7527 1
* 17 7687
+ 7529 70
= 7688 7689
* 112 8
+ 148 729
= 7691 7692
all 7693
spec 74 5 1768
spec 7694 7510 7695
spec 7690 247 7696
refl 7684
law 7698
subst 7686 7678 7521 7697 7699
+ 1 7681
= 7682 7701
spec 53 5 1768
refl 7679
law 7704
subst 7702 7677 5 7703 7705
subst 7683 7684 7522 7700 7706
* 17 231
+ 7680 70
= 7708 7709
spec 7694 51 7695
spec 7710 7632 7711
subst 7676 7679 7522 7707 7712
refl 7673
law 7714
subst 7675 7667 7522 7713 7715
+ 1 7670
= 7671 7717
= 7669 1
* 1 7632
+ 52 7720
* 5 7636
+ 7677 7722
= 7723 1
+ 1 7720
+ 5 7722
= 7726 8
* 5 7687
+ 7528 59
= 7728 7729
spec 74 1 1768
spec 73 7510 7731
spec 7730 247 7732
refl 7725
law 7734
subst 7727 7720 7640 7733 7735
+ 1 7722
= 7723 7737
spec 53 1 1768
refl 7721
law 7740
subst 7738 52 1 7739 7741
subst 7724 7725 7641 7736 7742
* 5 231
+ 7677 59
= 7744 7745
spec 73 51 7731
spec 7746 7632 7747
subst 7719 7721 7641 7743 7748
refl 7668
law 7750
subst 7718 7666 7641 7749 7751
subst 7672 7673 7642 7716 7752
* 7635 1
+ 59 70
= 7754 7755
spec 80 1 1768
spec 79 5 7757
spec 7756 7633 7758
subst 7639 7668 7642 7753 7759
subst 7639 7642 7525 7665 7760
* 13 6414
* 7635 6449
= 7763 7754
= 6449 1
+ 7632 51
+ 7636 51
= 7767 1
+ 51 247
+ 7510 7769
+ 7527 231
+ 51 7687
= 7771 7772
+ 7566 8
+ 7566 1
+ 5 7775
= 7774 7776
all 7777
spec 34 7510 1768
spec 7778 51 7779
spec 7773 247 7780
+ 247 51
+ 7510 7782
+ 553 51
+ 7527 7784
= 7785 7687
+ 1 553
= 1111 7787
spec 15 247 1768
spec 7788 51 7789
refl 7783
law 7791
subst 7786 7782 7769 7790 7792
+ 7636 1
+ 7527 1111
= 7794 7795
+ 7566 5
+ 7797 1
= 7798 7774
all 7799
spec 23 7510 1768
spec 7800 247 7801
spec 7796 51 7802
subst 7768 7783 7770 7793 7803
subst 7768 7770 7633 7781 7804
s 7632
= 1 7767
+ 7632 0
s 7808
+ 7636 0
s 7810
= 7811 193
add0 7632
law 7813
refl 7809
law 7815
subst 7812 7808 7632 7814 7816
addS 7632 0
law 7818
subst 7768 7809 7806 7817 7819
refl 7766
law 7821
subst 7807 7766 7806 7820 7822
= 6449 193
= 6448 1
+ 51 127
* 7826 247
* 7769 553
= 7828 1
+ 247 7510
spec 7788 7510 7789
+ 7156 7510
* 51 553
+ 7833 7527
+ 1 7527
= 7834 7835
spec 56 247 1768
refl 7832
law 7838
subst 7836 7156 247 7837 7839
* 7769 1
* 247 1
+ 55 7842
= 7841 7843
+ 51 5
* 7845 1
+ 55 59
= 7846 7847
all 7848
spec 80 51 1768
spec 7849 127 7850
spec 7844 247 7851
subst 7829 7832 7830 7840 7852
subst 7829 7830 7632 7831 7853
= 6448 3003
= 248 1
+ 127 51
= 1865 4329
spec 15 127 1768
spec 7858 51 7859
= 1 7782
= 7782 1
+ 127 0
s 7863
+ 247 0
s 7865
= 7866 193
add0 127
law 7868
refl 7864
law 7870
subst 7867 7863 127 7869 7871
addS 127 0
law 7873
subst 7862 7864 245 7872 7874
refl 7857
law 7876
subst 7861 7857 245 7875 7877
subst 7856 7857 7826 7860 7878
refl 6413
law 7880
subst 7855 245 7826 7879 7881
subst 7825 7827 7632 7854 7882
refl 6414
law 7884
subst 7824 6413 7632 7883 7885
subst 7765 7806 7766 7823 7886
subst 7765 7766 7633 7805 7887
refl 7762
law 7889
subst 7764 6414 7633 7888 7890
= 7492 6454
spec 6999 1 7000
refl 7488
law 7894
subst 7892 8 13 7893 7895
subst 7631 7762 7634 7891 7896
subst 7631 7634 7525 7761 7897
refl 7489
law 7899
subst 7630 7488 7525 7898 7900
subst 7520 7526 7518 7629 7901
subst 7519 7489 7518 7902 7900
+ 7515 7641
+ 3012 127
+ 7529 7905
+ 17 7906
+ 7907 7644
= 7908 1
+ 4118 7514
+ 7511 7910
+ 1 7911
+ 5 7912
+ 3839 7906
+ 7528 7914
+ 5 7915
+ 17 7916
= 7917 1
+ 5 7911
+ 1 7919
+ 17 7915
+ 5 7921
= 7922 8
= 7921 1
+ 5 7910
+ 7511 7925
+ 17 7914
+ 7528 7927
= 7928 7547
+ 17 7554
+ 3839 25
= 7930 7931
+ 5 113
= 7582 7933
all 7934
spec 34 5 1768
spec 7935 4118 7936
spec 7932 7514 7937
refl 7926
law 7939
subst 7929 7925 7516 7938 7940
+ 17 7547
+ 7528 25
= 7942 7943
spec 7935 7511 7936
spec 7944 7910 7945
subst 7924 7926 7517 7941 7946
refl 7920
law 7948
subst 7923 7919 7517 7947 7949
spec 7935 1 7936
spec 32 7911 7951
subst 7918 7920 7518 7950 7952
+ 7514 7641
+ 5 7954
+ 7906 7644
+ 17 7956
= 7957 25
= 7956 1
+ 4118 7513
+ 7511 7960
+ 1 7961
+ 7512 7962
+ 3839 7905
+ 7528 7964
+ 5 7965
+ 7529 7966
= 7967 1
+ 7512 7961
+ 1 7969
+ 7529 7965
+ 5 7971
= 7972 8
= 7971 1
+ 7512 7960
+ 7511 7975
+ 7529 7964
+ 7528 7977
= 7978 7547
+ 7529 7554
+ 7529 1
+ 3839 7981
= 7980 7982
+ 7567 1
+ 5 7984
= 7570 7985
all 7986
spec 34 7512 1768
spec 7987 4118 7988
spec 7983 7513 7989
refl 7976
law 7991
subst 7979 7975 7910 7990 7992
+ 7529 7547
+ 7528 7981
= 7994 7995
spec 7987 7511 7988
spec 7996 7960 7997
subst 7974 7976 7911 7993 7998
refl 7970
law 8000
subst 7973 7969 7911 7999 8001
+ 7529 8
+ 5 7981
= 8003 8004
spec 7987 1 7988
spec 8005 7961 8006
subst 7968 7970 7912 8002 8007
+ 7513 7641
+ 7512 8009
+ 7905 7644
+ 7529 8011
= 8012 7981
= 8011 1
+ 4118 112
+ 7511 8015
+ 1 8016
+ 3010 8017
+ 3839 127
+ 7528 8019
+ 5 8020
+ 3012 8021
= 8022 1
+ 3010 8016
+ 1 8024
+ 3012 8020
+ 5 8026
= 8027 8
= 8026 1
+ 3010 8015
+ 7511 8030
+ 3012 8019
+ 7528 8032
= 8033 7547
+ 3012 7554
+ 3839 7563
= 8035 8036
* 112 590
+ 8038 8
+ 8038 1
+ 5 8040
= 8039 8041
all 8042
spec 34 3010 1768
spec 8043 4118 8044
spec 8037 112 8045
refl 8031
law 8047
subst 8034 8030 7960 8046 8048
+ 3012 7547
+ 7528 7563
= 8050 8051
spec 8043 7511 8044
spec 8052 8015 8053
subst 8029 8031 7961 8049 8054
refl 8025
law 8056
subst 8028 8024 7961 8055 8057
+ 3012 8
+ 5 7563
= 8059 8060
spec 8043 1 8044
spec 8061 8016 8062
subst 8023 8025 7962 8058 8063
+ 112 7641
+ 3010 8065
+ 127 7644
+ 3012 8067
= 8068 7563
= 8067 1
+ 112 7640
+ 1 8071
+ 127 7643
+ 5 8073
= 8074 8
= 8073 1
+ 112 4118
+ 7511 8077
+ 127 3839
+ 7528 8079
= 8080 7547
= 128 4324
spec 15 112 1768
spec 8082 4118 8083
refl 8078
law 8085
subst 8081 8077 8015 8084 8086
+ 127 7547
+ 7528 128
= 8088 8089
+ 247 8
+ 5 1865
= 8091 8092
all 8093
spec 34 112 1768
spec 8094 7511 8095
spec 8090 4118 8096
subst 8076 8078 8016 8087 8097
refl 8072
law 8099
subst 8075 8071 8016 8098 8100
+ 127 8
+ 5 128
= 8102 8103
spec 8094 1 8095
spec 8104 7640 8105
subst 8070 8072 8017 8101 8106
refl 8066
law 8108
subst 8069 8065 8017 8107 8109
+ 7905 1
+ 3012 128
= 8111 8112
+ 8038 5
+ 8114 1
= 8115 8039
all 8116
spec 23 3010 1768
spec 8117 112 8118
spec 8113 7641 8119
subst 8014 8066 8018 8110 8120
subst 8014 8018 7962 8064 8121
refl 8010
law 8123
subst 8013 8009 7962 8122 8124
+ 7906 1
+ 7529 8111
= 8126 8127
spec 7572 7513 7573
spec 8128 7641 8129
subst 7959 8010 7963 8125 8130
subst 7959 7963 7912 8008 8131
refl 7955
law 8133
subst 7958 7954 7912 8132 8134
+ 7907 1
+ 17 8126
= 8136 8137
spec 7584 7514 7585
spec 8138 7641 8139
subst 7909 7955 7913 8135 8140
subst 7909 7913 7518 7953 8141
+ 7515 7253
+ 7907 7502
= 8144 8136
= 7502 1
* 7633 1
* 7637 5
= 8148 1
* 7632 1
+ 55 8150
* 7636 5
+ 456 8152
= 8153 1
+ 1 8150
+ 5 8152
= 8156 8
= 8152 1
* 7510 1
+ 8159 7842
* 7527 5
+ 8161 3847
= 8162 1
+ 7511 7842
+ 7528 3847
= 8165 7547
spec 3004 1 3005
refl 8164
law 8168
subst 8166 7842 4118 8167 8169
+ 1 3847
= 8162 8171
= 8161 1
* 127 4118
* 247 3839
= 8175 1
* 1 127
* 8177 247
* 3010 1
* 5 7842
= 8179 8180
spec 86 1 1768
spec 85 127 8182
spec 8181 247 8183
* 2659 247
* 3023 553
= 8186 3003
= 7842 4118
spec 66 127 1768
spec 8188 1 8189
refl 8185
law 8191
subst 8187 2659 8177 8190 8192
= 1 8186
* 3023 1
* 247 59
= 8195 8196
* 3847 1
* 553 59
= 8198 8199
all 8200
spec 86 127 1768
spec 8201 1 8202
spec 8197 247 8203
subst 8194 8185 8174 8204 8192
subst 8176 8185 8178 8193 8205
subst 8176 8178 7511 8184 8206
* 127 7842
* 247 3847
= 8209 7842
refl 8208
law 8211
subst 8210 7842 4118 8167 8212
* 7527 1
* 247 2977
= 8214 8215
spec 8201 247 8202
spec 8216 1 8217
subst 8173 8208 8174 8213 8218
subst 8173 8174 7511 8207 8219
refl 8160
law 8221
subst 8172 8159 7511 8220 8222
subst 8163 8164 7640 8170 8223
* 7636 1
+ 8214 2977
= 8225 8226
* 7797 1
* 7566 1
+ 8229 59
= 8228 8230
all 8231
spec 80 7510 1768
spec 8232 247 8233
spec 8227 1 8234
subst 8158 8160 7640 8224 8235
refl 8155
law 8237
subst 8157 8150 7640 8236 8238
+ 1 8152
= 8153 8240
spec 56 1 1768
refl 8151
law 8243
subst 8241 55 1 8242 8244
subst 8154 8155 7641 8239 8245
* 7637 1
+ 55 8225
= 8247 8248
spec 7849 7632 7850
spec 8249 1 8250
subst 8149 8151 7641 8246 8251
= 7502 64
subst 8253 6414 7633 7888 7505
subst 8146 8147 7641 8252 8254
refl 8143
law 8256
subst 8145 7253 7641 8255 8257
+ 1 7502
= 7508 8259
= 7499 1
= 7499 4324
= 7498 1
= 7498 70
refl 7495
law 8265
subst 8264 6414 7633 7888 8266
subst 8263 7667 7522 7713 8267
refl 7496
law 8269
subst 8262 7495 7522 8268 8270
subst 8261 7550 7515 7588 8271
+ 7496 7253
refl 8273
law 8274
subst 8260 7496 7515 8272 8275
subst 7509 8143 7904 8258 8276
subst 7509 7904 7518 8142 8277
subst 7509 7518 7489 7903 8278
subst 7501 7253 17 7507 8279
subst 7494 7496 553 7497 8280
mp 7490 7491 8281
intro 8282
mp 7487 1768 8283
intro 8284
gen 8285
mp 7482 1768 8286
intro 8287
dne 8288
mp 7479 1768 8289
intro 8290
gen 8291
mp 430 7474 8292
intro 8293
dne 8294
mp 889 7468 8295
intro 8296
intro 8297
intro 8298
gen 8299
gen 8300
gen 8301
gen 8302
gen 8303
mp 899 7461 8304
intro 8305
* 655 275
+ 112 8307
= 8308 1
* 1 1773
* 1 2995
* 112 112
* 17 8312
* 1 8313
+ 17 2995
+ 5 8315
+ 8314 8316
+ 8311 8317
+ 8310 8318
+ 64 8319
* 5 275
+ 8321 112
* 8322 245
+ 8323 17
= 1 8324
= 8324 1
+ 8314 8315
+ 8311 8327
+ 8310 8328
+ 64 8329
+ 8330 5
* 5 1689
* 112 127
* 5 8333
* 127 127
* 112 8335
* 5 8336
+ 112 8333
+ 8337 8338
+ 8334 8339
+ 8332 8340
+ 2993 8341
+ 8342 17
= 8343 1
+ 8329 5
+ 64 8345
+ 8341 17
+ 2993 8347
+ 2993 1
= 8348 8349
= 8347 1
+ 8328 5
+ 8310 8352
+ 8340 17
+ 8332 8354
+ 8332 1
= 8355 8356
= 8354 1
+ 8327 5
+ 8311 8359
+ 8339 17
+ 8334 8361
+ 8334 1
= 8362 8363
= 8361 1
+ 8315 5
+ 8314 8366
+ 8338 17
+ 8337 8368
+ 8337 1
= 8369 8370
= 8368 1
+ 5 2995
+ 17 8373
+ 112 25
+ 17 113
= 8375 8376
all 8104
spec 34 17 1768
spec 8378 5 8379
spec 8377 2995 8380
+ 2995 5
+ 17 8382
+ 8333 17
+ 112 8384
= 8385 113
+ 8333 1
+ 1 8333
= 8387 8388
spec 15 2995 1768
spec 8389 5 8390
refl 8383
law 8392
subst 8386 8382 8373 8391 8393
+ 8338 1
+ 112 8387
= 8395 8396
+ 5896 1
= 8398 8102
all 8399
spec 23 17 1768
spec 8400 2995 8401
spec 8397 5 8402
subst 8372 8383 8374 8394 8403
subst 8372 8374 8316 8381 8404
refl 8367
law 8406
subst 8371 8366 8316 8405 8407
+ 8339 1
+ 8337 8395
= 8409 8410
* 247 247
* 127 8412
* 17 8413
+ 8414 5
+ 8415 1
+ 8414 8
= 8416 8417
all 8418
spec 23 8314 1768
spec 8419 8315 8420
spec 8411 5 8421
subst 8365 8367 8317 8408 8422
refl 8360
law 8424
subst 8364 8359 8317 8423 8425
+ 8340 1
+ 8334 8409
= 8427 8428
* 17 7510
+ 8430 5
+ 8431 1
+ 8430 8
= 8432 8433
all 8434
spec 23 8311 1768
spec 8435 8327 8436
spec 8429 5 8437
subst 8358 8360 8318 8426 8438
refl 8353
law 8440
subst 8357 8352 8318 8439 8441
+ 8341 1
+ 8332 8427
= 8443 8444
* 17 1703
+ 8446 5
+ 8447 1
+ 8446 8
= 8448 8449
all 8450
spec 23 8310 1768
spec 8451 8328 8452
spec 8445 5 8453
subst 8351 8353 8319 8442 8454
refl 8346
law 8456
subst 8350 8345 8319 8455 8457
+ 8342 1
+ 2993 8443
= 8459 8460
+ 8382 1
+ 2995 8
= 8462 8463
all 8464
spec 23 64 1768
spec 8465 8329 8466
spec 8461 5 8467
subst 8344 8346 8320 8458 8468
= 8324 42
= 8323 1
+ 8311 17
+ 64 8472
+ 51 112
* 8473 8474
+ 8334 112
+ 2993 8476
* 8477 7826
= 8478 1
+ 64 8310
+ 8480 8328
+ 2993 8332
+ 8482 1
+ 2993 8356
= 8483 8484
spec 8465 8310 8466
spec 8485 8328 8486
* 64 8474
* 8472 8474
+ 8488 8489
* 2993 7826
* 8476 7826
+ 8491 8492
= 8493 1
+ 8480 8489
+ 8482 8492
= 8496 8483
= 8492 1
+ 8311 8314
+ 8499 8315
+ 8334 8337
+ 8501 1
+ 8334 8370
= 8502 8503
spec 8435 8314 8436
spec 8504 8315 8505
* 8311 8474
* 17 8474
+ 8507 8508
* 8334 7826
* 112 7826
+ 8510 8511
= 8512 1
+ 8499 8508
+ 8501 8511
= 8515 8502
= 8511 1
+ 7680 2995
* 112 51
+ 8519 8333
= 8520 8388
spec 53 17 1768
refl 8518
law 8523
subst 8521 7680 17 8522 8524
* 112 231
+ 8519 729
= 8526 8527
* 127 8
+ 284 2659
= 8529 8530
all 8531
spec 74 17 1768
spec 8532 51 8533
spec 8528 112 8534
subst 8517 8518 8315 8525 8535
refl 8514
law 8537
subst 8516 8508 8315 8536 8538
+ 1 8511
= 8512 8540
= 8510 1
* 8311 51
* 8311 112
+ 8543 8544
* 8334 51
* 8334 127
+ 8546 8547
= 8548 1
+ 8311 8544
+ 8334 8547
= 8551 8363
= 8547 1
* 2995 112
* 1 8554
* 8333 127
* 5 8556
= 8557 59
* 8333 1
* 112 2659
= 8559 8560
* 284 1
* 127 59
= 8562 8563
all 8564
spec 86 17 1768
spec 8565 112 8566
spec 8561 112 8567
refl 8555
law 8569
subst 8558 8554 8313 8568 8570
* 8334 1
* 5 8559
= 8572 8573
spec 85 2995 8182
spec 8574 112 8575
subst 8553 8555 8314 8571 8576
refl 8550
law 8578
subst 8552 8544 8314 8577 8579
+ 1 8547
= 8548 8581
spec 53 8311 1768
refl 8545
law 8584
subst 8582 8543 8311 8583 8585
subst 8549 8550 8499 8580 8586
* 8334 231
+ 8546 8572
= 8588 8589
* 8430 8
* 8430 5
* 8430 1
+ 8592 8593
= 8591 8594
all 8595
spec 74 8311 1768
spec 8596 51 8597
spec 8590 112 8598
subst 8542 8545 8499 8587 8599
refl 8509
law 8601
subst 8541 8507 8499 8600 8602
subst 8513 8514 8500 8539 8603
* 8476 1
+ 8572 729
= 8605 8606
* 8431 1
+ 8593 59
= 8608 8609
all 8610
spec 80 8311 1768
spec 8611 17 8612
spec 8607 8474 8613
subst 8498 8509 8500 8604 8614
subst 8498 8500 8328 8506 8615
refl 8495
law 8617
subst 8497 8489 8328 8616 8618
+ 1 8492
= 8493 8620
= 8491 1
* 64 51
* 64 112
+ 8623 8624
* 2993 51
* 2993 127
+ 8626 8627
= 8628 1
+ 64 8624
+ 2993 8627
= 8631 8349
* 2993 1
* 5 70
= 8633 8634
spec 85 5 8182
spec 8635 112 8636
refl 8630
law 8638
subst 8632 8624 8310 8637 8639
+ 1 8627
= 8628 8641
spec 53 64 1768
refl 8625
law 8644
subst 8642 8623 64 8643 8645
subst 8629 8630 8480 8640 8646
* 2993 231
+ 8626 8633
= 8648 8649
* 2995 8
* 2995 5
+ 8652 3059
= 8651 8653
all 8654
spec 74 64 1768
spec 8655 51 8656
spec 8650 112 8657
subst 8622 8625 8480 8647 8658
refl 8490
law 8660
subst 8621 8488 8480 8659 8661
subst 8494 8495 8481 8619 8662
* 8477 1
+ 8633 8605
= 8664 8665
* 8382 1
+ 3059 59
= 8667 8668
all 8669
spec 80 64 1768
spec 8670 8472 8671
spec 8666 8474 8672
subst 8479 8490 8481 8663 8673
subst 8479 8481 8330 8487 8674
* 8473 268
* 8477 245
= 8677 8664
= 245 1
+ 112 51
spec 8082 51 8083
= 1 7857
= 7857 1
+ 112 0
s 8684
= 7864 193
add0 112
law 8687
refl 8685
law 8689
subst 8686 8684 112 8688 8690
addS 112 0
law 8692
subst 8683 8685 268 8691 8693
refl 8680
law 8695
subst 8682 8680 268 8694 8696
subst 8679 8680 8474 8681 8697
refl 8676
law 8699
subst 8678 268 8474 8698 8700
* 1 245
= 8323 8702
= 8322 1
+ 64 8311
+ 8705 17
+ 2993 8334
+ 8707 1
+ 2993 8363
= 8708 8709
spec 8465 8311 8466
spec 8710 17 8711
= 8322 6091
= 8321 1
* 1 8373
* 5 25
+ 2993 59
= 8716 8717
spec 73 5 7731
spec 8718 2995 8719
= 8321 59
= 275 1
= 275 42
= 2659 8177
spec 66 112 1768
spec 8724 17 8725
refl 868
law 8727
subst 8723 314 2995 8726 8728
subst 8722 8382 8373 8391 8729
refl 871
law 8731
subst 8721 868 8373 8730 8732
subst 8714 8715 8705 8720 8733
refl 872
law 8735
subst 8713 871 8705 8734 8736
subst 8704 8706 8473 8712 8737
refl 873
law 8739
subst 8703 872 8473 8738 8740
subst 8471 8676 8475 8701 8741
subst 8471 8475 8330 8675 8742
refl 874
law 8744
subst 8470 873 8330 8743 8745
subst 8326 8331 8320 8469 8746
subst 8325 874 8320 8747 8745
+ 8314 8373
+ 8311 8749
+ 8310 8750
+ 64 8751
+ 17 8752
+ 17 8333
+ 8337 8754
+ 8334 8755
+ 8332 8756
+ 2993 8757
+ 112 8758
= 8759 1
+ 17 8751
+ 64 8761
+ 112 8757
+ 2993 8763
= 8764 8349
= 8763 1
+ 17 8750
+ 8310 8767
+ 112 8756
+ 8332 8769
= 8770 8356
= 8769 1
+ 17 8749
+ 8311 8773
+ 112 8755
+ 8334 8775
= 8776 8363
= 8775 1
+ 8314 8374
+ 112 8754
+ 8337 8780
= 8781 8370
refl 8779
law 8783
subst 8782 8374 8316 8381 8784
+ 112 8370
+ 8337 113
= 8786 8787
spec 8378 8314 8379
spec 8788 8373 8789
subst 8778 8779 8317 8785 8790
refl 8774
law 8792
subst 8777 8773 8317 8791 8793
+ 112 8363
+ 8334 113
= 8795 8796
spec 8378 8311 8379
spec 8797 8749 8798
subst 8772 8774 8318 8794 8799
refl 8768
law 8801
subst 8771 8767 8318 8800 8802
+ 112 8356
+ 8332 113
= 8804 8805
spec 8378 8310 8379
spec 8806 8750 8807
subst 8766 8768 8319 8803 8808
refl 8762
law 8810
subst 8765 8761 8319 8809 8811
+ 112 8349
+ 2993 113
= 8813 8814
spec 8378 64 8379
spec 8815 8751 8816
subst 8760 8762 8320 8812 8817
= 8308 113
= 8307 1
+ 1 3027
+ 51 8821
* 8822 8373
* 5 127
+ 5 8824
+ 51 8825
* 8826 8754
= 8827 1
+ 8310 8499
+ 64 8829
+ 8373 8830
+ 8332 8501
+ 2993 8832
+ 8754 8833
= 8834 1
+ 8314 2995
+ 8311 8836
+ 8310 8837
+ 64 8838
+ 5 8839
+ 8337 8333
+ 8334 8841
+ 8332 8842
+ 2993 8843
+ 17 8844
= 8845 1
+ 5 8838
+ 64 8847
+ 17 8843
+ 2993 8849
= 8850 8349
= 8849 1
+ 5 8837
+ 8310 8853
+ 17 8842
+ 8332 8855
= 8856 8356
= 8855 1
+ 5 8836
+ 8311 8859
+ 17 8841
+ 8334 8861
= 8862 8363
+ 17 8370
+ 8337 25
= 8864 8865
spec 7935 8314 7936
spec 8866 2995 8867
refl 8860
law 8869
subst 8863 8859 8749 8868 8870
+ 17 8363
+ 8334 25
= 8872 8873
spec 7935 8311 7936
spec 8874 8836 8875
subst 8858 8860 8750 8871 8876
refl 8854
law 8878
subst 8857 8853 8750 8877 8879
+ 17 8356
+ 8332 25
= 8881 8882
spec 7935 8310 7936
spec 8883 8837 8884
subst 8852 8854 8751 8880 8885
refl 8848
law 8887
subst 8851 8847 8751 8886 8888
+ 17 8349
+ 2993 25
= 8890 8891
spec 7935 64 7936
spec 8892 8838 8893
subst 8846 8848 8752 8889 8894
+ 2995 8830
+ 5 8896
+ 8333 8833
+ 17 8898
= 8899 25
= 8898 1
+ 2995 8829
+ 64 8902
+ 8333 8832
+ 2993 8904
= 8905 8349
= 8904 1
+ 2995 8499
+ 8310 8908
+ 8333 8501
+ 8332 8910
= 8911 8356
= 8910 1
+ 2995 8314
+ 8311 8914
+ 8333 8337
+ 8334 8916
= 8917 8363
spec 8389 8314 8390
refl 8915
law 8920
subst 8918 8914 8836 8919 8921
+ 8333 8363
+ 8334 8387
= 8923 8924
+ 7510 8
+ 7510 1
+ 5 8927
= 8926 8928
all 8929
spec 34 2995 1768
spec 8930 8311 8931
spec 8925 8314 8932
subst 8913 8915 8837 8922 8933
refl 8909
law 8935
subst 8912 8908 8837 8934 8936
+ 8333 8356
+ 8332 8387
= 8938 8939
spec 8930 8310 8931
spec 8940 8499 8941
subst 8907 8909 8838 8937 8942
refl 8903
law 8944
subst 8906 8902 8838 8943 8945
+ 8333 8349
+ 2993 8387
= 8947 8948
spec 8930 64 8931
spec 8949 8829 8950
subst 8901 8903 8839 8946 8951
refl 8897
law 8953
subst 8900 8896 8839 8952 8954
+ 8754 1
+ 17 8387
= 8956 8957
spec 7584 2995 7585
spec 8958 8830 8959
subst 8835 8897 8840 8955 8960
subst 8835 8840 8752 8895 8961
* 51 8373
* 8821 8373
+ 8963 8964
* 51 8754
* 8825 8754
+ 8966 8967
= 8968 1
+ 8373 8964
+ 8754 8967
= 8971 8956
= 8967 1
+ 8310 8314
+ 8705 8974
+ 8332 8337
+ 8707 8976
= 8977 1
+ 8311 8974
+ 64 8979
+ 8334 8976
+ 2993 8981
= 8982 8349
+ 8334 8356
+ 8332 8363
= 8984 8985
+ 8430 1
+ 5 8987
= 8433 8988
all 8989
spec 34 8311 1768
spec 8990 8310 8991
spec 8986 8314 8992
refl 8980
law 8994
subst 8983 8979 8829 8993 8995
spec 8710 8974 8711
subst 8978 8980 8830 8996 8997
* 3027 8373
+ 8715 8999
* 5 8754
* 8824 8754
+ 9001 9002
= 9003 1
+ 8705 8999
+ 8707 9002
= 9006 8708
= 9002 1
* 3027 5
* 3027 2995
+ 9009 9010
* 8824 17
* 8824 8333
+ 9012 9013
= 9014 1
+ 8310 9010
+ 8332 9013
= 9017 8356
= 9013 1
* 112 2995
* 1 9020
* 127 8333
* 5 9022
= 9023 59
= 9022 1
* 314 112
* 274 127
= 9027 8177
refl 9026
law 9029
subst 9028 314 2995 8726 9030
= 1 9027
* 274 1
* 127 729
= 9033 9034
all 8197
spec 86 112 1768
spec 9036 17 9037
spec 9035 112 9038
subst 9032 9026 9020 9039 9030
subst 9025 9026 8554 9031 9040
subst 9025 8554 8313 8568 9041
refl 9021
law 9043
subst 9024 9020 8313 9042 9044
* 8824 1
* 5 2659
= 9046 9047
spec 85 112 8182
spec 9048 2995 9049
subst 9019 9021 8314 9045 9050
refl 9016
law 9052
subst 9018 9010 8314 9051 9053
+ 1 9013
= 9014 9055
= 9012 1
* 1 148
* 5 146
= 9059 59
spec 8724 5 8725
refl 9058
law 9062
subst 9060 148 1773 9061 9063
spec 9048 5 9049
subst 9057 9058 8310 9064 9065
refl 9011
law 9067
subst 9056 9009 8310 9066 9068
subst 9015 9016 8974 9054 9069
* 8824 25
+ 9012 9046
= 9071 9072
* 2988 8
* 2988 5
* 2988 1
+ 9075 9076
= 9074 9077
all 9078
spec 74 3027 1768
spec 9079 5 9080
spec 9073 2995 9081
subst 9008 9011 8974 9070 9082
refl 9005
law 9084
subst 9007 8999 8974 9083 9085
+ 1 9002
= 9003 9087
refl 9000
law 9089
subst 9088 8715 8705 8720 9090
subst 9004 9005 8975 9086 9091
* 8825 1
+ 59 9046
= 9093 9094
spec 79 3027 7757
spec 9095 8373 9096
subst 8973 9000 8975 9092 9097
subst 8973 8975 8830 8998 9098
refl 8970
law 9100
subst 8972 8964 8830 9099 9101
+ 1 8967
= 8968 9103
= 8966 1
* 51 2995
+ 456 9106
* 51 8333
+ 4853 9108
= 9109 1
+ 5 9106
+ 17 9108
= 9112 25
spec 56 2995 1768
refl 9111
law 9115
subst 9113 9106 2995 9114 9116
+ 1 9108
= 9109 9118
spec 56 5 1768
refl 9107
law 9121
subst 9119 456 5 9120 9122
subst 9110 9111 8373 9117 9123
* 51 25
+ 4853 55
= 9125 9126
* 51 8
+ 456 55
= 9128 9129
all 9130
spec 74 51 1768
spec 9131 5 9132
spec 9127 2995 9133
subst 9105 9107 8373 9124 9134
refl 8965
law 9136
subst 9104 8963 8373 9135 9137
subst 8969 8970 8831 9102 9138
* 8826 1
+ 55 9093
= 9140 9141
spec 7849 8821 7850
spec 9142 8373 9143
subst 8828 8965 8831 9139 9144
subst 8828 8831 8752 8962 9145
* 8822 868
* 8826 275
= 9148 9140
refl 9147
law 9150
subst 9149 868 8373 8730 9151
* 1 275
= 8307 9153
= 655 1
+ 8821 51
+ 8825 51
= 9157 1
+ 51 3027
+ 1 9159
+ 5 231
+ 51 8
= 9161 9162
spec 34 1 1768
spec 33 51 9164
spec 9163 3027 9165
+ 3027 51
+ 1 9167
+ 8824 51
+ 5 9169
= 9170 8
+ 8824 1
+ 1 8824
= 9172 9173
spec 15 3027 1768
spec 9174 51 9175
refl 9168
law 9177
subst 9171 9167 9159 9176 9178
+ 8825 1
+ 5 9172
= 9180 9181
spec 22 3027 7626
spec 9182 51 9183
subst 9158 9168 9160 9179 9184
subst 9158 9160 8822 9166 9185
s 8821
= 1 9157
+ 8821 0
s 9189
+ 8825 0
s 9191
= 9192 193
add0 8821
law 9194
refl 9190
law 9196
subst 9193 9189 8821 9195 9197
addS 8821 0
law 9199
subst 9158 9190 9187 9198 9200
refl 9156
law 9202
subst 9188 9156 9187 9201 9203
= 655 193
= 253 1
* 8474 1
* 7826 5
= 9208 1
+ 55 729
+ 456 284
= 9211 1
+ 1 729
+ 5 284
= 9214 8
spec 8724 1 8725
refl 9213
law 9217
subst 9215 729 3027 9216 9218
+ 1 284
= 9211 9220
refl 9210
law 9222
subst 9221 55 1 8242 9223
subst 9212 9213 8821 9219 9224
* 7826 1
+ 55 2659
= 9226 9227
spec 7849 112 7850
spec 9228 1 9229
subst 9209 9210 8821 9225 9230
= 253 64
refl 364
law 9233
subst 9232 268 8474 8698 9234
subst 9206 9207 8821 9231 9235
refl 867
law 9237
subst 9205 364 8821 9236 9238
subst 9155 9187 9156 9204 9239
subst 9155 9156 8822 9186 9240
refl 869
law 9242
subst 9154 867 8822 9241 9243
subst 8820 9147 8823 9152 9244
subst 8820 8823 8752 9146 9245
refl 870
law 9247
subst 8819 869 8752 9246 9248
subst 8309 8753 8320 8818 9249
subst 8309 8320 874 8748 9250
gen 9251
gen 9252
gen 9253
gen 9254
mp 879 8306 9255
intro 9256
imp 349 7026
all 9258
imp 9259 89
all 9260
imp 9261 89
imp 204 9262
all 9263
spec 9263 1 1768
spec 92 1 1768
mp 92 9265 9266
intro 9267
imp 376 7026
all 9269
imp 9270 89
all 9271
imp 9272 89
imp 241 9273
imp 9263 9274
all 9275
= 7 0
imp 9277 89
all 9278
imp 9279 89
imp 9280 857
all 9281
imp 9282 89
all 9283
imp 9284 89
imp 97 9285
ind 9263
* 6 112
s 9288
* 9289 1
* 392 0
s 9291
= 9290 9292
imp 9293 89
all 9294
imp 9295 89
imp 9280 9296
all 9297
spec 9283 0 1768
spec 181 1 1768
imp 97 186
imp 474 9301
imp 108 4944
imp 1348 9303
all 9304
spec 125 193 1768
spec 9305 0 9306
spec 9302 1 9307
mp 9280 9308 1768
spec 97 1 1768
mp 97 9309 9310
mp 180 9300 9311
intro 9312
dne 9313
intro 9314
gen 9315
mp 9298 9299 9316
intro 9317
intro 9318
mp 9286 9287 9319
spec 6965 5 6966
mp 102 9321 6968
mp 241 9322 1768
mp 204 1768 9323
= 7 245
imp 9325 89
all 9326
imp 9327 89
* 6449 17
s 9329
= 7036 9330
imp 9331 89
all 9332
imp 9333 89
imp 9328 9334
all 9335
imp 9336 89
all 9337
imp 9338 89
* 813 5
= 9340 7254
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
= 113 112
imp 9347 89
all 9348
imp 9349 89
* 919 5
= 9351 7266
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 313 9358
imp 7192 9359
imp 6447 9360
imp 6440 9361
imp 5976 6497
imp 235 9363
all 9364
* 996 5
s 7292
= 9366 9367
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 241 9374
imp 6578 9375
imp 9365 9376
imp 6493 9377
all 9378
= 231 590
imp 9380 89
all 9381
imp 9382 89
= 59 1001
imp 9384 89
all 9385
imp 9386 89
imp 797 9387
imp 235 9388
all 9389
* 1029 5
* 5671 1
s 9392
= 9391 9393
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 241 9400
imp 808 9401
imp 9390 9402
imp 9383 9403
all 9404
all 9405
spec 829 112 1768
spec 9406 17 9407
spec 9379 17 9408
spec 9362 5 9409
mp 793 9410 1768
mp 804 9411 1768
spec 92 17 1768
mp 9350 9412 9413
mp 1051 9414 1768
= 7 248
imp 9416 89
all 9417
imp 9418 89
* 7397 17
s 9420
= 7429 9421
imp 9422 89
all 9423
imp 9424 89
imp 9419 9425
all 9426
imp 9427 89
all 9428
imp 9429 89
= 7 554
imp 9431 89
all 9432
imp 9433 89
* 6718 1
* 6749 17
s 9436
= 9435 9437
imp 9438 89
all 9439
imp 9440 89
imp 9434 9441
all 9442
imp 9443 89
all 9444
imp 9445 89
* 127 9421
+ 9447 17
* 7397 9448
s 9449
= 7429 9450
imp 9451 89
all 9452
imp 9453 89
imp 9419 9454
all 9455
* 17 7254
+ 9457 1
spec 9444 9458 1768
* 1029 1
= 9460 5
imp 9461 89
all 9462
imp 9463 89
s 7502
* 7090 9465
* 112 9465
+ 9467 5
* 6449 9468
s 9469
= 1 9450
* 7397 1
s 9472
* 127 9473
+ 9474 1
* 7397 9475
s 9476
* 7399 9473
= 9477 9478
* 6749 1
s 9480
* 5 9481
+ 9482 1
* 6749 9483
s 9484
* 6749 5
s 9486
* 9487 9481
= 9485 9488
all 9489
spec 840 6449 1768
spec 9490 112 9491
spec 9479 5 9492
refl 9470
law 9494
subst 9471 9470 9466 9493 9495
= 1 127
imp 9497 89
* 7399 9421
= 7429 9499
imp 9500 89
all 9501
imp 9502 89
* 6749 247
s 9504
= 9460 9505
imp 9506 89
all 9507
imp 9508 89
* 9505 5
= 9460 9510
imp 9511 89
all 9512
imp 9513 89
imp 9509 9514
= 7349 17
imp 9516 89
all 9517
imp 9518 89
= 7349 69
imp 9520 89
all 9521
imp 9522 89
imp 9519 9523
all 9524
* 193 553
s 9526
spec 740 9527 1768
spec 9525 7090 9528
spec 9515 9465 9529
= 9435 9505
imp 9531 89
all 9532
imp 9533 89
imp 7426 9534
spec 9535 1 1768
spec 210 1 1768
spec 209 127 9537
spec 743 1 1768
spec 742 127 9539
mp 9419 9540 1768
mp 2884 9538 9541
mp 9498 9542 1768
mp 283 9536 9543
mp 7433 9530 9544
mp 9503 1768 9545
intro 9546
* 6749 112
s 9548
* 9505 9549
= 9435 9550
imp 9551 89
all 9552
imp 9553 89
subst 2661 1 127 1768 2812
* 554 1001
s 9556
* 9557 1
= 9558 5
imp 9559 89
all 9560
imp 9561 89
* 9465 7090
= 1 9499
* 7399 1
* 1 7399
= 9565 9566
spec 66 7090 1768
spec 9567 9465 9568
refl 9466
law 9570
subst 9564 9466 9563 9569 9571
* 5641 1
= 9573 9421
imp 9574 89
all 9575
imp 9576 89
= 9558 9549
imp 9578 89
all 9579
imp 9580 89
* 9549 5
= 9558 9582
imp 9583 89
all 9584
imp 9585 89
imp 9581 9586
* 1103 1034
s 9588
* 9589 1
= 9590 17
imp 9591 89
all 9592
imp 9593 89
= 9590 69
imp 9595 89
all 9596
imp 9597 89
imp 9594 9598
all 9599
spec 740 5612 1768
spec 9600 9465 9601
spec 9587 7090 9602
* 5612 17
= 9604 9465
spec 9575 17 1768
mp 9605 9606 1768
intro 9607
mp 9577 9603 9608
subst 9562 9563 9466 9572 9609
subst 9554 127 1 9555 9610
mp 9503 1768 9611
intro 9612
mp 9498 9547 9613
intro 9614
dne 9615
subst 9464 9466 9470 9496 9616
intro 9617
gen 9618
mp 9456 9459 9619
intro 9620
mp 9446 1768 9621
intro 9622
gen 9623
mp 9343 1768 9624
intro 9625
dne 9626
mp 9430 1768 9627
intro 9628
gen 9629
mp 9346 9415 9630
intro 9631
dne 9632
mp 9339 1768 9633
intro 9634
gen 9635
mp 9261 9324 9636
intro 9637
dne 9638
intro 9639
intro 9640
gen 9641
mp 9276 9320 9642
mp 9264 9268 9643
intro 9644
intro 9645
gen 9646
gen 9647
mp 866 9257 9648
intro 9649
s 148
* 17 9651
+ 9652 5
* 112 9653
s 9654
= 9655 1
* 17 17
* 5 9657
* 1 9658
* 1 17
+ 9660 2993
+ 9659 9661
+ 51 9662
s 314
* 9664 9651
= 1 9665
= 9665 1
+ 51 2993
+ 51 9660
* 9668 9669
+ 51 2995
+ 51 1773
* 9671 9672
= 9673 1
+ 9659 2993
+ 9669 9675
* 5 8313
+ 9677 2995
+ 9672 9678
= 9679 1
+ 9660 9675
+ 51 9681
+ 1773 9678
+ 51 9683
= 9684 231
+ 9677 1
+ 1773 9686
+ 1773 1
+ 9677 9688
= 9687 9689
+ 1689 8
+ 5 1690
= 9691 9692
all 9693
spec 34 9660 1768
spec 9694 9659 9695
spec 9690 2993 9696
refl 9682
law 9698
subst 9685 9681 9662 9697 9699
+ 9672 1
+ 51 9688
= 9701 9702
+ 7845 1
= 9704 9162
all 9705
spec 23 51 1768
spec 9706 9660 9707
spec 9703 9675 9708
subst 9680 9682 9663 9700 9709
* 51 9669
* 2993 9669
+ 9711 9712
* 51 9672
* 2995 9672
+ 9714 9715
= 9716 1
+ 9669 9712
+ 9672 9715
= 9719 9701
= 9715 1
+ 2993 9659
+ 2995 1
+ 1 2995
= 9723 9724
spec 15 2993 1768
spec 9725 9659 9726
* 2993 9660
+ 8626 9728
* 2995 51
* 2995 1773
+ 9730 9731
= 9732 1
+ 2993 9728
+ 2995 9731
= 9735 9723
= 9731 1
* 1 9657
* 5 9738
* 5 8312
* 17 9740
= 9741 1
* 64 9657
spec 8635 9657 8636
* 59 9657
* 69 8312
* 1 8312
= 9746 9747
= 70 9660
spec 66 5 1768
spec 9749 1 9750
refl 9745
law 9752
subst 9748 59 64 9751 9753
= 1 9746
spec 3019 1 3020
spec 84 9657 9756
subst 9755 9745 9739 9757 9753
subst 9742 9745 9743 9754 9758
subst 9742 9743 9659 9744 9759
* 17 9660
* 5 9761
* 112 1773
* 17 9763
= 9764 70
= 9763 1
* 9660 17
* 1773 1
* 5 729
= 9768 9769
spec 85 17 8182
spec 9770 17 9771
* 70 17
* 148 112
= 9774 3027
spec 3050 1 3051
refl 9773
law 9777
subst 9775 70 9660 9776 9778
= 1 9774
spec 8565 1 8566
spec 3018 17 9781
subst 9780 9773 9761 9782 9778
subst 9766 9773 9767 9779 9783
subst 9766 9767 9738 9772 9784
refl 9762
law 9786
subst 9765 9761 9738 9785 9787
spec 3061 9660 3062
subst 9737 9762 9739 9788 9789
subst 9737 9739 9659 9760 9790
refl 9734
law 9792
subst 9736 9728 9659 9791 9793
+ 1 9731
= 9732 9795
spec 53 2993 1768
refl 9729
law 9798
subst 9796 8626 2993 9797 9799
subst 9733 9734 9722 9794 9800
* 2995 231
+ 9730 3059
= 9802 9803
* 8333 8
* 8333 5
+ 9806 8559
= 9805 9807
all 9808
spec 74 2993 1768
spec 9809 51 9810
spec 9804 9660 9811
subst 9721 9729 9722 9801 9812
subst 9721 9722 9675 9727 9813
refl 9718
law 9815
subst 9720 9712 9675 9814 9816
+ 1 9715
= 9716 9818
= 9714 1
* 51 51
* 51 9660
+ 9821 9822
* 51 1773
+ 9821 9824
= 9825 1
+ 51 9822
+ 51 9824
= 9828 231
spec 56 9660 1768
refl 9827
law 9831
subst 9829 9822 9660 9830 9832
+ 1 9824
= 9825 9834
spec 56 51 1768
refl 9823
law 9837
subst 9835 9821 51 9836 9838
subst 9826 9827 9669 9833 9839
* 51 231
+ 9821 55
= 9841 9842
spec 9131 51 9132
spec 9843 9660 9844
subst 9820 9823 9669 9840 9845
refl 9713
law 9847
subst 9819 9711 9669 9846 9848
subst 9717 9718 9676 9817 9849
* 9671 1
+ 55 3059
= 9851 9852
spec 7849 2993 7850
spec 9853 9669 9854
subst 9674 9713 9676 9850 9855
subst 9674 9676 9663 9710 9856
* 9668 831
* 9671 9651
= 9859 9851
= 9651 1
+ 9660 51
+ 1 1773
= 9688 9863
spec 15 9660 1768
spec 9864 51 9865
s 9660
+ 1773 51
= 1 9868
= 9868 1
+ 9660 0
s 9871
s 1774
= 9873 193
add0 9660
law 9875
refl 9872
law 9877
subst 9874 9871 9660 9876 9878
addS 9660 0
law 9880
subst 9870 9872 9867 9879 9881
refl 9862
law 9883
subst 9869 9862 9867 9882 9884
= 9651 193
refl 831
law 9887
subst 9886 70 9660 9776 9888
subst 9861 9867 9862 9885 9889
subst 9861 9862 9669 9866 9890
refl 9858
law 9892
subst 9860 831 9669 9891 9893
* 1 9651
= 9665 9895
= 9664 1
+ 2993 51
spec 9725 51 9726
s 2993
+ 2995 51
= 1 9901
= 9901 1
+ 2993 0
s 9904
+ 2995 0
s 9906
= 9907 193
add0 2993
law 9909
refl 9905
law 9911
subst 9908 9904 2993 9910 9912
addS 2993 0
law 9914
subst 9903 9905 9900 9913 9915
refl 9898
law 9917
subst 9902 9898 9900 9916 9918
= 9664 193
refl 836
law 9921
subst 9920 69 2993 3052 9922
subst 9897 9900 9898 9919 9923
subst 9897 9898 9668 9899 9924
refl 837
law 9926
subst 9896 836 9668 9925 9927
subst 9667 9858 9670 9894 9928
subst 9667 9670 9663 9857 9929
subst 9666 837 9663 9930 9927
+ 9662 51
+ 1773 2995
+ 9677 9933
+ 9934 51
= 9935 1
+ 51 9661
+ 9659 9937
+ 9677 231
+ 51 9686
= 9939 9940
* 17 8336
+ 9942 8
+ 9942 1
+ 5 9944
= 9943 9945
all 9946
spec 34 9659 1768
spec 9947 51 9948
spec 9941 9661 9949
+ 9661 51
+ 9659 9951
+ 9933 51
+ 9677 9953
= 9954 9686
= 9953 1
+ 9660 9668
+ 1773 231
= 9958 9702
spec 9694 51 9695
spec 9959 2993 9960
+ 9660 9898
+ 1773 9901
= 9963 9688
refl 9962
law 9965
subst 9964 9898 9668 9899 9966
+ 9933 1
+ 1773 9723
= 9968 9969
+ 1689 5
+ 9971 1
= 9972 9691
all 9973
spec 23 9660 1768
spec 9974 2993 9975
spec 9970 51 9976
subst 9956 9962 9957 9967 9977
subst 9956 9957 9937 9961 9978
refl 9952
law 9980
subst 9955 9951 9937 9979 9981
+ 9934 1
+ 9677 9968
= 9983 9984
+ 9942 5
+ 9986 1
= 9987 9943
all 9988
spec 23 9659 1768
spec 9989 9661 9990
spec 9985 51 9991
subst 9936 9952 9938 9982 9992
subst 9936 9938 9663 9950 9993
s 9662
= 1 9935
+ 9662 0
s 9997
+ 9934 0
s 9999
= 10000 193
add0 9662
law 10002
refl 9998
law 10004
subst 10001 9997 9662 10003 10005
addS 9662 0
law 10007
subst 9936 9998 9995 10006 10008
refl 9932
law 10010
subst 9996 9932 9995 10009 10011
= 9655 193
= 9654 1
* 1 2993
+ 10015 5
+ 1 10016
* 17 10017
* 5 2995
+ 10019 17
+ 5 10020
* 112 10021
= 10022 1
* 17 10016
+ 70 10024
* 112 10020
+ 148 10026
= 10027 1
+ 9660 10024
+ 1773 10026
= 10030 9688
= 10026 1
* 17 10015
+ 10033 69
* 112 10019
+ 10035 314
= 10036 1
+ 9659 69
+ 9677 314
= 10039 9686
refl 10038
law 10041
subst 10040 69 2993 3052 10042
+ 1 314
= 10036 10044
= 10035 1
* 17 2993
* 1 10047
* 5 9020
= 10049 59
= 9020 1
* 2993 17
spec 3061 17 3062
* 69 17
= 9026 3027
refl 10054
law 10056
subst 10055 69 2993 3052 10057
= 1 9026
* 314 1
* 112 70
= 10060 10061
spec 8565 5 8566
spec 10062 17 10063
subst 10059 10054 10047 10064 10057
subst 10051 10054 10052 10058 10065
subst 10051 10052 9658 10053 10066
refl 10048
law 10068
subst 10050 10047 9658 10067 10069
* 9660 2993
spec 9770 2993 9771
* 70 2993
* 148 2995
= 10074 8311
refl 10073
law 10076
subst 10075 70 9660 9776 10077
= 1 10074
spec 3018 2993 9781
subst 10079 10073 10033 10080 10077
subst 10046 10073 10071 10078 10081
subst 10046 10071 10048 10072 10082
subst 10046 10048 9659 10070 10083
refl 10034
law 10085
subst 10045 10033 9659 10084 10086
subst 10037 10038 9675 10043 10087
+ 10019 1
* 112 10089
+ 10035 729
= 10090 10091
spec 8532 10015 8533
spec 10092 5 10093
subst 10032 10034 9675 10088 10094
refl 10029
law 10096
subst 10031 10024 9675 10095 10097
+ 1 10026
= 10027 10099
refl 10025
law 10101
subst 10100 70 9660 9776 10102
subst 10028 10029 9681 10098 10103
spec 8532 1 8533
spec 7693 10016 10105
subst 10023 10025 9681 10104 10106
subst 10023 9681 9662 9697 10107
= 9654 729
= 9653 1
+ 10016 1
+ 10020 5
= 10112 1
+ 10015 13
+ 10019 8
+ 5 10089
= 10115 10116
* 17 8333
+ 10118 8
+ 10118 1
+ 5 10120
= 10119 10121
all 10122
spec 34 10015 1768
spec 10123 1 10124
spec 10117 5 10125
+ 10015 8
+ 10019 18
= 10128 10089
refl 10127
law 10130
subst 10129 8 13 7893 10131
+ 10020 1
+ 10019 25
= 10133 10134
+ 10118 5
+ 10136 1
= 10137 10119
all 10138
spec 23 10015 1768
spec 10139 5 10140
spec 10135 1 10141
subst 10113 10127 10114 10132 10142
subst 10113 10114 10017 10126 10143
= 9653 13
= 9652 1
* 5 9669
* 17 9672
= 10148 1
+ 5 10015
spec 6999 10015 7000
* 5 9660
+ 7677 10152
* 17 1773
+ 7680 10154
= 10155 1
+ 5 10152
+ 17 10154
= 10158 25
= 10154 1
* 64 17
spec 8635 17 8636
* 59 17
* 69 112
= 10164 3027
refl 10163
law 10166
subst 10165 59 64 9751 10167
= 1 10164
spec 84 17 9756
subst 10169 10163 10152 10170 10167
subst 10160 10163 10161 10168 10171
subst 10160 10161 10015 10162 10172
refl 10157
law 10174
subst 10159 10152 10015 10173 10175
+ 1 10154
= 10155 10177
refl 10153
law 10179
subst 10178 7677 5 7703 10180
subst 10156 10157 10150 10176 10181
spec 7710 9660 7711
subst 10149 10153 10150 10182 10183
subst 10149 10150 10016 10151 10184
= 9652 70
refl 832
law 10187
subst 10186 831 9669 9891 10188
subst 10146 10147 10016 10185 10189
refl 833
law 10191
subst 10145 832 10016 10190 10192
subst 10110 10111 10017 10144 10193
refl 834
law 10195
subst 10109 833 10017 10194 10196
subst 10014 10018 9662 10108 10197
refl 835
law 10199
subst 10013 834 9662 10198 10200
subst 9656 9995 9932 10012 10201
subst 9656 9932 9663 9994 10202
subst 9656 9663 837 9931 10203
gen 10204
gen 10205
gen 10206
mp 841 9650 10207
intro 10208
* 4959 5
* 5612 1
s 10211
= 10210 10212
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
= 58 247
imp 10220 89
all 10221
spec 6446 193 1768
spec 528 1 1768
mp 528 10223 10224
imp 965 186
imp 6281 10226
spec 9305 17 9306
spec 10227 112 10228
+ 193 5
= 10230 17
spec 347 5 1768
+ 6 17
= 10233 1
+ 51 13
+ 168 5
= 1 10236
= 10236 1
+ 51 17
+ 10239 5
= 10240 1
+ 51 18
= 10242 231
refl 9162
law 10244
subst 10243 8 13 7893 10245
+ 10239 1
+ 51 25
= 10247 10248
spec 9706 5 9707
spec 10249 1 10250
subst 10241 9162 10235 10246 10251
= 10236 13
= 168 1
+ 5 51
spec 6999 51 7000
+ 17 51
= 1 10257
= 10257 1
+ 5 0
s 10260
+ 17 0
s 10262
= 10263 193
add0 5
law 10265
refl 10261
law 10267
subst 10264 10260 5 10266 10268
addS 5 0
law 10270
subst 10259 10261 6 10269 10271
refl 10255
law 10273
subst 10258 10255 6 10272 10274
subst 10254 10255 7845 10256 10275
refl 7
law 10277
subst 10253 6 7845 10276 10278
subst 10238 9704 10235 10252 10279
subst 10237 7 10235 10280 10278
+ 231 5
spec 9706 1 9707
spec 9705 5 10283
= 10233 42
= 6 1
+ 1 51
spec 15 1 1768
spec 14 51 10288
= 1 10255
= 10255 1
+ 1 0
s 10292
= 10261 193
add0 1
law 10295
refl 10293
law 10297
subst 10294 10292 1 10296 10298
addS 1 0
law 10300
subst 10291 10293 193 10299 10301
refl 10287
law 10303
subst 10290 10287 193 10302 10304
subst 10286 10287 231 10289 10305
refl 10230
law 10307
subst 10285 193 231 10306 10308
subst 10234 10282 10235 10284 10309
subst 10234 10235 7 10281 10310
subst 10234 7 17 1768 10311
mp 10231 10232 10312
intro 10313
mp 349 10229 10314
mp 1391 10315 1768
mp 313 10225 10316
* 6600 5
s 9573
= 10318 10319
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
* 4959 1
* 4958 4958
* 4958 10328
s 10329
= 10327 10330
imp 10331 89
all 10332
= 231 4958
imp 10334 89
all 10335
imp 10336 89
spec 781 809 1768
= 231 253
imp 10339 89
all 10340
imp 10341 89
imp 235 10342
imp 7200 10343
spec 646 168 1768
spec 10344 247 10345
mp 7196 10346 7231
mp 6493 10347 1768
mp 10337 10338 10348
* 248 1001
s 10350
* 10351 5
s 9558
= 10352 10353
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
* 245 17
* 245 6599
* 10361 10362
+ 10363 5
* 6600 10364
= 10365 10319
imp 10366 89
all 10367
imp 10368 89
* 268 4958
* 4295 10370
+ 10371 1
spec 10358 10372 1768
* 4959 10372
* 5612 10371
s 10375
= 10374 10376
spec 10367 10371 1768
= 10365 1
* 4959 10371
+ 10380 10327
* 6600 10363
+ 10382 10318
= 10383 1
+ 10380 10330
* 6599 6599
* 6599 10386
s 10387
+ 10382 10388
= 10389 1
* 918 10371
s 10391
+ 10380 10392
* 5525 10363
s 10394
+ 10382 10395
= 10396 1
+ 4959 918
* 10398 10371
s 10399
+ 6600 5525
* 10401 10363
s 10402
* 1 10363
s 10404
= 10403 10405
= 1 5641
= 5641 1
+ 268 168
* 10409 553
s 10410
+ 245 268
* 10412 590
s 10413
= 10414 1
+ 4958 918
s 10416
= 1 10401
+ 6600 1
+ 6599 1
s 10420
= 10419 10421
spec 11 4958 1768
spec 10422 918 10423
refl 10398
law 10425
subst 10418 10398 10417 10424 10426
= 10414 193
* 10412 1
+ 256 364
= 10429 10430
+ 248 5
* 10432 1
* 248 1
+ 10434 59
= 10433 10435
all 10436
spec 80 268 1768
spec 10437 168 10438
spec 10431 553 10439
refl 10411
law 10441
subst 10428 10410 10416 10440 10442
subst 10415 10417 10398 10427 10443
s 3819
= 5641 10445
+ 268 17
s 10447
= 1 10412
addS 268 17
law 10450
refl 10409
law 10452
subst 10449 10409 10448 10451 10453
= 248 193
+ 245 112
= 1 10456
refl 10447
law 10458
subst 10457 10447 127 1768 10459
refl 245
law 10461
subst 10455 127 10447 10460 10462
subst 7856 10448 10409 10454 10463
refl 5612
law 10465
subst 10446 245 10409 10464 10466
subst 10408 10411 10398 10444 10467
subst 10407 5612 10398 10468 10466
refl 10400
law 10470
subst 10406 10398 5612 10469 10471
+ 10380 10391
s 10473
+ 10382 10394
s 10475
= 10476 193
= 1 10402
* 10401 1
* 6600 1
* 5525 1
+ 10480 10481
= 10479 10482
+ 10351 5
* 10484 1
* 10351 1
+ 10486 59
= 10485 10487
all 10488
spec 80 4959 1768
spec 10489 918 10490
spec 10483 10371 10491
refl 10399
law 10493
subst 10478 10399 10473 10492 10494
refl 10474
law 10496
subst 10477 10473 10399 10495 10497
addS 10380 10391
law 10499
subst 10397 10474 10400 10498 10500
subst 10397 10400 10376 10472 10501
+ 10382 193
= 10389 10503
= 1 10394
= 10394 1
* 168 4295
* 553 10370
* 10507 10508
* 590 10362
* 1 10510
= 10511 10387
* 268 10361
= 1 10513
= 10513 1
* 268 475
* 245 4677
= 10517 256
refl 10516
law 10519
subst 10518 475 553 1768 10520
+ 10019 1773
+ 2993 10522
+ 5 10523
= 1 10517
= 10517 1
+ 5 2993
* 8474 10527
* 7826 8315
= 10529 1
+ 10527 10522
+ 8315 1
+ 17 9723
= 10532 10533
spec 7584 2993 7585
spec 10534 10522 10535
* 51 10527
* 112 10527
+ 10537 10538
* 51 8315
* 127 8315
+ 10540 10541
= 10542 1
+ 10527 10538
+ 8315 10541
= 10545 10532
= 10541 1
+ 1773 10019
+ 1 1689
= 1690 10549
spec 15 1773 1768
spec 10550 10019 10551
* 112 2993
+ 148 10553
* 127 2995
+ 146 10555
= 10556 1
+ 1773 10553
+ 1689 10555
= 10559 1690
= 10555 1
* 5 314
* 17 274
= 10563 70
refl 10562
law 10565
subst 10564 314 2995 8726 10566
* 1773 17
* 1689 1
* 17 2659
= 10569 10570
spec 3019 112 3020
spec 10571 17 10572
* 148 17
* 146 112
= 10575 3027
refl 10574
law 10577
subst 10576 148 1773 9061 10578
= 1 10575
* 146 1
* 127 70
= 10581 10582
spec 9036 5 9037
spec 10583 17 10584
subst 10580 10574 10553 10585 10578
subst 10561 10574 10568 10579 10586
subst 10561 10568 10562 10573 10587
subst 10561 10562 10019 10567 10588
refl 10558
law 10590
subst 10560 10553 10019 10589 10591
+ 1 10555
= 10556 10593
refl 10554
law 10595
subst 10594 148 1773 9061 10596
subst 10557 10558 10548 10592 10597
* 127 25
+ 146 2659
= 10599 10600
* 247 8
+ 3023 7842
= 10602 10603
all 10604
spec 74 112 1768
spec 10605 5 10606
spec 10601 2993 10607
subst 10547 10554 10548 10598 10608
subst 10547 10548 10522 10552 10609
refl 10544
law 10611
subst 10546 10538 10522 10610 10612
+ 1 10541
= 10542 10614
= 10540 1
* 51 2993
+ 456 10617
+ 4853 9106
= 10619 1
+ 5 10617
+ 17 9106
= 10622 25
spec 56 2993 1768
refl 10621
law 10625
subst 10623 10617 2993 10624 10626
+ 1 9106
= 10619 10628
refl 10618
law 10630
subst 10629 456 5 9120 10631
subst 10620 10621 10527 10627 10632
spec 9127 2993 9133
subst 10616 10618 10527 10633 10634
refl 10539
law 10636
subst 10615 10537 10527 10635 10637
subst 10543 10544 10531 10613 10638
spec 9228 10527 9229
subst 10530 10539 10531 10639 10640
subst 10530 10531 10524 10536 10641
* 8474 475
* 7826 4677
= 10644 9226
= 4677 1
* 10239 5
* 8474 17
= 10648 1
+ 456 69
+ 4853 314
= 10651 1
+ 5 69
+ 17 314
= 10654 25
refl 10653
law 10656
subst 10655 69 2993 3052 10657
= 10651 10044
refl 10650
law 10660
subst 10659 456 5 9120 10661
subst 10652 10653 10527 10658 10662
= 9207 9210
spec 7849 17 7850
spec 10664 5 10665
subst 10649 10650 10527 10663 10666
= 4677 9660
= 268 1
spec 6092 51 6093
= 1 8680
= 8680 1
= 8685 193
add0 17
law 10674
refl 10263
law 10676
subst 10673 10262 17 10675 10677
addS 17 0
law 10679
subst 10672 10263 168 10678 10680
refl 10257
law 10682
subst 10671 10257 168 10681 10683
subst 10669 10257 10239 10670 10684
refl 475
law 10686
subst 10668 168 10239 10685 10687
subst 10646 10647 10527 10667 10688
refl 10643
law 10690
subst 10645 475 10527 10689 10691
* 1 4677
= 10517 10693
subst 10694 268 8474 8698 10520
subst 10526 10643 10528 10692 10695
subst 10526 10528 10524 10642 10696
subst 10525 10516 10524 10697 10520
+ 5 1773
* 10239 10699
+ 17 1689
* 8474 10701
= 10702 1
+ 2993 10019
+ 10699 10704
+ 2995 10118
+ 10701 10706
= 10707 1
+ 1773 10704
+ 5 10709
+ 1689 10706
+ 17 10711
= 10712 25
= 10711 1
+ 2993 10548
+ 1689 10118
+ 2995 10716
= 10717 9723
refl 10715
law 10719
subst 10718 10548 10522 10552 10720
+ 1689 9723
+ 2995 1690
= 10722 10723
+ 1703 8
+ 5 1704
= 10725 10726
all 10727
spec 34 1773 1768
spec 10728 2993 10729
spec 10724 10019 10730
subst 10714 10715 10523 10721 10731
refl 10710
law 10733
subst 10713 10709 10523 10732 10734
+ 10701 1
+ 17 1690
= 10736 10737
spec 7584 1773 7585
spec 10738 10704 10739
subst 10708 10710 10524 10735 10740
* 51 10699
* 17 10699
+ 10742 10743
* 51 10701
* 112 10701
+ 10745 10746
= 10747 1
+ 10699 10743
+ 10701 10746
= 10750 10736
= 10746 1
+ 69 10154
* 112 1689
+ 314 10754
= 10755 1
+ 2993 10154
+ 2995 10754
= 10758 9723
= 10754 1
* 2993 112
spec 3061 112 3062
* 314 127
= 10763 8177
refl 10164
law 10765
subst 10764 69 2993 3052 10766
= 1 10763
spec 10062 112 10063
subst 10768 10164 10154 10769 10766
subst 10760 10164 10761 10767 10770
subst 10760 10761 10019 10762 10771
refl 10757
law 10773
subst 10759 10154 10019 10772 10774
+ 1 10754
= 10755 10776
refl 10753
law 10778
subst 10777 69 2993 3052 10779
subst 10756 10757 10704 10775 10780
* 112 25
+ 314 729
= 10782 10783
spec 8532 5 8533
spec 10784 1773 10785
subst 10752 10753 10704 10781 10786
refl 10749
law 10788
subst 10751 10743 10704 10787 10789
+ 1 10746
= 10747 10791
= 10745 1
+ 456 9824
* 51 1689
+ 4853 10795
= 10796 1
+ 5 9824
+ 17 10795
= 10799 25
spec 56 1773 1768
refl 10798
law 10802
subst 10800 9824 1773 10801 10803
+ 1 10795
= 10796 10805
refl 10794
law 10807
subst 10806 456 5 9120 10808
subst 10797 10798 10699 10804 10809
spec 9127 1773 9133
subst 10793 10794 10699 10810 10811
refl 10744
law 10813
subst 10792 10742 10699 10812 10814
subst 10748 10749 10705 10790 10815
spec 10664 10699 10665
subst 10703 10744 10705 10816 10817
subst 10703 10705 10524 10741 10818
* 10239 4295
* 8474 10361
= 10821 9207
= 10361 1
* 8474 5
* 7826 17
= 10825 1
+ 456 148
+ 4853 146
= 10828 1
+ 5 148
+ 17 146
= 10831 25
refl 10830
law 10833
subst 10832 148 1773 9061 10834
+ 1 146
= 10828 10836
refl 10827
law 10838
subst 10837 456 5 9120 10839
subst 10829 10830 10699 10835 10840
spec 9228 5 9229
subst 10826 10827 10699 10841 10842
= 10361 9660
refl 4295
law 10845
subst 10844 268 8474 8698 10846
subst 10823 10824 10699 10843 10847
refl 10820
law 10849
subst 10822 4295 10699 10848 10850
* 1 10361
= 10513 10852
refl 10507
law 10854
subst 10853 168 10239 10685 10855
subst 10515 10820 10700 10851 10856
subst 10515 10700 10524 10819 10857
subst 10515 10524 10516 10698 10858
subst 10515 10516 4958 10521 10859
subst 10514 10507 4958 10860 10855
* 6599 1
= 10862 10387
= 1 10510
= 10510 1
* 553 268
* 10866 4958
* 590 245
* 10868 6599
* 1 6599
= 10869 10870
spec 3833 268 3834
refl 10867
law 10873
subst 10871 10866 4958 10872 10874
= 1 10869
* 10868 1
* 590 256
= 10877 10878
spec 3864 268 3865
spec 10879 4958 10880
subst 10876 10867 10508 10881 10874
subst 10865 10867 10328 10875 10882
refl 10508
law 10884
subst 10864 10508 10328 10883 10885
refl 10329
law 10887
subst 10863 10328 10508 10886 10888
subst 10512 4958 10507 10861 10889
* 10361 1
* 5525 10891
* 10513 2976
= 10892 10893
* 5571 59
* 1001 1
* 253 10896
= 10895 10897
all 10898
* 248 17
* 10900 59
* 598 70
= 10901 10902
all 10903
all 10904
spec 788 168 1768
spec 10905 553 10906
spec 10899 4295 10907
spec 10894 10370 10908
subst 10506 10509 10329 10890 10909
refl 10391
law 10911
subst 10505 10391 10329 10910 10912
refl 10385
law 10914
subst 10504 10329 10391 10913 10915
subst 10390 10393 10376 10502 10916
+ 10382 1
= 10383 10918
refl 10381
law 10920
subst 10919 10327 10330 1768 10921
subst 10384 10385 10376 10917 10922
+ 10363 1
* 6600 10924
+ 10382 10480
= 10925 10926
* 10351 8
+ 10352 10486
= 10928 10929
all 10930
spec 74 4959 1768
spec 10931 10371 10932
spec 10927 1 10933
subst 10379 10381 10376 10923 10934
mp 10377 10378 10935
intro 10936
mp 10369 10373 10937
intro 10938
mp 10360 1768 10939
intro 10940
gen 10941
mp 10333 10349 10942
intro 10943
dne 10944
mp 10326 1768 10945
intro 10946
gen 10947
mp 10222 10317 10948
intro 10949
dne 10950
mp 10219 1768 10951
intro 10952
gen 10953
mp 240 1768 10954
intro 10955
dne 10956
intro 10957
intro 10958
intro 10959
intro 10960
gen 10961
gen 10962
gen 10963
gen 10964
mp 830 10209 10965
intro 10966
* 274 69
= 10968 1
* 112 83
* 112 69
* 127 10971
= 10972 1
* 112 8634
* 146 148
= 1 10975
spec 10583 70 10584
refl 784
law 10978
subst 10976 784 10974 10977 10979
= 10972 2659
= 10971 1
* 17 148
= 1 10983
= 10983 1
= 10983 70
refl 8634
law 10987
subst 10986 70 9660 9776 10988
subst 10985 10152 10015 10173 10989
subst 10984 8634 10015 10990 10988
* 17 64
= 10553 1
* 1 69
= 10562 59
refl 10994
law 10996
subst 10995 69 2993 3052 10997
* 9660 5
spec 9770 5 9771
* 70 5
= 10574 9660
refl 11001
law 11003
subst 11002 70 9660 9776 11004
= 1 10574
spec 3018 5 9781
subst 11006 11001 10992 11007 11004
subst 10993 11001 10999 11005 11008
subst 10993 10999 10994 11000 11009
subst 10993 10994 10015 10998 11010
= 10971 729
refl 83
law 11013
subst 11012 59 64 9751 11014
subst 10982 10992 10015 11011 11015
subst 10982 10015 8634 10991 11016
refl 10970
law 11018
subst 10981 83 8634 11017 11019
subst 10973 10974 784 10980 11020
spec 9035 59 9038
subst 10969 10970 784 11021 11022
gen 11023
gen 11024
gen 11025
gen 11026
mp 789 10967 11027
intro 11028
spec 236 1 1768
mp 235 11030 1768
* 17 9657
s 11032
= 625 11033
imp 11034 89
all 11035
imp 11036 89
s 59
* 6 11038
= 11039 776
spec 11035 11038 1768
s 64
* 193 11042
* 1 1
* 1 11044
s 11045
= 11043 11046
subst 2573 5 193 1768 2657
* 6 5
s 11049
* 5203 11050
= 11051 1
+ 11044 11045
+ 11044 11053
+ 11044 11054
+ 1 11055
+ 1 11056
+ 1 11057
+ 51 11058
+ 51 11059
* 193 193
* 193 11061
s 11062
* 6 6
* 6 11064
s 11065
= 1 11066
= 11066 1
+ 11059 51
+ 774 775
+ 774 11070
+ 774 11071
+ 5 11072
+ 5 11073
+ 5 11074
+ 51 11075
+ 11076 51
= 11077 1
+ 11058 51
+ 51 11079
+ 11075 51
+ 51 11081
= 11082 231
= 11081 1
+ 51 11057
+ 1 11085
spec 9163 11057 9165
+ 11057 51
+ 1 11088
+ 11074 51
+ 5 11090
= 11091 8
= 11090 1
+ 51 11056
+ 1 11094
spec 9163 11056 9165
+ 11056 51
+ 1 11097
+ 11073 51
+ 5 11099
= 11100 8
= 11099 1
+ 51 11055
+ 1 11103
spec 9163 11055 9165
+ 11055 51
+ 1 11106
+ 11072 51
+ 5 11108
= 11109 8
= 11108 1
+ 51 11054
+ 11044 11112
+ 774 231
+ 774 1
+ 51 11115
= 11114 11116
+ 9657 8
+ 9657 1
+ 5 11119
= 11118 11120
all 11121
spec 34 11044 1768
spec 11122 51 11123
spec 11117 11054 11124
+ 11054 51
+ 11044 11126
+ 11071 51
+ 774 11128
= 11129 11115
= 11128 1
+ 51 11053
+ 11044 11132
spec 11117 11053 11124
+ 11053 51
+ 11044 11135
+ 11070 51
+ 774 11137
= 11138 11115
= 11137 1
+ 51 11045
+ 11044 11141
spec 11117 11045 11124
+ 11045 51
+ 11044 11144
+ 775 51
+ 774 11146
= 11147 11115
+ 775 1
+ 1 775
= 11149 11150
spec 15 11045 1768
spec 11151 51 11152
refl 11145
law 11154
subst 11148 11144 11141 11153 11155
+ 11070 1
+ 774 11149
= 11157 11158
+ 9657 5
+ 11160 1
= 11161 11118
all 11162
spec 23 11044 1768
spec 11163 11045 11164
spec 11159 51 11165
subst 11140 11145 11142 11156 11166
subst 11140 11142 11132 11143 11167
refl 11136
law 11169
subst 11139 11135 11132 11168 11170
+ 11071 1
+ 774 11157
= 11172 11173
spec 11163 11053 11164
spec 11174 51 11175
subst 11131 11136 11133 11171 11176
subst 11131 11133 11112 11134 11177
refl 11127
law 11179
subst 11130 11126 11112 11178 11180
+ 11072 1
+ 774 11172
= 11182 11183
spec 11163 11054 11164
spec 11184 51 11185
subst 11111 11127 11113 11181 11186
subst 11111 11113 11103 11125 11187
refl 11107
law 11189
subst 11110 11106 11103 11188 11190
+ 11073 1
+ 5 11182
= 11192 11193
spec 22 11055 7626
spec 11194 51 11195
subst 11102 11107 11104 11191 11196
subst 11102 11104 11094 11105 11197
refl 11098
law 11199
subst 11101 11097 11094 11198 11200
+ 11074 1
+ 5 11192
= 11202 11203
spec 22 11056 7626
spec 11204 51 11205
subst 11093 11098 11095 11201 11206
subst 11093 11095 11085 11096 11207
refl 11089
law 11209
subst 11092 11088 11085 11208 11210
+ 11075 1
+ 5 11202
= 11212 11213
spec 22 11057 7626
spec 11214 51 11215
subst 11084 11089 11086 11211 11216
subst 11084 11086 11059 11087 11217
refl 11080
law 11219
subst 11083 11079 11059 11218 11220
+ 11076 1
+ 51 11212
= 11222 11223
spec 9706 11058 9707
spec 11224 51 11225
subst 11078 11080 11060 11221 11226
s 11059
= 1 11077
+ 11059 0
s 11230
+ 11076 0
s 11232
= 11233 193
add0 11059
law 11235
refl 11231
law 11237
subst 11234 11230 11059 11236 11238
addS 11059 0
law 11240
subst 11078 11231 11228 11239 11241
refl 11069
law 11243
subst 11229 11069 11228 11242 11244
= 11066 193
= 11065 1
+ 1 11044
+ 1 11248
+ 51 11249
* 231 11250
+ 5 774
+ 5 11252
+ 51 11253
* 7845 11254
= 11255 1
+ 1 11054
+ 11250 11257
+ 5 11071
+ 11254 11259
= 11260 1
+ 11249 11257
+ 51 11262
+ 11253 11259
+ 51 11264
= 11265 231
= 11264 1
+ 11248 11257
+ 1 11268
+ 11252 11259
+ 5 11270
= 11271 8
= 11270 1
+ 11044 11257
+ 1 11274
+ 774 11259
+ 5 11276
= 11277 8
+ 774 8
+ 5 11115
= 11279 11280
spec 11122 1 11123
spec 11281 11054 11282
refl 11275
law 11284
subst 11278 11274 11056 11283 11285
+ 11252 1
= 11287 11280
spec 22 11044 7626
spec 11288 11257 11289
subst 11273 11275 11057 11286 11290
refl 11269
law 11292
subst 11272 11268 11057 11291 11293
+ 11253 1
+ 5 11287
= 11295 11296
spec 22 11248 7626
spec 11297 11257 11298
subst 11267 11269 11058 11294 11299
refl 11263
law 11301
subst 11266 11262 11058 11300 11302
+ 11254 1
+ 51 11295
= 11304 11305
spec 9706 11249 9707
spec 11306 11257 11307
subst 11261 11263 11059 11303 11308
* 51 11250
* 1 11250
+ 11310 11311
* 51 11254
* 5 11254
+ 11313 11314
= 11315 1
+ 11250 11311
+ 11254 11314
= 11318 11304
= 11314 1
* 1 11249
+ 52 11321
* 5 11253
+ 7677 11323
= 11324 1
+ 1 11321
+ 5 11323
= 11327 8
= 11323 1
* 1 11248
+ 11044 11330
* 5 11252
+ 774 11332
= 11333 11115
* 5 8
+ 774 59
= 11335 11336
spec 73 1 7731
spec 11337 11044 11338
refl 11331
law 11340
subst 11334 11330 11053 11339 11341
spec 11337 11248 11338
subst 11329 11331 11054 11342 11343
refl 11326
law 11345
subst 11328 11321 11054 11344 11346
+ 1 11323
= 11324 11348
refl 11322
law 11350
subst 11349 52 1 7739 11351
subst 11325 11326 11257 11347 11352
spec 7746 11249 7747
subst 11320 11322 11257 11353 11354
refl 11317
law 11356
subst 11319 11311 11257 11355 11357
+ 1 11314
= 11315 11359
= 11313 1
* 51 11249
+ 9821 11362
* 51 11253
+ 9821 11364
= 11365 1
+ 51 11362
+ 51 11364
= 11368 231
= 11364 1
* 51 11248
+ 55 11371
* 51 11252
+ 456 11373
= 11374 1
+ 1 11371
+ 5 11373
= 11377 8
= 11373 1
* 51 11044
+ 55 11380
* 51 774
+ 456 11382
= 11383 1
+ 1 11380
+ 5 11382
= 11386 8
spec 56 11044 1768
refl 11385
law 11389
subst 11387 11380 11044 11388 11390
+ 1 11382
= 11383 11392
refl 11381
law 11394
subst 11393 55 1 8242 11395
subst 11384 11385 11248 11391 11396
spec 9131 1 9132
spec 9130 11044 11398
subst 11379 11381 11248 11397 11399
refl 11376
law 11401
subst 11378 11371 11248 11400 11402
+ 1 11373
= 11374 11404
refl 11372
law 11406
subst 11405 55 1 8242 11407
subst 11375 11376 11249 11403 11408
spec 9130 11248 11398
subst 11370 11372 11249 11409 11410
refl 11367
law 11412
subst 11369 11362 11249 11411 11413
+ 1 11364
= 11365 11415
refl 11363
law 11417
subst 11416 9821 51 9836 11418
subst 11366 11367 11250 11414 11419
spec 9843 11249 9844
subst 11361 11363 11250 11420 11421
refl 11312
law 11423
subst 11360 11310 11250 11422 11424
subst 11316 11317 11258 11358 11425
spec 7849 1 7850
spec 7848 11250 11427
subst 11256 11312 11258 11426 11428
subst 11256 11258 11059 11309 11429
* 231 11061
* 7845 11064
= 11432 7846
= 11064 1
* 231 231
* 7845 7845
= 11436 1
+ 231 11248
spec 9705 11248 10283
* 1 231
+ 9841 11440
* 51 7845
* 5 7845
+ 11442 11443
= 11444 1
+ 231 11440
+ 7845 11443
= 11447 9704
= 11443 1
+ 52 11044
+ 7677 774
+ 1 774
= 11451 11452
refl 11450
law 11454
subst 11453 52 1 7739 11455
spec 7746 1 7747
subst 11449 11450 11248 11456 11457
refl 11446
law 11459
subst 11448 11440 11248 11458 11460
+ 1 11443
= 11444 11462
= 11442 1
+ 9821 456
= 11465 1
+ 51 55
+ 51 456
= 11468 231
refl 11467
law 11470
subst 11469 55 1 8242 11471
+ 1 456
= 11465 11473
refl 9842
law 11475
subst 11474 9821 51 9836 11476
subst 11466 11467 231 11472 11477
spec 9843 1 9844
subst 11464 9842 231 11478 11479
refl 11441
law 11481
subst 11463 9841 231 11480 11482
subst 11445 11446 11438 11461 11483
spec 7848 231 11427
subst 11437 11441 11438 11484 11485
subst 11437 11438 11250 11439 11486
* 231 193
* 7845 6
= 11489 7846
refl 11488
law 11491
subst 11490 193 231 10306 11492
* 1 6
= 11064 11494
refl 11061
law 11496
subst 11495 193 231 10306 11497
subst 11434 11488 11435 11493 11498
subst 11434 11435 11250 11487 11499
refl 11431
law 11501
subst 11433 11061 11250 11500 11502
* 1 11064
= 11065 11504
refl 11062
law 11506
subst 11505 193 231 10306 11507
subst 11247 11431 11251 11503 11508
subst 11247 11251 11059 11430 11509
refl 11063
law 11511
subst 11246 11062 11059 11510 11512
subst 11068 11228 11069 11245 11513
subst 11068 11069 11060 11227 11514
subst 11067 11063 11060 11515 11512
+ 51 231
+ 51 11248
* 11517 11518
+ 51 7845
+ 51 11252
* 11520 11521
= 11522 1
+ 1 11257
+ 51 11524
+ 11518 11525
+ 5 11259
+ 51 11527
+ 11521 11528
= 11529 1
+ 11248 11525
+ 51 11531
+ 11252 11528
+ 51 11533
= 11534 231
= 11533 1
+ 11044 11525
+ 1 11537
+ 774 11528
+ 5 11539
= 11540 8
= 11539 1
+ 11044 11524
+ 51 11543
+ 774 11527
+ 51 11545
= 11546 231
= 11545 1
spec 11281 11257 11282
subst 11548 11275 11057 11286 11549
refl 11544
law 11551
subst 11547 11543 11057 11550 11552
spec 11117 11524 11124
subst 11542 11544 11085 11553 11554
refl 11538
law 11556
subst 11541 11537 11085 11555 11557
spec 11288 11525 11289
subst 11536 11538 11086 11558 11559
subst 11536 11086 11059 11087 11560
refl 11532
law 11562
subst 11535 11531 11059 11561 11563
+ 11521 1
+ 51 11287
= 11565 11566
spec 9706 11248 9707
spec 11567 11525 11568
subst 11530 11532 11060 11564 11569
* 51 11518
* 231 11518
+ 11571 11572
* 51 11521
* 7845 11521
+ 11574 11575
= 11576 1
+ 11518 11572
+ 11521 11575
= 11579 11565
= 11575 1
+ 1 11053
+ 11518 11582
+ 5 11070
+ 11521 11584
= 11585 1
+ 11248 11582
+ 51 11587
+ 11252 11584
+ 51 11589
= 11590 231
= 11589 1
+ 11044 11582
+ 1 11593
+ 774 11584
+ 5 11595
= 11596 8
spec 11281 11053 11282
refl 11594
law 11599
subst 11597 11593 11257 11598 11600
spec 11288 11582 11289
subst 11592 11594 11524 11601 11602
refl 11588
law 11604
subst 11591 11587 11524 11603 11605
spec 11567 11582 11568
subst 11586 11588 11525 11606 11607
* 1 11518
+ 11571 11609
* 5 11521
+ 11574 11611
= 11612 1
+ 11518 11609
+ 11521 11611
= 11615 11565
= 11611 1
+ 52 11330
+ 7677 11332
= 11619 1
+ 1 11330
+ 5 11332
= 11622 8
refl 11621
law 11624
subst 11623 11330 11053 11339 11625
+ 1 11332
= 11619 11627
refl 11618
law 11629
subst 11628 52 1 7739 11630
subst 11620 11621 11582 11626 11631
spec 7746 11248 7747
subst 11617 11618 11582 11632 11633
refl 11614
law 11635
subst 11616 11609 11582 11634 11636
+ 1 11611
= 11612 11638
= 11574 1
+ 9821 11371
+ 9821 11373
= 11642 1
+ 51 11371
+ 51 11373
= 11645 231
refl 11644
law 11647
subst 11646 11371 11248 11400 11648
= 11642 11404
refl 11641
law 11651
subst 11650 9821 51 9836 11652
subst 11643 11644 11518 11649 11653
spec 9843 11248 9844
subst 11640 11641 11518 11654 11655
refl 11610
law 11657
subst 11639 11571 11518 11656 11658
subst 11613 11614 11583 11637 11659
spec 7848 11518 11427
subst 11581 11610 11583 11660 11661
subst 11581 11583 11525 11608 11662
refl 11578
law 11664
subst 11580 11572 11525 11663 11665
+ 1 11575
= 11576 11667
refl 11573
law 11669
subst 11668 11571 11518 11656 11670
subst 11577 11578 11526 11666 11671
* 11520 1
+ 55 7846
= 11673 11674
spec 7849 231 7850
spec 11675 11518 11676
subst 11523 11573 11526 11672 11677
subst 11523 11526 11060 11570 11678
* 193 1
s 11680
* 11517 11681
* 11520 11050
= 11683 11673
= 11050 1
+ 11248 51
+ 11252 51
= 11687 1
+ 51 11044
+ 1 11689
spec 9163 11044 9165
+ 11044 51
+ 1 11692
+ 774 51
+ 5 11694
= 11695 8
= 11115 11452
spec 15 11044 1768
spec 11697 51 11698
refl 11693
law 11700
subst 11696 11692 11689 11699 11701
spec 11288 51 11289
subst 11688 11693 11690 11702 11703
subst 11688 11690 11518 11691 11704
s 11248
= 1 11687
+ 11248 0
s 11708
+ 11252 0
s 11710
= 11711 193
add0 11248
law 11713
refl 11709
law 11715
subst 11712 11708 11248 11714 11716
addS 11248 0
law 11718
subst 11688 11709 11706 11717 11719
refl 11686
law 11721
subst 11707 11686 11706 11720 11722
= 11050 193
= 11049 1
* 231 1
* 7845 5
= 11727 1
+ 55 11044
+ 456 774
= 11730 11452
refl 11729
law 11732
subst 11731 55 1 8242 11733
spec 7848 1 11427
subst 11728 11729 11248 11734 11735
= 11049 64
refl 11680
law 11738
subst 11737 193 231 10306 11739
subst 11725 11726 11248 11736 11740
refl 11681
law 11742
subst 11724 11680 11248 11741 11743
subst 11685 11706 11686 11723 11744
subst 11685 11686 11518 11705 11745
refl 11682
law 11747
subst 11684 11681 11518 11746 11748
* 1 11050
= 11051 11750
s 193
= 5203 1
+ 231 51
+ 7845 51
= 11755 1
+ 51 10287
+ 51 10255
= 11758 231
refl 11757
law 11760
subst 11759 10287 231 10289 11761
spec 9705 51 10283
subst 11756 11757 11517 11762 11763
s 231
= 1 11755
+ 231 0
s 11767
+ 7845 0
s 11769
= 11770 193
add0 231
law 11772
refl 11768
law 11774
subst 11771 11767 231 11773 11775
addS 231 0
law 11777
subst 11756 11768 11765 11776 11778
refl 11754
law 11780
subst 11766 11754 11765 11779 11781
= 5203 193
refl 11752
law 11784
subst 11783 193 231 10306 11785
subst 11753 11765 11754 11782 11786
subst 11753 11754 11517 11764 11787
* 11752 11681
refl 11789
law 11790
subst 11751 11752 11517 11788 11791
subst 11052 11682 11519 11749 11792
subst 11052 11519 11060 11679 11793
subst 11052 11060 11063 11516 11794
subst 11047 193 5 11048 11795
mp 11040 11041 11796
intro 11797
mp 11037 1768 11798
intro 11799
gen 11800
mp 196 11031 11801
intro 11802
dne 11803
intro 11804
gen 11805
mp 782 11029 11806
intro 11807
= 8 268
imp 11809 89
all 11810
imp 11811 89
imp 11812 759
imp 235 11813
all 11814
imp 11815 763
imp 11816 89
imp 11817 89
imp 235 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 771 11823
all 11824
imp 216 89
all 11826
imp 11827 89
imp 11828 759
imp 235 11829
all 11830
imp 11831 200
imp 11832 89
imp 11833 89
imp 235 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
ind 771
= 59 168
imp 11841 89
all 11842
imp 11843 89
imp 11828 11844
imp 235 11845
all 11846
imp 102 89
imp 11847 11848
imp 11849 89
imp 11850 89
imp 528 11851
imp 11852 89
spec 11837 193 1768
mp 528 1768 10224
= 231 0
imp 11856 89
all 11857
imp 11858 89
spec 181 0 1768
imp 108 235
imp 639 11861
all 11862
spec 125 51 1768
spec 11863 1 11864
spec 11862 0 11865
mp 235 11866 1768
mp 11828 11867 1768
mp 11859 11860 11868
intro 11869
dne 11870
intro 11871
intro 11872
gen 11873
mp 11847 1768 11874
mp 102 11875 6968
intro 11876
mp 11850 11855 11877
intro 11878
mp 11853 11854 11879
intro 11880
mp 11839 11840 11881
= 8 245
imp 11883 89
all 11884
imp 11885 89
imp 11886 759
imp 235 11887
all 11888
imp 965 89
imp 11889 11890
imp 11891 89
imp 11892 89
imp 235 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
* 5 168
= 231 11899
imp 11900 89
all 11901
imp 11902 89
* 17 268
= 59 11904
imp 11905 89
all 11906
imp 11907 89
imp 11812 11908
imp 235 11909
all 11910
= 113 11899
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
imp 11911 11916
imp 11917 89
imp 11918 89
imp 11903 11919
imp 11920 89
spec 11896 11494 1768
= 231 168
imp 11923 89
all 11924
imp 11925 89
spec 646 1 1768
spec 645 6 11927
mp 235 11928 1768
spec 528 5 1768
mp 11926 11929 11930
mp 11903 1768 11931
= 1 168
imp 11933 89
= 70 112
imp 11935 89
all 11936
imp 11937 89
= 70 148
imp 11939 89
all 11940
imp 11941 89
imp 11938 11942
spec 740 1 1768
spec 739 5 11944
spec 11943 168 11945
imp 797 845
imp 235 11947
spec 11948 1 1768
mp 235 11949 1768
spec 742 17 9539
spec 209 168 9537
mp 11812 11952 1768
mp 11934 11953 1768
mp 376 11951 11954
mp 755 11950 11955
mp 759 11946 11956
mp 11908 1768 11957
intro 11958
= 64 11899
spec 11906 5 1768
= 9660 11904
subst 2661 1 168 1768 2812
* 1 268
= 364 11964
spec 66 168 1768
spec 11965 5 11966
subst 11962 168 1 11963 11967
mp 11960 11961 11968
intro 11969
mp 11908 1768 11970
intro 11971
mp 11934 11959 11972
intro 11973
dne 11974
intro 11975
intro 11976
gen 11977
mp 11911 1768 11978
= 8 11899
imp 11980 89
all 11981
imp 11982 89
spec 6084 1 6085
spec 7141 11494 11984
mp 121 11985 1768
spec 750 1 1768
spec 749 6 11987
mp 11926 11988 11930
mp 11983 11986 11989
mp 11915 11979 11990
intro 11991
mp 11918 11932 11992
intro 11993
mp 11921 11922 11994
intro 11995
intro 11996
mp 121 1768 1768
intro 11998
intro 11999
mp 764 1768 12000
intro 12001
dne 12002
mp 121 11997 12003
intro 12004
mp 762 1768 1768
intro 12006
intro 12007
mp 764 1768 12008
intro 12009
dne 12010
mp 762 12005 12011
intro 12012
mp 765 1768 1768
intro 12014
intro 12015
mp 767 1768 12016
intro 12017
dne 12018
mp 765 12013 12019
intro 12020
mp 767 1768 6259
intro 12022
dne 12023
mp 235 12021 12024
intro 12025
mp 768 12026 1768
mp 11898 1768 12027
intro 12028
gen 12029
mp 770 1768 12030
intro 12031
dne 12032
intro 12033
gen 12034
mp 11825 11882 12035
gen 12036
mp 773 11808 12037
intro 12038
+ 7680 1
= 12040 69
imp 12041 89
all 12042
imp 12043 89
= 25 7680
imp 12045 89
all 12046
imp 12047 89
= 113 8519
imp 12049 89
all 12050
imp 12051 89
+ 8519 1
= 12053 5
imp 12054 89
all 12055
imp 12056 89
imp 12057 121
imp 12052 12058
spec 7142 7677 7143
spec 12059 59 12060
= 5 7677
imp 291 121
spec 110 5 1768
spec 12063 7677 12064
= 1 7680
refl 7677
law 12067
subst 12066 7677 5 7703 12068
mp 12062 12065 12069
mp 12048 12061 12070
= 12053 148
imp 12072 89
all 12073
imp 12074 89
imp 235 12075
imp 9350 12076
= 147 284
imp 12078 89
all 12079
imp 12080 89
imp 108 12081
imp 7192 12082
all 12083
= 1865 112
imp 12085 89
all 12086
imp 12087 89
+ 2998 1
= 12089 148
imp 12090 89
all 12091
imp 12092 89
imp 108 12093
imp 12088 12094
all 12095
all 12096
spec 157 5 1768
spec 12097 5 12098
spec 12084 51 12099
spec 12077 1 12100
mp 6294 12101 6296
mp 235 12102 1768
mp 12044 12071 12103
intro 12104
gen 12105
gen 12106
mp 751 12039 12107
intro 12108
+ 10257 1
= 12110 10255
imp 12111 89
all 12112
imp 12113 89
= 8398 18
imp 12115 89
all 12116
imp 12117 89
imp 12118 7139
all 12119
spec 166 5 1768
spec 12120 1 12121
spec 164 51 12122
= 169 10255
imp 12124 89
all 12125
imp 12126 89
= 12110 168
imp 12128 89
all 12129
imp 12130 89
+ 8680 1
= 12132 268
imp 12133 89
all 12134
imp 12135 89
= 12132 5
imp 12137 89
all 12138
imp 12139 89
imp 4944 12140
imp 12136 12141
+ 7857 1
= 12143 17
imp 12144 89
all 12145
imp 12146 89
= 12143 5
imp 12148 89
all 12149
imp 12150 89
imp 108 12151
imp 12147 12152
all 12153
spec 125 10255 1768
spec 12154 6 12155
spec 12142 10287 12156
= 10255 6
imp 10259 12140
spec 110 10255 1768
spec 12159 6 12160
refl 6
law 12162
subst 11933 6 7845 10276 12163
subst 10259 7845 6 12164 10256
mp 12158 12161 12165
mp 12131 12157 12166
= 7 10255
imp 12168 89
all 12169
imp 12170 89
= 269 168
imp 12172 89
all 12173
imp 12174 89
imp 186 4944
imp 12175 12176
spec 6357 193 6358
spec 12177 10287 12178
mp 173 12179 1768
= 193 10287
imp 10286 186
spec 110 193 1768
spec 12182 10287 12183
subst 10290 10287 231 10289 10304
subst 10286 231 10287 12185 10306
mp 12181 12184 12186
mp 12171 12180 12187
mp 12127 12167 12188
mp 12114 12123 12189
intro 12190
gen 12191
gen 12192
mp 744 12109 12193
intro 12194
= 2659 314
imp 12196 89
all 12197
imp 12198 89
* 112 64
= 12200 69
spec 12197 64 1768
* 127 2993
= 12203 1
* 729 5
* 284 17
= 12206 9660
refl 12205
law 12208
subst 12207 729 17 1768 12209
= 1 12206
spec 9036 1 9037
spec 8564 5 12212
subst 12211 12205 12200 12213 12209
subst 12204 12205 69 12210 12214
mp 12201 12202 12215
intro 12216
mp 12199 1768 12217
intro 12218
gen 12219
mp 732 1768 12220
intro 12221
dne 12222
intro 12223
gen 12224
gen 12225
gen 12226
mp 741 12195 12227
intro 12228
= 51 463
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 461 12234
imp 12235 89
= 51 398
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
imp 396 12241
imp 12242 89
= 51 486
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 484 12248
imp 12249 89
imp 12243 12250
imp 474 12251
all 12252
all 12253
imp 12236 89
imp 12254 12255
imp 12256 89
imp 12257 89
imp 12236 12258
imp 12259 89
imp 12260 89
all 12261
imp 12262 89
spec 726 51 1768
s 9821
= 455 12265
imp 12266 89
all 12267
imp 12268 89
* 1 12265
+ 12270 51
= 51 12271
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12269 12276
imp 12277 89
* 168 51
s 12279
= 7 12280
imp 12281 89
all 12282
imp 12283 89
* 1 12280
+ 12285 5
= 51 12286
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 12284 12291
imp 12292 89
* 478 51
s 12294
= 477 12295
imp 12296 89
all 12297
imp 12298 89
* 1 12295
+ 12300 475
= 51 12301
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 12299 12306
imp 12307 89
imp 12293 12308
imp 474 12309
all 12310
all 12311
imp 12278 89
imp 12312 12313
imp 12314 89
imp 12315 89
imp 12278 12316
imp 12317 89
spec 12261 51 1768
+ 454 0
= 12320 12265
spec 12267 0 1768
= 12320 1
+ 51 51
= 1 12265
= 12265 1
= 1 12324
= 12324 1
+ 51 0
s 12329
= 12330 193
add0 51
law 12332
refl 12330
law 12334
subst 12331 12329 51 12333 12335
addS 51 0
law 12337
subst 12328 12330 454 12336 12338
refl 12324
law 12340
subst 12327 12324 454 12339 12341
= 12265 193
refl 12265
law 12344
subst 12343 9821 51 9836 12345
subst 12326 454 12324 12342 12346
subst 12325 12265 12324 12347 12345
+ 12324 0
add0 12324
law 12350
= 12320 10292
refl 12320
law 12353
subst 12352 454 12324 12342 12354
subst 12323 12349 12324 12351 12355
subst 12323 12324 12265 12348 12356
mp 12321 12322 12357
intro 12358
mp 12269 1768 12359
* 0 12265
+ 12361 51
= 51 12362
spec 12273 0 1768
= 1 12362
= 12362 1
+ 0 51
spec 3 51 1768
= 12362 10287
= 12361 1
* 0 12324
spec 49 12324 1768
= 12361 48
refl 12361
law 12374
subst 12373 12265 12324 12347 12375
subst 12370 12371 0 12372 12376
refl 12362
law 12378
subst 12369 12361 0 12377 12379
subst 12366 12367 51 12368 12380
subst 12365 12362 51 12381 12379
mp 12363 12364 12382
intro 12383
mp 12275 12360 12384
intro 12385
mp 12278 1768 12386
mp 12312 1768 6370
mp 12278 12388 12386
intro 12389
mp 12315 12387 12390
intro 12391
mp 12318 12319 12392
intro 12393
mp 12263 12264 12394
intro 12395
mp 728 12229 12396
intro 12397
imp 204 89
spec 243 1 1768
spec 242 5 12400
mp 12399 12401 1768
mp 186 1768 12402
intro 12403
dne 12404
intro 12405
gen 12406
gen 12407
mp 716 12398 12408
intro 12409
= 246 4480
imp 12411 89
all 12412
imp 12413 89
+ 4485 127
= 17 12415
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
imp 12414 12420
imp 12421 89
imp 12422 89
imp 4477 12423
imp 12424 89
imp 12425 89
imp 470 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 4505 104
imp 12434 12435
all 12436
all 12437
imp 711 12438
all 12439
= 246 457
imp 12441 89
all 12442
imp 12443 89
+ 462 127
= 17 12445
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
imp 12444 12450
imp 12451 89
imp 12452 89
imp 497 12453
imp 12454 89
imp 12455 89
imp 470 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
imp 521 104
imp 12464 12465
all 12466
all 12467
ind 711
spec 523 1 1768
mp 521 12470 1768
subst 2661 1 51 12471 2812
spec 523 5 1768
mp 12464 12473 1768
subst 291 51 1 12472 12474
intro 12475
intro 12476
gen 12477
gen 12478
mp 12468 12469 12479
= 17 364
imp 12481 89
imp 1227 12482
imp 12483 89
imp 12484 89
all 12485
= 269 4593
imp 12487 89
all 12488
imp 12489 89
+ 4598 112
= 17 12491
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
imp 12490 12496
imp 12497 89
imp 12498 89
imp 4587 12499
imp 12500 89
imp 12501 89
imp 470 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
= 5 256
imp 12511 89
imp 2946 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12510 12517
spec 634 17 1768
spec 12518 5 12519
mp 12434 12520 1768
= 17 256
imp 12522 89
imp 2946 12523
imp 12524 89
imp 12525 89
all 12526
= 246 4593
imp 12528 89
all 12529
imp 12530 89
+ 4598 127
= 17 12532
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
imp 12531 12537
imp 12538 89
imp 12539 89
imp 4587 12540
imp 12541 89
imp 12542 89
imp 470 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 4659 89
imp 4706 12552
imp 12553 89
imp 12554 89
imp 470 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
= 5 10434
imp 12564 89
imp 1850 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12563 12570
spec 634 112 1768
spec 12571 5 12572
mp 12551 12573 1768
= 10900 1
mp 12522 1768 1768
intro 12576
intro 12577
mp 12524 1768 12578
intro 12579
dne 12580
subst 1858 17 256 12581 2548
= 10900 10434
imp 1850 291
imp 2191 12584
imp 2621 104
imp 1452 12586
all 12587
spec 12588 5 1768
spec 12585 1 12589
= 112 253
imp 12591 89
imp 1826 12592
mp 1826 1768 1768
intro 12594
intro 12595
mp 12593 1768 12596
intro 12597
dne 12598
mp 1826 12590 12599
mp 2946 1768 1768
intro 12601
intro 12602
mp 12524 1768 12603
intro 12604
dne 12605
mp 2946 12600 12606
refl 253
law 12608
subst 12583 5 1 12607 12609
subst 12575 256 17 12582 12610
mp 12591 1768 1768
intro 12612
intro 12613
mp 12593 1768 12614
intro 12615
dne 12616
subst 1716 253 17 12611 12617
mp 2892 1768 12618
intro 12619
gen 12620
mp 12527 12574 12621
intro 12622
dne 12623
mp 37 1768 12624
intro 12625
gen 12626
mp 12486 12521 12627
intro 12628
dne 12629
intro 12630
intro 12631
gen 12632
gen 12633
intro 12634
gen 12635
mp 12440 12480 12636
mp 712 12410 12637
intro 12638
imp 589 235
all 12640
imp 682 12641
all 12642
imp 521 235
all 12644
ind 682
spec 528 0 1768
subst 235 51 1 12472 12647
intro 12648
gen 12649
mp 12645 12646 12650
= 5 364
imp 12652 89
imp 1227 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 4505 12658
spec 634 5 1768
spec 12659 1 12660
mp 589 12661 1768
subst 2573 5 625 1768 2657
spec 10344 1 10345
mp 7196 12664 7231
imp 1227 235
spec 12666 1 1768
mp 624 12667 1768
mp 235 12665 12668
subst 235 625 5 12663 12669
intro 12670
mp 626 1768 1768
intro 12672
intro 12673
mp 628 1768 12674
intro 12675
dne 12676
mp 626 12671 12677
intro 12678
mp 624 1768 1768
intro 12680
intro 12681
mp 628 1768 12682
intro 12683
dne 12684
mp 624 12679 12685
intro 12686
mp 629 12687 1768
mp 639 1768 12688
intro 12689
gen 12690
mp 631 12662 12691
intro 12692
dne 12693
intro 12694
gen 12695
intro 12696
gen 12697
mp 12643 12651 12698
mp 683 12639 12699
intro 12700
+ 9821 1
= 12702 69
imp 12703 89
all 12704
imp 12705 89
= 231 9821
imp 12707 89
all 12708
imp 12709 89
= 12702 5
imp 12711 89
all 12712
imp 12713 89
imp 12714 235
imp 12710 12715
spec 11863 9821 11864
spec 12716 59 12717
= 51 9821
= 51 1
imp 12720 235
spec 110 51 1768
spec 12721 9821 12722
= 1 9821
refl 9821
law 12725
subst 12724 9821 51 9836 12726
mp 12719 12723 12727
mp 12710 12718 12728
= 12702 148
imp 12730 89
all 12731
imp 12732 89
imp 235 12733
imp 309 12734
= 7211 284
imp 12736 89
all 12737
imp 12738 89
imp 108 12739
imp 793 12740
all 12741
spec 7226 5 7227
spec 12742 51 12743
spec 12735 1 12744
mp 639 12745 1768
mp 235 12746 1768
mp 12706 12729 12747
intro 12748
intro 12749
gen 12750
gen 12751
mp 647 12701 12752
intro 12753
imp 12486 89
= 112 256
imp 12756 89
imp 2946 12757
imp 12758 89
imp 12759 89
all 12760
imp 12761 89
s 10900
= 7 12763
imp 12764 89
all 12765
imp 12766 89
* 1 12763
+ 12768 5
= 112 12769
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 12767 12774
imp 12775 89
imp 12776 89
all 12777
imp 4785 89
all 12779
imp 12780 89
all 12781
spec 551 5 1768
spec 12782 1 12783
spec 549 112 12784
= 127 10434
imp 12786 89
imp 1850 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
spec 12790 1 1768
= 127 463
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
imp 461 12798
imp 12799 89
= 553 398
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
imp 396 12805
imp 12806 89
= 553 486
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
imp 484 12812
imp 12813 89
imp 12807 12814
imp 1197 12815
all 12816
all 12817
= 169 1202
imp 12819 89
all 12820
imp 12821 89
+ 1207 17
= 127 12823
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
imp 12822 12828
imp 12829 89
imp 12830 89
imp 12818 12831
imp 12832 89
imp 12833 89
imp 12800 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
spec 2944 17 1768
= 455 4854
imp 12841 89
all 12842
imp 12843 89
+ 4859 51
= 112 12845
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
imp 12844 12850
imp 12851 89
* 478 127
s 12853
= 477 12854
imp 12855 89
all 12856
imp 12857 89
* 1 12854
+ 12859 475
= 247 12860
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 12858 12865
imp 12866 89
imp 1058 12867
imp 594 12868
all 12869
all 12870
imp 12871 12777
imp 12872 89
imp 12873 89
imp 12852 12874
imp 12875 89
spec 12837 5 1768
mp 12852 1768 1768
= 269 1303
imp 12879 89
all 12880
imp 12881 89
* 4898 247
s 12883
= 4973 12884
imp 12885 89
all 12886
imp 12887 89
* 1 12884
+ 12889 4295
= 553 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12888 12895
imp 12896 89
imp 5610 12897
imp 12882 12898
* 478 553
s 12900
= 477 12901
imp 12902 89
all 12903
imp 12904 89
* 1 12901
+ 12906 475
= 590 12907
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
imp 12905 12912
imp 12913 89
imp 932 12914
imp 4663 12915
all 12916
spec 12917 5 1768
spec 12899 1 12918
= 1956 1103
imp 12920 89
all 12921
imp 12922 89
imp 5853 4944
imp 6138 12924
spec 6357 553 6358
spec 12925 554 12926
mp 594 12927 1768
spec 102 553 1768
mp 12923 12928 12929
mp 4474 12919 12930
mp 1058 12931 1768
intro 12932
intro 12933
gen 12934
gen 12935
mp 12871 1768 12936
mp 12776 12937 1768
intro 12938
mp 12873 12878 12939
intro 12940
mp 12876 12877 12941
intro 12942
mp 12839 12840 12943
intro 12944
mp 2946 1768 12945
+ 599 1
* 4478 17
s 12948
= 12947 12949
imp 12950 89
all 12951
imp 12952 89
* 1 12949
+ 12954 598
= 112 12955
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
imp 12953 12960
imp 12961 89
= 246 12949
imp 12963 89
all 12964
imp 12965 89
+ 12954 127
= 112 12967
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 12966 12972
imp 12973 89
* 4591 112
s 12975
= 1127 12976
imp 12977 89
all 12978
imp 12979 89
* 1 12976
+ 12981 247
= 127 12982
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 12980 12987
imp 12988 89
= 7 12976
imp 12990 89
all 12991
imp 12992 89
+ 12981 5
= 127 12994
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12993 12999
imp 13000 89
imp 13001 1716
imp 12989 13002
* 4644 127
s 13004
= 169 13005
imp 13006 89
all 13007
imp 13008 89
* 1 13005
+ 13010 17
= 247 13011
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
imp 13009 13016
imp 13017 89
= 7 13005
imp 13019 89
all 13020
imp 13021 89
+ 13010 5
= 247 13023
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
imp 13022 13028
imp 13029 89
imp 13030 104
imp 13018 13031
all 13032
imp 5610 104
imp 5598 13034
all 13035
all 13036
= 590 427
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
imp 425 13042
imp 13043 89
= 590 439
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
imp 438 13049
imp 13050 89
imp 13051 104
imp 13044 13052
all 13053
all 13054
all 13055
spec 452 17 1768
spec 13056 5 13057
spec 13037 245 13058
spec 13033 112 13059
spec 13003 256 13060
mp 12974 13061 1768
= 1127 248
imp 13063 89
all 13064
imp 13065 89
= 1859 554
imp 13067 89
all 13068
imp 13069 89
* 554 112
s 13071
= 7 13072
imp 13073 89
all 13074
imp 13075 89
* 1 13072
+ 13077 5
= 127 13078
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
imp 13076 13083
imp 13084 89
+ 1202 1
= 13086 12976
imp 13087 89
all 13088
imp 13089 89
+ 12981 1201
= 127 13091
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
imp 13090 13096
imp 13097 89
imp 13085 13098
imp 13070 13099
imp 4474 12868
all 13101
spec 13102 127 1768
spec 13100 1 13103
spec 92 245 1768
mp 13066 13104 13105
mp 12776 13106 1768
mp 12962 13062 13107
mp 12756 12946 13108
intro 13109
mp 12759 12793 13110
intro 13111
mp 12792 1768 13112
intro 13113
gen 13114
mp 12778 12785 13115
intro 13116
dne 13117
intro 13118
mp 577 1768 1768
intro 13120
intro 13121
mp 579 1768 13122
intro 13123
dne 13124
mp 577 13119 13125
intro 13126
mp 561 1768 1768
intro 13128
intro 13129
mp 579 1768 13130
intro 13131
dne 13132
mp 561 13127 13133
intro 13134
mp 580 1768 1768
intro 13136
intro 13137
mp 582 1768 13138
intro 13139
dne 13140
mp 580 13135 13141
intro 13142
mp 582 1768 5501
intro 13144
dne 13145
mp 470 13143 13146
intro 13147
mp 583 13148 1768
mp 12762 1768 13149
intro 13150
gen 13151
mp 585 1768 13152
intro 13153
dne 13154
mp 12755 1768 13155
intro 13156
gen 13157
mp 588 1768 13158
intro 13159
dne 13160
intro 13161
gen 13162
gen 13163
mp 635 12754 13164
intro 13165
imp 414 89
all 13167
+ 880 5
= 13169 17
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
imp 438 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
* 193 5
spec 540 13180 1768
spec 13179 17 13181
imp 446 89
all 13183
imp 13184 89
spec 13183 1 1768
= 13169 247
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 438 13191
imp 13192 89
imp 13193 446
* 810 1
+ 13195 5
= 13196 553
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
imp 4622 13201
imp 13202 89
imp 13203 4631
all 13204
= 407 590
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
imp 396 13210
imp 13211 89
= 590 398
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
imp 396 13217
imp 13218 89
imp 13212 13219
all 13220
all 13221
spec 545 112 1768
spec 13222 17 13223
spec 13205 5 13224
spec 13194 1 13225
mp 414 13226 1768
mp 405 13186 13227
intro 13228
mp 13185 1768 13229
intro 13230
gen 13231
mp 13168 13182 13232
intro 13233
dne 13234
gen 13235
gen 13236
gen 13237
mp 552 13166 13238
intro 13239
mp 396 1768 1768
intro 13241
intro 13242
mp 413 1768 13243
intro 13244
dne 13245
mp 396 1768 13246
mp 411 1768 1768
intro 13248
intro 13249
mp 413 1768 13250
intro 13251
dne 13252
spec 429 1 1768
+ 7076 17
= 13255 42
= 880 426
spec 66 392 1768
spec 13257 1 13258
refl 407
law 13260
subst 13256 406 397 13259 13261
= 1 13255
subst 13263 407 127 1768 13261
subst 2571 407 398 13262 13264
mp 399 13254 13265
intro 13266
mp 431 1768 13267
intro 13268
gen 13269
mp 410 13253 13270
intro 13271
dne 13272
mp 402 13247 13273
intro 13274
intro 13275
gen 13276
gen 13277
gen 13278
gen 13279
mp 546 13240 13280
intro 13281
= 377 168
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
imp 376 13287
imp 13288 89
imp 13289 89
all 13290
imp 13291 89
imp 539 13292
all 13293
= 7 168
imp 13295 89
all 13296
imp 13297 89
+ 625 5
= 13299 0
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
imp 13298 13304
imp 13305 89
imp 13306 89
all 13307
imp 13308 89
ind 539
+ 58 0
= 13311 0
imp 13312 89
all 13313
imp 13314 89
imp 13315 89
imp 528 13316
imp 13317 89
spec 13307 0 1768
* 193 0
+ 13320 0
= 13321 0
spec 13313 0 1768
* 6 0
+ 13324 0
= 13325 1
mul0 193
law 13327
add0 13320
law 13329
subst 13326 13320 0 13328 13330
mp 13322 13323 13331
intro 13332
mp 13315 11855 13333
intro 13334
mp 13318 13319 13335
intro 13336
mp 13309 13310 13337
+ 256 5
= 13339 268
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 9328 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
mp 533 1768 1768
intro 13350
intro 13351
mp 535 1768 13352
intro 13353
dne 13354
+ 10434 5
= 13356 245
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
imp 9419 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
= 6 268
imp 13367 89
= 4893 245
imp 13369 89
all 13370
imp 13371 89
+ 256 168
= 13373 268
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
imp 13372 13378
imp 13379 89
spec 13364 6 1768
imp 10254 89
= 4899 5
imp 13383 89
all 13384
imp 13385 89
imp 13382 13386
imp 4944 13387
spec 210 6 1768
spec 13388 268 13389
mp 6302 13390 1768
mp 13368 13391 1768
mp 13372 1768 13392
+ 364 6
= 13394 168
spec 13375 1 1768
+ 253 168
= 13397 1
s 377
+ 253 17
s 13400
= 13401 193
refl 13399
law 13403
subst 13402 377 17 1768 13404
addS 364 5
law 13406
subst 13398 13399 168 13405 13407
mp 13395 13396 13408
intro 13409
mp 13377 13393 13410
intro 13411
mp 13380 13381 13412
intro 13413
mp 13366 1768 13414
intro 13415
+ 256 0
= 13417 268
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
imp 7200 13422
imp 13423 89
spec 13364 0 1768
spec 528 112 1768
mp 7200 1768 13426
* 268 193
+ 13428 0
= 13429 168
spec 13419 193 1768
* 245 6
+ 13432 0
= 13433 1
+ 364 268
+ 253 245
= 13436 1
+ 64 1
+ 64 168
= 13438 13439
= 1 245
subst 11933 6 268 1768 12163
refl 268
law 13443
subst 13441 268 6 13442 13444
+ 58 6
refl 13446
law 13447
subst 13440 6 268 13445 13448
subst 13437 13394 168 13408 13449
mulS 268 1
law 13451
add0 13428
law 13453
subst 13434 13428 13435 13452 13454
subst 13434 13435 168 13450 13455
mp 13430 13431 13456
intro 13457
mp 13421 13427 13458
intro 13459
mp 13424 13425 13460
intro 13461
mp 13366 1768 13462
intro 13463
mp 13368 13416 13464
intro 13465
dne 13466
mp 13366 1768 13467
intro 13468
gen 13469
mp 532 13355 13470
intro 13471
dne 13472
intro 13473
mp 376 1768 1768
intro 13475
intro 13476
mp 535 1768 13477
intro 13478
dne 13479
mp 376 13474 13480
mp 13349 1768 13481
intro 13482
gen 13483
mp 538 1768 13484
intro 13485
dne 13486
intro 13487
gen 13488
mp 13294 13338 13489
gen 13490
mp 541 13282 13491
intro 13492
imp 97 528
spec 175 0 1768
spec 13494 1 13495
mp 97 13496 9310
gen 13497
mp 529 13493 13498
intro 13499
= 5 51
= 17 51
= 246 4854
imp 13503 89
all 13504
imp 13505 89
+ 4859 127
= 112 13507
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
imp 13506 13512
imp 13513 89
= 112 1
imp 4867 13515
imp 13514 13516
= 169 4816
imp 13518 89
all 13519
imp 13520 89
+ 4821 17
= 127 13522
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 13521 13527
imp 13528 89
= 7 4816
imp 13530 89
all 13531
imp 13532 89
+ 4821 5
= 127 13534
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
imp 13533 13539
imp 13540 89
imp 13541 104
imp 13529 13542
all 13543
= 553 427
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 425 13549
imp 13550 89
= 553 439
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
imp 438 13556
imp 13557 89
imp 13558 104
imp 13551 13559
all 13560
all 13561
all 13562
spec 452 5 1768
spec 13563 1 13564
spec 450 0 13565
spec 13544 17 13566
spec 13517 51 13567
mp 509 13568 1768
mp 470 13569 1768
intro 13570
mp 509 1768 1768
intro 13572
intro 13573
mp 511 1768 13574
intro 13575
dne 13576
mp 509 13571 13577
intro 13578
mp 497 1768 1768
intro 13580
intro 13581
mp 511 1768 13582
intro 13583
dne 13584
mp 497 13579 13585
intro 13586
mp 512 1768 1768
intro 13588
intro 13589
mp 514 1768 13590
intro 13591
dne 13592
mp 512 13587 13593
intro 13594
mp 514 1768 5501
intro 13596
dne 13597
mp 470 13595 13598
intro 13599
mp 515 13600 1768
mp 13502 1768 13601
intro 13602
gen 13603
mp 517 1768 13604
intro 13605
dne 13606
mp 13501 1768 13607
intro 13608
gen 13609
mp 520 1768 13610
intro 13611
dne 13612
intro 13613
gen 13614
mp 524 13500 13615
intro 13616
+ 880 17
= 13618 247
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 425 13623
imp 13624 89
+ 7253 112
= 13626 553
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
imp 7057 13631
imp 13632 89
= 7 6414
imp 13634 89
all 13635
imp 13636 89
+ 7253 5
= 13638 553
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
imp 13637 13643
imp 13644 89
imp 13645 291
imp 13633 13646
+ 7265 17
= 13648 590
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 6453 13653
imp 13654 89
= 7 6449
imp 13656 89
all 13657
imp 13658 89
+ 7265 5
= 13660 590
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
imp 13659 13665
imp 13666 89
imp 13667 104
imp 13655 13668
all 13669
= 365 1001
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
imp 363 13675
imp 13676 89
= 377 1001
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 376 13682
imp 13683 89
imp 13684 104
imp 13677 13685
all 13686
all 13687
spec 389 127 1768
spec 13688 391 13689
spec 13670 5 13690
spec 13647 1 13691
+ 6419 5
= 553 13693
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 13637 13698
imp 13699 89
imp 13700 13645
+ 7287 5
= 13702 590
imp 13703 89
all 13704
imp 13705 89
imp 13706 89
imp 923 13707
imp 13708 89
imp 932 13709
all 13710
= 1001 398
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
imp 396 13716
imp 13717 89
= 407 1001
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
imp 396 13723
imp 13724 89
imp 13718 13725
all 13726
all 13727
spec 418 127 1768
spec 13728 112 13729
spec 13711 17 13730
spec 13701 5 13731
mp 434 13732 1768
mp 13625 13692 13733
spec 13701 1 13731
mp 446 13735 1768
mp 13193 13734 13736
intro 13737
intro 13738
gen 13739
gen 13740
gen 13741
gen 13742
gen 13743
mp 453 13617 13744
intro 13745
mp 404 1768 13243
intro 13747
dne 13748
mp 396 1768 13749
spec 13620 1 1768
= 13255 1
subst 13752 398 127 6998 13262
mp 408 13751 13753
intro 13754
mp 13622 1768 13755
intro 13756
gen 13757
mp 401 6991 13758
intro 13759
dne 13760
mp 411 13750 13761
intro 13762
intro 13763
gen 13764
gen 13765
gen 13766
gen 13767
mp 419 13746 13768
intro 13769
imp 258 89
all 13771
= 254 13400
= 4324 6091
imp 13774 2893
spec 4333 17 4334
spec 13775 253 13776
+ 10900 127
= 13778 1
+ 10434 112
+ 10900 112
= 13780 13781
imp 755 291
imp 121 13783
spec 214 5 1768
spec 13784 1 13785
= 269 248
imp 13787 89
all 13788
imp 13789 89
= 246 554
imp 13791 89
all 13792
imp 13793 89
+ 598 112
= 13795 553
+ 10434 127
= 13797 553
imp 13798 204
imp 13796 13799
imp 13794 13800
= 1127 1103
imp 13802 89
all 13803
imp 13804 89
+ 1201 127
= 13806 590
* 554 1
+ 13808 247
= 13809 590
imp 13810 204
imp 13807 13811
imp 13805 13812
all 13813
= 1859 1303
imp 13815 89
all 13816
imp 13817 89
+ 1800 247
= 13819 1001
* 1103 1
+ 13821 17
= 13822 1001
imp 13823 204
imp 13820 13824
imp 13818 13825
all 13826
all 13827
= 246 1268
imp 13829 89
all 13830
imp 13831 89
+ 1304 112
= 13833 1034
* 1303 1
+ 13835 17
= 13836 1034
imp 13837 204
imp 13834 13838
imp 13832 13839
all 13840
all 13841
all 13842
= 254 1117
= 257 1117
imp 13845 204
imp 13844 13846
imp 252 13847
all 13848
all 13849
all 13850
all 13851
spec 266 247 1768
spec 13852 127 13853
spec 13843 17 13854
spec 13828 112 13855
spec 13814 1 13856
spec 13801 5 13857
mp 13790 13858 1768
mp 258 13859 1768
mp 255 13860 1768
mp 108 13786 13861
= 1127 554
imp 13863 89
all 13864
imp 13865 89
= 13778 553
= 13780 553
imp 13868 755
imp 13867 13869
imp 13866 13870
= 1859 1103
imp 13872 89
all 13873
imp 13874 89
+ 1201 247
= 13876 590
+ 13808 127
= 13878 590
imp 13879 204
imp 13877 13880
imp 13875 13881
all 13882
= 1104 1303
imp 13884 89
all 13885
imp 13886 89
+ 1800 553
= 13888 1001
imp 13889 13824
imp 13887 13890
all 13891
all 13892
spec 13843 112 13854
spec 13893 17 13894
spec 13883 5 13895
spec 13871 1 13896
mp 252 13897 1768
mp 255 13898 1768
mp 258 13899 1768
mp 204 13862 13900
subst 2573 5 1 13901 2657
subst 2661 1 5 13902 2812
refl 13400
law 13904
subst 13782 5 1 13903 13905
= 1 13795
refl 257
law 13908
subst 13907 257 247 1768 13909
subst 4170 257 13400 13906 13910
subst 13779 247 13400 13911 1768
mp 13773 13777 13912
mp 2892 1768 13913
intro 13914
gen 13915
mp 13772 1768 13916
intro 13917
dne 13918
mp 37 1768 13919
intro 13920
gen 13921
mp 368 1768 13922
intro 13923
dne 13924
intro 13925
mp 381 1768 1768
intro 13927
intro 13928
mp 383 1768 13929
intro 13930
dne 13931
mp 381 13926 13932
intro 13933
mp 383 1768 13477
intro 13935
dne 13936
mp 376 13934 13937
intro 13938
mp 384 13939 1768
intro 13940
mp 369 1768 1768
intro 13942
intro 13943
mp 371 1768 13944
intro 13945
dne 13946
mp 369 13941 13947
intro 13948
mp 363 1768 1768
intro 13950
intro 13951
mp 371 1768 13952
intro 13953
dne 13954
mp 363 13949 13955
intro 13956
mp 372 13957 1768
intro 13958
intro 13959
gen 13960
gen 13961
gen 13962
gen 13963
mp 390 13770 13964
intro 13965
= 0 17
spec 2907 17 2908
imp 186 235
imp 11926 13969
spec 11863 193 11864
spec 13970 17 13971
mp 528 13972 13497
mp 349 1768 1768
intro 13974
intro 13975
mp 353 1768 13976
intro 13977
dne 13978
mp 349 13973 13979
mp 309 13968 13980
subst 1858 17 0 1768 2548
mp 13967 13981 13982
intro 13983
dne 13984
intro 13985
mp 305 1768 13986
spec 320 1 1768
mp 354 13988 1768
intro 13989
intro 13990
mp 323 13987 13991
intro 13992
intro 13993
gen 13994
gen 13995
gen 13996
gen 13997
mp 359 13966 13998
intro 13999
imp 303 89
mp 323 1768 1768
intro 14002
intro 14003
mp 325 1768 14004
intro 14005
dne 14006
imp 13967 89
= 2 112
imp 14009 89
all 14010
imp 14011 89
imp 2906 235
imp 97 14013
spec 210 0 1768
spec 14014 17 14015
spec 97 17 1768
mp 14012 14016 14017
refl 0
law 14019
subst 191 0 17 1768 14020
mp 303 1768 14021
intro 14022
mp 14008 14018 14023
mp 309 14007 14024
mp 1727 1768 1768
intro 14026
intro 14027
mp 1729 1768 14028
intro 14029
dne 14030
= 0 112
imp 14032 89
= 2 127
imp 14034 89
all 14035
imp 14036 89
spec 14014 112 14015
spec 97 112 1768
mp 14037 14038 14039
subst 191 0 112 1768 14020
mp 1687 1768 14041
intro 14042
mp 14033 14040 14043
mp 793 14031 14044
imp 2892 187
+ 274 5
= 14047 247
imp 14048 89
imp 917 14049
imp 14050 89
= 269 553
imp 14052 89
all 14053
imp 14054 89
+ 4001 17
= 14056 553
imp 14057 89
imp 14055 14058
imp 14059 89
* 247 112
+ 14061 1
= 14062 553
imp 14063 89
imp 7426 14064
imp 14065 89
imp 2893 292
imp 14067 89
imp 14066 14068
imp 14060 14069
= 246 590
imp 14071 89
all 14072
imp 14073 89
+ 4004 112
= 14075 590
imp 14076 89
imp 14074 14077
imp 14078 89
= 7 590
imp 14080 89
all 14081
imp 14082 89
+ 3847 1
= 14084 590
imp 14085 89
imp 14083 14086
imp 14087 89
imp 13515 89
imp 4331 14089
imp 14090 89
imp 14088 14091
imp 14079 14092
all 14093
* 590 553
+ 14095 17
= 14096 1001
imp 14097 89
imp 6138 14098
imp 14099 89
= 7 1001
imp 14101 89
all 14102
imp 14103 89
+ 3037 1
= 14105 1001
imp 14106 89
imp 14104 14107
imp 14108 89
= 553 5
imp 14110 292
imp 14111 89
imp 14109 14112
imp 14100 14113
all 14114
all 14115
* 1001 112
+ 14117 17
= 14118 1034
imp 14119 89
imp 4957 14120
imp 14121 89
= 7 1034
imp 14123 89
all 14124
imp 14125 89
+ 3860 1
= 14127 1034
imp 14128 89
imp 14126 14129
imp 14130 89
imp 14131 294
imp 14122 14132
all 14133
all 14134
all 14135
= 275 1117
imp 14137 89
imp 273 14138
imp 14139 89
= 285 1117
imp 14141 89
imp 283 14142
imp 14143 89
imp 14144 294
imp 14140 14145
all 14146
all 14147
all 14148
all 14149
spec 301 247 1768
spec 14150 127 14151
spec 14136 112 14152
spec 14116 5 14153
spec 14094 17 14154
spec 14070 1 14155
mp 14051 14156 1768
mp 1723 14157 1768
mp 2892 1768 1768
intro 14159
intro 14160
mp 14046 14158 14161
intro 14162
dne 14163
intro 14164
mp 1720 1768 1768
intro 14166
intro 14167
mp 1722 1768 14168
intro 14169
dne 14170
mp 1720 14165 14171
intro 14172
mp 283 1768 1768
intro 14174
intro 14175
mp 1722 1768 14176
intro 14177
dne 14178
mp 283 14173 14179
intro 14180
mp 1723 14181 1768
mp 2892 1768 14182
intro 14183
gen 14184
mp 1725 14045 14185
intro 14186
dne 14187
intro 14188
mp 316 1768 1768
intro 14190
intro 14191
mp 318 1768 14192
intro 14193
dne 14194
mp 316 14189 14195
intro 14196
mp 313 1768 1768
intro 14198
intro 14199
mp 318 1768 14200
intro 14201
dne 14202
mp 313 14197 14203
intro 14204
mp 319 14205 1768
mp 37 1768 14206
intro 14207
gen 14208
mp 321 14025 14209
intro 14210
dne 14211
mp 104 1768 14212
intro 14213
mp 327 1768 1768
intro 14215
intro 14216
mp 338 1768 14217
intro 14218
dne 14219
mp 303 14220 1768
subst 2661 1 0 14221 2812
mp 305 1768 1768
intro 14223
intro 14224
mp 325 1768 14225
intro 14226
dne 14227
mp 303 14228 1768
subst 291 0 1 14222 14229
mp 104 1768 14230
intro 14231
mp 14001 14214 14232
intro 14233
dne 14234
intro 14235
intro 14236
gen 14237
gen 14238
gen 14239
gen 14240
mp 345 14000 14241
intro 14242
= 247 193
imp 14244 89
all 14245
spec 236 127 1768
imp 6354 235
imp 7200 14248
spec 11863 168 11864
spec 14249 127 14250
spec 13494 17 13495
mp 14012 14252 14017
mp 7196 14251 14253
mp 273 1768 1768
intro 14255
intro 14256
mp 278 1768 14257
intro 14258
dne 14259
mp 273 14254 14260
mp 6440 14247 14261
= 127 17
imp 290 89
imp 14263 14264
imp 14265 89
= 246 6
imp 14267 89
all 14268
imp 14269 89
* 193 127
+ 14271 112
= 14272 553
imp 14273 89
imp 14270 14274
imp 14275 89
* 193 17
+ 14277 5
= 14278 553
imp 14279 89
imp 173 14280
imp 14281 89
imp 5976 2571
imp 5824 14283
spec 214 127 1768
spec 14284 17 14285
+ 9288 17
= 14287 590
+ 58 127
= 14289 590
imp 14290 797
imp 14288 14291
imp 12175 14292
= 246 268
imp 14294 89
all 14295
imp 14296 89
+ 475 112
= 14298 1001
+ 625 247
= 14300 1001
imp 14301 204
imp 14299 14302
imp 14297 14303
all 14304
= 1127 245
imp 14306 89
all 14307
imp 14308 89
+ 4295 127
= 14310 1034
= 365 1034
imp 14312 204
imp 14311 14313
imp 14309 14314
all 14315
all 14316
= 254 1260
= 257 1260
imp 14319 204
imp 14318 14320
imp 252 14321
all 14322
all 14323
all 14324
all 14325
spec 266 553 1768
spec 14326 1 14327
spec 13851 5 14328
spec 14317 112 14329
spec 14305 17 14330
spec 14293 127 14331
mp 173 14332 1768
mp 14279 14333 1768
mp 14273 14334 1768
mp 12088 14286 14335
= 1127 168
imp 14337 89
all 14338
imp 14339 89
+ 7018 127
= 14341 590
+ 58 17
= 14343 590
imp 14344 5976
imp 14342 14345
imp 14340 14346
= 1859 268
imp 14348 89
all 14349
imp 14350 89
+ 475 247
= 14352 1001
+ 625 112
= 14354 1001
imp 14355 204
imp 14353 14356
imp 14351 14357
all 14358
= 1104 245
imp 14360 89
all 14361
imp 14362 89
+ 4295 553
= 14364 1034
imp 14365 14313
imp 14363 14366
all 14367
all 14368
spec 13851 112 14328
spec 14369 5 14370
spec 14359 127 14371
spec 14347 17 14372
mp 14270 14373 1768
mp 14273 14374 1768
mp 14279 14375 1768
mp 7133 14336 14376
mp 14263 1768 14377
+ 14271 5
= 14272 14379
= 4324 42
imp 14381 14263
spec 4333 5 4334
spec 14382 14271 14383
= 14341 1
= 14287 14343
subst 4186 127 17 14377 4349
refl 14278
law 14388
subst 14386 17 127 14387 14389
= 1 14287
subst 14391 14278 553 1768 14389
subst 4080 14278 14379 14390 14392
subst 14385 553 14379 14393 1768
mp 14380 14384 14394
mp 290 14378 14395
intro 14396
intro 14397
mp 14279 1768 1768
intro 14399
intro 14400
mp 14281 1768 14401
intro 14402
dne 14403
mp 14279 14398 14404
intro 14405
mp 173 1768 1768
intro 14407
intro 14408
mp 14281 1768 14409
intro 14410
dne 14411
mp 173 14406 14412
intro 14413
+ 3027 17
= 14415 590
imp 14416 89
imp 4944 14417
imp 14418 89
subst 14419 247 193 1768 1768
mp 14282 14414 14420
intro 14421
mp 14273 1768 1768
intro 14423
intro 14424
mp 14275 1768 14425
intro 14426
dne 14427
mp 14273 14422 14428
intro 14429
mp 14270 1768 1768
intro 14431
intro 14432
mp 14275 1768 14433
intro 14434
dne 14435
mp 14270 14430 14436
intro 14437
+ 4118 127
= 14439 590
imp 14440 89
imp 2879 14441
imp 14442 89
subst 14443 247 193 1768 1768
mp 14276 14438 14444
mp 14266 1768 14445
intro 14446
gen 14447
mp 14246 14262 14448
intro 14449
dne 14450
intro 14451
intro 14452
gen 14453
gen 14454
gen 14455
gen 14456
gen 14457
gen 14458
mp 302 14243 14459
intro 14460
s 13778
+ 14462 1
= 14463 13778
imp 14464 89
all 14465
imp 14466 89
spec 181 254 1768
+ 13795 1
= 14469 13778
imp 14470 89
all 14471
imp 14472 89
= 14463 13795
imp 14474 89
all 14475
imp 14476 89
+ 13071 247
s 14478
+ 14479 1
* 554 17
+ 14481 127
= 14480 14482
imp 14483 89
all 14484
imp 14485 89
+ 14482 1
= 14487 5
imp 14488 89
all 14489
imp 14490 89
= 14480 5
imp 14492 89
all 14493
imp 14494 89
imp 14491 14495
imp 14486 14496
* 1103 127
+ 14498 553
s 14499
+ 14500 1
= 14501 17
imp 14502 89
all 14503
imp 14504 89
= 14501 5
imp 14506 89
all 14507
imp 14508 89
imp 108 14509
imp 14505 14510
all 14511
s 254
spec 125 14513 1768
spec 14512 257 14514
spec 14497 254 14515
+ 10900 248
+ 14517 1
= 14518 13795
imp 14519 89
all 14520
imp 14521 89
= 14463 14517
imp 14523 89
all 14524
imp 14525 89
+ 13071 554
= 14480 14527
imp 14528 89
all 14529
imp 14530 89
+ 14527 1
= 14532 5
imp 14533 89
all 14534
imp 14535 89
imp 14536 14495
imp 14531 14537
spec 14512 13436 14514
spec 14538 257 14539
+ 10900 245
+ 14541 1
= 14542 14517
imp 14543 89
all 14544
imp 14545 89
= 14463 14541
imp 14547 89
all 14548
imp 14549 89
+ 13071 248
= 14480 14551
imp 14552 89
all 14553
imp 14554 89
+ 14551 1
= 14556 5
imp 14557 89
all 14558
imp 14559 89
imp 14560 14495
imp 14555 14561
+ 253 268
spec 14512 14563 14514
spec 14562 13436 14564
= 14513 14563
= 14462 1
imp 14567 14495
spec 110 14513 1768
spec 14568 14563 14569
= 1 14541
addS 253 112
law 14572
refl 14563
law 14574
subst 14571 14563 14513 14573 14575
mp 14566 14570 14576
mp 14550 14565 14577
+ 10900 1
= 14579 10900
imp 14580 89
all 14581
imp 14582 89
+ 13071 1
= 14584 13071
imp 14585 89
all 14586
imp 14587 89
+ 13071 5
= 14556 14589
imp 14590 89
all 14591
imp 14592 89
imp 2879 14593
imp 14588 14594
+ 14498 1
= 14596 14498
imp 14597 89
all 14598
imp 14599 89
+ 14498 17
+ 14601 1
+ 14498 5
= 14602 14603
imp 14604 89
all 14605
imp 14606 89
imp 108 14607
imp 14600 14608
all 14609
+ 5363 1
= 14611 112
imp 14612 89
all 14613
imp 14614 89
+ 5363 17
+ 14616 1
= 14617 135
imp 14618 89
all 14619
imp 14620 89
imp 108 14621
imp 14615 14622
all 14623
all 14624
spec 144 253 1768
spec 14625 253 14626
spec 14610 268 14627
spec 14595 245 14628
spec 92 253 1768
mp 14583 14629 14630
mp 252 14631 1768
mp 14546 14578 14632
mp 14526 14540 14633
+ 598 1
= 14635 13795
imp 14636 89
all 14637
imp 14638 89
= 14518 598
imp 14640 89
all 14641
imp 14642 89
= 14532 14481
imp 14644 89
all 14645
imp 14646 89
+ 14481 1
= 14648 5
imp 14649 89
all 14650
imp 14651 89
imp 14652 14536
imp 14647 14653
+ 14498 1103
+ 14655 1
= 14656 17
imp 14657 89
all 14658
imp 14659 89
= 14656 5
imp 14661 89
all 14662
imp 14663 89
imp 108 14664
imp 14660 14665
all 14666
spec 125 13436 1768
spec 14667 256 14668
spec 14654 257 14669
* 248 168
+ 14671 1
= 14672 598
imp 14673 89
all 14674
imp 14675 89
= 14518 14671
imp 14677 89
all 14678
imp 14679 89
* 554 268
= 14532 14681
imp 14682 89
all 14683
imp 14684 89
+ 14681 1
= 14686 5
imp 14687 89
all 14688
imp 14689 89
imp 14690 14536
imp 14685 14691
spec 14667 13432 14668
spec 14692 256 14693
= 13436 13432
= 14517 1
imp 14696 14536
spec 110 13436 1768
spec 14697 13432 14698
= 1 14671
mulS 245 5
law 14701
refl 13432
law 14703
subst 14700 13432 13436 14702 14704
mp 14695 14699 14705
mp 14680 14694 14706
= 14686 1201
imp 14708 89
all 14709
imp 14710 89
imp 4944 14711
imp 13070 14712
= 1104 1103
imp 14714 89
all 14715
imp 14716 89
* 1103 17
+ 14718 1
= 14719 1800
imp 14720 89
all 14721
imp 14722 89
imp 108 14723
imp 14717 14724
all 14725
= 1950 112
imp 14727 89
all 14728
imp 14729 89
* 1303 17
+ 14731 1
= 14732 148
imp 14733 89
all 14734
imp 14735 89
imp 108 14736
imp 14730 14737
all 14738
all 14739
spec 157 245 1768
spec 14740 245 14741
spec 14726 6 14742
spec 14713 1 14743
mp 13066 14744 13105
mp 186 14745 1768
mp 14676 14707 14746
mp 14643 14670 14747
= 257 257
spec 14637 17 1768
mp 14749 14750 13909
intro 14751
mp 14639 14748 14752
mp 14522 14634 14753
mp 14477 14516 14754
= 257 254
= 13795 1
imp 14757 14491
spec 110 257 1768
spec 14758 254 14759
= 1 13778
refl 254
law 14762
subst 14761 254 247 1768 14763
subst 14757 247 254 14764 1768
mp 14756 14760 14765
mp 14473 14755 14766
mp 14467 14468 14767
intro 14768
mp 186 14769 12402
intro 14770
dne 14771
intro 14772
intro 14773
intro 14774
gen 14775
gen 14776
gen 14777
gen 14778
gen 14779
gen 14780
mp 267 14461 14781
intro 14782
imp 2661 89
spec 209 5 9537
imp 763 755
spec 206 5 1768
spec 14786 1 14787
mp 200 14788 1768
mp 204 14785 14789
spec 12063 1 12064
subst 2661 1 5 1768 2812
mp 104 14791 14792
mp 108 1768 14793
intro 14794
mp 14784 14790 14795
intro 14796
gen 14797
gen 14798
mp 244 14783 14799
intro 14800
spec 198 1 1768
spec 2907 1 2908
mp 235 14803 1768
subst 2661 1 0 1768 2812
mp 2905 14804 14805
intro 14806
mp 192 14802 14807
intro 14808
gen 14809
mp 237 14801 14810
intro 14811
imp 117 89
= 221 220
* 112 193
= 220 14815
= 17 112
imp 14816 14817
imp 1391 14818
= 14815 221
imp 14820 290
imp 7139 14821
all 14822
spec 226 5 1768
spec 14823 17 14824
spec 14819 1 14825
imp 11890 797
spec 206 17 1768
spec 14827 5 14828
mp 14813 14829 1768
mp 808 14826 14830
* 112 6
= 1 14832
refl 220
law 14834
subst 14833 220 221 1768 14835
mp 14814 14831 14836
subst 2573 5 17 14837 2657
mp 37 1768 14838
intro 14839
= 14815 220
imp 14841 2892
imp 132 14842
* 127 193
= 14844 221
= 127 5
imp 14845 14846
imp 6081 14847
all 14848
spec 226 17 1768
spec 14849 5 14850
spec 14843 1 14851
mp 117 14852 1768
mp 222 14853 1768
mp 37 1768 14854
intro 14855
mp 14813 14840 14856
intro 14857
dne 14858
intro 14859
gen 14860
gen 14861
gen 14862
mp 230 14812 14863
intro 14864
= 11494 0
= 127 128
= 1 7863
refl 8684
law 14869
subst 14868 8684 112 8688 14870
subst 14867 0 1 14805 14871
subst 1716 113 17 1768 14872
intro 14873
= 13438 0
= 8349 0
imp 14876 191
spec 218 64 1768
spec 14877 1 14878
+ 2993 5
= 14880 1
= 1 11899
mulS 1 5
law 14883
refl 11494
law 14885
subst 14882 11494 13438 14884 14886
subst 14881 11494 0 1768 14887
mp 14875 14879 14888
mp 191 14874 14889
intro 14890
+ 14832 11494
+ 14832 0
= 14892 14893
+ 1 11899
= 14895 10292
= 11899 0
imp 14896 14897
+ 1 11904
= 14899 13
= 11904 5
imp 14900 14901
all 14902
spec 46 11494 1768
spec 14903 0 14904
spec 14898 14832 14905
* 127 168
+ 14907 11899
= 14908 1
* 113 6
* 5896 168
= 14911 1
* 17 6
* 112 168
= 14914 1
+ 14907 0
= 1 14916
add0 14832
law 14918
refl 14893
law 14920
subst 14917 14893 14832 14919 14921
= 1 14907
refl 14832
law 14924
subst 14923 14832 14913 1768 14925
subst 14915 14832 14893 14922 14926
* 1 168
= 14911 14928
refl 14910
law 14930
subst 14929 113 17 1768 14931
subst 14912 14913 14893 14927 14932
+ 1773 112
+ 64 14934
+ 1 14935
= 1 14911
* 6091 7845
+ 5 127
* 14939 10239
= 14940 1
+ 1 64
+ 14942 14934
+ 10527 1
+ 5 8349
= 14944 14945
spec 22 64 7626
spec 14946 14934 14947
* 1 7845
* 112 7845
+ 14949 14950
* 5 10239
* 127 10239
+ 14952 14953
= 14954 1
+ 14942 14950
+ 10527 14953
= 14957 14944
= 14953 1
+ 112 1773
spec 8082 1773 8083
+ 8519 148
* 127 51
+ 14963 146
= 14964 1
+ 112 148
+ 127 146
= 14967 128
refl 14966
law 14969
subst 14968 148 1773 9061 14970
= 14964 10836
spec 53 112 1768
refl 14962
law 14974
subst 14972 8519 112 14973 14975
subst 14965 14966 14960 14971 14976
* 127 231
+ 14963 2659
= 14978 14979
spec 10605 51 10606
spec 14980 5 14981
subst 14959 14962 14960 14977 14982
subst 14959 14960 14934 14961 14983
refl 14956
law 14985
subst 14958 14950 14934 14984 14986
+ 1 14953
= 14954 14988
= 14952 1
+ 52 64
+ 7677 2993
+ 1 2993
= 14992 14993
refl 14991
law 14995
subst 14994 52 1 7739 14996
spec 7746 5 7747
subst 14990 14991 14942 14997 14998
refl 14951
law 15000
subst 14989 14949 14942 14999 15001
subst 14955 14956 14943 14987 15002
* 14939 1
+ 59 2659
= 15004 15005
spec 79 112 7757
spec 15006 7845 15007
subst 14941 14951 14943 15003 15008
subst 14941 14943 14936 14948 15009
* 6091 6
* 14939 168
= 15012 15004
refl 15011
law 15014
subst 15013 6 7845 10276 15015
spec 8082 1 8083
subst 14929 113 6091 15017 14931
subst 14912 15011 14938 15016 15018
subst 14912 14938 14936 15010 15019
subst 14937 14910 14936 15020 14931
+ 14934 14942
+ 1689 127
+ 15023 10527
= 15024 1
+ 64 112
+ 1 15026
+ 1773 15027
+ 2993 127
+ 5 15029
+ 1689 15030
= 15031 1
+ 1773 15026
+ 1 15033
+ 1689 15029
+ 5 15035
= 15036 8
+ 1689 8349
+ 2993 1690
= 15038 15039
spec 10728 64 10729
spec 15040 112 15041
refl 15034
law 15043
subst 15037 15033 14935 15042 15044
spec 10728 1 10729
spec 9693 15026 15046
subst 15032 15034 14936 15045 15047
+ 112 14942
+ 1773 15049
+ 127 10527
+ 1689 15051
= 15052 1690
= 15051 1
+ 112 64
+ 1 15055
+ 127 2993
+ 5 15057
= 15058 8
spec 8082 64 8083
refl 15056
law 15061
subst 15059 15055 15026 15060 15062
spec 8104 64 8105
subst 15054 15056 15027 15063 15064
refl 15050
law 15066
subst 15053 15049 15027 15065 15067
+ 15023 1
+ 1689 128
= 15069 15070
+ 1703 5
+ 15072 1
= 15073 10725
all 15074
spec 23 1773 1768
spec 15075 112 15076
spec 15071 14942 15077
subst 15025 15050 15028 15068 15078
subst 15025 15028 14936 15048 15079
+ 14934 11494
+ 15023 11899
= 15082 15069
= 11899 1
= 11899 59
subst 15085 6 7845 10276 14886
subst 15084 14949 14942 14999 15086
refl 15081
law 15088
subst 15083 11494 14942 15087 15089
= 14908 14895
= 14907 1
= 14907 2659
subst 15093 6 7845 10276 14925
subst 15092 14950 14934 14984 15094
refl 14892
law 15096
subst 15091 14832 14934 15095 15097
subst 14909 15081 15022 15090 15098
subst 14909 15022 14936 15080 15099
subst 14909 14936 14910 15021 15100
subst 14909 14910 14893 14933 15101
mp 14894 14906 15102
mp 14866 14891 15103
mp 2892 1768 15104
intro 15105
gen 15106
mp 116 1768 15107
intro 15108
dne 15109
intro 15110
intro 15111
gen 15112
gen 15113
gen 15114
mp 227 14865 15115
intro 15116
+ 5 193
= 15118 0
= 193 0
imp 15119 15120
imp 217 15121
all 15122
= 10292 0
= 0 0
imp 15124 15125
ind 217
intro 14020
mp 15126 15127 15128
= 9 0
nz 8
law 15131
s 18
= 15133 1
+ 17 6
= 1 15135
addS 5 1
law 15137
refl 15118
law 15139
subst 15136 15118 9 15138 15140
subst 15134 15118 0 1768 15141
mp 15130 15132 15142
intro 15143
dne 15144
intro 15145
intro 15146
gen 15147
mp 15123 15129 15148
gen 15149
mp 219 15117 15150
intro 15151
spec 6357 1 6358
spec 9304 5 15153
spec 5184 1 5185
mp 108 15155 1768
mp 187 15156 1768
mp 186 15154 15157
mp 204 15158 1768
mp 6339 6340 15159
intro 15160
dne 15161
intro 15162
intro 15163
gen 15164
gen 15165
mp 215 15152 15166
intro 15167
mp 192 14802 1768
spec 1384 1 1768
+ 245 5
= 15171 1
= 1 133
refl 135
law 15174
subst 15173 135 17 1768 15175
subst 1858 17 135 15176 2548
= 15171 128
+ 51 6091
+ 112 193
+ 127 6
= 1 15181
= 15181 1
+ 112 231
+ 127 7845
= 15185 1
+ 51 113
+ 51 5896
= 15188 231
refl 15187
law 15190
subst 15189 113 6091 15017 15191
+ 127 231
+ 51 128
= 15193 15194
spec 8094 51 8095
spec 15195 1 15196
subst 15186 15187 15179 15192 15197
= 15181 128
refl 15180
law 15200
subst 15199 193 231 10306 15201
subst 15183 15184 15179 15198 15202
subst 15182 15180 15179 15203 15201
+ 8474 1
+ 7826 5
= 15206 1
+ 7826 1
= 15208 15194
spec 9706 112 9707
spec 15209 1 15210
subst 15207 15187 15179 15192 15211
= 15171 13
refl 269
law 15214
subst 15213 268 8474 8698 15215
subst 15172 15205 15179 15212 15216
subst 15172 15179 15180 15204 15217
subst 15178 193 5 11048 15218
subst 15172 135 17 15177 15219
mp 1345 15170 15220
intro 15221
mp 1386 1768 15222
intro 15223
gen 15224
mp 196 15169 15225
intro 15226
dne 15227
mp 1348 1768 15228
intro 15229
= 112 113
= 1 8684
refl 10262
law 15233
subst 15232 10262 17 10675 15234
subst 15231 0 1 14805 15235
subst 13515 25 5 1768 15236
mp 37 1768 15237
intro 15238
dne 15239
mp 1348 1768 15240
intro 15241
mp 192 15230 15242
intro 15243
dne 15244
mp 1348 1768 15245
intro 15246
gen 15247
mp 107 1768 15248
intro 15249
dne 15250
intro 15251
intro 15252
gen 15253
gen 15254
mp 211 15168 15255
intro 15256
= 8 168
imp 15258 89
all 15259
imp 15260 89
imp 713 15261
all 15262
imp 206 15263
all 15264
imp 97 89
imp 15266 11828
all 15267
ind 206
mp 97 1768 9310
intro 15270
dne 15271
intro 15272
gen 15273
mp 15268 15269 15274
= 25 268
imp 15276 89
all 15277
imp 15278 89
spec 175 1 1768
spec 174 17 15280
spec 14827 1 1768
imp 965 14270
spec 175 17 1768
spec 15283 1 15284
mp 121 15285 1768
subst 6354 193 5 11048 15286
mp 1348 1768 15287
intro 15288
mp 763 15282 15289
mp 755 15281 15290
subst 11886 193 5 11048 15291
mp 15279 1768 15292
intro 15293
gen 15294
mp 196 15169 15295
intro 15296
dne 15297
mp 15261 1768 15298
intro 15299
spec 97 6 1768
subst 11812 0 1 14805 15301
mp 15261 1768 15302
intro 15303
mp 192 15300 15304
intro 15305
dne 15306
intro 15307
gen 15308
intro 15309
gen 15310
mp 15265 15275 15311
mp 207 15257 15312
intro 15313
imp 15120 89
= 6 193
imp 15316 89
all 15317
imp 15318 89
imp 15315 15319
imp 198 15320
all 15321
imp 15125 89
= 0 193
imp 15324 89
all 15325
imp 15326 89
imp 15323 15327
ind 198
mp 15125 1768 14020
intro 15330
dne 15331
intro 15332
mp 15328 15329 15333
= 193 193
spec 15317 1 1768
refl 193
law 15337
mp 15335 15336 15338
intro 15339
intro 15340
intro 15341
gen 15342
mp 15322 15334 15343
mp 199 15314 15344
intro 15345
mp 186 15154 1768
spec 110 1 1768
spec 109 5 15348
subst 2573 5 1 1768 2657
mp 2661 15349 15350
mp 204 15347 15351
mp 6339 6340 15352
intro 15353
intro 15354
gen 15355
gen 15356
mp 190 15346 15357
intro 15358
nz 1
law 15360
= 15118 10260
+ 1 6
= 15363 10292
= 6 0
imp 15364 15365
+ 1 168
= 15367 13
= 168 5
imp 15368 15369
all 15370
spec 46 193 1768
spec 15371 0 15372
spec 15366 5 15373
= 15135 1
= 1 10262
refl 10260
law 15377
subst 15376 10260 5 10266 15378
subst 10238 5 10260 15379 1768
+ 17 7845
= 15381 1
+ 17 231
= 15383 10248
spec 7935 51 7936
spec 15384 1 15385
subst 15382 9162 10235 10246 15386
= 15135 25
subst 15388 193 231 10306 15140
subst 15375 9161 10235 15387 15389
subst 15375 10235 7 10281 15390
subst 15375 7 10260 15380 15391
mp 15362 15374 15392
mp 15120 15361 15393
mp 89 1768 15394
intro 15395
gen 15396
mp 179 1768 15397
intro 15398
dne 15399
intro 15400
gen 15401
mp 182 15359 15402
intro 15403
spec 12173 1 1768
+ 268 5
= 15406 193
= 1 135
refl 25
law 15409
subst 15408 25 5 1768 15410
subst 2573 5 25 15411 2657
= 15406 1
+ 51 42
s 25
s 135
= 1 15416
= 15416 1
+ 42 51
+ 5 112
+ 15420 51
= 15421 1
+ 1 10239
spec 9163 17 9165
+ 1 10257
+ 5 8680
= 15426 8
refl 15425
law 15428
subst 15427 10257 10239 10670 15429
+ 15420 1
= 15431 7933
spec 22 17 7626
spec 15432 51 15433
subst 15422 15425 15423 15430 15434
subst 15422 15423 15414 15424 15435
s 42
= 1 15421
+ 42 0
s 15439
+ 15420 0
s 15441
= 15442 193
add0 42
law 15444
refl 15440
law 15446
subst 15443 15439 42 15445 15447
addS 42 0
law 15449
subst 15422 15440 15437 15448 15450
refl 15419
law 15452
subst 15438 15419 15437 15451 15453
= 15416 193
spec 6092 1 6093
refl 15415
law 15457
subst 15455 25 42 15456 15458
subst 15418 15437 15419 15454 15459
subst 15418 15419 15414 15436 15460
subst 15417 15415 15414 15461 15458
+ 8474 5
= 15463 1
+ 51 135
= 15465 231
refl 10248
law 15467
subst 15466 25 42 15456 15468
= 15205 15187
spec 9706 17 9707
spec 15470 1 15471
subst 15464 10248 15414 15469 15472
= 15406 13
refl 169
law 15475
subst 15474 168 10239 10685 15476
subst 15413 10247 15414 15473 15477
subst 15413 15414 15415 15462 15478
subst 15407 25 5 15412 15479
mp 170 15405 15480
intro 15481
mp 12175 1768 15482
intro 15483
gen 15484
mp 107 1768 15485
intro 15486
dne 15487
intro 15488
gen 15489
gen 15490
mp 176 15404 15491
intro 15492
spec 130 1 1768
+ 113 5
= 15495 18
= 8398 113
= 5896 112
imp 15497 15498
= 5766 8
= 5765 5
imp 15500 15501
all 15502
spec 40 113 1768
spec 15503 17 15504
spec 15499 5 15505
+ 5896 17
= 15507 1
+ 1 15420
+ 133 5
= 1 15510
= 15510 1
+ 17 127
+ 15513 5
= 15514 1
+ 5 6091
spec 32 112 7951
+ 17 5896
= 15518 25
refl 7933
law 15520
subst 15519 113 6091 15017 15521
+ 15513 1
+ 17 128
= 15523 15524
spec 7584 112 7585
spec 15525 1 15526
subst 15515 7933 15516 15522 15527
subst 15515 15516 15509 15517 15528
= 15510 13
spec 8082 5 8083
refl 159
law 15532
subst 15530 135 15420 15531 15533
subst 15512 15431 15509 15529 15534
subst 15511 159 15509 15535 15533
+ 6091 5
+ 14939 17
= 15538 1
+ 1 135
+ 5 133
= 15541 8
refl 15540
law 15543
subst 15542 135 15420 15531 15544
+ 14939 1
= 15546 8103
spec 22 112 7626
spec 15547 5 15548
subst 15539 15540 15509 15545 15549
= 15507 42
refl 15495
law 15552
subst 15551 113 6091 15017 15553
subst 15508 15537 15509 15550 15554
subst 15508 15509 159 15536 15555
subst 15508 159 18 1768 15556
mp 15496 15506 15557
mp 114 15494 15558
intro 15559
mp 132 1768 15560
intro 15561
gen 15562
mp 162 1768 15563
intro 15564
dne 15565
intro 15566
gen 15567
gen 15568
gen 15569
mp 167 15493 15570
intro 15571
= 14062 146
imp 15573 89
all 15574
imp 15575 89
* 553 127
+ 15577 1
= 15578 14061
imp 15579 89
all 15580
imp 15581 89
+ 1773 2659
+ 14061 15583
= 15584 146
spec 15580 15583 1768
+ 1689 64
+ 15577 15587
= 15588 3027
= 1 7475
refl 885
law 15591
subst 15590 885 127 1768 15592
subst 4186 127 885 15593 4349
* 7475 5
+ 1689 15595
+ 15577 15596
* 7475 1
= 15597 15598
= 1 5896
refl 113
law 15601
subst 15600 113 17 1768 15602
subst 1858 17 113 15603 2548
= 15597 1
+ 1773 1703
+ 4118 15606
+ 64 15607
* 885 113
* 7475 5896
= 1 15610
= 15610 1
+ 5 247
* 15613 6091
+ 17 553
* 15615 14939
= 15616 1
+ 64 1773
+ 4118 1703
+ 15618 15619
+ 2993 1689
* 127 553
+ 3839 15622
+ 15621 15623
= 15624 1
+ 1773 15619
+ 64 15626
+ 1689 15623
+ 2993 15628
= 15629 8349
+ 1689 7554
+ 3839 1690
= 15631 15632
spec 10728 4118 10729
spec 15633 1703 15634
refl 15627
law 15636
subst 15630 15626 15607 15635 15637
+ 15621 1
= 15639 15039
spec 8465 1773 8466
spec 15640 15619 15641
subst 15625 15627 15608 15638 15642
* 5 6091
* 247 6091
+ 15644 15645
* 17 14939
* 553 14939
+ 15647 15648
= 15649 1
+ 15618 15645
+ 15621 15648
= 15652 15639
= 15648 1
+ 7842 14061
+ 3847 15577
= 15656 1
+ 4118 14061
+ 3839 15577
= 15659 7554
spec 3004 112 3005
refl 15658
law 15662
subst 15660 14061 1703 15661 15663
+ 1 15577
= 15656 15665
refl 15655
law 15667
subst 15666 7842 4118 8167 15668
subst 15657 15658 15619 15664 15669
* 553 8
+ 3847 2977
= 15671 15672
* 590 8
+ 3037 2976
= 15674 15675
all 15676
spec 74 247 1768
spec 15677 1 15678
spec 15673 112 15679
subst 15654 15655 15619 15670 15680
refl 15651
law 15682
subst 15653 15645 15619 15681 15683
+ 1 15648
= 15649 15685
= 15647 1
+ 59 1773
+ 69 1689
= 15689 10549
refl 15688
law 15691
subst 15690 59 64 9751 15692
spec 7694 1 7695
spec 72 112 15694
subst 15687 15688 15618 15693 15695
refl 15646
law 15697
subst 15686 15644 15618 15696 15698
subst 15650 15651 15620 15684 15699
* 15615 1
+ 70 2977
= 15701 15702
* 135 1
+ 729 59
= 15704 15705
all 15706
spec 80 5 1768
spec 15707 247 15708
spec 15703 6091 15709
subst 15617 15646 15620 15700 15710
subst 15617 15620 15608 15643 15711
* 15613 113
* 15615 5896
= 15714 15701
refl 15713
law 15716
subst 15715 113 6091 15017 15717
* 1 5896
= 15610 15719
spec 7788 5 7789
refl 15609
law 15722
subst 15720 885 15613 15721 15723
subst 15612 15713 15614 15718 15724
subst 15612 15614 15608 15712 15725
subst 15611 15609 15608 15726 15723
+ 4118 1773
+ 64 15728
+ 1703 15729
+ 3839 1689
+ 2993 15731
+ 15622 15732
= 15733 1
+ 1703 15728
+ 64 15735
+ 15622 15731
+ 2993 15737
= 15738 8349
= 15737 1
+ 1703 1773
+ 4118 15741
+ 15622 1689
+ 3839 15743
= 15744 7554
+ 15622 1
+ 1 15622
= 15746 15747
spec 15 1703 1768
spec 15748 1773 15749
refl 15742
law 15751
subst 15745 15741 15606 15750 15752
+ 15622 7554
+ 3839 15746
= 15754 15755
* 247 590
+ 15757 8
+ 15757 1
+ 5 15759
= 15758 15760
all 15761
spec 34 1703 1768
spec 15762 4118 15763
spec 15756 1773 15764
subst 15740 15742 15607 15753 15765
refl 15736
law 15767
subst 15739 15735 15607 15766 15768
+ 15622 8349
+ 2993 15746
= 15770 15771
spec 15762 64 15763
spec 15772 15728 15773
subst 15734 15736 15608 15769 15774
* 885 1
+ 1773 15776
+ 1703 15777
+ 15622 15596
= 15779 15746
= 15596 1
+ 64 4118
+ 1773 15782
+ 2993 3839
+ 1689 15784
= 15785 1
+ 1773 4118
+ 64 15787
+ 1689 3839
+ 2993 15789
= 15790 8349
spec 10550 4118 10551
refl 15788
law 15793
subst 15791 15787 15728 15792 15794
spec 15040 4118 15041
subst 15786 15788 15729 15795 15796
= 15596 1690
= 15595 1
* 15613 1
* 15615 5
= 15801 1
+ 59 7842
+ 69 3847
= 15804 1
+ 64 7842
+ 2993 3847
= 15807 8349
refl 15806
law 15809
subst 15808 7842 4118 8167 15810
= 15804 8171
refl 15803
law 15813
subst 15812 59 64 9751 15814
subst 15805 15806 15782 15811 15815
spec 15703 1 15709
subst 15802 15803 15782 15816 15817
= 15595 64
refl 15776
law 15820
subst 15819 885 15613 15721 15821
subst 15799 15800 15782 15818 15822
refl 15777
law 15824
subst 15798 15776 15782 15823 15825
subst 15781 15783 15729 15797 15826
refl 15778
law 15828
subst 15780 15777 15729 15827 15829
+ 1 15596
= 15597 15831
+ 14061 15777
refl 15833
law 15834
subst 15832 14061 1703 15661 15835
subst 15605 15778 15730 15830 15836
subst 15605 15730 15608 15775 15837
subst 15605 15608 15609 15727 15838
subst 15599 113 17 15604 15839
subst 15589 885 127 15594 15840
mp 15585 15586 15841
intro 15842
mp 15582 1768 15843
intro 15844
gen 15845
mp 116 1768 15846
intro 15847
dne 15848
mp 15576 1768 15849
intro 15850
gen 15851
mp 131 1768 15852
intro 15853
dne 15854
intro 15855
intro 15856
gen 15857
gen 15858
gen 15859
gen 15860
mp 158 15572 15861
intro 15862
+ 1258 1
= 15864 133
imp 15865 89
all 15866
imp 15867 89
+ 553 127
+ 15869 1
= 15870 1258
imp 15871 89
all 15872
imp 15873 89
+ 1258 8
= 15875 133
spec 15872 8 1768
+ 15869 18
= 15878 6091
+ 7475 1
= 15878 15880
= 15878 1
+ 112 247
+ 5 15883
+ 1 15884
+ 885 113
+ 7475 5896
= 1 15887
= 15887 1
+ 15613 6091
+ 15615 14939
= 15891 1
+ 1 15883
+ 5 15893
spec 32 15883 7951
+ 247 6091
+ 5 15896
+ 553 14939
+ 17 15898
= 15899 25
= 15898 1
+ 1 1258
+ 5 15869
= 15903 8
spec 7788 112 7789
refl 15902
law 15906
subst 15904 1258 15883 15905 15907
+ 553 8
+ 5 1111
= 15909 15910
+ 590 8
+ 5 1956
= 15912 15913
all 15914
spec 34 247 1768
spec 15915 1 15916
spec 15911 112 15917
subst 15901 15902 15893 15908 15918
refl 15897
law 15920
subst 15900 15896 15893 15919 15921
+ 15615 1
+ 17 1111
= 15923 15924
spec 7584 247 7585
spec 15925 6091 15926
subst 15892 15897 15894 15922 15927
subst 15892 15894 15885 15895 15928
+ 15613 113
+ 15615 5896
= 15931 15923
refl 15930
law 15933
subst 15932 113 6091 15017 15934
+ 1 5896
= 15887 15936
refl 15886
law 15938
subst 15937 885 15613 15721 15939
subst 15889 15930 15890 15935 15940
subst 15889 15890 15885 15929 15941
subst 15888 15886 15885 15942 15939
+ 15883 13
+ 127 553
+ 15945 7635
= 15946 1
+ 1 15613
+ 112 15948
+ 5 15615
+ 127 15950
= 15951 1
+ 112 15613
+ 1 15953
+ 127 15615
+ 5 15955
= 15956 8
+ 127 25
= 15958 15524
spec 8094 5 8095
spec 15959 247 15960
refl 15954
law 15962
subst 15957 15953 15884 15961 15963
spec 8104 15613 8105
subst 15952 15954 15885 15964 15965
+ 247 13
+ 112 15967
+ 553 7635
+ 127 15969
= 15970 128
= 15969 1
+ 1 885
+ 5 7475
= 15974 8
refl 15973
law 15976
subst 15975 885 15613 15721 15977
spec 15911 5 15917
subst 15972 15973 15948 15978 15979
refl 15968
law 15981
subst 15971 15967 15948 15980 15982
+ 15945 1
+ 127 1111
= 15984 15985
+ 885 1
= 15987 8091
all 15988
spec 23 112 1768
spec 15989 247 15990
spec 15986 13 15991
subst 15947 15968 15949 15983 15992
subst 15947 15949 15885 15966 15993
+ 15883 8
+ 15945 18
= 15996 15984
refl 15995
law 15998
subst 15997 8 13 7893 15999
+ 1 18
= 15878 16001
refl 15875
law 16003
subst 16002 1258 15883 15905 16004
subst 15882 15995 15944 16000 16005
subst 15882 15944 15885 15994 16006
subst 15882 15885 15886 15943 16007
subst 15881 113 17 15604 16008
subst 15879 885 127 15594 16009
mp 15876 15877 16010
intro 16011
mp 15874 1768 16012
intro 16013
gen 16014
mp 116 1768 16015
intro 16016
dne 16017
mp 15868 1768 16018
intro 16019
gen 16020
mp 131 1768 16021
intro 16022
dne 16023
intro 16024
intro 16025
gen 16026
gen 16027
gen 16028
gen 16029
mp 145 15863 16030
intro 16031
= 8102 17
spec 12086 8 1768
+ 247 18
= 16035 1
= 16035 13
= 1 5765
subst 16038 5896 112 1768 5903
refl 112
law 16040
subst 9497 112 5896 16039 16041
+ 1 14939
+ 5765 5
= 1 16044
= 16044 1
+ 6088 5
= 16047 1
+ 5 4324
spec 32 127 7951
+ 17 885
= 16051 25
spec 7858 1 7859
refl 8103
law 16054
subst 16052 128 4324 16053 16055
+ 6088 1
+ 17 1865
= 16057 16058
spec 7584 127 7585
spec 16059 1 16060
subst 16048 8103 16049 16056 16061
subst 16048 16049 16043 16050 16062
= 16044 13
spec 7858 5 7859
refl 8398
law 16066
subst 16064 5896 14939 16065 16067
subst 16046 15546 16043 16063 16068
subst 16045 8398 16043 16069 16067
+ 127 13
+ 247 7635
= 16072 1
+ 5 5765
= 16074 8
refl 15936
law 16076
subst 16075 5896 14939 16065 16077
all 15911
spec 34 127 1768
spec 16079 1 16080
spec 8093 5 16081
subst 16073 15936 16043 16078 16082
= 16035 1865
refl 8102
law 16085
subst 16084 8 13 7893 16086
subst 16036 16071 16043 16083 16087
subst 16036 16043 8398 16070 16088
subst 16037 5896 112 16042 16089
subst 16036 113 17 15604 16090
mp 16033 16034 16091
intro 16092
mp 12088 1768 16093
intro 16094
gen 16095
mp 116 1768 16096
intro 16097
dne 16098
mp 7139 1768 16099
intro 16100
gen 16101
mp 116 1768 16102
intro 16103
dne 16104
intro 16105
intro 16106
gen 16107
gen 16108
gen 16109
mp 126 16032 16110
intro 16111
= 10260 1
spec 106 0 1768
= 10262 1
subst 16115 5 1 1768 10266
mp 16113 16114 16116
intro 16117
intro 16118
gen 16119
gen 16120
mp 111 16112 16121
intro 16122
= 10287 193
spec 100 51 1768
= 1 6
subst 16126 193 231 10306 15338
subst 10291 231 193 16127 10289
mp 16124 16125 16128
intro 16129
gen 16130
mp 103 16123 16131
intro 16132
spec 95 1 1768
spec 3 1 1768
mp 3 16134 16135
intro 16136
gen 16137
mp 98 16133 16138
intro 16139
= 10292 1
spec 90 0 1768
mp 16141 16142 10296
intro 16143
gen 16144
mp 93 16140 16145
intro 16146
* 69 193
* 17 221
= 16148 16149
imp 84 16150
all 16151
* 59 0
* 1 0
* 5 16154
= 16153 16155
ind 84
* 69 0
= 16158 1
* 5 0
* 17 0
= 16161 70
= 1 16160
mul0 1
law 16164
refl 16154
law 16166
subst 16163 16154 0 16165 16167
refl 16160
law 16169
subst 16162 0 16154 16168 16170
= 1 16161
mul0 5
law 16173
subst 16172 16160 0 16174 16170
subst 2905 16160 16155 16171 16175
mul0 59
law 16177
subst 16159 0 16155 16176 16178
mp 16156 16157 16179
* 314 6
= 16181 1
+ 82 69
* 314 5
+ 16184 314
= 16185 1
+ 83 69
+ 10971 314
= 16188 1
+ 59 5
* 17 16190
+ 69 17
* 112 16192
= 16193 729
= 1 14913
mulS 5 1
law 16196
refl 221
law 16198
subst 16195 221 16190 16197 16199
refl 16191
law 16201
subst 16194 16190 221 16200 16202
= 1 16193
* 112 350
+ 10971 729
= 16205 16206
spec 8532 59 8533
spec 16207 5 16208
subst 16204 16191 16187 16209 16202
subst 16189 16191 16149 16203 16210
= 16185 10044
refl 16183
law 16213
subst 16212 82 83 1768 16214
subst 16186 16187 16149 16211 16215
mulS 69 1
law 16217
subst 16182 16183 16149 16216 16218
intro 16219
gen 16220
mp 16152 16180 16221
gen 16222
gen 16223
mp 87 16147 16224
intro 16225
+ 112 17
* 16227 5
= 16228 1
* 1 18
* 5 16227
= 16231 1
+ 9660 64
+ 1773 2993
= 16234 1
+ 70 64
+ 148 2993
= 16237 328
spec 66 1 1768
spec 65 5 16239
refl 16236
law 16241
subst 16238 64 59 16240 16242
= 16234 14993
spec 65 17 16239
refl 16233
law 16246
subst 16244 9660 70 16245 16247
subst 16235 16236 77 16243 16248
* 5 113
+ 1773 59
= 16250 16251
spec 73 17 7731
spec 16252 5 16253
subst 16232 16233 77 16249 16254
* 16227 1
* 1 16227
= 16256 16257
spec 66 18 1768
spec 16258 1 16259
subst 16229 16230 77 16255 16260
gen 16261
gen 16262
gen 16263
mp 81 16226 16264
intro 16265
* 17 15118
+ 69 220
= 16267 16268
imp 72 16269
all 16270
* 5 10292
+ 59 16160
= 16272 16273
ind 72
* 17 10260
= 16276 1
= 69 1
+ 59 0
+ 69 0
= 16280 350
refl 16279
law 16282
subst 16281 0 16160 16175 16283
= 1 16280
add0 59
law 16286
subst 16285 16279 59 16287 16283
subst 16278 16279 16273 16284 16288
= 16276 70
refl 16272
law 16291
subst 16290 10292 1 10296 16292
subst 16277 59 16273 16289 16293
mp 16274 16275 16294
* 112 15135
= 16296 1
* 17 9
* 112 15133
= 16299 1
+ 68 17
* 112 18
+ 16302 112
= 16303 1
+ 71 17
+ 314 148
+ 16306 112
= 16307 1
+ 70 17
+ 69 16309
+ 148 112
+ 314 16311
= 16312 315
mulS 17 1
law 16314
subst 14833 220 16309 16315 14835
refl 16310
law 16317
subst 16313 16309 220 16316 16318
+ 16306 1
+ 314 328
= 16320 16321
+ 14047 1
+ 274 8
= 16323 16324
all 16325
spec 23 69 1768
spec 16326 70 16327
spec 16322 17 16328
subst 16308 16310 16268 16319 16329
= 16303 6091
refl 16301
law 16332
subst 16331 68 71 1768 16333
subst 16304 16305 16268 16330 16334
mulS 17 8
law 16336
subst 16300 16301 16268 16335 16337
= 16296 729
refl 16267
law 16340
subst 16339 15118 9 15138 16341
subst 16297 16298 16268 16338 16342
intro 16343
gen 16344
mp 16271 16295 16345
gen 16346
gen 16347
mp 75 16266 16348
intro 16349
= 221 13180
imp 65 16351
all 16352
= 16154 48
ind 65
= 16160 1
* 0 5
= 1 16357
spec 49 1 1768
refl 48
law 16360
subst 16358 48 0 16359 16361
subst 16356 0 48 16362 16165
mp 16354 16355 16363
= 14913 1
= 16192 1
+ 64 5
= 1 5200
spec 62 1 1768
spec 61 5 16369
refl 13180
law 16371
subst 16368 13180 16367 16370 16372
= 16192 42
refl 16190
law 16375
subst 16374 59 64 1768 16376
subst 16366 16367 13180 16373 16377
subst 16365 16190 13180 16378 16197
intro 16379
gen 16380
mp 16353 16364 16381
gen 16382
mp 67 16350 16383
intro 16384
* 6 193
+ 221 193
= 16386 16387
imp 61 16388
all 16389
+ 16154 0
= 13320 16391
ind 61
= 13324 1
+ 16160 0
= 1 16395
add0 16154
law 16397
refl 16391
law 16399
subst 16396 16391 16154 16398 16400
subst 2905 16154 16391 16401 16168
subst 16394 0 16391 16402 13328
mp 16392 16393 16403
* 168 6
= 16405 1
+ 475 168
= 16407 1
+ 60 6
+ 69 5
+ 16410 168
= 16411 1
+ 60 5
s 16413
+ 16410 17
s 16415
= 16416 1
+ 16190 1
s 16418
+ 16192 5
s 16420
= 16421 1
+ 16190 193
+ 16192 6
= 16424 15363
refl 16423
law 16426
subst 16425 16190 221 16200 16427
= 1 16424
addS 16190 1
law 16430
subst 16429 16423 16419 16431 16427
subst 16422 16423 16387 16428 16432
= 16416 193
+ 16410 1
+ 350 5
= 16435 16436
+ 868 1
+ 315 5
= 16438 16439
all 16440
spec 29 59 1768
spec 16441 1 16442
spec 16437 5 16443
refl 16414
law 16445
subst 16434 16413 16418 16444 16446
subst 16417 16419 16387 16433 16447
addS 60 5
law 16449
subst 16412 16414 16387 16448 16450
= 16407 15367
subst 16452 58 60 1768 13448
subst 16408 16409 16387 16451 16453
mulS 6 1
law 16455
subst 16406 13446 16387 16454 16456
intro 16457
gen 16458
mp 16390 16404 16459
gen 16460
mp 63 16385 16461
intro 16462
* 51 193
= 16464 193
imp 56 16465
all 16466
* 51 0
= 16468 0
ind 56
mul0 51
law 16471
mp 16469 16470 16472
* 51 6
= 16474 1
+ 55 51
+ 456 51
= 16477 1
+ 55 0
s 16479
+ 456 0
s 16481
= 16482 1
s 55
= 457 193
refl 16484
law 16486
subst 16485 55 1 1768 16487
= 16482 193
add0 55
law 16490
refl 16480
law 16492
subst 16489 16479 55 16491 16493
subst 16483 16484 193 16488 16494
addS 55 0
law 16496
subst 16478 16480 193 16495 16497
mulS 51 1
law 16499
subst 16475 16476 193 16498 16500
intro 16501
gen 16502
mp 16467 16473 16503
mp 57 16463 16504
intro 16505
= 7677 1
+ 16154 1
+ 16160 5
= 16509 1
= 16509 13
refl 16508
law 16512
subst 16511 16154 0 16165 16513
subst 16510 2 1 16135 16514
mulS 1 0
law 16516
subst 16507 16508 1 16515 16517
gen 16518
mp 54 16506 16519
intro 16520
* 0 193
= 16522 0
imp 49 16523
all 16524
* 0 0
= 16526 0
ind 49
mul0 0
law 16529
mp 16527 16528 16530
* 0 6
= 16532 1
+ 48 0
+ 16357 0
= 16535 1
add0 48
law 16537
subst 16536 48 0 1768 16538
mulS 0 1
law 16540
subst 16533 16534 0 16539 16541
intro 16542
gen 16543
mp 16525 16531 16544
mp 50 16521 16545
intro 16546
= 113 25
imp 16548 2892
= 128 8
imp 16550 14846
all 16551
spec 40 17 1768
spec 16552 5 16553
spec 16549 1 16554
= 135 1
= 15420 1
spec 14 5 10288
subst 16557 13 8 16558 1768
subst 16556 42 8 16559 15456
mp 36 16555 16560
intro 16561
gen 16562
gen 16563
gen 16564
mp 47 16547 16565
intro 16566
+ 17 193
= 16568 15118
imp 16569 37
imp 38 16570
all 16571
= 10260 10292
imp 16573 104
ind 38
subst 16115 10292 1 10296 1768
subst 291 10260 1 16576 15379
intro 16577
mp 16574 16575 16578
= 15415 9
inj 25 8
law 16581
+ 112 6
= 16583 1
subst 16584 15118 9 15138 1768
= 1 16583
addS 17 1
law 16587
refl 16568
law 16589
subst 16586 16568 15415 16588 16590
subst 15418 16568 9 16585 16591
mp 16580 16582 16592
mp 36 1768 16593
intro 16594
intro 16595
gen 16596
mp 16572 16579 16597
gen 16598
gen 16599
mp 41 16567 16600
intro 16601
+ 112 18
= 16603 1
+ 16227 5
= 16605 1
+ 7635 1
+ 17 112
+ 16608 1
= 16609 8376
spec 7584 17 7585
spec 16610 1 16611
= 16605 13
spec 6092 5 6093
refl 19
law 16615
subst 16613 18 7635 16614 16616
subst 16606 16607 31 16612 16617
= 1 16605
+ 16227 1
= 16620 8375
spec 8400 5 8401
spec 16621 1 16622
subst 16619 19 20 16623 16616
subst 16604 19 31 16618 16624
gen 16625
gen 16626
gen 16627
mp 35 16602 16628
intro 16629
+ 17 13
+ 135 17
= 1 16632
spec 8400 1 8401
spec 7583 5 16634
refl 26
law 16636
subst 16633 26 16631 16635 16637
= 16603 113
refl 20
law 16640
subst 16639 8 13 7893 16641
subst 16604 16631 26 16638 16642
subst 16606 20 26 16643 16623
gen 16644
gen 16645
gen 16646
mp 30 16630 16647
intro 16648
+ 18 193
+ 17 15118
= 16650 16651
imp 21 16652
all 16653
+ 8 0
+ 5 10292
= 16655 16656
ind 21
+ 18 0
= 16659 1
= 18 25
= 1 10260
refl 10292
law 16663
subst 16662 10292 1 10296 16664
refl 8
law 16666
subst 16661 1 10292 16665 16667
add0 8
law 16669
subst 16660 8 16656 16668 16670
mp 16657 16658 16671
+ 16227 6
= 16673 1
s 19
s 16605
= 16676 1
s 20
s 16603
= 16679 1
+ 17 9
+ 112 15133
= 16682 113
refl 16681
law 16684
subst 16683 9 15118 15141 16685
= 1 16682
addS 17 8
law 16688
subst 16687 16681 16678 16689 16685
subst 16680 16681 16651 16686 16690
= 16676 193
refl 16675
law 16693
subst 16692 19 20 1768 16694
subst 16677 16678 16651 16691 16695
addS 18 1
law 16697
subst 16674 16675 16651 16696 16698
intro 16699
gen 16700
mp 16654 16672 16701
gen 16702
gen 16703
mp 24 16649 16704
intro 16705
= 15118 10230
imp 14 16707
all 16708
= 10292 2
ind 14
+ 0 5
= 1 16712
refl 2
law 16714
subst 16713 2 1 16135 16715
subst 16113 1 2 16716 10296
mp 16710 16711 16717
s 13
= 1 10233
spec 11 1 1768
spec 10 5 16721
subst 16720 10230 16719 16722 10308
= 15133 193
refl 9
law 16725
subst 16724 8 13 1768 16726
subst 15134 16719 10230 16723 16727
subst 15375 9 10230 16728 15138
intro 16729
gen 16730
mp 16709 16718 16731
gen 16732
mp 16 16706 16733
intro 16734
+ 6 193
s 15118
= 16736 16737
imp 10 16738
all 16739
+ 193 0
= 16741 10293
ind 10
+ 6 0
= 16744 1
subst 15316 1 10292 16665 15338
add0 193
law 16747
subst 16745 193 10293 16746 16748
mp 16742 16743 16749
+ 168 6
= 16751 1
s 7
s 10236
= 16754 1
s 9
s 15133
= 16757 193
refl 16756
law 16759
subst 16758 9 15118 15141 16760
= 16754 193
refl 16753
law 16763
subst 16762 7 9 1768 16764
subst 16755 16756 16737 16761 16765
addS 6 1
law 16767
subst 16752 16753 16737 16766 16768
intro 16769
gen 16770
mp 16740 16750 16771
gen 16772
mp 12 16735 16773
intro 16774
+ 0 193
= 16776 193
imp 3 16777
all 16778
+ 0 0
= 16780 0
ind 3
add0 0
law 16783
mp 16781 16782 16784
+ 0 6
= 16786 1
s 2
s 16712
= 16789 193
refl 16788
law 16791
subst 16790 2 1 1768 16792
addS 0 1
law 16794
subst 16787 16788 193 16793 16795
intro 16796
gen 16797
mp 16779 16785 16798
mp 4 16775 16799"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n2) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n1) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((((n4 * n5) + n6) = n3) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n5))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n2) = n7))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = n1)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) ∧ (n3 = (n6 * n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (((n4 * n5) + n6) = n3))))) → (n2 = n5))))))))))) :=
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
