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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
z
s 1
+ 0 2
v n0
+ 4 2
* 3 5
* 5 0
+ 7 4
+ 8 2
= 6 9
all 10
all 11"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
+ 17 39
+ 5 39
* 70 71
= 72 1
+ 52 5
+ 1 74
+ 39 75
+ 1 39
* 77 5
+ 78 1
+ 79 39
* 71 17
+ 81 5
+ 82 39
= 1 83
= 83 1
+ 75 39
* 5 17
+ 87 17
+ 5 88
+ 89 39
= 90 1
+ 39 74
+ 1 92
+ 39 1
+ 5 94
+ 39 8
= 95 96
hyp
spec 34 1 98
spec 33 39 99
spec 97 74 100
+ 74 39
+ 1 102
+ 88 39
+ 5 104
= 105 8
= 104 1
+ 39 5
+ 52 108
+ 87 94
+ 87 1
+ 39 111
= 110 112
v n3
* 17 114
+ 115 8
+ 115 1
+ 5 117
= 116 118
all 119
spec 34 52 98
spec 120 39 121
spec 113 5 122
+ 52 71
+ 87 70
= 125 111
+ 1 17
= 25 127
spec 15 5 98
spec 128 39 129
refl 124
law 131
subst 126 71 108 130 132
+ 88 1
+ 87 25
= 134 135
+ 115 5
+ 137 1
= 138 116
all 139
spec 23 52 98
spec 140 5 141
spec 136 39 142
subst 107 124 109 133 143
subst 107 109 92 123 144
refl 103
law 146
subst 106 102 92 145 147
+ 89 1
+ 5 134
= 149 150
spec 23 1 98
spec 22 74 152
spec 151 39 153
subst 91 103 93 148 154
subst 91 93 76 101 155
= 83 77
= 82 1
+ 74 1
+ 88 5
= 160 1
+ 52 13
+ 87 8
+ 5 111
= 163 164
spec 120 1 121
spec 165 5 166
+ 52 8
+ 87 18
= 169 111
spec 128 1 129
refl 168
law 172
subst 170 8 13 171 173
spec 136 1 142
subst 161 168 162 174 175
subst 161 162 75 167 176
= 82 13
= 81 1
* 94 5
* 108 17
= 181 1
+ 5 52
spec 128 52 129
* 39 5
+ 185 52
* 39 17
+ 187 87
+ 1 87
= 188 189
spec 44 5 98
refl 186
law 192
subst 190 185 5 191 193
* 108 1
+ 43 47
= 195 196
all 197
spec 68 39 98
spec 198 1 199
spec 197 5 200
subst 182 186 183 194 201
subst 182 183 74 184 202
* 1 17
= 81 204
spec 15 1 98
spec 14 39 206
refl 78
law 208
subst 205 77 94 207 209
subst 179 180 74 203 210
refl 79
law 212
subst 178 78 74 211 213
subst 158 159 75 177 214
refl 80
law 216
subst 157 79 75 215 217
subst 85 86 76 156 218
subst 84 80 76 219 217
* 108 94
+ 39 17
* 222 108
= 223 1
+ 94 74
+ 108 1
= 226 96
all 227
spec 23 39 98
spec 228 1 229
spec 227 74 230
* 39 94
* 5 94
+ 232 233
* 39 108
* 17 108
+ 235 236
= 237 1
+ 94 233
+ 108 236
= 240 226
= 236 1
* 5 39
+ 243 47
* 17 39
+ 245 57
= 246 1
+ 5 47
+ 17 57
= 249 25
= 58 204
spec 54 5 98
spec 251 1 252
refl 248
law 254
subst 250 47 52 253 255
+ 1 57
= 246 257
spec 41 5 98
refl 244
law 260
subst 258 243 5 259 261
subst 247 248 183 256 262
* 17 94
+ 245 58
= 264 265
* 114 8
* 114 5
* 114 1
+ 268 269
= 267 270
all 271
spec 62 5 98
spec 272 39 273
spec 266 1 274
subst 242 244 183 263 275
subst 242 183 74 184 276
refl 239
law 278
subst 241 233 74 277 279
+ 1 236
= 237 281
= 235 1
* 39 39
+ 284 43
+ 284 185
= 286 1
+ 39 43
+ 39 185
= 289 94
spec 44 1 98
refl 288
law 292
subst 290 43 1 291 293
+ 1 185
= 286 295
spec 44 39 98
refl 285
law 298
subst 296 284 39 297 299
subst 287 288 94 294 300
= 232 285
* 39 8
+ 185 43
= 303 304
all 305
spec 62 39 98
spec 306 39 307
spec 302 1 308
subst 283 285 94 301 309
refl 234
law 311
subst 282 232 94 310 312
subst 238 239 225 280 313
* 222 1
+ 43 58
= 315 316
spec 198 5 199
spec 317 94 318
subst 224 234 225 314 319
subst 224 225 76 231 320
* 108 77
* 222 71
= 323 315
refl 322
law 325
subst 324 77 94 207 326
* 1 71
= 72 328
* 71 77
refl 330
law 331
subst 329 71 108 130 332
subst 73 322 221 327 333
subst 73 221 76 321 334
subst 73 76 80 220 335
gen 336
gen 337
intro 338
+ 114 17
* 340 5
= 341 1
* 1 18
* 5 340
= 344 1
+ 204 52
* 5 114
+ 347 87
= 348 1
+ 58 52
+ 268 87
+ 268 1
= 351 352
spec 54 1 98
spec 53 5 354
refl 350
law 356
subst 353 52 47 355 357
= 348 189
spec 53 17 354
refl 346
law 361
subst 359 204 58 360 362
subst 349 350 65 358 363
+ 114 1
* 5 365
+ 347 47
= 366 367
spec 62 1 98
spec 61 17 369
spec 368 5 370
subst 345 346 65 364 371
* 340 1
* 1 340
= 373 374
spec 54 18 98
spec 375 1 376
subst 342 343 65 372 377
gen 378
gen 379
gen 380
mp 69 339 381
intro 382
s 1
+ 5 384
* 17 385
* 17 384
+ 57 387
= 386 388
imp 60 389
all 390
+ 1 0
* 5 392
* 5 0
+ 47 394
= 393 395
ind 60
+ 5 0
* 17 398
= 399 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 403 404
* 17 0
= 1 406
mul0 5
law 408
refl 394
law 410
subst 407 394 0 409 411
refl 402
law 413
subst 405 0 394 412 414
= 1 403
add0 47
law 417
subst 416 402 47 418 414
subst 401 402 395 415 419
= 399 58
add0 1
law 422
refl 393
law 424
subst 421 392 1 423 425
subst 400 47 395 420 426
mp 396 397 427
+ 17 6
* 114 429
= 430 1
* 17 9
s 18
* 114 433
= 434 1
+ 56 17
* 114 18
+ 437 114
= 438 1
+ 59 17
* 114 17
+ 441 268
+ 442 114
= 443 1
+ 58 17
+ 57 445
+ 268 114
+ 441 447
+ 441 1
= 448 449
* 114 6
= 1 451
mulS 17 1
law 453
refl 387
law 455
subst 452 387 445 454 456
refl 446
law 458
subst 450 445 387 457 459
+ 442 1
+ 441 352
= 461 462
v n4
* 464 114
+ 465 5
+ 466 1
+ 465 8
= 467 468
all 469
spec 23 57 98
spec 470 58 471
spec 463 17 472
subst 444 446 388 460 473
+ 1 114
= 438 475
refl 436
law 477
subst 476 56 59 98 478
subst 439 440 388 474 479
mulS 17 8
law 481
subst 435 436 388 480 482
= 430 269
addS 5 1
law 485
refl 386
law 487
subst 484 385 9 486 488
subst 431 432 388 483 489
intro 490
gen 491
mp 391 428 492
gen 493
gen 494
mp 63 383 495
intro 496
* 5 384
* 384 5
= 498 499
imp 53 500
all 501
* 1 0
= 503 36
ind 53
= 394 1
* 0 5
= 1 507
spec 37 1 98
refl 36
law 510
subst 508 36 0 509 511
mul0 1
law 513
subst 506 0 36 512 514
mp 504 505 515
* 17 6
= 517 1
+ 47 5
+ 57 17
= 520 1
* 6 17
= 1 522
spec 50 1 98
spec 49 5 524
refl 499
law 526
subst 523 499 74 525 527
= 520 127
refl 519
law 530
subst 529 47 52 98 531
subst 521 74 499 528 532
mulS 5 1
law 534
subst 518 519 499 533 535
intro 536
gen 537
mp 502 516 538
gen 539
mp 55 497 540
intro 541
* 6 384
+ 498 384
= 543 544
imp 49 545
all 546
* 384 0
+ 503 0
= 548 549
ind 49
* 6 0
= 552 1
= 0 1
+ 394 0
= 1 555
add0 503
law 557
refl 549
law 559
subst 556 549 503 558 560
= 1 394
refl 503
law 563
subst 562 503 0 514 564
subst 554 503 549 561 565
mul0 384
law 567
subst 553 0 549 566 568
mp 550 551 569
s 17
* 571 6
= 572 1
+ 46 6
* 571 5
+ 575 571
= 576 1
+ 48 6
+ 57 5
+ 579 571
= 580 1
+ 48 5
s 582
+ 579 17
s 584
= 585 1
+ 519 1
s 587
+ 520 5
s 589
= 590 1
+ 519 384
+ 520 6
+ 1 6
= 593 594
= 1 517
refl 498
law 597
subst 596 498 519 535 598
refl 592
law 600
subst 595 519 498 599 601
= 1 593
addS 519 1
law 604
subst 603 592 588 605 601
subst 591 592 544 602 606
= 585 384
+ 579 1
+ 404 5
= 609 610
+ 441 5
+ 612 1
+ 449 5
= 613 614
all 615
spec 29 47 98
spec 616 1 617
spec 611 5 618
refl 583
law 620
subst 608 582 587 619 621
subst 586 588 544 607 622
addS 48 5
law 624
subst 581 583 544 623 625
+ 1 571
= 576 627
refl 574
law 629
subst 628 46 48 98 630
subst 577 578 544 626 631
mulS 6 1
law 633
subst 573 574 544 632 634
intro 635
gen 636
mp 547 570 637
gen 638
mp 51 542 639
intro 640
* 39 384
= 642 384
imp 44 643
all 644
* 39 0
= 646 0
ind 44
mul0 39
law 649
mp 647 648 650
* 39 6
= 652 1
+ 43 39
+ 185 39
= 655 1
+ 43 0
s 657
+ 185 0
s 659
= 660 1
s 43
s 185
= 663 384
refl 662
law 665
subst 664 43 1 98 666
= 660 384
add0 43
law 669
refl 658
law 671
subst 668 657 43 670 672
subst 661 662 384 667 673
addS 43 0
law 675
subst 656 658 384 674 676
mulS 39 1
law 678
subst 653 654 384 677 679
intro 680
gen 681
mp 645 651 682
mp 45 641 683
intro 684
= 243 1
+ 503 1
+ 394 5
= 688 1
spec 3 1 98
= 688 13
refl 687
law 692
subst 691 503 0 514 693
subst 689 2 1 690 694
mulS 1 0
law 696
subst 686 687 1 695 697
gen 698
mp 42 685 699
intro 700
* 0 384
= 702 0
imp 37 703
all 704
* 0 0
= 706 0
ind 37
mul0 0
law 709
mp 707 708 710
* 0 6
= 712 1
+ 36 0
+ 507 0
= 715 1
add0 36
law 717
subst 716 36 0 98 718
mulS 0 1
law 720
subst 713 714 0 719 721
intro 722
gen 723
mp 705 711 724
mp 38 701 725
intro 726
+ 114 18
= 728 1
+ 340 5
= 730 1
+ 5 17
+ 732 1
+ 17 114
+ 734 1
+ 17 365
= 735 736
+ 114 5
+ 738 1
+ 114 8
= 739 740
all 741
spec 23 5 98
spec 742 17 743
spec 737 1 744
= 730 13
= 365 475
spec 15 17 98
spec 747 5 748
refl 19
law 750
subst 746 18 732 749 751
subst 731 733 31 745 752
= 1 730
+ 340 1
+ 114 25
= 755 756
+ 464 5
+ 758 1
+ 464 8
= 759 760
all 761
spec 23 17 98
spec 762 5 763
spec 757 1 764
subst 754 19 20 765 751
subst 729 19 31 753 766
gen 767
gen 768
gen 769
mp 35 727 770
intro 771
+ 17 13
+ 738 17
= 1 774
spec 762 1 763
spec 741 5 776
refl 26
law 778
subst 775 26 773 777 779
= 728 365
refl 20
law 782
subst 781 8 13 171 783
subst 729 773 26 780 784
subst 731 20 26 785 765
gen 786
gen 787
gen 788
mp 30 772 789
intro 790
+ 18 384
+ 17 385
= 792 793
imp 21 794
all 795
+ 8 0
+ 5 392
= 797 798
ind 21
+ 18 0
= 801 1
= 18 25
= 1 398
refl 392
law 805
subst 804 392 1 423 806
refl 8
law 808
subst 803 1 392 807 809
add0 8
law 811
subst 802 8 798 810 812
mp 799 800 813
+ 340 6
= 815 1
s 19
s 730
= 818 1
s 20
s 728
= 821 1
+ 17 9
+ 114 433
= 824 365
= 1 429
refl 385
law 827
subst 826 385 9 486 828
refl 823
law 830
subst 825 9 385 829 831
= 1 824
addS 17 8
law 834
subst 833 823 820 835 831
subst 822 823 793 832 836
= 818 384
refl 817
law 839
subst 838 19 20 98 840
subst 819 820 793 837 841
addS 18 1
law 843
subst 816 817 793 842 844
intro 845
gen 846
mp 796 814 847
gen 848
gen 849
mp 24 791 850
intro 851
+ 384 5
= 385 853
imp 14 854
all 855
= 392 2
ind 14
= 398 1
+ 0 5
= 1 860
refl 2
law 862
subst 861 2 1 690 863
subst 859 1 2 864 423
mp 857 858 865
= 429 1
= 433 1
s 13
+ 6 17
= 1 870
spec 11 1 98
spec 10 5 872
refl 853
law 874
subst 871 853 869 873 875
= 433 384
refl 9
law 878
subst 877 8 13 98 879
subst 868 869 853 876 880
subst 867 9 853 881 486
intro 882
gen 883
mp 856 866 884
gen 885
mp 16 852 886
intro 887
+ 6 384
s 385
= 889 890
imp 10 891
all 892
+ 384 0
s 392
= 894 895
ind 10
+ 6 0
= 898 1
= 6 384
refl 384
law 901
subst 900 1 392 807 902
add0 384
law 904
subst 899 384 895 903 905
mp 896 897 906
+ 571 6
= 908 1
s 7
+ 571 5
s 911
= 912 1
s 9
s 433
= 915 384
refl 914
law 917
subst 916 9 385 829 918
= 912 384
refl 910
law 921
subst 920 7 9 98 922
subst 913 914 890 919 923
addS 6 1
law 925
subst 909 910 890 924 926
intro 927
gen 928
mp 893 907 929
gen 930
mp 12 888 931
intro 932
+ 0 384
= 934 384
imp 3 935
all 936
+ 0 0
= 938 0
ind 3
add0 0
law 941
mp 939 940 942
+ 0 6
= 944 1
s 2
s 860
= 947 384
refl 946
law 949
subst 948 2 1 98 950
addS 0 1
law 952
subst 945 946 384 951 953
intro 954
gen 955
mp 937 943 956
mp 4 933 957"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 + (Nat.succ 0)) * (n1 + (Nat.succ 0))) = ((((n1 + (Nat.succ 0)) * n0) + n1) + (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 + (Nat.succ 0)) * (n1 + (Nat.succ 0))) = ((((n1 + (Nat.succ 0)) * n0) + n1) + (Nat.succ 0))))) :=
  exportedNegative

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
