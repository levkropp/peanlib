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
imp 25 7
= 5 1
imp 27 17
imp 27 7
s 5
+ 30 3
= 31 12
imp 32 7
all 33
imp 34 7
v n3
= 11 36
imp 37 7
all 38
imp 39 7
imp 40 7
imp 35 41
imp 10 42
all 43
imp 44 7
imp 16 45
imp 46 7
imp 47 7
imp 10 48
imp 49 7
imp 29 50
imp 51 7
imp 28 52
imp 53 7
imp 54 35
all 55
imp 26 56
imp 56 26
imp 58 7
imp 57 59
imp 60 7
imp 10 61
all 62"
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
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
* 137 17
+ 143 1
* 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
+ 122 5
+ 156 1
= 157 18
imp 158 89
all 159
imp 160 89
imp 161 127
all 162
all 163
all 164
s 17
+ 166 1
= 167 6
imp 168 89
all 169
imp 170 89
imp 118 171
all 172
all 173
= 7 5
imp 175 89
all 176
imp 177 89
imp 178 89
all 179
= 167 5
imp 181 89
all 182
imp 183 89
imp 114 89
imp 184 185
all 186
all 187
= 1 0
imp 189 89
s 1
= 5 191
imp 192 89
all 193
imp 194 89
imp 190 195
all 196
imp 118 89
= 8 17
imp 199 89
all 200
imp 201 89
imp 198 202
all 203
all 204
imp 185 184
imp 118 206
all 207
all 208
imp 202 114
imp 118 210
all 211
all 212
= 7 17
imp 214 89
all 215
imp 216 89
imp 198 217
all 218
all 219
imp 184 89
imp 221 202
all 222
all 223
s 51
+ 225 1
= 226 5
imp 227 89
all 228
imp 229 89
= 59 17
imp 231 89
all 232
imp 233 89
= 17 51
= 1 51
imp 235 236
imp 235 89
= 59 122
imp 239 89
all 240
imp 241 89
= 59 137
imp 243 89
all 244
imp 245 89
imp 246 89
imp 217 247
imp 230 248
all 249
imp 250 89
imp 242 251
imp 252 89
imp 253 89
imp 230 254
imp 255 89
imp 238 256
imp 257 89
imp 237 258
imp 259 89
imp 260 202
all 261
imp 234 262
imp 230 263
all 264
all 265
= 70 5
imp 267 89
all 268
imp 269 89
= 5 51
imp 271 89
imp 236 89
= 1 5
imp 273 274
imp 234 275
all 276
imp 277 89
imp 230 278
imp 279 89
imp 280 89
imp 185 281
imp 272 282
imp 270 283
all 284
all 285
= 226 17
imp 287 89
all 288
imp 289 89
imp 184 281
imp 290 291
imp 270 292
all 293
all 294
imp 274 89
imp 296 89
imp 273 297
imp 298 89
imp 299 89
imp 234 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 281 305
imp 230 306
all 307
= 48 5
imp 309 89
all 310
imp 311 89
imp 312 189
all 313
= 5 0
imp 315 89
imp 190 316
imp 270 317
all 318
all 319
+ 51 1
= 321 5
imp 322 89
all 323
imp 324 89
= 25 69
imp 326 89
all 327
imp 328 89
imp 325 329
all 330
all 331
imp 190 118
imp 270 333
all 334
all 335
imp 217 89
imp 230 337
imp 338 89
imp 339 89
imp 234 340
imp 341 89
imp 342 89
all 343
imp 344 89
imp 281 345
imp 230 346
all 347
imp 234 89
imp 217 349
imp 230 350
all 351
imp 352 89
imp 230 353
imp 354 89
imp 280 355
imp 355 280
imp 357 89
imp 356 358
imp 359 89
all 360
* 122 1
= 362 17
imp 363 89
all 364
imp 365 89
= 362 5
imp 367 89
all 368
imp 369 89
imp 270 370
imp 366 371
all 372
all 373
all 374
imp 242 89
imp 217 376
imp 230 377
all 378
imp 379 89
imp 234 380
imp 381 89
imp 382 89
imp 230 383
imp 384 89
imp 385 280
all 386
all 387
imp 271 236
imp 272 385
imp 390 89
imp 389 391
imp 392 89
imp 393 280
all 394
imp 273 395
all 396
imp 171 118
all 398
all 399
imp 385 89
all 401
imp 402 89
imp 403 89
all 379
imp 404 405
all 406
imp 256 89
all 408
imp 409 89
imp 234 410
imp 230 411
all 412
all 413
imp 393 89
all 415
imp 416 89
all 417
imp 393 234
all 419
all 420
imp 393 217
all 422
imp 423 281
imp 281 423
hyp
spec 208 1 426
spec 207 5 427
= 8 122
imp 429 89
all 430
imp 431 89
imp 260 432
= 70 17
imp 434 89
all 435
imp 436 89
= 122 51
imp 438 236
imp 438 89
v n5
= 59 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 217 446
imp 230 447
all 448
imp 449 89
imp 246 450
imp 451 89
imp 452 89
imp 230 453
imp 454 89
imp 440 455
imp 456 89
imp 439 457
imp 458 89
imp 459 202
all 460
imp 242 461
imp 230 462
spec 265 5 426
spec 463 5 464
mp 290 465 426
spec 92 5 426
mp 437 466 467
spec 433 1 468
mp 393 469 426
mp 202 428 470
= 1 17
imp 273 472
imp 242 473
all 474
imp 475 89
imp 290 476
imp 477 89
imp 260 280
spec 396 5 426
= 226 51
imp 481 89
all 482
imp 483 89
spec 179 51 426
subst 230 5 51 426 426
mp 484 485 486
intro 487
mp 272 480 488
spec 479 1 489
mp 393 490 426
subst 280 1 5 426 491
mp 478 426 492
intro 493
mp 296 471 494
intro 495
gen 496
intro 497
mp 425 426 498
spec 417 1 426
imp 478 89
spec 294 1 426
spec 293 5 502
imp 260 242
spec 420 5 426
spec 504 1 505
mp 393 506 426
mp 234 503 507
mp 390 426 426
intro 509
intro 510
mp 392 426 511
intro 512
dne 513
mp 272 514 488
mp 230 426 426
intro 516
intro 517
mp 384 515 518
intro 519
dne 520
mp 230 508 521
= 7 122
imp 523 89
all 524
imp 525 89
imp 260 526
spec 527 1 426
mp 393 528 426
mp 217 522 529
mp 501 426 530
intro 531
gen 532
mp 416 500 533
intro 534
dne 535
intro 536
mp 424 499 537
intro 538
intro 539
gen 540
intro 541
mp 272 514 426
mp 382 426 426
intro 544
intro 545
mp 384 543 546
intro 547
dne 548
mp 234 426 426
intro 550
intro 551
mp 381 549 552
intro 553
dne 554
mp 234 426 555
intro 556
mp 389 426 426
intro 558
intro 559
mp 392 426 560
intro 561
dne 562
mp 271 563 426
refl 1
law 565
subst 274 1 51 564 566
spec 97 5 426
subst 242 51 1 567 568
mp 234 426 569
intro 570
mp 272 557 571
intro 572
dne 573
intro 574
gen 575
gen 576
mp 421 542 577
intro 578
spec 413 1 426
spec 412 1 580
= 51 1
imp 582 89
imp 583 230
imp 325 584
spec 208 51 426
spec 585 1 586
= 0 1
imp 588 89
imp 589 325
imp 107 590
spec 208 0 426
spec 591 1 592
spec 107 1 426
mp 107 593 594
refl 0
law 596
subst 189 0 1 426 597
mp 189 426 598
intro 599
mp 589 595 600
mp 325 587 601
refl 51
law 603
subst 236 51 1 426 604
mp 236 426 605
intro 606
mp 583 602 607
mp 230 581 608
spec 92 1 426
mp 92 609 610
imp 260 89
all 612
imp 613 89
spec 612 1 426
mp 271 426 426
intro 616
dne 617
intro 618
mp 389 426 619
intro 426
mp 390 620 621
intro 622
mp 393 615 623
intro 624
mp 614 426 625
intro 626
gen 627
mp 402 611 628
intro 629
dne 630
mp 417 426 631
intro 632
* 225 1
= 634 5
imp 635 89
all 636
imp 637 89
= 226 225
imp 639 89
all 640
imp 641 89
spec 412 225 580
spec 102 225 426
mp 642 643 644
subst 274 1 0 426 566
* 225 0
= 647 0
= 634 0
imp 649 89
spec 650 0 426
= 647 1
+ 51 51
* 653 0
mul0 653
law 655
* 1 0
= 647 657
= 1 653
= 653 1
+ 51 0
s 661
= 662 191
add0 51
law 664
refl 662
law 666
subst 663 661 51 665 667
addS 51 0
law 669
subst 660 662 225 668 670
refl 653
law 672
subst 659 653 225 671 673
refl 647
law 675
subst 658 225 653 674 676
subst 652 654 0 656 677
mp 648 651 678
intro 679
subst 638 0 1 646 680
mp 638 645 681
mp 402 682 628
intro 683
dne 684
mp 417 426 685
intro 686
mp 190 633 687
intro 688
dne 689
mp 417 426 690
intro 691
= 51 51
imp 236 693
= 7 51
imp 695 89
all 696
imp 697 89
imp 698 349
imp 230 699
all 700
imp 701 89
imp 97 702
imp 703 89
imp 704 89
imp 484 705
imp 706 89
imp 273 707
imp 708 89
imp 694 709
imp 710 89
spec 415 51 426
intro 604
mp 694 426 713
mp 236 426 426
intro 715
dne 716
intro 717
mp 708 714 718
intro 719
mp 711 712 720
intro 721
mp 417 426 722
intro 723
mp 273 692 724
intro 725
dne 726
gen 727
mp 418 579 728
intro 729
= 7 6
imp 731 89
all 732
imp 733 89
= 7 166
imp 735 89
all 736
imp 737 89
imp 738 376
imp 230 739
imp 410 89
spec 406 5 426
mp 741 742 426
spec 250 191 743
spec 740 1 744
mp 230 745 426
spec 102 191 426
mp 734 746 747
mp 234 748 426
intro 749
dne 750
intro 751
intro 752
gen 753
gen 754
mp 414 730 755
intro 756
all 740
imp 379 758
all 759
= 7 0
imp 761 89
all 762
imp 763 89
imp 764 349
imp 230 765
all 766
ind 379
spec 179 1 426
= 167 0
imp 770 89
all 771
imp 772 89
imp 107 184
imp 773 774
s 122
+ 776 1
= 777 17
imp 778 89
all 779
imp 780 89
= 777 5
imp 782 89
all 783
imp 784 89
imp 118 785
imp 781 786
all 787
spec 135 191 426
spec 788 0 789
spec 775 1 790
mp 764 791 426
mp 107 792 594
mp 178 769 793
intro 794
intro 795
intro 796
gen 797
mp 767 768 798
imp 455 89
all 800
imp 801 89
= 70 122
imp 803 89
all 804
imp 805 89
imp 526 247
imp 230 807
all 808
imp 809 89
imp 806 810
imp 811 89
imp 812 89
imp 290 813
imp 814 89
spec 800 5 426
spec 212 1 426
spec 211 5 817
spec 399 1 426
spec 398 5 819
mp 738 820 426
mp 202 818 821
spec 223 1 426
spec 222 5 823
mp 337 824 426
mp 118 822 825
subst 230 1 5 826 426
mp 290 426 827
subst 246 1 5 826 426
mp 806 426 829
mp 809 830 426
intro 831
mp 812 828 832
intro 833
mp 815 816 834
intro 835
mp 802 426 836
mp 89 426 837
intro 838
spec 808 1 426
mp 230 840 426
mp 217 841 426
mp 242 842 426
mp 89 426 843
intro 844
mp 337 839 845
intro 846
dne 847
intro 848
intro 849
intro 850
gen 851
intro 852
gen 853
mp 760 799 854
intro 855
gen 856
mp 407 757 857
intro 858
+ 17 51
+ 860 1
+ 5 51
= 861 862
imp 863 89
all 864
imp 865 89
+ 137 5
+ 867 1
= 868 18
imp 869 89
all 870
imp 871 89
= 138 17
imp 873 89
all 874
imp 875 89
imp 872 876
all 877
spec 164 5 426
spec 878 1 879
spec 162 51 880
= 167 862
imp 882 89
all 883
imp 884 89
= 861 166
imp 886 89
all 887
imp 888 89
+ 122 51
+ 890 1
= 891 776
imp 892 89
all 893
imp 894 89
= 891 5
imp 896 89
all 897
imp 898 89
imp 785 899
imp 895 900
+ 1 51
+ 137 51
+ 903 1
= 904 17
imp 905 89
all 906
imp 907 89
= 904 5
imp 909 89
all 910
imp 911 89
imp 118 912
imp 908 913
all 914
spec 135 862 426
spec 915 6 916
spec 901 902 917
= 862 6
= 860 1
imp 920 899
spec 120 862 426
spec 921 6 922
+ 51 5
= 1 166
= 166 1
= 25 42
spec 15 5 426
spec 927 51 928
= 1 860
+ 5 0
s 931
+ 17 0
s 933
= 934 191
add0 5
law 936
refl 932
law 938
subst 935 931 5 937 939
addS 5 0
law 941
subst 920 932 6 940 942
refl 862
law 944
subst 930 862 6 943 945
subst 926 862 924 929 946
refl 6
law 948
subst 925 6 924 947 949
subst 920 924 6 950 929
mp 919 923 951
mp 889 918 952
= 7 862
imp 954 89
all 955
imp 956 89
= 777 166
imp 958 89
all 959
imp 960 89
imp 184 785
imp 961 962
s 137
+ 964 1
= 965 17
imp 966 89
all 967
imp 968 89
= 965 5
imp 970 89
all 971
imp 972 89
imp 118 973
imp 969 974
all 975
spec 135 6 426
spec 976 191 977
spec 963 902 978
mp 171 979 426
= 191 902
= 6 1
imp 982 184
spec 120 191 426
spec 983 902 984
= 1 862
spec 15 1 426
spec 14 51 987
refl 902
law 989
subst 986 902 321 988 990
= 862 1
+ 1 0
s 993
= 932 191
add0 1
law 996
refl 994
law 998
subst 995 993 1 997 999
addS 1 0
law 1001
subst 992 994 191 1000 1002
subst 986 902 191 1003 990
subst 982 902 321 988 1004
subst 982 321 902 991 1005
mp 981 985 1006
mp 957 980 1007
mp 885 953 1008
mp 866 881 1009
intro 1010
gen 1011
gen 1012
mp 400 859 1013
intro 1014
imp 256 280
spec 387 5 426
spec 1016 1 1017
mp 385 1018 543
intro 1019
gen 1020
intro 1021
gen 1022
mp 397 1015 1023
intro 1024
spec 360 1 426
mp 357 426 426
intro 1027
intro 1028
mp 359 1026 1029
intro 1030
dne 1031
mp 812 426 426
intro 1033
intro 1034
mp 814 426 1035
intro 1036
dne 1037
mp 809 426 426
intro 1039
intro 1040
mp 811 1038 1041
intro 1042
dne 1043
spec 808 1 1044
mp 230 1045 426
mp 217 1046 426
imp 370 270
imp 806 1048
spec 374 1 426
spec 373 5 1050
spec 1049 17 1051
mp 234 1052 426
mp 806 1053 426
mp 242 1047 1054
intro 1055
intro 1056
intro 1057
gen 1058
mp 352 516 1059
intro 1060
mp 355 1032 1061
intro 1062
mp 379 426 426
intro 1064
intro 1065
mp 381 426 1066
intro 1067
dne 1068
mp 379 1063 1069
intro 1070
mp 381 426 552
intro 1072
dne 1073
mp 234 1071 1074
intro 1075
mp 384 426 546
intro 1077
dne 1078
mp 382 1076 1079
intro 1080
mp 384 426 518
intro 1082
dne 1083
mp 230 1081 1084
intro 1085
mp 385 1086 426
intro 1087
gen 1088
gen 1089
mp 388 1025 1090
intro 1091
* 137 1
= 1093 17
imp 1094 89
all 1095
imp 1096 89
* 441 1
= 1098 122
imp 1099 89
all 1100
imp 1101 89
* 137 59
= 1103 17
spec 1100 59 426
* 441 69
= 1106 1
* 137 5
* 1108 1
* 441 17
* 1110 5
= 1111 1
= 1111 64
refl 1109
law 1114
subst 1113 1108 122 426 1115
subst 1112 362 17 426 1116
= 1 1111
* 1110 1
* 441 70
= 1119 1120
v n6
* 1122 5
* 1123 1
* 1122 59
= 1124 1125
all 1126
spec 86 137 426
spec 1127 5 1128
spec 1121 1 1129
subst 1118 1109 1103 1130 1115
subst 1107 1109 17 1117 1131
mp 1104 1105 1132
intro 1133
mp 1102 426 1134
intro 1135
gen 1136
mp 365 426 1137
intro 1138
dne 1139
mp 1097 426 1140
intro 1141
gen 1142
mp 365 426 1143
intro 1144
dne 1145
intro 1146
intro 1147
gen 1148
gen 1149
gen 1150
mp 375 1092 1151
intro 1152
mp 279 426 518
intro 1154
dne 1155
mp 230 426 1156
mp 234 503 426
mp 230 1158 426
mp 217 1159 426
mp 478 1160 426
intro 1161
intro 1162
intro 1163
gen 1164
mp 352 1157 1165
intro 1166
intro 1167
mp 356 426 1168
spec 347 1 426
mp 230 1170 426
mp 281 1171 426
imp 526 376
imp 230 1173
spec 1174 1 426
mp 230 1175 426
mp 217 1176 426
mp 234 1177 426
intro 1178
mp 217 426 426
intro 1180
intro 1181
mp 338 426 1182
intro 1183
dne 1184
mp 217 1179 1185
intro 1186
mp 338 426 518
intro 1188
dne 1189
mp 230 1187 1190
intro 1191
mp 339 426 426
intro 1193
intro 1194
mp 341 426 1195
intro 1196
dne 1197
mp 339 1192 1198
intro 1199
mp 341 426 552
intro 1201
dne 1202
mp 234 1200 1203
intro 1204
mp 342 1205 426
mp 89 426 1206
intro 1207
gen 1208
mp 344 1172 1209
intro 1210
dne 1211
intro 1212
dne 1213
intro 1214
mp 352 426 426
intro 1216
intro 1217
mp 354 426 1218
intro 1219
dne 1220
mp 352 1215 1221
intro 1222
mp 354 426 518
intro 1224
dne 1225
mp 230 1223 1226
intro 1227
mp 355 1228 426
intro 1229
mp 357 1169 1230
intro 1231
gen 1232
mp 361 1153 1233
intro 1234
spec 307 1 426
mp 230 1236 426
mp 281 1237 426
imp 526 89
imp 230 1239
imp 1240 89
imp 1241 89
imp 242 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
spec 1245 1 426
spec 319 1 426
spec 318 5 1249
mp 234 1250 426
= 0 5
= 321 17
imp 1253 89
all 1254
imp 1255 89
imp 325 589
spec 187 0 426
spec 1257 5 1258
= 321 225
imp 1260 89
all 1261
imp 1262 89
imp 230 325
imp 1263 1264
imp 118 325
imp 1256 1266
all 1267
spec 135 51 426
spec 1268 225 1269
spec 1265 5 1270
spec 112 51 426
mp 1263 1271 1272
mp 290 1273 426
mp 1256 1259 1274
refl 5
law 1276
subst 472 5 0 426 1277
mp 1252 1275 1278
intro 1279
mp 316 1251 1280
mp 189 1281 598
intro 1282
mp 589 595 1283
mp 325 587 1284
mp 583 1285 607
mp 230 426 1286
spec 335 1 426
spec 334 5 1288
mp 234 1289 426
mp 316 1290 1280
mp 202 428 1291
mp 296 1292 426
mp 217 1287 1293
intro 1294
mp 339 550 1295
intro 1296
mp 342 1248 1297
intro 1298
intro 1299
mp 296 426 426
intro 1301
intro 1302
mp 298 426 1303
intro 1304
dne 1305
mp 296 1300 1306
intro 1307
mp 273 426 426
intro 1309
intro 1310
mp 298 426 1311
intro 1312
dne 1313
mp 273 1308 1314
intro 1315
mp 299 426 426
intro 1317
intro 1318
mp 301 426 1319
intro 1320
dne 1321
mp 299 1316 1322
intro 1323
mp 301 426 552
intro 1325
dne 1326
mp 234 1324 1327
intro 1328
mp 302 1329 426
mp 1247 426 1330
intro 1331
gen 1332
mp 304 1238 1333
intro 1334
dne 1335
intro 1336
intro 1337
gen 1338
mp 348 1235 1339
intro 1340
+ 145 1
= 1342 17
imp 1343 89
all 1344
imp 1345 89
= 123 145
imp 1347 89
all 1348
imp 1349 89
= 138 143
imp 1351 89
all 1352
imp 1353 89
= 144 5
imp 1355 89
all 1356
imp 1357 89
= 138 5
imp 1359 89
all 1360
imp 1361 89
imp 1358 1362
imp 1354 1363
+ 441 1
= 1365 17
imp 1366 89
all 1367
imp 1368 89
= 1365 5
imp 1370 89
all 1371
imp 1372 89
imp 118 1373
imp 1369 1374
all 1375
spec 135 17 426
spec 1376 70 1377
spec 1364 5 1378
= 138 1108
imp 1380 89
all 1381
imp 1382 89
imp 325 1383
spec 331 17 426
spec 1384 1 1385
mp 325 1386 601
mp 1350 1379 1387
= 145 1
imp 1389 1358
spec 120 70 426
spec 1390 5 1391
mp 267 1392 426
mp 1346 1388 1393
intro 1394
= 17 1
* 17 0
mul0 17
law 1398
= 145 362
refl 70
law 1401
subst 1400 1 0 426 1402
subst 1389 1397 0 1399 1403
= 1 145
subst 1405 70 5 426 1402
subst 1396 70 0 1404 1406
mp 315 426 1407
intro 1408
mp 190 1395 1409
mp 127 426 1410
intro 1411
gen 1412
mp 269 426 1413
intro 1414
dne 1415
intro 1416
intro 1417
gen 1418
gen 1419
mp 336 1341 1420
intro 1421
* 17 51
+ 1423 1
= 1424 69
imp 1425 89
all 1426
imp 1427 89
= 25 1423
imp 1429 89
all 1430
imp 1431 89
* 122 51
= 123 1433
imp 1434 89
all 1435
imp 1436 89
+ 1433 1
= 1438 5
imp 1439 89
all 1440
imp 1441 89
imp 1442 131
imp 1437 1443
imp 118 1362
imp 876 1445
all 1446
* 5 51
spec 135 5 426
spec 1447 1448 1449
spec 1444 59 1450
= 5 1448
imp 1396 131
spec 120 5 426
spec 1453 1448 1454
= 1 1423
spec 53 5 426
refl 1448
law 1458
subst 1456 1448 5 1457 1459
mp 1452 1455 1460
mp 1432 1451 1461
= 25 17
imp 1463 89
all 1464
imp 1465 89
= 123 122
imp 1467 89
all 1468
imp 1469 89
= 1438 145
imp 1471 89
all 1472
imp 1473 89
imp 325 1474
imp 1470 1475
= 138 137
imp 1477 89
all 1478
imp 1479 89
= 144 1108
imp 1481 89
all 1482
imp 1483 89
imp 118 1484
imp 1480 1485
all 1486
= 1365 122
imp 1488 89
all 1489
imp 1490 89
+ 1110 1
= 1492 145
imp 1493 89
all 1494
imp 1495 89
imp 118 1496
imp 1491 1497
all 1498
all 1499
spec 154 5 426
spec 1500 5 1501
spec 1487 51 1502
spec 1476 1 1503
spec 102 5 426
mp 1466 1504 1505
mp 325 1506 426
mp 1428 1462 1507
intro 1508
gen 1509
gen 1510
mp 332 1422 1511
intro 1512
spec 313 1 426
subst 234 5 0 426 426
mp 312 1514 1515
mp 189 426 1516
intro 1517
intro 1518
intro 1519
gen 1520
gen 1521
mp 320 1513 1522
intro 1523
spec 49 1 426
* 0 5
= 1 1526
refl 48
law 1528
subst 1527 48 5 426 1529
subst 1396 48 0 1525 1530
mp 315 426 1531
intro 1532
gen 1533
mp 311 426 1534
intro 1535
dne 1536
intro 1537
gen 1538
mp 314 1524 1539
intro 1540
imp 472 89
imp 1542 89
imp 273 1543
imp 1544 89
imp 1545 89
imp 242 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
spec 1549 1 426
mp 296 1309 426
intro 1553
mp 299 550 1554
intro 1555
mp 302 1552 1556
intro 1557
mp 1551 426 1558
intro 1559
dne 1560
intro 1561
intro 1562
gen 1563
mp 277 516 1564
intro 1565
mp 280 426 1566
intro 1567
dne 1568
intro 1569
intro 1570
gen 1571
mp 308 1541 1572
intro 1573
imp 1396 89
imp 1575 281
imp 238 1576
imp 370 1577
spec 285 5 426
spec 1578 1 1579
mp 270 1580 426
= 51 5
imp 230 583
spec 187 51 426
spec 1583 5 1584
mp 290 1585 426
subst 472 5 51 426 1277
mp 1582 1586 1587
intro 1588
mp 272 1581 1589
imp 785 1575
spec 187 5 426
spec 1591 1 1592
mp 184 1593 426
mp 185 1590 1594
intro 1595
intro 1596
intro 1597
gen 1598
gen 1599
mp 295 1574 1600
intro 1601
mp 277 426 426
intro 1603
intro 1604
mp 279 426 1605
intro 1606
dne 1607
spec 276 5 1608
mp 270 1609 426
mp 272 1610 426
mp 114 426 1611
intro 1612
intro 1613
intro 1614
intro 1615
gen 1616
gen 1617
mp 286 1602 1618
intro 1619
imp 785 89
imp 1621 432
spec 223 5 426
spec 1622 1 1623
mp 253 426 426
intro 1625
intro 1626
mp 255 426 1627
intro 1628
dne 1629
mp 250 426 426
intro 1631
intro 1632
mp 252 1630 1633
intro 1634
dne 1635
spec 249 5 1636
mp 290 1637 426
mp 184 1638 426
mp 806 1639 426
intro 1640
mp 257 426 426
intro 1642
intro 1643
mp 259 426 1644
intro 1645
dne 1646
mp 238 1647 426
mp 256 1641 1648
intro 1649
mp 221 1624 1650
mp 202 426 1651
intro 1652
mp 237 426 426
intro 1654
intro 1655
mp 259 426 1656
intro 1657
dne 1658
mp 235 1659 426
subst 274 1 51 1660 566
subst 432 51 1 1661 1274
mp 202 426 1662
intro 1663
mp 238 1653 1664
intro 1665
dne 1666
intro 1667
gen 1668
intro 1669
intro 1670
gen 1671
gen 1672
mp 266 1620 1673
intro 1674
imp 202 89
spec 219 1 426
spec 218 5 1677
mp 1676 1678 426
mp 184 426 1679
intro 1680
dne 1681
intro 1682
gen 1683
gen 1684
mp 224 1675 1685
intro 1686
imp 131 89
imp 1688 432
spec 204 5 426
spec 1689 1 1690
mp 198 1691 426
mp 202 428 1692
spec 1453 1 1454
subst 274 1 5 426 566
mp 114 1694 1695
mp 118 426 1696
intro 1697
mp 296 1693 1698
intro 1699
gen 1700
gen 1701
mp 220 1687 1702
intro 1703
= 167 17
imp 1705 89
all 1706
imp 1707 89
spec 179 5 426
spec 976 1 977
spec 787 5 1710
imp 1575 785
imp 131 1712
spec 208 5 426
spec 1713 1 1714
mp 118 1715 426
mp 185 1716 426
mp 184 1711 1717
mp 202 1718 426
mp 1708 1709 1719
intro 1720
dne 1721
intro 1722
intro 1723
gen 1724
gen 1725
mp 213 1704 1726
intro 1727
spec 196 1 426
mp 190 1729 426
= 965 122
imp 1731 89
all 1732
imp 1733 89
spec 1732 1 426
+ 964 5
= 1736 1
= 1 122
+ 137 17
= 1 1739
refl 156
law 1741
subst 1740 156 17 426 1742
refl 17
law 1744
subst 1738 17 156 1743 1745
= 1736 138
subst 472 5 191 426 1277
+ 1 122
+ 51 1749
+ 122 191
+ 137 6
= 1 1752
= 1752 1
+ 122 321
+ 137 924
= 1756 1
+ 51 123
+ 51 867
= 1759 321
+ 1 137
= 138 1761
spec 15 122 426
spec 1762 1 1763
refl 1758
law 1765
subst 1760 123 1749 1764 1766
+ 137 321
+ 51 138
= 1768 1769
+ 441 8
+ 5 1365
= 1771 1772
all 1773
spec 34 122 426
spec 1774 51 1775
spec 1770 1 1776
subst 1757 1758 1750 1767 1777
= 1752 138
refl 1751
law 1780
subst 1779 191 321 1005 1781
subst 1754 1755 1750 1778 1782
subst 1753 1751 1750 1783 1781
+ 51 122
+ 1785 1
+ 51 137
+ 1787 5
= 1788 1
+ 1787 1
= 1790 1769
+ 924 1
+ 51 8
= 1792 1793
all 1794
spec 23 51 426
spec 1795 122 1796
spec 1791 1 1797
subst 1789 1758 1750 1767 1798
= 1736 13
= 964 1
spec 1762 51 1763
= 1 903
= 903 1
+ 122 0
s 1805
+ 137 0
s 1807
= 1808 191
add0 122
law 1810
refl 1806
law 1812
subst 1809 1805 122 1811 1813
addS 122 0
law 1815
subst 1804 1806 776 1814 1816
refl 890
law 1818
subst 1803 890 776 1817 1819
subst 1801 890 1785 1802 1820
refl 777
law 1822
subst 1800 776 1785 1821 1823
subst 1737 1786 1750 1799 1824
subst 1737 1750 1751 1784 1825
subst 1747 191 5 1748 1826
subst 1737 156 17 1746 1827
mp 778 1735 1828
intro 1829
mp 1734 426 1830
intro 1831
gen 1832
mp 194 1730 1833
intro 1834
dne 1835
mp 781 426 1836
intro 1837
= 122 1
= 122 123
= 1 1805
add0 17
law 1842
refl 933
law 1844
subst 1841 933 17 1843 1845
subst 1840 0 1 646 1846
subst 1839 25 5 426 1847
mp 37 426 1848
intro 1849
dne 1850
mp 781 426 1851
intro 1852
mp 190 1838 1853
intro 1854
dne 1855
mp 781 426 1856
intro 1857
gen 1858
mp 117 426 1859
intro 1860
dne 1861
intro 1862
intro 1863
gen 1864
gen 1865
mp 209 1728 1866
intro 1867
= 8 166
imp 1869 89
all 1870
imp 1871 89
imp 221 1872
all 1873
imp 204 1874
all 1875
imp 107 89
= 8 0
imp 1878 89
all 1879
imp 1880 89
imp 1877 1881
all 1882
ind 204
mp 107 426 594
intro 1885
dne 1886
intro 1887
gen 1888
mp 1883 1884 1889
= 25 776
imp 1891 89
all 1892
imp 1893 89
= 8 964
imp 1895 89
all 1896
imp 1897 89
spec 173 1 426
spec 172 17 1899
imp 1362 89
= 8 137
imp 1902 89
all 1903
imp 1904 89
imp 1901 1905
spec 1906 1 426
= 965 6
imp 1908 89
all 1909
imp 1910 89
imp 1362 1911
spec 173 17 426
spec 1912 1 1913
mp 131 1914 426
subst 973 191 5 1748 1915
mp 781 426 1916
intro 1917
mp 1688 1907 1918
mp 432 1900 1919
subst 1898 191 5 1748 1920
mp 1894 426 1921
intro 1922
gen 1923
mp 194 1730 1924
intro 1925
dne 1926
mp 1872 426 1927
intro 1928
= 8 776
imp 1930 89
all 1931
imp 1932 89
spec 107 6 426
subst 1933 0 1 646 1934
mp 1872 426 1935
intro 1936
mp 190 1929 1937
intro 1938
dne 1939
intro 1940
gen 1941
intro 1942
gen 1943
mp 1876 1890 1944
mp 205 1868 1945
intro 1946
= 191 0
imp 1948 89
= 6 191
imp 1950 89
all 1951
imp 1952 89
imp 1949 1953
imp 196 1954
all 1955
= 0 0
imp 1957 89
= 0 191
imp 1959 89
all 1960
imp 1961 89
imp 1958 1962
ind 196
mp 1957 426 597
intro 1965
dne 1966
intro 1967
mp 1963 1964 1968
= 191 191
spec 1951 1 426
refl 191
law 1972
mp 1970 1971 1973
intro 1974
intro 1975
intro 1976
gen 1977
mp 1956 1969 1978
mp 197 1947 1979
intro 1980
mp 184 1711 426
spec 120 1 426
spec 119 5 1983
subst 472 5 1 426 1277
mp 274 1984 1985
mp 202 1982 1986
mp 1708 1709 1987
intro 1988
intro 1989
gen 1990
gen 1991
mp 188 1981 1992
intro 1993
nz 1
law 1995
+ 5 191
= 1997 931
+ 1 6
= 1999 993
= 6 0
imp 2000 2001
+ 1 166
= 2003 13
= 166 5
imp 2004 2005
all 2006
spec 46 191 426
spec 2007 0 2008
spec 2002 5 2009
+ 17 6
= 2011 1
+ 166 5
= 2013 1
= 1 933
refl 931
law 2016
subst 2015 931 5 937 2017
subst 2014 5 931 2018 426
+ 51 13
= 1 2013
+ 51 17
+ 2022 5
= 2023 1
+ 51 18
= 2025 321
spec 927 1 928
refl 1793
law 2028
subst 2026 8 13 2027 2029
+ 2022 1
+ 51 25
= 2031 2032
spec 1795 5 1796
spec 2033 1 2034
subst 2024 1793 2020 2030 2035
= 2013 13
refl 7
law 2038
subst 2037 6 924 947 2039
subst 2014 1792 2020 2036 2040
subst 2021 7 2020 2041 2039
+ 5 321
+ 17 924
= 2044 1
+ 17 321
= 2046 2032
+ 122 8
+ 5 123
= 2048 2049
all 2050
spec 34 5 426
spec 2051 51 2052
spec 2047 1 2053
subst 2045 1793 2020 2030 2054
= 2011 25
refl 1997
law 2057
subst 2056 191 321 1005 2058
subst 2012 2043 2020 2055 2059
subst 2012 2020 7 2042 2060
subst 2012 7 931 2019 2061
mp 1998 2010 2062
mp 1948 1996 2063
mp 89 426 2064
intro 2065
gen 2066
mp 177 426 2067
intro 2068
dne 2069
intro 2070
gen 2071
mp 180 1994 2072
intro 2073
spec 959 1 426
+ 776 5
= 2076 191
= 1 156
refl 25
law 2079
subst 2078 25 5 426 2080
subst 472 5 25 2081 1277
= 2076 1
+ 51 42
s 25
s 156
= 1 2086
= 2086 1
+ 42 51
+ 5 122
+ 2090 51
= 2091 1
+ 1 2022
= 2043 1793
spec 34 1 426
spec 33 51 2095
spec 2094 17 2096
+ 1 860
+ 5 890
= 2099 8
= 123 1749
spec 15 17 426
spec 2101 51 2102
refl 2098
law 2104
subst 2100 860 2022 2103 2105
+ 2090 1
= 2107 2049
spec 23 1 426
spec 22 17 2109
spec 2108 51 2110
subst 2092 2098 2093 2106 2111
subst 2092 2093 2084 2097 2112
s 42
= 1 2091
+ 42 0
s 2116
+ 2090 0
s 2118
= 2119 191
add0 42
law 2121
refl 2117
law 2123
subst 2120 2116 42 2122 2124
addS 42 0
law 2126
subst 2092 2117 2114 2125 2127
refl 2089
law 2129
subst 2115 2089 2114 2128 2130
= 2086 191
spec 2101 1 2102
refl 2085
law 2134
subst 2132 25 42 2133 2135
subst 2088 2114 2089 2131 2136
subst 2088 2089 2084 2113 2137
subst 2087 2085 2084 2138 2135
+ 1785 5
= 2140 1
+ 51 156
= 2142 321
refl 2032
law 2144
subst 2143 25 42 2133 2145
= 1786 1758
spec 1795 17 1796
spec 2147 1 2148
subst 2141 2032 2084 2146 2149
= 2076 13
= 776 1
= 1 890
= 890 1
= 1806 191
refl 934
law 2156
subst 2155 933 17 1843 2157
addS 17 0
law 2159
subst 2154 934 166 2158 2160
refl 860
law 2162
subst 2153 860 166 2161 2163
subst 2152 860 2022 2103 2164
refl 167
law 2166
subst 2151 166 2022 2165 2167
subst 2083 2031 2084 2150 2168
subst 2083 2084 2085 2139 2169
subst 2077 25 5 2082 2170
mp 168 2075 2171
intro 2172
mp 961 426 2173
intro 2174
gen 2175
mp 117 426 2176
intro 2177
dne 2178
intro 2179
gen 2180
gen 2181
mp 174 2074 2182
intro 2183
spec 140 1 426
+ 123 5
= 2186 18
= 868 123
= 867 122
imp 2188 2189
+ 441 17
+ 2191 1
= 2192 8
= 2191 5
imp 2193 2194
all 2195
spec 40 123 426
spec 2196 17 2197
spec 2190 5 2198
+ 867 17
= 2200 1
+ 1 2090
+ 1739 5
= 1 2203
= 2203 1
+ 17 137
+ 2206 5
= 2207 1
+ 5 1749
spec 2051 1 2052
spec 32 122 2210
+ 17 867
= 2212 25
refl 2049
law 2214
subst 2213 123 1749 1764 2215
+ 2206 1
+ 17 138
= 2217 2218
= 157 2048
all 2220
spec 23 5 426
spec 2221 122 2222
spec 2219 1 2223
subst 2208 2049 2209 2216 2224
subst 2208 2209 2202 2211 2225
= 2203 13
spec 1762 5 1763
refl 157
law 2229
subst 2227 156 2090 2228 2230
subst 2205 2107 2202 2226 2231
subst 2204 157 2202 2232 2230
+ 1749 5
+ 5 137
+ 2235 17
= 2236 1
+ 1 156
+ 5 1739
= 2239 8
refl 2238
law 2241
subst 2240 156 2090 2228 2242
+ 2235 1
+ 5 138
= 2244 2245
spec 22 122 2109
spec 2246 5 2247
subst 2237 2238 2202 2243 2248
= 2200 42
refl 2186
law 2251
subst 2250 123 1749 1764 2252
subst 2201 2234 2202 2249 2253
subst 2201 2202 157 2233 2254
subst 2201 157 18 426 2255
mp 2187 2199 2256
mp 124 2185 2257
intro 2258
mp 142 426 2259
intro 2260
gen 2261
mp 160 426 2262
intro 2263
dne 2264
intro 2265
gen 2266
gen 2267
gen 2268
mp 165 2184 2269
intro 2270
* 441 122
+ 2272 1
= 2273 143
imp 2274 89
all 2275
imp 2276 89
* 1122 137
+ 2278 1
= 2279 2272
imp 2280 89
all 2281
imp 2282 89
* 5 122
+ 2284 1093
+ 2272 2285
= 2286 143
spec 2281 2285 426
* 17 137
+ 2289 64
+ 2278 2290
* 1 122
= 2291 2292
+ 441 5
= 1 441
+ 1122 17
= 1 2296
refl 2294
law 2298
subst 2297 2294 137 426 2299
refl 137
law 2301
subst 2295 137 2294 2300 2302
* 2296 5
+ 2289 2304
+ 2278 2305
* 2296 1
= 2306 2307
= 1 867
refl 123
law 2310
subst 2309 123 17 426 2311
subst 1738 17 123 2312 1745
= 2306 1
* 1 441
* 122 441
+ 2284 2316
+ 2315 2317
+ 64 2318
* 2294 123
* 2296 867
= 1 2321
= 2321 1
+ 5 441
* 2324 1749
+ 17 1122
* 2326 2235
= 2327 1
+ 64 2284
+ 2315 2316
+ 2329 2330
* 5 17
+ 2332 2289
* 5 1122
* 137 1122
+ 2334 2335
+ 2333 2336
= 2337 1
+ 2284 2330
+ 64 2339
+ 2289 2336
+ 2332 2341
+ 2332 1
= 2342 2343
+ 2334 1
+ 2289 2345
+ 2289 1
+ 2334 2347
= 2346 2348
+ 2316 8
+ 2316 1
+ 5 2351
= 2350 2352
all 2353
spec 34 2284 426
spec 2354 2315 2355
spec 2349 2316 2356
refl 2340
law 2358
subst 2344 2339 2318 2357 2359
+ 2333 1
+ 2332 2347
= 2361 2362
* 17 122
+ 2364 5
+ 2365 1
+ 2364 8
= 2366 2367
all 2368
spec 23 64 426
spec 2369 2284 2370
spec 2363 2330 2371
subst 2338 2340 2319 2360 2372
* 5 1749
* 441 1749
+ 2374 2375
* 17 2235
* 1122 2235
+ 2377 2378
= 2379 1
+ 2329 2375
+ 2333 2378
= 2382 2361
= 2378 1
+ 1098 2272
+ 1123 2278
= 2386 1
+ 2315 2272
+ 2334 2278
= 2389 2345
* 1122 1
* 1 1122
= 2391 2392
spec 66 441 426
spec 2393 122 2394
refl 2388
law 2396
subst 2390 2272 2316 2395 2397
+ 1 2278
= 2386 2399
spec 2393 1 2394
refl 2385
law 2402
subst 2400 1098 2315 2401 2403
subst 2387 2388 2330 2398 2404
* 1122 8
+ 1123 2391
= 2406 2407
v n7
* 2409 8
* 2409 5
* 2409 1
+ 2411 2412
= 2410 2413
all 2414
spec 74 441 426
spec 2415 1 2416
spec 2408 122 2417
subst 2384 2385 2330 2405 2418
refl 2381
law 2420
subst 2383 2375 2330 2419 2421
+ 1 2378
= 2379 2423
= 2377 1
+ 59 2284
+ 69 2289
+ 1 2289
= 2427 2428
* 1 17
= 70 2430
spec 66 5 426
spec 2431 1 2432
refl 2426
law 2434
subst 2429 59 64 2433 2435
* 122 8
+ 145 362
= 2437 2438
all 2439
spec 74 5 426
spec 2440 1 2441
spec 72 122 2442
subst 2425 2426 2329 2436 2443
refl 2376
law 2445
subst 2424 2374 2329 2444 2446
subst 2380 2381 2331 2422 2447
* 2326 1
+ 70 2391
= 2449 2450
* 156 1
+ 362 59
= 2452 2453
all 2454
spec 80 5 426
spec 2455 441 2456
spec 2451 1749 2457
subst 2328 2376 2331 2448 2458
subst 2328 2331 2319 2373 2459
* 2324 123
* 2326 867
= 2462 2449
refl 2461
law 2464
subst 2463 123 1749 1764 2465
* 1 867
= 2321 2467
+ 1122 1
+ 1 1122
= 2469 2470
spec 15 441 426
spec 2471 5 2472
refl 2320
law 2474
subst 2468 2294 2324 2473 2475
subst 2323 2461 2325 2466 2476
subst 2323 2325 2319 2460 2477
subst 2322 2320 2319 2478 2475
+ 2315 2284
+ 64 2480
+ 2316 2481
+ 2334 2289
+ 2332 2483
+ 2335 2484
= 2485 1
+ 2316 2480
+ 64 2487
+ 2335 2483
+ 2332 2489
= 2490 2343
= 2489 1
+ 2316 2284
+ 2315 2493
+ 2335 2289
+ 2334 2495
= 2496 2345
+ 2335 1
+ 1 2335
= 2498 2499
spec 15 2316 426
spec 2500 2284 2501
refl 2494
law 2503
subst 2497 2493 2317 2502 2504
+ 2335 2345
+ 2334 2498
= 2506 2507
* 441 2409
+ 2509 8
+ 2509 1
+ 5 2511
= 2510 2512
all 2513
spec 34 2316 426
spec 2514 2315 2515
spec 2508 2284 2516
subst 2492 2494 2318 2505 2517
refl 2488
law 2519
subst 2491 2487 2318 2518 2520
+ 2335 2343
+ 2332 2498
= 2522 2523
spec 2514 64 2515
spec 2524 2480 2525
subst 2486 2488 2319 2521 2526
* 2294 1
+ 2284 2528
+ 2316 2529
+ 2335 2305
= 2531 2498
= 2305 1
+ 64 2315
+ 2284 2534
+ 2332 2334
+ 2289 2536
= 2537 1
+ 2284 2315
+ 64 2539
+ 2289 2334
+ 2332 2541
= 2542 2343
= 2347 2428
spec 15 2284 426
spec 2544 2315 2545
refl 2540
law 2547
subst 2543 2539 2480 2546 2548
+ 2289 2343
= 2550 2362
spec 2354 64 2355
spec 2551 2315 2552
subst 2538 2540 2481 2549 2553
= 2305 2347
= 2304 1
* 2324 1
* 2326 5
= 2558 1
+ 59 1098
+ 69 1123
= 2561 1
+ 64 1098
+ 2332 1123
= 2564 2343
refl 2563
law 2566
subst 2565 1098 2315 2401 2567
+ 1 1123
= 2561 2569
refl 2560
law 2571
subst 2570 59 64 2433 2572
subst 2562 2563 2534 2568 2573
spec 2451 1 2457
subst 2559 2560 2534 2574 2575
= 2304 64
refl 2528
law 2578
subst 2577 2294 2324 2473 2579
subst 2556 2557 2534 2576 2580
refl 2529
law 2582
subst 2555 2528 2534 2581 2583
subst 2533 2535 2481 2554 2584
refl 2530
law 2586
subst 2532 2529 2481 2585 2587
+ 1 2305
= 2306 2589
+ 2272 2529
refl 2591
law 2592
subst 2590 2272 2316 2395 2593
subst 2314 2530 2482 2588 2594
subst 2314 2482 2319 2527 2595
subst 2314 2319 2320 2479 2596
subst 2308 123 17 2313 2597
subst 2293 2294 137 2303 2598
mp 2287 2288 2599
intro 2600
mp 2283 426 2601
intro 2602
gen 2603
mp 126 426 2604
intro 2605
dne 2606
mp 2277 426 2607
intro 2608
gen 2609
mp 141 426 2610
intro 2611
dne 2612
intro 2613
intro 2614
gen 2615
gen 2616
gen 2617
gen 2618
mp 155 2271 2619
intro 2620
+ 137 8
= 2622 17
spec 1489 8 426
+ 441 18
= 2625 1
= 2625 13
= 1 137
= 1 2191
refl 867
law 2630
subst 2629 867 122 426 2631
refl 122
law 2633
subst 2628 122 867 2632 2634
+ 1 2235
+ 2191 5
= 1 2637
= 2637 1
+ 17 441
+ 2640 5
= 2641 1
+ 5 1761
spec 32 137 2210
+ 17 2294
= 2645 25
+ 1 441
= 1365 2647
spec 15 137 426
spec 2648 1 2649
refl 2245
law 2651
subst 2646 138 1761 2650 2652
+ 2640 1
+ 17 1365
= 2654 2655
spec 2221 137 2222
spec 2656 1 2657
subst 2642 2245 2643 2653 2658
subst 2642 2643 2636 2644 2659
= 2637 13
spec 2648 5 2649
refl 868
law 2663
subst 2661 867 2235 2662 2664
subst 2639 2244 2636 2660 2665
subst 2638 868 2636 2666 2664
+ 137 13
+ 5 17
+ 441 2669
= 2670 1
+ 1 867
+ 5 2191
= 2673 8
refl 2672
law 2675
subst 2674 867 2235 2662 2676
+ 1122 8
+ 5 2469
= 2678 2679
all 2680
spec 34 137 426
spec 2681 1 2682
spec 1773 5 2683
subst 2671 2672 2636 2677 2684
= 2625 1365
refl 2622
law 2687
subst 2686 8 13 2027 2688
subst 2626 2668 2636 2685 2689
subst 2626 2636 868 2667 2690
subst 2627 867 122 2635 2691
subst 2626 123 17 2313 2692
mp 2623 2624 2693
intro 2694
mp 1491 426 2695
intro 2696
gen 2697
mp 126 426 2698
intro 2699
dne 2700
mp 876 426 2701
intro 2702
gen 2703
mp 126 426 2704
intro 2705
dne 2706
intro 2707
intro 2708
gen 2709
gen 2710
gen 2711
mp 136 2621 2712
intro 2713
= 931 1
spec 116 0 426
= 933 1
subst 2717 5 1 426 937
mp 2715 2716 2718
intro 2719
intro 2720
gen 2721
gen 2722
mp 121 2714 2723
intro 2724
= 902 191
spec 110 51 426
= 1 6
subst 2728 191 321 1005 1973
subst 992 321 191 2729 988
mp 2726 2727 2730
intro 2731
gen 2732
mp 113 2725 2733
intro 2734
spec 105 1 426
spec 3 1 426
mp 3 2736 2737
intro 2738
gen 2739
mp 108 2735 2740
intro 2741
= 993 1
spec 100 0 426
mp 2743 2744 997
intro 2745
gen 2746
mp 103 2742 2747
intro 2748
spec 95 1 426
spec 56 1 426
mp 56 2750 2751
intro 2752
gen 2753
mp 98 2749 2754
intro 2755
spec 90 51 426
spec 53 1 426
mp 53 2757 2758
intro 2759
gen 2760
mp 93 2756 2761
intro 2762
* 69 191
* 5 191
* 17 2765
= 2764 2766
imp 84 2767
all 2768
* 59 0
* 5 657
= 2770 2771
ind 84
* 69 0
= 2774 1
* 5 0
= 1397 70
= 1 2776
mul0 1
law 2779
refl 657
law 2781
subst 2778 657 0 2780 2782
refl 2776
law 2784
subst 2777 0 657 2783 2785
= 1 1397
mul0 5
law 2788
subst 2787 2776 0 2789 2785
subst 588 2776 2771 2786 2790
mul0 59
law 2792
subst 2775 0 2771 2791 2793
mp 2772 2773 2794
* 122 17
* 2796 6
= 2797 1
+ 82 69
* 2796 5
+ 2800 2796
= 2801 1
+ 83 69
* 122 69
+ 2804 2796
= 2805 1
+ 59 5
* 17 2807
+ 69 17
* 122 2809
= 2810 362
* 17 6
= 1 2812
mulS 5 1
law 2814
refl 2765
law 2816
subst 2813 2765 2807 2815 2817
refl 2808
law 2819
subst 2811 2807 2765 2818 2820
= 1 2810
+ 69 1
* 122 2823
+ 2804 362
= 2824 2825
* 137 8
+ 1108 1093
= 2827 2828
all 2829
spec 74 17 426
spec 2830 59 2831
spec 2826 5 2832
subst 2822 2808 2803 2833 2820
subst 2806 2808 2766 2821 2834
+ 1 2796
= 2801 2836
refl 2799
law 2838
subst 2837 82 83 426 2839
subst 2802 2803 2766 2835 2840
mulS 69 1
law 2842
subst 2798 2799 2766 2841 2843
intro 2844
gen 2845
mp 2769 2795 2846
gen 2847
gen 2848
mp 87 2763 2849
intro 2850
+ 122 17
* 2852 5
= 2853 1
* 1 18
* 5 2852
= 2856 1
+ 2430 64
+ 2284 2332
= 2859 1
+ 70 64
+ 145 2332
= 2862 1342
spec 66 1 426
spec 65 5 2864
refl 2861
law 2866
subst 2863 64 59 2865 2867
+ 1 2332
= 2859 2869
spec 65 17 2864
refl 2858
law 2872
subst 2870 2430 70 2871 2873
subst 2860 2861 77 2868 2874
* 5 123
+ 2284 59
= 2876 2877
spec 74 1 426
spec 73 17 2879
spec 2878 5 2880
subst 2857 2858 77 2875 2881
* 2852 1
* 1 2852
= 2883 2884
spec 66 18 426
spec 2885 1 2886
subst 2854 2855 77 2882 2887
gen 2888
gen 2889
gen 2890
mp 81 2851 2891
intro 2892
* 17 1997
* 17 191
+ 69 2895
= 2894 2896
imp 72 2897
all 2898
* 5 993
+ 59 2776
= 2900 2901
ind 72
* 17 931
= 2904 1
= 69 1
+ 59 0
+ 69 0
= 2908 2823
refl 2907
law 2910
subst 2909 0 2776 2790 2911
= 1 2908
add0 59
law 2914
subst 2913 2907 59 2915 2911
subst 2906 2907 2901 2912 2916
= 2904 70
refl 2900
law 2919
subst 2918 993 1 997 2920
subst 2905 59 2901 2917 2921
mp 2902 2903 2922
* 122 2011
= 2924 1
* 17 9
s 18
* 122 2927
= 2928 1
+ 68 17
* 122 18
+ 2931 122
= 2932 1
+ 71 17
+ 2796 145
+ 2935 122
= 2936 1
+ 70 17
+ 69 2938
+ 145 122
+ 2796 2940
+ 2796 1
= 2941 2942
* 122 6
= 1 2944
mulS 17 1
law 2946
refl 2895
law 2948
subst 2945 2895 2938 2947 2949
refl 2939
law 2951
subst 2943 2938 2895 2950 2952
+ 2935 1
+ 2796 1342
= 2954 2955
* 137 122
+ 2957 5
+ 2958 1
+ 2957 8
= 2959 2960
all 2961
spec 23 69 426
spec 2962 70 2963
spec 2956 17 2964
subst 2937 2939 2896 2953 2965
= 2932 1749
refl 2930
law 2968
subst 2967 68 71 426 2969
subst 2933 2934 2896 2966 2970
mulS 17 8
law 2972
subst 2929 2930 2896 2971 2973
= 2924 362
addS 5 1
law 2976
refl 2894
law 2978
subst 2975 1997 9 2977 2979
subst 2925 2926 2896 2974 2980
intro 2981
gen 2982
mp 2899 2923 2983
gen 2984
gen 2985
mp 75 2893 2986
intro 2987
* 191 5
= 2765 2989
imp 65 2990
all 2991
= 657 48
ind 65
= 2776 1
subst 1527 48 0 1525 1529
subst 2995 0 48 2996 2780
mp 2993 2994 2997
= 2812 1
= 2809 1
+ 64 5
* 6 17
= 1 3002
spec 62 1 426
spec 61 5 3004
refl 2989
law 3006
subst 3003 2989 3001 3005 3007
= 2809 42
refl 2807
law 3010
subst 3009 59 64 426 3011
subst 3000 3001 2989 3008 3012
subst 2999 2807 2989 3013 2815
intro 3014
gen 3015
mp 2992 2998 3016
gen 3017
mp 67 2988 3018
intro 3019
* 6 191
+ 2765 191
= 3021 3022
imp 61 3023
all 3024
* 191 0
+ 657 0
= 3026 3027
ind 61
* 6 0
= 3030 1
+ 2776 0
= 1 3032
add0 657
law 3034
refl 3027
law 3036
subst 3033 3027 657 3035 3037
subst 588 657 3027 3038 2783
mul0 191
law 3040
subst 3031 0 3027 3039 3041
mp 3028 3029 3042
* 166 6
= 3044 1
+ 58 6
* 166 5
+ 3047 166
= 3048 1
+ 60 6
+ 69 5
+ 3051 166
= 3052 1
+ 60 5
s 3054
+ 3051 17
s 3056
= 3057 1
+ 2807 1
s 3059
+ 2809 5
s 3061
= 3062 1
+ 2807 191
+ 2809 6
= 3065 1999
refl 3064
law 3067
subst 3066 2807 2765 2818 3068
= 1 3065
addS 2807 1
law 3071
subst 3070 3064 3060 3072 3068
subst 3063 3064 3022 3069 3073
= 3057 191
+ 3051 1
+ 2823 5
= 3076 3077
+ 2796 5
+ 3079 1
+ 2942 5
= 3080 3081
all 3082
spec 29 59 426
spec 3083 1 3084
spec 3078 5 3085
refl 3055
law 3087
subst 3075 3054 3059 3086 3088
subst 3058 3060 3022 3074 3089
addS 60 5
law 3091
subst 3053 3055 3022 3090 3092
= 3048 2003
refl 3046
law 3095
subst 3094 58 60 426 3096
subst 3049 3050 3022 3093 3097
mulS 6 1
law 3099
subst 3045 3046 3022 3098 3100
intro 3101
gen 3102
mp 3025 3043 3103
gen 3104
mp 63 3020 3105
intro 3106
* 51 191
= 3108 191
imp 56 3109
all 3110
* 51 0
= 3112 0
ind 56
mul0 51
law 3115
mp 3113 3114 3116
* 51 6
= 3118 1
+ 55 51
* 51 5
+ 3121 51
= 3122 1
+ 55 0
s 3124
+ 3121 0
s 3126
= 3127 1
s 55
s 3121
= 3130 191
refl 3129
law 3132
subst 3131 55 1 426 3133
= 3127 191
add0 55
law 3136
refl 3125
law 3138
subst 3135 3124 55 3137 3139
subst 3128 3129 191 3134 3140
addS 55 0
law 3142
subst 3123 3125 191 3141 3143
mulS 51 1
law 3145
subst 3119 3120 191 3144 3146
intro 3147
gen 3148
mp 3111 3117 3149
mp 57 3107 3150
intro 3151
= 1448 1
+ 657 1
+ 2776 5
= 3155 1
= 3155 13
refl 3154
law 3158
subst 3157 657 0 2780 3159
subst 3156 2 1 2737 3160
mulS 1 0
law 3162
subst 3153 3154 1 3161 3163
gen 3164
mp 54 3152 3165
intro 3166
* 0 191
= 3168 0
imp 49 3169
all 3170
* 0 0
= 3172 0
ind 49
mul0 0
law 3175
mp 3173 3174 3176
* 0 6
= 3178 1
+ 48 0
+ 1526 0
= 3181 1
add0 48
law 3183
subst 3182 48 0 426 3184
mulS 0 1
law 3186
subst 3179 3180 0 3185 3187
intro 3188
gen 3189
mp 3171 3177 3190
mp 50 3167 3191
intro 3192
= 123 25
= 122 17
imp 3194 3195
= 138 8
= 137 5
imp 3197 3198
all 3199
spec 40 17 426
spec 3200 5 3201
spec 3196 1 3202
= 156 1
= 2090 1
spec 14 5 987
subst 3205 13 8 3206 426
subst 3204 42 8 3207 2133
mp 36 3203 3208
intro 3209
gen 3210
gen 3211
gen 3212
mp 47 3193 3213
intro 3214
+ 17 191
= 3216 1997
imp 3217 37
imp 38 3218
all 3219
= 931 993
imp 3221 114
ind 38
subst 2717 993 1 997 426
subst 1396 931 1 3224 2018
intro 3225
mp 3222 3223 3226
= 2085 9
inj 25 8
law 3229
+ 122 6
= 3231 1
subst 3232 1997 9 2977 426
= 1 3231
addS 17 1
law 3235
refl 3216
law 3237
subst 3234 3216 2085 3236 3238
subst 2088 3216 9 3233 3239
mp 3228 3230 3240
mp 36 426 3241
intro 3242
intro 3243
gen 3244
mp 3220 3227 3245
gen 3246
gen 3247
mp 41 3215 3248
intro 3249
+ 122 18
= 3251 1
+ 2852 5
= 3253 1
+ 2669 1
+ 17 122
+ 3256 1
+ 17 123
= 3257 3258
spec 2221 17 2222
spec 3259 1 3260
= 3253 13
spec 2101 5 2102
refl 19
law 3264
subst 3262 18 2669 3263 3265
subst 3254 3255 31 3261 3266
= 1 3253
+ 2852 1
+ 122 25
= 3269 3270
= 868 2622
all 3272
spec 23 17 426
spec 3273 5 3274
spec 3271 1 3275
subst 3268 19 20 3276 3265
subst 3252 19 31 3267 3277
gen 3278
gen 3279
gen 3280
mp 35 3250 3281
intro 3282
+ 17 13
+ 156 17
= 1 3285
spec 3273 1 3274
spec 2220 5 3287
refl 26
law 3289
subst 3286 26 3284 3288 3290
= 3251 123
refl 20
law 3293
subst 3292 8 13 2027 3294
subst 3252 3284 26 3291 3295
subst 3254 20 26 3296 3276
gen 3297
gen 3298
gen 3299
mp 30 3283 3300
intro 3301
+ 18 191
+ 17 1997
= 3303 3304
imp 21 3305
all 3306
+ 8 0
+ 5 993
= 3308 3309
ind 21
+ 18 0
= 3312 1
= 18 25
= 1 931
refl 993
law 3316
subst 3315 993 1 997 3317
refl 8
law 3319
subst 3314 1 993 3318 3320
add0 8
law 3322
subst 3313 8 3309 3321 3323
mp 3310 3311 3324
+ 2852 6
= 3326 1
s 19
s 3253
= 3329 1
s 20
s 3251
= 3332 1
+ 17 9
+ 122 2927
= 3335 123
= 1 2011
subst 3337 1997 9 2977 2058
refl 3334
law 3339
subst 3336 9 1997 3338 3340
= 1 3335
addS 17 8
law 3343
subst 3342 3334 3331 3344 3340
subst 3333 3334 3304 3341 3345
= 3329 191
refl 3328
law 3348
subst 3347 19 20 426 3349
subst 3330 3331 3304 3346 3350
addS 18 1
law 3352
subst 3327 3328 3304 3351 3353
intro 3354
gen 3355
mp 3307 3325 3356
gen 3357
gen 3358
mp 24 3302 3359
intro 3360
+ 191 5
= 1997 3362
imp 14 3363
all 3364
= 993 2
ind 14
+ 0 5
= 1 3368
refl 2
law 3370
subst 3369 2 1 2737 3371
subst 2715 1 2 3372 997
mp 3366 3367 3373
= 2927 1
s 13
+ 6 17
= 1 3377
spec 11 1 426
spec 10 5 3379
refl 3362
law 3381
subst 3378 3362 3376 3380 3382
= 2927 191
refl 9
law 3385
subst 3384 8 13 426 3386
subst 3375 3376 3362 3383 3387
subst 2012 9 3362 3388 2977
intro 3389
gen 3390
mp 3365 3374 3391
gen 3392
mp 16 3361 3393
intro 3394
+ 6 191
s 1997
= 3396 3397
imp 10 3398
all 3399
+ 191 0
= 3401 994
ind 10
+ 6 0
= 3404 1
subst 1950 1 993 3318 1973
add0 191
law 3407
subst 3405 191 994 3406 3408
mp 3402 3403 3409
+ 166 6
= 3411 1
s 7
s 2013
= 3414 1
s 9
s 2927
= 3417 191
refl 3416
law 3419
subst 3418 9 1997 3338 3420
= 3414 191
refl 3413
law 3423
subst 3422 7 9 426 3424
subst 3415 3416 3397 3421 3425
addS 6 1
law 3427
subst 3412 3413 3397 3426 3428
intro 3429
gen 3430
mp 3400 3410 3431
gen 3432
mp 12 3395 3433
intro 3434
+ 0 191
= 3436 191
imp 3 3437
all 3438
+ 0 0
= 3440 0
ind 3
add0 0
law 3443
mp 3441 3442 3444
+ 0 6
= 3446 1
s 2
s 3368
= 3449 191
refl 3448
law 3451
subst 3450 2 1 426 3452
addS 0 1
law 3454
subst 3447 3448 191 3453 3455
intro 3456
gen 3457
mp 3439 3445 3458
mp 4 3435 3459"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 18
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 18 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → False) → (∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → (((∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False))) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → ((((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → False) → (∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) → ((∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))))) → False))) :=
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
