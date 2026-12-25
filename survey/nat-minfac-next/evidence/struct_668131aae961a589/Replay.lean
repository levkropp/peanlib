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
= 5 1
imp 26 17
imp 26 7
s 5
+ 29 3
= 30 12
imp 31 7
all 32
imp 33 7
v n3
= 11 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 34 40
imp 10 41
all 42
imp 43 7
imp 16 44
imp 45 7
imp 46 7
imp 10 47
imp 48 7
imp 28 49
imp 50 7
imp 27 51
imp 52 7
imp 53 19
all 54
imp 55 7
imp 10 56
imp 57 7
imp 25 58
imp 58 25
imp 60 7
imp 59 61
imp 62 7
all 63"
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
imp 271 236
imp 242 89
imp 217 297
imp 230 298
all 299
imp 300 89
imp 234 301
imp 302 89
imp 303 89
imp 230 304
imp 305 89
imp 272 306
imp 307 89
imp 296 308
imp 309 89
imp 310 234
all 311
all 312
imp 310 274
all 314
imp 280 315
all 316
imp 171 118
all 318
all 319
imp 306 89
all 321
imp 322 89
imp 323 89
all 300
imp 324 325
all 326
imp 256 89
all 328
imp 329 89
imp 234 330
imp 230 331
all 332
all 333
imp 310 89
all 335
imp 336 89
all 337
imp 274 89
imp 339 89
imp 273 340
imp 341 89
imp 342 89
imp 234 343
imp 344 89
imp 345 89
all 346
imp 347 89
imp 281 348
imp 230 349
all 350
= 48 5
imp 352 89
all 353
imp 354 89
imp 355 189
all 356
= 5 0
imp 358 89
imp 190 359
imp 270 360
all 361
all 362
+ 51 1
= 364 5
imp 365 89
all 366
imp 367 89
= 25 69
imp 369 89
all 370
imp 371 89
imp 368 372
all 373
all 374
imp 190 118
imp 270 376
all 377
all 378
imp 217 89
imp 230 380
imp 381 89
imp 382 89
imp 234 383
imp 384 89
imp 385 89
all 386
imp 387 89
imp 281 388
imp 230 389
all 390
imp 234 89
imp 217 392
imp 230 393
all 394
imp 395 89
imp 230 396
imp 397 89
imp 280 398
imp 398 280
imp 400 89
imp 399 401
imp 402 89
all 403
* 122 1
= 405 17
imp 406 89
all 407
imp 408 89
= 405 5
imp 410 89
all 411
imp 412 89
imp 270 413
imp 409 414
all 415
all 416
all 417
imp 306 280
all 419
all 420
imp 310 280
all 422
imp 273 423
all 424
imp 315 89
imp 230 426
imp 427 89
imp 428 280
imp 280 428
hyp
mp 230 431 431
intro 432
intro 433
mp 279 431 434
intro 435
dne 436
mp 230 431 437
spec 316 1 431
mp 280 439 431
mp 315 438 440
intro 441
intro 442
mp 430 431 443
spec 337 1 431
= 1 17
imp 273 446
imp 242 447
all 448
imp 449 89
imp 290 450
imp 451 89
imp 260 446
spec 453 1 431
mp 310 454 431
imp 260 280
spec 424 5 431
= 226 51
imp 458 89
all 459
imp 460 89
spec 179 51 431
subst 230 5 51 431 431
mp 461 462 463
intro 464
mp 272 457 465
spec 456 1 466
mp 310 467 431
subst 280 1 5 455 468
mp 452 431 469
intro 470
gen 471
mp 336 445 472
intro 473
dne 474
intro 475
mp 315 431 431
intro 477
intro 478
mp 427 431 479
intro 480
dne 481
mp 315 476 482
intro 483
mp 427 431 434
intro 485
dne 486
mp 230 484 487
intro 488
mp 428 489 431
intro 490
mp 429 444 491
intro 492
gen 493
intro 494
imp 256 280
spec 420 5 431
spec 496 1 497
mp 307 431 431
intro 499
intro 500
mp 309 431 501
intro 502
dne 503
mp 272 504 431
mp 306 498 505
intro 506
gen 507
intro 508
gen 509
mp 425 495 510
intro 511
spec 403 1 431
mp 400 431 431
intro 514
intro 515
mp 402 513 516
intro 517
dne 518
= 7 122
imp 520 89
all 521
imp 522 89
imp 523 247
imp 230 524
= 70 122
imp 526 89
all 527
imp 528 89
all 525
imp 530 89
imp 529 531
imp 532 89
imp 533 89
imp 290 534
mp 533 431 431
intro 536
intro 537
mp 535 431 538
intro 539
dne 540
mp 530 431 431
intro 542
intro 543
mp 532 541 544
intro 545
dne 546
spec 525 1 547
mp 230 548 431
mp 217 549 431
imp 413 270
imp 529 551
spec 417 1 431
spec 416 5 553
spec 552 17 554
mp 234 555 431
mp 529 556 431
mp 242 550 557
intro 558
intro 559
intro 560
gen 561
mp 395 432 562
intro 563
mp 398 519 564
intro 565
mp 300 431 431
intro 567
intro 568
mp 302 431 569
intro 570
dne 571
mp 300 566 572
intro 573
mp 234 431 431
intro 575
intro 576
mp 302 431 577
intro 578
dne 579
mp 234 574 580
intro 581
mp 303 431 431
intro 583
intro 584
mp 305 431 585
intro 586
dne 587
mp 303 582 588
intro 589
mp 305 431 434
intro 591
dne 592
mp 230 590 593
intro 594
mp 306 595 431
intro 596
gen 597
gen 598
mp 421 512 599
intro 600
* 137 1
= 602 17
imp 603 89
all 604
imp 605 89
v n5
* 607 1
= 608 122
imp 609 89
all 610
imp 611 89
* 137 59
= 613 17
spec 610 59 431
* 607 69
= 616 1
* 137 5
* 618 1
* 607 17
* 620 5
= 621 1
= 621 64
refl 619
law 624
subst 623 618 122 431 625
subst 622 405 17 431 626
= 1 621
* 620 1
* 607 70
= 629 630
v n6
* 632 5
* 633 1
* 632 59
= 634 635
all 636
spec 86 137 431
spec 637 5 638
spec 631 1 639
subst 628 619 613 640 625
subst 617 619 17 627 641
mp 614 615 642
intro 643
mp 612 431 644
intro 645
gen 646
mp 408 431 647
intro 648
dne 649
mp 606 431 650
intro 651
gen 652
mp 408 431 653
intro 654
dne 655
intro 656
intro 657
gen 658
gen 659
gen 660
mp 418 601 661
intro 662
spec 294 1 431
spec 293 5 664
mp 234 665 431
mp 230 666 431
mp 217 667 431
mp 452 668 431
intro 669
intro 670
intro 671
gen 672
mp 395 438 673
intro 674
intro 675
mp 399 431 676
spec 390 1 431
mp 230 678 431
mp 281 679 431
imp 523 297
imp 230 681
spec 682 1 431
mp 230 683 431
mp 217 684 431
mp 234 685 431
intro 686
mp 217 431 431
intro 688
intro 689
mp 381 431 690
intro 691
dne 692
mp 217 687 693
intro 694
mp 381 431 434
intro 696
dne 697
mp 230 695 698
intro 699
mp 382 431 431
intro 701
intro 702
mp 384 431 703
intro 704
dne 705
mp 382 700 706
intro 707
mp 384 431 577
intro 709
dne 710
mp 234 708 711
intro 712
mp 385 713 431
mp 89 431 714
intro 715
gen 716
mp 387 680 717
intro 718
dne 719
intro 720
dne 721
intro 722
mp 395 431 431
intro 724
intro 725
mp 397 431 726
intro 727
dne 728
mp 395 723 729
intro 730
mp 397 431 434
intro 732
dne 733
mp 230 731 734
intro 735
mp 398 736 431
intro 737
mp 400 677 738
intro 739
gen 740
mp 404 663 741
intro 742
spec 350 1 431
mp 230 744 431
mp 281 745 431
imp 523 89
imp 230 747
imp 748 89
imp 749 89
imp 242 750
imp 751 89
imp 752 89
all 753
imp 754 89
spec 753 1 431
= 51 1
imp 757 89
imp 758 230
imp 368 759
spec 208 51 431
spec 760 1 761
= 0 1
imp 763 89
imp 764 368
imp 107 765
spec 208 0 431
spec 766 1 767
spec 107 1 431
mp 107 768 769
spec 362 1 431
spec 361 5 771
mp 234 772 431
= 0 5
= 364 17
imp 775 89
all 776
imp 777 89
imp 368 764
spec 187 0 431
spec 779 5 780
= 364 225
imp 782 89
all 783
imp 784 89
imp 230 368
imp 785 786
imp 118 368
imp 778 788
all 789
spec 135 51 431
spec 790 225 791
spec 787 5 792
spec 112 51 431
mp 785 793 794
mp 290 795 431
mp 778 781 796
refl 5
law 798
subst 446 5 0 431 799
mp 774 797 800
intro 801
mp 359 773 802
refl 0
law 804
subst 189 0 1 431 805
mp 189 803 806
intro 807
mp 764 770 808
mp 368 762 809
refl 51
law 811
subst 236 51 1 431 812
mp 236 431 813
intro 814
mp 758 810 815
mp 230 431 816
spec 208 1 431
spec 207 5 818
spec 378 1 431
spec 377 5 820
mp 234 821 431
mp 359 822 802
mp 202 819 823
mp 339 824 431
mp 217 817 825
intro 826
mp 382 575 827
intro 828
mp 385 756 829
intro 830
intro 831
mp 339 431 431
intro 833
intro 834
mp 341 431 835
intro 836
dne 837
mp 339 832 838
intro 839
mp 273 431 431
intro 841
intro 842
mp 341 431 843
intro 844
dne 845
mp 273 840 846
intro 847
mp 342 431 431
intro 849
intro 850
mp 344 431 851
intro 852
dne 853
mp 342 848 854
intro 855
mp 344 431 577
intro 857
dne 858
mp 234 856 859
intro 860
mp 345 861 431
mp 755 431 862
intro 863
gen 864
mp 347 746 865
intro 866
dne 867
intro 868
intro 869
gen 870
mp 391 743 871
intro 872
+ 145 1
= 874 17
imp 875 89
all 876
imp 877 89
= 123 145
imp 879 89
all 880
imp 881 89
= 138 143
imp 883 89
all 884
imp 885 89
= 144 5
imp 887 89
all 888
imp 889 89
= 138 5
imp 891 89
all 892
imp 893 89
imp 890 894
imp 886 895
+ 607 1
= 897 17
imp 898 89
all 899
imp 900 89
= 897 5
imp 902 89
all 903
imp 904 89
imp 118 905
imp 901 906
all 907
spec 135 17 431
spec 908 70 909
spec 896 5 910
= 138 618
imp 912 89
all 913
imp 914 89
imp 368 915
spec 374 17 431
spec 916 1 917
mp 189 431 806
intro 919
mp 764 770 920
mp 368 918 921
mp 882 911 922
= 145 1
imp 924 890
spec 120 70 431
spec 925 5 926
mp 267 927 431
mp 878 923 928
intro 929
= 17 1
* 17 0
mul0 17
law 933
= 145 405
refl 70
law 936
subst 935 1 0 431 937
subst 924 932 0 934 938
= 1 145
subst 940 70 5 431 937
subst 931 70 0 939 941
mp 358 431 942
intro 943
mp 190 930 944
mp 127 431 945
intro 946
gen 947
mp 269 431 948
intro 949
dne 950
intro 951
intro 952
gen 953
gen 954
mp 379 873 955
intro 956
* 17 51
+ 958 1
= 959 69
imp 960 89
all 961
imp 962 89
= 25 958
imp 964 89
all 965
imp 966 89
* 122 51
= 123 968
imp 969 89
all 970
imp 971 89
+ 968 1
= 973 5
imp 974 89
all 975
imp 976 89
imp 977 131
imp 972 978
= 138 17
imp 980 89
all 981
imp 982 89
imp 118 894
imp 983 984
all 985
* 5 51
spec 135 5 431
spec 986 987 988
spec 979 59 989
= 5 987
imp 931 131
spec 120 5 431
spec 992 987 993
= 1 958
spec 53 5 431
refl 987
law 997
subst 995 987 5 996 998
mp 991 994 999
mp 967 990 1000
= 25 17
imp 1002 89
all 1003
imp 1004 89
= 123 122
imp 1006 89
all 1007
imp 1008 89
= 973 145
imp 1010 89
all 1011
imp 1012 89
imp 368 1013
imp 1009 1014
= 138 137
imp 1016 89
all 1017
imp 1018 89
= 144 618
imp 1020 89
all 1021
imp 1022 89
imp 118 1023
imp 1019 1024
all 1025
= 897 122
imp 1027 89
all 1028
imp 1029 89
+ 620 1
= 1031 145
imp 1032 89
all 1033
imp 1034 89
imp 118 1035
imp 1030 1036
all 1037
all 1038
spec 154 5 431
spec 1039 5 1040
spec 1026 51 1041
spec 1015 1 1042
spec 102 5 431
mp 1005 1043 1044
mp 368 1045 431
mp 963 1001 1046
intro 1047
gen 1048
gen 1049
mp 375 957 1050
intro 1051
spec 356 1 431
subst 234 5 0 431 431
mp 355 1053 1054
mp 189 431 1055
intro 1056
intro 1057
intro 1058
gen 1059
gen 1060
mp 363 1052 1061
intro 1062
spec 49 1 431
* 0 5
= 1 1065
refl 48
law 1067
subst 1066 48 5 431 1068
subst 931 48 0 1064 1069
mp 358 431 1070
intro 1071
gen 1072
mp 354 431 1073
intro 1074
dne 1075
intro 1076
gen 1077
mp 357 1063 1078
intro 1079
imp 446 89
imp 1081 89
imp 273 1082
imp 1083 89
imp 1084 89
imp 242 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
spec 1088 1 431
mp 339 841 431
intro 1092
mp 342 575 1093
intro 1094
mp 345 1091 1095
intro 1096
mp 1090 431 1097
intro 1098
dne 1099
intro 1100
intro 1101
gen 1102
mp 277 432 1103
intro 1104
mp 280 431 1105
intro 1106
dne 1107
intro 1108
intro 1109
gen 1110
mp 351 1080 1111
intro 1112
spec 333 1 431
spec 332 1 1114
mp 368 762 921
mp 758 1116 815
mp 230 1115 1117
spec 92 1 431
mp 92 1118 1119
imp 260 89
all 1121
imp 1122 89
spec 1121 1 431
mp 271 431 431
intro 1125
dne 1126
intro 1127
mp 296 431 1128
intro 431
mp 307 1129 1130
intro 1131
mp 310 1124 1132
intro 1133
mp 1123 431 1134
intro 1135
gen 1136
mp 322 1120 1137
intro 1138
dne 1139
mp 337 431 1140
intro 1141
* 225 1
= 1143 5
imp 1144 89
all 1145
imp 1146 89
= 226 225
imp 1148 89
all 1149
imp 1150 89
spec 332 225 1114
spec 102 225 431
mp 1151 1152 1153
refl 1
law 1155
subst 274 1 0 431 1156
* 225 0
= 1158 0
= 1143 0
imp 1160 89
spec 1161 0 431
= 1158 1
+ 51 51
* 1164 0
mul0 1164
law 1166
* 1 0
= 1158 1168
= 1 1164
= 1164 1
+ 51 0
s 1172
= 1173 191
add0 51
law 1175
refl 1173
law 1177
subst 1174 1172 51 1176 1178
addS 51 0
law 1180
subst 1171 1173 225 1179 1181
refl 1164
law 1183
subst 1170 1164 225 1182 1184
refl 1158
law 1186
subst 1169 225 1164 1185 1187
subst 1163 1165 0 1167 1188
mp 1159 1162 1189
intro 1190
subst 1147 0 1 1157 1191
mp 1147 1154 1192
mp 322 1193 1137
intro 1194
dne 1195
mp 337 431 1196
intro 1197
mp 190 1142 1198
intro 1199
dne 1200
mp 337 431 1201
intro 1202
= 51 51
imp 236 1204
= 7 51
imp 1206 89
all 1207
imp 1208 89
imp 1209 392
imp 230 1210
all 1211
imp 1212 89
imp 97 1213
imp 1214 89
imp 1215 89
imp 461 1216
imp 1217 89
imp 273 1218
imp 1219 89
imp 1205 1220
imp 1221 89
spec 335 51 431
intro 812
mp 1205 431 1224
mp 236 431 431
intro 1226
dne 1227
intro 1228
mp 1219 1225 1229
intro 1230
mp 1222 1223 1231
intro 1232
mp 337 431 1233
intro 1234
mp 273 1203 1235
intro 1236
dne 1237
gen 1238
mp 338 1113 1239
intro 1240
= 7 6
imp 1242 89
all 1243
imp 1244 89
= 7 166
imp 1246 89
all 1247
imp 1248 89
imp 1249 297
imp 230 1250
imp 330 89
spec 326 5 431
mp 1252 1253 431
spec 250 191 1254
spec 1251 1 1255
mp 230 1256 431
spec 102 191 431
mp 1245 1257 1258
mp 234 1259 431
intro 1260
dne 1261
intro 1262
intro 1263
gen 1264
gen 1265
mp 334 1241 1266
intro 1267
all 1251
imp 300 1269
all 1270
= 7 0
imp 1272 89
all 1273
imp 1274 89
imp 1275 392
imp 230 1276
all 1277
ind 300
spec 179 1 431
= 167 0
imp 1281 89
all 1282
imp 1283 89
imp 107 184
imp 1284 1285
s 122
+ 1287 1
= 1288 17
imp 1289 89
all 1290
imp 1291 89
= 1288 5
imp 1293 89
all 1294
imp 1295 89
imp 118 1296
imp 1292 1297
all 1298
spec 135 191 431
spec 1299 0 1300
spec 1286 1 1301
mp 1275 1302 431
mp 107 1303 769
mp 178 1280 1304
intro 1305
intro 1306
intro 1307
gen 1308
mp 1278 1279 1309
= 59 607
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 217 1315
imp 230 1316
all 1317
imp 1318 89
imp 246 1319
imp 1320 89
imp 1321 89
imp 230 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 535 89
spec 1325 5 431
spec 212 1 431
spec 211 5 1330
spec 319 1 431
spec 318 5 1332
mp 1249 1333 431
mp 202 1331 1334
spec 223 1 431
spec 222 5 1336
mp 380 1337 431
mp 118 1335 1338
subst 230 1 5 1339 431
mp 290 431 1340
subst 246 1 5 1339 431
mp 529 431 1342
mp 530 1343 431
intro 1344
mp 533 1341 1345
intro 1346
mp 1328 1329 1347
intro 1348
mp 1327 431 1349
mp 89 431 1350
intro 1351
spec 525 1 431
mp 230 1353 431
mp 217 1354 431
mp 242 1355 431
mp 89 431 1356
intro 1357
mp 380 1352 1358
intro 1359
dne 1360
intro 1361
intro 1362
intro 1363
gen 1364
intro 1365
gen 1366
mp 1271 1310 1367
intro 1368
gen 1369
mp 327 1268 1370
intro 1371
+ 17 51
+ 1373 1
+ 5 51
= 1374 1375
imp 1376 89
all 1377
imp 1378 89
+ 137 5
+ 1380 1
= 1381 18
imp 1382 89
all 1383
imp 1384 89
imp 1385 983
all 1386
spec 164 5 431
spec 1387 1 1388
spec 162 51 1389
= 167 1375
imp 1391 89
all 1392
imp 1393 89
= 1374 166
imp 1395 89
all 1396
imp 1397 89
+ 122 51
+ 1399 1
= 1400 1287
imp 1401 89
all 1402
imp 1403 89
= 1400 5
imp 1405 89
all 1406
imp 1407 89
imp 1296 1408
imp 1404 1409
+ 1 51
+ 137 51
+ 1412 1
= 1413 17
imp 1414 89
all 1415
imp 1416 89
= 1413 5
imp 1418 89
all 1419
imp 1420 89
imp 118 1421
imp 1417 1422
all 1423
spec 135 1375 431
spec 1424 6 1425
spec 1410 1411 1426
= 1375 6
= 1373 1
imp 1429 1408
spec 120 1375 431
spec 1430 6 1431
+ 51 5
= 1 166
= 166 1
= 25 42
spec 15 5 431
spec 1436 51 1437
= 1 1373
+ 5 0
s 1440
+ 17 0
s 1442
= 1443 191
add0 5
law 1445
refl 1441
law 1447
subst 1444 1440 5 1446 1448
addS 5 0
law 1450
subst 1429 1441 6 1449 1451
refl 1375
law 1453
subst 1439 1375 6 1452 1454
subst 1435 1375 1433 1438 1455
refl 6
law 1457
subst 1434 6 1433 1456 1458
subst 1429 1433 6 1459 1438
mp 1428 1432 1460
mp 1398 1427 1461
= 7 1375
imp 1463 89
all 1464
imp 1465 89
= 1288 166
imp 1467 89
all 1468
imp 1469 89
imp 184 1296
imp 1470 1471
s 137
+ 1473 1
= 1474 17
imp 1475 89
all 1476
imp 1477 89
= 1474 5
imp 1479 89
all 1480
imp 1481 89
imp 118 1482
imp 1478 1483
all 1484
spec 135 6 431
spec 1485 191 1486
spec 1472 1411 1487
mp 171 1488 431
= 191 1411
= 6 1
imp 1491 184
spec 120 191 431
spec 1492 1411 1493
= 1 1375
spec 15 1 431
spec 14 51 1496
refl 1411
law 1498
subst 1495 1411 364 1497 1499
= 1375 1
+ 1 0
s 1502
= 1441 191
add0 1
law 1505
refl 1503
law 1507
subst 1504 1502 1 1506 1508
addS 1 0
law 1510
subst 1501 1503 191 1509 1511
subst 1495 1411 191 1512 1499
subst 1491 1411 364 1497 1513
subst 1491 364 1411 1500 1514
mp 1490 1494 1515
mp 1466 1489 1516
mp 1394 1462 1517
mp 1379 1390 1518
intro 1519
gen 1520
gen 1521
mp 320 1372 1522
intro 1523
= 8 122
imp 1525 89
all 1526
imp 1527 89
imp 260 1528
= 70 17
imp 1530 89
all 1531
imp 1532 89
= 122 51
imp 1534 236
imp 1534 89
imp 1536 1324
imp 1537 89
imp 1535 1538
imp 1539 89
imp 1540 202
all 1541
imp 242 1542
imp 230 1543
spec 265 5 431
spec 1544 5 1545
mp 290 431 431
intro 1547
intro 1548
mp 451 431 1549
intro 1550
dne 1551
mp 290 1546 1552
spec 92 5 431
mp 1533 1553 1554
spec 1529 1 1555
mp 310 1556 431
mp 202 1331 1557
imp 260 242
spec 312 5 431
spec 1559 1 1560
mp 310 1561 431
mp 234 665 1562
subst 230 5 51 431 1552
mp 461 462 1564
intro 1565
mp 272 504 1566
mp 305 1567 434
intro 1568
dne 1569
mp 230 1563 1570
mp 217 1571 431
mp 452 1572 431
intro 1573
mp 380 1337 1574
mp 118 1558 1575
intro 1576
gen 1577
intro 1578
gen 1579
mp 317 1524 1580
intro 1581
mp 305 505 585
intro 1583
dne 1584
mp 302 1585 577
intro 1586
dne 1587
mp 234 431 1588
intro 1589
mp 296 431 431
intro 1591
intro 1592
mp 309 431 1593
intro 1594
dne 1595
mp 271 1596 431
subst 274 1 51 1597 1156
spec 97 5 431
subst 242 51 1 1598 1599
mp 234 431 1600
intro 1601
mp 272 1590 1602
intro 1603
dne 1604
intro 1605
gen 1606
gen 1607
mp 313 1582 1608
intro 1609
imp 931 89
imp 1611 281
imp 238 1612
imp 413 1613
spec 285 5 431
spec 1614 1 1615
mp 270 1616 431
= 51 5
imp 230 758
spec 187 51 431
spec 1619 5 1620
mp 290 1621 431
subst 446 5 51 431 799
mp 1618 1622 1623
intro 1624
mp 272 1617 1625
imp 1296 1611
spec 187 5 431
spec 1627 1 1628
mp 184 1629 431
mp 185 1626 1630
intro 1631
intro 1632
intro 1633
gen 1634
gen 1635
mp 295 1610 1636
intro 1637
mp 277 431 431
intro 1639
intro 1640
mp 279 431 1641
intro 1642
dne 1643
spec 276 5 1644
mp 270 1645 431
mp 272 1646 431
mp 114 431 1647
intro 1648
intro 1649
intro 1650
intro 1651
gen 1652
gen 1653
mp 286 1638 1654
intro 1655
imp 1296 89
imp 1657 1528
spec 223 5 431
spec 1658 1 1659
mp 253 431 431
intro 1661
intro 1662
mp 255 431 1663
intro 1664
dne 1665
mp 250 431 431
intro 1667
intro 1668
mp 252 1666 1669
intro 1670
dne 1671
spec 249 5 1672
mp 290 1673 431
mp 184 1674 431
mp 529 1675 431
intro 1676
mp 257 431 431
intro 1678
intro 1679
mp 259 431 1680
intro 1681
dne 1682
mp 238 1683 431
mp 256 1677 1684
intro 1685
mp 221 1660 1686
mp 202 431 1687
intro 1688
mp 237 431 431
intro 1690
intro 1691
mp 259 431 1692
intro 1693
dne 1694
mp 235 1695 431
subst 274 1 51 1696 1156
subst 1528 51 1 1697 796
mp 202 431 1698
intro 1699
mp 238 1689 1700
intro 1701
dne 1702
intro 1703
gen 1704
intro 1705
intro 1706
gen 1707
gen 1708
mp 266 1656 1709
intro 1710
imp 202 89
spec 219 1 431
spec 218 5 1713
mp 1712 1714 431
mp 184 431 1715
intro 1716
dne 1717
intro 1718
gen 1719
gen 1720
mp 224 1711 1721
intro 1722
imp 131 89
imp 1724 1528
spec 204 5 431
spec 1725 1 1726
mp 198 1727 431
mp 202 819 1728
spec 992 1 993
subst 274 1 5 431 1156
mp 114 1730 1731
mp 118 431 1732
intro 1733
mp 339 1729 1734
intro 1735
gen 1736
gen 1737
mp 220 1723 1738
intro 1739
= 167 17
imp 1741 89
all 1742
imp 1743 89
spec 179 5 431
spec 1485 1 1486
spec 1298 5 1746
imp 1611 1296
imp 131 1748
spec 208 5 431
spec 1749 1 1750
mp 118 1751 431
mp 185 1752 431
mp 184 1747 1753
mp 202 1754 431
mp 1744 1745 1755
intro 1756
dne 1757
intro 1758
intro 1759
gen 1760
gen 1761
mp 213 1740 1762
intro 1763
spec 196 1 431
mp 190 1765 431
= 1474 122
imp 1767 89
all 1768
imp 1769 89
spec 1768 1 431
+ 1473 5
= 1772 1
= 1 122
+ 137 17
= 1 1775
refl 156
law 1777
subst 1776 156 17 431 1778
refl 17
law 1780
subst 1774 17 156 1779 1781
= 1772 138
subst 446 5 191 431 799
+ 1 122
+ 51 1785
+ 122 191
+ 137 6
= 1 1788
= 1788 1
+ 122 364
+ 137 1433
= 1792 1
+ 51 123
+ 51 1380
= 1795 364
+ 1 137
= 138 1797
spec 15 122 431
spec 1798 1 1799
refl 1794
law 1801
subst 1796 123 1785 1800 1802
+ 137 364
+ 51 138
= 1804 1805
+ 607 8
+ 5 897
= 1807 1808
all 1809
spec 34 122 431
spec 1810 51 1811
spec 1806 1 1812
subst 1793 1794 1786 1803 1813
= 1788 138
refl 1787
law 1816
subst 1815 191 364 1514 1817
subst 1790 1791 1786 1814 1818
subst 1789 1787 1786 1819 1817
+ 51 122
+ 1821 1
+ 51 137
+ 1823 5
= 1824 1
+ 1823 1
= 1826 1805
+ 1433 1
+ 51 8
= 1828 1829
all 1830
spec 23 51 431
spec 1831 122 1832
spec 1827 1 1833
subst 1825 1794 1786 1803 1834
= 1772 13
= 1473 1
spec 1798 51 1799
= 1 1412
= 1412 1
+ 122 0
s 1841
+ 137 0
s 1843
= 1844 191
add0 122
law 1846
refl 1842
law 1848
subst 1845 1841 122 1847 1849
addS 122 0
law 1851
subst 1840 1842 1287 1850 1852
refl 1399
law 1854
subst 1839 1399 1287 1853 1855
subst 1837 1399 1821 1838 1856
refl 1288
law 1858
subst 1836 1287 1821 1857 1859
subst 1773 1822 1786 1835 1860
subst 1773 1786 1787 1820 1861
subst 1783 191 5 1784 1862
subst 1773 156 17 1782 1863
mp 1289 1771 1864
intro 1865
mp 1770 431 1866
intro 1867
gen 1868
mp 194 1766 1869
intro 1870
dne 1871
mp 1292 431 1872
intro 1873
= 122 1
= 122 123
= 1 1841
add0 17
law 1878
refl 1442
law 1880
subst 1877 1442 17 1879 1881
subst 1876 0 1 1157 1882
subst 1875 25 5 431 1883
mp 37 431 1884
intro 1885
dne 1886
mp 1292 431 1887
intro 1888
mp 190 1874 1889
intro 1890
dne 1891
mp 1292 431 1892
intro 1893
gen 1894
mp 117 431 1895
intro 1896
dne 1897
intro 1898
intro 1899
gen 1900
gen 1901
mp 209 1764 1902
intro 1903
= 8 166
imp 1905 89
all 1906
imp 1907 89
imp 221 1908
all 1909
imp 204 1910
all 1911
imp 107 89
= 8 0
imp 1914 89
all 1915
imp 1916 89
imp 1913 1917
all 1918
ind 204
mp 107 431 769
intro 1921
dne 1922
intro 1923
gen 1924
mp 1919 1920 1925
= 25 1287
imp 1927 89
all 1928
imp 1929 89
= 8 1473
imp 1931 89
all 1932
imp 1933 89
spec 173 1 431
spec 172 17 1935
imp 894 89
= 8 137
imp 1938 89
all 1939
imp 1940 89
imp 1937 1941
spec 1942 1 431
= 1474 6
imp 1944 89
all 1945
imp 1946 89
imp 894 1947
spec 173 17 431
spec 1948 1 1949
mp 131 1950 431
subst 1482 191 5 1784 1951
mp 1292 431 1952
intro 1953
mp 1724 1943 1954
mp 1528 1936 1955
subst 1934 191 5 1784 1956
mp 1930 431 1957
intro 1958
gen 1959
mp 194 1766 1960
intro 1961
dne 1962
mp 1908 431 1963
intro 1964
= 8 1287
imp 1966 89
all 1967
imp 1968 89
spec 107 6 431
subst 1969 0 1 1157 1970
mp 1908 431 1971
intro 1972
mp 190 1965 1973
intro 1974
dne 1975
intro 1976
gen 1977
intro 1978
gen 1979
mp 1912 1926 1980
mp 205 1904 1981
intro 1982
= 191 0
imp 1984 89
= 6 191
imp 1986 89
all 1987
imp 1988 89
imp 1985 1989
imp 196 1990
all 1991
= 0 0
imp 1993 89
= 0 191
imp 1995 89
all 1996
imp 1997 89
imp 1994 1998
ind 196
mp 1993 431 805
intro 2001
dne 2002
intro 2003
mp 1999 2000 2004
= 191 191
spec 1987 1 431
refl 191
law 2008
mp 2006 2007 2009
intro 2010
intro 2011
intro 2012
gen 2013
mp 1992 2005 2014
mp 197 1983 2015
intro 2016
mp 184 1747 431
spec 120 1 431
spec 119 5 2019
subst 446 5 1 431 799
mp 274 2020 2021
mp 202 2018 2022
mp 1744 1745 2023
intro 2024
intro 2025
gen 2026
gen 2027
mp 188 2017 2028
intro 2029
nz 1
law 2031
+ 5 191
= 2033 1440
+ 1 6
= 2035 1502
= 6 0
imp 2036 2037
+ 1 166
= 2039 13
= 166 5
imp 2040 2041
all 2042
spec 46 191 431
spec 2043 0 2044
spec 2038 5 2045
+ 17 6
= 2047 1
+ 166 5
= 2049 1
= 1 1442
refl 1440
law 2052
subst 2051 1440 5 1446 2053
subst 2050 5 1440 2054 431
+ 51 13
= 1 2049
+ 51 17
+ 2058 5
= 2059 1
+ 51 18
= 2061 364
spec 1436 1 1437
refl 1829
law 2064
subst 2062 8 13 2063 2065
+ 2058 1
+ 51 25
= 2067 2068
spec 1831 5 1832
spec 2069 1 2070
subst 2060 1829 2056 2066 2071
= 2049 13
refl 7
law 2074
subst 2073 6 1433 1456 2075
subst 2050 1828 2056 2072 2076
subst 2057 7 2056 2077 2075
+ 5 364
+ 17 1433
= 2080 1
+ 17 364
= 2082 2068
+ 122 8
+ 5 123
= 2084 2085
all 2086
spec 34 5 431
spec 2087 51 2088
spec 2083 1 2089
subst 2081 1829 2056 2066 2090
= 2047 25
refl 2033
law 2093
subst 2092 191 364 1514 2094
subst 2048 2079 2056 2091 2095
subst 2048 2056 7 2078 2096
subst 2048 7 1440 2055 2097
mp 2034 2046 2098
mp 1984 2032 2099
mp 89 431 2100
intro 2101
gen 2102
mp 177 431 2103
intro 2104
dne 2105
intro 2106
gen 2107
mp 180 2030 2108
intro 2109
spec 1468 1 431
+ 1287 5
= 2112 191
= 1 156
refl 25
law 2115
subst 2114 25 5 431 2116
subst 446 5 25 2117 799
= 2112 1
+ 51 42
s 25
s 156
= 1 2122
= 2122 1
+ 42 51
+ 5 122
+ 2126 51
= 2127 1
+ 1 2058
= 2079 1829
spec 34 1 431
spec 33 51 2131
spec 2130 17 2132
+ 1 1373
+ 5 1399
= 2135 8
= 123 1785
spec 15 17 431
spec 2137 51 2138
refl 2134
law 2140
subst 2136 1373 2058 2139 2141
+ 2126 1
= 2143 2085
spec 23 1 431
spec 22 17 2145
spec 2144 51 2146
subst 2128 2134 2129 2142 2147
subst 2128 2129 2120 2133 2148
s 42
= 1 2127
+ 42 0
s 2152
+ 2126 0
s 2154
= 2155 191
add0 42
law 2157
refl 2153
law 2159
subst 2156 2152 42 2158 2160
addS 42 0
law 2162
subst 2128 2153 2150 2161 2163
refl 2125
law 2165
subst 2151 2125 2150 2164 2166
= 2122 191
spec 2137 1 2138
refl 2121
law 2170
subst 2168 25 42 2169 2171
subst 2124 2150 2125 2167 2172
subst 2124 2125 2120 2149 2173
subst 2123 2121 2120 2174 2171
+ 1821 5
= 2176 1
+ 51 156
= 2178 364
refl 2068
law 2180
subst 2179 25 42 2169 2181
= 1822 1794
spec 1831 17 1832
spec 2183 1 2184
subst 2177 2068 2120 2182 2185
= 2112 13
= 1287 1
= 1 1399
= 1399 1
= 1842 191
refl 1443
law 2192
subst 2191 1442 17 1879 2193
addS 17 0
law 2195
subst 2190 1443 166 2194 2196
refl 1373
law 2198
subst 2189 1373 166 2197 2199
subst 2188 1373 2058 2139 2200
refl 167
law 2202
subst 2187 166 2058 2201 2203
subst 2119 2067 2120 2186 2204
subst 2119 2120 2121 2175 2205
subst 2113 25 5 2118 2206
mp 168 2111 2207
intro 2208
mp 1470 431 2209
intro 2210
gen 2211
mp 117 431 2212
intro 2213
dne 2214
intro 2215
gen 2216
gen 2217
mp 174 2110 2218
intro 2219
spec 140 1 431
+ 123 5
= 2222 18
= 1381 123
= 1380 122
imp 2224 2225
+ 607 17
+ 2227 1
= 2228 8
= 2227 5
imp 2229 2230
all 2231
spec 40 123 431
spec 2232 17 2233
spec 2226 5 2234
+ 1380 17
= 2236 1
+ 1 2126
+ 1775 5
= 1 2239
= 2239 1
+ 17 137
+ 2242 5
= 2243 1
+ 5 1785
spec 2087 1 2088
spec 32 122 2246
+ 17 1380
= 2248 25
refl 2085
law 2250
subst 2249 123 1785 1800 2251
+ 2242 1
+ 17 138
= 2253 2254
= 157 2084
all 2256
spec 23 5 431
spec 2257 122 2258
spec 2255 1 2259
subst 2244 2085 2245 2252 2260
subst 2244 2245 2238 2247 2261
= 2239 13
spec 1798 5 1799
refl 157
law 2265
subst 2263 156 2126 2264 2266
subst 2241 2143 2238 2262 2267
subst 2240 157 2238 2268 2266
+ 1785 5
+ 5 137
+ 2271 17
= 2272 1
+ 1 156
+ 5 1775
= 2275 8
refl 2274
law 2277
subst 2276 156 2126 2264 2278
+ 2271 1
+ 5 138
= 2280 2281
spec 22 122 2145
spec 2282 5 2283
subst 2273 2274 2238 2279 2284
= 2236 42
refl 2222
law 2287
subst 2286 123 1785 1800 2288
subst 2237 2270 2238 2285 2289
subst 2237 2238 157 2269 2290
subst 2237 157 18 431 2291
mp 2223 2235 2292
mp 124 2221 2293
intro 2294
mp 142 431 2295
intro 2296
gen 2297
mp 160 431 2298
intro 2299
dne 2300
intro 2301
gen 2302
gen 2303
gen 2304
mp 165 2220 2305
intro 2306
* 607 122
+ 2308 1
= 2309 143
imp 2310 89
all 2311
imp 2312 89
* 632 137
+ 2314 1
= 2315 2308
imp 2316 89
all 2317
imp 2318 89
* 5 122
+ 2320 602
+ 2308 2321
= 2322 143
spec 2317 2321 431
* 17 137
+ 2325 64
+ 2314 2326
* 1 122
= 2327 2328
+ 607 5
= 1 607
+ 632 17
= 1 2332
refl 2330
law 2334
subst 2333 2330 137 431 2335
refl 137
law 2337
subst 2331 137 2330 2336 2338
* 2332 5
+ 2325 2340
+ 2314 2341
* 2332 1
= 2342 2343
= 1 1380
refl 123
law 2346
subst 2345 123 17 431 2347
subst 1774 17 123 2348 1781
= 2342 1
* 1 607
* 122 607
+ 2320 2352
+ 2351 2353
+ 64 2354
* 2330 123
* 2332 1380
= 1 2357
= 2357 1
+ 5 607
* 2360 1785
+ 17 632
* 2362 2271
= 2363 1
+ 64 2320
+ 2351 2352
+ 2365 2366
* 5 17
+ 2368 2325
* 5 632
* 137 632
+ 2370 2371
+ 2369 2372
= 2373 1
+ 2320 2366
+ 64 2375
+ 2325 2372
+ 2368 2377
+ 2368 1
= 2378 2379
+ 2370 1
+ 2325 2381
+ 2325 1
+ 2370 2383
= 2382 2384
+ 2352 8
+ 2352 1
+ 5 2387
= 2386 2388
all 2389
spec 34 2320 431
spec 2390 2351 2391
spec 2385 2352 2392
refl 2376
law 2394
subst 2380 2375 2354 2393 2395
+ 2369 1
+ 2368 2383
= 2397 2398
* 17 122
+ 2400 5
+ 2401 1
+ 2400 8
= 2402 2403
all 2404
spec 23 64 431
spec 2405 2320 2406
spec 2399 2366 2407
subst 2374 2376 2355 2396 2408
* 5 1785
* 607 1785
+ 2410 2411
* 17 2271
* 632 2271
+ 2413 2414
= 2415 1
+ 2365 2411
+ 2369 2414
= 2418 2397
= 2414 1
+ 608 2308
+ 633 2314
= 2422 1
+ 2351 2308
+ 2370 2314
= 2425 2381
* 632 1
* 1 632
= 2427 2428
spec 66 607 431
spec 2429 122 2430
refl 2424
law 2432
subst 2426 2308 2352 2431 2433
+ 1 2314
= 2422 2435
spec 2429 1 2430
refl 2421
law 2438
subst 2436 608 2351 2437 2439
subst 2423 2424 2366 2434 2440
* 632 8
+ 633 2427
= 2442 2443
v n7
* 2445 8
* 2445 5
* 2445 1
+ 2447 2448
= 2446 2449
all 2450
spec 74 607 431
spec 2451 1 2452
spec 2444 122 2453
subst 2420 2421 2366 2441 2454
refl 2417
law 2456
subst 2419 2411 2366 2455 2457
+ 1 2414
= 2415 2459
= 2413 1
+ 59 2320
+ 69 2325
+ 1 2325
= 2463 2464
* 1 17
= 70 2466
spec 66 5 431
spec 2467 1 2468
refl 2462
law 2470
subst 2465 59 64 2469 2471
* 122 8
+ 145 405
= 2473 2474
all 2475
spec 74 5 431
spec 2476 1 2477
spec 72 122 2478
subst 2461 2462 2365 2472 2479
refl 2412
law 2481
subst 2460 2410 2365 2480 2482
subst 2416 2417 2367 2458 2483
* 2362 1
+ 70 2427
= 2485 2486
* 156 1
+ 405 59
= 2488 2489
all 2490
spec 80 5 431
spec 2491 607 2492
spec 2487 1785 2493
subst 2364 2412 2367 2484 2494
subst 2364 2367 2355 2409 2495
* 2360 123
* 2362 1380
= 2498 2485
refl 2497
law 2500
subst 2499 123 1785 1800 2501
* 1 1380
= 2357 2503
+ 632 1
+ 1 632
= 2505 2506
spec 15 607 431
spec 2507 5 2508
refl 2356
law 2510
subst 2504 2330 2360 2509 2511
subst 2359 2497 2361 2502 2512
subst 2359 2361 2355 2496 2513
subst 2358 2356 2355 2514 2511
+ 2351 2320
+ 64 2516
+ 2352 2517
+ 2370 2325
+ 2368 2519
+ 2371 2520
= 2521 1
+ 2352 2516
+ 64 2523
+ 2371 2519
+ 2368 2525
= 2526 2379
= 2525 1
+ 2352 2320
+ 2351 2529
+ 2371 2325
+ 2370 2531
= 2532 2381
+ 2371 1
+ 1 2371
= 2534 2535
spec 15 2352 431
spec 2536 2320 2537
refl 2530
law 2539
subst 2533 2529 2353 2538 2540
+ 2371 2381
+ 2370 2534
= 2542 2543
* 607 2445
+ 2545 8
+ 2545 1
+ 5 2547
= 2546 2548
all 2549
spec 34 2352 431
spec 2550 2351 2551
spec 2544 2320 2552
subst 2528 2530 2354 2541 2553
refl 2524
law 2555
subst 2527 2523 2354 2554 2556
+ 2371 2379
+ 2368 2534
= 2558 2559
spec 2550 64 2551
spec 2560 2516 2561
subst 2522 2524 2355 2557 2562
* 2330 1
+ 2320 2564
+ 2352 2565
+ 2371 2341
= 2567 2534
= 2341 1
+ 64 2351
+ 2320 2570
+ 2368 2370
+ 2325 2572
= 2573 1
+ 2320 2351
+ 64 2575
+ 2325 2370
+ 2368 2577
= 2578 2379
= 2383 2464
spec 15 2320 431
spec 2580 2351 2581
refl 2576
law 2583
subst 2579 2575 2516 2582 2584
+ 2325 2379
= 2586 2398
spec 2390 64 2391
spec 2587 2351 2588
subst 2574 2576 2517 2585 2589
= 2341 2383
= 2340 1
* 2360 1
* 2362 5
= 2594 1
+ 59 608
+ 69 633
= 2597 1
+ 64 608
+ 2368 633
= 2600 2379
refl 2599
law 2602
subst 2601 608 2351 2437 2603
+ 1 633
= 2597 2605
refl 2596
law 2607
subst 2606 59 64 2469 2608
subst 2598 2599 2570 2604 2609
spec 2487 1 2493
subst 2595 2596 2570 2610 2611
= 2340 64
refl 2564
law 2614
subst 2613 2330 2360 2509 2615
subst 2592 2593 2570 2612 2616
refl 2565
law 2618
subst 2591 2564 2570 2617 2619
subst 2569 2571 2517 2590 2620
refl 2566
law 2622
subst 2568 2565 2517 2621 2623
+ 1 2341
= 2342 2625
+ 2308 2565
refl 2627
law 2628
subst 2626 2308 2352 2431 2629
subst 2350 2566 2518 2624 2630
subst 2350 2518 2355 2563 2631
subst 2350 2355 2356 2515 2632
subst 2344 123 17 2349 2633
subst 2329 2330 137 2339 2634
mp 2323 2324 2635
intro 2636
mp 2319 431 2637
intro 2638
gen 2639
mp 126 431 2640
intro 2641
dne 2642
mp 2313 431 2643
intro 2644
gen 2645
mp 141 431 2646
intro 2647
dne 2648
intro 2649
intro 2650
gen 2651
gen 2652
gen 2653
gen 2654
mp 155 2307 2655
intro 2656
+ 137 8
= 2658 17
spec 1028 8 431
+ 607 18
= 2661 1
= 2661 13
= 1 137
= 1 2227
refl 1380
law 2666
subst 2665 1380 122 431 2667
refl 122
law 2669
subst 2664 122 1380 2668 2670
+ 1 2271
+ 2227 5
= 1 2673
= 2673 1
+ 17 607
+ 2676 5
= 2677 1
+ 5 1797
spec 32 137 2246
+ 17 2330
= 2681 25
+ 1 607
= 897 2683
spec 15 137 431
spec 2684 1 2685
refl 2281
law 2687
subst 2682 138 1797 2686 2688
+ 2676 1
+ 17 897
= 2690 2691
spec 2257 137 2258
spec 2692 1 2693
subst 2678 2281 2679 2689 2694
subst 2678 2679 2672 2680 2695
= 2673 13
spec 2684 5 2685
refl 1381
law 2699
subst 2697 1380 2271 2698 2700
subst 2675 2280 2672 2696 2701
subst 2674 1381 2672 2702 2700
+ 137 13
+ 5 17
+ 607 2705
= 2706 1
+ 1 1380
+ 5 2227
= 2709 8
refl 2708
law 2711
subst 2710 1380 2271 2698 2712
+ 632 8
+ 5 2505
= 2714 2715
all 2716
spec 34 137 431
spec 2717 1 2718
spec 1809 5 2719
subst 2707 2708 2672 2713 2720
= 2661 897
refl 2658
law 2723
subst 2722 8 13 2063 2724
subst 2662 2704 2672 2721 2725
subst 2662 2672 1381 2703 2726
subst 2663 1380 122 2671 2727
subst 2662 123 17 2349 2728
mp 2659 2660 2729
intro 2730
mp 1030 431 2731
intro 2732
gen 2733
mp 126 431 2734
intro 2735
dne 2736
mp 983 431 2737
intro 2738
gen 2739
mp 126 431 2740
intro 2741
dne 2742
intro 2743
intro 2744
gen 2745
gen 2746
gen 2747
mp 136 2657 2748
intro 2749
= 1440 1
spec 116 0 431
= 1442 1
subst 2753 5 1 431 1446
mp 2751 2752 2754
intro 2755
intro 2756
gen 2757
gen 2758
mp 121 2750 2759
intro 2760
= 1411 191
spec 110 51 431
= 1 6
subst 2764 191 364 1514 2009
subst 1501 364 191 2765 1497
mp 2762 2763 2766
intro 2767
gen 2768
mp 113 2761 2769
intro 2770
spec 105 1 431
spec 3 1 431
mp 3 2772 2773
intro 2774
gen 2775
mp 108 2771 2776
intro 2777
= 1502 1
spec 100 0 431
mp 2779 2780 1506
intro 2781
gen 2782
mp 103 2778 2783
intro 2784
spec 95 1 431
spec 56 1 431
mp 56 2786 2787
intro 2788
gen 2789
mp 98 2785 2790
intro 2791
spec 90 51 431
spec 53 1 431
mp 53 2793 2794
intro 2795
gen 2796
mp 93 2792 2797
intro 2798
* 69 191
* 5 191
* 17 2801
= 2800 2802
imp 84 2803
all 2804
* 59 0
* 5 1168
= 2806 2807
ind 84
* 69 0
= 2810 1
* 5 0
= 932 70
= 1 2812
mul0 1
law 2815
refl 1168
law 2817
subst 2814 1168 0 2816 2818
refl 2812
law 2820
subst 2813 0 1168 2819 2821
= 1 932
mul0 5
law 2824
subst 2823 2812 0 2825 2821
subst 763 2812 2807 2822 2826
mul0 59
law 2828
subst 2811 0 2807 2827 2829
mp 2808 2809 2830
* 122 17
* 2832 6
= 2833 1
+ 82 69
* 2832 5
+ 2836 2832
= 2837 1
+ 83 69
* 122 69
+ 2840 2832
= 2841 1
+ 59 5
* 17 2843
+ 69 17
* 122 2845
= 2846 405
* 17 6
= 1 2848
mulS 5 1
law 2850
refl 2801
law 2852
subst 2849 2801 2843 2851 2853
refl 2844
law 2855
subst 2847 2843 2801 2854 2856
= 1 2846
+ 69 1
* 122 2859
+ 2840 405
= 2860 2861
* 137 8
+ 618 602
= 2863 2864
all 2865
spec 74 17 431
spec 2866 59 2867
spec 2862 5 2868
subst 2858 2844 2839 2869 2856
subst 2842 2844 2802 2857 2870
+ 1 2832
= 2837 2872
refl 2835
law 2874
subst 2873 82 83 431 2875
subst 2838 2839 2802 2871 2876
mulS 69 1
law 2878
subst 2834 2835 2802 2877 2879
intro 2880
gen 2881
mp 2805 2831 2882
gen 2883
gen 2884
mp 87 2799 2885
intro 2886
+ 122 17
* 2888 5
= 2889 1
* 1 18
* 5 2888
= 2892 1
+ 2466 64
+ 2320 2368
= 2895 1
+ 70 64
+ 145 2368
= 2898 874
spec 66 1 431
spec 65 5 2900
refl 2897
law 2902
subst 2899 64 59 2901 2903
+ 1 2368
= 2895 2905
spec 65 17 2900
refl 2894
law 2908
subst 2906 2466 70 2907 2909
subst 2896 2897 77 2904 2910
* 5 123
+ 2320 59
= 2912 2913
spec 74 1 431
spec 73 17 2915
spec 2914 5 2916
subst 2893 2894 77 2911 2917
* 2888 1
* 1 2888
= 2919 2920
spec 66 18 431
spec 2921 1 2922
subst 2890 2891 77 2918 2923
gen 2924
gen 2925
gen 2926
mp 81 2887 2927
intro 2928
* 17 2033
* 17 191
+ 69 2931
= 2930 2932
imp 72 2933
all 2934
* 5 1502
+ 59 2812
= 2936 2937
ind 72
* 17 1440
= 2940 1
= 69 1
+ 59 0
+ 69 0
= 2944 2859
refl 2943
law 2946
subst 2945 0 2812 2826 2947
= 1 2944
add0 59
law 2950
subst 2949 2943 59 2951 2947
subst 2942 2943 2937 2948 2952
= 2940 70
refl 2936
law 2955
subst 2954 1502 1 1506 2956
subst 2941 59 2937 2953 2957
mp 2938 2939 2958
* 122 2047
= 2960 1
* 17 9
s 18
* 122 2963
= 2964 1
+ 68 17
* 122 18
+ 2967 122
= 2968 1
+ 71 17
+ 2832 145
+ 2971 122
= 2972 1
+ 70 17
+ 69 2974
+ 145 122
+ 2832 2976
+ 2832 1
= 2977 2978
* 122 6
= 1 2980
mulS 17 1
law 2982
refl 2931
law 2984
subst 2981 2931 2974 2983 2985
refl 2975
law 2987
subst 2979 2974 2931 2986 2988
+ 2971 1
+ 2832 874
= 2990 2991
* 137 122
+ 2993 5
+ 2994 1
+ 2993 8
= 2995 2996
all 2997
spec 23 69 431
spec 2998 70 2999
spec 2992 17 3000
subst 2973 2975 2932 2989 3001
= 2968 1785
refl 2966
law 3004
subst 3003 68 71 431 3005
subst 2969 2970 2932 3002 3006
mulS 17 8
law 3008
subst 2965 2966 2932 3007 3009
= 2960 405
addS 5 1
law 3012
refl 2930
law 3014
subst 3011 2033 9 3013 3015
subst 2961 2962 2932 3010 3016
intro 3017
gen 3018
mp 2935 2959 3019
gen 3020
gen 3021
mp 75 2929 3022
intro 3023
* 191 5
= 2801 3025
imp 65 3026
all 3027
= 1168 48
ind 65
= 2812 1
subst 1066 48 0 1064 1068
subst 3031 0 48 3032 2816
mp 3029 3030 3033
= 2848 1
= 2845 1
+ 64 5
* 6 17
= 1 3038
spec 62 1 431
spec 61 5 3040
refl 3025
law 3042
subst 3039 3025 3037 3041 3043
= 2845 42
refl 2843
law 3046
subst 3045 59 64 431 3047
subst 3036 3037 3025 3044 3048
subst 3035 2843 3025 3049 2851
intro 3050
gen 3051
mp 3028 3034 3052
gen 3053
mp 67 3024 3054
intro 3055
* 6 191
+ 2801 191
= 3057 3058
imp 61 3059
all 3060
* 191 0
+ 1168 0
= 3062 3063
ind 61
* 6 0
= 3066 1
+ 2812 0
= 1 3068
add0 1168
law 3070
refl 3063
law 3072
subst 3069 3063 1168 3071 3073
subst 763 1168 3063 3074 2819
mul0 191
law 3076
subst 3067 0 3063 3075 3077
mp 3064 3065 3078
* 166 6
= 3080 1
+ 58 6
* 166 5
+ 3083 166
= 3084 1
+ 60 6
+ 69 5
+ 3087 166
= 3088 1
+ 60 5
s 3090
+ 3087 17
s 3092
= 3093 1
+ 2843 1
s 3095
+ 2845 5
s 3097
= 3098 1
+ 2843 191
+ 2845 6
= 3101 2035
refl 3100
law 3103
subst 3102 2843 2801 2854 3104
= 1 3101
addS 2843 1
law 3107
subst 3106 3100 3096 3108 3104
subst 3099 3100 3058 3105 3109
= 3093 191
+ 3087 1
+ 2859 5
= 3112 3113
+ 2832 5
+ 3115 1
+ 2978 5
= 3116 3117
all 3118
spec 29 59 431
spec 3119 1 3120
spec 3114 5 3121
refl 3091
law 3123
subst 3111 3090 3095 3122 3124
subst 3094 3096 3058 3110 3125
addS 60 5
law 3127
subst 3089 3091 3058 3126 3128
= 3084 2039
refl 3082
law 3131
subst 3130 58 60 431 3132
subst 3085 3086 3058 3129 3133
mulS 6 1
law 3135
subst 3081 3082 3058 3134 3136
intro 3137
gen 3138
mp 3061 3079 3139
gen 3140
mp 63 3056 3141
intro 3142
* 51 191
= 3144 191
imp 56 3145
all 3146
* 51 0
= 3148 0
ind 56
mul0 51
law 3151
mp 3149 3150 3152
* 51 6
= 3154 1
+ 55 51
* 51 5
+ 3157 51
= 3158 1
+ 55 0
s 3160
+ 3157 0
s 3162
= 3163 1
s 55
s 3157
= 3166 191
refl 3165
law 3168
subst 3167 55 1 431 3169
= 3163 191
add0 55
law 3172
refl 3161
law 3174
subst 3171 3160 55 3173 3175
subst 3164 3165 191 3170 3176
addS 55 0
law 3178
subst 3159 3161 191 3177 3179
mulS 51 1
law 3181
subst 3155 3156 191 3180 3182
intro 3183
gen 3184
mp 3147 3153 3185
mp 57 3143 3186
intro 3187
= 987 1
+ 1168 1
+ 2812 5
= 3191 1
= 3191 13
refl 3190
law 3194
subst 3193 1168 0 2816 3195
subst 3192 2 1 2773 3196
mulS 1 0
law 3198
subst 3189 3190 1 3197 3199
gen 3200
mp 54 3188 3201
intro 3202
* 0 191
= 3204 0
imp 49 3205
all 3206
* 0 0
= 3208 0
ind 49
mul0 0
law 3211
mp 3209 3210 3212
* 0 6
= 3214 1
+ 48 0
+ 1065 0
= 3217 1
add0 48
law 3219
subst 3218 48 0 431 3220
mulS 0 1
law 3222
subst 3215 3216 0 3221 3223
intro 3224
gen 3225
mp 3207 3213 3226
mp 50 3203 3227
intro 3228
= 123 25
= 122 17
imp 3230 3231
= 138 8
= 137 5
imp 3233 3234
all 3235
spec 40 17 431
spec 3236 5 3237
spec 3232 1 3238
= 156 1
= 2126 1
spec 14 5 1496
subst 3241 13 8 3242 431
subst 3240 42 8 3243 2169
mp 36 3239 3244
intro 3245
gen 3246
gen 3247
gen 3248
mp 47 3229 3249
intro 3250
+ 17 191
= 3252 2033
imp 3253 37
imp 38 3254
all 3255
= 1440 1502
imp 3257 114
ind 38
subst 2753 1502 1 1506 431
subst 931 1440 1 3260 2054
intro 3261
mp 3258 3259 3262
= 2121 9
inj 25 8
law 3265
+ 122 6
= 3267 1
subst 3268 2033 9 3013 431
= 1 3267
addS 17 1
law 3271
refl 3252
law 3273
subst 3270 3252 2121 3272 3274
subst 2124 3252 9 3269 3275
mp 3264 3266 3276
mp 36 431 3277
intro 3278
intro 3279
gen 3280
mp 3256 3263 3281
gen 3282
gen 3283
mp 41 3251 3284
intro 3285
+ 122 18
= 3287 1
+ 2888 5
= 3289 1
+ 2705 1
+ 17 122
+ 3292 1
+ 17 123
= 3293 3294
spec 2257 17 2258
spec 3295 1 3296
= 3289 13
spec 2137 5 2138
refl 19
law 3300
subst 3298 18 2705 3299 3301
subst 3290 3291 31 3297 3302
= 1 3289
+ 2888 1
+ 122 25
= 3305 3306
= 1381 2658
all 3308
spec 23 17 431
spec 3309 5 3310
spec 3307 1 3311
subst 3304 19 20 3312 3301
subst 3288 19 31 3303 3313
gen 3314
gen 3315
gen 3316
mp 35 3286 3317
intro 3318
+ 17 13
+ 156 17
= 1 3321
spec 3309 1 3310
spec 2256 5 3323
refl 26
law 3325
subst 3322 26 3320 3324 3326
= 3287 123
refl 20
law 3329
subst 3328 8 13 2063 3330
subst 3288 3320 26 3327 3331
subst 3290 20 26 3332 3312
gen 3333
gen 3334
gen 3335
mp 30 3319 3336
intro 3337
+ 18 191
+ 17 2033
= 3339 3340
imp 21 3341
all 3342
+ 8 0
+ 5 1502
= 3344 3345
ind 21
+ 18 0
= 3348 1
= 18 25
= 1 1440
refl 1502
law 3352
subst 3351 1502 1 1506 3353
refl 8
law 3355
subst 3350 1 1502 3354 3356
add0 8
law 3358
subst 3349 8 3345 3357 3359
mp 3346 3347 3360
+ 2888 6
= 3362 1
s 19
s 3289
= 3365 1
s 20
s 3287
= 3368 1
+ 17 9
+ 122 2963
= 3371 123
= 1 2047
subst 3373 2033 9 3013 2094
refl 3370
law 3375
subst 3372 9 2033 3374 3376
= 1 3371
addS 17 8
law 3379
subst 3378 3370 3367 3380 3376
subst 3369 3370 3340 3377 3381
= 3365 191
refl 3364
law 3384
subst 3383 19 20 431 3385
subst 3366 3367 3340 3382 3386
addS 18 1
law 3388
subst 3363 3364 3340 3387 3389
intro 3390
gen 3391
mp 3343 3361 3392
gen 3393
gen 3394
mp 24 3338 3395
intro 3396
+ 191 5
= 2033 3398
imp 14 3399
all 3400
= 1502 2
ind 14
+ 0 5
= 1 3404
refl 2
law 3406
subst 3405 2 1 2773 3407
subst 2751 1 2 3408 1506
mp 3402 3403 3409
= 2963 1
s 13
+ 6 17
= 1 3413
spec 11 1 431
spec 10 5 3415
refl 3398
law 3417
subst 3414 3398 3412 3416 3418
= 2963 191
refl 9
law 3421
subst 3420 8 13 431 3422
subst 3411 3412 3398 3419 3423
subst 2048 9 3398 3424 3013
intro 3425
gen 3426
mp 3401 3410 3427
gen 3428
mp 16 3397 3429
intro 3430
+ 6 191
s 2033
= 3432 3433
imp 10 3434
all 3435
+ 191 0
= 3437 1503
ind 10
+ 6 0
= 3440 1
subst 1986 1 1502 3354 2009
add0 191
law 3443
subst 3441 191 1503 3442 3444
mp 3438 3439 3445
+ 166 6
= 3447 1
s 7
s 2049
= 3450 1
s 9
s 2963
= 3453 191
refl 3452
law 3455
subst 3454 9 2033 3374 3456
= 3450 191
refl 3449
law 3459
subst 3458 7 9 431 3460
subst 3451 3452 3433 3457 3461
addS 6 1
law 3463
subst 3448 3449 3433 3462 3464
intro 3465
gen 3466
mp 3436 3446 3467
gen 3468
mp 12 3431 3469
intro 3470
+ 0 191
= 3472 191
imp 3 3473
all 3474
+ 0 0
= 3476 0
ind 3
add0 0
law 3479
mp 3477 3478 3480
+ 0 6
= 3482 1
s 2
s 3404
= 3485 191
refl 3484
law 3487
subst 3486 2 1 431 3488
addS 0 1
law 3490
subst 3483 3484 191 3489 3491
intro 3492
gen 3493
mp 3475 3481 3494
mp 4 3471 3495"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n0))) → False)) → False)) → ((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → (n1 = n0))))) ∧ (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → (n1 = n0)))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))))))) :=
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
